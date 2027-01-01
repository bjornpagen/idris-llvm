// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

#![feature(rustc_private)]

extern crate rustc_abi;
extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_span;
extern crate rustc_target;
extern crate rustc_trait_selection;
extern crate rustc_type_ir;

use rustc_abi::Signedness;
use rustc_driver::{Callbacks, Compilation};
use rustc_hir::def::{DefKind, Res};
use rustc_interface::interface::Compiler;
use rustc_middle::ty::{self, Instance, Mutability, Ty, TyCtxt, TypeVisitableExt, TypingEnv};
use rustc_span::def_id::{CRATE_DEF_ID, DefId, LocalDefId};
use rustc_span::sym;
use rustc_target::callconv::{ArgAbi, PassMode};
use rustc_trait_selection::infer::{InferCtxtExt, TyCtxtInferExt};
use rustc_trait_selection::traits::{Obligation, ObligationCause, ObligationCtxt, TraitErrors};
use rustc_type_ir::outlives::{Component, push_outlives_components};
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::process::ExitCode;

#[derive(Debug)]
enum Mode {
    ProbeCalls,
    VerifyWrappers,
}

#[derive(Debug)]
struct ItemReq {
    probe_fn: String,
    as_name: String,
    public_path: String,
}

#[derive(Debug)]
struct Request {
    probe_crate: String,
    mode: Mode,
    items: Vec<ItemReq>,
}

/// Minimal cursor parser for the `ProbeRequest` JSON produced by `r2i-cargo`.
struct Json<'a>(&'a str);

impl<'a> Json<'a> {
    fn ws(&mut self) {
        self.0 = self.0.trim_start();
    }

    fn eat(&mut self, ch: char) -> bool {
        self.ws();
        match self.0.strip_prefix(ch) {
            Some(rest) => {
                self.0 = rest;
                true
            }
            None => false,
        }
    }

    fn str(&mut self) -> Result<String, String> {
        self.ws();
        let rest = self.0.strip_prefix('"').ok_or("expected JSON string")?;
        let mut out = String::new();
        let mut chars = rest.char_indices();
        while let Some((i, ch)) = chars.next() {
            match ch {
                '"' => {
                    self.0 = &rest[i + 1..];
                    return Ok(out);
                }
                '\\' => match chars.next().map(|(_, c)| c).ok_or("unterminated escape")? {
                    'n' => out.push('\n'),
                    'r' => out.push('\r'),
                    't' => out.push('\t'),
                    other => out.push(other),
                },
                c => out.push(c),
            }
        }
        Err("unterminated JSON string".into())
    }

    fn obj(&mut self, mut f: impl FnMut(&str, &mut Self) -> Result<(), String>) -> Result<(), String> {
        if !self.eat('{') {
            return Err("expected '{'".into());
        }
        if !self.eat('}') {
            loop {
                let key = self.str()?;
                if !self.eat(':') {
                    return Err("expected ':'".into());
                }
                f(&key, self)?;
                if self.eat('}') {
                    break;
                }
                if !self.eat(',') {
                    return Err("expected ',' or '}'".into());
                }
            }
        }
        Ok(())
    }

    fn items(&mut self) -> Result<Vec<ItemReq>, String> {
        if !self.eat('[') {
            return Err("expected '['".into());
        }
        let mut items = Vec::new();
        if !self.eat(']') {
            loop {
                let (mut probe_fn, mut as_name, mut public_path) = (None, None, None);
                self.obj(|k, cur| {
                    let v = cur.str()?;
                    match k {
                        "probe_fn" => probe_fn = Some(v),
                        "as_name" => as_name = Some(v),
                        "public_path" => public_path = Some(v),
                        _ => {}
                    }
                    Ok(())
                })?;
                items.push(ItemReq {
                    probe_fn: probe_fn.ok_or("missing probe_fn")?,
                    as_name: as_name.ok_or("missing as_name")?,
                    public_path: public_path.ok_or("missing public_path")?,
                });
                if self.eat(']') {
                    break;
                }
                if !self.eat(',') {
                    return Err("expected ',' or ']'".into());
                }
            }
        }
        Ok(items)
    }
}

fn parse_request(text: &str) -> Result<Request, String> {
    let mut cur = Json(text);
    let (mut probe_crate, mut mode, mut items) = (None, None, Vec::new());
    cur.obj(|k, c| {
        match k {
            "probe_crate" => probe_crate = Some(c.str()?),
            "mode" => {
                mode = Some(match c.str()?.as_str() {
                    "ProbeCalls" => Mode::ProbeCalls,
                    "VerifyWrappers" => Mode::VerifyWrappers,
                    other => return Err(format!("unknown extract mode: {other}")),
                });
            }
            "items" => items = c.items()?,
            _ => return Err(format!("unexpected key in ProbeRequest: {k}")),
        }
        Ok(())
    })?;
    Ok(Request {
        probe_crate: probe_crate.ok_or("missing probe_crate in R2I_EXTRACT_REQUEST")?,
        mode: mode.ok_or("missing mode in R2I_EXTRACT_REQUEST")?,
        items,
    })
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(&mut out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn compute_borrow_origin_json<'tcx>(
    tcx: TyCtxt<'tcx>,
    inputs: &[Ty<'tcx>],
    output: Ty<'tcx>,
) -> String {
    if output.has_erased_regions() {
        return "\"Unknown\"".to_owned();
    }
    let mut regions = Vec::new();
    tcx.for_each_free_region(&output, |r| regions.push(r));
    if regions.is_empty() {
        return "\"NoBorrowedOutput\"".to_owned();
    }
    regions.retain(|r| !r.is_static());
    let Some(&origin) = regions.first() else {
        return "\"StaticOutput\"".to_owned();
    };
    if regions.iter().any(|r| *r != origin) {
        return "\"Unknown\"".to_owned();
    }
    let matching_params: Vec<_> = inputs
        .iter()
        .enumerate()
        .filter_map(|(i, t)| tcx.any_free_region_meets(t, |r| r == origin).then_some(i))
        .collect();
    match matching_params.as_slice() {
        [single] => format!("{{\"SingleInput\":{single}}}"),
        many if many.len() >= 2 => {
            let list: Vec<String> = many.iter().map(ToString::to_string).collect();
            format!("{{\"MultipleInputs\":[{}]}}", list.join(","))
        }
        _ => "\"Unknown\"".to_owned(),
    }
}

fn scalar_variant<'tcx>(ty: Ty<'tcx>) -> Option<&'static str> {
    match ty.kind() {
        ty::Bool => Some("Bool"),
        ty::Uint(ty::UintTy::U8) => Some("U8"),
        ty::Uint(ty::UintTy::U16) => Some("U16"),
        ty::Uint(ty::UintTy::U32) => Some("U32"),
        ty::Uint(ty::UintTy::U64) => Some("U64"),
        ty::Uint(ty::UintTy::Usize) => Some("Usize"),
        ty::Int(ty::IntTy::I8) => Some("I8"),
        ty::Int(ty::IntTy::I16) => Some("I16"),
        ty::Int(ty::IntTy::I32) => Some("I32"),
        ty::Int(ty::IntTy::I64) => Some("I64"),
        ty::Int(ty::IntTy::Isize) => Some("Isize"),
        ty::Float(ty::FloatTy::F32) => Some("F32"),
        ty::Float(ty::FloatTy::F64) => Some("F64"),
        _ => None,
    }
}

fn desc_variant(kind: &str, desc: impl std::fmt::Debug) -> String {
    format!("{{\"{kind}\":{{\"description\":{}}}}}", json_escape(&format!("{desc:?}")))
}

fn classify_ty_json<'tcx>(tcx: TyCtxt<'tcx>, env: TypingEnv<'tcx>, ty: Ty<'tcx>) -> String {
    if ty.is_unit() {
        return "\"Unit\"".to_owned();
    }
    if let Some(s) = scalar_variant(ty) {
        return format!("{{\"Scalar\":\"{s}\"}}");
    }
    match ty.kind() {
        ty::Ref(r, inner, mutbl) => {
            let rk = if r.is_erased() {
                "null".to_owned()
            } else {
                json_escape(&format!("{r:?}"))
            };
            match (mutbl, inner.kind()) {
                (Mutability::Not, ty::Slice(elem))
                    if matches!(elem.kind(), ty::Uint(ty::UintTy::U8)) =>
                {
                    format!("{{\"SharedByteSlice\":{{\"region_id\":{rk}}}}}")
                }
                (Mutability::Mut, ty::Slice(elem))
                    if matches!(elem.kind(), ty::Uint(ty::UintTy::U8)) =>
                {
                    format!("{{\"MutByteSlice\":{{\"region_id\":{rk}}}}}")
                }
                (Mutability::Not, ty::Str) => {
                    format!("{{\"SharedStr\":{{\"region_id\":{rk}}}}}")
                }
                (_, ty::Adt(adt_def, _)) => {
                    let ref_kind = match mutbl {
                        Mutability::Not => "\"Shared\"",
                        Mutability::Mut => "\"Mutable\"",
                    };
                    emit_opaque_adt_json(tcx, env, inner, adt_def.did(), Some(ref_kind))
                }
                _ => desc_variant("Unsupported", ty),
            }
        }
        ty::Adt(adt_def, args) => {
            let did = adt_def.did();
            if tcx.is_diagnostic_item(rustc_span::sym::Option, did) {
                return format!("{{\"Option\":{}}}", classify_ty_json(tcx, env, args.type_at(0)));
            }
            if tcx.is_diagnostic_item(rustc_span::sym::Result, did) {
                return format!(
                    "{{\"Result\":{{\"ok\":{},\"err\":{}}}}}",
                    classify_ty_json(tcx, env, args.type_at(0)),
                    classify_ty_json(tcx, env, args.type_at(1))
                );
            }
            if tcx.is_diagnostic_item(rustc_span::sym::Vec, did)
                && matches!(args.type_at(0).kind(), ty::Uint(ty::UintTy::U8))
                && matches!(args.type_at(1).kind(), ty::Adt(a, _) if Some(a.did()) == tcx.lang_items().global_alloc_ty())
            {
                return "\"OwnedBytes\"".to_owned();
            }
            if tcx.lang_items().string() == Some(did) {
                return "\"OwnedString\"".to_owned();
            }
            emit_opaque_adt_json(tcx, env, ty, did, None)
        }
        ty::FnPtr(..) | ty::Closure(..) | ty::FnDef(..) | ty::Dynamic(..) => desc_variant("Callback", ty),
        _ => desc_variant("Unsupported", ty),
    }
}

// The type ID erases free lifetimes. First require the actual components
// of T: 'static, including those under generic type arguments.
fn retained<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    let mut components = Default::default();
    push_outlives_components(tcx, ty, &mut components);
    components
        .iter()
        .all(|c| matches!(c, Component::Region(r) if r.is_static()))
}

fn emit_opaque_adt_json<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    adt_ty: Ty<'tcx>,
    did: DefId,
    by_ref: Option<&'static str>,
) -> String {
    if !retained(tcx, adt_ty) {
        return "{\"Unsupported\":{\"description\":\"resource type does not establish a static lifetime\"}}".to_owned();
    }
    let crate_name = tcx.crate_name(did.krate).to_string();
    let diag = tcx.def_path_str(did);
    let hash = format!("{:?}", tcx.type_id_hash(adt_ty));
    let needs_drop = adt_ty.needs_drop(tcx, env);
    let (infcx, param_env) = tcx.infer_ctxt().build_with_typing_env(env);
    let proves = |id| {
        infcx
            .type_implements_trait(id, [adt_ty], param_env)
            .must_apply_modulo_regions()
    };
    let is_send = tcx.get_diagnostic_item(sym::Send).is_some_and(proves);
    let is_sync = tcx.lang_items().sync_trait().is_some_and(proves);
    let by_ref_json = by_ref.unwrap_or("null");
    format!(
        "{{\"OpaqueAdt\":{{\"crate_name\":{},\"diagnostic_path\":{},\"type_id\":{},\"by_ref\":{by_ref_json},\"is_send\":{is_send},\"is_sync\":{is_sync},\"needs_drop\":{needs_drop}}}}}",
        json_escape(&crate_name),
        json_escape(&diag),
        json_escape(&hash),
    )
}

// Classify the adjusted, target-specific ABI. Source types alone do not
// distinguish a bare integer register from a sign- or zero-extended one.
fn arg_json<'tcx>(tcx: TyCtxt<'tcx>, arg: &ArgAbi<'tcx, Ty<'tcx>>) -> String {
    let ty = arg.layout.ty;
    let passing = match &arg.mode {
        PassMode::Ignore if ty.is_unit() => json_escape("Unit"),
        PassMode::Direct(attrs) => match (ty.kind(), attrs.arg_ext) {
            (ty::RawPtr(elem, mutbl), None) => {
                let mutable = mutbl == Mutability::Mut;
                json_escape(match elem.kind() {
                    ty::Uint(ty::UintTy::U8) => {
                        if mutable {
                            "MutBytes"
                        } else {
                            "ConstBytes"
                        }
                    }
                    ty::Adt(adt, _) if Some(adt.did()) == tcx.lang_items().c_void() => {
                        if mutable {
                            "MutVoid"
                        } else {
                            "ConstVoid"
                        }
                    }
                    _ => "Other",
                })
            }
            _ => match scalar_variant(ty) {
                Some(s) => {
                    // The Idris caller must extend even when the callee cannot assume it.
                    let ext = match attrs.arg_ext.map(|ext| ext.signedness) {
                        None => "None",
                        Some(Signedness::Unsigned) => "Zero",
                        Some(Signedness::Signed) => "Sign",
                    };
                    format!("{{\"Direct\":[\"{s}\",\"{ext}\"]}}")
                }
                None => json_escape("Other"),
            },
        },
        _ => json_escape("Other"),
    };
    format!(
        "{{\"passing\":{passing},\"ty_display\":{},\"size_bytes\":{},\"align_bytes\":{},\"backend_repr\":{},\"pass_mode\":{}}}",
        json_escape(&format!("{ty:?}")),
        arg.layout.size.bytes(),
        arg.layout.align.bytes(),
        json_escape(&format!("{:?}", arg.layout.backend_repr)),
        json_escape(&format!("{:?}", arg.mode)),
    )
}

fn abi_json<'tcx>(tcx: TyCtxt<'tcx>, instance: Instance<'tcx>) -> Result<String, String> {
    let env = TypingEnv::fully_monomorphized_no_rigid_aliases();
    let abi = tcx
        .fn_abi_of_instance(env.as_query_input((instance, ty::List::empty())))
        .map_err(|e| format!("fn_abi_of_instance failed: {e:?}"))?;
    let args_json: Vec<_> = abi.args.iter().map(|arg| arg_json(tcx, arg)).collect();
    let fixed_c = matches!(abi.conv, rustc_abi::CanonAbi::C) && !abi.c_variadic;
    Ok(format!(
        "{{\"conv\":{},\"fixed_c\":{fixed_c},\"can_unwind\":{},\"fixed_count\":{},\"args\":[{}],\"ret\":{}}}",
        json_escape(&format!("{:?}", abi.conv)),
        abi.can_unwind,
        abi.fixed_count,
        args_json.join(","),
        arg_json(tcx, &abi.ret),
    ))
}

// A path expression can already have erased early-bound lifetimes. Recheck
// the function and impl predicates for an arbitrary call-scoped loan. This
// common reborrow lasts through one call and never establishes an origin.
fn accepts_loan<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    caller: LocalDefId,
    did: DefId,
    args: ty::GenericArgs<'tcx>,
) -> bool {
    if !args.has_erased_regions() {
        return false;
    }
    let (infcx, params) = tcx.infer_ctxt().build_with_typing_env(env);
    let loan = ty::Region::new_placeholder(
        tcx,
        ty::PlaceholderRegion::new_anon(infcx.create_next_universe(), ty::BoundVar::from_u32(0)),
    );
    let args = ty::fold_regions(tcx, args, |r, _| if r.is_erased() { loan } else { r });
    let ocx = ObligationCtxt::new(&infcx);
    let cause = ObligationCause::dummy();
    for clause in tcx.clauses_of(did).instantiate(tcx, args).clauses {
        let Ok(p) = ocx.deeply_normalize(&cause, params, clause) else {
            return false;
        };
        ocx.register_obligation(Obligation::new(tcx, cause.clone(), params, p));
    }
    matches!(
        ocx.evaluate_obligations_error_on_ambiguity(),
        TraitErrors::NoErrors
    ) && ocx.resolve_regions(caller, params, []).is_empty()
}

fn profile(tcx: TyCtxt<'_>, version: &str) -> String {
    let cg = &tcx.sess.opts.cg;
    format!(
        "\"rustc_version\":{},\"target_llvm\":{},\"target_data_layout\":{},\"cpu\":{},\"features\":{}",
        json_escape(version),
        json_escape(tcx.sess.target.llvm_target.as_ref()),
        json_escape(tcx.sess.target.data_layout.as_ref()),
        json_escape(cg.target_cpu.as_deref().unwrap_or_default()),
        json_escape(&cg.target_feature),
    )
}

fn extract_probe_calls<'tcx>(
    tcx: TyCtxt<'tcx>,
    req: &Request,
    rustc_version: &str,
) -> Result<String, String> {
    let mut local_fns: BTreeMap<String, LocalDefId> = BTreeMap::new();
    for child in tcx.module_children_local(CRATE_DEF_ID) {
        if let Res::Def(DefKind::Fn, did) = child.res
            && let Some(ldid) = did.as_local()
        {
            local_fns.insert(child.ident.name.as_str().to_owned(), ldid);
        }
    }

    let mut call_entries = Vec::with_capacity(req.items.len());

    for item in &req.items {
        let ldid = *local_fns
            .get(&item.probe_fn)
            .ok_or_else(|| format!("probe function `{}` not found in crate", item.probe_fn))?;
        let typeck = tcx.typeck(ldid);
        let mut found: Option<(DefId, ty::Binder<'tcx, ty::GenericArgs<'tcx>>)> = None;
        for (_, t) in typeck.node_types().items_in_stable_order() {
            if let ty::FnDef(did, args) = t.kind() {
                if found
                    .replace((did, args))
                    .is_some_and(|old| old != (did, args))
                {
                    return Err(format!(
                        "ambiguous callable in probe for {}",
                        item.public_path
                    ));
                }
            }
        }
        let (did, raw_args) = found.ok_or_else(|| {
            format!("no resolved FnDef found in probe `{}` for `{}`", item.probe_fn, item.public_path)
        })?;
        let args = raw_args.no_bound_vars().ok_or_else(|| {
            format!("generic arguments for `{}` contain bound vars", item.public_path)
        })?;

        let input = TypingEnv::fully_monomorphized_invalidating_rigid_aliases(tcx, args);
        let env = input.typing_env;
        // Keep explicit static lifetimes and instantiate each bound lifetime
        // with its own placeholder until ownership and provenance are decided.
        let (infcx, params) = tcx.infer_ctxt().build_with_typing_env(env);
        let ocx = ObligationCtxt::new(&infcx);
        let cause = ObligationCause::dummy();
        let args = ocx
            .deeply_normalize(&cause, params, input.value)
            .map_err(|e| format!("argument normalization failed for `{}`: {e:?}", item.public_path))?;
        let normalized_sig = ocx
            .deeply_normalize(&cause, params, tcx.fn_sig(did).instantiate(tcx, args))
            .map_err(|e| format!("normalization failed for `{}`: {e:?}", item.public_path))?;
        let normalized_sig = infcx.enter_forall(normalized_sig, |sig| sig);
        let result = normalized_sig.output();
        let is_unsafe = normalized_sig.safety().is_unsafe();
        let borrow_origin_json = compute_borrow_origin_json(tcx, normalized_sig.inputs(), result);

        let labels = tcx.fn_arg_idents(did);
        let scoped = normalized_sig
            .inputs()
            .iter()
            .any(|t| matches!(t.kind(), ty::Ref(r, _, _) if r.is_erased()))
            && accepts_loan(tcx, env, ldid, did, args);
        let params_json: Vec<_> = normalized_sig
            .inputs()
            .iter()
            .enumerate()
            .map(|(idx, param_ty)| {
                let label_json = labels
                    .get(idx)
                    .and_then(|opt| *opt)
                    .map_or_else(|| "null".to_owned(), |ident| json_escape(ident.name.as_str()));
                let req_static = matches!(param_ty.kind(), ty::Ref(r, _, _) if r.is_static() || r.is_erased() && !scoped);
                format!(
                    "{{\"index\":{idx},\"label\":{label_json},\"ty\":{},\"requires_static\":{req_static}}}",
                    classify_ty_json(tcx, env, *param_ty)
                )
            })
            .collect();

        // Ask rustc for <R as Future>::Output on the concrete return type.
        // Opaque, named and compiler-generated futures use this same path.
        let projected = tcx.lang_items().future_trait().and_then(|id| {
            infcx.type_implements_trait(id, [result], params).must_apply_modulo_regions()
                .then(|| tcx.lang_items().future_output())
                .flatten()
                .map(|output| Ty::new_projection(tcx, ty::IsRigid::No, output, [result]))
        });
        let mut owner_type_id = "null".to_owned();
        let return_ty_json = match projected {
            Some(output) => {
                let ty = ocx
                    .deeply_normalize(&cause, params, ty::Unnormalized::new_wip(output))
                    .map_err(|e| format!("cannot normalize Future::Output: {e:?}"))?;
                let probe = ocx
                    .deeply_normalize(&cause, params, tcx.fn_sig(ldid).instantiate_identity())
                    .map_err(|e| format!("cannot normalize owner type for {}: {e:?}", item.public_path))?;
                if let Some(&named) = infcx.enter_forall(probe, |sig| sig).inputs().first() {
                    let success = match ty.kind() {
                        ty::Adt(adt, args) if tcx.is_diagnostic_item(sym::Result, adt.did()) => args.type_at(0),
                        _ => ty,
                    };
                    if tcx.opt_associated_item(did).is_some() && named == success && retained(tcx, success) {
                        owner_type_id = json_escape(&format!("{:?}", tcx.type_id_hash(named)));
                    }
                }
                format!("{{\"Future\":{}}}", classify_ty_json(tcx, env, ty))
            }
            None => classify_ty_json(tcx, env, result),
        };

        let erased_args = tcx.erase_and_anonymize_regions(args);
        let instance = Instance::try_resolve(tcx, env, did, erased_args)
            .map_err(|e| format!("instance resolution failed for `{}`: {e:?}", item.public_path))?
            .ok_or_else(|| format!("no concrete instance resolved for `{}`", item.public_path))?;
        let abi_str = abi_json(tcx, instance)?;

        call_entries.push(format!(
            "{{\"probe_fn\":{},\"as_name\":{},\"public_path\":{},\"resolved_crate\":{},\"diagnostic_def_path\":{},\"def_path_hash\":{},\"owner_type_id\":{owner_type_id},\"is_unsafe\":{is_unsafe},\"params\":[{}],\"return_ty\":{return_ty_json},\"borrow_origin\":{borrow_origin_json},\"abi\":{abi_str}}}",
            json_escape(&item.probe_fn),
            json_escape(&item.as_name),
            json_escape(&item.public_path),
            json_escape(tcx.crate_name(did.krate).as_str()),
            json_escape(&tcx.def_path_str(did)),
            json_escape(&format!("{:?}", tcx.def_path_hash(did))),
            params_json.join(","),
        ));
    }

    Ok(format!(
        "{{{},\"has_panic_impl\":{},\"calls\":[{}]}}",
        profile(tcx, rustc_version),
        tcx.lang_items().panic_impl().is_some(),
        call_entries.join(","),
    ))
}

fn verify_wrappers<'tcx>(tcx: TyCtxt<'tcx>, rustc_version: &str) -> Result<String, String> {
    let mut entries = Vec::new();
    let mut children: Vec<_> = tcx.module_children_local(CRATE_DEF_ID).iter().collect();
    children.sort_by_key(|c| c.ident.name.as_str().to_owned());

    for child in children {
        let name = child.ident.name.as_str();
        if !name.starts_with("r2i_") {
            continue;
        }
        let Res::Def(DefKind::Fn, did) = child.res else {
            continue;
        };
        if !did.is_local() || tcx.generics_of(did).requires_monomorphization(tcx) {
            continue;
        }
        let inst = Instance::mono(tcx, did);
        // Internal helpers can share the prefix. Only the exact link symbol
        // supplies evidence for a required adapter entry.
        if tcx.symbol_name(inst).name != name {
            continue;
        }
        let abi_str = abi_json(tcx, inst)?;
        entries.push(format!(
            "{{\"symbol_name\":{},\"abi\":{abi_str}}}",
            json_escape(name),
        ));
    }

    Ok(format!(
        "{{{},\"wrappers\":[{}]}}",
        profile(tcx, rustc_version),
        entries.join(","),
    ))
}

struct ExtractorDriver {
    req: Request,
    rustc_version: String,
    output: Option<Result<String, String>>,
}

impl Callbacks for ExtractorDriver {
    fn after_analysis<'tcx>(&mut self, _compiler: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        let crate_name = tcx.crate_name(CRATE_DEF_ID.to_def_id().krate);
        if crate_name.as_str() != self.req.probe_crate {
            return Compilation::Continue;
        }
        // A dependency can share the wrapper's crate name. Only the
        // generated package whose archive we are building owns the report.
        if let Some(dir) = std::env::var_os("R2I_WRAPPER_DIR")
            && std::env::var_os("CARGO_MANIFEST_DIR")
                .and_then(|p| std::fs::canonicalize(p).ok())
                .as_deref()
                != Some(std::path::Path::new(&dir))
        {
            return Compilation::Continue;
        }
        self.output = Some(match self.req.mode {
            Mode::ProbeCalls => extract_probe_calls(tcx, &self.req, &self.rustc_version),
            Mode::VerifyWrappers => verify_wrappers(tcx, &self.rustc_version),
        });
        Compilation::Continue
    }
}

fn run_extract(args: &[String], req_path: &str) -> Result<ExitCode, String> {
    let out_path = std::env::var("R2I_EXTRACT_OUTPUT")
        .map_err(|_| "R2I_EXTRACT_OUTPUT must be set with R2I_EXTRACT_REQUEST".to_owned())?;
    let rustc_version = std::env::var("R2I_RUSTC_VERSION").unwrap_or_else(|_| "unknown".to_owned());
    let req_text = std::fs::read_to_string(req_path)
        .map_err(|e| format!("cannot read {req_path}: {e}"))?;
    let req = parse_request(&req_text).map_err(|e| format!("invalid request JSON: {e}"))?;
    let mut driver = ExtractorDriver { req, rustc_version, output: None };
    let code = rustc_driver::catch_with_exit_code(|| {
        rustc_driver::compiler_entrypoint(args, &mut driver)
    });
    if code == ExitCode::SUCCESS
        && let Some(res) = driver.output
    {
        let json = res.map_err(|e| format!("extraction error: {e}"))?;
        std::fs::write(&out_path, json).map_err(|e| format!("cannot write {out_path}: {e}"))?;
    }
    Ok(code)
}

fn main() -> ExitCode {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    if let Ok(sysroot) = std::env::var("RUST_SYSROOT")
        && !args.iter().any(|a| a == "--sysroot")
    {
        args.push("--sysroot".to_owned());
        args.push(sysroot);
    }
    match std::env::var("R2I_EXTRACT_REQUEST") {
        Ok(req_path) => match run_extract(&args, &req_path) {
            Ok(code) => code,
            Err(e) => {
                eprintln!("r2i-extract: {e}");
                ExitCode::FAILURE
            }
        },
        Err(_) => rustc_driver::catch_with_exit_code(|| {
            let mut passthrough = Passthrough;
            rustc_driver::compiler_entrypoint(&args, &mut passthrough)
        }),
    }
}

struct Passthrough;
impl Callbacks for Passthrough {}
