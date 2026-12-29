# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen

def _stage_transition_impl(settings, attr):
    _ = settings
    return {"//bazel/settings:compiler_stage": attr.target_stage}

stage_transition = transition(
    implementation = _stage_transition_impl,
    inputs = [],
    outputs = ["//bazel/settings:compiler_stage"],
)

def _runtime_mode_transition_impl(settings, attr):
    _ = settings
    return {"//bazel/settings:runtime_mode": attr.target_runtime_mode}

runtime_mode_transition = transition(
    implementation = _runtime_mode_transition_impl,
    inputs = [],
    outputs = ["//bazel/settings:runtime_mode"],
)
