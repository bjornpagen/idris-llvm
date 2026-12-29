# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
"""Compare the ordered-admission executable's traces with the contract."""
from pathlib import Path
from itertools import product
import errno, os, subprocess, sys, tempfile

if not __debug__:
    sys.exit("contract assertions must be enabled")
here = Path(__file__).resolve().parent
work = tempfile.TemporaryDirectory()
subprocess.run(["sh", "-euc", '''. "$root/tools/toolchain.sh"; RUSTC=$(project_rustc)
export RUSTC CARGO_HOME="$toolchain/cargo" RUSTFLAGS=-Dwarnings
"${RUSTC%/*}/cargo" build -q --release --frozen --manifest-path "$1/Cargo.toml" --target-dir "$2"''',
    "sh", here, work.name], env={**os.environ, "root": str(here.parents[1])}, check=True, timeout=120)
exe = Path(work.name, "release/controls")
# 0 requests, 1 closes, and n maps n - 2 rows. Whatever holds the domain,
# its leaf's own call is refused before it does anything.
busy = {f"busy-{o}-{i}": max(0, o - 2) for o, i in product((0, 3, 5), (0, 1, 2, 3, 5))}
spec = {
    "zero": "zero ordered width",
    "no-grant": "missing ordered domain grant",
    **dict.fromkeys(("small-grant", "large-grant"), "ordered width differs from grant"),
    **dict.fromkeys(("equal", "far", "max"), "ordered home outside requested width"),
    "capacity": "requested width exceeds the permitted physical core count",
    "zero-stack": "missing ordered worker stack bound",
    "deny-stack": "invalid worker stack size",
    "deny-attach": "worker initialization failed",
    "no-entry": "missing ordered worker entry",
    "no-slot": "missing ordered domain slot",
    "duplicate": "ordered domain already open",
    "duplicate-slot": "ordered domain already open",
    **dict.fromkeys(("missing-address", "missing-empty", "missing-single", "missing-multi",
                    "after-close", "double-close"), "ordered domain is not open"),
    **dict.fromkeys(("late-width", "late-zero", "late-map", "late-empty"), "ordered call width differs from grant"),
    **dict.fromkeys(busy, "ordered domain is busy"),
    **dict.fromkeys(("late-equal", "late-far"), "ordered home outside admitted range"),
}
good = {"one", "two", "overlap"}
seen = set()
rows = (here / "cases.txt").read_text().splitlines()
for row in rows + [f"{name} busy 1 1 0 {name[5]} {name[7]}" for name in busy]:
    name, *args = row.split()
    assert name not in seen
    seen.add(name)
    run = subprocess.run([exe, *args], timeout=30, capture_output=True, text=True)
    assert run.returncode == (0 if name in good else 1), (name, run)
    assert not run.stderr, (name, run.stderr)
    lines = run.stdout.splitlines()
    assert lines[0] == f"input {args[0]} grant={args[1]} width={args[2]} greatest={args[3]}", (name, lines)
    expected = []
    # One primary, one worker at width two. Denied initialization returns
    # without acquiring a worker-local heap, so there is nothing to detach.
    workers = int(name in ("two", "overlap", "after-close", "deny-attach"))
    detach = workers - int(name == "deny-attach")
    calls, cells = 0, busy.get(name, 0)
    live = cells + 2 if name in busy else 0  # with the holder's dispatcher and pieces
    if name in ("one", "two"):
        expected += ["opened", "body", "address home=0 result=37"]
        if name == "two":
            expected.append("address home=1 result=38")
        batches = [(0, 0), (1, 0), (5, 4), (5, 1), (5, 0)]
        cells = sum(n for n, _ in batches)
        calls = 5 + workers + cells
        for n, k in batches:
            expected += ["address home=0 result=37"] * (n == 5) + [f"map rows={n} additional={k}"]
        expected += ["address home=0 result=37", "closed"]
    elif name == "overlap":
        cells, calls = 1, 4
        expected += ["opened", "map rows=1 additional=0"]
        expected += [f"address home={home} result={37 + home}" for home in (0, 1, 0)]
    elif name in spec:
        if name.startswith(("late-", "busy-", "duplicate")):
            expected.append("opened")
        if name in ("after-close", "double-close"):
            expected += ["opened", "closed"]
        code = errno.EINVAL if name == "deny-stack" else 0
        expected.append(f"refused {spec[name]} errno={code}")
    expected.append(f"multi={workers} entries={workers} attach={workers} detach={detach} "
                    f"leaves={workers} calls={calls} cells={cells} live={live}")
    assert lines[1:] == expected, (name, lines[1:], expected)
    print(f"{name} rc={run.returncode} {lines[-1]}")
assert seen == set(spec) | good
print(f"PASS {len(seen)} cases, {len(good)} successes, {len(spec)} refusals")
