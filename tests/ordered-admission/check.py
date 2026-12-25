# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
"""Compare the ordered-admission executable's traces with the contract."""
from pathlib import Path
import errno, subprocess, sys

if not __debug__:
    sys.exit("contract assertions must be enabled")
exe = Path(sys.argv[1]).resolve(strict=True)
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
    **dict.fromkeys(("missing-address", "missing-empty", "missing-single", "missing-multi",
                    "after-close", "double-close"), "ordered domain is not open"),
    **dict.fromkeys(("late-width", "late-zero", "late-map", "late-empty"), "ordered call width differs from grant"),
    **dict.fromkeys(("late-equal", "late-far"), "ordered home outside admitted range"),
}
good = {"owner", "one", "two", "raw"}
seen = set()
for row in Path(__file__).with_name("cases.txt").read_text().splitlines():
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
    workers = int(name in ("two", "after-close", "deny-attach"))
    detach = workers - int(name == "deny-attach")
    calls = cells = 0
    if name == "owner":
        expected.append("owner result=37")
    elif name in ("one", "two"):
        expected += ["opened", "body", "address home=0 result=37"]
        if name == "two":
            expected.append("address home=1 result=38")
        batches = [(0, 0), (1, 0), (5, 4), (5, 1), (5, 0)]
        cells = sum(n for n, _ in batches)
        calls = 2 + workers + cells
        expected += [f"map rows={n} additional={k}" for n, k in batches]
        expected += ["address home=0 result=37", "closed"]
    elif name in spec:
        if name.startswith("late-") or name == "duplicate":
            expected.append("opened")
        if name in ("after-close", "double-close"):
            expected += ["opened", "closed"]
        code = errno.EINVAL if name == "deny-stack" else 0
        expected.append(f"refused {spec[name]} errno={code}")
    expected.append(f"multi={workers} entries={workers} attach={workers} detach={detach} "
                    f"leaves={workers} calls={calls} cells={cells} live=0")
    assert lines[1:] == expected, (name, lines[1:], expected)
    print(f"{name} rc={run.returncode} {lines[-1]}")
assert seen == set(spec) | good
print(f"PASS {len(seen)} cases, {len(good)} successes, {len(spec)} refusals")
