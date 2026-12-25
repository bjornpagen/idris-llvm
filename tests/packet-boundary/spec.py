# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
"""Independent byte contract, indexed in shortlex order including the empty word."""
from itertools import product
from pathlib import Path
import sys


def words():
    for size in range(6):
        for word in product("01", repeat=size):
            yield "".join(word)
    yield from ("10" * 3, "01" * 4 + "0", "10" * 8 + "1", "10" * 32)


def flip(word):
    return word.translate(str.maketrans("01", "10"))


def row(key, word):
    first, second = (word + "--")[:2]
    split = first + ":" + word[1:] if word else "E"
    copy = flip(word)
    nested = "/" + "/".join([word, copy, word, word])
    fields = [key, str(len(word)), first, second, split, word, copy, word, word, word, nested]
    return ("|".join(fields) + "\n").encode("ascii")


def mutations(xs):
    return xs[::-1], xs[1:2] + xs[:1] + xs[2:], flip(xs)


def compare(label, want, got):
    if want != got:
        offset = next(i for i in range(max(len(want), len(got))) if want[i:i+1] != got[i:i+1])
        raise SystemExit(f"{label} at byte {offset} expected {want[offset:offset+50]!r}, got {got[offset:offset+50]!r}")


keys = list(words())
spec = b"".join(row(xs, xs) for xs in keys)
if len(sys.argv) == 1:
    sys.stdout.buffer.write(spec)
else:
    _, expected, actual, controls = sys.argv
    compare("reference drift", spec, Path(expected).read_bytes())
    compare("package trace", spec, Path(actual).read_bytes())
    probes = Path(controls).read_bytes()
    compare("wrong-view behavior", b"".join(row(xs, ys) for xs in keys for ys in mutations(xs)), probes)
    print(f"original {len(keys)} rows, {sum(map(len, keys))} positions, {len(spec)} bytes")
    for offset, name in enumerate(("reverse", "swap", "invert")):
        seen = probes.splitlines(keepends=True)[offset::3]
        bad = [xs for xs, got in zip(keys, seen) if row(xs, xs) != got]
        if not bad:
            raise SystemExit(f"undetected {name}")
        print(f"{name} differs on {len(bad)} rows, first {bad[0]!r}")
