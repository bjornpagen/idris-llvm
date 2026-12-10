<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# [Idris] A Chez program's launcher runs the program as its child

At Idris 2 main 708075dc (third_party/Idris2's gitlink, upstream main on
2026-11-03), a program built by the Chez backend is started by a shell
script, `build/exec/<name>`, written by `startChez` in
`src/Compiler/Scheme/Chez.idr`. Its last command runs the compiled program,
`<name>_app/<name>.so`, a `#!scheme --program` script, as a command of the
shell, not by `exec` (*read*). The shell forks the program, waits for it and
exits with its status, so the process a caller starts is the shell, and the
program is its child:

- the process's resources are the shell's: `/usr/bin/time -l` of a program
  that allocates 300 MB, started behind a shell that runs it as its child
  (`sh -c`), reports a peak memory footprint of 1.4 MB, the shell's
  (*measured*, 2026-11-03, arm64 macOS);
- a signal sent to that process alone (`kill PID`) reaches the shell, not
  the program, and the shell's default action ends the shell and leaves the
  program running without its parent (*read*: POSIX sh);
- a program killed by a signal is seen by its caller as a shell that
  exited normally with status 128 plus the signal's number (*read*: POSIX
  sh).

This repository runs such programs on the bootstrap host: the frontend
(`compiler/build/exec/idris-llvm-front`), the test runner
(`harness/build/exec/runtests`) and the dialect's generator
(`compiler/spec/build/exec/specgen`). What a measurement of one of them
reads is a shell's, and how one of them ends reaches its caller through a
shell.

## Reproduce

`Pid.idr` prints the id of its own process. Built by the stock Idris
(`idris2 -o pid Pid.idr`), started by a shell that prints its own id and
then replaces itself with the launcher,

```
$ sh -c 'echo $$; exec ./build/exec/pid'
```

prints two different ids: the second, the program's, is a child of the
first, the launcher's. Built by the toolchain's stock Idris, which carries
this patch, and run through its launcher and through the same launcher
with its last command's `exec` taken out (*measured*, 2026-11-04, arm64
macOS):

```
patched launcher:          54693, then 54693
the unpatched last command: 54715, then 54723
```

## Patch

`idris.patch`, against 708075dc (it touches only
`src/Compiler/Scheme/Chez.idr`, which no other patch touches): the
launcher's last command is `exec "$DIR/<target>" "$@"`. The shell sets the
environment as before and then becomes the program, so the program is the
process its caller started: its resources are measured as its own, a
signal sent to that process reaches it, and its exit status or its death
by a signal is what its caller sees. The command was the script's last,
so the shell did nothing after it that `exec` drops.

The same shape is in `ChezSep.idr`'s `startChez` (the `chez-sep`
backend) and in the Windows launchers (`startChezCmd`, `startChezWinSh`);
nothing of this repository builds with them, so they are left as they are.

The installed `idris2` itself is launched by a script that Idris's own
bootstrap writes with its first stage, which runs upstream's pre-generated
Scheme (`bootstrap/idris2_app/idris2.ss`), so it keeps the child: what
`.toolchain/idris2/bin/idris2` measures is a shell's, and its process is
`idris2_app/idris2.so`. Every program the installed `idris2` builds, the
three above among them, gets the patched launcher.

## Testing

`tests/upstream-idris-launcher-exec` builds `Pid.idr` with the stock Idris
and runs it as above: the two ids must be one id, the program the process
its caller started.

## When it goes

When the Idris pin carries an upstream change that makes the launcher exec
the program (the check then passes without the patch). Until then the
bootstrap applies the patch.

## Upstreaming plan

Nothing is sent: Idris takes no contribution written with generative AI
or a coding agent (upstream/README.md, **Idris**). Whether Bjorn reports
it, in their own words, is their call. The patch is carried for what the
stock Idris builds as this repository's bootstrap host and goes when the
pin moves past an upstream change that makes it unneeded.
