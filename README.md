# Nonogram Solver — exact DP + belief-propagation search

[![make.fun](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/c/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/usb-star001/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/c/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/usb-star001/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/c/nonogram-solver-01-run-20261202)

A nonogram (paint-by-numbers) solver in a single `main.ts` (plain JavaScript,
Node 22, stdlib only), solving all 10 puzzles of a set inside the 60-second
wall:

- Exact forward/backward-DP line solver with constraint propagation over a
  dirty queue (forced filled/empty cells, contradiction detection).
- Fully probing when propagation stalls, then work-budgeted backtracking.
- Loopy belief propagation over the line constraints: cavity-corrected
  marginals guide agreement decimation and branch choice, which is what
  cracks the dense 60–70 puzzles that line logic alone cannot finish.
- Deterministic — no clock, no randomness; every budget is counted in work
  units, so two runs write identical bytes. Every finished grid is verified
  against all row and column clues before it is written; an unsolved puzzle
  still gets a valid-format grid (unknowns as empty), so all 10 instances
  are always answered.

Practice set: 1,000,000 (10/10 solved). Run locally with
`MAKEFUN_INPUT_DIR=<input> MAKEFUN_OUTPUT_DIR=<out> node main.ts`.
