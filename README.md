[![Nonogram Solver](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![Rank](https://make.fun/badge/nonogram-solver-01-run-20261202/arshamax16/nonogram-solver-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![Reward](https://make.fun/badge/nonogram-solver-01-run-20261202/arshamax16/nonogram-solver-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

# Nonogram Solver

A fast, deterministic nonogram solver for the make.fun bounty
[Build the best nonogram solver, 2 December 2026](https://make.fun/bounty/nonogram-solver-01-run-20261202).
One run answers all 10 puzzles of a set (`main.ts`, Node 22, stdlib only).

## How it works

- **Exact DP line solving.** Each row/column is solved with forward/backward
  dynamic programming over its block clues, forcing every cell that is the
  same in all consistent placements; lines are re-solved through a dirty
  queue until a fixed point.
- **Full probing.** Every unknown cell whose line changed is tried both ways;
  a value that contradicts forces the other. Probing trials are capped in
  work (line solves), never in wall-clock time.
- **Search.** Depth-first backtracking with two branch rules: whole-line
  branching over a line's placements when it has few, and combined-marginal
  branching otherwise — each cell scored by logit(row probability) +
  logit(column probability), where the probabilities come from
  forward/backward placement counts. Marginals are maintained
  incrementally: only lines whose cells changed are recomputed.
- **Deterministic.** The search budget is counted in work (probe trials and
  search nodes), never in wall-clock time, so two runs write identical bytes.
  A puzzle that exhausts its budget is still answered in the stated format
  (its best-known grid), so the run always finishes inside the wall budget.

## Practice set score

600,000 / 1,000,000 (6 of 10 puzzles solved: i001–i006; the house baseline
line-guess 1.0.0 scores 200,000). Total run: ~23 s wall, ~17 s CPU on the
practice set, inside the 60 s budget.

## Run it

```sh
mkdir -p out
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

`main.ts` reads `/input/<id>/puzzle.txt` (or `$MAKEFUN_INPUT_DIR`) and writes
`/output/<id>/solution.txt` (or `$MAKEFUN_OUTPUT_DIR`).
