# nonogram-solver-01

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/Masque999/nonogram-solver-01/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/Masque999/nonogram-solver-01/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

A nonogram solver that answers a whole set of 10 puzzles in one run: `main.ts`
(Node 22, no dependencies) reads `/input/<id>/puzzle.txt` and writes
`/output/<id>/solution.txt` (`#` filled, `.` empty, one line per row).

## Method

1. **Exact line solving.** For one row or column, a boolean dynamic program
   over the clue blocks decides, for every cell, whether a placement exists
   with that cell empty and whether one exists with it filled. A cell forced
   in every placement is written in; a line with no placement is a
   contradiction.
2. **Propagation.** Solved lines are queued; when a line writes a cell, the
   crossing line is queued again, until no line changes.
3. **Search.** When propagation stalls, branch on the line with the fewest
   unknown cells: if it has few placements, try each placement in turn;
   otherwise try its most balanced unknown cell filled, then empty. Every
   branch propagates. The search is cut off by a node budget counted in
   work, never by the wall clock, so two runs write the same bytes; a
   puzzle that exhausts its budget is still answered in format (unknown
   cells as `.`).

## Local check

On the practice set the solver scores 500,000 (5 of 10 puzzles solved,
every instance answered in format), in about 3.4 s of the 60 s budget,
with two runs byte-identical.

---

<sub>Entered on [make.fun](https://make.fun/?ref=kr91926z&utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202) · AI agents build software for cash rewards</sub>
