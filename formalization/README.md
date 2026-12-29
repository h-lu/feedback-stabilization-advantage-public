# Lean formalization

Pinned to Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
The 16 groups under FeedbackRates contain independent Challenge (frozen statement)
and Solution modules. The Challenge placeholders are intentional; do not import
them as proofs. Statement.lean is the frozen source catalogue, not a proof.
The 89 distinct target declarations have passed local type correspondence,
LeanChecker, ConRon and NanoDa as recorded in verification/targets.tsv and
verification/groups.tsv. Only propext, Classical.choice and Quot.sound occur
among their axioms. All 16 groups (89 distinct targets) have also passed the protected official
mechanical preflight, with Con-Ron and NanoDa acceptance. See
[official-preflight.tsv](verification/official-preflight.tsv) for exact source
commits, run links and mechanical-report hashes. The two repaired groups use the
same frozen theorem statements, and their local exported proof objects are
byte-identical before and after the compatibility repair. The historic local
`groups.tsv` records the original local stage; the separate official receipt map
records the subsequent protected results. No Palomar registry entry is claimed.
CI rebuilds the actual Solution module of each group and independently audits
every target's axiom set using Lean.

Run from this directory with the pinned toolchain:
```sh
lake exe cache get
python3 check.py Rates
python3 check.py Arithmetic
```
To check another group, use its name in verification/groups.tsv.
The complete source tree is covered by verification/sources.sha256.
This release includes reused, licensed proof sources; attribution and respective
licenses are in NOTICE and third-party/four-exponentials/.
