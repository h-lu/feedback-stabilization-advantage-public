# Lean formalization

Pinned to Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
The 16 groups under FeedbackRates contain independent Challenge (frozen statement)
and Solution modules. The Challenge placeholders are intentional; do not import
them as proofs. Statement.lean is the frozen source catalogue, not a proof.
The 89 distinct target declarations have passed local type correspondence,
LeanChecker, ConRon and NanoDa as recorded in verification/targets.tsv and
verification/groups.tsv. Only propext, Classical.choice and Quot.sound occur
among their axioms. No protected Comparator acceptance or Palomar registration
is claimed. CI rebuilds the actual Solution module of each group and independently
audits every target's axiom set using Lean.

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
