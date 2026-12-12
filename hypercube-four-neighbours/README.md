# Minimum four-neighbour percolating sets in Hamming balls of the hypercube

Reproducibility materials for [Aleksandr Rodionov’s paper on alphaXiv](https://www.alphaxiv.org/abs/2612.four-neighbour-hypercube-percolation).

## Lean proofs of localization and synchronous time

Run these commands from this directory using the pinned Lean 4.33.1 toolchain.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean TimeAudit.lean
```

[Hypercube.Time.localization_time](Hypercube/UniformTime.lean) gives one constant C for all dimensions d ≥ 6 and all prescribed centres: d − 3 ≤ t(d) ≤ t₈(d) ≤ d + C. Both times minimize the number of synchronous rounds among percolating sets of minimum cardinality. The second additionally requires every seed to lie within distance eight of the centre.

[TimeAudit.lean](TimeAudit.lean) lists the checked declarations, including t(6) = 6, equality of localized and unrestricted times through dimension ten, and 11 ≤ t(11) ≤ t₈(11) ≤ 77. The [kernel audit output](anc/time-signatures-axioms.txt) records their axiom dependencies.

## Radius-eight construction

The manuscript proves the localization result by induction. Run the finite checks used in that proof from this directory with Python 3.10 or later (standard library only).

```sh
python3 anc/verify-localization.py
```

The three address layouts take 9, 60 and 64 rounds. The 21-seed patch takes 85 rounds.

## Archived proof of the unrestricted minimum

The Lean archive proves the exact minimum without a radius constraint. It pins Lean and mathlib separately from the seed-barriers project. With elan installed, run the following from this directory.

```sh
unzip anc/hypercube-four-neighbours-lean.zip
cd hypercube-four-neighbours-lean
lake exe cache get
lake build
lake env lean Audit.lean
```
