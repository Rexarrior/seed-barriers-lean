# Minimum four-neighbour percolating sets in Hamming balls of the hypercube

Reproducibility materials for [Aleksandr Rodionov’s paper on alphaXiv](https://www.alphaxiv.org/abs/2612.four-neighbour-hypercube-percolation).

## Radius-eight construction

The manuscript proves the localization result by induction. Run the finite checks used in that proof from this directory with Python 3.10 or later (standard library only).

```sh
python3 anc/verify-localization.py
```

The three address layouts take 9, 60 and 64 rounds. The 21-seed patch takes 85 rounds.

## Unrestricted minimum

The Lean archive proves the exact minimum without a radius constraint. It pins Lean and mathlib separately from the seed-barriers project. With elan installed, run the following from this directory.

```sh
unzip anc/hypercube-four-neighbours-lean.zip
cd hypercube-four-neighbours-lean
lake exe cache get
lake build
lake env lean Audit.lean
```
