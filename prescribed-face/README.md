# Bootstrap percolation on the hypercube from an initially infected face

This companion uses Lean 4.33.1 and the OMA vertex dynamics from the adjacent hypercube paper. Run these commands in this directory with the pinned Lean toolchain and unzip available.

```sh
mkdir -p .lake/packages
unzip -n ../hypercube-four-neighbours/anc/hypercube-four-neighbours-lean.zip -d .lake/packages
lake exe cache get
lake build
lake env lean Audit.lean
```

The two public theorems are `Hypercube.PrescribedFace.three` and `Hypercube.PrescribedFace.four`. Their expanded types appear in [Audit.lean](Audit.lean).

## Mathematical model

[Basic.lean](PrescribedFace/Basic.lean) defines the paid set as a set of vertices disjoint from the face. The infection starts with the union of those sets. The face consists of all words whose last k coordinates vanish. The low n bits are the internal coordinates. The minimum uses the cardinality of the paid set. The lemma `H_attained` gives a minimizing set for every threshold and every dimension.

[Distance.lean](PrescribedFace/Distance.lean) proves that the exterior weight is the least Hamming distance to a vertex of the face.

At threshold three the classification covers every pair of nonnegative dimensions. The second conjunct gives a minimizing set with at least two nonzero exterior coordinates at each paid site in codimension three for n ≥ 2. At threshold four the one-seed intervals apply in residues 1 and 2 modulo eight starting at n ≥ 3. The other six residue classes attain the lower bound. The three exceptional starting values are 7, 7 and 11.

## Proofs

- [Rank.lean](PrescribedFace/Rank.lean), [RankCount.lean](PrescribedFace/RankCount.lean), [Layers.lean](PrescribedFace/Layers.lean) and [Lower.lean](PrescribedFace/Lower.lean) prove the relative polynomial bound and count the seeds required in each singleton layer.
- [Certificate.lean](PrescribedFace/Certificate.lean) verifies integer-address infection times by induction in the ordinary vertex dynamics. The threshold-three starts and two-axis patches are in [ThreeBases.lean](PrescribedFace/ThreeBases.lean), [ThreePatches.lean](PrescribedFace/ThreePatches.lean) and [OneData.lean](PrescribedFace/OneData.lean).
- [Product.lean](PrescribedFace/Product.lean) identifies closure under distinct active neighbours with eventual infection. [Slab.lean](PrescribedFace/Slab.lean), [Codimension.lean](PrescribedFace/Codimension.lean) and [ThreeResidues.lean](PrescribedFace/ThreeResidues.lean) handle gluing and placement. [Three.lean](PrescribedFace/Three.lean) combines the inductions.
- [FourBases.lean](PrescribedFace/FourBases.lean) contains four-neighbour rank certificates. [EvenBases.lean](PrescribedFace/EvenBases.lean) imports the earlier four marked starts. [Eight.lean](PrescribedFace/Eight.lean) and [EightBound.lean](PrescribedFace/EightBound.lean) extend the two-star construction to any inner three-neighbour set, using the earlier 21-site patch. [Four.lean](PrescribedFace/Four.lean) proves the residue-class induction.
- [SquareChecks.lean](PrescribedFace/SquareChecks.lean), [SquareData.lean](PrescribedFace/SquareData.lean) and [Square.lean](PrescribedFace/Square.lean) give a separate obstruction proof for the free square in the five-cube. Every percolating set hits each nonempty mask in which every vertex has fewer than four neighbours outside. Split the five-cube into two four-cubes. The half with the free square needs at least eight initially infected vertices and the other needs six. The kernel enumerates the masks attaining these bounds and checks an unhit obstruction for every candidate pair. Thus at least fifteen vertices must be infected initially, of which four belong to the free face. The eleven-site list supplies the reverse bound.
- [SmallCases.lean](PrescribedFace/SmallCases.lean) gives each exceptional equality. [PrescribedFace.lean](PrescribedFace.lean) exports both main theorems without hypotheses.

The finite tables are witness data. Lean checks the initial sites, infection orders, obstruction masks and exhaustive classifications by kernel reduction. Building and auditing requires no generator or external solver.

## Python certificates

Run `python3 anc/verify.py` from this directory with Python 3.10 or later to reproduce the manuscript's finite checks independently of Lean.
