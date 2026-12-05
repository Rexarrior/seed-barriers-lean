import GTAll.PrescribedPhysicalCellPrice
import GTAll.PrescribedFieldMeshUnion
namespace GTAll.Prescribed
open MeasureTheory Finset Set GTAll.Clocks GTAll.Path

private theorem original_field_bounded {n : ℕ} (j : Fin n → ℕ) (S : Finset (Fin n)) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (ω : ∀ i,(Fin (j i)→ℝ)×ℕ) :
    BddAbove (range (fun t => |ordinaryField j S ν t ω|)) := by
  refine ⟨∑ i,(j i:ℝ),?_⟩
  rintro _ ⟨t,rfl⟩
  unfold ordinaryField
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  by_cases seed : i∈S
  · simp [seed]
  · have m := (ordinary_mean_bounds (j i) ν t).2
    simp only [seed,if_false,ordinaryLoss]
    split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith only [m.1,m.2,Nat.cast_nonneg (α:=ℝ) (j i)]

/-- An explicit compact-time modulus estimate for the original field on
one realization of the clocks. It controls the supremum over all pairs
of nearby times, uniformly in the identities of the excluded seeds. -/
theorem original_brownian_mesh_price {n N : ℕ} (j : Fin n → ℕ) (S : Finset (Fin n)) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] {d K R ε : ℝ} (np : 0<(n:ℝ)) (dp : 0<d) (kp : 0<K)
    (Rp : 0<R) (ep : 0<ε) (Np : 0<N) (cap : ∀ i,(j i:ℝ)≤2*d) (thin : ν.real {1}*d≤1) :
    let a := brownianSeedUnit n K
    let u := brownianClockUnit n K
    let P := Measure.pi (fun i => clockRowLaw (j i) ν)
    let F ω t := ordinaryField j S ν (t*u) ω
    P.real {ω | ∃ s∈Icc 0 R,∃ t∈Icc 0 R,|t-s|≤R/N ∧ ε*(d*a)≤|F ω t-F ω s|} ≤
      (192/(ε/2)^4)*(64*R/a^2+256*R^2/N) := by
  intro a u P F
  have ap := (brownian_units np kp).1
  have up := (brownian_units np kp).2.1
  have posN : 0<(N:ℝ) := by exact_mod_cast Np
  let δ := R/N
  have δp : 0<δ := div_pos Rp posN
  let H ω (t : ℝ) := ordinaryField j S ν t ω
  let θ := (ε/2)*(d*a)
  have cover := mesh_pair_probability (μ:=P) H (original_field_bounded j S ν) Rp up Np (θ:=θ)
  have val : 2*θ=ε*(d*a) := by dsimp only [θ]; ring
  rw [val] at cover
  apply cover.trans
  let c := (192/(ε/2)^4)*(32*(2*δ)/a^2+64*(2*δ)^2)
  have cell (i : Fin N) := original_brownian_cell_price j S ν np dp kp
    (mul_nonneg (Nat.cast_nonneg i.val) δp.le) (show 0≤2*δ by positivity) (half_pos ep) cap thin
  apply (Finset.sum_le_sum (s:=univ) (fun i _ => (cell i : _≤c))).trans_eq
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  dsimp only [c,δ]
  field_simp [posN.ne',ap.ne',ep.ne']; ring
end GTAll.Prescribed
