import GTAll.PathMesh
namespace GTAll.Path
open Set

/-- A uniform oscillation bound on one mesh spacing controls the error
in the minimum. No continuity or pre-existing lower bound on the path
is required, so the estimate also applies to the physical jump field. -/
theorem compact_minimum_vs_uniform_mesh (f : ℝ → ℝ) {R ε : ℝ} {N : ℕ}
    (rp : 0<R) (np : 0<N)
    (osc : ∀ s∈Icc 0 R,∀ t∈Icc 0 R,|t-s|≤R/N → |f t-f s|≤ε) :
    let a (i : Fin (N+1)) := (i.val:ℝ)*(R/N)
    let g := sInf (Set.range (fun i => f (a i)))
    g-ε≤sInf (f '' Icc 0 R) ∧ sInf (f '' Icc 0 R)≤g := by
  intro a g
  let δ := R/N
  have npos : 0<(N:ℝ) := by exact_mod_cast np
  have dp : 0<δ := div_pos rp npos
  have endpoint : (N:ℝ)*δ=R := by dsimp only [δ]; field_simp [npos.ne']
  have mem (i : Fin (N+1)) : a i∈Icc 0 R := by
    have le : (i.val:ℝ)≤N := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    exact ⟨mul_nonneg (Nat.cast_nonneg _) dp.le,(mul_le_mul_of_nonneg_right le dp.le).trans_eq endpoint⟩
  have meshLower (i : Fin (N+1)) : g≤f (a i) :=
    csInf_le (Set.finite_range _).bddBelow ⟨i,rfl⟩
  have lower (t : ℝ) (ht : t∈Icc 0 R) : g-ε≤f t := by
    have ratio : 0≤t/δ := div_nonneg ht.1 dp.le
    have inRange : t/δ≤(N:ℝ) := (div_le_iff₀ dp).mpr (ht.2.trans_eq endpoint.symm)
    let i : Fin (N+1) := ⟨⌊t/δ⌋₊,Nat.lt_succ_of_le (by
      exact_mod_cast (Nat.floor_le ratio).trans inRange)⟩
    have low : a i≤t := (le_div_iff₀ dp).mp (Nat.floor_le ratio)
    have hi := (div_lt_iff₀ dp).mp (Nat.lt_floor_add_one (t/δ))
    change t<((i.val:ℝ)+1)*δ at hi
    have gap : |t-a i|≤δ := by
      rw [abs_of_nonneg (sub_nonneg.mpr low)]
      change t-i.val*δ≤δ
      linarith only [hi]
    have h := (abs_le.mp (osc (a i) (mem i) t ht gap)).1
    linarith only [h,meshLower i]
  have lb : g-ε∈lowerBounds (f '' Icc 0 R) := by
    rintro _ ⟨t,ht,rfl⟩
    exact lower t ht
  refine ⟨le_csInf ((Set.nonempty_Icc.mpr rp.le).image f) lb,le_csInf (Set.range_nonempty _) ?_⟩
  rintro _ ⟨i,rfl⟩
  exact csInf_le ⟨g-ε,lb⟩ ⟨a i,mem i,rfl⟩
end GTAll.Path
