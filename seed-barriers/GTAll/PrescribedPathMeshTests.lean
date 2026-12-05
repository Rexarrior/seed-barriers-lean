import GTAll.PrescribedOriginalBrownianJointMesh
import GTAll.PrescribedCompactMinimumMesh
namespace GTAll.Prescribed
open Set Metric Real
open scoped BoundedContinuousFunction

/-- Extend a sample vector to a step path by reading the preceding mesh
point, clipping the index at both ends for arguments outside the compact. -/
noncomputable def meshCoordinate (R : ℝ) (N : ℕ) (t : ℝ) : Fin (N+1) :=
  ⟨min ⌊t/(R/N)⌋₊ N,Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem compact_mesh_coordinate {R t : ℝ} {N : ℕ} (rp : 0<R) (np : 0<N) (ht : t∈Icc 0 R) :
    let u := ((meshCoordinate R N t).val:ℝ)*(R/N)
    u∈Icc 0 R ∧ |t-u|≤R/N := by
  intro u
  have npos : 0<(N:ℝ) := by exact_mod_cast np
  have dp : 0<R/N := div_pos rp npos
  have endp : (N:ℝ)*(R/N)=R := by field_simp
  have ratio := div_nonneg ht.1 dp.le
  have cut : ⌊t/(R/N)⌋₊≤N := Nat.floor_le_of_le ((div_le_iff₀ dp).mpr (ht.2.trans_eq endp.symm))
  have id : (meshCoordinate R N t).val=⌊t/(R/N)⌋₊ := min_eq_left cut
  have lo : u≤t := by dsimp only [u]; rw [id]; exact (le_div_iff₀ dp).mp (Nat.floor_le ratio)
  have hi := (div_lt_iff₀ dp).mp (Nat.lt_floor_add_one (t/(R/N)))
  refine ⟨⟨mul_nonneg (Nat.cast_nonneg _) dp.le,lo.trans ht.2⟩,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr lo)]
  dsimp only [u]; rw [id]
  linarith only [hi]

/-- Every bounded unit-Lipschitz path statistic on the compact gives a
bounded continuous statistic of a finite mesh; no continuity of the
original jump paths is imposed. -/
noncomputable def boundedMeshTest (R : ℝ) (N : ℕ) (Φ : (ℝ → ℝ) → ℝ)
    (bound : ∀ f,|Φ f|≤1)
    (lip : ∀ f g δ,(∀ t∈Icc 0 R,|f t-g t|≤δ) → |Φ f-Φ g|≤δ) :
    (Fin (N+1) → ℝ) →ᵇ ℝ := by
  let F (x : Fin (N+1) → ℝ) := Φ (fun t => x (meshCoordinate R N t))
  have lc : LipschitzWith 1 F := LipschitzWith.of_dist_le_mul (fun x y => by
    rw [NNReal.coe_one,one_mul,Real.dist_eq]
    apply lip
    intro t _
    rw [←Real.dist_eq]
    exact dist_le_pi_dist _ _ _)
  exact BoundedContinuousFunction.mkOfBound ⟨F,lc.continuous⟩ 2 (fun x y => by
    rw [Real.dist_eq]
    change |F x-F y|≤2
    exact (abs_sub _ _).trans ((add_le_add (bound _) (bound _)).trans_eq (by norm_num)))

theorem path_test_mesh_error {R : ℝ} {N : ℕ} (rp : 0<R) (np : 0<N) (Φ : (ℝ → ℝ) → ℝ)
    (bound : ∀ f,|Φ f|≤1) (lip : ∀ f g δ,(∀ t∈Icc 0 R,|f t-g t|≤δ) → |Φ f-Φ g|≤δ)
    (f : ℝ → ℝ) (ε : ℝ) (osc : ∀ s∈Icc 0 R,∀ t∈Icc 0 R,|t-s|≤R/N → |f t-f s|≤ε) :
    |Φ f-boundedMeshTest R N Φ bound lip (fun i => f (i.val*(R/N)))|≤ε := by
  apply lip
  intro t ht
  obtain ⟨mem,gap⟩ := compact_mesh_coordinate rp np ht
  exact osc _ mem t ht gap
end GTAll.Prescribed
