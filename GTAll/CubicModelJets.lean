import GTAll.CubicTheorem
import GTAll.TypedJets
import GTAll.PoissonResponse
import GTAll.ERThresholdLaw

namespace GTAll.CubicPassage
open GTAll.CubicFold GTAll.Rows GTAll.ERCenter GTAll.Clocks GTAll.Prescribed Set Finset
set_option autoImplicit false

theorem interval_jets (F : ℝ → ℝ) {T d : ℝ} (tp : 0<T) (dp : 0<d) (j : ℕ) (sm : ContDiff ℝ j F) :
    EqOn (der j T d F) (iteratedDeriv j F) (I T d) := by
  intro x hx
  unfold der I
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin,iteratedDeriv_eq_iteratedFDeriv,
    iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc (show 0<T/d^2 by positivity)) sm.contDiffAt hx]

/-- Exact conversion between the global derivative coefficients in the graph
    theorem and the restricted jet used by the analytical fold on a closed interval. -/
theorem fold_from_jets {F : ℝ → ℝ} {T d C : ℝ} (tp : 0<T) (dp : 0<d)
    (smooth : ∀ j : ℕ,ContDiff ℝ j F) (mono : MonotoneOn F (I T d)) (zero : F 0=0)
    (fourth : ∀ x∈I T d,|iteratedDeriv 4 F x|≤C*d^4) :
    Data T d (d*(1-deriv F 0)) (iteratedDeriv 2 F 0/d) (iteratedDeriv 3 F 0/d^3) C F := by
  have z : (0:ℝ)∈I T d := ⟨le_rfl,by positivity⟩
  exact ⟨tp,dp,(smooth 4).contDiffOn,mono,zero,by rw [interval_jets F tp dp 1 (smooth _) z,iteratedDeriv_one],
    by rw [interval_jets F tp dp 2 (smooth _) z],by rw [interval_jets F tp dp 3 (smooth _) z],
    fun x hx => (interval_jets F tp dp 4 (smooth _) hx) ▸ fourth x hx⟩

theorem poisson_fold_data {T d : ℝ} (tp : 0<T) (dp : 0<d) (g : ℕ → ℝ) (hg : ∀ j,g j∈Set.Icc 0 1)
    (zero : g 0=0) (mg : Monotone g) :
    let F := fun z => GTAll.ERCenter.response g (d*z)
    Data T d (d*(1-deriv F 0)) (iteratedDeriv 2 F 0/d) (iteratedDeriv 3 F 0/d^3) 16 F := by
  have bdd (j : ℕ) : |g j|≤1 := by rw [abs_of_nonneg (hg j).1]; exact (hg j).2
  let F := fun z => GTAll.ERCenter.response g (d*z)
  have smooth := GTAll.ERCenter.response_smooth bdd d
  have mono : MonotoneOn F (I T d) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (smooth 1).continuous.continuousOn ((smooth 1).differentiable le_rfl).differentiableOn
    intro z zh
    have zpos := ((interior_subset zh : z∈I T d).1)
    have low := GTAll.ERCenter.response_range (fun i => sub_nonneg.mpr (mg (Nat.le_succ i)))
      (fun i => (show delta g i≤1 by dsimp [delta]; linarith [(hg (i+1)).2,(hg i).1])) (mul_nonneg dp.le zpos)
    change 0≤deriv (fun y => GTAll.ERCenter.response g (d*y)) z
    rw [←iteratedDeriv_one,GTAll.ERCenter.response_iterated bdd d 1]
    simpa only [pow_one,Function.iterate_one] using mul_nonneg dp.le low.1
  apply fold_from_jets tp dp smooth mono (by simp [F,GTAll.ERCenter.response_zero,zero])
  intro z hz
  convert GTAll.ERCenter.response_derivative_bound bdd dp.le hz.1 4 using 1; ring

theorem prescribed_fold_data {V : Type*} [Fintype V] [Nonempty V] (degree : V → ℕ) {d T : ℝ}
    (tp : 0<T) (dp : 0<d) (length : T≤d^2) (avg : mean (fun i => (degree i:ℝ))=d)
    (pos : ∀ i,0<degree i) (env : ∀ i,(degree i:ℝ)≤2*d)
    (g : ℕ → ℝ) (zero : g 0=0) (hg : ∀ j,g j∈Set.Icc 0 1) (mg : Monotone g) :
    let F := GTAll.Prescribed.response degree d g
    Data T d (d*(1-deriv F 0)) (iteratedDeriv 2 F 0/d) (iteratedDeriv 3 F 0/d^3) 256 F := by
  have interval : I T d⊆Set.Icc 0 1 := fun z hz => ⟨hz.1,hz.2.trans ((div_le_one (pow_pos dp 2)).mpr length)⟩
  obtain ⟨f0,mono,_⟩ := probability_properties dp avg pos zero hg mg
  apply fold_from_jets tp dp (fun j => GTAll.Prescribed.response_smooth degree d g j) (mono.mono interval) f0
  intro z hz
  have weights := weight_sum dp avg
  rw [iterated_response]
  have bdd (j : ℕ) : |g j|≤1 := by rw [abs_of_nonneg (hg j).1]; exact (hg j).2
  have db (j : ℕ) : |(delta^[4] g) j|≤16 := by convert abs_delta bdd 4 j using 1; norm_num
  have row (i : V) : |bin z (degree i-1-4) (delta^[4] g)|≤16 := abs_le.mpr
    (bin_range (interval hz).1 (interval hz).2 _ (fun j => (abs_le.mp (db j)).1) (fun j => (abs_le.mp (db j)).2))
  have term (i : V) : |weight degree d i*((degree i-1).descFactorial 4:ℝ)*bin z (degree i-1-4) (delta^[4] g)|≤weight degree d i*(256*d^4) := by
    have wi : 0≤weight degree d i := by dsimp [weight]; positivity
    have pow : ((degree i-1).descFactorial 4:ℝ)≤(2*d)^4 := by
      apply le_trans _ (pow_le_pow_left₀ (by positivity : 0≤(degree i:ℝ)) (env i) 4)
      exact_mod_cast (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
    rw [abs_mul,abs_mul,abs_of_nonneg wi,abs_of_nonneg (Nat.cast_nonneg _),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ wi
    convert mul_le_mul pow (row i) (abs_nonneg _) (pow_nonneg (by linarith) _) using 1; ring
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => term i)).trans_eq (by rw [←sum_mul,weights,one_mul]))
end GTAll.CubicPassage
