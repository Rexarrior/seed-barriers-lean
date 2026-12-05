import GTAll.TypedThreeAtomPopulation
namespace GTAll.TypedMargin
open Finset Filter Topology Real MeasureTheory GTAll.ERCenter GTAll.Prescribed

/-- On square mean degree m² the two actual assignments have the same mean
threshold law. The first has positive deficit c/d and the second has the
displayed negative leading term. The hypotheses only certify atom weights. -/
theorem actual_square_degree_assignments (N m : ℕ) (pop : 0<N) (mm : 2≤m) (c q : ℝ) (qn : 0≤q) :
    let d := (m:ℝ)^2
    let p := (1-c/d)/d
    let deg (i : Bool×Fin N) := if i.1 then m^2+m else m^2-m
    let one (i : Bool×Fin N) := if i.1 then 2*p else 0
    let ν₀ (_ : Bool×Fin N) := thresholdThreeAtoms p q
    let ν₁ (i : Bool×Fin N) := thresholdThreeAtoms (one i) q
    0≤p → 2*p+q≤1 →
    typedB deg d (fun i => thresholdCDF (ν₀ i))=c/d ∧
    typedB deg d (fun i => thresholdCDF (ν₁ i))=1-(1-c/d)*(1+2/(m:ℝ)-1/(m:ℝ)^3) ∧
    (2:ENNReal)⁻¹ • thresholdThreeAtoms (2*p) q+(2:ENNReal)⁻¹ • thresholdThreeAtoms 0 q=thresholdThreeAtoms p q := by
  intro d p deg one ν₀ ν₁ pn room
  have rq : p+q≤1 := by linarith only [pn,room]
  have valid i : 0≤one i ∧ one i+q≤1 := by
    dsimp only [one]; split
    · exact ⟨by positivity,room⟩
    · exact ⟨le_rfl,by linarith only [pn,room]⟩
  have pr₀ : ∀ i,IsProbabilityMeasure (ν₀ i) := fun _ => threshold_three_atoms_probability pn qn rq
  have pr₁ : ∀ i,IsProbabilityMeasure (ν₁ i) := fun i => threshold_three_atoms_probability (valid i).1 qn (valid i).2
  have a := threshold_three_atoms_masses pn qn rq
  have b i := threshold_three_atoms_masses (valid i).1 qn (valid i).2
  have eq₀ := (@weighted_atoms (Bool×Fin N) _ deg d ν₀ pr₀ (fun _ => a.1)).1
  have eq₁ := (@weighted_atoms (Bool×Fin N) _ deg d ν₁ pr₁ (fun i => (b i).1)).1
  have a1 (i) : (ν₀ i).real {1}=p := a.2.1
  have b1 (i) : (ν₁ i).real {1}=one i := (b i).2.1
  have ms : m≤m^2 := by nlinarith only [mm,Nat.zero_le ((m-1)^2)]
  have gap : 1≤m^2-m := by
    have h : m+1≤m^2 := by nlinarith only [mm,Nat.zero_le ((m-2)^2)]
    omega
  have fall (D : ℕ) (h : 1≤D) : ((D.descFactorial 2:ℕ):ℝ)=(D:ℝ)*(D-1) := by
    rw [Nat.descFactorial_succ,Nat.descFactorial_one,Nat.cast_mul,Nat.cast_sub h]; push_cast; ring
  have nz : (N:ℝ)≠0 := by exact_mod_cast pop.ne'
  have mz : (m:ℝ)≠0 := by exact_mod_cast (show m≠0 by omega)
  rw [eq₀,eq₁]
  simp only [a1,b1,Fintype.sum_prod_type,Fintype.sum_bool,one,deg,Bool.false_eq_true,if_false,if_true,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul,
    fall (m^2+m) (by omega),fall (m^2-m) gap,Nat.cast_sub ms,Nat.cast_add,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
  refine ⟨?_,?_,?_⟩
  · dsimp only [p,d]; field_simp; ring
  · dsimp only [p,d]; field_simp; ring
  · have mid := threshold_marginal_for_equal_classes (p:=p) (t:=p) (by linarith only [pn]) (by linarith only [pn]) qn
        (by linarith only [room]) (by linarith only [room,pn])
    simpa only [←two_mul,sub_self] using mid

theorem square_degree_negative_limit {s : ℕ → ℝ} (grow : Tendsto s atTop atTop) (c : ℝ) :
    let b n := 1-(1-c/(s n)^2)*(1+2/s n-1/(s n)^3)
    Tendsto (fun n => s n*b n) atTop (𝓝 (-2)) ∧ (∀ᶠ n in atTop,b n<0) := by
  intro b
  let h n := (s n)⁻¹
  have h0 : Tendsto h atTop (𝓝 0) := tendsto_inv_atTop_zero.comp grow
  have value := ((((tendsto_const_nhds (x:=(-2:ℝ))).add (h0.const_mul c)).add ((h0.pow 2).const_mul (1+2*c))).sub ((h0.pow 4).const_mul c))
  have nn : Tendsto (fun n => s n*b n) atTop (𝓝 (-2)) := by
    simp only [zero_pow (by decide : 2≠0),zero_pow (by decide : 4≠0),mul_zero,add_zero,sub_zero] at value
    apply value.congr'
    filter_upwards [grow.eventually_gt_atTop 0] with n sn
    dsimp only [h,b]; field_simp [sn.ne']; ring
  refine ⟨nn,?_⟩
  filter_upwards [nn.eventually (gt_mem_nhds (by norm_num : (-2:ℝ)<0)),grow.eventually_gt_atTop 0] with n h sp
  exact neg_of_mul_neg_right h sp.le
end GTAll.TypedMargin
