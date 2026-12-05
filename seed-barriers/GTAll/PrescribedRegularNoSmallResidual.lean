import GTAll.PrescribedRegularFullClosureScales
namespace GTAll.Prescribed
open Finset MeasureTheory Real Filter Topology GTAll.GraphPorts GTAll.Pairing GTAll.Enumeration
open Classical

/-- Direct probabilistic completion on the actual uniform simple
regular graph. With probability tending to one, every capped threshold
assignment and every seed set whose closure misses at most r_n vertices
misses none. This proof uses the configuration count, not a random
spectral-gap assumption. -/
theorem original_uniform_regular_no_small_residual (D : ℕ → ℕ) (r : ℕ → ℝ) (ε : ℝ)
    (ep : 0<ε) (eu : ε<1) (dg : Tendsto (fun n => (D n:ℝ)) atTop atTop)
    (sparse : Tendsto (fun n : ℕ => (D n:ℝ)^2/n) atTop (𝓝 0))
    (small : Tendsto (fun n : ℕ => r n/n) atTop (𝓝 0))
    [∀ n,Fintype (DegreeGraphs (Prod.fst : Fin n × Fin (D n) → Fin n))]
    [∀ n,Nonempty (DegreeGraphs (Prod.fst : Fin n × Fin (D n) → Fin n))]
    [∀ n,MeasurableSpace (DegreeGraphs (Prod.fst : Fin n × Fin (D n) → Fin n))]
    [∀ n,DiscreteMeasurableSpace (DegreeGraphs (Prod.fst : Fin n × Fin (D n) → Fin n))] :
    let Q n := (PMF.uniformOfFintype (DegreeGraphs (Prod.fst : Fin n × Fin (D n) → Fin n))).toMeasure
    let cap n := ⌊(1-ε)*(D n:ℝ)⌋₊
    let bad (n : ℕ) := {G : DegreeGraphs (Prod.fst : Fin n × Fin (D n) → Fin n) |
      ∃ R : Fin n → ℕ,(∀ x,R x≤cap n) ∧ ∃ S : Finset (Fin n),
        (GTAll.closure G.val R S)ᶜ.Nonempty ∧ ((GTAll.closure G.val R S)ᶜ.card:ℝ)≤r n}
    (∀ᶠ n : ℕ in atTop,(Q n).real (bad n)≤((n:ℝ)+1)/(n:ℝ)^3) ∧
      Tendsto (fun n => (Q n).real (bad n)) atTop (𝓝 0) := by
  classical
  intro Q cap bad
  have bound : ∀ᶠ n : ℕ in atTop,(Q n).real (bad n)≤((n:ℝ)+1)/(n:ℝ)^3 := by
    filter_upwards [regular_residual_uniform_scales D r ep eu dg sparse small] with n good
    obtain ⟨np,dp,sp,root,large,cp,wide,grows,ent⟩ := good
    let d := D n
    let owner : Fin n × Fin d → Fin n := Prod.fst
    haveI : Nonempty (Perfect (Fin n × Fin d)) := by
      let G := Classical.choice (inferInstance : Nonempty (DegreeGraphs owner))
      have card := fiber_card owner G.val (fun i => by
        rw [←SimpleGraph.card_neighborSet_eq_degree,←Nat.card_eq_fintype_card]; exact G.property i)
      have poss : 0<Nat.card (Fiber owner G.val) := card.symm ▸ Finset.prod_pos (fun j _ => Nat.factorial_pos _)
      obtain ⟨f⟩ := (Nat.card_pos_iff.mp poss).1
      exact ⟨⟨f.val,f.property.1⟩⟩
    let F := (range (n+1)).filter fun (m : ℕ) => ε*d≤(m:ℝ) ∧ (m:ℝ)≤r n
    have lower : ε*d≤((d+1-cap n:ℕ):ℝ) := by
      have capbd : (cap n:ℝ)≤(1-ε)*d := Nat.floor_le (mul_nonneg (sub_nonneg.mpr eu.le) (Nat.cast_nonneg _))
      have caple : cap n≤d := by exact_mod_cast capbd.trans (by nlinarith only [mul_nonneg ep.le (Nat.cast_nonneg (α:=ℝ) d)] : (1-ε)*(d:ℝ)≤d)
      rw [Nat.cast_sub (by omega : cap n≤d+1),Nat.cast_add,Nat.cast_one]
      linarith only [capbd]
    have cover : bad n⊆⋃ m∈F,regularResidualAt n d (cap n) m := by
      intro G h
      obtain ⟨R,hard,S,non,few⟩ := h
      let m := (GTAll.closure G.val R S)ᶜ.card
      have msize : m≤n := by simpa only [Fintype.card_fin] using card_le_univ (GTAll.closure G.val R S)ᶜ
      have seen : G∈regularResidualAt n d (cap n) m := ⟨R,hard,S,non,rfl⟩
      have possible := original_regular_residual_minimum_size n d (cap n) m G seen
      exact Set.mem_iUnion.mpr ⟨m,Set.mem_iUnion.mpr ⟨mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le msize),lower.trans (Nat.cast_le.mpr possible),few⟩,seen⟩⟩
    have dpos : 0<(d:ℝ) := by exact_mod_cast dp
    have each (m : ℕ) (hm : m∈F) : (Q n).real (regularResidualAt n d (cap n) m)≤exp (-3*log n) := by
      obtain ⟨range,bottom,rem⟩ := mem_filter.mp hm
      have mn := Nat.le_of_lt_succ (mem_range.mp range)
      have mp : 0<m := by exact_mod_cast (mul_pos ep dpos).trans_le bottom
      obtain ⟨sl,cost⟩ := ent m mp rem
      exact (uniform_regular_residual_exponent n d m ε ep eu dp mp mn sp large cp cost).trans
        (large_regular_entropy_dominates np dpos ep eu.le root bottom sl wide grows)
    have pay := (measureReal_mono (μ:=Q n) cover).trans ((measureReal_biUnion_finset_le F _).trans (sum_le_sum each))
    simp only [sum_const,nsmul_eq_mul] at pay
    have mcount : F.card≤n+1 := (card_le_card (filter_subset ..)).trans_eq (card_range _)
    have exponent : exp (-3*log n)=((n:ℝ)^3)⁻¹ := by
      rw [show (-3:ℝ)*log n= -((3:ℕ)*log n) by norm_num,exp_neg,exp_nat_mul,exp_log (zero_lt_one.trans np)]
    exact pay.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr mcount) (exp_pos _).le).trans_eq
      (by rw [exponent,Nat.cast_add,Nat.cast_one,div_eq_mul_inv]))
  refine ⟨bound,?_⟩
  have inv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have lim := (inv.pow 2).add (inv.pow 3)
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add] at lim
  apply squeeze_zero' (.of_forall fun _ => measureReal_nonneg) _ lim
  filter_upwards [bound,eventually_gt_atTop (0:ℕ)] with n good positive
  apply good.trans_eq
  have nz : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr positive.ne'
  field_simp
  ring
end GTAll.Prescribed
