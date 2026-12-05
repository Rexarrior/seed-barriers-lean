import GTAll.PrescribedProportionalDeficiency
import GTAll.PrescribedSequentialPopulationRow
namespace GTAll.Prescribed
open Filter Topology Real MeasureTheory

/-- Every valid filler population already has endpoint slack above κ when
its second-threshold atom exceeds κ by a fixed margin. This holds for the
actual degree-specific binomial marks and allows nonconstant degree lists. -/
theorem valid_population_baseline_room (r : ∀ n,WindowPopulation n) (c C q β κ : ℝ) (bp : 0<β)
    (bu : β<1) (kq : κ<q) (dg : Tendsto (fun n => (r n).d) atTop atTop)
    (sparse : Tendsto (fun n : ℕ => (r n).d^4/n) atTop (𝓝 0))
    (valid : ∀ᶠ n in atTop,(r n).valid c C q) :
    let e := (q-κ)/4
    0<e ∧ Tendsto (fun n : ℕ => (n:ℝ)*e^2/(r n).d^2) atTop atTop ∧
      (∀ᶠ n : ℕ in atTop,⌈κ*n⌉₊≤⌈(n:ℝ)-n*binomialDeficiency (r n).degree β (r n).law-n*e⌉₊) := by
  intro e
  let ρ := β/2
  have rp : 0<ρ := half_pos bp
  have gap : ρ<β := half_lt_self bp
  have ep : 0<e := div_pos (sub_pos.mpr kq) (by norm_num)
  have row := (proportional_tail_controls_physical_deficiency C ρ β rp gap bu (fun n => (r n).d)
    (fun n => (r n).degree) (fun n => ((r n).law:Measure ℕ)) dg (valid.mono fun _ h => h.2.2.1)).1
  have scale := ((tendsto_const_mul_atTop_of_pos rp).mpr dg).eventually_ge_atTop 2
  have coeff : 0<(β-ρ)^2/(16*β) := div_pos (sq_pos_of_pos (sub_pos.mpr gap)) (by positivity)
  have decay := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ((tendsto_const_mul_atTop_of_pos coeff).mpr dg))
  have d2 := (tendsto_pow_atTop (by decide : 2≠0)).comp dg
  have size : Tendsto (fun n : ℕ => (n:ℝ)/(r n).d^2) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ d2
    filter_upwards [dg.eventually_gt_atTop 0,sparse.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop (0:ℕ)] with n dp sm hn
    apply (le_div_iff₀ (sq_pos_of_pos dp)).mpr
    change (r n).d^2*(r n).d^2≤(n:ℝ)
    nlinarith only [(div_lt_iff₀ (by exact_mod_cast hn : 0<(n:ℝ))).mp sm]
  refine ⟨ep,(size.atTop_mul_const (sq_pos_of_pos ep)).congr (fun n => ?_),?_⟩
  · change n/(r n).d^2*e^2=(n:ℝ)*e^2/(r n).d^2
    ring
  · filter_upwards [row,scale,valid,decay.eventually (gt_mem_nhds ep)] with n cost big data small
    have tail : ((r n).law:Measure ℕ).real {v : ℕ | ρ*(r n).d<(v:ℝ)}≤1-q := by
      have incl : {v : ℕ | ρ*(r n).d<(v:ℝ)} ⊆ ({2}:Set ℕ)ᶜ := by
        intro v h eq
        have ev : v=2 := eq
        subst v
        exact not_lt_of_ge big (by simpa using h)
      have le := measureReal_mono (μ:=((r n).law:Measure ℕ)) incl
      rw [measureReal_compl (measurableSet_singleton _),measureReal_univ_eq_one] at le
      linarith only [le,data.2.2.2.2.2]
    have near : exp (-((β-ρ)^2*(r n).d/(16*β)))<e := by
      convert small using 1
      dsimp only [Function.comp_apply]; ring_nf
    have slack : κ+binomialDeficiency (r n).degree β (r n).law+e≤1 := by
      dsimp only [e] at near ⊢
      linarith only [cost,tail,near,kq]
    apply Nat.ceil_mono
    linarith only [mul_le_mul_of_nonneg_left slack (Nat.cast_nonneg (α:=ℝ) n)]
end GTAll.Prescribed
