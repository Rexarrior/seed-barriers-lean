import GTAll.CubicGraphDegreeList
import GTAll.PrescribedWindowEndpointTolerance

namespace GTAll.Prescribed
open Filter Topology Real Finset MeasureTheory GTAll.ClockMargins GTAll.Clocks GTAll.Endpoints

/-- The actual common success probability at the accessible endpoint gives
the printed two-hit binomial shortfall, with an explicit uniform constant.
The rounded macroscopic target is eventually below the Hoeffding cutoff. -/
theorem endpoint_target_below_count {d : ℕ → ℝ} {C β κ q : ℝ} (bp : 0<β) (bu : β<1)
    (kn : 0≤κ) (kq : κ<q) (dg : Tendsto d atTop atTop)
    (sparse : Tendsto (fun n : ℕ => (d n)^4/n) atTop (𝓝 0))
    (j : ∀ n,Fin n → ℕ) (degree : ∀ᶠ n in atTop,∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (two : ∀ᶠ n in atTop,q≤(ν n).real {2}) :
    let δ (n : ℕ) := (∑ i,(marksLaw (j n i) (clockTime β)).real {v | v<2})/n
    let e (n : ℕ) := (((d n)^2+log ((n:ℝ)+2))/n)^(1/4:ℝ)
    (∀ᶠ n : ℕ in atTop,δ n≤2*(1+d n)*exp (-(β/4*d n))) ∧ Tendsto δ atTop (𝓝 0) ∧
      (∀ᶠ n : ℕ in atTop,0<e n ∧ (⌈κ*n⌉₊:ℝ)≤n*(ν n).real {2}*(1-δ n)-n*e n) ∧
      Tendsto (fun n : ℕ => exp (96*(d n)^2-n/(d n)^2)+2*exp (96*(d n)^2-2*n*(e n)^2)) atTop (𝓝 0) := by
  intro δ e
  have non (n : ℕ) : 0≤δ n := div_nonneg (sum_nonneg (fun _ _ => measureReal_nonneg)) (Nat.cast_nonneg _)
  let μ := lifetime.map (expired (clockTime β))
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_map (expired_measurable _).aemeasurable
  letI (k : ℕ) : IsProbabilityMeasure (marksLaw k (clockTime β)) := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  have bound : ∀ᶠ n : ℕ in atTop,δ n≤2*(1+d n)*exp (-(β/4*d n)) := by
    filter_upwards [dg.eventually (degree_band C),degree,eventually_gt_atTop (0:ℕ)] with n bd env nz
    have np : 0<(n:ℝ) := by exact_mod_cast nz
    have sums := sum_le_sum (s:=univ) (fun i _ => degree_fewer_two bp bu.le bd.1 (j n i)
      (bd.2 _ (env i)).1 (bd.2 _ (env i)).2 μ (clock_beta_parameter bp.le bu).2)
    apply (div_le_iff₀ np).mpr
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm (n:ℝ)] using sums
  have lim := GTAll.CubicPassage.prescribed_delta_eventually bp bu dg j degree
  have dl : Tendsto δ atTop (𝓝 0) := squeeze_zero' (.of_forall non) (.of_forall (fun n =>
    div_le_div_of_nonneg_right (sum_le_sum (fun i _ => measureReal_mono (μ:=marksLaw (j n i) (clockTime β))
      (show {v : ℕ | v<2}⊆{v | v<3} from fun _ hv => Nat.lt_trans hv (by decide)))) (Nat.cast_nonneg n))) lim
  have tol := prescribed_endpoint_tolerance dg sparse
  let gap := (q-κ)/4
  have gp : 0<gap := div_pos (sub_pos.mpr kq) (by norm_num)
  have ns : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have room : ∀ᶠ n : ℕ in atTop,0<e n ∧ (⌈κ*n⌉₊:ℝ)≤n*(ν n).real {2}*(1-δ n)-n*e n := by
    filter_upwards [two,dl.eventually (gt_mem_nhds gp),tol.1.eventually (gt_mem_nhds gp),
      ns.eventually_ge_atTop (1/gap),eventually_gt_atTop (0:ℕ)] with n atom small tiny ng nz
    have np : 0<(n:ℝ) := by exact_mod_cast nz
    have logs := log_pos (by linarith only [np] : 1<(n:ℝ)+2)
    have ep : 0<e n := rpow_pos_of_pos (div_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) logs) np) _
    have a1 : (ν n).real {2}≤1 := (measureReal_mono (Set.subset_univ _)).trans_eq measureReal_univ_eq_one
    have shrink := mul_le_of_le_one_left (non n) a1
    have scale : κ+gap≤(ν n).real {2}*(1-δ n)-e n := by
      dsimp only [gap] at small tiny ⊢
      nlinarith only [atom,small,tiny,shrink,kq]
    have rnd := Nat.ceil_lt_add_one (mul_nonneg kn np.le)
    have unit := (div_le_iff₀ gp).mp ng
    refine ⟨ep,?_⟩
    nlinarith only [rnd,unit,mul_le_mul_of_nonneg_left scale np.le]
  have grow := (tendsto_pow_atTop (by decide : 2≠0)).comp dg
  have early : Tendsto (fun n : ℕ => exp (96*(d n)^2-n/(d n)^2)) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall (fun _ => exp_nonneg _)) _ (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp grow))
    filter_upwards [sparse.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/97)),
      dg.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)] with n small dp nz
    have np : 0<(n:ℝ) := by exact_mod_cast nz
    have step := (div_lt_iff₀ np).mp small
    have cost : 97*(d n)^2≤n/(d n)^2 := (le_div_iff₀ (sq_pos_of_pos dp)).mpr (by nlinarith only [step])
    exact exp_le_exp.mpr (show 96*(d n)^2-n/(d n)^2≤ -(d n)^2 by linarith only [cost])
  exact ⟨bound,dl,room,by simpa only [zero_add] using early.add tol.2⟩
end GTAll.Prescribed
