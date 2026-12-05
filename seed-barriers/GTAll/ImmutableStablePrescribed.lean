import GTAll.ImmutableStableER
import GTAll.FixedMarginPrescribed
namespace GTAll.ClockMargins
open GTAll.ERCenter GTAll.ERFixedMargin GTAll.Endpoints GTAll.GraphPorts GTAll.Clocks GTAll.Prescribed GTAll.TypedMargin MeasureTheory Filter Real Topology Set Finset
open Classical

noncomputable def stableListCenter {n : ℕ} (j : Fin n → ℕ) (ν : Measure ℕ) (c d : ℝ) :=
  let v := mean (fun i => ((j i:ℝ)-d)^2)/d
  ((c+1-v)/d+c*(v-1)/d^2)^2/(2*((ν.real {2}-ν.real {1})*(mean (fun i => ((j i).descFactorial 3:ℝ))/d)))

theorem stable_prescribed_lower_endpoint {d : ℕ → ℝ} {C β q : ℝ} (bp : 0<β) (bu : β<1)
    (dg : Tendsto d atTop atTop) (j : ∀ n,Fin n → ℕ) (deg : ∀ᶠ n in atTop,∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (two : ∀ᶠ n in atTop,(ν n).real {2}=q) :
    ∀ ε>0,∀ᶠ n : ℕ in atTop,q-ε<terminalTwo (j n) (fun _ => ν n) β-(n:ℝ)^(-(1/3):ℝ) := by
  intro ε ep
  have decay := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (β/4) (by positivity)).comp dg
  have exp0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (β/4) (by positivity)).comp dg
  have unit := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/3)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have total := ((exp0.add decay).const_mul 2).add unit
  simp only [Function.comp_def,rpow_zero,one_mul,rpow_one,add_zero,mul_zero] at total
  filter_upwards [dg.eventually (typed_shortfall_eventually C bp bu.le),deg,two,total.eventually (gt_mem_nhds ep),
    eventually_gt_atTop (0:ℕ)] with n th env law small hn
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  let μ := lifetime.map (expired (clockTime β))
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_map (expired_measurable _).aemeasurable
  have b := th n hn (j n) env (fun _ => ν n) μ (clock_beta_parameter bp.le bu).2
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel_left₀ _ np.ne'] at b
  change (ν n).real {2}-2*(1+d n)*exp (-(β/4*d n))≤terminalTwo (j n) (fun _ => ν n) β at b
  rw [law] at b
  simp only [neg_mul] at small
  linarith only [small,b]

set_option maxHeartbeats 800000 in
/-- Convergence in probability on the actual uniform simple graph of prescribed
degrees. The quantified port presentations cover every graphical list; constants
are uniform over legal presentations and all iid threshold laws as specified. -/
theorem actual_immutable_prescribed_fraction {c q γ C ξ : ℝ} (cp : 0<c) (qp : 0<q) (qu : q<1)
    (gp : 0<γ) (gu : γ≤1) (xp : 0<ξ) (d : ℕ → ℝ) (dg : Tendsto d atTop atTop)
    (sparse : Tendsto (fun n : ℕ => d n^7/n) atTop (𝓝 0)) (j : ∀ n,Fin n → ℕ)
    (avg : ∀ᶠ n in atTop,mean (fun i => (j n i:ℝ))=d n)
    (deg : ∀ᶠ n in atTop,∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (margin : ∀ᶠ n in atTop,ξ≤c+1-mean (fun i => ((j n i:ℝ)-d n)^2)/d n)
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)]
    (laws : ∀ᶠ n in atTop,(ν n).real {1}=(1-c/d n)/d n ∧ (ν n).real {2}=q ∧ (∀ᵐ z ∂ν n,z=1 ∨ z=2 ∨ z=n))
    (a : ℕ → ℕ) (thin : Tendsto (fun n : ℕ => (a n:ℝ)/n) atTop (𝓝 0))
    (high : ∀ᶠ n : ℕ in atTop,(1+γ)*n*stableListCenter (j n) (ν n) c (d n)≤a n) :
    ∀ ε>0,∀ η>0,∀ᶠ n : ℕ in atTop,∀ [Nonempty (Fin n)] (k : ℕ) [Nonempty (Fin (endCount k))]
      [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
      (idx : Fin (endCount k) ≃ (Σ i,Fin (j n i)))
      [Fintype (DegreeGraphs (fun e => (idx e).1))] [Nonempty (DegreeGraphs (fun e => (idx e).1))]
      [MeasurableSpace (DegreeGraphs (fun e => (idx e).1))] [DiscreteMeasurableSpace (DegreeGraphs (fun e => (idx e).1))]
      (ha : a n≤Fintype.card (Fin n)),
      (graphLaw (j n) (fun _ => ν n) idx (a n) ha).real
        {w | ε≤|((graphTerminal w.2.val w.1.2 w.1.1).card:ℝ)/n-q|}<η := by
  intro ε ep η hp
  let β := q/2
  have bp : 0<β := half_pos qp
  have bq : β<q := half_lt_self qp
  obtain ⟨B,K,c₀,_,kp,c₀p,thm⟩ := prescribed_fixed_margins c q γ β C ξ cp xp gp gu bp (bq.trans qu) bq d dg sparse
  have up := immutable_stable_upper_limit cp.le d dg ν a thin laws ε ep
  have low := stable_prescribed_lower_endpoint bp (bq.trans qu) dg j deg ν (laws.mono fun _ h => h.2.1) ε ep
  have lim := (passage_cost_tends_zero dg sparse 96 K c₀ c₀p kp.le).add (conditioned_endpoint_limits dg sparse).2
  have total := up.add lim
  simp only [add_zero] at total
  filter_upwards [thm,laws,avg,deg,margin,high,low,total.eventually (gt_mem_nhds hp),eventually_gt_atTop (2:ℕ)]
    with n th law av env hv hi room small hn
  intro _ k _ _ _ idx _ _ _ _ ha
  have nozero : (ν n).real {0}=0 := by
    have no : ∀ᵐ t ∂ν n,t≠0 := law.2.2.mono fun t h => by rcases h with h|h|h <;> omega
    rw [measureReal_def,show (ν n) {0}=0 from (by simpa only [not_not,Set.setOf_eq_eq_singleton] using ae_iff.mp no),ENNReal.toReal_zero]
  have res := th k (j n) (ν n) idx av env nozero law.1 law.2.1.ge hv
  have lowerN := (res (a n) ha).2 hi
  let U := seeds (V:=Fin n) (a n) ha
  let R := Measure.pi fun _ : Fin n => ν n
  let J := (PMF.uniformOfFintype (DegreeGraphs (fun e => (idx e).1))).toMeasure
  let P := graphLaw (j n) (fun _ => ν n) idx (a n) ha
  let T := fun w : (Finset (Fin n) × (Fin n → ℕ)) × DegreeGraphs (fun e => (idx e).1) => ((graphTerminal w.2.val w.1.2 w.1.1).card:ℝ)
  have fst : MeasurePreserving Prod.fst P (U.prod R) := ⟨measurable_fst,by simp [P,graphLaw,U,R]⟩
  have mR := (show MeasurePreserving Prod.snd (U.prod R) R from ⟨measurable_snd,by simp⟩).comp fst
  have mS := (show MeasurePreserving Prod.fst (U.prod R) U from ⟨measurable_fst,by simp⟩).comp fst
  have seed := mS.quasiMeasurePreserving.ae (seeds_card_ae (V:=Fin n) (a n) ha)
  have upperN := immutable_graph_sample_upper P (ν n) (a n) _ (fun w => w.1.1) (fun w => w.2.val) mR
    (seed.mono fun _ h => h.le) (q+ε)
  let l := terminalTwo (j n) (fun _ => ν n) β-(n:ℝ)^(-(1/3):ℝ)
  let cost := exp (96*d n^2)*(passageError K c₀ n (d n)+2*exp (-2*(n:ℝ)^(1/3:ℝ)))
  have lo : P.real {w | T w/n<l}≤cost := by
    apply (measureReal_mono (μ:=P) ?_).trans lowerN
    intro w hw;right;change T w/n<l at hw
    have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    dsimp only [l] at hw
    rw [←GTAll.CubicPassage.endpoint_fraction_scale np] at hw
    change T w<_
    apply (div_lt_div_iff_of_pos_right np).mp
    simpa only [sub_div,mul_div_cancel_left₀ _ np.ne'] using hw
  let A := {r : Fin n → ℕ | ∃ (g : SimpleGraph (Fin n)) (s : Finset (Fin n)),s.card≤a n ∧ q+ε≤((closure g r s).card:ℝ)/n}
  have hupper : P.real {w | q+ε≤T w/n}≤R.real A := by simpa only [T,R,A,graphTerminal,fin_closure_canonical] using upperN
  apply (immutable_two_sided_cost P (fun w => T w/n) (show q-ε<l from room) hupper lo).trans_lt
  simpa only [R,A,cost,passageError,mul_add,fin_closure_canonical] using small
end GTAll.ClockMargins
