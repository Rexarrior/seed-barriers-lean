import GTAll.ImmutableLawTransfer
import GTAll.FMIndependent
import GTAll.QuenchedFiniteClosurePresentation
namespace GTAll.ERFixedMargin
open GTAll.ERCenter GTAll.Marks GTAll.Endpoints GTAll.Clocks GTAll.ClockMargins MeasureTheory Filter Real Topology Set
open Classical

set_option maxHeartbeats 600000 in
/-- In the actual independent-edge graph with uniformly sampled private seeds,
the supercritical closure fraction for the law supported on {1,2,n} tends to q. -/
theorem actual_immutable_er_fraction {c q γ : ℝ} (cp : 0<c) (qp : 0<q) (qu : q<1) (gp : 0<γ)
    (d : ℕ → ℝ) (dg : Tendsto d atTop atTop) (tiny : Tendsto (fun n : ℕ => d n^5/n) atTop (𝓝 0))
    [∀ n : ℕ,MeasurableSpace (Finset (Fin n))] [∀ n : ℕ,DiscreteMeasurableSpace (Finset (Fin n))]
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (μ n)]
    (rate : ∀ᶠ n : ℕ in atTop,(μ n).real {true}=d n/n)
    (laws : ∀ᶠ n in atTop,(ν n).real {1}=(1-c/d n)/d n ∧ (ν n).real {2}=q ∧ (∀ᵐ z ∂ν n,z=1 ∨ z=2 ∨ z=n))
    (a : ℕ → ℕ) (ad : ∀ n,a n≤n) (thin : Tendsto (fun n : ℕ => (a n:ℝ)/n) atTop (𝓝 0))
    (high : ∀ᶠ n : ℕ in atTop,(1+γ)*n*(c^2/(2*((ν n).real {2}-(ν n).real {1})*d n^4))≤a n) :
    ∀ ε>0,Tendsto (fun n : ℕ =>
      let P := (seeds (V:=Fin n) (a n) (by simpa using ad n)).prod
        ((Measure.pi fun _ : Fin n => ν n).prod (innovationLaw n (Fin n) (μ n)))
      P.real {w | ε≤|((closure (graph w.2.2.1) w.2.1 w.1).card:ℝ)/n-q|}) atTop (𝓝 0) := by
  intro ε ep
  let β := q/2
  have bp : 0<β := half_pos qp
  have bq : β<q := half_lt_self qp
  obtain ⟨B,C,_,_,bound⟩ := independent_edges c q γ β cp qp gp bp bq d dg tiny
  have low := stable_fraction_lower_endpoint bp (bq.trans qu).le dg μ rate ν (laws.mono fun _ h => h.2.1)
  have upper := immutable_stable_upper_limit cp.le d dg ν a thin laws ε ep
  have nt : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have decay := tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp nt |>.const_mul_atTop (by norm_num : (0:ℝ)<2))
  have err := (tiny.const_mul C).add (decay.const_mul 2)
  simp only [mul_zero,add_zero,Function.comp_def] at err
  have sum := upper.add err
  rw [add_zero] at sum
  apply squeeze_zero' (.of_forall fun _ => measureReal_nonneg) _ sum
  filter_upwards [bound,rate,laws,high,eventually_gt_atTop (2:ℕ),low.eventually (lt_mem_nhds (show q-ε<q by linarith))] with n th r law ah hn room
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have nozero : (ν n).real {0}=0 := by
    have no : ∀ᵐ k ∂ν n,k≠0 := law.2.2.mono fun k h => by rcases h with h|h|h <;> omega
    rw [measureReal_def,show (ν n) {0}=0 from (by simpa only [not_not,Set.setOf_eq_eq_singleton] using ae_iff.mp no),ENNReal.toReal_zero]
  let U := seeds (V:=Fin n) (a n) (by simpa using ad n)
  let R := Measure.pi fun _ : Fin n => ν n
  let J := innovationLaw n (Fin n) (μ n)
  let P := U.prod (R.prod J)
  let T := fun w : Finset (Fin n) × ((Fin n → ℕ) × Innovations n (Fin n)) => ((closure (graph w.2.2.1) w.2.1 w.1).card:ℝ)
  have mR : MeasurePreserving (fun w : Finset (Fin n) × ((Fin n → ℕ) × Innovations n (Fin n)) => w.2.1) P R :=
    (show MeasurePreserving Prod.fst (R.prod J) R from ⟨measurable_fst,by simp⟩).comp
      (show MeasurePreserving Prod.snd P (R.prod J) from ⟨measurable_snd,by simp [P]⟩)
  have mS : MeasurePreserving Prod.fst P U := ⟨measurable_fst,by simp [P]⟩
  have seed := mS.quasiMeasurePreserving.ae (seeds_card_ae (V:=Fin n) (a n) (by simpa using ad n))
  have upperN := immutable_graph_sample_upper P (ν n) (a n) _ Prod.fst (fun w => graph w.2.2.1) mR
    (seed.mono fun _ h => h.le) (q+ε)
  have lowerN := (th (ν n) nozero law.1 law.2.1.ge (μ n) r (a n) (ad n)).2 ah
  let l := endpointTwo ⌊β*n⌋₊ (ν n) (μ n)-(n:ℝ)^(-(1/3):ℝ)
  have price : P.real {w | T w/n<l}≤C*d n^5/n+2*exp (-2*(n:ℝ)^(1/3:ℝ)) := by
    apply (measureReal_mono (μ:=P) ?_).trans lowerN
    intro w hw;right;change T w/n<l at hw
    dsimp only [l] at hw
    rw [←GTAll.CubicPassage.endpoint_fraction_scale np] at hw
    change T w<_
    apply (div_lt_div_iff_of_pos_right np).mp
    simpa only [sub_div,mul_div_cancel_left₀ _ np.ne'] using hw
  let A := {r : Fin n → ℕ | ∃ (g : SimpleGraph (Fin n)) (s : Finset (Fin n)),s.card≤a n ∧ q+ε≤((closure g r s).card:ℝ)/n}
  have hi : P.real {w | q+ε≤T w/n}≤R.real A := by simpa only [T,R,A,fin_closure_canonical] using upperN
  have res := immutable_two_sided_cost P (fun w => T w/n) (show q-ε<l from room) hi price
  apply res.trans_eq
  simp only [R,A,Function.comp_apply,neg_mul,mul_div_assoc,fin_closure_canonical]
end GTAll.ERFixedMargin
