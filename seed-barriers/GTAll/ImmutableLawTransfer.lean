import GTAll.ImmutableStableFraction
import GTAll.CubicEndpointLimit
import GTAll.PhysicalSigns
namespace GTAll.ERCenter
open MeasureTheory Set Filter Topology Real
open Classical

/-- Transport the graph-universal bound to any experiment with the original
threshold marginal and the prescribed seed count, allowing arbitrary dependence. -/
theorem immutable_graph_sample_upper {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℕ) [IsProbabilityMeasure ν] (a : ℕ)
    (R : Ω → Fin n → ℕ) (S : Ω → Finset (Fin n)) (G : Ω → SimpleGraph (Fin n))
    (law : MeasurePreserving R P (Measure.pi fun _ : Fin n => ν)) (seeds : ∀ᵐ w ∂P,(S w).card≤a)
    (b : ℝ) :
    P.real {w | b≤((closure (G w) (R w) (S w)).card:ℝ)/n} ≤
    (Measure.pi fun _ : Fin n => ν).real {r | ∃ (g : SimpleGraph (Fin n)) (s : Finset (Fin n)),
      s.card≤a ∧ b≤((closure g r s).card:ℝ)/n} := by
  let E := {r : Fin n → ℕ | ∃ (g : SimpleGraph (Fin n)) (s : Finset (Fin n)),s.card≤a ∧ b≤((closure g r s).card:ℝ)/n}
  have le : {w | b≤((closure (G w) (R w) (S w)).card:ℝ)/n} ≤ᵐ[P] R ⁻¹' E := by
    filter_upwards [seeds] with w h using fun hi => ⟨G w,S w,h,hi⟩
  exact (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae le)).trans_eq
    (congrArg ENNReal.toReal (law.measure_preimage E.to_countable.measurableSet.nullMeasurableSet))

theorem immutable_two_sided_cost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : Ω → ℝ) {q ε b upper lower : ℝ} (gap : q-ε<b)
    (hi : P.real {w | q+ε≤T w}≤upper) (lo : P.real {w | T w<b}≤lower) :
    P.real {w | ε≤|T w-q|}≤upper+lower := by
  apply (measureReal_mono (μ:=P) (s₂:={w | q+ε≤T w}∪{w | T w<b}) ?_).trans
    ((measureReal_union_le ..).trans (add_le_add hi lo))
  intro w hw
  change ε≤|T w-q| at hw
  rcases le_abs.mp hw with h|h
  · exact Or.inl (by change q+ε≤T w;linarith only [h])
  · exact Or.inr (by change T w<b;linarith only [h,gap])

theorem stable_fraction_lower_endpoint {d : ℕ → ℝ} {β q : ℝ} (bp : 0<β) (bu : β≤1)
    (dg : Tendsto d atTop atTop) (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (μ n)]
    (rate : ∀ᶠ n in atTop,(μ n).real {true}=d n/n) (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)]
    (two : ∀ᶠ n in atTop,(ν n).real {2}=q) :
    Tendsto (fun n : ℕ => GTAll.Endpoints.endpointTwo ⌊β*n⌋₊ (ν n) (μ n)-(n:ℝ)^(-(1/3):ℝ)) atTop (𝓝 q) := by
  let B n := GTAll.Marks.binomLaw (Fin ⌊β*(n:ℕ)⌋₊) (μ n)
  letI (n : ℕ) : IsProbabilityMeasure (B n) := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  have zero : Tendsto (fun n => (B n).real {j | j<2}) atTop (𝓝 0) :=
    squeeze_zero' (.of_forall fun _ => measureReal_nonneg)
      (.of_forall fun n => measureReal_mono (μ:=B n) (show {j : ℕ | j<2}⊆{j | j<3} from fun _ hj => Nat.lt_trans hj (by decide)))
      (GTAll.CubicPassage.er_delta_eventually bp bu dg μ rate)
  have unit := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/3)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have lim := ((zero.const_sub 1).const_mul q).sub unit
  simp only [sub_zero,mul_one] at lim
  apply lim.congr'
  filter_upwards [two] with n h
  have comp : (B n).real (Ici 2)=1-(B n).real {j | j<2} := by
    rw [show Ici (2:ℕ)=({j | j<2}:Set ℕ)ᶜ by ext;simp,measureReal_compl (Set.to_countable _).measurableSet,measureReal_univ_eq_one]
  dsimp only [GTAll.Endpoints.endpointTwo,Function.comp_apply]
  rw [h,←comp]
end GTAll.ERCenter
