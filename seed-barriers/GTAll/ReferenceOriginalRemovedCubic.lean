import GTAll.ReferenceMissingCubicTail
import GTAll.ReferenceEnvironmentData

namespace GTAll.Quenched
open Finset Filter Topology MeasureTheory GTAll.Marks GTAll.Clocks Classical

local instance lossSeedSpace (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance lossSeedDiscrete (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- Under the original graph, labels and an environment-dependent uniform
exact-size seed sample, the removed cubic component mass is o_P(nd²) for
every budget of order n/d⁴ with high probability. The graph-band indicator
is removed using the actual first-atom slack on that same environment. -/
theorem adaptive_seeded_cubic_vanishes {d : ℕ → ℝ} {c qmin K : ℝ} (cp : 0<c) (qp : 0<qmin) (Kn : 0≤K)
    (pos : ∀ᶠ n in atTop,0<d n)
    (low : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (high : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (μ n)]
    (label : ∀ᶠ n in atTop,(ν n).real {1}=(1-c/d n)/d n) (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n)
    (two : ∀ᶠ n in atTop,qmin≤(ν n).real {2})
    (k : ∀ n,∀ r : Fin n → ℕ,SimpleGraph (Ordinary r) → ℕ) (kn : ∀ n r H,k n r H≤n) :
    let P := referenceEnvironmentLaw ν μ
    let H (n : ℕ) (z : ReferenceInput n) := (graph z.2).induce {v | z.1 v=1}
    let b (i : EnvironmentPoint) := k i.1 i.2.1 (H i.1 i.2)
    let U (n : ℕ) (z : ReferenceInput n) := seeds (V:=Fin n) (k n z.1 (H n z))
        (by simpa only [Fintype.card_fin] using kn n z.1 (H n z))
    let T (n : ℕ) (z : ReferenceInput n) (S : Finset (Fin n)) :=
      ∑ v : (H n z).ConnectedComponent,if S∈seedHit (ordinaryBlock z.1 (H n z) v) then
        ((ordinaryBlock z.1 (H n z) v).card:ℝ)^3 else 0
    (∀ᶠ i : EnvironmentPoint in environmentFilter P,(b i:ℝ)≤K*i.1/(d i.1)^4) →
    ∀ ε>0,Tendsto (fun n : ℕ => ∫ z,(U n z).real {S | ε*n*(d n)^2≤T n z S} ∂P n) atTop (𝓝 0) := by
  intro P H b U T budget ε ep
  let a := c/2
  have ap := half_pos cp
  let A (n : ℕ) := {z : ReferenceInput n | a/d n≤1-(Fintype.card (Ordinary z.1):ℝ)*(μ n).real {true} ∧
    (k n z.1 (H n z):ℝ)≤K*n/(d n)^4}
  let bad n z := (U n z).real {S | ε*n*(d n)^2≤T n z S}
  let l := environmentFilter P
  have idx := environment_index_tendsto P
  have limits := original_environment_limits cp qp pos low high ν μ label edge two
  have good : ∀ᶠ i : EnvironmentPoint in l,i.2∈A i.1 := by
    filter_upwards [budget,idx.eventually pos,idx.eventually edge,
      limits.2.2.2.eventually (lt_mem_nhds (show a<c by dsimp [a]; linarith only [cp]))] with i pay dp rate slack
    refine ⟨(div_le_iff₀ dp).mpr ?_,pay⟩
    rw [rate]
    have card : (Fintype.card (Ordinary i.2.1):ℝ)=empiricalAtom 1 i := by
      exact congrArg (fun m : ℕ => (m:ℝ)) (Fintype.card_subtype (fun v => i.2.1 v=1))
    rw [card]
    linarith only [slack]
  have badBand : Tendsto (fun n => (P n).real (A n)ᶜ) atTop (𝓝 0) := good
  have inv := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp (component_window_rates pos low high).1
  have bound := (inv.pow 2).const_mul (192*K/(a^5*ε))
  simp only [zero_pow (by decide : 2≠0),mul_zero] at bound
  have upper := bound.add badBand
  rw [zero_add] at upper
  apply squeeze_zero' (.of_forall fun n => integral_nonneg (fun z => measureReal_nonneg)) _ upper
  filter_upwards [pos,edge,eventually_gt_atTop (0:ℕ)] with n dp rate nz
  have cost := original_missing_cubic_tail nz ap dp Kn (ν n) (μ n) rate (A n) (fun _ hz => hz.1)
    (k n) (kn n) (fun _ hz => hz.2) ep
  have integ : Integrable (bad n) (P n) := (integrable_const (1:ℝ)).mono'
    (measurable_of_countable _).aestronglyMeasurable (.of_forall fun z => by
      change ‖(U n z).real _‖≤1; rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have ext : (∫ z in (A n)ᶜ,bad n z ∂P n)≤(P n).real (A n)ᶜ := by
    calc _ ≤ ∫ _ in (A n)ᶜ,(1:ℝ) ∂P n := integral_mono integ.integrableOn (integrable_const _) (fun z => measureReal_le_one)
         _ = _ := by simp
  change (∫ z,bad n z ∂P n)≤_
  rw [←integral_add_compl (A n).to_countable.measurableSet integ]
  apply (add_le_add cost ext).trans_eq
  congr 1
  dsimp only [Function.comp_apply]
  ring

end GTAll.Quenched
