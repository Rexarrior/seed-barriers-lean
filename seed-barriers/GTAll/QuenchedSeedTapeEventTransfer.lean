import GTAll.QuenchedExactSeedTerminalThreePrices
namespace GTAll.Quenched
open Set MeasureTheory GTAll.Revealment
open scoped symmDiff

/-- Compare an event on the original seed and free edges with a Borel
test using additional independent completion bits on the same trial.
The discrepancy is exactly priced by its probability on the enlarged tape. -/
theorem seed_tape_event_transfer {S D U : Type*} [MeasurableSpace S]
    [Fintype D] [Fintype U] (σ : Measure S) [IsProbabilityMeasure σ]
    (μ : Measure Bool) [IsProbabilityMeasure μ] (A : Set (S × Bits D)) (ma : MeasurableSet A)
    (J : Set (S × Bits (D⊕U))) (mj : MeasurableSet J) :
    let P := Measure.pi (fun _ : D⊕U => μ)
    let Q := Measure.pi (fun _ : D => μ)
    let get (z : S × Bits (D⊕U)) := (z.1,fun d => z.2 (.inl d))
    |(σ.prod Q).real A-(σ.prod P).real J|≤(σ.prod P).real ((get ⁻¹' A) ∆ J) := by
  intro P Q get
  let R := Measure.pi (fun _ : U => μ)
  let join := MeasurableEquiv.sumPiEquivProdPi (fun _ : D⊕U => Bool)
  let read (x : Bits (D⊕U)) (d : D) := x (.inl d)
  have mr : Measurable read := measurable_pi_lambda _ (fun d => measurable_pi_apply (Sum.inl (β:=U) d))
  have mp : P.map read=Q := by
    change P.map (Prod.fst ∘ join)=Q
    rw [←Measure.map_map measurable_fst join.measurable,(measurePreserving_sumPiEquivProdPi (fun _ : D⊕U => μ)).map_eq]
    simp only [Measure.map_fst_prod,measure_univ,one_smul,Q]
  have keep : (σ.prod P).map get=σ.prod Q := by
    change (σ.prod P).map (Prod.map id read)=_
    rw [←Measure.map_prod_map σ P measurable_id mr,Measure.map_id,mp]
  have mg : Measurable get := measurable_id.prodMap mr
  have delta := abs_measureReal_sub_le_measureReal_symmDiff (μ:=σ.prod P) ((mg ma).nullMeasurableSet) mj.nullMeasurableSet
  rw [←keep,map_measureReal_apply mg ma]
  exact delta
end GTAll.Quenched
