import GTAll.AnnealedIntervalRanks

namespace GTAll.HitTimes
open MeasureTheory Finset GTAll.Marks
open scoped Classical

/-- The centered physical queue at every rank of a strip measured relative
to an arbitrary rank inside it. One finite categorical array handles both
sides, so a time before the center requires no independent second graph. -/
theorem physical_strip_maximum {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (S : Finset V) (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (u v k : ℕ) (uk : u≤k) (kv : k≤u+v) {e : ℝ} (ep : 0<e) :
    let P := (Measure.pi (fun _ : V => ν)).prod (innovationLaw n V μ)
    P.real {w | ∃ t : ℕ,u≤t ∧ t≤u+v ∧ e< |centeredCount S ν μ t w-centeredCount S ν μ k w|}
      ≤64*Fintype.card {i // i∉S}*(erParameter ν μ (u+v)-erParameter ν μ u)/e^2 := by
  let Z := @centeredCount V _ _ n S ν μ
  let P := (Measure.pi (fun _ : V => ν)).prod (innovationLaw n V μ)
  let B := {w : (V → ℕ) × Innovations n V | ∃ j≤v,e/2< |Z (u+j) w-Z u w|}
  have inc : {w | ∃ t : ℕ,u≤t ∧ t≤u+v ∧ e< |Z t w-Z k w|}⊆B := by
    rintro w ⟨t,ut,tv,bad⟩
    by_contra no
    have at' (a : ℕ) (ua : u≤a) (av : a≤u+v) : |Z a w-Z u w|≤e/2 := by
      apply le_of_not_gt
      intro fail
      exact no ⟨a-u,by omega,(by simpa only [show u+(a-u)=a by omega] using fail)⟩
    have tri := abs_sub_le (Z t w) (Z u w) (Z k w)
    rw [abs_sub_comm (Z u w) (Z k w)] at tri
    linarith only [tri,at' t ut tv,at' k uk kv,bad]
  have b := physical_interval_maximum (n:=n) S ν μ u v (half_pos ep)
  exact (measureReal_mono (μ:=P) inc).trans (b.trans_eq (by ring))

end GTAll.HitTimes
