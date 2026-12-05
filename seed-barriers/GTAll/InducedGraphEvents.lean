import GTAll.OrdinaryPathCylinder

namespace GTAll.Quenched
open Finset MeasureTheory GTAll.Marks
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Build the graph with exactly the distinct unordered pairs prescribed
    by the Boolean vector. Diagonal coordinates are absent. -/
noncomputable def graphOfPairs {W : Type*} (b : PairIndex W → Bool) : SimpleGraph W where
  Adj u v := ∃ ne : u≠v,b ⟨s(u,v),fun h => ne (Sym2.mk_isDiag_iff.mp h)⟩=true
  symm u v h := by
    obtain ⟨ne,on⟩ := h
    refine ⟨Ne.symm ne,?_⟩
    simpa only [Sym2.eq_swap] using on
  loopless _ h := h.choose rfl

/-- Every graph event transfers from the standalone random graph on the
    ordinary subset to the actual graph induced by fixed threshold labels.
    The two dummy input reservoirs may have different sizes. -/
theorem induced_event_law (n j : ℕ) (R : V → ℕ) (μ : Measure Bool) [IsProbabilityMeasure μ]
    (event : SimpleGraph (Ordinary R) → Prop) :
    (Measure.pi (fun _ : Address n V => μ)).real {b | event ((graph b).induce {v | R v=1})}=
      (Measure.pi (fun _ : Address j (Ordinary R) => μ)).real {b | event (graph b)} := by
  let B := PairIndex (Ordinary R)
  let f (x : Address n V → Bool) (e : B) := x (inducedAddress n R e)
  let g (x : Address j (Ordinary R) → Bool) (e : B) := x (.inl e.val)
  let E := {b : B → Bool | event (graphOfPairs b)}
  have left (x : Address n V → Bool) : (graph x).induce {v | R v=1}=graphOfPairs (f x) := by
    ext u v
    constructor
    · intro adj
      exact ⟨adj.ne,(ordinary_induced_adj n R x u v adj.ne).mp adj⟩
    · rintro ⟨ne,on⟩
      exact (ordinary_induced_adj n R x u v ne).mpr on
  have right (x : Address j (Ordinary R) → Bool) : graph x=graphOfPairs (g x) := by
    ext u v; exact ⟨fun h => ⟨h.1,h.2⟩,fun ⟨ne,on⟩ => ⟨ne,on⟩⟩
  have a : {b | event ((graph b).induce {v | R v=1})}=f ⁻¹' E := by ext b; exact congrArg event (left b) |> Iff.of_eq
  have b : {x | event (graph x)}=g ⁻¹' E := by ext x; exact congrArg event (right x) |> Iff.of_eq
  have l : (Measure.pi (fun _ : Address n V => μ)).map f=Measure.pi (fun _ : B => μ) := ordinary_pair_law n R μ
  have r : (Measure.pi (fun _ : Address j (Ordinary R) => μ)).map g=Measure.pi (fun _ : B => μ) := original_edges μ
  rw [a,b,←map_measureReal_apply (measurable_of_countable f) MeasurableSet.of_discrete,
    ←map_measureReal_apply (measurable_of_countable g) MeasurableSet.of_discrete,l,r]

end GTAll.Quenched
