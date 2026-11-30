import GTAll.PairingOutput

namespace GTAll.ClockQueue

open Finset Set MeasureTheory GTAll.Pairing GTAll.Clocks

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The specific threshold exploration preserves the entire assignment law upon
    conditioning on a simple completed graph. The assignment may correlate its
    coordinates and the reservation algorithm depends on them. -/
theorem bootstrap_conditioning {n : ℕ} [Nonempty (Fin n)] {σ : Type*} [Countable σ] [MeasurableSpace σ]
    [MeasurableSingletonClass σ] (μ : Measure σ) [IsProbabilityMeasure μ]
    (owner : Fin n → V) (threshold : σ → V → ℕ) (seed : σ → Finset V) (k : ℕ) (even : n=2*k)
    (graphical : ∃ f,Mate univ f ∧ SimpleEnds owner f) (D : Set σ) :
    let P := Measure.pi (fun _ : Fin n => lifetime)
    let simple := fun (s : σ) time => SimpleEnds owner (pairMate (allPairs owner (threshold s) (seed s) k time))
    (μ.prod P).real {w | w.1∈D ∧ simple w.1 w.2}/(μ.prod P).real {w | simple w.1 w.2}=μ.real D := by
  classical
  let P := Measure.pi (fun _ : Fin n => lifetime)
  let B := simpleMates owner
  let E := fun s => {time | SimpleEnds owner (pairMate (allPairs owner (threshold s) (seed s) k time))}
  let c := (B.card:ℝ)*((Nat.doubleFactorial (2*k):ℝ)/n.factorial)
  have mem (f : Fin n → Fin n) : f∈B ↔ Mate univ f ∧ SimpleEnds owner f := by simp [B,simpleMates]
  have pos : B.Nonempty := by obtain ⟨f,h⟩ := graphical; exact ⟨f,(mem f).mpr h⟩
  have events (s : σ) : E s=⋃ f∈B,{time | ∀ e∈allPairs owner (threshold s) (seed s) k time,f e.1=e.2} := by
    ext time
    obtain ⟨mate,agree,cover⟩ := output_is_pairing owner (threshold s) (seed s) k even time
    simp only [mem_iUnion,mem_setOf_eq,exists_prop]
    constructor
    · intro h; exact ⟨_,(mem _).mpr ⟨mate,h⟩,agree⟩
    · rintro ⟨f,hf,ok⟩
      obtain ⟨mf,good⟩ := (mem f).mp hf
      change SimpleEnds owner _
      rw [mate_unique cover mate mf agree ok]; exact good
  have meas (s : σ) : MeasurableSet (E s) := by
    rw [events]
    exact B.measurableSet_biUnion (fun f _ => mate_event_measurable _ _ _ _ f)
  have mass (s : σ) : P.real (E s)=c := by
    rw [events]
    exact matching_event_probability _ _ (reserve_valid owner (threshold s) (seed s)) k ∅ B even
      (fun f hf => ((mem _).mp hf).1)
  have joint := joint_assignment_event μ P D E meas c mass
  have marginal := joint_assignment_event μ P Set.univ E meas c mass
  simp at marginal
  change (μ.prod P).real {w | w.1∈D ∧ w.2∈E w.1}/(μ.prod P).real {w | w.2∈E w.1}=_
  rw [joint,marginal]
  have hc : 0<c := mul_pos (by exact_mod_cast Finset.card_pos.mpr pos)
    (div_pos (by exact_mod_cast Nat.doubleFactorial_pos _) (by exact_mod_cast Nat.factorial_pos _))
  exact mul_div_cancel_right₀ _ hc.ne'

end GTAll.ClockQueue
