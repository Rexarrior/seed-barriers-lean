import GTAll.ClockClosureTails

namespace GTAll.ClockMargins
open Filter Finset MeasureTheory Set Real GTAll.Clocks GTAll.ClockQueue GTAll.GraphPorts GTAll.Endpoints

/-- Count failures on survival on the true clock path, conditioned on the
simple completion of that same path. The denominator is the probability of
that exact event, computed by the uniform simple-graph transfer. -/
theorem conditioned_endpoint_count (C : ℝ) :
    ∀ᶠ d : ℝ in atTop,∀ (n k : ℕ),[Nonempty (Fin n)] → [Nonempty (Fin (endCount k))] →
      ∀ (j : Fin n → ℕ) (idx : Fin (endCount k) ≃ (Σ i,Fin (j i))),
      (endCount k:ℝ)=n*d → d^2≤n → (∀ i,|(j i:ℝ)-d|≤C*sqrt d) → (∀ i,0<j i) →
      ∀ [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
        [Fintype (DegreeGraphs (fun e => (idx e).1))] [Nonempty (DegreeGraphs (fun e => (idx e).1))]
        [MeasurableSpace (DegreeGraphs (fun e => (idx e).1))] [DiscreteMeasurableSpace (DegreeGraphs (fun e => (idx e).1))]
        (ν : Measure ℕ),[IsProbabilityMeasure ν] → ∀ (a : ℕ) (ha : a≤Fintype.card (Fin n)),0<a →
        ∀ (u ε : ℝ),0<ε →
      let P := inputLaw j (fun _ => ν) a ha
      let own := fun e => (idx e).1
      let fits (z : ClockInput j) (g : DegreeGraphs own) :=
        pairMate (allPairs own z.1.2 z.1.1 k (originalTime idx z.2))∈graphMates own g.val
      let M := ∑ i,((marksLaw (j i) u).prod ν).real {x | x.1<x.2}
      let T := ∑ i,ν.real {2}*(marksLaw (j i) u).real (Ici 2)
      let S := {z | ∃ g,fits z g}
      let B := {z | u<stopped idx z ∧ ∃ g,fits z g ∧
        (M+n*ε<(n:ℝ)-(graphTerminal g.val z.1.2 z.1.1).card ∨
          ((graphTerminal g.val z.1.2 z.1.1).card:ℝ)<T-n*ε)}
      P.real S=mass own k ∧ P.real B/P.real S≤2*exp (96*d^2-2*n*ε^2) := by
  filter_upwards [original_initial_mass C] with d uniform
  intro n k _ _ j idx total large env jp _ _ _ _ _ _ ν _ a ha ap u ε ep P own fits M T S B
  classical
  let G := (PMF.uniformOfFintype (DegreeGraphs own)).toMeasure
  let A := (seeds (V:=Fin n) a ha).prod (Measure.pi (fun _ : Fin n => ν))
  have full := indexed_graph_transfer (endCount_eq k) j idx A Prod.snd Prod.fst (Set.univ : Set (_ × DegreeGraphs own))
  have eq : P.real S=mass own k := by
    simpa only [Set.mem_univ,true_and,measureReal_univ_eq_one,mul_one] using full
  refine ⟨eq,?_⟩
  have lower := uniform (endCount k) n k (endCount_eq k) total large j idx env
  have positive := (exp_pos _).trans_le lower
  have np : 0<(n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt (Classical.choice (inferInstance : Nonempty (Fin n))).isLt)
  have raw := sample_endpoint (deg:=j) a ha (fun _ => ν) u (mul_pos np ep)
  have sub : B ≤ᵐ[P] {z | M+n*ε<countTrue (fun _ => pairMiss) (actualRows u z) ∨
    countTrue (fun _ => pairTwo) (actualRows u z)<T-n*ε} := by
    filter_upwards [simple_terminal_tests j idx (fun _ => ν) a ha ap jp] with z work
    rintro ⟨live,g,matchg,bad⟩
    have bounds := (work g matchg u).2 live.le
    exact bad.imp (fun h => h.trans_le bounds.1) (fun h => bounds.2.trans_lt h)
  have bad := (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae sub)).trans raw
  rw [eq]
  apply (div_le_div₀ (by positivity) bad (exp_pos _) lower).trans_eq
  rw [mul_div_assoc,←exp_sub]
  congr 2
  field_simp [np.ne']; ring

end GTAll.ClockMargins
