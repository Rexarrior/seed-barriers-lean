import GTAll.WindowResidualTheorem

namespace GTAll.ERCenter
open MeasureTheory Finset GTAll.Marks

/-- Vertexwise obstruction on any simple graph: a threshold greater than
the degree can be active precisely when that vertex was itself seeded. -/
theorem high_threshold_iff_seed {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → ℕ) (S : Finset V)
    (v : V) (large : G.degree v<r v) : v∈closure G r S ↔ v∈S := by
  refine ⟨fun h => ?_,fun h => (closure_least G r S).1 h⟩
  by_contra ns
  let A := (univ : Finset V).erase v
  have ins : S⊆A := fun w hw => mem_erase.mpr ⟨fun eq => ns (eq ▸ hw),mem_univ _⟩
  have fixed : step G r A=A := by
    apply Subset.antisymm _ (subset_step G r A)
    intro w hw
    rcases mem_union.mp hw with mem | born
    · exact mem
    · have yes := (mem_filter.mp born).2
      apply mem_erase.mpr
      refine ⟨?_,mem_univ _⟩
      intro eq
      subst w
      exact (not_le_of_gt large) (yes.trans (card_le_card inter_subset_left))
  have m := (closure_least G r S).2.2 A ins fixed h
  exact (mem_erase.mp m).1 rfl

/-- With positive population, crossing all vertices requires every unseeded
threshold to be lower than n. The iid threshold law gives its exact cost,
also at the endpoints a=0 and a=n, for every fixed graph. -/
theorem uniform_graph_full_obstruction {n : ℕ} (S : Finset (Fin n)) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    (Measure.pi (fun _ : Fin n => ν)).real {r | n≤(closure G r S).card}≤
      (1-ν.real (Set.Ici n))^(n-S.card) := by
  let B (i : Fin n) : Set ℕ := if i∈S then Set.univ else Set.Iio n
  let P := Measure.pi (fun _ : Fin n => ν)
  have cover : {r | n≤(closure G r S).card}⊆Set.univ.pi B := by
    intro r h i _
    by_cases seed : i∈S
    · simp [B,seed]
    · have all : closure G r S=univ := eq_univ_of_card _ (by
          rw [Fintype.card_fin]; exact le_antisymm (by simpa only [Fintype.card_fin] using (closure G r S).card_le_univ) h)
      have active : i∈closure G r S := all ▸ mem_univ _
      have lt : r i<n := by
        apply lt_of_not_ge
        intro big
        have deg : G.degree i<n := by simpa only [Fintype.card_fin] using G.degree_lt_card_verts i
        exact seed ((high_threshold_iff_seed G r S i (deg.trans_le big)).mp active)
      simpa [B,seed] using lt
  apply (measureReal_mono (μ:=P) cover).trans_eq
  rw [measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
  have tail : ν.real (Set.Iio n)=1-ν.real (Set.Ici n) := by
    rw [←Set.compl_Ici,measureReal_compl measurableSet_Ici,measureReal_univ_eq_one]
  have row i : (ν (B i)).toReal=if i∉S then (1-ν.real (Set.Ici n)) else 1 := by
    by_cases m : i∈S <;> simp [B,m,←measureReal_def,tail]
  simp_rw [row]
  rw [←prod_filter]
  simp [filter_not,card_sdiff (subset_univ S)]

end GTAll.ERCenter
