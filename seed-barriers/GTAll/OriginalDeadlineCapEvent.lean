import GTAll.SuccessfulCounts
import GTAll.DeadlinePhysicalSuccess

namespace GTAll.Service
open MeasureTheory Finset GTAll.Revealment
open Classical

/-- The two cap failures used by the finite energy theorem are exactly
the full mass and the outside rank observed at the original deadline. -/
theorem crosses_caps_rank_mass {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]
    (M : Model V C) (g : Geometry M) (order : List (C × V))
    (uniq : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (b : Edges V) (t : ℝ) :
    let st := fullState M order b t
    crossesCaps M order b t ↔ M.massCap<st.history.length ∨ M.serviceCap≤st.services := by
  intro st
  let N := Fintype.card V
  let A := through (withCaps M N (N+1)) t
  let s := initial order (∅ : Finset C)
  let Q := bundles A ∅ ∅ b (N+1) s
  let last := Q.foldl (appendBundle A) s
  have geo : Geometry A := ⟨g.slow,g.walk_mem,g.walk_nodup⟩
  have va := initial_valid A order ∅ uniq fixed
  have nd : (last.history.map Event.vertex).Nodup :=
    (valid_prefix A geo ∅ ∅ b (N+1) s va Q List.prefix_rfl).unique
  have mass : (labels last.history).card=last.history.length := by
    rw [labels,List.toFinset_card_of_nodup nd,List.length_map]
  have cnt := capped_source_count A geo order uniq fixed b
  change (upperSources A order b).card=last.services ∧ M.slow∩labels last.history=upperSources A order b at cnt
  change (M.massCap<(labels last.history).card ∨ M.serviceCap≤(M.slow∩labels last.history).card) ↔ _
  rw [mass,cnt.2,cnt.1]; rfl

/-- Apply the joint probability from the common deadline directly to the
cap-failure term required by the Appendix A energy theorem. Caps in this
event are fixed before drawing the joint edge and delay vector. -/
theorem deadline_pays_energy_failure {V C Ω : Type*} [Fintype V] [LinearOrder V] [DecidableEq C] [MeasurableSpace Ω]
    (M : Model V C) (g : Geometry M) (order : List (C × V))
    (uniq : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (d : V → Ω → ℝ) (md : ∀ v,Measurable (d v)) (τ η : ℝ) (l u : ℕ)
    (P : Measure (Bits ↥(randomEdges M.slow) × Ω)) [IsProbabilityMeasure P] :
    let I := randomEdges M.slow
    let D (z : Bits ↥I × Ω) := withDelay M (fun v => d v z.2)
    let st (z : Bits ↥I × Ω) := fullState (D z) order (liftFree I z.1) τ
    1-η≤P.real {z | l≤(st z).services ∧ (st z).services<u ∧ u<M.serviceCap ∧ (st z).history.length≤M.massCap} →
    P.real {z | crossesCaps (D z) order (liftFree I z.1) τ}≤η := by
  intro I D st success
  have budget := (physical_success_from_failure M g d md order uniq fixed τ l u M.serviceCap M.massCap P η).mpr success
  apply (measureReal_mono (μ:=P) ?_).trans budget
  intro z fail good
  have geom : Geometry (D z) := ⟨g.slow,g.walk_mem,g.walk_nodup⟩
  rcases (crosses_caps_rank_mass (D z) geom order uniq fixed _ τ).mp fail with mass | rank
  · exact (not_lt_of_ge good.2.2.2) mass
  · exact (not_le_of_gt (good.2.1.trans good.2.2.1)) rank
end GTAll.Service
