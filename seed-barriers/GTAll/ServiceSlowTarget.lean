import GTAll.ServiceDomains

namespace GTAll.Service
open Finset GTAll.Revealment GTAll.Energy

variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

private theorem present_unerase {ι : Type*} [DecidableEq ι] (I : Finset ι) (b : Bits ι)
    {i : ι} (h : exterior I b i=true) : b i = true := by
  by_cases hi : i ∈ I
  · simp [GTAll.Energy.exterior,splice,hi] at h
  · simpa [GTAll.Energy.exterior,splice,hi] using h

private theorem presence_nonneg {ι : Type*} [DecidableEq ι] [Fintype ι] (s : Finset ι) (b : Bits ι) :
    0 ≤ allPresent s b := by unfold allPresent; split <;> norm_num

private theorem parent_nonneg (u : V) (P : Finset V) (k : ℕ) (a : V → ℕ) (b : Edges V) :
    0 ≤ parentMajorant (edgeAt u) P k (fun v => (a v:ℝ)) b := by
  apply sum_nonneg
  intro s _
  exact mul_nonneg (add_nonneg (Nat.cast_nonneg _) (sum_nonneg (fun v _ => Nat.cast_nonneg _))) (presence_nonneg _ _)

private theorem parent_unerase (u : V) (P : Finset V) (k : ℕ) (a : V → ℕ) (b : Edges V)
    (I : Finset (Sym2 V)) :
    parentMajorant (edgeAt u) P k (fun v => (a v:ℝ)) (exterior I b) ≤
      parentMajorant (edgeAt u) P k (fun v => (a v:ℝ)) b := by
  apply sum_le_sum
  intro s _
  apply mul_le_mul_of_nonneg_left _ (add_nonneg (Nat.cast_nonneg _) (sum_nonneg fun v _ => Nat.cast_nonneg _))
  unfold allPresent
  split
  · rename_i h
    rw [if_pos (fun v hv => present_unerase I b (h v hv))]
  · split <;> norm_num

omit [Fintype C] in
/-- Pointwise score of a nonordinary label in the original deleted history,
    with candidates determined by its *own* additionally deleted history. -/
theorem slow_target_score (M : Model V C) (g : Geometry M) (order : List (C × V))
    (uniq : (order.map Prod.snd).Nodup) (fixed : ∀ t ∈ order,M.component t.2=some t.1)
    (T : Deletion V C) (x : Edges V) (u : V) (hu : u ∈ M.slow) (k : ℕ)
    (r : M.threshold u=k+1) :
    let D := delSlow T u
    let y := exterior (incident {u}) x
    let P := candidates M order D y
    (scoreAt (finalHistory M order T x) u:ℝ) ≤ parentMajorant (edgeAt u)
      (labels P) k (fun v => (scoreAt P v:ℝ)) x := by
  let D := delSlow T u
  let B := simulation M order T x
  let X := exterior (incident (removed M T)) x
  let s := initial order T.2
  let H := finalHistory M order T x
  let P := candidates M order D x
  have erased : candidates M order D (exterior (incident {u}) x) = P := by
    change candidateHistory _ _ _ = candidateHistory _ _ _
    rw [simulation_external M order D {u} (by rw [removed_slow M T u hu]; exact subset_union_right) x]
  dsimp only
  rw [erased]
  change (scoreAt H u:ℝ) ≤ parentMajorant (edgeAt u) (labels P) k (fun v => (scoreAt P v:ℝ)) x
  have zero : (0:ℝ) ≤ parentMajorant (edgeAt u) (labels P) k (fun v => (scoreAt P v:ℝ)) x :=
    parent_nonneg u _ k _ _
  by_cases served : u ∈ labels H
  · obtain ⟨e,he,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp served)
    have id : scoreAt H u = e.score := eq ▸ scoreAt_exact H (final_valid M g order uniq fixed T x) e he
    rw [id]
    rcases event_origin M s B he with start | ⟨q,hq,src | ⟨t,_,walk,_⟩⟩
    · rw [initial_zero order T.2 e start,Nat.cast_zero]
      exact zero
    · subst e
      obtain ⟨pre,reached⟩ := source_reached M (removed M T) T.2 X s M.serviceCap hq
      have actual := (scheduled_properties M (removed M T) T.2 X _ (prefix_next M _ _ _ _ _ pre reached).1).2.2.2.2.2.1
      by_cases seed : u ∈ M.seed
      · rw [actual,score,eq,if_pos seed,Nat.cast_zero]
        exact zero
      · have cert := actual_parent_witness M g (removed M T) T.2 X s
          (initial_valid M order T.2 uniq fixed) M.serviceCap pre q reached k (eq ▸ r) (eq ▸ seed)
        dsimp only at cert
        rw [eq] at cert
        have run : simulation M order D x =
            bundles M (removed M T ∪ {u}) T.2 (exterior (incident {u}) X) M.serviceCap s := by
          change bundles M (removed M (delSlow T u)) T.2 _ M.serviceCap s = _
          simp only [removed_slow M T u hu,X,exterior_history_input,D]
        have pEq : P = candidateHistory M s
            (bundles M (removed M T ∪ {u}) T.2 (exterior (incident {u}) X) M.serviceCap s) := by
          change candidateHistory M s (simulation M order D x) = _
          rw [run]
        rw [←pEq] at cert
        exact cert.trans (parent_unerase u _ k _ x _)
    · have bad := (g.walk_mem _ _ _).mp walk
      rw [eq,g.slow u hu] at bad
      contradiction
  · rw [scoreAt_zero served,Nat.cast_zero]
    exact zero

end GTAll.Service
