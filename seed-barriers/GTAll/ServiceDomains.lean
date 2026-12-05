import GTAll.ServiceStatistics

namespace GTAll.Service

open Finset GTAll.Revealment
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

def members (M : Model V C) (c : C) : Finset V := univ.filter (fun v => M.component v=some c)

/-- The two deletion coordinates refer to original vertices and original
    components. Selecting a fast vertex in the first coordinate has no effect. -/
abbrev Deletion (V C : Type*) := Finset V × Finset C

def removed (M : Model V C) (T : Deletion V C) : Finset V :=
  (T.1 ∩ M.slow) ∪ T.2.biUnion (members M)

def delSlow (T : Deletion V C) (u : V) : Deletion V C := (insert u T.1,T.2)
def delFast (T : Deletion V C) (c : C) : Deletion V C := (T.1,insert c T.2)

omit [Fintype C] in
theorem removed_slow (M : Model V C) (T : Deletion V C) (u : V) (hu : u ∈ M.slow) :
    removed M (delSlow T u) = removed M T ∪ {u} := by
  ext v
  by_cases eq : v=u <;> simp [removed,delSlow,eq,hu,or_assoc,or_left_comm,or_comm]

omit [Fintype C] in
theorem removed_fast (M : Model V C) (T : Deletion V C) (c : C) :
    removed M (delFast T c) = removed M T ∪ members M c := by
  ext v
  simp [removed,delFast,or_assoc,or_left_comm,or_comm,exists_or,or_and_right]

/-- The incident rows kept as random input are precisely the original
    unordered-edge coordinates. Unused diagonals or fixed ordinary-internal
    bits of the product cube have no effect on this history. -/
noncomputable def simulation (M : Model V C) (order : List (C × V)) (T : Deletion V C)
    (b : Edges V) : List (Bundle V C) :=
  bundles M (removed M T) T.2 (GTAll.Energy.exterior (incident (removed M T)) b)
    M.serviceCap (initial order T.2)

noncomputable def finalHistory (M : Model V C) (order : List (C × V)) (T : Deletion V C)
    (b : Edges V) : List (Event V) :=
  ((simulation M order T b).foldl (appendBundle M) (initial order T.2)).history

noncomputable def candidates (M : Model V C) (order : List (C × V)) (T : Deletion V C)
    (b : Edges V) := candidateHistory M (initial order T.2) (simulation M order T b)

noncomputable def sources (M : Model V C) (order : List (C × V)) (T : Deletion V C)
    (b : Edges V) := labels ((simulation M order T b).map Bundle.source)

noncomputable def F (M : Model V C) (order : List (C × V)) (T : Deletion V C)
    (b : Edges V) : ℝ := ordinaryTotal M (finalHistory M order T b)

noncomputable def L (M : Model V C) (order : List (C × V)) (T : Deletion V C)
    (b : Edges V) : ℝ := slowTotal M (finalHistory M order T b)

noncomputable def maxExpected (p : ℝ) (Y : Deletion V C → Edges V → ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun T => GTAll.Revealment.expect (fun _ => p) (Y T))

omit [Fintype C] in
theorem simulation_external (M : Model V C) (order : List (C × V)) (T : Deletion V C)
    (D : Finset V) (hD : D ⊆ removed M T) (b : Edges V) :
    simulation M order T (GTAll.Energy.exterior (incident D) b) = simulation M order T b := by
  unfold simulation
  rw [exterior_history_input,union_eq_right.mpr hD]

omit [DecidableEq C] in
theorem score_expect_bound (p : ℝ) (Y : Deletion V C → Edges V → ℝ) (T : Deletion V C) :
    GTAll.Revealment.expect (fun _ => p) (Y T) ≤ maxExpected p Y :=
  le_sup' (fun t => GTAll.Revealment.expect (fun _ => p) (Y t)) (mem_univ T)

omit [Fintype C] in
theorem prefix_budget (M : Model V C) (order : List (C × V)) (T : Deletion V C)
    (b : Edges V) : (labels (candidates M order T b)).card ≤ M.massCap ∧
      (∑ v ∈ labels (candidates M order T b),
        (scoreAt (candidates M order T b) v:ℝ)) ≤ F M order T b + L M order T b := by
  constructor
  · exact (List.toFinset_card_le _).trans (by simpa using candidate_size M (initial order T.2) (simulation M order T b))
  · unfold F L
    exact_mod_cast prefix_total M (initial order T.2) (simulation M order T b)

omit [Fintype C] in
theorem source_budget (M : Model V C) (order : List (C × V)) (T : Deletion V C)
    (b : Edges V) : (sources M order T b).card ≤ M.serviceCap ∧
      (∑ v ∈ sources M order T b,(scoreAt (finalHistory M order T b) v:ℝ)) ≤ L M order T b := by
  obtain ⟨cap,cost⟩ := exterior_sources_cost M (removed M T) T.2
    (GTAll.Energy.exterior (incident (removed M T)) b) (initial order T.2) M.serviceCap
  refine ⟨cap,?_⟩
  unfold L
  exact_mod_cast cost

omit [Fintype C] in
theorem final_valid (M : Model V C) (g : Geometry M) (order : List (C × V))
    (unique : (order.map Prod.snd).Nodup) (fixed : ∀ t ∈ order,M.component t.2=some t.1)
    (T : Deletion V C) (b : Edges V) : ((finalHistory M order T b).map Event.vertex).Nodup :=
  (valid_prefix M g (removed M T) T.2 _ M.serviceCap (initial order T.2)
    (initial_valid M order T.2 unique fixed) _ List.prefix_rfl).unique

end GTAll.Service
