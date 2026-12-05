import GTAll.QuenchedServiceRoundCompleteness
namespace GTAll.Service
open Finset GTAll.Quenched GTAll.Marks
open scoped Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

/-- Restricting only the deadline keeps an initial segment of the whole
physical history, with every same-time bundle retained when eligible. -/
theorem deadline_prefix_of_unrestricted (M : Model V C) (nod : M.deadline=none) (T : Finset V)
    (blocked : Finset C) (b : Edges V) (f : ℕ) (s : State V C) (t : ℝ) :
    ((bundles (through M t) T blocked b f s).foldl (appendBundle M) s).history <+:
      ((bundles M T blocked b f s).foldl (appendBundle M) s).history := by
  have extend (z : State V C) {w : Slot V} (win : winner (through M t) T b z=some w) :
      winner M T b z=some w := by
    unfold winner at win ⊢
    split at win
    · rename_i allowed
      rw [if_pos (show z.history.length≤M.massCap ∧ z.services<M.serviceCap from allowed)]
      have id := (Option.filter_eq_some.mp win).1
      change first (calendar M.slow M.seed T M.threshold M.delay b z.history)=some w at id
      rw [nod,id]
      rfl
    · contradiction
  have traces (j : ℕ) (z : State V C) : bundles (through M t) T blocked b j z <+: bundles M T blocked b j z := by
    induction j generalizing z with
    | zero => exact List.prefix_rfl
    | succ j ih =>
      cases h : next (through M t) T blocked b z with
      | none => simp [bundles,h]
      | some q =>
        have original : next M T blocked b z=some q := by
          cases a : winner (through M t) T b z with
          | none => simp [next,a] at h
          | some w =>
            simp only [next,a,Option.map_some,Option.some.injEq] at h
            simpa only [next,extend z a,Option.map_some,Option.some.injEq] using h
        simp only [bundles,h,original,List.cons_prefix_cons,true_and]
        exact ih _
  obtain ⟨extra,eq⟩ := traces f s
  rw [←eq,List.foldl_append]
  exact history_grows M _ _

variable {n : ℕ}
local instance (priority := 2000) terminalHistoryEq : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq

/-- The terminal complete set of service labels is exactly the synchronous
bootstrap closure on the same undirected graph, thresholds and seeds. -/
theorem original_terminal_history_eq_closure {N : ℕ} (r : Fin n → ℕ) (positive : ∀ v,0<r v)
    (x : Address N (Fin n) → Bool) (S : Finset (Fin n)) (delay : Fin n → ℝ) (delay0 : ∀ v,0≤delay v)
    (ord scan : Equiv.Perm (Fin n)) (walk : ((graph x).induce {v | r v=1}).ConnectedComponent → Fin n → Equiv.Perm (Fin n)) :
    let H := (graph x).induce {v | r v=1}
    let M := graphModel r H S delay (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let order := graphInitial r H S (labelOrder ord)
    let s := initial order (∅ : Finset H.ConnectedComponent)
    let b (e : Sym2 (Fin n)) := x (.inl e)
    labels (((bundles M ∅ ∅ b (n+1) s).foldl (appendBundle M) s).history)=closure (graph x) r S := by
  intro H M order s b
  apply Subset.antisymm
  · intro v hv
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact original_recorded_services_in_closure r positive x S delay ord scan walk n (n+1) (n+1) none e he
  · intro v hv
    have active := original_synchronous_rounds_served r positive x S delay delay0 ord scan walk n v
      (by simpa only [closure,Fintype.card_fin] using hv)
    let t := ((n:ℝ)+1)*∑ u,delay u
    change v∈labels (fullHistory M order b t) at active
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp active)
    have pre := deadline_prefix_of_unrestricted M rfl ∅ ∅ b (n+1) s t
    have earlier : e∈((bundles (through M t) ∅ ∅ b (n+1) s).foldl (appendBundle M) s).history := by
      simpa only [fullHistory,Fintype.card_fin,withCaps,M] using he
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,pre.sublist.subset earlier,rfl⟩)
end GTAll.Service
