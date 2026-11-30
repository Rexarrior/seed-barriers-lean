import GTAll.ForcedBlock

namespace GTAll.Service
open Finset GTAll.Energy GTAll.Revealment
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

noncomputable def changedRow (M : Model V C) (s : State V C) (e : Sym2 V) (r : PrefixRecord V C)
    (p : ℝ) (x : Edges V) := responseRow p (liveComponents M s e r)
      (physicalBlock M s e r) (physicalWeight M s r p) x

omit [Fintype C] in
/-- Seen/nonseen for an ordinary component advances in one real scheduled
    bundle exactly on an original outgoing contact from its source. -/
theorem seen_after_service (M : Model V C) (s : State V C) (b : Edges V)
    (covers : ∀ v,v∈M.scan) {q : Bundle V C} (chosen : next M ∅ ∅ b s=some q) (c : C) :
    c∈(appendBundle M s q).seen ↔ c∈s.seen ∨ ∃ v∈members M c,b s(q.source.vertex,v)=true := by
  have hits := (scheduled_properties M ∅ ∅ b s chosen).2.2.2.2.2.2.1
  constructor
  · intro hc
    rcases mem_union.mp hc with old | new
    · exact Or.inl old
    · obtain ⟨⟨d,w⟩,hq,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp new)
      obtain rfl := eq
      have root := entering_contact _ _ _ _ _ _ (hits ▸ hq)
      exact Or.inr ⟨w,mem_filter.mpr ⟨mem_univ _,root.1⟩,root.2.1⟩
  · rintro (old | ⟨v,member,edge⟩)
    · exact mem_union_left _ old
    · by_cases prev : c∈s.seen
      · exact mem_union_left _ prev
      · obtain ⟨w,hw⟩ := contact_scan_covers M.component q.source.vertex b ∅ M.scan s.seen v c
          (covers v) (mem_filter.mp member).2 edge (by simp) prev
        exact mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(c,w),hits ▸ hw,rfl⟩))

omit [Fintype C] in
/-- No common source creates a new contact to a lower-unentered component
    except the designated direct root. The service may have moved earlier. -/
theorem common_nonroot_no_contact (M : Model V C) (g : Geometry M) (order : List (C × V))
    (unique : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (complete : ∀ a∈order,∀ v,M.component v=some a.1 → (a.1,v)∈order)
    (scan : ∀ v,v∈M.scan) (e : Sym2 V) (k : ℕ) (t : ℝ) (x : Edges V) (u : V) (slow : u∈M.slow)
    (common : ServedBy M order (Function.update x e false) t u) (c : C)
    (notroot : ¬DirectRoot M order x e t c)
    (unseen : c ∉ (lowState M (initial order ∅) (physicalRecord M (initial order ∅) e k t x)).seen) :
    ∀ v∈members M c,Function.update x e true s(u,v)=false := by
  let A := through (withCaps M (Fintype.card V) (Fintype.card V+1)) t
  let s := initial order (∅ : Finset C)
  let r := physicalRecord M s e k t x
  have ga : Geometry A := ⟨g.slow,g.walk_mem,g.walk_nodup⟩
  have valid := valid_prefix A ga ∅ ∅ (Function.update x e false) (Fintype.card V+1) s
    (initial_valid A order ∅ unique fixed) r.lower List.prefix_rfl
  intro v hv
  have comp := (mem_filter.mp hv).2
  have absent : ¬ServedBy M order (Function.update x e false) t v := by
    intro inside
    obtain ⟨h,hh,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp inside)
    exact unseen (valid.seen _ hh c (eq.symm ▸ comp))
  have ne : s(u,v)≠e := fun eq => notroot ⟨u,v,slow,common,comp,absent,eq.symm⟩
  have lowOff : Function.update x e false s(u,v)≠true := fun bit =>
    absent (component_due M g order fixed complete _ t u v v c slow common (scan v) bit comp comp)
  rw [Function.update_of_ne ne] at lowOff ⊢
  cases h : x s(u,v) <;> simp_all

omit [Fintype C] in
theorem hit_block_iff (M : Model V C) (u : V) (c : C) (x : Edges V) :
    (∀ i∈(members M c).map (edgeAt u),x i=false) ↔ ¬∃ v∈members M c,x s(u,v)=true := by
  constructor
  · rintro off ⟨v,vm,on⟩
    have no := off _ (mem_map.mpr ⟨v,vm,rfl⟩)
    simp [on,edgeAt] at no
  · intro none i inside
    obtain ⟨v,hv,rfl⟩ := mem_map.mp inside
    have h : x s(u,v)≠true := fun yes => none ⟨v,hv,yes⟩
    cases z : x s(u,v) <;> simp_all [edgeAt]

omit [Fintype C] in
/-- The original fixed-index upper prefixes resume by their real next bundle
    for one extra unit of fuel; stopped prefixes remain constant. -/
theorem next_fixed_index (M : Model V C) (s : State V C) (b : Edges V) (k : ℕ) :
    let P := bundles M ∅ ∅ b k s
    bundles M ∅ ∅ b (k+1) s=P++(next M ∅ ∅ b (P.foldl (appendBundle M) s)).toList := by
  induction k generalizing s with
  | zero => simp [bundles]; cases next M ∅ ∅ b s <;> rfl
  | succ k ih =>
    cases h : next M ∅ ∅ b s with
    | none => simp [bundles,h]
    | some q => simpa [bundles,h] using congrArg (List.cons q) (ih (appendBundle M s q))

end GTAll.Service
