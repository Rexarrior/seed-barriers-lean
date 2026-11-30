import GTAll.ReplayUpdates
import GTAll.EntryField

namespace GTAll.Service
open Finset GTAll.Revealment GTAll.Energy
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

noncomputable def componentResponse (M : Model V C) (s : State V C) (e : Sym2 V)
    (p : ℝ) (r : PrefixRecord V C) (c : C) : ℝ :=
  let L := lowState M s r
  let U := labels L.history
  let z := (members M c).card
  if switched M U=true ∧ c∉L.seen ∧ ¬recordRoot M e U c then
    (z:ℝ)/survivalFactor p z (M.slow∩U).card *
      normalizedEntry p z (extraRank M s r) (if c∈(upState M s r).seen then 1 else 0)
  else 0

noncomputable def compensated (M : Model V C) (s : State V C) (e : Sym2 V)
    (p : ℝ) (r : PrefixRecord V C) := ∑ c,componentResponse M s e p r c

omit [Fintype V] [Fintype C] in
private theorem never_new_seeded (M : Model V C) (s : State V C) (Q : List (Bundle V C)) :
    s.seen ⊆ (Q.foldl (appendBundle M) s).seen := by
  induction Q generalizing s with
  | nil => exact Subset.rfl
  | cons q qs ih => exact fun _ h => ih _ (mem_union_left _ h)

theorem response_initial (M : Model V C) (s : State V C) (e : Sym2 V) (t p : ℝ) (x : Edges V) :
    compensated M s e p (physicalRecord M s e 0 t x)=0 := by
  apply sum_eq_zero
  intro c _
  unfold componentResponse
  dsimp only
  split
  · rename_i active
    have inc := never_new_seeded M s (physicalRecord M s e 0 t x).lower
    have no : c∉s.seen := fun old => active.2.1 (inc old)
    simp [upState,extraRank,physicalRecord,pairedRecord,bundles,no,normalizedEntry,survivalFactor]
  · rfl

/-- One live component advances from an unhit to a possibly hit status. -/
theorem one_physical_increment {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (h1 : p<1) (J : Finset ι) (x : Bits ι) (h j : ℕ) (z : ℕ) (size : J.card=z)
    (I : ℝ) (hit : I=1-noContact J x) :
    (z:ℝ)/survivalFactor p z h * normalizedEntry p z (j+1) I -
      (z:ℝ)/survivalFactor p z h * normalizedEntry p z j 0 =
      (z:ℝ)/survivalFactor p z (h+(j+1))*hitInnovation p J x := by
  rw [←mul_sub,row_increment h1,hit,factor_add p z h (j+1)]
  simp only [hitInnovation,size,survivalFactor,Nat.mul_one]
  ring

omit [Fintype C] in
/-- Equivalence between the observed service status of an as-yet-unentered
    live component and the row's genuinely fresh original Bernoulli bits. -/
theorem new_component_indicator (M : Model V C) (s : State V C) (x : Edges V) (e : Sym2 V)
    (scan : ∀ v,v∈M.scan) (c : C) {q : Bundle V C} (take : next M ∅ ∅ (Function.update x e true) s=some q)
    (fresh : c∉s.seen) (noForced : e∉(members M c).map (edgeAt q.source.vertex)) :
    (if c∈(appendBundle M s q).seen then (1:ℝ) else 0)=
      1-noContact ((members M c).map (edgeAt q.source.vertex)) x := by
  have eq (v) (hv : v∈members M c) : Function.update x e true s(q.source.vertex,v)=x s(q.source.vertex,v) :=
    Function.update_of_ne (fun h : s(q.source.vertex,v)=e => noForced (mem_map.mpr ⟨v,hv,h⟩)) _ _
  have query : c∈(appendBundle M s q).seen ↔ ∃ v∈members M c,x s(q.source.vertex,v)=true := by
    rw [seen_after_service M s _ scan take c,or_iff_right fresh]
    exact exists_congr fun v => and_congr_right fun hv => by rw [eq v hv]
  by_cases yes : c∈(appendBundle M s q).seen
  · rw [if_pos yes,noContact,if_neg (fun h => (hit_block_iff M _ _ _).mp h (query.mp yes))]
    norm_num
  · have none := (hit_block_iff M _ _ _).mpr (fun hit => yes (query.mpr hit))
    rw [if_neg yes,noContact,if_pos none,sub_self]

/-- Finite telescoping over potential upper service slots; stopped and common
    services have genuine zero increments in this representation. -/
theorem physical_telescope (k : ℕ) (N : ℕ → ℝ) (D : ℕ → ℝ) (start : N 0=0)
    (inc : ∀ j,j<k → D j=N (j+1)-N j) : (∑ j : Fin k,D j)=N k := by
  induction k with
  | zero => simpa using start.symm
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have left : (∑ i : Fin k,D (Fin.castSucc i))=N k := ih (fun j hj => inc j (Nat.lt_succ_of_lt hj))
    rw [left,show D (Fin.last k)=N (k+1)-N k from inc k (Nat.lt_succ_self k)]
    ring

end GTAll.Service
