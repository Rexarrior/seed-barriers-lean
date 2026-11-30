import GTAll.PairedFresh
import GTAll.PhysicalRoot
import GTAll.AdaptiveVariance

namespace GTAll.Service
open Finset GTAll.Revealment GTAll.Energy
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

noncomputable def lowState (M : Model V C) (s : State V C) (r : PrefixRecord V C) :=
  r.lower.foldl (appendBundle M) s

noncomputable def upState (M : Model V C) (s : State V C) (r : PrefixRecord V C) :=
  r.upper.foldl (appendBundle M) s

def recordRoot (M : Model V C) (e : Sym2 V) (used : Finset V) (c : C) : Prop :=
  ∃ u∈M.slow,∃ w,u∈used ∧ M.component w=some c ∧ w∉used ∧ e=s(u,w)

def switched (M : Model V C) (used : Finset V) : Bool :=
  decide (used.card≤M.massCap ∧ (M.slow∩used).card<M.serviceCap)

noncomputable def rowSlot (M : Model V C) (s : State V C) (e : Sym2 V) (r : PrefixRecord V C) :=
  winner M ∅ (Function.update r.observed e true) (upState M s r)

noncomputable def extraSlot (M : Model V C) (s : State V C) (e : Sym2 V) (r : PrefixRecord V C) : Option V :=
  let U := labels (lowState M s r).history
  if switched M U then ((rowSlot M s e r).map fun w => (ofLex w).2).filter (fun u => decide (u∉U))
  else none

noncomputable def extraRank (M : Model V C) (s : State V C) (r : PrefixRecord V C) : ℕ :=
  let U := labels (lowState M s r).history
  (r.upper.filter fun q => decide (q.source.vertex∉U)).length

noncomputable def liveComponents (M : Model V C) (s : State V C) (e : Sym2 V) (r : PrefixRecord V C) : Finset C :=
  let U := labels (lowState M s r).history
  if (extraSlot M s e r).isSome then
    univ.filter fun c => c∉(lowState M s r).seen ∧ c∉(upState M s r).seen ∧ ¬recordRoot M e U c
  else ∅

noncomputable def physicalBlock (M : Model V C) (s : State V C) (e : Sym2 V) (r : PrefixRecord V C) (c : C) :=
  match extraSlot M s e r with
  | none => ∅
  | some u => (members M c).map (edgeAt u)

noncomputable def physicalWeight (M : Model V C) (s : State V C) (r : PrefixRecord V C) (p : ℝ) (c : C) :=
  let z := (members M c).card
  let h := (M.slow∩labels (lowState M s r).history).card + (extraRank M s r+1)
  (z:ℝ)/survivalFactor p z h

noncomputable def physicalRecord (M : Model V C) (s : State V C) (e : Sym2 V) (k : ℕ) (t : ℝ) (x : Edges V) :=
  let A := through (withCaps M (Fintype.card V) (Fintype.card V+1)) t
  pairedRecord A M s e (Fintype.card V+1) k x

omit [Fintype C] in
theorem lower_labels_exact (M : Model V C) (order : List (C × V)) (e : Sym2 V) (k : ℕ) (t : ℝ) (x : Edges V) :
    (lowState M (initial order ∅) (physicalRecord M (initial order ∅) e k t x)).history =
      fullHistory M order (Function.update x e false) t := rfl

omit [Fintype C] in
theorem record_root_exact (M : Model V C) (order : List (C × V)) (e : Sym2 V) (k : ℕ) (t : ℝ) (x : Edges V) (c : C) :
    recordRoot M e (labels (lowState M (initial order ∅) (physicalRecord M (initial order ∅) e k t x)).history) c ↔
      DirectRoot M order x e t c := by
  simp only [lower_labels_exact,recordRoot,DirectRoot,ServedBy]
  aesop

omit [Fintype C] in
theorem physical_switch (M : Model V C) (order : List (C × V)) (e : Sym2 V) (k : ℕ) (t : ℝ) (x : Edges V) :
    switched M (labels (lowState M (initial order ∅) (physicalRecord M (initial order ∅) e k t x)).history)=true ↔
      ¬crossesCaps M order (Function.update x e false) t := by
  simp [switched,crossesCaps,lower_labels_exact]

theorem live_block_card (M : Model V C) (s : State V C) (e : Sym2 V) (r : PrefixRecord V C)
    {c : C} (live : c∈liveComponents M s e r) : (physicalBlock M s e r c).card=(members M c).card := by
  cases slot : extraSlot M s e r with
  | none => simp [liveComponents,slot] at live
  | some u => simp [physicalBlock,slot]

theorem live_blocks_pairwise (M : Model V C) (s : State V C) (e : Sym2 V) (r : PrefixRecord V C)
    (c : C) (hc : c∈liveComponents M s e r) (d : C) (_ : d∈liveComponents M s e r) (ne : c≠d) :
    Disjoint (physicalBlock M s e r c) (physicalBlock M s e r d) := by
  cases slot : extraSlot M s e r with
  | none => simp [liveComponents,slot] at hc
  | some u => simpa [physicalBlock,slot] using component_rows_disjoint M u ne

omit [Fintype V] [Fintype C] in
/-- Count a single appended physical service while holding the complete
    lower trace fixed. -/
theorem rank_append (M : Model V C) (s : State V C) (r v : PrefixRecord V C) (q : Bundle V C)
    (lo : v.lower=r.lower) (hi : v.upper=r.upper++[q]) :
    extraRank M s v=extraRank M s r+(if q.source.vertex∈labels (lowState M s r).history then 0 else 1) := by
  let U := labels (lowState M s r).history
  let pred (z : Bundle V C) := decide (z.source.vertex∉U)
  have low : lowState M s v=lowState M s r := by simp only [lowState,lo]
  simp only [extraRank,low,hi,List.filter_append,List.length_append]
  by_cases inside : q.source.vertex∈U
  · change (r.upper.filter pred).length+([q].filter pred).length = (r.upper.filter pred).length+(if q.source.vertex∈U then 0 else 1)
    simp [pred,inside]
  · change (r.upper.filter pred).length+([q].filter pred).length = (r.upper.filter pred).length+(if q.source.vertex∈U then 0 else 1)
    simp [pred,inside]

end GTAll.Service
