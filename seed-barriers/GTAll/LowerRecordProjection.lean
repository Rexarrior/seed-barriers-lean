import GTAll.PairedReadRecord

namespace GTAll.Service
open Finset GTAll.Revealment
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

/-- Lower trace together with the recorded values at its actual addresses,
    excluding the deterministically forced coordinate. -/
noncomputable def lowerProjection (M : Model V C) (s : State V C) (e : Sym2 V) (r : PrefixRecord V C) :=
  (r.lower, splice ((readEdges M (r.lower.foldl (appendBundle M) s).history).erase e) r.observed (fun _ => false))

theorem lower_projection_actual (low up : Model V C) (s : State V C) (e : Sym2 V)
    (fuel k : ℕ) (x : Edges V) :
    let l := bundles low ∅ ∅ (Function.update x e false) fuel s
    lowerProjection low s e (pairedRecord low up s e fuel k x) =
      (l,splice ((readEdges low (l.foldl (appendBundle low) s).history).erase e) x (fun _ => false)) := by
  let l := bundles low ∅ ∅ (Function.update x e false) fuel s
  let h := bundles up ∅ ∅ (Function.update x e true) k s
  let D := (readEdges low (l.foldl (appendBundle low) s).history).erase e
  change (l,splice D (splice (seenPairs low up s e l h) x (fun _ => false)) (fun _ => false)) = (l,splice D x (fun _ => false))
  apply congrArg (fun y : Edges V => (l,y))
  funext i
  by_cases hi : i∈D
  · obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
    have both : i∈seenPairs low up s e l h := Finset.mem_erase.mpr ⟨ne,Finset.mem_union_left _ mem⟩
    simp [splice,hi,both]
  · simp [splice,hi]

end GTAll.Service
