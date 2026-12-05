import GTAll.RecordConditioning

namespace GTAll.Service

open Finset GTAll.Revealment GTAll.Energy
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

/-- Conditioning on the actual complete forced-lower trace together with its
    inspected address/value pairs leaves all unread bits under their original
    joint product law. The attained conditioning event has positive mass. -/
theorem completed_lower_conditional_law (M : Model V C) (g : Geometry M)
    (T : Finset V) (blocked : Finset C) (e : Sym2 V) (ref : Edges V) (f : ℕ)
    (s : State V C) {p : ℝ} (hp : 0<p) (h1 : p<1) :
    let run := fun x : Edges V => bundles M T blocked (Function.update x e false) f s
    let J := (readEdges M (((run ref).foldl (appendBundle M) s).history)).erase e
    let χ := fun x : Edges V => if run x=run ref ∧ ∀ i∈J,x i=ref i then (1:ℝ) else 0
    0 < GTAll.Revealment.expect (fun _ => p) χ ∧
      ∀ F : Edges V → ℝ, (∀ x y,(∀ i∉J,x i=y i) → F x=F y) →
      GTAll.Revealment.expect (fun _ => p) (fun b => χ b*F b) /
        GTAll.Revealment.expect (fun _ => p) χ = GTAll.Revealment.expect (fun _ => p) F := by
  classical
  dsimp only
  let run := fun x : Edges V => bundles M T blocked (Function.update x e false) f s
  let J := (readEdges M (((run ref).foldl (appendBundle M) s).history)).erase e
  let χ (x : Edges V) : ℝ := if run x=run ref ∧ ∀ i∈J,x i=ref i then 1 else 0
  have fiber : χ=recordIndicator J ref := by
    funext x
    have eq := lower_record_fiber M g T blocked e ref x f s
    change (run x=run ref ∧ ∀ i∈J,x i=ref i) ↔ ∀ i∈J,x i=ref i at eq
    unfold χ recordIndicator
    by_cases same : ∀ i∈J,x i=ref i
    · rw [if_pos (eq.mpr same),if_pos same]
    · rw [if_neg (fun h => same (eq.mp h)),if_neg same]
  change 0 < GTAll.Revealment.expect (fun _ => p) χ ∧
    ∀ F : Edges V → ℝ,(∀ x y,(∀ i∉J,x i=y i) → F x=F y) →
      GTAll.Revealment.expect (fun _ => p) (fun b => χ b*F b) /
        GTAll.Revealment.expect (fun _ => p) χ=GTAll.Revealment.expect (fun _ => p) F
  rw [fiber]
  exact ⟨record_positive J ref hp h1,fun F h => unread_conditional J ref hp h1 F h⟩

/-- The original undirected edges from a new source to a component containing
    no previously used vertex are all outside the lower record. -/
theorem unseen_component_row (M : Model V C) (H : List (Event V)) (u : V) (c : C)
    (fresh : u∉labels H) (unentered : Disjoint (members M c) (labels H)) :
    Disjoint ((members M c).map (edgeAt u)) (readEdges M H) := by
  apply Finset.disjoint_left.mpr
  intro e he read
  obtain ⟨v,hv,rfl⟩ := mem_map.mp he
  obtain ⟨w,hw,hwv⟩ := (mem_filter.mp read).2
  change w ∈ s(u,v) at hwv
  rcases Sym2.mem_iff.mp hwv with rfl | rfl
  · exact fresh hw
  · exact Finset.disjoint_left.mp unentered hv hw

/-- Distinct components use disjoint sets of physical Bernoulli bits at
    a single unreached source row. -/
theorem component_rows_disjoint (M : Model V C) (u : V) {c d : C} (ne : c≠d) :
    Disjoint ((members M c).map (edgeAt u)) ((members M d).map (edgeAt u)) := by
  apply Finset.disjoint_left.mpr
  intro e hc hd
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hc
  obtain ⟨w,hw,eq⟩ := mem_map.mp hd
  have same := (edgeAt u).injective eq
  subst w
  exact ne (Option.some.inj ((mem_filter.mp hv).2.symm.trans (mem_filter.mp hw).2))

end GTAll.Service
