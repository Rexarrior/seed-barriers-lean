import GTAll.AttainedPayments

namespace GTAll.Energy
open Finset GTAll.Revealment
open Classical
variable {ι τ C : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq τ] [DecidableEq C]

omit [DecidableEq C] in
/-- Atomwise stopped isometry. A test determined by the frozen lower
    history is measurable on every later record. Keeping the test on both
    sides makes the equality valid even for an empty conditioning atom. -/
theorem gated_isometry {p : ℝ} (hp : 0<p) (h1 : p<1) (k : ℕ)
    (R : Fin k → RowRecord ι τ) (live : τ → Finset C)
    (block : τ → C → Finset ι) (a : τ → C → ℝ)
    (free : ∀ j x c,c∈live ((R j).tag x) → Disjoint ((R j).read ((R j).tag x)) (block ((R j).tag x) c))
    (earlier : ∀ i j : Fin k,i<j → ∀ x y,(R j).tag x=(R j).tag y →
      rowValue p (R i) live block a x=rowValue p (R i) live block a y)
    (gate : τ → Bool) (lower : Bits ι → Bool) (visible : ∀ j x,gate ((R j).tag x)=lower x) :
    let D j := rowValue p (R j) live block a
    GTAll.Revealment.expect (fun _ => p) (fun x => if lower x then (∑ j,D j x)^2 else 0) =
      ∑ j,GTAll.Revealment.expect (fun _ => p) (fun x => if lower x then (D j x)^2 else 0) := by
  let D j := rowValue p (R j) live block a
  let T j (x : Bits ι) := if lower x then D j x else 0
  have orth (i j : Fin k) (lt : i<j) :
      GTAll.Revealment.expect (fun _ => p) (fun x => T i x*T j x)=0 := by
    let Q := attainedRecord (R j)
    let W (r : Set.range (R j).tag) := if gate r.val then D i ((R j).ref r.val) else 0
    have fr (r : Set.range (R j).tag) (c : C) (hc : c∈live r.val) : Disjoint (Q.read r) (block r.val c) := by
      obtain ⟨x,eq⟩ := r.property
      rw [←eq] at hc
      change Disjoint ((R j).read r.val) (block r.val c)
      rw [←eq]; exact free j x c hc
    have prod (x : Bits ι) : T i x*T j x=W (Q.tag x)*D j x := by
      have compare := earlier i j lt x ((R j).ref ((R j).tag x))
        (((R j).fiber x _).mpr (fun _ _ => rfl)).symm
      change (if lower x then D i x else 0)*(if lower x then D j x else 0)=
        (if gate ((R j).tag x) then D i ((R j).ref ((R j).tag x)) else 0)*D j x
      rw [visible j x]
      cases hx : lower x <;> simp [D,compare]
    simp_rw [prod]
    exact predictable_row_center hp h1 Q (fun r => live r.val) (fun r => block r.val) (fun r => a r.val) W fr
  have total x : (∑ j,T j x)^2=(if lower x then (∑ j,D j x)^2 else 0) := by
    cases h : lower x <;> simp [T,h]
  have each j x : (T j x)^2=(if lower x then (D j x)^2 else 0) := by
    cases h : lower x <;> simp [T,h]
  simpa only [total,each] using stopped_second_moment k (fun _ => p) T orth

end GTAll.Energy
