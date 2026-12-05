import GTAll.LowerRecordIsometry

namespace GTAll.Energy
open Finset GTAll.Revealment
open Classical
variable {ι τ C : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq τ] [DecidableEq C]

/-- The rank payment after conditioning on any event visible in the lower
    record. On a positive-mass atom both sides may be divided by its mass. -/
theorem gated_rank_bound {p A S : ℝ} (hp : 0<p) (h1 : p<1) (nn : 0≤S) (k : ℕ)
    (R : Fin k → RowRecord ι τ) (live : τ → Finset C) (block : τ → C → Finset ι) (a : τ → C → ℝ) (take : τ → Bool)
    (pad : ∀ j x,take ((R j).tag x)=false → live ((R j).tag x)=∅)
    (free : ∀ j x c,c∈live ((R j).tag x) → Disjoint ((R j).read ((R j).tag x)) (block ((R j).tag x) c))
    (off : ∀ r c,c∈live r → ∀ d∈live r,c≠d → Disjoint (block r c) (block r d))
    (bound : ∀ j x c,c∈live ((R j).tag x) → |a ((R j).tag x) c|≤A*(block ((R j).tag x) c).card)
    (sizes : ∀ r,∑ c∈live r,((block r c).card:ℝ)^3 ≤ S)
    (earlier : ∀ i j : Fin k,i<j → ∀ x y,(R j).tag x=(R j).tag y →
      rowValue p (R i) live block a x=rowValue p (R i) live block a y)
    (gate : τ → Bool) (lower : Bits ι → Bool) (visible : ∀ j x,gate ((R j).tag x)=lower x) :
    let D j := rowValue p (R j) live block a
    GTAll.Revealment.expect (fun _ => p) (fun x => if lower x then (∑ j,D j x)^2 else 0) ≤
      A^2*p*S*GTAll.Revealment.expect (fun _ => p) (fun x => if lower x then
        ∑ j : Fin k,if take ((R j).tag x) then 1 else 0 else 0) := by
  let L (r : τ) := if gate r then live r else ∅
  let T (r : τ) := gate r && take r
  have sub (r) : L r⊆live r := by cases h : gate r <;> simp [L,h]
  have padded j x (h : T ((R j).tag x)=false) : L ((R j).tag x)=∅ := by
    cases yes : gate ((R j).tag x) with
    | false => simp [L,yes]
    | true =>
      have stop : take ((R j).tag x)=false := by simpa only [T,yes,Bool.true_and] using h
      simp [L,yes,pad j x stop]
  have fr j x c (hc : c∈L ((R j).tag x)) := free j x c (sub _ hc)
  have dis r c (hc : c∈L r) d (hd : d∈L r) (ne : c≠d) := off r c (sub _ hc) d (sub _ hd) ne
  have coeff j x c (hc : c∈L ((R j).tag x)) := bound j x c (sub _ hc)
  have sz r : (∑ c∈L r,((block r c).card:ℝ)^3)≤S := by
    cases flag : gate r <;> simp [L,flag,nn,sizes]
  have strip j x : rowValue p (R j) L block a x=
      if lower x then rowValue p (R j) live block a x else 0 := by
    cases h : lower x <;> simp [rowValue,responseRow,L,visible,h]
  have past (i j : Fin k) (lt : i<j) (x y) (same : (R j).tag x=(R j).tag y) :
      rowValue p (R i) L block a x=rowValue p (R i) L block a y := by
    rw [strip,strip,←visible j x,←visible j y,same,earlier i j lt x y same]
  have pay := attained_rank_bound hp h1 nn k R L block a T padded fr dis coeff sz past
  have left (x : Bits ι) : (∑ j,rowValue p (R j) L block a x)^2=
      if lower x then (∑ j,rowValue p (R j) live block a x)^2 else 0 := by
    cases h : lower x <;> simp [strip,h]
  have right (x : Bits ι) : (∑ j,if T ((R j).tag x) then (1:ℝ) else 0)=
      if lower x then ∑ j,if take ((R j).tag x) then 1 else 0 else 0 := by
    cases h : lower x <;> simp [T,visible,h]
  simpa only [left,right] using pay

end GTAll.Energy
