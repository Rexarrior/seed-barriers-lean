import GTAll.QuenchedFrozenIndicatorMismatch
import GTAll.QuenchedOriginalQueueMismatchMass
namespace GTAll.Service
open Finset Set MeasureTheory GTAll.Quenched GTAll.Path GTAll.Revealment GTAll.Clocks GTAll.Marks GTAll.ERCenter
open Classical
open scoped symmDiff
attribute [local instance 2000] minimumFinEq

/-- Misclassification of the actual terminal event by the reference sign
on a single shared original tape. The middle-closure and attained-rank
costs are followed by the four errors for the same reference word. -/
theorem original_terminal_reference_indicator_price {n k : ℕ} (r : Fin n → ℕ) (positive : ∀ v,0<r v)
    (H : SimpleGraph {v // r v=1}) (S : Finset (Fin n)) (delay : Fin n → ℝ) (delay0 : ∀ v,0≤delay v)
    (ord scan : Equiv.Perm (Fin n)) (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (target : ℕ) {d c cutoff B : ℝ} (np : 0<(n:ℝ)) (dp : 0<d) (cp : 0<c) (lp : 0≤cutoff) (p1 : d/n<1)
    (big : 8*c*(cutoff+1)≤B) (deg : 8*B/c^2≤d) (size : 2≤B*n/d^4)
    (second : (n:ℝ)/(2*c)≤ordinaryPower H 2) (third : ordinaryPower H 3≤2*n*d^2/c^3)
    (room : ⌊B*n/d^4⌋₊≤n) (apart : ⌊B*n/d^4⌋₊+(Finset.univ.filter (fun v => r v=1)).card<target)
    (kH F m Δ w X e o : ℝ) (wn : 0≤w) (Xn : 0≤X) (mp : 0<m) (dn : 0≤Δ) :
    let T := B*n/d^4
    let p := d/n
    let f := ⌊T⌋₊
    let M := graphModel r H S delay (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let order := graphInitial r H S (labelOrder ord)
    let seen := (initial order (∅ : Finset H.ConnectedComponent)).seen
    let z (i : H.ConnectedComponent) := (members M i).card
    let L := (M.slow.card:ℝ)/n
    let M₂ := ((M.slow.filter (fun v => M.threshold v=2)).card:ℝ)
    let a := M₂*p^2
    let s := 1+p*ordinaryPower H 2
    let γ := ordinaryPower H 2/n
    let t := p^2*ordinaryPower H 3
    let ρ (h : ℝ) := retainedMass s (γ*k) t h
    let u := ⌊F-max Δ 1⌋₊
    let v := min f ⌈F+max Δ 1⌉₊-u
    let D := X*w*(|L-1|+γ*(1/m+a*s*T))+a*γ^2*(X*w)^2/2
    let tape := ↥(randomEdges M.slow) ⊕ PhysicalCell (Fin n) f (Fintype.card (Fin n)) → Bool
    let cells := randomEdges M.slow
    let coins := coin p p1.le
    let law := Measure.pi (fun _ : ↥cells => coins)
    let P := Measure.pi (fun _ : ↥cells ⊕ PhysicalCell (Fin n) f (Fintype.card (Fin n)) => coins)
    let actual (bits : ↥cells → Bool) := (closure (graphFromObservation r H bits) r S).card
    RetainedCenter L a s γ t T kH F → a*retainedMass s (γ*kH) t F*(s-t*F)=1 →
    0≤γ → 0≤t → m≤s-t*T → 0≤retainedMass s (γ*kH) t F →
    t*retainedMass s (γ*kH) t F≤m^2/2 → |(k:ℝ)-kH|≤X*w →
    let word (x : tape) := earlyGraphWord r H S delay ord scan walk f x
    let Z (x : tape) (h : ℕ) := (ordinaryMass z seen f (wordColumns M (word x)) h:ℝ)-expectedMass M seen p h
    let Y (x : tape) (h : ℕ) := a*ρ h*Z x h
    let ref (x : tape) := a*ρ F*Z x ⌊F⌋₊
    let residual (x : tape) := earlyGraphSupremum r H S delay ord scan walk f k p x
    let osc (x : tape) := running (fun j => Y x (u+j)-ref x) v
    P.real ({x : tape | target≤actual (fun i => x (.inl i))} ∆ {x | 0<(k:ℝ)-kH+ref x})≤
      law.real {b | ⌊cutoff*n/d^3⌋₊<actual b ∧ actual b<target}+(32*B/c^3)*d^5/n+
      (P.real {x | a*m^2/4*Δ^2<2*max (running (Y x) f) |ref x|}+
      P.real {x | e<residual x}+P.real {x | o<osc x}+
      P.real {x | |(k:ℝ)-kH+ref x|≤e+D+o+a*s^2/2}) := by
  intro T p f M order seen z L M₂ a s γ t ρ u v D tape cells coins law P actual center stat gn tn sl mass curve budget
    word Z Y ref residual osc
  let Q (x : tape) (h : ℕ) := (hybridQueue M.slow M.seed M.threshold z seen (Fintype.card (Fin n)) f
    (wordColumns M (word x)) (wordMarks (word x)) h : ℝ)
  let I := PhysicalCell (Fin n) f (Fintype.card (Fin n))
  let J := Measure.pi (fun _ : I => coins)
  let join := MeasurableEquiv.sumPiEquivProdPi (fun _ : ↥cells ⊕ I => Bool)
  let A := {x : tape | target≤actual (fun i => x (.inl i))}
  let live := {x : tape | ∀ j≤f,0<Q x j}
  let signed := {x : tape | 0<(k:ℝ)-kH+ref x}
  let prodBad := (({b | target≤actual b} ×ˢ (Set.univ : Set (I → Bool))) ∆
    {z : (↥cells → Bool) × (I → Bool) | Sum.elim z.1 z.2 ∈ live})
  have joint : P.map join=law.prod J := (measurePreserving_sumPiEquivProdPi (fun _ : ↥cells ⊕ I => coins)).map_eq
  have tapeEq (x : tape) : Sum.elim (join x).1 (join x).2=x := by funext i; cases i <;> rfl
  have pre : join ⁻¹' prodBad=A ∆ live := by
    ext x
    simp only [prodBad,Set.mem_preimage,Set.mem_symmDiff,Set.mem_prod,Set.mem_univ,true_and,and_true,
      Set.mem_setOf_eq,tapeEq,A]
    rfl
  have first := frozen_terminal_indicator_vs_queue r positive H S delay delay0 ord scan walk target np dp cp lp p1
    big deg size second third room apart J
  have priced : (law.prod J).real prodBad≤law.real {b | ⌊cutoff*n/d^3⌋₊<actual b ∧ actual b<target}+(32*B/c^3)*d^5/n := by
    simpa only [prodBad,live,Q,Set.mem_setOf_eq,Int.cast_pos] using first
  rw [←joint,map_measureReal_apply join.measurable MeasurableSet.of_discrete,pre] at priced
  have nextPrice := original_queue_sign_mismatch_mass (k:=k) r H S delay ord scan walk p T kH F m Δ w X
    wn Xn mp dn P e o center stat gn tn sl mass curve budget
  apply (measureReal_mono (μ:=P) (show A ∆ signed ⊆ (A ∆ live)∪(live ∆ signed) by
    intro x hx
    simp only [Set.mem_union,Set.mem_symmDiff] at *
    tauto)).trans
  exact (measureReal_union_le _ _).trans (add_le_add priced nextPrice)
end GTAll.Service
