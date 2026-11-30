import GTAll.QuenchedFrozenIndicatorMismatch
import GTAll.QuenchedPhysicalQueueTwoPrices
namespace GTAll.Service
open Finset Set Real MeasureTheory GTAll.ERCenter GTAll.Quenched GTAll.Marks GTAll.Path GTAll.Revealment
open Classical
open scoped symmDiff
attribute [local instance 2000] minimumFinEq
attribute [local irreducible] earlyGraphSupremum hybridQueue

/-- Original terminal sign mismatch on a common graph and exact seed,
with both rank noise prices and the cost of stopping below the large target
computed from the actual physical tape. The remaining random costs are
the middle terminal gap, the early residual and the moving sign strip. -/
theorem original_terminal_sign_with_rank_prices {n k : ℕ} (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r))
    (positive : ∀ v,0<r v) (S : Finset (Fin n)) (delay : Fin n → ℝ) (delay0 : ∀ v,0≤delay v)
    (ord scan : Equiv.Perm (Fin n)) (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    {d q qmin lo m B ℓ kH F X e A U T₃ : ℝ} (np : 0<(n:ℝ)) (dp : 0<d) (p1 : d/n<1)
    (qp : 0<qmin) (qc : qmin≤q) (q1 : q≤1) (lp : 0<lo) (Bp : 0<B) (lg : 1≤ℓ)
    (high : d^7≤n) (deriv : lo*d≤m) (Xn : 0≤X) (An : 0≤A) (Un : 0≤U) (Tn : 0≤T₃)
    (target : ℕ) {c cutoff : ℝ} (cp : 0<c) (cn : 0≤cutoff)
    (big : 8*c*(cutoff+1)≤B) (deg : 8*B/c^2≤d) (size : 2≤B*n/d^4)
    (second : (n:ℝ)/(2*c)≤ordinaryPower H 2) (third : ordinaryPower H 3≤2*n*d^2/c^3)
    (room : ⌊B*n/d^4⌋₊≤n) (apart : ⌊B*n/d^4⌋₊+(Finset.univ.filter (fun v => r v=1)).card<target) :
    let p := d/n
    let T := B*n/d^4
    let f := ⌊T⌋₊
    let Δ := T/ℓ^2
    let w := sqrt (n/(q*d^3))
    let M := graphModel r H S delay (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let order := graphInitial r H S (labelOrder ord)
    let seen := (initial order (∅ : Finset H.ConnectedComponent)).seen
    let z (i : H.ConnectedComponent) := (members M i).card
    let L := (M.slow.card:ℝ)/n
    let a := ((M.slow.filter (fun v => M.threshold v=2)).card:ℝ)*p^2
    let s := 1+p*ordinaryPower H 2
    let γ := ordinaryPower H 2/n
    let t := p^2*ordinaryPower H 3
    let α (h : ℝ) := a*retainedMass s (γ*k) t h
    let D := X*w*(|L-1|+γ*(1/m+a*s*T))+a*γ^2*(X*w)^2/2
    let cells := randomEdges M.slow
    let I := PhysicalCell (Fin n) f (Fintype.card (Fin n))
    let P := Measure.pi (fun _ : ↥cells ⊕ I => coin p p1.le)
    let law := Measure.pi (fun _ : ↥cells => coin p p1.le)
    let actual (b : ↥cells → Bool) := (closure (graphFromObservation r H b) r S).card
    let word x := earlyGraphWord r H S delay ord scan walk f x
    let ref x := α F*((ordinaryMass z seen f (wordColumns M (word x)) ⌊F⌋₊:ℝ)-expectedMass M seen p ⌊F⌋₊)
    let residual x := earlyGraphSupremum r H S delay ord scan walk f k p x
    RetainedCenter L a s γ t T kH F → a*retainedMass s (γ*kH) t F*(s-t*F)=1 →
    0≤γ → 0≤t → 0≤s → m≤s-t*T → 0≤retainedMass s (γ*kH) t F →
    t*retainedMass s (γ*kH) t F≤m^2/2 → |(k:ℝ)-kH|≤X*w →
    qmin*d^2/(2*n)≤a → a≤d^2/n → s≤U*d → (∑ i,(z i:ℝ)^3)≤T₃*n*d^2 →
    F∈Icc 0 T → 1≤Δ → |α F|≤A/d →
    P.real ({x | target≤actual (fun i => x (.inl i))} ∆ {x | 0<(k:ℝ)-kH+ref x})≤
      law.real {b | ⌊cutoff*n/d^3⌋₊<actual b ∧ actual b<target}+(32*B/c^3)*d^5/n+(
      16*(A+U*B)^2*B*T₃/(qmin*sqrt qmin*lo^2*B^2*d/(16*ℓ^4))^2 +
      P.real {x | e<residual x}+(128*(A+2*U*B)^2*4+32*(2*U*B)^2)*B*T₃/ℓ+
      P.real {x | |(k:ℝ)-kH+ref x|≤e+D+w/sqrt ℓ+a*s^2/2}) := by
  intro p T f Δ w M order seen z L a s γ t α D cells I P law actual word ref residual center stat gn tn sn slope mass curve budget
    count cap sc cub fc delta anchor
  let Q x h := (hybridQueue M.slow M.seed M.threshold z seen (Fintype.card (Fin n)) f
    (wordColumns M (word x)) (wordMarks (word x)) h:ℝ)
  let J := Measure.pi (fun _ : I => coin p p1.le)
  let join := MeasurableEquiv.sumPiEquivProdPi (fun _ : ↥cells ⊕ I => Bool)
  let success := {x : (↥cells ⊕ I → Bool) | target≤actual (fun i => x (.inl i))}
  let live := {x : (↥cells ⊕ I → Bool) | ∀ j≤f,0<Q x j}
  let signed := {x : (↥cells ⊕ I → Bool) | 0<(k:ℝ)-kH+ref x}
  let prodBad := (({b | target≤actual b} ×ˢ (Set.univ : Set (I → Bool))) ∆
    {z : (↥cells → Bool) × (I → Bool) | Sum.elim z.1 z.2 ∈ live})
  have joint : P.map join=law.prod J := (measurePreserving_sumPiEquivProdPi (fun _ : ↥cells ⊕ I => coin p p1.le)).map_eq
  have tapeEq (x : (↥cells ⊕ I → Bool)) : Sum.elim (join x).1 (join x).2=x := by funext i; cases i <;> rfl
  have pre : join ⁻¹' prodBad=success ∆ live := by
    ext x
    simp only [prodBad,Set.mem_preimage,Set.mem_symmDiff,Set.mem_prod,Set.mem_univ,true_and,and_true,
      Set.mem_setOf_eq,tapeEq,success]
    rfl
  have first := frozen_terminal_indicator_vs_queue r positive H S delay delay0 ord scan walk target np dp cp cn p1
    big deg size second third room apart J
  have priced : (law.prod J).real prodBad≤law.real {b | ⌊cutoff*n/d^3⌋₊<actual b ∧ actual b<target}+(32*B/c^3)*d^5/n := by
    simpa only [prodBad,live,Q,Set.mem_setOf_eq,Int.cast_pos] using first
  rw [←joint,map_measureReal_apply join.measurable MeasurableSet.of_discrete,pre] at priced
  have nextPrice := graph_word_queue_two_remaining_prices (k:=k) (kH:=kH) (F:=F) (e:=e) r H S delay ord scan walk
    np dp p1 qp qc q1 lp Bp lg high deriv Xn An Un Tn center stat gn tn sn slope mass curve budget count cap sc cub fc delta anchor
  apply (measureReal_mono (μ:=P) (show success ∆ signed ⊆ (success ∆ live)∪(live ∆ signed) by
    intro x hx
    simp only [Set.mem_union,Set.mem_symmDiff] at *
    tauto)).trans
  exact (measureReal_union_le _ _).trans (add_le_add priced nextPrice)
end GTAll.Service
