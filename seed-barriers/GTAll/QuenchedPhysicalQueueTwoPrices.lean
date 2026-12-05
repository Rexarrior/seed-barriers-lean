import GTAll.QuenchedOriginalQueueMismatchMass
import GTAll.ReferenceOriginalAwayStripPrice
import GTAll.ReferenceOriginalClippedTail
import GTAll.QuenchedOriginalServiceSoundness
namespace GTAll.Service
open Finset Set Real MeasureTheory GTAll.Quenched GTAll.Marks GTAll.Path GTAll.Revealment
open Classical
open scoped symmDiff
attribute [local instance 2000] minimumFinEq
attribute [local irreducible] earlyGraphSupremum hybridQueue

/-- On each fixed observed graph, the two rank-error terms in the sign
comparison are priced explicitly by original graph-word moments, before
averaging over the exact seed set. -/
theorem graph_word_queue_two_remaining_prices {n k : ℕ} (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r))
    [DecidableEq H.ConnectedComponent] (S : Finset (Fin n)) (delay : Fin n → ℝ)
    (ord scan : Equiv.Perm (Fin n)) (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    {d q qmin lo m B ℓ kH F X e A U T₃ : ℝ} (np : 0<(n:ℝ)) (dp : 0<d) (p1 : d/n<1)
    (qp : 0<qmin) (qc : qmin≤q) (q1 : q≤1) (lp : 0<lo) (Bp : 0<B) (lg : 1≤ℓ)
    (high : d^7≤n) (deriv : lo*d≤m) (Xn : 0≤X) (An : 0≤A) (Un : 0≤U) (Tn : 0≤T₃) :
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
    let word x := earlyGraphWord r H S delay ord scan walk f x
    let ref x := α F*((ordinaryMass z seen f (wordColumns M (word x)) ⌊F⌋₊:ℝ)-expectedMass M seen p ⌊F⌋₊)
    let Q x h := (hybridQueue M.slow M.seed M.threshold z seen (Fintype.card (Fin n)) f
      (wordColumns M (word x)) (wordMarks (word x)) h:ℝ)
    let residual x := earlyGraphSupremum r H S delay ord scan walk f k p x
    RetainedCenter L a s γ t T kH F → a*retainedMass s (γ*kH) t F*(s-t*F)=1 →
    0≤γ → 0≤t → 0≤s → m≤s-t*T → 0≤retainedMass s (γ*kH) t F →
    t*retainedMass s (γ*kH) t F≤m^2/2 → |(k:ℝ)-kH|≤X*w →
    qmin*d^2/(2*n)≤a → a≤d^2/n → s≤U*d → (∑ i,(z i:ℝ)^3)≤T₃*n*d^2 →
    F∈Icc 0 T → 1≤Δ → |α F|≤A/d →
    P.real ({x | ∀ h≤f,0<Q x h} ∆ {x | 0<(k:ℝ)-kH+ref x})≤
      16*(A+U*B)^2*B*T₃/(qmin*sqrt qmin*lo^2*B^2*d/(16*ℓ^4))^2 +
      P.real {x | e<residual x}+(128*(A+2*U*B)^2*4+32*(2*U*B)^2)*B*T₃/ℓ+
      P.real {x | |(k:ℝ)-kH+ref x|≤e+D+w/sqrt ℓ+a*s^2/2} := by
  intro p T f Δ w M order seen z L a s γ t α D cells I P word ref Q residual center stat gn tn sn slope mass curve budget
    count cap sc cub fc delta anchor
  have mp := (mul_pos lp dp).trans_le deriv
  have la := zero_lt_one.trans_le lg
  have an : 0≤a := by dsimp only [a]; positivity
  have geo := labelled_service_geometry r H S delay scan walk n (n+1) none
  have pos : ∀ v∈M.slow,0<M.threshold v := fun v h => by
    change 0<r v
    exact Nat.zero_lt_of_lt ((by decide : 1<2).trans_le (mem_filter.mp h).2)
  have uniq := graph_initial_nodup r H S _ (labelOrder_unique ord)
  have fixed : ∀ v∈order,M.component v.2=some v.1 := fun v h => ((graph_initial_mem r H S _ _ _).mp h).2.1
  have far := original_away_strip_price M geo pos order uniq fixed np dp p1 qp qc q1 lp Bp la high An Tn Un
    an cap count deriv sn sc tn cub fc (mp.le.trans slope) anchor
  have near := original_clipped_reference_tail M geo pos order uniq fixed np dp p1 (qp.trans_le qc) q1 Bp.le lg An Tn Un an cap sn sc tn cub fc delta (mp.le.trans slope) anchor
  have four := original_queue_sign_mismatch_mass (k:=k) r H S delay ord scan walk p T kH F m Δ w X (sqrt_nonneg _) Xn mp (zero_le_one.trans delta)
    P e (w/sqrt ℓ) center stat gn tn slope mass curve budget
  exact four.trans (add_le_add_right (add_le_add (add_le_add_right far _) near) _)
end GTAll.Service
