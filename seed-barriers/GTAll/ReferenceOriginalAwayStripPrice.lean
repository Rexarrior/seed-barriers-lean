import GTAll.ReferenceOriginalSeparationPrice
import GTAll.ReferenceOriginalSeparationScale
namespace GTAll.Service
open Real Set Finset MeasureTheory GTAll.Quenched GTAll.Revealment GTAll.Path
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

/-- The far-rank term of the four-term physical mismatch estimate has
a uniform explicit price on the original edge-and-completion tape. -/
theorem original_away_strip_price (M : Model V C) (geo : Geometry M)
    (pos : ∀ v∈M.slow,0<M.threshold v) (order : List (C×V))
    (uniq : (order.map Prod.snd).Nodup) (fixed : ∀ v∈order,M.component v.2=some v.1)
    {n d q qmin lo slope B ℓ F A T U m s b t : ℝ}
    (np : 0<n) (dp : 0<d) (p1 : d/n<1) (qp : 0<qmin) (qc : qmin≤q) (q1 : q≤1)
    (lp : 0<lo) (Bp : 0<B) (lg : 0<ℓ) (high : d^7≤n)
    (An : 0≤A) (Tn : 0≤T) (Un : 0≤U) (mn : 0≤m) (mc : m≤d^2/n)
    (count : qmin*d^2/(2*n)≤m) (derivative : lo*d≤slope)
    (sn : 0≤s) (sc : s≤U*d) (tn : 0≤t)
    (cub : (∑ c : C,((members M c).card:ℝ)^3)≤T*n*d^2) :
    let H := B*n/d^4
    let Δ := H/ℓ^2
    let α (h : ℝ) := m*retainedMass s b t h
    let f := ⌊H⌋₊
    let cells := randomEdges M.slow
    let I := PhysicalCell V f (Fintype.card V)
    let S := initial order (∅ : Finset C)
    let P := Measure.pi (fun _ : ↥cells ⊕ I => coin (d/n) p1.le)
    let col (x : ↥cells ⊕ I → Bool) := wordColumns M
      (physicalWord M (liftFree cells (fun e => x (.inl e))) f (Fintype.card V) S (fun i => x (.inr i)))
    let z (c : C) := (members M c).card
    let Z x h := (ordinaryMass z S.seen f (col x) h:ℝ)-expectedMass M S.seen (d/n) h
    F∈Icc 0 H → 0≤s-t*H → |α F|≤A/d →
    P.real {x | m*slope^2/4*Δ^2 < 2*max (running (fun h => α h*Z x h) f) |α F*Z x ⌊F⌋₊|} ≤
      16*(A+U*B)^2*B*T/(qmin*sqrt qmin*lo^2*B^2*d/(16*ℓ^4))^2 := by
  intro H Δ α f cells I S P col z Z fc good anchor
  have scale := physical_curvature_separation_scale np dp qp qc lp Bp lg high count derivative
  have price := original_reference_separation_price M geo pos order uniq fixed
    np dp p1 (qp.trans_le qc) q1 Bp.le An Tn Un mn mc sn sc tn scale.1 cub fc good anchor
  apply le_trans (measureReal_mono (μ:=P) ?_) price
  intro x hx
  change _ < 2*max (running (fun h => α h*Z x h) f) |α F*Z x ⌊F⌋₊| at hx
  exact lt_of_mul_lt_mul_left (scale.2.trans_lt hx) (by norm_num : (0:ℝ)≤2)
end GTAll.Service
