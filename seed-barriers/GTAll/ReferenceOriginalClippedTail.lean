import GTAll.ReferenceOriginalClippedMoment
namespace GTAll.Service
open Real Set Finset MeasureTheory GTAll.Quenched GTAll.Revealment GTAll.Path GTAll.Marks
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

/-- On the original completed word, the reference oscillation exceeds its
actual scale divided by the square root of log n with probability O(1/log n).
The same real coefficient and integer anchor occur on both sides of the strip. -/
theorem original_clipped_reference_tail (M : Model V C) (geo : Geometry M)
    (pos : ∀ v∈M.slow,0<M.threshold v) (order : List (C×V))
    (uniq : (order.map Prod.snd).Nodup) (fixed : ∀ v∈order,M.component v.2=some v.1)
    {n d q B ℓ F A T U m s b t : ℝ} (np : 0<n) (dp : 0<d) (p1 : d/n<1)
    (qp : 0<q) (q1 : q≤1) (bn : 0≤B) (lg : 1≤ℓ) (An : 0≤A) (Tn : 0≤T) (Un : 0≤U)
    (mn : 0≤m) (mc : m≤d^2/n) (sn : 0≤s) (sc : s≤U*d) (tn : 0≤t)
    (cub : (∑ c : C,((members M c).card:ℝ)^3)≤T*n*d^2) :
    let H := B*n/d^4
    let Δ := H/ℓ^2
    let w := sqrt (n/(q*d^3))
    let α (h : ℝ) := m*retainedMass s b t h
    let f := ⌊H⌋₊
    let u := ⌊F-max Δ 1⌋₊
    let v := min f ⌈F+max Δ 1⌉₊-u
    let S := initial order ∅
    let cells := randomEdges M.slow
    let I := PhysicalCell V f (Fintype.card V)
    let P := Measure.pi (fun _ : ↥cells ⊕ I => coin (d/n) p1.le)
    let col (x : ↥cells ⊕ I → Bool) := wordColumns M
      (physicalWord M (liftFree cells (fun e => x (.inl e))) f (Fintype.card V) S (fun i => x (.inr i)))
    let z (c : C) := (members M c).card
    let Z x h := (ordinaryMass z S.seen f (col x) h:ℝ)-expectedMass M S.seen (d/n) h
    F∈Icc 0 H → 1≤Δ → 0≤s-t*H → |α F|≤A/d →
    P.real {x | w/sqrt ℓ < running (fun j => α (u+j:ℕ)*Z x (u+j)-α F*Z x ⌊F⌋₊) v}≤(128*(A+2*U*B)^2*4+32*(2*U*B)^2)*B*T/ℓ := by
  intro H Δ w α f u v S cells I P col z Z fc wide slope anchor
  let osc x := running (fun j => α (u+j:ℕ)*Z x (u+j)-α F*Z x ⌊F⌋₊) v
  let K := (128*(A+2*U*B)^2*4+32*(2*U*B)^2)*B*T
  have wp : 0<w := sqrt_pos.mpr (div_pos np (mul_pos qp (pow_pos dp 3)))
  have el : 0<ℓ := zero_lt_one.trans_le lg
  have root := sqrt_pos.mpr el
  have price := original_clipped_reference_moment M geo pos order uniq fixed np dp p1 qp q1 bn lg An Tn Un
    mn mc sn sc tn cub fc wide slope anchor
  change (∫ x,(osc x)^2 ∂P)/w^2≤K/ℓ^2 at price
  have inc : {x | w/sqrt ℓ < osc x}⊆{x | (w/sqrt ℓ)^2≤(osc x)^2} :=
    fun x hx => pow_le_pow_left₀ (div_nonneg wp.le root.le) hx.le 2
  have up := mul_meas_ge_le_integral_of_nonneg (μ:=P) (f:=fun x => (osc x)^2)
    (.of_forall fun x => sq_nonneg _) Integrable.of_finite ((w/sqrt ℓ)^2)
  have threshold : 0<(w/sqrt ℓ)^2 := sq_pos_of_pos (div_pos wp root)
  apply (measureReal_mono inc).trans
  apply (mul_le_mul_left threshold).mp
  apply up.trans
  apply ((div_le_iff₀ (sq_pos_of_pos wp)).mp price).trans_eq
  rw [div_pow,sq_sqrt el.le]
  dsimp only [K]
  field_simp
  ring
end GTAll.Service
