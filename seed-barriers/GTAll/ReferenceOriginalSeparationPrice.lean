import GTAll.ReferenceProjectedModulus
namespace GTAll.Service
open Real Set Finset MeasureTheory GTAll.Quenched GTAll.Revealment GTAll.Path GTAll.Marks
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

/-- Full-horizon quadratic tail for separation of the reference minimum.
The reference uses its real coefficient at F and its actual integer word at
floor F. Both it and all comparison ranks are on the same physical cells. -/
theorem original_reference_separation_price (M : Model V C) (geo : Geometry M)
    (pos : ∀ v∈M.slow,0<M.threshold v) (order : List (C×V))
    (uniq : (order.map Prod.snd).Nodup) (fixed : ∀ v∈order,M.component v.2=some v.1)
    {n d q B F A T U m s b t level : ℝ} (np : 0<n) (dp : 0<d) (p1 : d/n<1)
    (qp : 0<q) (q1 : q≤1) (bn : 0≤B) (An : 0≤A) (Tn : 0≤T) (Un : 0≤U)
    (mn : 0≤m) (mc : m≤d^2/n) (sn : 0≤s) (sc : s≤U*d) (tn : 0≤t) (lp : 0<level)
    (cub : (∑ c : C,((members M c).card:ℝ)^3)≤T*n*d^2) :
    let H := B*n/d^4
    let w := sqrt (n/(q*d^3))
    let α (h : ℝ) := m*retainedMass s b t h
    let f := ⌊H⌋₊
    let S := initial order ∅
    let cells := randomEdges M.slow
    let I := PhysicalCell V f (Fintype.card V)
    let P := Measure.pi (fun _ : ↥cells ⊕ I => coin (d/n) p1.le)
    let col (x : ↥cells ⊕ I → Bool) := wordColumns M
      (physicalWord M (liftFree cells (fun e => x (.inl e))) f (Fintype.card V) S (fun i => x (.inr i)))
    let z (c : C) := (members M c).card
    let Z x h := (ordinaryMass z S.seen f (col x) h:ℝ)-expectedMass M S.seen (d/n) h
    F∈Icc 0 H → 0≤s-t*H → |α F|≤A/d →
      P.real {x | level*w < max (running (fun h => α h*Z x h) f) |α F*Z x ⌊F⌋₊|} ≤
        16*(A+U*B)^2*B*T/level^2 := by
  intro H w α f S cells I P col z Z fc slope anchor
  let K := (A+U*B)/d
  have kn : 0≤K := by dsimp only [K]; positivity
  have wp : 0<w := sqrt_pos.mpr (by positivity)
  have Hn := fc.1.trans fc.2
  have Ff : ⌊F⌋₊≤f := Nat.floor_mono fc.2
  have af : |α F|≤K := anchor.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg Un bn)) dp.le)
  have envelope (j : ℕ) (jf : j≤f) : |α j|≤K := by
    have jc : (j:ℝ)∈Icc 0 H := ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr jf).trans (Nat.floor_le Hn)⟩
    have radius : |(j:ℝ)-F|≤H := abs_le.mpr ⟨by linarith only [jc.1,fc.2],by linarith only [jc.2,fc.1]⟩
    have move := retained_coefficient_variation (b:=b) mn tn slope fc jc
    have est := mul_le_mul (mul_le_mul mc sc sn (by positivity)) radius (abs_nonneg _) (by positivity)
    calc |α j| = |(α j-α F)+α F| := by rw [sub_add_cancel]
         _ ≤ |α j-α F|+|α F| := abs_add_le .. 
         _ ≤ (d^2/n*(U*d)*H)+A/d := add_le_add (move.trans est) anchor
         _ = K := by dsimp only [H,K]; field_simp; ring
  let R x := running (Z x) f
  let E := {x | level*w < max (running (fun h => α h*Z x h) f) |α F*Z x ⌊F⌋₊|}
  let Y x := K^2*(R x)^2
  have incl : E ⊆ {x | (level*w)^2≤Y x} := by
    intro x h
    have bound (j : ℕ) (jf : j≤f) : |α j*Z x j|≤K*R x := by
      rw [abs_mul]
      exact mul_le_mul (envelope j jf) (le_running (Z x) jf) (abs_nonneg _) kn
    obtain ⟨j,jf,eq⟩ := running_attained (fun h => α h*Z x h) f
    have ref : |α F*Z x ⌊F⌋₊|≤K*R x := by
      rw [abs_mul]; exact mul_le_mul af (le_running (Z x) Ff) (abs_nonneg _) kn
    have strict := h.trans_le (max_le (eq.trans_le (bound j jf)) ref)
    exact (pow_le_pow_left₀ (mul_nonneg lp.le wp.le) strict.le 2).trans_eq (mul_pow ..)
  have raw := original_centered_column_square M geo pos order uniq fixed f (div_pos dp np) p1
  have mom : (∫ x,Y x ∂P)≤K^2*(16*(d/n)*H*(T*n*d^2)) := by
    change (∫ x,K^2*(R x)^2 ∂P)≤_
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg K)
    exact raw.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Nat.floor_le Hn) (by positivity)) cub
      (Finset.sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) 3) (by positivity))
  have cost := mul_meas_ge_le_integral_of_nonneg (μ:=P) (f:=Y)
    (.of_forall fun x => mul_nonneg (sq_nonneg K) (sq_nonneg _)) Integrable.of_finite ((level*w)^2)
  apply (measureReal_mono incl).trans
  apply (le_div_iff₀ (sq_pos_of_pos lp)).mpr
  let bad := P.real {x | (level*w)^2≤Y x}
  have price : (level*w)^2*bad≤K^2*(16*(d/n)*H*(T*n*d^2)) := cost.trans mom
  have ws : w^2=n/(q*d^3) := sq_sqrt (by positivity)
  rw [mul_pow,ws] at price
  have eq : K^2*(16*(d/n)*H*(T*n*d^2))=(n/(q*d^3))*(16*(A+U*B)^2*B*T*q) := by
    dsimp only [K,H]; field_simp; ring
  rw [eq] at price
  have g : 0<n/(q*d^3) := by positivity
  have bound : bad*level^2≤16*(A+U*B)^2*B*T*q := by
    apply (mul_le_mul_left g).mp
    calc (n/(q*d^3))*(bad*level^2)=level^2*(n/(q*d^3))*bad := by ring
         _ ≤ _ := price
  exact bound.trans (mul_le_of_le_one_right (by positivity) q1)
end GTAll.Service
