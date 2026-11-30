import GTAll.CubicClockWindows

namespace GTAll.CubicPassage
open GTAll.ClockMargins Finset MeasureTheory GTAll.Clocks
set_option autoImplicit false

private theorem event_mono {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {A B : Set Ω} (h : ∀ᵐ x ∂P,x∈A → x∈B) : P.real A≤P.real B :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

noncomputable def cubicWindowFail {Ω : Type*} (q : Ω → ℝ → ℝ) (D : ℝ → ℝ) (τ : Ω → ℝ) (ρ n d : ℝ)
    (w : Window) : Set Ω := {x | ∃ u∈Set.Icc w.left w.right,u≤τ x ∧
      4*cubicTileError w.zone ρ n d w.base+1< |q x u-D u|}

/-- If the signed sample stops too soon, its terminal value −1 violates the
    approximation on one of the explicitly bounded early, middle, late tiles. -/
theorem cubic_upper_union {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (q : Ω → ℝ → ℝ) (D : ℝ → ℝ) (τ : Ω → ℝ) {L ε β ρ n d cap : ℝ}
    (lp : 0<L) (dp : 0<d) (rp : 0<ρ) (np : 0<n) (b1 : β<1)
    (xb : L/d^2≤ε/d) (bb : ε/d≤β)
    (signs : ∀ᵐ x ∂P,0≤τ x ∧ q x (τ x)= -1)
    (early : ∀ u,0≤u → hitProb u≤L/d^2 → 8*(ρ*n/d^2)≤D u)
    (middle : ∀ u s,0≤u → L/d^2≤hitProb u → hitProb u≤ε/d → 0≤s → s≤hitProb u → 8*(ρ*n*d^4*s^3)≤D u)
    (late : ∀ u,0≤u → ε/d≤hitProb u → hitProb u≤β → 8*(ρ*n*d)≤D u)
    (cost : ∀ w : Window,CubicTile w.zone L β n d w.base w.left w.right → P.real (cubicWindowFail q D τ ρ n d w)≤cap) :
    let J := ⌊Real.log (β/(L/d^2))/Real.log 2⌋₊+1
    P.real {x | τ x≤clockTime β}≤(J+2:ℕ)*cap := by
  let s := L/d^2
  let b := ε/d
  let J := ⌊Real.log (β/s)/Real.log 2⌋₊+1
  let A := cubicWindowFail q D τ ρ n d (startWindow s)
  let B := fun j : Fin J => cubicWindowFail q D τ ρ n d (middleWindow s b j.val)
  let C := cubicWindowFail q D τ ρ n d (lastWindow b β)
  have sp : 0<s := by dsimp [s]; positivity
  have ep : 0<ε := (div_pos_iff_of_pos_right dp).mp (sp.trans_le xb)
  have tiles := cubic_window_tile (n:=n) lp dp ep xb bb b1
  have reach : P.real {x | τ x≤clockTime β}≤P.real ((A ∪ ⋃ j,B j) ∪ C) := by
    apply event_mono
    filter_upwards [signs] with x sign ended
    have stop : τ x≤clockTime β := ended
    have detect {e : ℝ} (positive : 0<e) (margin : 8*e≤D (τ x)) : 4*e+1< |q x (τ x)-D (τ x)| := by
      rw [sign.2]; exact lt_of_lt_of_le (by linarith : 4*e+1< -(-1-D (τ x))) (neg_le_abs _)
    rcases window_cover sp xb bb b1 (τ x) ⟨sign.1,stop⟩ with ⟨time,small⟩|⟨j,time,minS,start,high⟩|⟨time,big⟩
    · exact Or.inl (Or.inl ⟨_,time,le_rfl,detect (by positivity : 0<ρ*n/d^2) (early _ sign.1 small)⟩)
    · let z := s*2^(j:ℕ)
      have zp : 0<z := by dsimp [z]; positivity
      exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j,_,time,le_rfl,detect (by positivity : 0<ρ*n*d^4*z^3)
        (middle _ z sign.1 start high zp.le minS)⟩))
    · have high : hitProb (τ x)≤β := by
        by_contra! inv
        have t := clock_time_hit sign.1
        have h := neg_lt_neg (Real.log_lt_log (sub_pos.mpr t.1.2) (sub_lt_sub_left inv 1))
        change clockTime β<clockTime (hitProb (τ x)) at h; rw [t.2] at h; linarith
      exact Or.inr ⟨_,time,le_rfl,detect (by positivity : 0<ρ*n*d) (late _ sign.1 big high)⟩
  have sum : P.real (⋃ j,B j)≤J*cap := (measureReal_iUnion_fintype_le B).trans
    ((sum_le_sum (fun j _ => cost (middleWindow s b j.val) (tiles.2.2 j.val))).trans_eq (by simp))
  have both := (measureReal_union_le (μ:=P) (A ∪ ⋃ j,B j) C).trans
    (add_le_add (measureReal_union_le A (⋃ j,B j)) (cost (lastWindow b β) tiles.2.1))
  apply reach.trans (both.trans ?_)
  change P.real A+P.real (⋃ j,B j)+cap≤((J+2:ℕ):ℝ)*cap
  push_cast; linarith only [cost (startWindow s) tiles.1,sum]

/-- Late stopping on the lower reference path already violates the early tile
    at the single exposure z*. -/
theorem cubic_lower_single {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (q : Ω → ℝ → ℝ) (D : ℝ → ℝ) (τ : Ω → ℝ) {L ρ n d t cap : ℝ}
    (enough : 1≤ρ*n/d^2) (time : t∈Set.Icc 0 (clockTime (L/d^2)))
    (signs : ∀ᵐ x ∂P,(∀ u,0≤u → u<τ x → 0≤q x u) ∧ q x (τ x)= -1)
    (drift : D t≤ -8*(ρ*n/d^2))
    (cost : P.real (cubicWindowFail q D τ ρ n d (startWindow (L/d^2)))≤cap) :
    P.real {x | t≤τ x}≤cap := by
  apply le_trans (event_mono P (A:={x | t≤τ x}) (B:=cubicWindowFail q D τ ρ n d (startWindow (L/d^2))) ?_) cost
  filter_upwards [signs] with x sign hit
  have lo : -1≤q x t := by
    rcases (show t≤τ x from hit).eq_or_lt with eq|lt
    · rw [eq,sign.2]
    · linarith [sign.1 _ time.1 lt]
  refine ⟨t,time,hit,?_⟩
  exact lt_of_lt_of_le (by linarith only [lo,drift,enough] : 4*(ρ*n/d^2)+1<q x t-D t) (le_abs_self _)

end GTAll.CubicPassage
