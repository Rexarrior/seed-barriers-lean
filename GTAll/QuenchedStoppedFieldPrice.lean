import GTAll.QuenchedDeadlineWordField
import GTAll.QuenchedOriginalNormalizedStrip
import GTAll.QuenchedPhysicalNormalization
import GTAll.QuenchedStoppedFieldMoment
import GTAll.PhaseEnergy
namespace GTAll.Service
open Finset MeasureTheory GTAll.Energy GTAll.Path GTAll.Quenched GTAll.Revealment GTAll.Marks
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

/-- Original phase versus its unnormalized fixed-anchor reference on the
same completed graph. The clock vector is fixed here, with its actual
exception probability retained as a function of that vector. -/
theorem original_stopped_field_price (M : Model V C) (g : Geometry M)
    (pos : ∀ i∈M.slow,0<M.threshold i) (order : List (C×V)) (uniq : (order.map Prod.snd).Nodup)
    (fixed : ∀ a∈order,M.component a.2=some a.1) (scan : ∀ i,i∈M.scan)
    (τ : ℝ) (deadline : M.deadline=some τ) (u v : ℕ) (room : u+v≤M.serviceCap)
    {p D : ℝ} (hp : 0<p) (p1 : p<1) (size : ∀ c,((members M c).card:ℝ)≤D)
    (bound : ∀ c,(survivalFactor p (members M c).card (u+v))⁻¹≤2) (t w α : ℝ) :
    let I := randomEdges M.slow
    let P := Measure.pi (fun _ : ↥I ⊕ PhysicalCell V M.serviceCap (Fintype.card V) => coin p p1.le)
    let s := initial order ∅
    let z c := (members M c).card
    let b (x : (↥I ⊕ PhysicalCell V M.serviceCap (Fintype.card V)) → Bool) := liftFree I (fun e => x (.inl e))
    let U x := wordColumns M (physicalWord M (b x) M.serviceCap (Fintype.card V) s (fun i => x (.inr i)))
    let h x := (M.slow∩labels (fullHistory M order (b x) τ)).card
    let Z x := (ordinaryMass z s.seen M.serviceCap (U x) (u+v):ℝ)-expectedMass M s.seen p (u+v)
    let bad := {x | crossesCaps M order (b x) τ ∨ h x<u ∨ u+v<h x}
    (∫ x,‖unitPhase t w (originalField M order (b x) τ p α)-unitPhase t w (α*Z x)‖^2 ∂P)≤
      2*(t*α/w)^2*(32*p*v*(∑ c,(z c:ℝ)^3)+(2*((u+v:ℕ):ℝ)*p*D)^2*(((u+v:ℕ):ℝ)*p)*(∑ c,(z c:ℝ)^3))+
      4*P.real bad := by
  intro I P s z b U h Z bad
  let Y x := ((originalField M order (b x) τ p α-α*Z x)/w)^2
  let price x := ‖unitPhase t w (originalField M order (b x) τ p α)-unitPhase t w (α*Z x)‖^2
  have mom := original_stopped_good_second_moment M g pos order uniq fixed scan τ deadline u v room hp p1 size bound w α
  change (∫ x,badᶜ.indicator Y x ∂P)≤_ at mom
  have point x : price x≤t^2*badᶜ.indicator Y x+4*bad.indicator (fun _ => (1:ℝ)) x := by
    by_cases fail : x∈bad
    · have bound' := pow_le_pow_left₀ (norm_nonneg _) (phase_distance_cap t w (originalField M order (b x) τ p α) (α*Z x)) 2
      simpa only [price,Set.indicator_of_mem fail,Set.indicator_of_not_mem (by simpa using fail : x∉badᶜ),
        mul_zero,zero_add,mul_one,show (2:ℝ)^2=4 by norm_num] using bound'
    · rw [Set.indicator_of_mem (show x∈badᶜ from fail),Set.indicator_of_not_mem fail,mul_zero,add_zero]
      have lip := pow_le_pow_left₀ (norm_nonneg _) (phase_distance t w (originalField M order (b x) τ p α) (α*Z x)) 2
      rw [sq_abs] at lip
      exact lip.trans_eq (by dsimp only [Y]; ring)
  have paid : (∫ x,bad.indicator (fun _ => (1:ℝ)) x ∂P)=P.real bad := integral_indicator_one (Set.to_countable bad).measurableSet
  have joined := integral_mono (μ:=P) Integrable.of_finite Integrable.of_finite point
  rw [integral_add Integrable.of_finite Integrable.of_finite,integral_const_mul,integral_const_mul,paid] at joined
  exact (joined.trans (add_le_add_right (mul_le_mul_of_nonneg_left mom (sq_nonneg t)) _)).trans_eq (by ring)
end GTAll.Service
