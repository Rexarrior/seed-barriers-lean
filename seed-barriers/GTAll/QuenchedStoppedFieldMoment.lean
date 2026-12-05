import GTAll.QuenchedDeadlineWordField
import GTAll.QuenchedOriginalNormalizedStrip
import GTAll.QuenchedPhysicalNormalization
import GTAll.QuenchedNormalizationPrice
import GTAll.PhaseEnergy
namespace GTAll.Service
open Finset MeasureTheory GTAll.Energy GTAll.Path GTAll.Quenched GTAll.Revealment GTAll.Marks
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

set_option maxHeartbeats 1000000

/-- On the successful physical strip, the normalized error from the
fixed-anchor reference has an unconditional truncated second moment. -/
theorem original_stopped_good_second_moment (M : Model V C) (g : Geometry M)
    (pos : ∀ i∈M.slow,0<M.threshold i) (order : List (C×V)) (uniq : (order.map Prod.snd).Nodup)
    (fixed : ∀ a∈order,M.component a.2=some a.1) (scan : ∀ i,i∈M.scan)
    (τ : ℝ) (deadline : M.deadline=some τ) (u v : ℕ) (room : u+v≤M.serviceCap)
    {p D : ℝ} (hp : 0<p) (p1 : p<1) (size : ∀ c,((members M c).card:ℝ)≤D)
    (bound : ∀ c,(survivalFactor p (members M c).card (u+v))⁻¹≤2) (w α : ℝ) :
    let I := randomEdges M.slow
    let P := Measure.pi (fun _ : ↥I ⊕ PhysicalCell V M.serviceCap (Fintype.card V) => coin p p1.le)
    let s := initial order ∅
    let z c := (members M c).card
    let b (x : (↥I ⊕ PhysicalCell V M.serviceCap (Fintype.card V)) → Bool) := liftFree I (fun e => x (.inl e))
    let U x := wordColumns M (physicalWord M (b x) M.serviceCap (Fintype.card V) s (fun i => x (.inr i)))
    let h x := (M.slow∩labels (fullHistory M order (b x) τ)).card
    let Z x := (ordinaryMass z s.seen M.serviceCap (U x) (u+v):ℝ)-expectedMass M s.seen p (u+v)
    let bad := {x | crossesCaps M order (b x) τ ∨ h x<u ∨ u+v<h x}
    let Y x := ((originalField M order (b x) τ p α-α*Z x)/w)^2
    (∫ x,badᶜ.indicator Y x ∂P)≤2*(α/w)^2*(32*p*v*(∑ c,(z c:ℝ)^3)+(2*((u+v:ℕ):ℝ)*p*D)^2*(((u+v:ℕ):ℝ)*p)*(∑ c,(z c:ℝ)^3)) := by
  intro I P s z b U h Z bad Y
  let F x j := ∑ c,(if c∈s.seen then 0 else (z c:ℝ))*normalizedEntry p (z c) j
    (if columnTime M.serviceCap (z c) (U x c)≤j then 1 else 0)
  let A x := running (fun j => F x (u+j)-F x (u+v)) v
  let B x := F x (u+v)-Z x
  have strip := original_normalized_strip_deviation M g pos order uniq fixed M.serviceCap u v room hp p1 bound
  change (∫ x,(A x)^2 ∂P)≤_ at strip
  have mom := original_normalization_second_moment M g pos order uniq fixed M.serviceCap (u+v) room hp p1
  have ident (x) : F x (u+v)=∑ c,if c∈s.seen then 0 else (z c:ℝ)*normalizedEntry p (z c) (u+v)
      (if columnTime M.serviceCap (z c) (U x c)≤u+v then 1 else 0) := by
    apply sum_congr rfl
    intro c _
    by_cases m : c∈s.seen <;> simp [m]
  have endPrice := normalization_cubic_price z s.seen (u+v) hp.le p1 size bound
  have endpoint : (∫ x,(B x)^2 ∂P)≤(2*((u+v:ℕ):ℝ)*p*D)^2*(((u+v:ℕ):ℝ)*p)*(∑ c,(z c:ℝ)^3) := by
    simp only [B,ident]
    exact mom.trans_le endPrice
  have point x : badᶜ.indicator Y x≤2*(α/w)^2*((A x)^2+(B x)^2) := by
    by_cases fail : x∈bad
    · rw [Set.indicator_of_not_mem (by simpa only [Set.mem_compl_iff,not_not] using fail : x∉badᶜ)]
      positivity
    · have outside : x∈badᶜ := fail
      change ¬(_ ∨ _ ∨ _) at fail
      push_neg at fail
      have law := original_deadline_word_field M g order uniq fixed scan (b x) τ deadline fail.1 (fun i => x (.inr i)) p α
      change originalField M order (b x) τ p α=α*F x (h x) at law
      have diff := le_running (fun j => F x (u+j)-F x (u+v)) (i:=h x-u) (n:=v) (by omega)
      have eq : u+(h x-u)=h x := by omega
      change |F x (u+(h x-u))-F x (u+v)|≤A x at diff
      rw [eq] at diff
      change |F x (h x)-F x (u+v)|≤A x at diff
      have sq := pow_le_pow_left₀ (abs_nonneg _) diff 2
      rw [sq_abs] at sq
      have split : (F x (h x)-Z x)^2≤2*((A x)^2+(B x)^2) := by
        dsimp only [B]
        nlinarith only [sq,sq_nonneg ((F x (h x)-F x (u+v))-(F x (u+v)-Z x))]
      rw [Set.indicator_of_mem outside]
      dsimp only [Y]
      rw [law]
      calc _ = (α/w)^2*(F x (h x)-Z x)^2 := by ring
           _ ≤ (α/w)^2*(2*((A x)^2+(B x)^2)) := mul_le_mul_of_nonneg_left split (sq_nonneg (α/w))
           _ = _ := by ring
  have joined := integral_mono (μ:=P) Integrable.of_finite Integrable.of_finite point
  rw [integral_const_mul,integral_add Integrable.of_finite Integrable.of_finite] at joined
  exact joined.trans (mul_le_mul_of_nonneg_left (add_le_add strip endpoint) (by positivity))
end GTAll.Service
