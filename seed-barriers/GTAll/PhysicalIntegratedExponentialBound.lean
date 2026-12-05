import GTAll.PhysicalOriginalExponentialMartingale
import GTAll.BernsteinScalar
namespace GTAll.Clocks
open MeasureTheory Set Finset GTAll.Pairing GTAll.ClockQueue Real

theorem actual_jump_pay_const_mul {n : ℕ} [Nonempty (Fin n)] {V : Type*} [Fintype V] [DecidableEq V]
    (owner : Fin n → V) (R : V → ℕ) (seed : Finset V) (k : ℕ) (g : ℝ → ℝ) (θ : ℝ) (t : NNReal) (w : Fin n → ℝ) :
    actualJumpPay owner R seed k (fun x => θ*g x) t w=θ*actualJumpPay owner R seed k g t w := by
  unfold actualJumpPay
  generalize activePrefix owner R seed k ∅ (priorityList (Tuple.sort w))=p
  induction p with
  | nil => simp
  | cons e p ih => by_cases hit : w e.2≤(t:ℝ) <;> simp [hit,ih,mul_add]

theorem exposure_bernstein_bound {n : ℕ} [Nonempty (Fin n)] {V : Type*} [Fintype V] [DecidableEq V]
    (owner : Fin n → V) (R : V → ℕ) (seed : Finset V) (k : ℕ) (even : n=2*k)
    (g : ℝ → ℝ) (cg : Continuous g) (r : NNReal) (θ b : ℝ) (θ0 : 0≤θ) (small : θ*b<3)
    (bounded : ∀ x∈Icc (0:ℝ) r,|g x|≤b) :
    let c := θ^2/(2*(1-θ*b/3))
    ∀ᵐ w ∂clockProduct n,∀ t≤r,
      actualExposure owner R seed k (fun x => exp (θ*g x)-1) t w≤
        θ*actualExposure owner R seed k g t w+c*actualExposure owner R seed k (fun x => (g x)^2) t w := by
  intro c
  filter_upwards [stopped_exploration owner R seed k even,clocks_positive n,clocks_injective n] with w run pos inj
  obtain ⟨τ,s,d,p,jny,_,same,_,live,_⟩ := run
  have stamps := journey_times owner R seed w pos inj jny ClockTrace.start
  have stop : haltTime owner R seed k w=τ := by rw [haltTime,←same,journey_finish jny]
  let W := fun x => (n:ℝ)-1-2*ringsBefore w p x
  intro t tr
  let u := min (t:ℝ) τ
  have un : 0≤u := le_min t.coe_nonneg stamps.1
  have ur : u≤r := (min_le_left _ _).trans (show (t:ℝ)≤r from tr)
  let a := fun x => exp (θ*g x)-1
  have ca : Continuous a := (continuous_exp.comp (continuous_const.mul cg)).sub continuous_const
  have hi (j : ℝ → ℝ) (cont : Continuous j) : IntervalIntegrable (fun x => j x*W x) volume 0 u :=
    left_weight_integrable w p _ u j cont
  have major := intervalIntegral.integral_mono_on_of_le_Ioo un (hi a ca)
    (((hi g cg).const_mul θ).add ((hi (fun x => (g x)^2) (cg.pow 2)).const_mul c)) (by
      intro x hx
      have q := live x hx.1.le (hx.2.trans_le (min_le_right _ _))
      have cnt := left_count_le_right w p x
      have ln : 1+2*ringsBefore w p x≤n := by change 0≤(n:ℤ)-1-2*(ringsBy w p x:ℤ)-_ at q;omega
      have rr : (1:ℝ)+2*ringsBefore w p x≤n := by exact_mod_cast ln
      have ok : 0≤W x := by dsimp [W];linarith only [rr]
      have rem := GTAll.Concentration.exponential_remainder (θ*g x) (θ*b)
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (bounded x ⟨hx.1.le,hx.2.le.trans ur⟩)) θ0) small
      have lim : a x≤θ*g x+c*(g x)^2 := by dsimp [a,c];rw [mul_pow,show θ^2*(g x)^2/(2*(1-θ*b/3))=θ^2/(2*(1-θ*b/3))*(g x)^2 by ring] at rem;linarith only [rem]
      change a x*W x≤θ*(g x*W x)+c*((g x)^2*W x)
      calc _ ≤ (θ*g x+c*(g x)^2)*W x := mul_le_mul_of_nonneg_right lim ok
           _ = _ := by ring)
  unfold actualExposure
  rw [←same,stop]
  simpa only [intervalIntegral.integral_add ((hi g cg).const_mul θ) ((hi _ (cg.pow 2)).const_mul c),
    intervalIntegral.integral_const_mul] using major
end GTAll.Clocks
