import GTAll.PhysicalOriginalIntegratingFactor
import GTAll.PhysicalTwoSidedBernstein
namespace GTAll.Clocks
open MeasureTheory Set Finset GTAll.Pairing GTAll.ClockQueue Real

/-- Printed first grid price for W on every real date before actual extinction.
The zero horizon is covered directly. No incident-seed assumption is needed. -/
theorem original_free_end_maximal_price {V : Type*} [Fintype V] [DecidableEq V]
    (k : ℕ) [Nonempty (Fin (endCount (k+1)))] (owner : Fin (endCount (k+1)) → V) (R : V → ℕ) (seed : Finset V)
    (r : NNReal) {a : ℝ} (ap : 0<a) :
    let n := k+1
    let N := endCount n
    let P := clockProduct N
    let A := {w : Fin N → ℝ | ∃ t : ℝ,0≤t ∧ t≤r ∧ t≤haltTime owner R seed n w ∧
      a+1 < |((N:ℝ)-1-2*ringsBy w (activePrefix owner R seed n ∅ (priorityList (Tuple.sort w))) t)-N*exp (-2*t)|}
    P.real A≤2*exp (-a^2/(2*(4*exp (4*r)*N*r+2*exp (2*r)*a/3))) := by
  intro n N P A
  have posN : 0<(N:ℝ) := by dsimp only [N,n];rw [endCount_eq];positivity
  by_cases rz : r=0
  · subst r
    have empty : A≤ᵐ[P] (∅ : Set (Fin N → ℝ)) := by
      filter_upwards [clocks_positive N] with w pos h
      obtain ⟨t,t0,tr,_,bad⟩ := h
      have eq : t=0 := le_antisymm tr t0
      subst t
      simp [ringsBy,fun x : Fin N × Fin N => not_le_of_gt (pos x.2)] at bad
      linarith
    have null := ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae empty)
    apply null.trans
    simp only [measure_empty,ENNReal.toReal_zero];positivity
  let g := fun t : ℝ => -2*exp (2*t)
  let b := 2*exp (2*r)
  let v := 4*exp (4*r)*N*r
  have rpos : 0<(r:ℝ) := show (0:NNReal)<r from pos_iff_ne_zero.mpr rz
  have vp : 0<v := by dsimp [v];positivity
  have bounded : ∀ t∈Icc (0:ℝ) r,|g t|≤b := by
    intro t ht
    dsimp [g,b]
    rw [abs_mul,abs_of_pos (exp_pos _),show |(-2:ℝ)|=2 by norm_num]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by norm_num))) (by norm_num)
  have main := original_two_sided_clock_crossing k owner R seed g (by dsimp [g];fun_prop) r (b:=b) (by dsimp [b];positivity) vp ap bounded
  apply LE.le.trans _ main
  apply ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
  filter_upwards [stopped_exploration owner R seed n (endCount_eq n),clocks_positive N,clocks_injective N] with w run pos inj bad
  obtain ⟨τ,c,d,p,journey,_,same,_,live,_⟩ := run
  have stamps := journey_times owner R seed w pos inj journey ClockTrace.start
  have ht : haltTime owner R seed n w=τ := by rw [haltTime,←same,journey_finish journey]
  obtain ⟨t,t0,tr,before,high⟩ := bad
  rw [ht] at before
  rw [←same] at high
  let u : NNReal := ⟨t,t0⟩
  let W := fun x => (N:ℝ)-1-2*ringsBefore w p x
  have J := original_stopped_jump_integrating_factor w p t τ (fun e mem => (stamps.2.1 e mem).2)
  rw [min_eq_left before] at J
  have parts := stopped_integration_by_parts w ((N:ℝ)-1) p (fun e _ => (pos e.2).le) t0
  have sign : (fun x => g x*W x)=fun x => -(2*exp (2*x)*W x) := by funext x;dsimp [g];ring
  have sq : (fun x => (g x)^2*W x)=fun x => (2*exp (2*x))^2*W x := by funext x;dsimp [g];ring
  refine ⟨u,tr,?_,?_⟩
  · unfold actualJumpPay actualExposure
    rw [←same,ht]
    change a < |(p.map (fun e => if w e.2≤t then -2*exp (2*w e.2) else 0)).sum-(∫ x in (0:ℝ)..min t τ,g x*W x)|
    rw [min_eq_left before,J,sign,intervalIntegral.integral_neg]
    let Wt := ((N:ℝ)-1-2*ringsBy w p t)
    have sc : -2*jumpWeight w t p- -(∫ x in (0:ℝ)..t,2*exp (2*x)*W x)=exp (2*t)*Wt-((N:ℝ)-1) := by
      dsimp only [Wt,W];linarith only [parts]
    rw [sc]
    change a+1 < |Wt-N*exp (-2*t)| at high
    have scale : 1≤exp (2*t) := one_le_exp (by linarith)
    have cancel : exp (2*t)*exp (-2*t)=1 := by rw [←exp_add,show 2*t+-2*t=0 by ring,exp_zero]
    have ident : exp (2*t)*(Wt-N*exp (-2*t))=(exp (2*t)*Wt-((N:ℝ)-1))-1 := by linear_combination - (N:ℝ)*cancel
    have tri := abs_sub (exp (2*t)*Wt-((N:ℝ)-1)) 1
    rw [←ident,abs_mul,abs_of_pos (exp_pos _),abs_one] at tri
    linarith only [tri,high,mul_le_mul_of_nonneg_right scale (abs_nonneg (Wt-N*exp (-2*t)))]
  · unfold actualExposure
    rw [←same,ht]
    change (∫ x in (0:ℝ)..min t τ,(g x)^2*W x)≤v
    rw [min_eq_left before,sq]
    apply (stopped_bracket_bound W t0 tr (Nat.cast_nonneg N) ?_
      (left_weight_integrable w p _ t (fun x => (2*exp (2*x))^2) (by fun_prop))).2
    intro x hx
    have q := live x hx.1.le (hx.2.trans_le before)
    have cnt := left_count_le_right w p x
    have lower : 1+2*ringsBefore w p x≤N := by change 0≤(N:ℤ)-1-2*(ringsBy w p x:ℤ)-_ at q;omega
    have lb : (1:ℝ)+2*ringsBefore w p x≤N := by exact_mod_cast lower
    change (N:ℝ)-1-2*(ringsBefore w p x:ℝ)∈Icc (0:ℝ) (N:ℝ)
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (ringsBefore w p x)]
end GTAll.Clocks
