import GTAll.PrescribedBrownianMarginal
import GTAll.PrescribedBrownianCovariance

namespace GTAll.Prescribed
open MeasureTheory Finset Set Filter Topology Real GTAll.Clocks GTAll.ERCenter
private theorem small_clock_fraction {t : ℕ → ℝ} (tp : ∀ᶠ n in atTop,0<t n)
    (zero : Tendsto t atTop (𝓝 0)) : Tendsto (fun n => hitProb (t n)/t n) atTop (𝓝 1) := by
  have a := (tendsto_const_nhds (x:=(1:ℝ))).add zero
  rw [add_zero] at a
  have inv := a.inv₀ one_ne_zero
  rw [inv_one] at inv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' inv tendsto_const_nhds
  · filter_upwards [tp] with n h
    have u : 0<1+t n := by linarith
    have expo : 1+t n≤exp (t n) := by linarith only [add_one_le_exp (t n)]
    have invs := (one_div_le_one_div_of_le u expo)
    change (1+t n)⁻¹≤hitProb (t n)/t n
    apply (le_div_iff₀ h).mpr
    unfold hitProb
    rw [exp_neg]
    rw [one_div,one_div] at invs
    have eq : (1+t n)⁻¹*t n=1-(1+t n)⁻¹ := by field_simp [u.ne']
    linarith only [eq,invs]
  · filter_upwards [tp] with n h
    apply (div_le_iff₀ h).mpr
    dsimp [hitProb]
    linarith only [add_one_le_exp (-(t n))]


/-- Coefficient-wise comparison with the earlier variance. The error is
uniform in the later observation time, even if the later time is chosen
after the degree list has been fixed. -/
theorem covariance_row_bounds {q a b : ℝ} (_qn : 0≤q) (q1 : q≤1) (an : 0≤a) (ab : a≤b) (bq : b≤q) :
    (1-q)*(a*(1-a))≤a-a*b ∧ a-a*b≤a*(1-a) := by
  have pos := sub_nonneg.mpr q1
  have lower := mul_le_mul_of_nonneg_left (sub_le_self 1 an) pos
  have upper := sub_le_sub_left bq 1
  have lo := mul_le_mul_of_nonneg_left ((by simpa only [mul_one] using lower : (1-q)*(1-a)≤1-q).trans upper) an
  have hi := mul_le_mul_of_nonneg_left (sub_le_sub_left ab 1) an
  constructor <;> nlinarith only [lo,hi]

/-- For each ordered pair of positive observation times the normalized
covariance of the actual leading fields tends to the earlier time. This
is uniform along every sequence of admissible threshold laws, degree
lists and exact seed identities satisfying the manuscript band. -/
theorem physical_brownian_cross_limit (c C q β : ℝ) (cp : 0<c) (qp : 0<q) (βp : 0<β)
    (βq : β<q) (β1 : β<1) (j : ∀ n,Fin n → ℕ) (d : ℕ → ℝ) (S : ∀ n,Finset (Fin n))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto d atTop atTop)
    (growth : Tendsto (fun n : ℕ => d n^4/n) atTop (𝓝 0))
    (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧
      ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2}) :
    let A n := K (j n) (d n) (thresholdCDF (ν n))
    let a (n : ℕ) := brownianSeedUnit n (A n)
    let u (n : ℕ) := brownianClockUnit n (A n)
    ∀ X : ℝ,(∀ᶠ n in atTop,((S n).card:ℝ)≤X*a n) → ∀ s>0,∀ v : ℝ,s≤v →
    Tendsto (fun n => (∫ z,ordinaryField (j n) (S n) (ν n) (s*u n) z*
      ordinaryField (j n) (S n) (ν n) (v*u n) z ∂Measure.pi (fun i => clockRowLaw (j n i) (ν n)))/
      (d n*a n)^2) atTop (𝓝 s) := by
  intro A a u X cap s sp v order
  obtain ⟨k,_,_,kp,_,_,model⟩ := true_prescribed_maximizer c C q β qp βp βq β1
  have band : ∀ᶠ n in atTop,k*(d n)^2≤A n ∧ A n≤4*(d n)^2 := by
    filter_upwards [dg.eventually model,degrees,atoms,eventually_gt_atTop (0:ℕ)] with n h e p np
    have m := h n np (j n) e.1 e.2.1 e.2.2 (ν n) p.1 p.2.1 p.2.2
    exact ⟨m.1,m.2.1⟩
  obtain ⟨ag,frac,uz,du⟩ := brownian_scales kp dg growth band
  let t n := s*u n
  let z n := hitProb (t n)
  have ss := sqrt_pos.mpr sp
  have pos : ∀ᶠ n : ℕ in atTop,0<d n ∧ 0<a n ∧ 0<t n ∧ sqrt (n*t n)=sqrt s*a n := by
    filter_upwards [band,dg.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)] with n b dp nz
    have np : 0<(n:ℝ) := by exact_mod_cast nz
    obtain ⟨ap,up,_,nu,_⟩ := brownian_units np ((mul_pos kp (sq_pos_of_pos dp)).trans_le b.1)
    change n*u n=a n^2 at nu
    refine ⟨dp,ap,mul_pos sp up,?_⟩
    dsimp only [t]
    rw [show (n:ℝ)*(s*u n)=s*(n*u n) by ring,nu,sqrt_mul sp.le,sqrt_sq ap.le]
  have ts : Tendsto t atTop (𝓝 0) := by simpa only [mul_zero] using uz.const_mul s
  have tp := pos.mono (fun _ h => h.2.2.1)
  have ranks := small_clock_fraction tp ts
  have exposure : Tendsto (fun n => d n*z n) atTop (𝓝 0) := by
    have lim := (du.const_mul s).mul ranks
    rw [mul_zero,zero_mul] at lim
    apply lim.congr'
    filter_upwards [tp] with n h
    change s*(d n*u n)*(z n/t n)=d n*z n
    rw [show s*(d n*u n)=d n*t n by dsimp [t]; ring]
    field_simp [h.ne']; ring
  have sparse : Tendsto (fun n : ℕ => ((S n).card:ℝ)/n) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun n => by positivity) _ (by simpa only [mul_zero] using frac.const_mul X)
    filter_upwards [cap] with n h
    change ((S n).card:ℝ)/n≤X*(a n/n)
    exact (div_le_div_of_nonneg_right h (Nat.cast_nonneg n)).trans_eq (by ring)
  have dom : ∀ᶠ n in atTop,0<t n ∧ 0≤z n ∧ z n<1 := tp.mono (fun n h => ⟨h,(GTAll.ClockMargins.clock_time_hit h.le).1⟩)
  let prob n (i : Fin n) (v : ℝ) := (ν n).real {1}*(1-exp (-(j n i:ℝ)*v))
  let V (n : ℕ) := (∑ i∈univ \ S n,(j n i:ℝ)^2*prob n i (t n)*(1-prob n i (t n)))/(d n*a n)^2
  let Z (n : ℕ) := (∫ w,ordinaryField (j n) (S n) (ν n) (s*u n) w*
      ordinaryField (j n) (S n) (ν n) (v*u n) w ∂Measure.pi (fun i => clockRowLaw (j n i) (ν n)))/(d n*a n)^2
  have main := prescribed_leading_variance_limit c C cp j d t z S dg (degrees.mono fun _ e => e.2.1)
    (degrees.mono fun _ e => e.2.2) (dom.mono fun _ e => ⟨e.1,e.2.1,e.2.2.le⟩) ranks exposure sparse
  have var : Tendsto V atTop (𝓝 s) := by
    have m := main.const_mul s
    rw [mul_one] at m
    apply m.congr'
    filter_upwards [atoms,pos] with n law h
    have den : n*(d n)^2*t n=s*(d n*a n)^2 := by
      have hsq := congrArg (fun x : ℝ => x^2) h.2.2.2
      change (√((n:ℝ)*t n))^2=(√s*a n)^2 at hsq
      rw [sq_sqrt (mul_nonneg (Nat.cast_nonneg _) h.2.2.1.le),mul_pow,sq_sqrt sp.le] at hsq
      linear_combination (d n)^2*hsq
    have id i : (1-c/d n)/d n*(1-(1-z n)^(j n i))=prob n i (t n) := by
      dsimp only [z,hitProb,prob]
      rw [law.2.1,sub_sub_cancel,←Real.exp_nat_mul]
      ring_nf
    simp_rw [id]; unfold V
    rw [den]; field_simp [sp.ne',h.1.ne',h.2.1.ne']; ring
  have qlim : Tendsto (fun n => (ν n).real {1}) atTop (𝓝 0) := by
    have inv := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp dg
    apply squeeze_zero' (.of_forall fun _ => measureReal_nonneg) _ inv
    filter_upwards [atoms,pos] with n law h
    change (ν n).real {1}≤(d n)⁻¹
    rw [law.2.1,inv_eq_one_div]
    exact div_le_div_of_nonneg_right (sub_le_self _ (div_nonneg cp.le h.1.le)) h.1.le
  have lo := ((tendsto_const_nhds (x:=(1:ℝ))).sub qlim).mul var
  simp only [sub_zero,one_mul] at lo
  have squeeze : ∀ᶠ n in atTop,(1-(ν n).real {1})*V n≤Z n ∧ Z n≤V n := by
    filter_upwards [pos] with n h
    have up : 0<u n := by
      have ht : 0<s*u n := h.2.2.1
      exact (mul_pos_iff_of_pos_left sp).mp ht
    have le := mul_le_mul_of_nonneg_right order up.le
    have ln := mul_nonneg sp.le up.le
    have later := ln.trans le
    have gj i : prob n i (s*u n)≤prob n i (v*u n) := by
      dsimp only [prob]
      apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
      apply sub_le_sub_left _ 1
      apply exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α:=ℝ) (j n i))]
    have pn i : 0≤prob n i (s*u n) := by
      apply mul_nonneg measureReal_nonneg (sub_nonneg.mpr ?_)
      apply Real.exp_le_one_iff.mpr
      nlinarith only [mul_nonneg (Nat.cast_nonneg (j n i)) ln]
    have pq i : prob n i (v*u n)≤(ν n).real {1} := mul_le_of_le_one_right measureReal_nonneg (sub_le_self _ (exp_nonneg _))
    have row i := covariance_row_bounds (q:=(ν n).real {1}) measureReal_nonneg measureReal_le_one (pn i) (gj i) (pq i)
    have id := physical_ordinary_covariance_formula (j n) (S n) (ν n) ln later
    dsimp only at id
    rw [min_eq_left le] at id
    have den : 0≤(d n*a n)^2 := sq_nonneg _
    dsimp only [V,Z,t]
    rw [id,←mul_div_assoc,mul_sum]
    constructor
    · apply div_le_div_of_nonneg_right _ den
      apply sum_le_sum
      intro i _
      calc _ = (j n i:ℝ)^2*((1-(ν n).real {1})*(prob n i (s*u n)*(1-prob n i (s*u n)))) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_left (row i).1 (sq_nonneg _)
    · apply div_le_div_of_nonneg_right _ den
      apply sum_le_sum
      intro i _
      exact (mul_le_mul_of_nonneg_left (row i).2 (sq_nonneg (j n i:ℝ))).trans_eq (by ring)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo var (squeeze.mono fun _ h => h.1) (squeeze.mono fun _ h => h.2)

end GTAll.Prescribed
