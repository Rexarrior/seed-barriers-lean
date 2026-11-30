import GTAll.InaccessibleEndpointExample
import GTAll.ProportionalEndpointModels
namespace GTAll.ERCenter
open MeasureTheory Filter Topology Real GTAll.Marks GTAll.Endpoints Finset Set

theorem three_atom_upper_support (h : ℕ) (p q x : ℝ) (hr : (h:ℝ)≤x) (two : 2≤x) :
    (residualThresholdLaw h p q).real {j : ℕ | x<(j:ℝ)}=0 := by
  have one : ¬x<(1:ℝ) := by linarith
  simp [residualThresholdLaw,Measure.real,Measure.add_apply,Measure.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.of_discrete,Set.indicator_apply,not_lt_of_ge two,not_lt_of_ge hr,one]

/-- The nominal endpoint defect for the legal high atom at half exposure
vanishes; after moving just that atom to three it vanishes at every fixed
positive accessible exposure below one. -/
theorem inaccessible_and_relocated_endpoint_defects {c : ℝ} (cp : 0<c)
    (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (μ n)]
    (edge : ∀ᶠ n : ℕ in atTop,(μ n).real {true}=(log n)^2/n) :
    let d := fun n : ℕ => (log (n:ℝ))^2
    let ν := fun n (h : ℕ) => residualThresholdLaw h ((1-c/d n)/d n) (1/10)
    let defect := fun (β : ℝ) (n h : ℕ) =>
      ((ν n h).prod (binomLaw (Fin ⌊β*n⌋₊) (μ n))).real {z | z.2<z.1}
    Tendsto (fun n => defect (1/2) n ⌊2*d n/5⌋₊) atTop (𝓝 0) ∧
      ∀ β : ℝ,0<β → β≤1 → Tendsto (fun n => defect β n 3) atTop (𝓝 0) := by
  intro d ν defect
  have grow : Tendsto d atTop atTop := (tendsto_pow_atTop (by decide : 2≠0)).comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have generic (β ρ : ℝ) (rp : 0<ρ) (gap : ρ<β) (h : ℕ → ℕ)
      (support : ∀ᶠ n in atTop,(h n:ℝ)≤ρ*d n) : Tendsto (fun n => defect β n (h n)) atTop (𝓝 0) := by
    let b := (β-ρ)^2/(16*β)
    have bp : 0<b := by dsimp [b];exact div_pos (sq_pos_of_pos (sub_pos.mpr gap)) (mul_pos (by norm_num) (rp.trans gap))
    have cost := tendsto_exp_neg_atTop_nhds_zero.comp (grow.const_mul_atTop bp)
    apply squeeze_zero' (.of_forall (fun _ => measureReal_nonneg)) _ cost
    have gen := grow.eventually (proportional_endpoint_both_models rp gap 0)
    have lower := grow.eventually_ge_atTop (2/ρ)
    filter_upwards [gen,lower,support,grow.eventually_ge_atTop 100,grow.eventually_ge_atTop c,edge,eventually_ge_atTop (1:ℕ)]
      with n rules lo sup large cd law hn
    have dp : 0<d n := by linarith
    let u := (1-c/d n)/d n
    have up : 0≤u := div_nonneg (sub_nonneg.mpr ((div_le_one dp).mpr cd)) dp.le
    have room : u+1/10≤1 := by
      have upper : u≤1/100 := by apply (div_le_iff₀ dp).mpr;linarith only [div_nonneg cp.le dp.le,large]
      linarith
    haveI : IsProbabilityMeasure (ν n (h n)) := residual_threshold_measure_probability _ up (by norm_num) room
    have np : 0<n := by omega
    have realN : 0<(n:ℝ) := by exact_mod_cast np
    have price := (rules n np (fun _ => ν n (h n)) (μ n)).1 law
    have high := three_atom_upper_support (h n) u (1/10) (ρ*d n) sup
      (by linarith only [(div_le_iff₀ rp).mp lo])
    change (ν n (h n)).real {j : ℕ | ρ*d n<(j:ℝ)}=0 at high
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,high,mul_zero,zero_div,zero_add] at price
    rw [mul_div_cancel_left₀ _ realN.ne'] at price
    change defect β n (h n)≤exp (-(b*d n))
    convert price using 2
    dsimp only [b];ring
  constructor
  · apply generic (1/2) (2/5) (by norm_num) (by norm_num)
    filter_upwards with n
    exact (Nat.floor_le (by dsimp [d];positivity : 0≤2*d n/5)).trans_eq (by ring)
  · intro β bp _
    apply generic β (β/2) (by linarith) (by linarith)
    filter_upwards [grow.eventually_ge_atTop (3/(β/2))] with n bound
    exact_mod_cast (show (3:ℝ)≤β/2*d n by linarith only [(div_le_iff₀ (half_pos bp)).mp bound])
end GTAll.ERCenter
