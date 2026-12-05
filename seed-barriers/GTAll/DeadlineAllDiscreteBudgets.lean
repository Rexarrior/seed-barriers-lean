import GTAll.DeadlineUniformPayments

namespace GTAll.Quenched
open Filter Topology Real

/-- At one index before all samples, the actual three Bernstein costs and
the entire deterministic discrete queue budget follow from the two broad
population bands and the rank cutoff. Uses the original tolerances d A₀
and A₀ and pays for all excluded seeded threshold-two targets. -/
theorem deadline_all_discrete_budgets {d : ℕ → ℝ} {B C G g : ℝ} (Bp : 0<B) (Cp : 0<C) (gn : 0≤g)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,∀ (u R : ℕ) (M N O S₃ : ℝ),
      let H := B*n/(d n)^4
      let ℓ := log n
      let A := H/ℓ^5
      let p := d n/n
      let t := d n*A
      let b := A
      let e₀ := (1+g)*d n*A
      let s := 2*A
      let a := (5+C*(2+g))*A
      0≤N → N≤M → M≤n → 0≤O → O≤n → 0≤S₃ → S₃≤G*n*(d n)^2 →
      M-N≤3*H → (u:ℝ)≤H → (R:ℝ)≤C*n/(d n)^3 →
      s+2*b+N*((p*R)^3/3+p^2*R/2)+(M-N)*p^2*(R:ℝ)^2/2+M*p^2*R*(t+e₀)≤a ∧
      O*(R.choose 3:ℝ)*p^3≤b/2 ∧ p*u*S₃≤(B*G)*n/d n ∧ N*(R.choose 2:ℝ)*p^2≤C^2*n/(d n)^4 := by
  have ns : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have pay := deadline_uniform_small_payments (C:=C) (K:=3*B) (e:=0) Bp zero_lt_one
    zero_lt_one zero_lt_one (by norm_num) pos lower upper
  filter_upwards [ns.eventually_gt_atTop 1,pos,pay] with n nn dp fine
  have np := zero_lt_one.trans nn
  have lp := log_pos nn
  let H := B*n/(d n)^4
  let A := H/(log n)^5
  have Hp : 0<H := by dsimp [H]; positivity
  have Ap : 0<A := div_pos Hp (pow_pos lp 5)
  intro u R M N O S₃
  dsimp only
  intro Nn NM Mmax On Omax sn smax seeds um rm
  have pop := deadline_population_bounds R np dp (Nat.cast_nonneg _) sn Cp.le Nn On um smax rm (NM.trans Mmax) Omax
  have seedPay : M-N≤(3*B)*n/(d n)^4 := seeds.trans_eq (by ring)
  have bias := deadline_replacement_scales np dp (Nat.cast_nonneg R) Nn NM (NM.trans Mmax) rm seedPay
  have kPositive : 0≤2+g := by positivity
  have room := deadline_queue_budget_payment (a:=(5+C*(2+g))*A) (seedC:=2) (twoC:=1)
    np dp Ap.le (Nn.trans NM) Mmax (Nat.cast_nonneg R) kPositive rm
    (show d n*A+(1+g)*d n*A≤(2+g)*d n*A by apply le_of_eq; ring)
    (le_refl (2*A)) (show A≤1*A by simp) (bias.trans fine.1) (by apply le_of_eq; ring)
  have h3 : C^3*n/(d n)^6≤A/2 := by simpa only [one_mul] using fine.2.1
  exact ⟨room,pop.2.2.trans h3,pop.1,pop.2.1⟩

end GTAll.Quenched
