import GTAll.AnnealedEarlySign
import GTAll.AnnealedDichotomy
import GTAll.AnnealedPositiveMinimum

namespace GTAll.ERCenter
open MeasureTheory Filter Topology Real GTAll.Rows GTAll.Marks GTAll.Quenched GTAll.GaussianLimit

/-- Physical activation probability at each deterministic sequence of seed
sets, without post-extinction auxiliary coordinates in the conclusion. -/
theorem original_fixed_activation_limit {d : ℕ → ℝ} (c q₀ L κ x : ℝ) (cp : 0<c) (qp : 0<q₀)
    (kp : 0<κ) (kq : κ<q₀) (large : 1+16*c/q₀<L/2) (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (ν n)] [∀ n,IsProbabilityMeasure (μ n)]
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q₀≤(ν n).real {2})
    (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n) (S : ∀ n,Finset (Fin n)) :
    let q n := (ν n).real {2}
    let g n := thresholdCDF (ν n)
    let M (n : ℕ) := cutoff L n (d n)
    let k (n : ℕ) := firstGridMax (height n (d n/n) (g n)) (M n)
    let C (n : ℕ) := height n (d n/n) (g n) (k n)
    let w (n : ℕ) := sqrt (n/(q n*d n^3))
    (∀ᶠ n in atTop,(S n).card=⌊C n+x*w n⌋₊) →
    Tendsto (fun n =>
      let T := Measure.pi (fun _ : Fin n => ν n)
      let G := Measure.pi (fun _ : Address n (Fin n) => μ n)
      (T.prod G).real {z | ⌈κ*n⌉₊≤(closure (graph z.2) z.1 (S n)).card})
      atTop (𝓝 (standardCDF (x/sqrt c))) := by
  intro q g M k C w card
  let T n := Measure.pi (fun _ : Fin n => ν n)
  let G n := Measure.pi (fun _ : Address n (Fin n) => μ n)
  let P n := (T n).prod (innovationLaw n (Fin n) (μ n))
  let E n := {z : (Fin n → ℕ) × (Address n (Fin n) → Bool) | ⌈κ*n⌉₊≤(closure (graph z.2) z.1 (S n)).card}
  let A n := (P n).real {z | ∀ t≤M n,(0:ℝ)<((S n).card:ℝ)+lastingCount (S n) z.1 (fullTape (S n) z.1 z.2) t-t}
  have Lp : 0<L := by linarith only [large,div_pos (mul_pos (by norm_num : (0:ℝ)<16) cp) qp]
  have early : Tendsto A atTop (𝓝 (standardCDF (x/sqrt c))) :=
    original_early_sign_limit c q₀ L x cp qp (by linarith) pos lower upper ν μ atoms edge S card
  have grows := (component_window_rates pos lower upper).1
  obtain ⟨b,bp,late⟩ := uniform_original_late_band c q₀ L κ cp qp kp kq large
  have cost := annealed_late_error_decay bp pos upper 0
  simp only [pow_zero,one_mul] at cost
  have err : Tendsto (fun n => A n-((T n).prod (G n)).real (E n)) atTop (𝓝 0) := by
    have bound : ∀ᶠ n in atTop,0≤A n-((T n).prod (G n)).real (E n) ∧
        A n-((T n).prod (G n)).real (E n)≤2*((n:ℝ)+1)*exp (-(b*n/d n^5)) := by
      filter_upwards [grows.eventually late,grows.eventually (inverse_small L 3 (by decide) κ kp),
        window_fifth_power grows upper,pos,eventually_gt_atTop (0:ℕ),atoms,edge] with n bd sh n5 dp nz ha rate
      have np : 0<(n:ℝ) := by exact_mod_cast nz
      have cap : M n<⌈κ*n⌉₊ := by
        apply Nat.lt_ceil.mpr
        apply (Nat.floor_le (div_nonneg (mul_nonneg Lp.le np.le) (pow_nonneg dp.le 3))).trans_lt
        convert mul_lt_mul_of_pos_right sh np using 1; ring
      have proj : MeasurePreserving Prod.fst (innovationLaw n (Fin n) (μ n)) (G n) :=
        ⟨measurable_fst,by simp [innovationLaw,G,Measure.map_fst_prod]⟩
      have law := (MeasurePreserving.id (T n)).prod proj
      have transfer := congrArg ENNReal.toReal (law.measure_preimage (E n).to_countable.measurableSet.nullMeasurableSet)
      change (P n).real (Prod.map id Prod.fst ⁻¹' E n)=((T n).prod (G n)).real (E n) at transfer
      rw [←transfer]
      obtain ⟨lo,hi⟩ := early_sign_target_price (S n) (P n) cap
      refine ⟨lo,hi.trans ((measureReal_mono ?_).trans (bd n n5 (ν n) (μ n) ha.1 ha.2.1 ha.2.2 rate (S n)))⟩
      intro z hz
      exact closure_from_floor_requires_zero (S n) z _ _ hz.1 hz.2
    exact squeeze_zero' (bound.mono fun _ h => h.1) (bound.mono fun _ h => h.2) cost
  have lim := early.sub err
  simpa only [sub_sub_cancel,sub_zero] using lim

end GTAll.ERCenter
