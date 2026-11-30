import GTAll.AnnealedOriginalWindow
import GTAll.ReferenceEnvironmentData
namespace GTAll.ERCenter
open Filter Topology Real MeasureTheory GTAll.Quenched GTAll.Rows GTAll.Marks

/-- The actual floor appearing in eq:qc-center is an admissible exact
seed cardinality and has signed coordinate x, including x<0. -/
theorem printed_annealed_budget_coordinate {d : ℕ → ℝ} {c qmin L : ℝ} (x : ℝ)
    (cp : 0<c) (qp : 0<qmin) (large : 1+16*c/qmin<L)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)]
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ qmin≤(ν n).real {2}) :
    let g n := thresholdCDF (ν n)
    let C (n : ℕ) := height n (d n/n) (g n) (firstGridMax (height n (d n/n) (g n)) (cutoff L n (d n)))
    let w (n : ℕ) := sqrt (n/((ν n).real {2}*(d n)^3))
    let a (n : ℕ) := min ⌊C n+x*w n⌋₊ n
    (∀ᶠ n : ℕ in atTop,a n=⌊C n+x*w n⌋₊) ∧ Tendsto (fun n => ((a n:ℝ)-C n)/w n) atTop (𝓝 x) := by
  intro g C w a
  obtain ⟨dg,_,d3⟩ := component_window_rates pos lower upper
  have shrink := width_inverse_limit (d:=d) (q:=fun n => (ν n).real {2})
    (pos.mono fun n dp => ⟨dp.le,measureReal_nonneg,measureReal_le_one⟩) d3
  have row : ∀ᶠ n : ℕ in atTop,a n=⌊C n+x*w n⌋₊ ∧ |((a n:ℝ)-C n)/w n-x|≤(w n)⁻¹ := by
    filter_upwards [dg.eventually (shifted_seed_budget_admissible c qmin L x cp qp large),
      window_seventh_power pos upper,atoms,pos,eventually_gt_atTop (0:ℕ)] with n adm n7 ha dp nz
    have law := (threshold_law_of_atoms (ν n) ha.1 ha.2.1 ha.2.2).1
    have legal := adm n n7 (g n) law _ ha.2.2
    change 0≤C n+x*w n ∧ C n+x*w n≤n at legal
    have same : a n=⌊C n+x*w n⌋₊ := min_eq_left (Nat.floor_le_of_le legal.2)
    have wp : 0<w n := sqrt_pos.mpr (div_pos (by exact_mod_cast nz) (mul_pos (qp.trans_le ha.2.2) (pow_pos dp 3)))
    refine ⟨same,?_⟩
    rw [same,show ((⌊C n+x*w n⌋₊:ℝ)-C n)/w n-x=((⌊C n+x*w n⌋₊:ℝ)-(C n+x*w n))/w n by field_simp; ring,
      abs_div,abs_of_pos wp,←one_div,(div_le_div_iff_of_pos_right wp)]
    exact abs_le.mpr ⟨by linarith only [Nat.lt_floor_add_one (C n+x*w n)],by linarith only [Nat.floor_le legal.1]⟩
  refine ⟨row.mono fun _ h => h.1,Metric.tendsto_nhds.mpr ?_⟩
  intro ε ep
  filter_upwards [row,shrink.eventually (gt_mem_nhds ep)] with n ok cost
  exact (show dist (((a n:ℝ)-C n)/w n) x≤(w n)⁻¹ from ok.2).trans_lt cost

/-- Shifting from the deterministic height to a matched observation
preserves the signed coordinate with the printed orientation. -/
theorem rounded_budget_after_center_match {E : ℕ → Type*} [∀ n,MeasurableSpace (E n)]
    (P : ∀ n,Measure (E n)) [∀ n,IsProbabilityMeasure (P n)]
    (a : ℕ → ℕ) (C w : ℕ → ℝ) (K : (Σ n,E n) → ℝ) (x : ℝ)
    (rounded : Tendsto (fun n => ((a n:ℝ)-C n)/w n) atTop (𝓝 x))
    (matchCenter : ∀ ε>0,Tendsto (fun n => (P n).real {z | ε≤|(K ⟨n,z⟩-C n)/w n|}) atTop (𝓝 0)) :
    Tendsto (fun i : Σ n,E n => ((a i.1:ℝ)-K i)/w i.1) (environmentFilter P) (𝓝 x) := by
  have shift : Tendsto (fun i : Σ n,E n => (K i-C i.1)/w i.1) (environmentFilter P) (𝓝 0) := by
    apply (environment_limit_iff P _ _).mpr
    simpa only [sub_zero] using matchCenter
  have lim := (rounded.comp (environment_index_tendsto P)).sub shift
  rw [sub_zero] at lim
  apply lim.congr'
  exact .of_forall (fun _ => by dsimp only [Function.comp_apply]; ring)
end GTAll.ERCenter
