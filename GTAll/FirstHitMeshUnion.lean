import GTAll.FirstHitPrintedCell
namespace GTAll.Clocks
open MeasureTheory Set Finset Real GTAll.Prescribed Filter Topology
open Classical

theorem printed_first_hit_regular_mesh {n : ℕ} (j : Fin (n+1) → ℕ) (seed : Finset (Fin (n+1)))
    (ν : Measure ℕ) [IsProbabilityMeasure ν] {d K c Δ ε : ℝ} (dp : 0<d) (kp : 0<K) (cn : 0≤c)
    (atom : ν.real {1}=(1-c/d)/d) (cap : ∀ i,(j i:ℝ)≤2*d) (mx : ∀ i,i∉seed → (j i:ℝ)≤Δ)
    (Δp : 0<Δ) (ep : 0<ε) (R δ : NNReal) (δp : 0<δ)
    (short : 2*brownianClockUnit (n+1) K*δ≤1) :
    let N := n+1
    let a := brownianSeedUnit N K
    let u := brownianClockUnit N K
    let G := d*a
    let q := ν.real {1}
    let P := Measure.pi fun i => clockRowLaw (j i) ν
    let Z := fun (t : NNReal) (w : ∀ i,(Fin (j i) → ℝ) × ℕ) =>
      ∑ i∈Finset.univ \ seed,((j i:ℝ)/G)*firstRowNet (j i) q ⟨u*t,mul_nonneg
        (by dsimp [u,brownianClockUnit];positivity) t.coe_nonneg⟩ (w i)
    let m := ⌊(R:ℝ)/δ⌋₊+1
    P.real (⋃ i : Fin m,{w | ∃ h≤δ,ε < |Z ((i.val:NNReal)*δ+h) w-Z ((i.val:NNReal)*δ) w|})
      ≤ ((R:ℝ)/δ+1)*(2*exp (-ε^2/(2*(8*δ+(Δ/G)*ε/3)))) := by
  intro N a u G q P Z m
  let C := 2*exp (-ε^2/(2*(8*δ+(Δ/G)*ε/3)))
  let E (i : Fin m) := {w | ∃ h≤δ,ε < |Z ((i.val:NNReal)*δ+h) w-Z ((i.val:NNReal)*δ) w|}
  have each (i : Fin m) : P.real (E i)≤C :=
    printed_brownian_first_hit_cell j seed ν dp kp cn atom cap mx Δp ep ((i.val:NNReal)*δ) δ δp short
  have count : (m:ℝ)≤(R:ℝ)/δ+1 := by
    dsimp only [m];push_cast
    exact add_le_add_right (Nat.floor_le (div_nonneg R.coe_nonneg δ.coe_nonneg)) 1
  exact (measureReal_iUnion_fintype_le E).trans ((sum_le_sum (fun i _ => each i)).trans
    (by simpa using mul_le_mul_of_nonneg_right count (by dsimp [C];positivity : 0≤C)))

theorem first_hit_mesh_price_iterated_limits {R ε : ℝ} (ep : 0<ε) {jump : ℕ → ℝ}
    (small : Tendsto jump atTop (𝓝 0)) :
    (∀ δ : ℝ,0<δ → Tendsto (fun n => (R/δ+1)*(2*exp (-ε^2/(2*(8*δ+jump n*ε/3)))))
        atTop (𝓝 ((R/δ+1)*(2*exp (-ε^2/(16*δ)))))) ∧
    Tendsto (fun δ : ℝ => (R/δ+1)*(2*exp (-ε^2/(16*δ)))) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · intro δ hd
    have cont : ContinuousAt (fun z : ℝ => (R/δ+1)*(2*exp (-ε^2/(2*(8*δ+z*ε/3))))) 0 := by
      fun_prop (disch := positivity)
    convert cont.tendsto.comp small using 1
    simp
    ring_nf
    simp
  · let c := ε^2/16
    have cp : 0<c := by dsimp [c];positivity
    have lin := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c cp).comp (tendsto_inv_nhdsGT_zero (𝕜:=ℝ))
    have cn := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 c cp).comp (tendsto_inv_nhdsGT_zero (𝕜:=ℝ))
    have total := (lin.const_mul (2*R)).add (cn.const_mul 2)
    simp only [mul_zero,add_zero,Function.comp_def,Real.rpow_one,Real.rpow_zero,one_mul] at total
    apply total.congr'
    filter_upwards with δ
    have e : -ε^2/(16*δ) = -c*δ⁻¹ := by dsimp [c];ring
    rw [e];ring

theorem first_hit_physical_mesh_units {d K Δ : ℕ → ℝ} {k : ℝ} (kp : 0<k)
    (dg : Tendsto d atTop atTop) (small : Tendsto (fun n : ℕ => d n^4/n) atTop (𝓝 0))
    (coef : ∀ᶠ n in atTop,k*(d n)^2≤K n ∧ K n≤4*(d n)^2)
    (maxdeg : ∀ᶠ n in atTop,0≤Δ n ∧ Δ n≤2*d n) :
    Tendsto (fun n : ℕ => Δ n/(d n*brownianSeedUnit n (K n))) atTop (𝓝 0) ∧
    ∀ δ : ℝ,∀ᶠ n : ℕ in atTop,2*brownianClockUnit n (K n)*δ≤1 := by
  obtain ⟨ag,_,ug,_⟩ := brownian_scales kp dg small coef
  constructor
  · have lim := ((tendsto_inv_atTop_zero (𝕜:=ℝ)).comp ag).const_mul 2
    rw [mul_zero] at lim
    apply squeeze_zero' _ _ lim
    · filter_upwards [maxdeg,dg.eventually_gt_atTop 0,ag.eventually_gt_atTop 0] with n h dp ap
      exact div_nonneg h.1 (mul_nonneg dp.le ap.le)
    · filter_upwards [maxdeg,dg.eventually_gt_atTop 0,ag.eventually_gt_atTop 0] with n h dp ap
      apply (div_le_iff₀ (mul_pos dp ap)).mpr
      convert h.2 using 1
      field_simp;ring
  · intro δ
    have lim := (ug.const_mul 2).mul_const δ
    simp only [mul_zero,zero_mul] at lim
    exact (lim.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => h.le
end GTAll.Clocks
