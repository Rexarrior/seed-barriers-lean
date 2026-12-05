import GTAll.InaccessibleEndpointCount
import GTAll.InaccessibleEndpointResponse
namespace GTAll.ERCenter
open Finset Set MeasureTheory Filter Topology Real GTAll.Rows GTAll.Marks
open Classical

theorem inaccessible_original_graph_obstruction {c : ℝ} (cp : 0<c)
    (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (μ n)]
    (edge : ∀ᶠ n : ℕ in atTop,(μ n).real {true}=(log n)^2/n)
    (S : (n : ℕ) → Finset (Fin n)) (small : Tendsto (fun n => ((S n).card:ℝ)/n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,
      let d := (log (n:ℝ))^2
      let u := (1-c/d)/d
      let ν := residualThresholdLaw ⌊2*d/5⌋₊ u (1/10)
      let t := n/4
      let P := (Measure.pi (fun _ : Fin n => ν)).prod (innovationLaw n (Fin n) (μ n))
      let X (w : (Fin n → ℕ) × Innovations n (Fin n)) := lastingCount (S n) w.1 (fullTape (S n) w.1 w.2) t
      (Fintype.card {i : Fin n // i∉S n}:ℝ)*bin ((μ n).real {true}) t (thresholdCDF ν)≤3*n/25 ∧
      P.real {w | 3*(n:ℝ)/20≤(X w:ℝ)}≤exp (-(9*(n:ℝ)/5000)) ∧
      P.real {w | t<(GTAll.closure (graph w.2.1) w.1 (S n)).card}≤exp (-(9*(n:ℝ)/5000)) := by
  let d := fun n : ℕ => (log (n:ℝ))^2
  have grow : Tendsto d atTop atTop := (tendsto_pow_atTop (by decide : 2≠0)).comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have scaled : Tendsto (fun n => d n/100) atTop atTop := grow.atTop_div_const (by norm_num)
  have cost : Tendsto (fun n => 2*exp (-(d n/100))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp scaled).const_mul 2
  filter_upwards [eventually_ge_atTop (100:ℕ),grow.eventually_ge_atTop 100,grow.eventually_ge_atTop c,
    cost.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/100)),small.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/20)),edge]
    with n nh large cd price fraction he
  intro d₀ u ν t P X
  have np : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have dp : 0<d n := by linarith
  have ub : 0≤u := div_nonneg (sub_nonneg.mpr ((div_le_one dp).mpr cd)) dp.le
  have ut : u≤1/100 := by
    apply (div_le_iff₀ dp).mpr
    linarith only [div_nonneg cp.le dp.le,large]
  have room : u+1/10≤1 := by linarith
  haveI : IsProbabilityMeasure ν := residual_threshold_measure_probability _ ub (by norm_num) room
  have sm : ((S n).card:ℝ)<(n:ℝ)/20 := by linarith only [(div_lt_iff₀ np).mp fraction]
  have card : (S n).card<n := by exact_mod_cast (show ((S n).card:ℝ)<n by linarith only [sm,np])
  haveI : Nonempty {i : Fin n // i∉S n} := by
    have ne : S n≠univ := fun eq => by simp [eq] at card
    have missing : ¬∀ i,i∈S n := fun h => ne (Finset.eq_univ_iff_forall.mpr h)
    obtain ⟨i,hi⟩ := not_forall.mp missing
    exact ⟨i,hi⟩
  have floor : n≤4*t+3 := by dsimp [t];omega
  have floorR : (n:ℝ)≤4*t+3 := by exact_mod_cast floor
  have test : ((S n).card:ℝ)+3*n/20≤t := by
    linarith only [sm,floorR,(show (100:ℝ)≤n by exact_mod_cast nh)]
  have resp := inaccessible_quarter_response n (by omega) (show 20≤d n by linarith) ub
    (show (0:ℝ)≤1/10 by norm_num) room (μ n) he
  have q : bin ((μ n).real {true}) t (thresholdCDF ν)≤3/25 := by
    change bin ((μ n).real {true}) t (thresholdCDF ν)≤u+1/10+2*exp (-d n/100) at resp
    rw [neg_div] at resp
    linarith only [resp,ut,price]
  have cap : (Fintype.card {i : Fin n // i∉S n}:ℝ)≤n := by
    exact_mod_cast (Fintype.card_subtype_le (fun i : Fin n => i∉S n)).trans_eq (Fintype.card_fin n)
  have mean : (Fintype.card {i : Fin n // i∉S n}:ℝ)*bin ((μ n).real {true}) t (thresholdCDF ν)≤3*n/25 := by
    calc _ ≤ (Fintype.card {i : Fin n // i∉S n}:ℝ)*(3/25) := mul_le_mul_of_nonneg_left q (Nat.cast_nonneg _)
         _ ≤ (n:ℝ)*(3/25) := mul_le_mul_of_nonneg_right cap (by norm_num)
         _ = _ := by ring
  exact ⟨mean,inaccessible_endpoint_finite_test n t (S n) ν (μ n) (by omega) test mean⟩
end GTAll.ERCenter
