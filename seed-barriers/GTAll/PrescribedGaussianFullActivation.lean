import GTAll.PrescribedRegularListRows
namespace GTAll.Prescribed
open Set Filter Topology Real MeasureTheory GTAll.GaussianLimit GTAll.ERCenter

/-- Original Gaussian window for activating every vertex of a uniform simple regular graph. -/
theorem gaussian_full_activation_on_regular_lists (c q β : ℝ) (cp : 0<c) (qp : 0<q)
    (βp : 0<β) (βq : β<q) (βhalf : β<1/2) (ε₀ : ℝ) (ep : 0<ε₀) (eu : ε₀<1)
    (D : ℕ → ℕ) (graph : ∀ n,listGraphical (fun _ : Fin n => D n))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto (fun n => (D n:ℝ)) atTop atTop)
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/(D n:ℝ))/(D n:ℝ) ∧ q≤(ν n).real {2})
    (tail : Tendsto (fun n : ℕ => n*(ν n).real (Ioi ⌊(1-ε₀)*(D n:ℝ)⌋₊)) atTop (𝓝 0))
    (loss : Tendsto (fun n => binomialDeficiency (fun _ : Fin n => D n) β (ν n)) atTop (𝓝 0)) :
    let F n := response (fun _ : Fin n => D n) (D n:ℝ) (thresholdCDF (ν n))
    let B n := b (fun _ : Fin n => D n) (D n:ℝ) (thresholdCDF (ν n))
    let A n := K (fun _ : Fin n => D n) (D n:ℝ) (thresholdCDF (ν n))
    let α n := sSup (GTAll.barrier (F n) '' Icc 0 β)
    let w (n : ℕ) := sqrt (n*(B n/A n))
    (∀ᶠ n in atTop,0<B n) → Tendsto (fun n : ℕ => n*(B n)^3/A n) atTop atTop →
    ∀ ε>0,∀ᶠ n in atTop,∀ a : Fin (n+1),
      |listIgnitionProbability (fun _ : Fin n => D n) (graph n) (ν n) n a - standardCDF (((a.val:ℝ)-n*α n)/w n)|<ε := by
  intro F B A α w bp strong
  let j (n : ℕ) (_ : Fin n) := D n
  let d n := (D n:ℝ)
  let e (n : ℕ) := (D n:ℝ)⁻¹
  let r (n : ℕ) := (n:ℝ)*binomialDeficiency (j n) β (ν n)+n*e n
  have degrees := regular_list_rows D dg
  have sparse := (original_gaussian_degree_sparsity c 0 q β qp βp βq (βhalf.trans (by norm_num)) j d ν dg degrees atoms bp strong).2
  obtain ⟨pos,vanish,paid,rn,small,d2⟩ := regular_full_allowance D ν β dg sparse loss
  have model := gaussian_near_full_activation c 0 q β cp qp βp βq βhalf e j graph d ν dg degrees atoms paid pos vanish loss bp strong
  have diff := regular_full_near_full_uniform D graph ν r ε₀ ep eu dg d2 rn small tail
  intro ε positive
  filter_upwards [diff (ε/2) (half_pos positive),model (ε/2) (half_pos positive)] with n near law
  exact fun a => (abs_sub_le _ (listIgnitionProbability (j n) (graph n) (ν n) ⌈(n:ℝ)-r n⌉₊ a) _).trans_lt
    ((add_lt_add (near a) (law a)).trans_eq (add_halves ε))
end GTAll.Prescribed
