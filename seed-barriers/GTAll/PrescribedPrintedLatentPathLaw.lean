import GTAll.PrescribedOriginalLatentPathTransfer
import GTAll.PrescribedPhysicalCompactPathLaw
import GTAll.PrescribedFunctionalFieldTransfer
namespace GTAll.Prescribed
open Set Finset Filter Topology MeasureTheory ProbabilityTheory Real GTAll.Clocks GTAll.ClockMargins GTAll.ClockQueue GTAll.GaussianLimit GTAll.ERCenter

/-- Entire compact-path test law for the printed latent numerator divided by G,
with the original row clocks, thresholds and prescribed exact seed identities.
Test measurability is required only for the scalar path observables. -/
theorem printed_latent_compact_test_limit (c C q β : ℝ) (cp : 0<c) (qp : 0<q) (βp : 0<β)
    (βq : β<q) (β1 : β<1) (j : ∀ n,Fin n → ℕ) (d : ℕ → ℝ) (a : ∀ n,Fin (n+1))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (k : ℕ → ℕ)
    (idx : ∀ n,Fin (endCount (k n)) ≃ (Σ i,Fin (j n i))) (dg : Tendsto d atTop atTop)
    (sparse : Tendsto (fun n : ℕ => d n^4/n) atTop (𝓝 0))
    (deg : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧
      ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2})
    (R x ℓ : ℝ) (rp : 0<R)
    {W : Type*} [MeasurableSpace W] (Q : Measure W) [IsProbabilityMeasure Q]
    (B : ℝ → W → ℝ) (coord : ∀ t,Measurable (B t))
    (paths : ∀ᵐ ω ∂Q,ContinuousOn (fun t => B t ω) (Set.Icc 0 R))
    (grid : ∀ N : ℕ,0<N →
      let h := (R/N).toNNReal
      let v (i : Fin (N+1)) := if i=0 then 0 else h
      Q.map (fun ω (i : Fin (N+1)) => B (i.val*(R/N)) ω)=
        (Measure.pi (fun i => gaussianReal 0 (v i))).map
          (fun z (i : Fin (N+1)) => ∑ k : Fin (N+1),if k ≤ i then z k else 0))
    (S : ∀ n,Finset (Fin n)) (exactSize : ∀ n,(S n).card=(a n).val) :
    let A n := K (j n) (d n) (thresholdCDF (ν n))
    let b' n := b (j n) (d n) (thresholdCDF (ν n))
    let U (n : ℕ) := brownianSeedUnit n (A n)
    let u (n : ℕ) := brownianClockUnit n (A n)
    let P n := Measure.pi (fun i => clockRowLaw (j n i) (ν n))
    let Y n (S : Finset (Fin n)) (w : ∀ i,(Fin (j n i) → ℝ) × ℕ) (s : ℝ) :=
      ordinaryField (j n) S (ν n) (s*u n) w/(d n*U n)+(x-ℓ*s+s^2/2)
    let F n (S : Finset (Fin n)) (w : ∀ i,(Fin (j n i) → ℝ) × ℕ) (s : ℝ) :=
      ((endCount (k n):ℝ)*exp (-2*(s*u n))-∑ i,nonseedRow (j n) S (s*u n) i (w i))/(d n*U n)
    Tendsto (fun n => ((a n).val:ℝ)/U n) atTop (𝓝 x) → Tendsto (fun n => b' n*U n) atTop (𝓝 ℓ) →
    ∀ Φ : (ℝ → ℝ) → ℝ,(∀ f,|Φ f|≤1) →
      (∀ f g δ,(∀ t∈Icc 0 R,|f t-g t|≤δ) → |Φ f-Φ g|≤δ) →
      (∀ n,Measurable fun w => Φ (F n (S n) w)) → (∀ n,Measurable fun w => Φ (Y n (S n) w)) →
      Tendsto (fun n => ∫ w,Φ (F n (S n) w) ∂P n) atTop
        (𝓝 (∫ w,Φ (fun s => x+B s w-ℓ*s+s^2/2) ∂Q)) := by
  intro A b' U u P Y F height slope Φ bound lip fm ym
  let g s := x-ℓ*s+s^2/2
  have gc : Continuous g := by dsimp [g]; fun_prop
  obtain ⟨lo,_,_,lp,_,_,model⟩ := true_prescribed_maximizer c C q β qp βp βq β1
  have boundS : ∀ᶠ n in atTop,((S n).card:ℝ)≤(x+1)*U n := by
    filter_upwards [dg.eventually model,deg,atoms,dg.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ),
      height.eventually (gt_mem_nhds (lt_add_one x))] with n h row atom dp nz ht
    have mo := h n nz (j n) row.1 row.2.1 row.2.2 (ν n) atom.1 atom.2.1 atom.2.2
    have up := (brownian_units (by exact_mod_cast nz : 0<(n:ℝ)) ((mul_pos lp (sq_pos_of_pos dp)).trans_le mo.1)).1
    rw [exactSize]
    exact ((div_lt_iff₀ up).mp ht).le
  have reorder (n : ℕ) (w : ∀ i,(Fin (j n i) → ℝ)×ℕ) :
      (fun s => (d n*U n)⁻¹*ordinaryField (j n) (S n) (ν n) (s*u n) w+g s)=Y n (S n) w := by
    funext s; dsimp only [Y,g]; ring
  have brown (w : W) : (fun s => B s w+g s)=(fun s => x+B s w-ℓ*s+s^2/2) := by funext s; dsimp only [g]; ring
  have reorderTest (n : ℕ) :
      (fun w => Φ (fun s => (d n*U n)⁻¹*ordinaryField (j n) (S n) (ν n) (s*u n) w+g s)) =
        (fun w => Φ (Y n (S n) w)) := funext fun w => congrArg Φ (reorder n w)
  have meas (n : ℕ) : Measurable
      (fun w => Φ (fun s => (d n*U n)⁻¹*ordinaryField (j n) (S n) (ν n) (s*u n) w+g s)) :=
    (reorderTest n).symm ▸ ym n
  have model' := physical_compact_path_test_law c C q β cp qp βp βq β1 j d S ν dg sparse deg atoms Q B coord R rp g gc.continuousOn paths grid
    (x+1) boundS Φ bound lip meas
  change Tendsto (fun n => ∫ w,Φ (fun s => (d n*U n)⁻¹*ordinaryField (j n) (S n) (ν n) (s*u n) w+g s) ∂P n) atTop
    (𝓝 (∫ w,Φ (fun s => B s w+g s) ∂Q)) at model'
  have modelY : Tendsto (fun n => ∫ w,Φ (Y n (S n) w) ∂P n) atTop (𝓝 (∫ w,Φ (fun s => x+B s w-ℓ*s+s^2/2) ∂Q)) := by
    have wb : (fun w => Φ (fun s => B s w+g s))=(fun w => Φ (fun s => x+B s w-ℓ*s+s^2/2)) :=
      funext fun w => congrArg Φ (brown w)
    rw [←wb]
    exact model'.congr (fun n => congrArg (fun ψ => ∫ w,ψ w ∂P n) (reorderTest n))
  have small := original_latent_path_error_vanishes c C q β cp qp βp βq β1 j d a ν k idx dg sparse deg atoms R x ℓ rp height slope
  exact modelY.congr_dist (path_test_transfer_on_varying_rows P (fun n => F n (S n)) (fun n => Y n (S n)) R Φ bound lip fm ym
    (fun ε ep η hp => (small ε ep η hp).mono fun n h => h (S n) (exactSize n)))
end GTAll.Prescribed
