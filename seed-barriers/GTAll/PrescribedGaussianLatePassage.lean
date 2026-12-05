import GTAll.PrescribedGaussianLateInputs
import GTAll.PrescribedPhysicalLatePassage
import GTAll.PrescribedGaussianSparsity
import GTAll.PrescribedGaussianSourceScales
import GTAll.PrescribedWindowLatePayment

namespace GTAll.Prescribed
open Filter Topology MeasureTheory Real Set GTAll.ERCenter GTAll.Clocks GTAll.ClockMargins GTAll.GraphPorts
local instance lateGaussianSeedSpace (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance lateGaussianSeedDiscrete (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- Gaussian branch of the late passage statement on the original uniform
simple law. All the numerical constraints in the finite concentration step
follow from the printed list, threshold and window hypotheses. -/
theorem original_gaussian_late_passage (c C q β : ℝ) (cp : 0<c)
    (qp : 0<q) (βp : 0<β) (βq : β<q) (βu : β<1)
    (j : ∀ n,Fin n → ℕ) (d z : ℕ → ℝ)
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto d atTop atTop)
    (k : ℕ → ℕ) (idx : ∀ n,Fin (endCount (k n)) ≃ (Σ i,Fin (j n i)))
    (graphical : ∀ᶠ n in atTop,Nonempty (DegreeGraphs (fun e => (idx n e).1)))
    (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧
      ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2}) :
    let F n := response (j n) (d n) (thresholdCDF (ν n))
    let B n := b (j n) (d n) (thresholdCDF (ν n))
    let A n := K (j n) (d n) (thresholdCDF (ν n))
    let α n := GTAll.barrier (F n) (z n)
    (∀ᶠ n in atTop,z n∈Icc 0 β ∧ ∀ y∈Icc 0 β,GTAll.barrier (F n) y≤α n) →
    (∀ᶠ n in atTop,0<B n) → Tendsto (fun n : ℕ => n*(B n)^3/A n) atTop atTop →
    let J (n : ℕ) := (d n)^2+log ((n:ℝ)+2)
    let h n := (A n*J n/n)^((6:ℝ)⁻¹)/A n
    let r n := max (h n) (clockTime (16*(B n/A n)))
    let Ψ (n : ℕ) := sqrt (n*J n/A n)
    ∃ L>0,∃ γ>0,
      Tendsto (fun n : ℕ => exp (96*(d n)^2)*(L*n^2*exp (-γ*Ψ n)+L*d n*exp (-γ*n))) atTop (𝓝 0) ∧
      ∀ X : ℝ,∀ᶠ n : ℕ in atTop,∀ a : Fin (n+1),
      |((a.val:ℝ)-n*α n)/sqrt (n*(B n/A n))|≤X →
      let P := inputLaw (j n) (fun _ => ν n) a.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ a.isLt)
      let S := completedSimpleEvent (idx n)
      P.real ((passedPhysicalHorizon (idx n) (r n) \ passedPhysicalHorizon (idx n) (clockTime β)) ∩ S)/P.real S ≤
        exp (96*(d n)^2)*(L*n^2*exp (-γ*Ψ n)+L*d n*exp (-γ*n)) := by
  classical
  intro F B A α mx bp strong J h r Ψ
  obtain ⟨⟨lo,lp,coef⟩,bz,center,_,_⟩ := physical_gaussian_source_scales c C q β qp βp βq βu j d z ν dg degrees atoms mx bp strong
  obtain ⟨ε,ep,ρ,rp,L,Lp,γ,gp,finite⟩ := physical_late_passage_on_list c C q β cp qp βp βq βu
  have sparse := (original_gaussian_degree_sparsity c C q β qp βp βq βu j d ν dg degrees atoms bp strong).2
  have scales := gaussian_late_comparison_inputs lp dg sparse coef bp bz center strong ep rp βp βu
  have kbase : ∀ᶠ n in atTop,1≤A n ∧ A n≤4*(d n)^2 := ((scales 0).and coef).mono fun _ v => ⟨v.1.1,v.2.2⟩
  have payment := original_late_payment (by norm_num : (0:ℝ)<4) dg sparse kbase gp Lp.le (by norm_num : (0:ℝ)≤96)
  refine ⟨L,Lp,γ,gp,payment,?_⟩
  intro X
  filter_upwards [dg.eventually finite,scales X,degrees,atoms,graphical,eventually_gt_atTop (0:ℕ)]
    with n pr inputs deg atms graph nz
  obtain ⟨_,pop,hp,hsmall,price,enough,top,starts,te,tf,budgets⟩ := inputs
  let i : Fin n := ⟨0,nz⟩
  letI : Nonempty (Fin n) := ⟨i⟩
  letI : Nonempty (Fin (endCount (k n))) := ⟨(idx n).symm ⟨i,⟨0,deg.1 i⟩⟩⟩
  let G := DegreeGraphs (fun e => (idx n e).1)
  letI : Nonempty G := graph
  letI : Fintype G := Fintype.ofFinite _
  letI : MeasurableSpace G := ⊤
  letI : DiscreteMeasurableSpace G := ⟨fun _ => trivial⟩
  intro a coord P S
  obtain ⟨apos,cap⟩ := budgets a coord
  have raw := pr n (k n) (j n) (idx n) deg.1 deg.2.1 deg.2.2 pop (ν n)
    atms.1 atms.2.1 atms.2.2 a (h n) (r n) apos hp (le_max_left _ _) hsmall enough cap top starts te tf
  have eq : passedPhysicalHorizon (idx n) (r n) \ passedPhysicalHorizon (idx n) (clockTime β)=
      {s | r n<stopped (idx n) s ∧ stopped (idx n) s≤clockTime β} := by
    ext s
    simp only [passedPhysicalHorizon,Set.mem_diff,Set.mem_setOf_eq,dif_pos (inferInstance : Nonempty (Fin (endCount (k n)))),not_lt]
  change (n:ℝ)*(A n)^2*(h n)^3=Ψ n at price
  rw [eq,←price]
  exact raw
end GTAll.Prescribed
