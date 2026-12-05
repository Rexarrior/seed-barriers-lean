import GTAll.PrescribedPhysicalLatePassage
import GTAll.PrescribedBrownianLateInputs
import GTAll.PrescribedEmptySeedStop
namespace GTAll.Prescribed
open Filter Topology MeasureTheory Real Set GTAll.ERCenter GTAll.Clocks GTAll.ClockMargins GTAll.GraphPorts
local instance lateBrownianSeedSpace (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance lateBrownianSeedDiscrete (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- Equation (pw-late) on the true simple-matching law in the entire
bounded signed Brownian window, including the zero seed budget. -/
theorem original_brownian_late_passage (c C q β : ℝ) (cp : 0<c)
    (qp : 0<q) (βp : 0<β) (βq : β<q) (βu : β<1)
    (j : ∀ n,Fin n → ℕ) (d : ℕ → ℝ)
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto d atTop atTop)
    (k : ℕ → ℕ) (idx : ∀ n,Fin (endCount (k n)) ≃ (Σ i,Fin (j n i)))
    (graphical : ∀ᶠ n in atTop,Nonempty (DegreeGraphs (fun e => (idx n e).1)))
    (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧
      ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2}) :
    let B n := b (j n) (d n) (thresholdCDF (ν n))
    let A n := K (j n) (d n) (thresholdCDF (ν n))
    let a₀ (n : ℕ) := brownianSeedUnit n (A n)
    Tendsto (fun n : ℕ => (d n)^4/n) atTop (𝓝 0) →
    ∀ H : ℝ,(∀ᶠ n in atTop,|B n*a₀ n|≤H) →
    let J (n : ℕ) := (d n)^2+log ((n:ℝ)+2)
    let h n := (A n*J n/n)^((6:ℝ)⁻¹)/A n
    let Ψ (n : ℕ) := sqrt (n*J n/A n)
    ∃ L>0,∃ γ>0,
      Tendsto (fun n : ℕ => exp (96*(d n)^2)*(L*n^2*exp (-γ*Ψ n)+L*d n*exp (-γ*n))) atTop (𝓝 0) ∧
      ∀ X : ℝ,∀ᶠ n : ℕ in atTop,∀ a : Fin (n+1),(a.val:ℝ)≤X*a₀ n →
      let P := inputLaw (j n) (fun _ => ν n) a.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ a.isLt)
      let S := completedSimpleEvent (idx n)
      P.real ((passedPhysicalHorizon (idx n) (h n) \ passedPhysicalHorizon (idx n) (clockTime β)) ∩ S)/P.real S ≤
        exp (96*(d n)^2)*(L*n^2*exp (-γ*Ψ n)+L*d n*exp (-γ*n)) := by
  classical
  intro B A a₀ sparse H signed J h Ψ
  obtain ⟨lo,_,_,lp,_,_,model⟩ := true_prescribed_maximizer c C q β qp βp βq βu
  have coef : ∀ᶠ n in atTop,lo*(d n)^2≤A n ∧ A n≤4*(d n)^2 := by
    filter_upwards [dg.eventually model,degrees,atoms,eventually_gt_atTop (0:ℕ)] with n m deg law nz
    have x := m n nz (j n) deg.1 deg.2.1 deg.2.2 (ν n) law.1 law.2.1 law.2.2
    exact ⟨x.1,x.2.1⟩
  obtain ⟨ε,_,ρ,rp,L,Lp,γ,gp,finite⟩ := physical_late_passage_on_list c C q β cp qp βp βq βu
  have scales := brownian_late_comparison_inputs lp dg sparse coef signed ε rp βp βu
  have kbase : ∀ᶠ n in atTop,1≤A n ∧ A n≤4*(d n)^2 := ((scales 0).and coef).mono fun _ v => ⟨v.1.1,v.2.2⟩
  have payment := original_late_payment (by norm_num : (0:ℝ)<4) dg sparse kbase gp Lp.le (by norm_num : (0:ℝ)≤96)
  refine ⟨L,Lp,γ,gp,payment,?_⟩
  intro X
  filter_upwards [dg.eventually finite,scales X,degrees,atoms,graphical,eventually_gt_atTop (0:ℕ),dg.eventually_gt_atTop 0]
    with n pr inputs deg atms graph nz dp
  obtain ⟨_,pop,hp,hsmall,price,enough,top,starts,te,tf,room⟩ := inputs
  let i : Fin n := ⟨0,nz⟩
  letI : Nonempty (Fin n) := ⟨i⟩
  letI : Nonempty (Fin (endCount (k n))) := ⟨(idx n).symm ⟨i,⟨0,deg.1 i⟩⟩⟩
  let G := DegreeGraphs (fun e => (idx n e).1)
  letI : Nonempty G := graph
  letI : Fintype G := Fintype.ofFinite _
  letI : MeasurableSpace G := ⊤
  letI : DiscreteMeasurableSpace G := ⟨fun _ => trivial⟩
  intro a coord P S
  by_cases apos : 0<a.val
  · have raw := pr n (k n) (j n) (idx n) deg.1 deg.2.1 deg.2.2 pop (ν n)
      atms.1 atms.2.1 atms.2.2 a (h n) (h n) apos hp le_rfl hsmall enough (coord.trans room) top starts te tf
    have eq : passedPhysicalHorizon (idx n) (h n) \ passedPhysicalHorizon (idx n) (clockTime β)=
        {s | h n<stopped (idx n) s ∧ stopped (idx n) s≤clockTime β} := by
      ext s
      simp only [passedPhysicalHorizon,Set.mem_diff,Set.mem_setOf_eq,dif_pos (inferInstance : Nonempty (Fin (endCount (k n)))),not_lt]
    change (n:ℝ)*(A n)^2*(h n)^3=Ψ n at price
    rw [eq,←price]
    exact raw
  · have az : a.val=0 := Nat.eq_zero_of_not_pos apos
    have stop : ∀ᵐ z ∂P,stopped (idx n) z=0 := by
      have ae : a=0 := Fin.ext az
      subst a
      exact original_empty_seed_stops (j n) (idx n) (ν n) atms.1
    have empty : P.real ((passedPhysicalHorizon (idx n) (h n) \ passedPhysicalHorizon (idx n) (clockTime β)) ∩ S)=0 := by
      apply (measureReal_eq_zero_iff).mpr
      apply measure_mono_null _ (ae_iff.mp stop)
      rintro z ⟨⟨live,_⟩,_⟩ eq
      have live : h n<stopped (idx n) z := by
        simpa only [passedPhysicalHorizon,Set.mem_setOf_eq,dif_pos (inferInstance : Nonempty (Fin (endCount (k n))))] using live
      exact (not_lt_of_ge hp.le) (live.trans_eq eq)
    rw [empty,zero_div]
    positivity
end GTAll.Prescribed
