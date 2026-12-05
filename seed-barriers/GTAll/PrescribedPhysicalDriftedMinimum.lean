import GTAll.PrescribedUniformMeshWalls
import GTAll.PrescribedDriftedCompactModulus
import GTAll.PrescribedCompactSurvivalTransfer
import GTAll.PrescribedFutureCoordinates
namespace GTAll.Prescribed
open Finset Set MeasureTheory ProbabilityTheory Filter Topology Real GTAll.Clocks GTAll.ERCenter

/-- Compact persistence of the drifted physical ordinary field for every
permitted fixed seed sequence. The target process is given by its Gaussian
mesh laws, independent future increments and almost sure continuity. -/
theorem original_drifted_clock_minimum (c C q β : ℝ) (cp : 0<c) (qp : 0<q) (βp : 0<β)
    (βq : β<q) (β1 : β<1) (j : ∀ n,Fin n → ℕ) (d : ℕ → ℝ) (S : ∀ n,Finset (Fin n))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto d atTop atTop)
    (growth : Tendsto (fun n : ℕ => d n^4/n) atTop (𝓝 0))
    (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧
      ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2})
    {W : Type*} [MeasurableSpace W] (Q : Measure W) [IsProbabilityMeasure Q]
    (B : ℝ → W → ℝ) (coord : ∀ t,Measurable (B t)) (R : ℝ) (rp : 0<R)
    (g : ℝ → ℝ) (gc : ContinuousOn g (Set.Icc 0 R)) (start : 0<g 0)
    (paths : ∀ᵐ ω ∂Q,ContinuousOn (fun t => B t ω) (Set.Icc 0 R) ∧ B 0 ω=0)
    (gauss : ∀ h∈Set.Ioc 0 R,Q.map (B h)=gaussianReal 0 h.toNNReal)
    (future : ∀ h∈Set.Ioc 0 R,∀ (I : Type) [Fintype I] (t : I → ℝ), (∀ i,t i∈Set.Icc h R) →
      IndepFun (fun ω i => B (t i) ω-B h ω) (B h) Q)
    (grid : ∀ N : ℕ,0<N →
      let h := (R/N).toNNReal
      let v (i : Fin (N+1)) := if i=0 then 0 else h
      Q.map (fun ω (i : Fin (N+1)) => B (i.val*(R/N)) ω)=
        (Measure.pi (fun i => gaussianReal 0 (v i))).map
          (fun z (i : Fin (N+1)) => ∑ k : Fin (N+1),if k ≤ i then z k else 0)) :
    let A n := K (j n) (d n) (thresholdCDF (ν n))
    let a (n : ℕ) := brownianSeedUnit n (A n)
    let u (n : ℕ) := brownianClockUnit n (A n)
    ∀ X : ℝ,(∀ᶠ n in atTop,((S n).card:ℝ)≤X*a n) →
    let F (n : ℕ) (z : ∀ i,(Fin (j n i) → ℝ)×ℕ) (s : ℝ) :=
      (d n*a n)⁻¹*ordinaryField (j n) (S n) (ν n) (s*u n) z+g s
    Tendsto (fun n => (Measure.pi (fun i => clockRowLaw (j n i) (ν n))).real {ω | 0<sInf (F n ω '' Set.Icc 0 R)})
      atTop (𝓝 (Q.real {ω | 0<sInf ((fun t => B t ω+g t) '' Set.Icc 0 R)})) := by
  intro A a u X cap F
  let P n := Measure.pi (fun i => clockRowLaw (j n i) (ν n))
  let f (ω : W) (s : ℝ) := B s ω+g s
  apply compact_survival_from_meshes P F Q f (fun t => (coord t).add_const _) rp
    (paths.mono fun _ h => h.1.add gc) (compact_gaussian_drift_avoids_zero Q B coord g rp paths gc start gauss future) start
  · intro N np w wall
    let δ := R/N
    let h := δ.toNNReal
    let v (i : Fin (N+1)) := if i=0 then 0 else h
    let Y (z : Fin (N+1) → ℝ) (i : Fin (N+1)) := ∑ k : Fin (N+1),if k ≤ i then z k else 0
    let U (ω : W) (i : Fin (N+1)) := B (i.val*δ) ω
    let G := Measure.pi (fun i => gaussianReal 0 (v i))
    let E := {z : Fin (N+1) → ℝ | ∀ i,w<z i+g (i.val*δ)}
    have dp : 0<δ := div_pos rp (by exact_mod_cast np)
    have hr : (h:ℝ)=δ := Real.coe_toNNReal δ dp.le
    have um : Measurable U := measurable_pi_lambda _ (fun _ => coord _)
    have ym : Measurable Y := measurable_pi_lambda _ (fun i => Finset.measurable_sum _ (fun k _ => by
      by_cases ki : k ≤ i <;> simp only [ki,if_true,if_false] <;> first | exact measurable_pi_apply k | exact measurable_const))
    have em : MeasurableSet E := by
      simp only [E,setOf_forall]
      exact MeasurableSet.iInter (fun i => measurableSet_lt measurable_const ((measurable_pi_apply i).add_const _))
    have eq : Q.real (U ⁻¹' E)=G.real (Y ⁻¹' E) := by
      have id : Q.map U=G.map Y := grid N np
      rw [measureReal_def,measureReal_def,←Measure.map_apply um em,←Measure.map_apply ym em,id]
    have bound := original_drifted_mesh_walls c C q β cp qp βp βq β1 j d S ν dg growth degrees atoms X cap N h
      (by exact_mod_cast (hr.symm ▸ dp)) g w (ne_of_lt ((le_abs_self w).trans_lt wall))
    simp only [hr] at bound
    exact eq.symm ▸ bound
  · intro ε ep η hp
    obtain ⟨N,np,osc⟩ := original_drifted_compact_modulus c C q β cp qp βp βq β1 j d ν dg growth degrees atoms
      R rp g gc ε ep η hp
    exact ⟨N,np,osc.mono (fun n h => h (S n))⟩
end GTAll.Prescribed
