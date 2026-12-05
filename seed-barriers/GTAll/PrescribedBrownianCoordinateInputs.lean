import GTAll.PrescribedUniformMeshWalls
namespace GTAll.Prescribed
open Finset Set MeasureTheory ProbabilityTheory Real

/-- The compact tests used for physical survival follow from the
finite-dimensional independent increments on the original Brownian path. -/
theorem compact_independent_brownian_coordinates {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ → Ω → ℝ)
    (blocks : ∀ T,0<T → ∀ (I J : Type) [Fintype I] [Fintype J] (s : I → ℝ) (t : J → ℝ),
      (∀ i,s i∈Set.Icc 0 T) → (∀ j,T≤t j) →
      IndepFun (fun ω i => B (s i) ω) (fun ω j => B (t j) ω-B T ω) P)
    (joint : ∀ (m : ℕ) (v : Fin m → NNReal),
      P.map (fun ω (i : Fin m) => B (∑ k : Fin m, (if k ≤ i then (v k:ℝ) else 0)) ω)=
      (Measure.pi (fun k => gaussianReal 0 (v k))).map
        (fun z (i : Fin m) => ∑ k : Fin m, (if k ≤ i then z k else 0)))
    (R : ℝ) (rr : 0<R) :
    (∀ h∈Set.Ioc 0 R,∀ (I : Type) [Fintype I] (t : I → ℝ), (∀ i,t i∈Set.Icc h R) →
      IndepFun (fun ω i => B (t i) ω-B h ω) (B h) P) ∧
    ∀ N : ℕ,0<N →
      let h := (R/N).toNNReal
      let v (i : Fin (N+1)) := if i=0 then 0 else h
      P.map (fun ω (i : Fin (N+1)) => B (i.val*(R/N)) ω)=
        (Measure.pi (fun i => gaussianReal 0 (v i))).map
          (fun z (i : Fin (N+1)) => ∑ k : Fin (N+1), (if k ≤ i then z k else 0)) := by
  constructor
  · intro h hh I _ t times
    have ind := blocks h hh.1 Unit I (fun _ => h) t (fun _ => ⟨hh.1.le,le_rfl⟩) (fun i => (times i).1)
    exact ind.symm.comp measurable_id (measurable_pi_apply ())
  · intro N _ h v
    let t (i : Fin (N+1)) := ∑ k : Fin (N+1), (if k ≤ i then (v k:ℝ) else 0)
    have eq (i : Fin (N+1)) : t i=(i.val:ℝ)*h := by
      calc t i = ↑(∑ k : Fin (N+1), (if k ≤ i then v k else 0) : NNReal) := by
                 rw [NNReal.coe_sum]
                 apply sum_congr rfl
                 intro k _
                 by_cases hk : k ≤ i <;> simp only [hk,if_pos,if_neg,not_false_eq_true,NNReal.coe_zero]
           _ = _ := by rw [show (∑ k : Fin (N+1), (if k ≤ i then v k else 0))=(i.val:NNReal)*h from
                 uniform_increment_times h i,NNReal.coe_mul,NNReal.coe_natCast]
    have hp : (h:ℝ)=R/N := Real.coe_toNNReal _ (div_nonneg rr.le (Nat.cast_nonneg _))
    have equal (i : Fin (N+1)) : t i=(i.val:ℝ)*(R/N) := by rw [eq,hp]
    simpa only [←equal] using joint (N+1) v
end GTAll.Prescribed
