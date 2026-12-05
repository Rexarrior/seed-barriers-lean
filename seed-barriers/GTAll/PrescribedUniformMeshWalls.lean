import GTAll.PrescribedPhysicalMeshCrossing
import Mathlib.Order.Interval.Finset.Fin
namespace GTAll.Prescribed
open Finset MeasureTheory ProbabilityTheory Filter Topology Real GTAll.Clocks GTAll.ERCenter

/-- The zero-time cell has variance zero. Every subsequent equal-length
increment contributes one step to the actual clock observation time. -/
theorem uniform_increment_times {N : ℕ} (h : NNReal) (i : Fin (N+1)) :
    (∑ k : Fin (N+1),if k ≤ i then (if k=0 then 0 else h) else 0)=(i.val:NNReal)*h := by
  classical
  have cells (k : Fin (N+1)) : (if k ≤ i then (if k=0 then 0 else h) else 0)=
      (if k∈Ioc (0:Fin (N+1)) i then h else 0) := by
    by_cases z : k=0
    · subst k; simp
    · have p : (0:Fin (N+1))<k := lt_of_le_of_ne (Fin.zero_le _) (Ne.symm z)
      simp [z,p]
  simp_rw [cells,←sum_filter]
  rw [filter_mem_eq_inter,univ_inter]
  simp only [sum_const,Fin.card_Ioc,Fin.val_zero,Nat.sub_zero,nsmul_eq_mul]

/-- Finite uniform clock grids with arbitrary deterministic drift, on
the original seed and clock sample. The Gaussian target law is specified
by independent centered normal increments on that same deterministic grid. -/
theorem original_drifted_mesh_walls (c C q β : ℝ) (cp : 0<c) (qp : 0<q) (βp : 0<β)
    (βq : β<q) (β1 : β<1) (j : ∀ n,Fin n → ℕ) (d : ℕ → ℝ) (S : ∀ n,Finset (Fin n))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto d atTop atTop)
    (growth : Tendsto (fun n : ℕ => d n^4/n) atTop (𝓝 0))
    (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧
      ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2}) :
    let A n := K (j n) (d n) (thresholdCDF (ν n))
    let a (n : ℕ) := brownianSeedUnit n (A n)
    let u (n : ℕ) := brownianClockUnit n (A n)
    ∀ X : ℝ,(∀ᶠ n in atTop,((S n).card:ℝ)≤X*a n) → ∀ N : ℕ,∀ h : NNReal,0<h →
    ∀ g : ℝ → ℝ,∀ w : ℝ,w≠g 0 →
    let v (i : Fin (N+1)) := if i=0 then 0 else h
    let F (n : ℕ) (z : ∀ i,(Fin (j n i) → ℝ)×ℕ) (s : ℝ) := (d n*a n)⁻¹*ordinaryField (j n) (S n) (ν n) (s*u n) z
    let Y (z : Fin (N+1) → ℝ) (i : Fin (N+1)) := ∑ k : Fin (N+1),if k ≤ i then z k else 0
    Tendsto (fun n => (Measure.pi (fun i => clockRowLaw (j n i) (ν n))).real
      {z | ∀ i : Fin (N+1),w<F n z (i.val*h)+g (i.val*h)}) atTop
      (𝓝 ((Measure.pi (fun i => gaussianReal 0 (v i))).real {z | ∀ i : Fin (N+1),w<Y z i+g (i.val*h)})) := by
  intro A a u X cap N h hp g w ne v F Y
  let t (i : Fin (N+1)) := ∑ k : Fin (N+1),if k ≤ i then (v k:ℝ) else 0
  have eq (i : Fin (N+1)) : t i=(i.val:ℝ)*h := by
    calc t i = ↑(∑ k : Fin (N+1),if k ≤ i then v k else 0 : NNReal) := by
               rw [NNReal.coe_sum]
               apply sum_congr rfl
               intro k _
               by_cases hk : k ≤ i <;> simp only [hk,if_pos,if_neg,not_false_eq_true,NNReal.coe_zero]
         _ = _ := by rw [show (∑ k : Fin (N+1),if k ≤ i then v k else 0)=(i.val:NNReal)*h from
               uniform_increment_times h i,NNReal.coe_mul,NNReal.coe_natCast]
  have law := physical_brownian_joint_mesh_crossing c C q β cp qp βp βq β1 j d S ν dg growth degrees atoms X cap (N+1) v
    (fun i => w-g (i.val*h)) (fun i zero => by
      rw [show (∑ k : Fin (N+1),if k ≤ i then v k else 0)=(i.val:NNReal)*h from uniform_increment_times h i] at zero
      have z : i.val=0 := by
        have q := (mul_eq_zero.mp zero).resolve_right (ne_of_gt hp)
        exact_mod_cast q
      change w-g ((i.val:ℝ)*h)≠0
      rw [z,Nat.cast_zero,zero_mul,sub_ne_zero]; exact ne)
  change Tendsto (fun n => (Measure.pi _).real {z | ∀ i,w-g (i.val*h)<F n z (t i)}) atTop
    (𝓝 ((Measure.pi (fun i => gaussianReal 0 (v i))).real {z | ∀ i,w-g (i.val*h)<Y z i})) at law
  simpa only [eq,sub_lt_iff_lt_add] using law
end GTAll.Prescribed
