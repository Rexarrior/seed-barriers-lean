import GTAll.DeadlineActualLeaf
import GTAll.DeadlineOriginalWindowLaw

namespace GTAll.Service
open Finset MeasureTheory GTAll.Clocks
open Classical
local instance (priority := 2000) admissionFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq

noncomputable def prefixSum (h k : ℕ) (g : ℕ → ℝ) :=
  ∑ i∈univ.filter (fun j : Fin h => j.val<k),g i.val

/-- A test directly on the original physical process implies the calendar
admission event almost surely. Only the actual reached queues, rank at u,
and deterministic nominal sums enter the test. -/
theorem actual_queues_imply_window_admission {n : ℕ} {C : Type*} [DecidableEq C]
    (M : Model (Fin n) C) (g : Geometry M) (b : Edges (Fin n)) (order : List (C × Fin n))
    (fixed : ∀ a∈order,M.component a.2=some a.1) (nod : M.deadline=none)
    (f l u cap : ℕ) (uf : u≤f) (τ : ℝ) (ψ : ℕ → ℝ) (a m U e : ℝ)
    (lower : ∀ i<u,m≤ψ i)
    (varL : prefixSum u l (fun i => ((ψ i)⁻¹)^2)≤U) (varU : prefixSum u u (fun i => ((ψ i)⁻¹)^2)≤U)
    (left : prefixSum u l (fun i => (ψ i)⁻¹)+(e+2*a*U)≤τ)
    (right : τ≤prefixSum u u (fun i => (ψ i)⁻¹)-(e+2*a*U)) :
    let s := initial order ∅
    ∀ᵐ d ∂clockProduct n,let B := withDelay M d
      let qs := bundles B ∅ ∅ b f s
      (∀ v∈M.slow,0≤d v) → u≤qs.length → ((qs.take u).foldl (appendBundle B) s).history.length≤cap →
      (∀ i<u,|((waitingSet B ∅ b ((bundles B ∅ ∅ b i s).foldl (appendBundle B) s)).card:ℝ)-ψ i|≤a) →
      windowAdmitted M b order f l u cap τ ψ a m U e d := by
  let s := initial order (∅ : Finset C)
  let p := graphCalendarPolicy M b n u (Function.Embedding.refl _) s
  filter_upwards [calendar_policy_partition p] with d hd
  let B := withDelay M d
  dsimp only
  intro delays enough mass err
  obtain ⟨z,occurs,_⟩ := hd
  have reach : (bundles B ∅ ∅ b u s).length=u := by
    rw [trace_cut_fuel B ∅ ∅ b s f u uf,List.length_take,min_eq_left enough]
  have branch := reached_leaf_physical_queues M g b order fixed nod u d reach z occurs
  refine ⟨delays,enough,mass,z,occurs,branch.1.ge,fun i => lower i.val (i.isLt.trans_le branch.1.le),
    fun i => ?_,?_,?_,?_,?_⟩
  · rw [branch.2 i]; exact err i.val (i.isLt.trans_le branch.1.le)
  · change prefixSum (p.branch z).1 l (fun i => ((ψ i)⁻¹)^2)≤U; rwa [branch.1]
  · change prefixSum (p.branch z).1 u (fun i => ((ψ i)⁻¹)^2)≤U; rwa [branch.1]
  · change prefixSum (p.branch z).1 l (fun i => (ψ i)⁻¹)+(e+2*a*U)≤τ; rwa [branch.1]
  · change τ≤prefixSum (p.branch z).1 u (fun i => (ψ i)⁻¹)-(e+2*a*U); rwa [branch.1]

end GTAll.Service
