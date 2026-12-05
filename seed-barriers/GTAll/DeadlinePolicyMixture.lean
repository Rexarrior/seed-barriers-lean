import GTAll.DeadlineGraphPolicy
import GTAll.DeadlinePhysicalTiming

namespace GTAll.Service
open Finset MeasureTheory ProbabilityTheory GTAll.Clocks Real Set
open Classical

/-- Integrating conditional estimates over all good leaves charges their
common tail bound only once, for arbitrary measurable or outer events. -/
theorem calendar_good_leaf_cost {n : ℕ} (p : CalendarPolicy n) (G : p.Leaf → Prop)
    (E : p.Leaf → Set (Fin n → ℝ)) {δ : ℝ} (pos : 0≤δ)
    (cost : ∀ l,G l → (cond (clockProduct n) (p.branch l).2.occurs).real (E l)≤δ) :
    (clockProduct n).real {d | ∃ l,G l ∧ d∈(p.branch l).2.occurs ∧ d∈E l}≤δ := by
  let P := clockProduct n
  let cell (l : p.Leaf) := (p.branch l).2.occurs
  let F (l : p.Leaf) := if G l then cell l∩E l else ∅
  have included : {d | ∃ l,G l ∧ d∈(p.branch l).2.occurs ∧ d∈E l}⊆⋃ l,F l := by
    intro d hd; obtain ⟨l,good,inside,err⟩ := hd
    exact mem_iUnion.mpr ⟨l,by simpa [F,good] using And.intro inside err⟩
  have single (l) : P.real (F l)≤δ*P.real (cell l) := by
    by_cases good : G l
    · have measurable : MeasurableSet (cell l) := calendar_rect_measurable _ _ (fun _ => MeasurableSet.univ)
      have eq := congrArg ENNReal.toReal (cond_mul_eq_inter measurable (E l) P)
      rw [ENNReal.toReal_mul] at eq
      rw [show F l=cell l∩E l from if_pos good]
      exact eq.symm.trans_le (mul_le_mul_of_nonneg_right (cost l good) measureReal_nonneg)
    · simp only [F,good,if_false,measureReal_empty]
      exact mul_nonneg pos measureReal_nonneg
  have mass : ∑ l,P.real (cell l)=1 := by
    have f (l) : P (cell l)=(p.branch l).2.weight := by
      simpa only [cell,CalendarBranch.occurs,measure_univ,prod_const_one,mul_one] using
        calendar_branch_rectangle (p.branch l).2 (fun _ => univ) (fun _ => MeasurableSet.univ)
    change (∑ l,(P (cell l)).toReal)=1
    rw [←ENNReal.toReal_sum (fun l _ => measure_ne_top P (cell l))]
    simp only [f,calendar_policy_weights,ENNReal.toReal_one]
  exact (measureReal_mono (μ:=P) included).trans ((measureReal_iUnion_fintype_le F).trans
    ((sum_le_sum (fun l _ => single l)).trans_eq (by rw [←mul_sum,mass,mul_one])))

local instance (priority := 2000) physicalPolicyMixtureFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq

/-- A clock error at a reached rank on a good leaf of the original
service policy, without conditioning on an individual discrete history. -/
noncomputable def physicalEndpointException {C : Type*} [DecidableEq C] {n : ℕ}
    (M : Model (Fin n) C) (b : Edges (Fin n)) (order : List (C × Fin n))
    (u k : ℕ) (ψ : ℕ → ℝ) (a m U e : ℝ) : Set (Fin n → ℝ) :=
    let p := graphCalendarPolicy M b n u (Function.Embedding.refl _) (initial order ∅)
    let hit (l : p.Leaf) := univ.filter (fun i : Fin (p.branch l).1 => i.val<k)
    let good (l : p.Leaf) := k≤(p.branch l).1 ∧ (∀ i : Fin (p.branch l).1,m≤ψ i.val) ∧
      (∀ i,|((p.branch l).2.queues i:ℝ)-ψ i.val|≤a) ∧ (∑ i∈hit l,((ψ i.val)⁻¹)^2)≤U
    let time (d : Fin n → ℝ) := ((bundles (withDelay M d) ∅ ∅ b k (initial order ∅)).map
      (fun q => q.source.time)).getLastD 0
    {d | ∃ l,good l ∧ d∈(p.branch l).2.occurs ∧
      e+2*a*U≤|time d-(∑ i∈hit l,(ψ i.val)⁻¹)|}

/-- Endpoint deviation on all good leaves simultaneously, under the
unconditioned original graph clocks at fixed edges and seeds. Short or
nonadmissible queue profiles are explicitly excluded from the event. -/
theorem physical_policy_endpoint {C : Type*} [DecidableEq C] {n : ℕ} (M : Model (Fin n) C)
    (g : Geometry M) (b : Edges (Fin n)) (order : List (C × Fin n))
    (seeded : ∀ a∈order,M.component a.2=some a.1) (nod : M.deadline=none)
    (u k : ℕ) (ψ : ℕ → ℝ) {a m U e : ℝ} (mp : 0<m) (vp : 0<U) (ep : 0<e)
    (slack : 2*a≤m) (an : 0≤a) :
    (clockProduct n).real (physicalEndpointException M b order u k ψ a m U e) ≤ 2*exp (-min (e^2/(8*(4*U))) (e/(4*(2/m)))) := by
  unfold physicalEndpointException
  dsimp only
  apply calendar_good_leaf_cost _ _ _ (by positivity)
  intro l good
  obtain ⟨depth,lower,err,budget⟩ := good
  have bound := physical_conditional_endpoint M g b order seeded nod _ (physical_policy_fits M b order u l)
    k (fun i => ψ i.val) mp vp ep lower err slack an budget
  simpa only [←trace_cut_fuel _ _ _ _ _ _ _ depth] using bound

end GTAll.Service
