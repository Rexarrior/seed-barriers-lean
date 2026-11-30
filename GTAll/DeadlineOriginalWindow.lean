import GTAll.DeadlineJointTiming
import GTAll.DeadlineLastEndpoint

namespace GTAll.Service
open Finset MeasureTheory Set GTAll.Revealment GTAll.Clocks Real
open Classical
local instance (priority := 2000) actualWindowFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq

/-- Discrete admission for the physical window. The leaf identifies the actual
winner sequence. The last mass includes the traversal caused by the upper service.
The two nominal sums and their margins use the very same leaf. -/
noncomputable def windowAdmitted {C : Type*} [DecidableEq C] {n : ℕ}
    (M : Model (Fin n) C) (b : Edges (Fin n)) (order : List (C × Fin n))
    (f l u cap : ℕ) (τ : ℝ) (ψ : ℕ → ℝ) (a m U e : ℝ) (d : Fin n → ℝ) : Prop :=
  let s := initial order ∅
  let B := withDelay M d
  let qs := bundles B ∅ ∅ b f s
  let p := graphCalendarPolicy M b n u (Function.Embedding.refl _) s
  (∀ v∈M.slow,0≤d v) ∧ u≤qs.length ∧ ((qs.take u).foldl (appendBundle B) s).history.length≤cap ∧
    ∃ z : p.Leaf, let h := (p.branch z).1
      let pref (k : ℕ) := univ.filter (fun i : Fin h => i.val<k)
      let T (k : ℕ) := ∑ i∈pref k,(ψ i.val)⁻¹
      let V (k : ℕ) := ∑ i∈pref k,((ψ i.val)⁻¹)^2
      d∈(p.branch z).2.occurs ∧ u≤h ∧ (∀ i : Fin h,m≤ψ i.val) ∧
        (∀ i,|((p.branch z).2.queues i:ℝ)-ψ i.val|≤a) ∧ V l≤U ∧ V u≤U ∧
        T l+(e+2*a*U)≤τ ∧ τ≤T u-(e+2*a*U)

/-- Transfer of both endpoint tail events to the original stopped observer,
including the strict upper rank and the terminal ordinary mass. -/
theorem admitted_physical_window {C : Type*} [DecidableEq C] {n : ℕ}
    (M : Model (Fin n) C) (nod : M.deadline=none) (b : Edges (Fin n)) (order : List (C × Fin n))
    (f l u K cap : ℕ) (lu : l≤u) (up : 0<u) (uK : u<K) (τ : ℝ) (ψ : ℕ → ℝ)
    (a m U e : ℝ) (d : Fin n → ℝ) (good : windowAdmitted M b order f l u cap τ ψ a m U e d)
    (low : d∉physicalEndpointException M b order u l ψ a m U e)
    (high : d∉physicalEndpointException M b order u u ψ a m U e) :
    let B := withDelay M d
    let st := (bundles (through B τ) ∅ ∅ b f (initial order ∅)).foldl (appendBundle B) (initial order ∅)
    l≤st.services ∧ st.services<u ∧ u<K ∧ st.history.length≤cap := by
  let s := initial order (∅ : Finset C)
  let B := withDelay M d
  let qs := bundles B ∅ ∅ b f s
  let p := graphCalendarPolicy M b n u (Function.Embedding.refl _) s
  obtain ⟨del,reached,mass,z,occurs,depth,floor,err,varL,varU,left,right⟩ := good
  let pref (k : ℕ) := univ.filter (fun i : Fin (p.branch z).1 => i.val<k)
  let T (k : ℕ) := ∑ i∈pref k,(ψ i.val)⁻¹
  let ts (k : ℕ) := ((qs.take k).map (fun q => q.source.time)).getLastD 0
  have uf := reached.trans (bundles_length B ∅ ∅ b f s)
  have estimate (k : ℕ) (ku : k≤u) (budget : ∑ i∈pref k,((ψ i.val)⁻¹)^2≤U)
      (outside : d∉physicalEndpointException M b order u k ψ a m U e) : |ts k-T k|<e+2*a*U := by
    apply lt_of_not_ge
    intro large
    apply outside
    refine ⟨z,⟨ku.trans depth,floor,err,budget⟩,occurs,?_⟩
    simpa only [ts,qs,s,B,T,pref,←trace_cut_fuel B ∅ ∅ b s f k (ku.trans uf)] using large
  have lowTime := (abs_lt.mp (estimate l lu varL low)).2
  have highTime := (abs_lt.mp (estimate u le_rfl varU high)).1
  change T l+(e+2*a*U)≤τ at left
  change τ≤T u-(e+2*a*U) at right
  exact physical_deadline_last_times B nod b del f s rfl τ l u K cap lu up uK reached
    (show ts l≤τ by linarith) (show τ<ts u by linarith) mass

end GTAll.Service
