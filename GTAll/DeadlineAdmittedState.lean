import GTAll.DeadlineOriginalWindow

namespace GTAll.Service
local instance (priority := 2000) admittedFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
open Finset GTAll.Clocks GTAll.Revealment

/-- The window admission and the two clock tests refer to the genuine full
state at τ when the observer uses the full original caps. -/
theorem admitted_original_state {C : Type*} [DecidableEq C] {n : ℕ}
    (M : Model (Fin n) C) (nod : M.deadline=none) (mc : M.massCap=n) (sc : M.serviceCap=n+1)
    (b : Edges (Fin n)) (order : List (C × Fin n)) (l u K cap : ℕ)
    (lu : l≤u) (up : 0<u) (uK : u<K) (τ : ℝ) (ψ : ℕ → ℝ)
    (a m U e : ℝ) (d : Fin n → ℝ) (ok : windowAdmitted M b order (n+1) l u cap τ ψ a m U e d)
    (left : d∉physicalEndpointException M b order u l ψ a m U e)
    (right : d∉physicalEndpointException M b order u u ψ a m U e) :
    let st := fullState (withDelay M d) order b τ
    l≤st.services ∧ st.services<u ∧ u<K ∧ st.history.length≤cap := by
  have caps : withCaps (withDelay M d) n (n+1)=withDelay M d := by
    cases M
    simp_all [withCaps,withDelay]
  have good := admitted_physical_window M nod b order (n+1) l u K cap lu up uK τ ψ a m U e d ok left right
  simpa only [fullState,Fintype.card_fin,caps] using good

end GTAll.Service
