import GTAll.CubicPrescribedFamily
import GTAll.CubicEndpointLimit

namespace GTAll.CubicPassage
open Filter GTAll.Clocks GTAll.Prescribed GTAll.GraphPorts GTAll.Endpoints MeasureTheory Finset
open scoped Topology
set_option autoImplicit false

/-- For the exact input in the manuscript, a realizing graph alone supplies
    an even port indexing and a nonempty labelled graph class with the same
    physical degrees. The positive mean supplies a nonempty array of clocks. -/
theorem graphical_physical_index {n : ℕ} [Nonempty (Fin n)] (deg : Fin n → ℕ) {d : ℝ} (dp : 0<d)
    (avg : mean (fun i => (deg i:ℝ))=d) (graph : ∃ G : SimpleGraph (Fin n),∀ v,Nat.card (G.neighborSet v)=deg v) :
    ∃ (k : ℕ) (idx : Fin (endCount k) ≃ (Σ i,Fin (deg i))),
      Nonempty (Fin (endCount k)) ∧ (endCount k:ℝ)=n*d ∧
      (∀ G : SimpleGraph (Fin n),(∀ i,Nat.card (G.neighborSet i)=Fintype.card (Port (fun e => (idx e).1) i)) ↔
        ∀ i,Nat.card (G.neighborSet i)=deg i) ∧ Nonempty (DegreeGraphs (fun e => (idx e).1)) := by
  obtain ⟨k,idx,size,matchG,non⟩ := original_port_index deg graph
  have np : 0<(n:ℝ) := by exact_mod_cast (Fintype.card_fin n ▸ Fintype.card_pos (α:=Fin n))
  have total : (endCount k:ℝ)=n*d := by
    unfold mean at avg; rw [Fintype.card_fin] at avg
    rw [size,Nat.cast_sum,←avg]; field_simp
  have e : 0<endCount k := by exact_mod_cast (show (0:ℝ)<endCount k from total.symm ▸ mul_pos np dp)
  exact ⟨k,idx,⟨⟨0,e⟩⟩,total,matchG,non⟩

theorem prescribed_delta_eventually {d : ℕ → ℝ} {β C : ℝ} (bp : 0<β) (b1 : β<1) (growth : Tendsto d atTop atTop)
    (deg : (n : ℕ) → Fin n → ℕ) (env : ∀ᶠ n : ℕ in atTop,∀ i,|(deg n i:ℝ)-d n|≤C*Real.sqrt (d n)) :
    Tendsto (fun n => cubicDelta (deg n) β) atTop (𝓝 0) := by
  apply cubic_delta_limit growth (A:=4) (c:=β/4) (by positivity)
  filter_upwards [growth.eventually (degree_band C),growth.eventually (eventually_ge_atTop (8:ℝ)),env,eventually_ge_atTop (1:ℕ)] with n bd dn env n1
  haveI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have pos : 0≤cubicDelta (deg n) β := by dsimp [cubicDelta]; positivity
  have lim := prescribed_delta_bound (deg n) bp b1 dn (fun i => (bd.2 _ (env i)).1) (fun i => (bd.2 _ (env i)).2)
  exact ⟨pos,by simpa only [neg_mul] using lim⟩
end GTAll.CubicPassage
