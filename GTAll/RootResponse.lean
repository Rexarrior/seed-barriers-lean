import GTAll.EntryCharge
import GTAll.ForcedEdgeLaw

namespace GTAll.Service
open Finset GTAll.Revealment GTAll.Energy
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

def rootActive (M : Model V C) (order : List (C × V)) (b : Edges V) (e : Sym2 V) (t : ℝ) (c : C) :=
  ¬crossesCaps M order (Function.update b e false) t ∧ DirectRoot M order b e t c

noncomputable def rootWeight (M : Model V C) (order : List (C × V)) (b : Edges V)
    (e : Sym2 V) (t p : ℝ) (c : C) :=
  if rootActive M order b e t c then
    ((members M c).card:ℝ)/survivalFactor p (members M c).card
      (M.slow∩labels (fullHistory M order (Function.update b e false) t)).card else 0

private theorem root_sum_sq (M : Model V C) (g : Geometry M) (order : List (C × V))
    (b : Edges V) (e : Sym2 V) (t p : ℝ) :
    (∑ c,rootWeight M order b e t p c)^2 = ∑ c,(rootWeight M order b e t p c)^2 := by
  by_cases h : ∃ c,rootActive M order b e t c
  · obtain ⟨c,hc⟩ := h
    have zero (d) (ne : d≠c) : rootWeight M order b e t p d=0 := by
      unfold rootWeight
      exact if_neg (fun hd => ne (direct_root_unique M g order b e t hd.2 hc.2))
    rw [sum_eq_single c (fun d _ ne => zero d ne) (by simp),
      sum_eq_single c (fun d _ ne => by simp [zero d ne]) (by simp)]
  · have zero (c : C) : rootWeight M order b e t p c=0 := if_neg (fun hc => h ⟨c,hc⟩)
    simp [zero]

omit [Fintype C] in
private theorem actual_enters (M : Model V C) (g : Geometry M) (order : List (C × V))
    (unique : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (complete : ∀ a∈order,∀ v,M.component v=some a.1 → (a.1,v)∈order)
    (scan : ∀ v,v∈M.scan) (b : Edges V) (e : Sym2 V) (t : ℝ) (deadline : M.deadline=some t)
    (c : C) (on : b e=true) (root : rootActive M order b e t c) :
    enters (bundles M ∅ ∅ b M.serviceCap (initial order ∅)) c := by
  obtain ⟨q,hq,w,hit,_⟩ := direct_root_actual M g order unique fixed complete scan b e t deadline root.1 root.2
  have eq : Function.update b e true=b := by simpa only [←on] using Function.update_eq_self e b
  exact ⟨q,eq ▸ hq,w,hit⟩

/-- The entire squared direct response in a fixed graph charges each actually
    entered component at most once and pays the square of its original size. -/
theorem physical_root_cost (M : Model V C) (g : Geometry M) (order : List (C × V))
    (unique : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (complete : ∀ a∈order,∀ v,M.component v=some a.1 → (a.1,v)∈order)
    (scan : ∀ v,v∈M.scan) (b : Edges V) (edges : Finset (Sym2 V)) (t : ℝ) (deadline : M.deadline=some t)
    {p A : ℝ} (hp : 0≤p) (h1 : p<1) (limit : ∀ c,(survivalFactor p (members M c).card (2*M.serviceCap))⁻¹ ≤ A) :
    let Q := bundles M ∅ ∅ b M.serviceCap (initial order ∅)
    (∑ e∈edges,if b e then (∑ c,rootWeight M order b e t p c)^2 else 0) ≤
      A^2 * ∑ c,if enters Q c then ((members M c).card:ℝ)^2 else 0 := by
  let Q := bundles M ∅ ∅ b M.serviceCap (initial order ∅)
  have rearrange e : (if b e then (∑ c,rootWeight M order b e t p c)^2 else 0) =
      ∑ c,if b e then (rootWeight M order b e t p c)^2 else 0 := by
    cases h : b e <;> simp [h,root_sum_sq M g]
  simp_rw [rearrange]
  rw [sum_comm,mul_sum]
  apply sum_le_sum; intro c _
  by_cases live : ∃ e∈edges,b e=true ∧ rootActive M order b e t c
  · obtain ⟨e,mem,on,active⟩ := live
    have paid : enters Q c := actual_enters M g order unique fixed complete scan b e t deadline c on active
    have only (i) (ne : i≠e) : (if b i then (rootWeight M order b i t p c)^2 else 0)=0 := by
      by_cases bi : b i=true
      · have no : ¬rootActive M order b i t c := fun hi => ne
          (direct_address_unique M g order unique fixed complete scan b t deadline c ⟨bi,hi⟩ ⟨on,active⟩)
        simp [bi,rootWeight,no]
      · simp [bi]
    rw [sum_eq_single e (fun i _ ne => only i ne) (fun h => False.elim (h mem)),if_pos on,if_pos paid]
    let rank := (M.slow∩labels (fullHistory M order (Function.update b e false) t)).card
    have small : rank<M.serviceCap := lt_of_not_ge (fun exhausted => active.1 (Or.inr exhausted))
    obtain ⟨nn,le⟩ := bounded_response_weight hp h1 (members M c).card rank M.serviceCap (by omega) (limit c)
    rw [rootWeight,if_pos active]
    simpa [rank,mul_pow] using pow_le_pow_left₀ nn le 2
  · have zero (e) (he : e∈edges) : (if b e then (rootWeight M order b e t p c)^2 else 0)=0 := by
      by_cases on : b e=true
      · simp [on,rootWeight,show ¬rootActive M order b e t c from fun h => live ⟨e,he,on,h⟩]
      · simp [on]
    rw [sum_eq_zero zero]
    exact mul_nonneg (sq_nonneg _) (by split <;> positivity)

end GTAll.Service
