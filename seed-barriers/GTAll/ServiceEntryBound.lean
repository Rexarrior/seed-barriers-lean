import GTAll.ServiceComponentScore
import GTAll.CubeProbability

namespace GTAll.Service

open Finset GTAll.Revealment GTAll.Energy MeasureTheory
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

def enters (bs : List (Bundle V C)) (c : C) : Prop :=
  ∃ q ∈ bs,∃ v,(c,v) ∈ q.hits

omit [Fintype C] in
/-- First-entry probability for a fixed component by a variable edge.
    For a component disjoint from the seeds this is precisely its probability
    of being served in the capped process. -/
theorem component_entry_probability (M : Model V C) (g : Geometry M) (order : List (C × V))
    (uniq : (order.map Prod.snd).Nodup) (fixed : ∀ t ∈ order,M.component t.2=some t.1)
    (T : Deletion V C) (c : C) {p : ℝ} (hp : 0<p) (h1 : p<1) :
    (cube (fun _ : {i // i∈randomEdges M.slow} => p) (fun _ => ⟨hp,h1⟩)).real
      {b | enters (simulation M order T (liftFree (randomEdges M.slow) b)) c} ≤
      M.serviceCap*p*(members M c).card := by
  classical
  let Z := members M c
  let J := incident Z
  let D := delFast T c
  let U := sources M order D
  let a (_ : Edges V) (_ : V) : ℝ := 0
  have hm (x : Edges V) (u : V) (_ : u ∈ U x) (v : V) (hv : v ∈ Z) : s(u,v) ∈ J :=
    mem_filter.mpr ⟨mem_univ _,v,hv,Sym2.mem_mk_right _ _⟩
  have point (x : Edges V) :
      (if enters (simulation M order T x) c then 1 else 0 : ℝ) ≤
      contactMajorant (fun u v : V => s(u,v)) (U (exterior J x)) Z (a (exterior J x)) x := by
    by_cases h : enters (simulation M order T x) c
    · rw [if_pos h]
      obtain ⟨q,hq,v,hit⟩ := h
      obtain ⟨u,root,bit,_⟩ := exterior_contact_witness M g order uniq fixed T x q hq c v hit
      simpa [a,U,D,J,Z] using score_le_contactMajorant (fun u v : V => s(u,v))
        (fun _ => (0:ℝ)) (fun _ _ => le_rfl) u root x bit
    · rw [if_neg h]
      apply sum_nonneg
      intro u _
      apply sum_nonneg
      intro v _
      simp only [a,add_zero,one_mul,allPresent]
      split <;> norm_num
  have prob := (expect_mono (fun _ => p) (fun _ => ⟨hp,h1⟩) point).trans
    (le_of_eq (incident_contact_integral _ J U Z a hm hp h1))
  have limit : GTAll.Revealment.expect (fun _ : Sym2 V => p) (fun x =>
      (if enters (simulation M order T x) c then 1 else 0 : ℝ)) ≤ M.serviceCap*p*(members M c).card := by
    apply prob.trans
    have cost := expect_mono (fun _ : Sym2 V => p) (fun _ => ⟨hp,h1⟩)
      (f:=fun x => p*(Z.card:ℝ)*((U (exterior J x)).card + ∑ u ∈ U (exterior J x),a (exterior J x) u))
      (g:=fun _ => p*(Z.card:ℝ)*M.serviceCap) (fun x => by
        simp only [a,sum_const_zero,add_zero]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast (source_budget M order D (exterior J x)).1)
    apply cost.trans_eq
    have unit : (∑ w : Edges V,mass (fun _ => p) w)=1 := by
      simpa [GTAll.Revealment.expect] using expectation_one (fun _ : Sym2 V => p) (fun _ => ⟨hp,h1⟩)
    simp only [GTAll.Revealment.expect,←sum_mul,unit,one_mul,Z]
    ring
  let original := cube (fun _ : {i // i∈randomEdges M.slow} => p) (fun _ => ⟨hp,h1⟩)
  let ev := {b : Bits {i // i∈randomEdges M.slow} | enters (simulation M order T (liftFree (randomEdges M.slow) b)) c}
  have measured : original.real ev =
      GTAll.Revealment.expect (fun _ => p) (fun b => ev.indicator (fun _ => (1:ℝ)) b) := by
    rw [←cube_integral (fun _ => p) (fun _ => ⟨hp,h1⟩),integral_indicator (MeasurableSet.of_discrete),setIntegral_const]
    simp [original]
  change original.real ev ≤ _
  rw [measured,←restrict_edge_expect (randomEdges M.slow) hp h1]
  have same (x : Edges V) : simulation M order T (liftFree (randomEdges M.slow) (fun i => x i.1)) = simulation M order T x := by
    apply bundles_on_original_coordinates M g
    intro i hi
    by_cases hd : i∈incident (removed M T) <;> simp [GTAll.Energy.exterior,splice,liftFree,hd,hi]
  simpa only [ev,Set.indicator_apply,Set.mem_setOf_eq,same] using limit

end GTAll.Service
