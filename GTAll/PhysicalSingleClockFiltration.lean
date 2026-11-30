import GTAll.PhysicalCensoredGapDrift
import Mathlib.Probability.Martingale.Basic
namespace GTAll.Clocks
open scoped NNReal
open Set MeasureTheory ProbabilityTheory Filter Topology
open Classical

/-- At age s a ring at x≤s has been observed with its exact time.
All x>s form a single atom: no future ringing time can be distinguished. -/
def survivingClockSpace (s : ℝ) : MeasurableSpace ℝ where
  MeasurableSet' A := MeasurableSet A ∧ ∀ x>s,∀ y>s,(x∈A ↔ y∈A)
  measurableSet_empty := ⟨MeasurableSet.empty,fun _ _ _ _ => Iff.rfl⟩
  measurableSet_compl _ h := ⟨h.1.compl,fun x hx y hy => (h.2 x hx y hy).not⟩
  measurableSet_iUnion f h := by
    refine ⟨MeasurableSet.iUnion (fun i => (h i).1),?_⟩
    intro x hx y hy
    simp only [mem_iUnion]
    exact exists_congr (fun i => (h i).2 x hx y hy)

def survivingClockFiltration : Filtration ℝ≥0 (inferInstance : MeasurableSpace ℝ) where
  seq s := survivingClockSpace s
  mono' := by
    intro s t st A h
    exact ⟨h.1,fun x hx y hy => h.2 x (lt_of_le_of_lt st hx) y (lt_of_le_of_lt st hy)⟩
  le' _ _ h := h.1

noncomputable def censoredValue (J L : ℝ → ℝ) (t : ℝ) (x : ℝ) :=
  if x≤t then J (max 0 x) else L t

theorem censoredValue_adapted (J L : ℝ → ℝ) (cj : Continuous J) :
    Adapted survivingClockFiltration (fun (t : ℝ≥0) x => censoredValue J L t x) := by
  intro t
  have raw : Measurable (censoredValue J L t) := by
    unfold censoredValue
    exact Measurable.ite measurableSet_Iic (cj.measurable.comp (measurable_const.max measurable_id)) measurable_const
  apply Measurable.stronglyMeasurable
  intro A hA
  refine ⟨raw hA,?_⟩
  intro x hx y hy
  simp only [mem_preimage,censoredValue,if_neg (not_le_of_gt hx),if_neg (not_le_of_gt hy)]

private theorem censoredValue_integrable (P : Measure ℝ) [IsFiniteMeasure P]
    (J L : ℝ → ℝ) (cj : Continuous J) (t : ℝ≥0) : Integrable (censoredValue J L t) P := by
  have interval := cj.continuousOn.integrableOn_Icc (μ:=P) (a:=(0:ℝ)) (b:=(t:ℝ))
  have core : IntegrableOn J (Ioc 0 (t:ℝ)) P := interval.mono_set Ioc_subset_Icc_self
  have eq : censoredValue J L t=(fun x => (Iic 0).indicator (fun _ => J 0) x+
      (Ioc 0 (t:ℝ)).indicator J x+(Ioi (t:ℝ)).indicator (fun _ => L t) x) := by
    funext x
    by_cases z : x≤0
    · simp [censoredValue,z,z.trans t.coe_nonneg,max_eq_left z,Set.indicator_apply,not_lt_of_ge z,not_lt_of_ge (z.trans t.coe_nonneg)]
    · have xp := lt_of_not_ge z
      by_cases late : x≤(t:ℝ) <;> simp [censoredValue,z,xp,late,max_eq_right xp.le,Set.indicator_apply,not_lt.mpr,lt_of_not_ge]
  rw [eq]
  exact (((integrable_const _).indicator measurableSet_Iic).add (integrable_indicator_iff measurableSet_Ioc |>.2 core)).add
    ((integrable_const _).indicator measurableSet_Ioi)

/-- From first-ring balance on every surviving atom, obtain the actual
conditional-expectation martingale in continuous time, for all its past events. -/
theorem censored_balance_martingale (P : Measure ℝ) [IsProbabilityMeasure P]
    (J L : ℝ → ℝ) (cj : Continuous J)
    (balance : ∀ (s t : ℝ≥0),s≤t →
      (∫ x in Ioc (s:ℝ) (t:ℝ),J x ∂P)+P.real (Ioi (t:ℝ))*L t=P.real (Ioi (s:ℝ))*L s) :
    Martingale (fun (t : ℝ≥0) x => censoredValue J L t x) survivingClockFiltration P := by
  have ad := censoredValue_adapted J L cj
  have int := censoredValue_integrable P J L cj
  refine ⟨ad,?_⟩
  intro s t st
  apply Filter.EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (survivingClockFiltration.le s) (int t) (fun _ _ _ => (int s).integrableOn) _ (ad s).aestronglyMeasurable
  intro E past _
  change MeasurableSet E ∧ (∀ x>(s:ℝ),∀ y>(s:ℝ),x∈E ↔ y∈E) at past
  let D (x : ℝ) := censoredValue J L t x-censoredValue J L s x
  suffices h : (∫ x in E,D x ∂P)=0 by
    dsimp only [D] at h
    rw [integral_sub (int t).integrableOn (int s).integrableOn] at h
    linarith only [h]
  let C := Ioc (s:ℝ) (t:ℝ)
  let F := fun x => J x-L s
  let K := fun _ : ℝ => L t-L s
  have repr : D=(fun x => C.indicator F x+(Ioi (t:ℝ)).indicator K x) := by
    funext x
    by_cases early : x≤(s:ℝ)
    · have ended : x≤(t:ℝ) := early.trans st
      simp [D,censoredValue,C,early,ended,not_lt_of_ge early,not_lt_of_ge ended,Set.indicator_apply]
    · have xs := lt_of_not_ge early
      have xp := s.coe_nonneg.trans xs.le
      by_cases ended : x≤(t:ℝ)
      · simp [D,censoredValue,C,early,xs,ended,not_lt_of_ge ended,Set.indicator_apply,max_eq_right xp,F]
      · simp [D,censoredValue,C,early,xs,ended,lt_of_not_ge ended,Set.indicator_apply,K]
  have zeroEarly (x : ℝ) (h : x≤(s:ℝ)) : D x=0 := by simp [D,censoredValue,h,h.trans (show (s:ℝ)≤t from st)]
  let z := (s:ℝ)+1
  have zs : (s:ℝ)<z := by dsimp [z]; linarith
  rw [←integral_indicator past.1]
  by_cases on : z∈E
  · have allD : E.indicator D=D := by
      funext x
      by_cases incl : x∈E
      · exact indicator_of_mem incl _
      · have before : x≤(s:ℝ) := le_of_not_gt (fun h => incl ((past.2 z zs x h).mp on))
        rw [indicator_of_not_mem incl,zeroEarly x before]
    rw [allD,repr]
    have hJ : IntegrableOn J C P := (cj.continuousOn.integrableOn_Icc (μ:=P)).mono_set Ioc_subset_Icc_self
    have hF : IntegrableOn F C P := hJ.sub (integrable_const _)
    have hK : Integrable K P := integrable_const _
    have union : C∪Ioi (t:ℝ)=Ioi (s:ℝ) := by
      ext x
      change ((s<x ∧ x≤(t:ℝ)) ∨ t<x) ↔ s<x
      constructor
      · rintro (h|h); exact h.1; exact lt_of_le_of_lt st h
      · intro hx; by_cases xt : x≤(t:ℝ); exact Or.inl ⟨hx,xt⟩; exact Or.inr (lt_of_not_ge xt)
    have separate : Disjoint C (Ioi (t:ℝ)) := Set.disjoint_left.mpr fun x h hc => (not_lt_of_ge h.2) hc
    have mass := measureReal_union (μ:=P) separate measurableSet_Ioi
    rw [union] at mass
    have hbal := balance s t st
    change (∫ x in C,J x ∂P)+P.real (Ioi (t:ℝ))*L t=P.real (Ioi (s:ℝ))*L s at hbal
    rw [integral_add ((integrable_indicator_iff measurableSet_Ioc).2 hF) (hK.indicator measurableSet_Ioi),
      integral_indicator measurableSet_Ioc,integral_indicator measurableSet_Ioi]
    dsimp only [F,K]
    rw [integral_sub hJ (integrable_const _),setIntegral_const,setIntegral_const]
    simp only [smul_eq_mul]
    nlinarith only [hbal,congrArg (fun a : ℝ => a*L s) mass]
  · have noD : E.indicator D=0 := by
      funext x
      by_cases incl : x∈E
      · have before : x≤(s:ℝ) := le_of_not_gt (fun h => on ((past.2 x h z zs).mp incl))
        rw [indicator_of_mem incl,zeroEarly x before]; rfl
      · rw [indicator_of_not_mem incl]; rfl
    simp [noD]
end GTAll.Clocks
