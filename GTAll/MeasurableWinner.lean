import GTAll.DelayTemplate

namespace GTAll.Service
open Finset MeasureTheory
variable {V C Ω : Type*} [Fintype V] [LinearOrder V] [DecidableEq C] [MeasurableSpace Ω]

noncomputable def offered (M : Model V C) (d : V → Ω → ℝ) (s : TimeState V C Ω) (b : Edges V) : Finset V :=
  univ.filter (fun u => (templateProposal M d s b u).isSome)

noncomputable def slotTime (M : Model V C) (d : V → Ω → ℝ) (s : TimeState V C Ω) (b : Edges V) (u : V) : Ω → ℝ :=
  (templateProposal M d s b u).getD (fun _ => 0)

omit [Fintype V] [DecidableEq C] in
theorem slotTime_measurable (M : Model V C) (d : V → Ω → ℝ) (s : TimeState V C Ω) (b : Edges V) (u : V)
    (dates : ∀ a∈s.hist,Measurable a.time) (delays : ∀ v,Measurable (d v)) : Measurable (slotTime M d s b u) := by
  cases h : templateProposal M d s b u with
  | none => simp [slotTime,h]
  | some f => simpa [slotTime,h] using proposal_measurable M d s b u dates delays h

omit [DecidableEq C] [MeasurableSpace Ω] in
theorem calendar_on_template (M : Model V C) (d : V → Ω → ℝ) (s : TimeState V C Ω) (b : Edges V) (ω : Ω) :
    calendar M.slow M.seed ∅ M.threshold (fun v => d v ω) b (s.evalAt ω).history =
      (offered M d s b).image (fun u => toLex (slotTime M d s b u ω,u)) := by
  ext w
  constructor
  · intro member
    obtain ⟨u,_,h⟩ := mem_biUnion.mp member
    rw [template_proposal] at h
    cases slot : templateProposal M d s b u with
    | none => simp [slot] at h
    | some f =>
      simp [slot] at h
      subst w
      exact mem_image.mpr ⟨u,by simp [offered,slot],by simp [slotTime,slot]⟩
  · intro member
    obtain ⟨u,hu,rfl⟩ := mem_image.mp member
    apply mem_biUnion.mpr
    refine ⟨u,mem_univ _,?_⟩
    rw [template_proposal]
    cases slot : templateProposal M d s b u with
    | none => simp [offered,slot] at hu
    | some f => simp [slotTime,slot]

private theorem first_some_iff {α : Type*} [LinearOrder α] (A : Finset α) (w : α) :
    first A=some w ↔ w∈A ∧ ∀ z∈A,w≤z := by
  by_cases ne : A.Nonempty
  · rw [first,dif_pos ne,Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨min'_mem _ _,fun z hz => min'_le _ z hz⟩
    · rintro ⟨hw,h⟩; exact le_antisymm (min'_le _ _ hw) (h _ (min'_mem _ _))
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne,first]

noncomputable def Selected (M : Model V C) (d : V → Ω → ℝ) (s : TimeState V C Ω)
    (b : Edges V) (τ : ℝ) (u : V) : Set Ω :=
  {ω | ∃ w,winner (through (withDelay M (fun v => d v ω)) τ) ∅ b (s.evalAt ω)=some w ∧ (ofLex w).2=u}

omit [DecidableEq C] [MeasurableSpace Ω] in
theorem selected_iff (M : Model V C) (d : V → Ω → ℝ) (s : TimeState V C Ω) (b : Edges V) (τ : ℝ) (u : V) (ω : Ω) :
    ω∈Selected M d s b τ u ↔
      s.hist.length≤M.massCap ∧ s.services<M.serviceCap ∧ u∈offered M d s b ∧ slotTime M d s b u ω≤τ ∧
      ∀ v∈offered M d s b,toLex (slotTime M d s b u ω,u)≤toLex (slotTime M d s b v ω,v) := by
  let Q := offered M d s b
  let w (v : V) := toLex (slotTime M d s b v ω,v)
  have wins (v : Slot V) : winner (through (withDelay M (fun z => d z ω)) τ) ∅ b (s.evalAt ω)=some v ↔
      s.hist.length≤M.massCap ∧ s.services<M.serviceCap ∧ v∈Q.image w ∧ (ofLex v).1≤τ ∧ ∀ z∈Q.image w,v≤z := by
    have len : (s.evalAt ω).history.length=s.hist.length := List.length_map _
    change (if (s.evalAt ω).history.length≤M.massCap ∧ s.services<M.serviceCap then
      (first (calendar M.slow M.seed ∅ M.threshold (fun z => d z ω) b (s.evalAt ω).history)).filter
        (fun z => decide ((ofLex z).1≤τ)) else none)=some v ↔ _
    rw [len,calendar_on_template]
    by_cases room : s.hist.length≤M.massCap ∧ s.services<M.serviceCap
    · rw [if_pos room,Option.filter_eq_some]
      change (first (Q.image w)=some v ∧ decide ((ofLex v).1≤τ)=true) ↔ _
      rw [first_some_iff,decide_eq_true_eq]
      change (v∈Q.image w ∧ ∀ z∈Q.image w,v≤z) ∧ (ofLex v).1≤τ ↔ _
      exact ⟨fun h => ⟨room.1,room.2,h.1.1,h.2,h.1.2⟩,fun h => ⟨⟨h.2.2.1,h.2.2.2.2⟩,h.2.2.2.1⟩⟩
    · rw [if_neg room]
      exact ⟨fun h => by contradiction,fun h => (room ⟨h.1,h.2.1⟩).elim⟩
  constructor
  · rintro ⟨v,take,eq⟩
    obtain ⟨cap,k,inside,due,least⟩ := (wins v).mp take
    obtain ⟨u',hu,rfl⟩ := mem_image.mp inside
    change u'=u at eq
    subst u'
    exact ⟨cap,k,hu,due,fun v hv => least _ (mem_image.mpr ⟨v,hv,rfl⟩)⟩
  · rintro ⟨cap,k,hu,due,least⟩
    refine ⟨w u,(wins _).mpr ⟨cap,k,mem_image.mpr ⟨u,hu,rfl⟩,due,?_⟩,rfl⟩
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    exact least v hv

omit [DecidableEq C] in
theorem measurable_selected (M : Model V C) (d : V → Ω → ℝ) (s : TimeState V C Ω) (b : Edges V) (τ : ℝ)
    (dates : ∀ a∈s.hist,Measurable a.time) (delays : ∀ v,Measurable (d v)) (u : V) :
    MeasurableSet (Selected M d s b τ u) := by
  let f := slotTime M d s b
  let Q := offered M d s b
  have mf (v) : Measurable (f v) := slotTime_measurable M d s b v dates delays
  by_cases ready : s.hist.length≤M.massCap ∧ s.services<M.serviceCap ∧ u∈Q
  · have eq : Selected M d s b τ u= {ω | f u ω≤τ} ∩ ⋂ v : {v // v∈Q},
        {ω | toLex (f u ω,u)≤toLex (f v ω,v.val)} := by
      ext ω
      simp [selected_iff,ready.1,ready.2.1,ready.2.2,f,Q]
    rw [eq]
    apply (measurableSet_le (mf u) measurable_const).inter
    apply MeasurableSet.iInter
    intro v
    by_cases order : u≤v.val
    · simpa [Prod.Lex.toLex_le_toLex',order] using (measurableSet_le (mf u) (mf v))
    · have char (ω) : toLex (f u ω,u)≤toLex (f v ω,v.val) ↔ f u ω<f v ω := by
        simp [Prod.Lex.toLex_le_toLex,order]
      exact (show {ω | toLex (f u ω,u)≤toLex (f v ω,v.val)}={ω | f u ω<f v ω} from Set.ext char) ▸
        measurableSet_lt (mf u) (mf v)
  · have no : Selected M d s b τ u=∅ := by
      apply Set.Subset.antisymm _ (Set.empty_subset _)
      intro ω h
      obtain ⟨a,b,c,_,_⟩ := (selected_iff _ _ _ _ _ _ _).mp h
      exact ready ⟨a,b,c⟩
    simp [no]

end GTAll.Service
