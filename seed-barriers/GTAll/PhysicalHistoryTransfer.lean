import GTAll.ObservedHorizon

namespace GTAll.Enumeration
open MeasureTheory ProbabilityTheory Finset GTAll.Clocks GTAll.ClockQueue
open scoped Classical
set_option autoImplicit false

/-- An event of the original physical exposure through h, including its unit waiting
    array, compared under direct conditioning on simplicity on the same clock space.
    The estimate is uniform in every assignment of thresholds and seeds. -/
theorem physical_history_transfer {k : ℕ} [Nonempty (Fin (endCount k))] {V : Type*} [Fintype V] [DecidableEq V]
    (owner : Fin (endCount k) → V) (R : V → ℕ) (seed : Finset V)
    [MeasurableSpace (Perfect (Fin (endCount k)))] [DiscreteMeasurableSpace (Perfect (Fin (endCount k)))]
    (D m n : ℕ) {d h : ℝ} (d1 : 1≤d) (np : 0<n) (mass : (endCount k:ℝ)=n*d)
    (degree : ∀ v,(ownerRow owner v).card≤D) (cap : (D:ℝ)≤2*d)
    (simple : (univ.filter (fun f : Perfect (Fin (endCount k)) => SimpleEnds owner f.val)).Nonempty)
    (small : 4*m≤endCount k) (mp : 0<m) (capTime : 4*(endCount k:ℝ)*h≤(m:ℝ)) :
    ∃ I : (Fin (endCount k) → ℝ) → (Fin k → ℝ),
      MeasurePreserving I (clockProduct (endCount k)) (clockProduct k) ∧
      ∀ (event : (Fin k → ℝ) → List (Fin (endCount k) × Fin (endCount k)) → Prop)
        (_meas : ∀ l,MeasurableSet {z | event z l}),
        let P := clockProduct (endCount k)
        let physical := fun w => allPairs owner R seed k w
        let A := {w | event (I w) ((physical w).takeWhile (fun e => decide (w e.2≤h)))}
        let S := {w | SimpleEnds owner (pairMate (physical w))}
        |P.real (A ∩ S)/P.real S-P.real A|≤24*(m:ℝ)*d/n+Real.exp (-(2*(Real.exp (-(1/2:ℝ))-1/2)^2)*m) := by
  classical
  let E := Fin (endCount k)
  let P := clockProduct (endCount k)
  let W := clockProduct k
  let H := univ.filter (fun f : Perfect E => SimpleEnds owner f.val)
  haveI : Nonempty (Perfect E) := ⟨Classical.choose simple⟩
  let U := (PMF.uniformOfFintype (Perfect E)).toMeasure
  obtain ⟨T,law,tr⟩ := raw_observed_horizon owner R seed
  let I := Prod.fst ∘ T
  have project : MeasurePreserving (Prod.fst : (Fin k → ℝ) × Perfect E → _) (W.prod U) W := ⟨measurable_fst,by simp⟩
  refine ⟨I,project.comp law,?_⟩
  intro event sections
  let rank := fun z : Fin k → ℝ => served (innovationGap z) k 0 h
  have mr (j : ℕ) : Measurable (fun w : Fin k → ℝ => innovationGap w j) := by
    by_cases b : j<k <;> simp only [innovationGap,b,dif_pos,dif_neg,not_false_eq_true]
    · exact (measurable_pi_apply _).div_const _
    · exact measurable_const
  have served_meas (t j : ℕ) : Measurable (fun w : (Fin k → ℝ) × ℝ => served (innovationGap w.1) t j w.2) := by
    induction t generalizing j with
    | zero => exact measurable_const
    | succ t ih =>
      let g := fun w : (Fin k → ℝ) × ℝ => innovationGap w.1 j
      have mg : Measurable g := (mr j).comp measurable_fst
      exact Measurable.ite (measurableSet_le mg measurable_snd)
        (measurable_const.add ((ih (j+1)).comp (measurable_fst.prodMk (measurable_snd.sub mg)))) measurable_const
  have rm : Measurable rank := (served_meas k 0).comp (measurable_id.prodMk measurable_const)
  have meas (t : ℕ) : MeasurableSet {z : (Fin k → ℝ) × Perfect E | event z.1
      ((reveal (physicalRule owner R seed) z.2 t [] univ).reverse.take (rank z.1))} := by
    let l := fun f : Perfect E => (reveal (physicalRule owner R seed) f t [] univ).reverse
    let cell := fun f : Perfect E => fun j : ℕ => ({g | rank g=j} ∩ {g | event g ((l f).take j)}) ×ˢ ({f}:Set (Perfect E))
    have cut : {z : (Fin k → ℝ) × Perfect E | event z.1 ((l z.2).take (rank z.1))}=⋃ f,⋃ j,cell f j := by
      ext z
      constructor
      · intro a; exact Set.mem_iUnion.mpr ⟨z.2,Set.mem_iUnion.mpr ⟨rank z.1,⟨⟨rfl,a⟩,rfl⟩⟩⟩
      · intro hz
        obtain ⟨f,hf⟩ := Set.mem_iUnion.mp hz
        obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hf
        obtain ⟨⟨r,hit⟩,eq⟩ := hj
        change z.2=f at eq
        change rank z.1=j at r
        change event z.1 ((l z.2).take (rank z.1))
        simpa only [eq,r] using (show event z.1 ((l f).take j) from hit)
    rw [show {z : (Fin k → ℝ) × Perfect E | event z.1 ((reveal (physicalRule owner R seed) z.2 t [] univ).reverse.take (rank z.1))}= _ from cut]
    exact MeasurableSet.iUnion (fun f => MeasurableSet.iUnion (fun j =>
      ((rm (measurableSet_singleton j)).inter (sections ((l f).take j))).prod (measurableSet_singleton f)))
  let B := {z : (Fin k → ℝ) × Perfect E | event z.1 ((reveal (physicalRule owner R seed) z.2 k [] univ).reverse.take (rank z.1))}
  let S := {w | SimpleEnds owner (pairMate (allPairs owner R seed k w))}
  let A := {w | event (I w) ((allPairs owner R seed k w).takeWhile (fun e => decide (w e.2≤h)))}
  have a : A =ᵐ[P] T ⁻¹' B := by
    filter_upwards [tr] with w hw
    apply propext
    change event (T w).1 _ ↔ event (T w).1 ((reveal _ (T w).2 k [] univ).reverse.take (served _ k 0 h))
    rw [hw.2 h]
  have s : S =ᵐ[P] T ⁻¹' (Set.univ ×ˢ (H:Set (Perfect E))) := by
    filter_upwards [tr] with w hw
    apply propext
    change w∈S ↔ T w∈Set.univ ×ˢ (H : Set (Perfect E))
    simp only [S,Set.mem_setOf_eq,Set.mem_preimage,Set.mem_prod,Set.mem_univ,true_and,Finset.mem_coe,H,mem_filter,mem_univ]
    rw [hw.1]
  change |P.real (A ∩ S)/P.real S-P.real A|≤_
  rw [measureReal_congr (a.inter s),measureReal_congr s,measureReal_congr a,←Set.preimage_inter,
    product_conditioning P W T law H simple B (meas k),law.measureReal_preimage (meas k).nullMeasurableSet]
  have mt : m≤k := by rw [endCount_eq] at small; omega
  let first := fun z : Fin k → ℝ => fun i : Fin m => z (Fin.castLE mt i)
  have hazard (w : Fin k → ℝ) (i : Fin m) :
      innovationGap w i.val=first w i/((Fintype.card E:ℝ)-1-2*(i.val:ℝ)) := by
    simp [innovationGap,first,show i.val<k from lt_of_lt_of_le i.isLt mt,E]
    rfl
  have law0 := early_history_transfer owner D m n k d1 np (by simpa [E] using mass) degree cap simple W
    (fun _ => physicalRule owner R seed) (fun _ l S hs => reserve_valid owner R seed _ S hs)
    (by simpa [E] using small) mp mt (by simpa [E] using capTime) first (innovations_prefix mt) innovationGap hazard
  exact law0.2.2 event ((measurableSet_le (rm.comp measurable_fst) measurable_const).inter (meas m))
end GTAll.Enumeration
