import GTAll.NeighbourCost

namespace GTAll.Enumeration
open Finset MeasureTheory GTAll.Pairing GTAll.Clocks GTAll.ClockQueue
open scoped Classical
set_option autoImplicit false

/-- A direct counting lower bound, independent of degree-sequence enumeration
    asymptotics. Constants account for all orientations of each bad pair. -/
theorem uniform_simple_lower {E V : Type*} [Fintype E] [DecidableEq E] [Nonempty (Perfect E)]
    [MeasurableSpace (Perfect E)] [DiscreteMeasurableSpace (Perfect E)] (owner : E → V)
    {Δ : ℕ} (positive : 1≤Δ) (cap : ∀ x,(ports owner x).card≤Δ) (sparse : 320*Δ^2≤Fintype.card E) :
    Real.exp (-24*(Δ:ℝ)^2)≤(PMF.uniformOfFintype (Perfect E)).toMeasure.real {f | SimpleEnds owner f.val} := by
  classical
  have d : 1≤(Δ:ℝ) := by exact_mod_cast positive
  have dn : 1≤Δ^2 := Nat.one_le_pow 2 Δ positive
  have large : 6≤Fintype.card E := by omega
  have Np : 0<Fintype.card E := by omega
  have N : 6≤(Fintype.card E:ℝ) := by exact_mod_cast large
  have big : 320*(Δ:ℝ)^2≤Fintype.card E := by exact_mod_cast sparse
  have dd : (Δ:ℝ)≤(Δ:ℝ)^2 := by nlinarith only [mul_nonneg (by positivity : 0≤(Δ:ℝ)) (sub_nonneg.mpr d)]
  have small (i : DefectIndex E) : (∑ j∈nearDefects owner i,defectCost owner j)≤1/4 :=
    (local_cost owner cap Np i).trans ((div_le_iff₀ (by positivity : 0<(Fintype.card E:ℝ))).mpr (by linarith))
  have one (i : DefectIndex E) : defectCost owner i≤1/4 := by
    by_cases good : admissible owner i
    · rcases i with ⟨x,y⟩|⟨⟨x,u⟩,⟨y,v⟩⟩
      · simp only [defectCost,if_pos good]
        apply (div_le_iff₀ (by positivity)).mpr; linarith [(by exact_mod_cast dn : 1≤(Δ:ℝ)^2)]
      · simp only [defectCost,if_pos good]
        apply (div_le_iff₀ (by positivity)).mpr; nlinarith [sq_nonneg ((Fintype.card E:ℝ)-6)]
    · simp [defectCost,good]
  have avoid := avoidance_exponential (PMF.uniformOfFintype (Perfect E)).toMeasure (defect owner)
    (nearDefects owner) (defectCost owner) (cost_nonneg owner) one small
    (fun i T _ h => matching_atom_bound owner large i T h) univ
  have eq : avoids (defect owner) univ={f | SimpleEnds owner f.val} := by
    ext f; simpa [avoids] using defect_free_iff owner f
  rw [eq] at avoid
  exact (Real.exp_le_exp.mpr (by linarith only [dd,total_cost owner cap Np])).trans avoid

theorem physical_normalization (D : PairingInstance) (Np : 0<D.pairs) :
    let n := 2*D.pairs
    (Fintype.card (Perfect (Fin n)):ℝ)*((Nat.doubleFactorial n:ℝ)/n.factorial)=1 := by
  classical
  let n := 2*D.pairs
  haveI : Nonempty (Fin n) := ⟨⟨0,by dsimp [n]; omega⟩⟩
  let B := univ.filter (fun f : Fin n → Fin n => Mate univ f)
  let owner := D.owner
  let R := fun _ : Fin D.vertices => 1
  let S : Finset (Fin D.vertices) := ∅
  have union : (⋃ f∈B,{time : Fin n → ℝ | ∀ e∈allPairs owner R S D.pairs time,f e.1=e.2})=Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    obtain ⟨mate,ok,_⟩ := output_is_pairing owner R S D.pairs rfl t
    exact Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨mem_filter.mpr ⟨mem_univ _,mate⟩,ok⟩⟩
  have mass := matching_event_probability (reserveEnd owner R S) (addMark owner R S) (reserve_valid owner R S) D.pairs ∅ B rfl
    (fun f hf => (mem_filter.mp hf).2)
  change (clockProduct n).real (⋃ f∈B,{time : Fin n → ℝ | ∀ e∈allPairs owner R S D.pairs time,f e.1=e.2})=_ at mass
  rw [union,measureReal_univ_eq_one] at mass
  have count : Fintype.card (Perfect (Fin n))=B.card := by simp [Perfect,B,Fintype.card_subtype]
  change (Fintype.card (Perfect (Fin n)):ℝ)*_=1
  rw [count]; exact mass.symm

theorem direct_physical_lower (D : PairingInstance) (mx : 1≤D.maximum) (sp : 320*D.maximum^2≤2*D.pairs) :
    Real.exp (-24*(D.maximum:ℝ)^2)≤D.simpleMass := by
  classical
  let E := Fin (2*D.pairs)
  have d2 : 1≤D.maximum^2 := Nat.one_le_pow 2 _ mx
  have k : 0<D.pairs := by omega
  haveI : Nonempty E := ⟨⟨0,by omega⟩⟩
  haveI : Nonempty (Perfect E) :=
    ⟨⟨_,(output_is_pairing D.owner (fun _ => 1) ∅ D.pairs rfl (fun _ => 1)).1⟩⟩
  letI : MeasurableSpace (Perfect E) := ⊤
  haveI : DiscreteMeasurableSpace (Perfect E) := ⟨fun _ => trivial⟩
  have bound := uniform_simple_lower D.owner mx (fun x => by
    change (ports D.owner x).card≤univ.sup D.degree
    apply le_trans _ (le_sup (mem_univ (D.owner x)))
    simp [ports,PairingInstance.degree,GTAll.GraphPorts.Port,Fintype.card_subtype]
    apply Finset.card_le_card; intro t ht
    simpa only [mem_filter,mem_univ,true_and] using ht)
    (by simpa using sp)
  let A : Set (Perfect E) := {f | SimpleEnds D.owner f.val}
  have count : Fintype.card A=(simpleMates D.owner).card := by
    let bij : A ≃ ↥(simpleMates D.owner) := {
      toFun := fun t => ⟨t.val.val,mem_filter.mpr ⟨mem_univ _,t.val.property,t.property⟩⟩
      invFun := fun t => ⟨⟨t.val,(mem_filter.mp t.property).2.1⟩,(mem_filter.mp t.property).2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    exact (Fintype.card_congr bij).trans (Fintype.card_coe _)
  have norm := physical_normalization D k
  change (Fintype.card (Perfect E):ℝ)*_=1 at norm
  apply bound.trans_eq
  change (PMF.uniformOfFintype (Perfect E)).toMeasure.real A=D.simpleMass
  rw [measureReal_def,PMF.toMeasure_uniformOfFintype_apply A MeasurableSet.of_discrete,ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast,count,PairingInstance.simpleMass]
  apply (div_eq_iff (by positivity)).mpr
  linear_combination -((simpleMates D.owner).card:ℝ)*norm

end GTAll.Enumeration
