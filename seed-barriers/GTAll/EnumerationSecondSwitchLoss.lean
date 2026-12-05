import GTAll.EnumerationProtectedDoubleExclusion
import GTAll.EnumerationSwitchPriceEvents
import GTAll.EnumerationLockedPartnerPrices
import GTAll.EnumerationLockedRepairParallel
namespace GTAll.Enumeration
open Finset GTAll.Pairing MeasureTheory
open scoped Classical

/-- Absolute cost of damage on the original first-edge fibre at the second
switch of a canonical double. The certain first parallel is the very target
being created and is absent from the earlier canonical history. -/
theorem original_second_double_switch_loss {E V : Type*} [Fintype E] [LinearOrder E] [LinearOrder V]
    [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)] [DiscreteMeasurableSpace (Perfect E)]
    (owner : E → V) {Δ : ℕ} (one : 1≤Δ) (cap : ∀ x,(ports owner x).card≤Δ) (sparse : 2560*Δ^2≤Fintype.card E)
    {a x b y : E} (canon : .inr ((a,x),(b,y))∈canonicalWitnesses owner)
    (T : Finset (DefectIndex E)) (prior : T⊆canonicalWitnesses owner) (outside : .inr ((a,x),(b,y))∉T) :
    let G := avoids (defect owner) T
    let P := (PMF.uniformOfFintype (Perfect E)).toMeasure
    P.real {f : Perfect E | f.val a=b ∧ f∈G ∧ force x y f∉G}≤
      (72*(Δ:ℝ)^2/(Fintype.card E:ℝ)^2)*P.real G := by
  intro G P
  have data := (mem_filter.mp canon).2.1
  obtain ⟨ax,by',ox,oy,cross⟩ := data
  have crossXY : owner x≠owner y := fun eq => cross (ox.trans (eq.trans oy.symm))
  have xy : x≠y := fun eq => crossXY (congrArg owner eq)
  have xb : x≠b := fun eq => cross (ox.trans (congrArg owner eq))
  have ya : y≠a := fun eq => cross (((congrArg owner eq).symm).trans oy.symm)
  let lock := some s(a,b)
  have exclude : ∀ i∈T,∀ z∈constraints i,s(z.1,z.2)=s(x,y) → ∀ w∈constraints i,some s(w.1,w.2)≠lock := by
    rintro i hi z hz zxy w hw eq
    exact two_locked_edges_absent_from_earlier_witness owner canon T prior outside i hi ⟨⟨w,hw,Option.some.inj eq⟩,z,hz,zxy⟩
  let A := {f : Perfect E | f.val a=b}
  let pool := ports owner x ∪ ports owner y
  let U := (A∩{f | f.val x≠y ∧ owner (f.val x)=owner (f.val y)})∩G
  let W := (A∩{f | f.val x∈pool})∩G
  let R := (A∩{f | f.val x≠y ∧ ∃ i j,f.val i=j ∧ owner i=owner (f.val x) ∧ owner j=owner (f.val y) ∧
      s(i,j)≠s(x,f.val x) ∧ s(i,j)≠s(y,f.val y) ∧ s(i,j)≠s(a,b)})∩G
  let C := (A∩{f | ∃ i j,f.val i=j ∧ owner i=owner x ∧ owner j=owner y ∧ s(i,j)≠s(a,b)})∩G
  let D := {f : Perfect E | f.val a=b ∧ f∈G ∧ force x y f∉G}
  have incl : D⊆U∪(W∪(R∪C)) := by
    rintro f ⟨first,clean,hurt⟩
    obtain ⟨fresh,damage⟩ := original_nonloop_switch_damage owner xy crossXY f T lock exclude clean hurt
    rcases original_nonloop_damage_price_events owner xy f lock fresh damage with u | w | ⟨newPair,i,j,m,oi,oj,l,h⟩ | ⟨i,j,m,oi,oj,off⟩
    · exact Or.inl ⟨⟨first,u⟩,clean⟩
    · exact Or.inr (Or.inl ⟨⟨first,w⟩,clean⟩)
    · by_cases protectedEdge : s(i,j)=s(a,b)
      · have small : f.val x∈pool := by
          rcases Sym2.eq_iff.mp protectedEdge with ⟨v,_⟩ | ⟨v,_⟩
          · apply mem_union_left
            simpa only [ports,mem_filter,mem_univ,true_and] using oi.symm.trans ((congrArg owner v).trans ox)
          · apply mem_union_right
            simpa only [ports,mem_filter,mem_univ,true_and] using oi.symm.trans ((congrArg owner v).trans oy)
        exact Or.inr (Or.inl ⟨⟨first,small⟩,clean⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨⟨first,newPair,i,j,m,oi,oj,l,h,protectedEdge⟩,clean⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨⟨first,i,j,m,oi,oj,fun eq => off (congrArg some eq)⟩,clean⟩))
  have u := original_locked_partner_collision owner one cap sparse T xy ax.symm xb ya by'.symm
  have w := original_locked_partner_pool_price owner one cap sparse T a b x ax.symm xb pool
  have r := original_locked_parallel_to_repair_price owner one cap sparse T xy ax.symm xb ya by'.symm
  have c := original_other_parallel_with_lock_price owner one cap sparse T x y a b
  have poolSize : (pool.card:ℝ)≤2*(Δ:ℝ) := by
    exact_mod_cast (show pool.card≤2*Δ by have h := card_union_le (ports owner x) (ports owner y); dsimp only [pool]; have := cap x; have := cap y; omega)
  have sq : (Δ:ℝ)≤(Δ:ℝ)^2 := by
    have h : 1≤(Δ:ℝ) := by exact_mod_cast one
    nlinarith only [mul_nonneg (Nat.cast_nonneg Δ) (sub_nonneg.mpr h)]
  have dist : P.real D≤P.real U+(P.real W+(P.real R+P.real C)) :=
    (measureReal_mono incl).trans ((measureReal_union_le U _).trans
      (add_le_add_left ((measureReal_union_le W _).trans (add_le_add_left (measureReal_union_le R C) _)) _))
  apply dist.trans ((add_le_add u (add_le_add w (add_le_add r c))).trans ?_)
  simp only [←add_mul,←add_div]
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith only [sq,poolSize]
end GTAll.Enumeration
