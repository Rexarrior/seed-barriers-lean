import GTAll.EnumerationSwitchPriceEvents
import GTAll.EnumerationForcingLoss
namespace GTAll.Enumeration
open Finset GTAll.Pairing MeasureTheory
open scoped Classical

/-- The first cross-edge of a prescribed double under an arbitrary original
history. Its conditional probability has the exact leading factor 1/(L-1),
even when previous tests include other doubles between the same owners. -/
theorem original_first_nonloop_hazard {E V : Type*} [Fintype E] [DecidableEq E]
    [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)] [DiscreteMeasurableSpace (Perfect E)]
    (owner : E → V) {Δ : ℕ} (one : 1≤Δ) (cap : ∀ x,(ports owner x).card≤Δ) (sparse : 2560*Δ^2≤Fintype.card E)
    (T : Finset (DefectIndex E)) {x y : E} (cross : owner x≠owner y) :
    let L := (Fintype.card E:ℝ)
    let G := avoids (defect owner) T
    let P := (PMF.uniformOfFintype (Perfect E)).toMeasure
    (1-36*(Δ:ℝ)^2/L)/(L-1)*P.real G≤P.real ({f : Perfect E | f.val x=y}∩G) := by
  intro L G P
  have xy : x≠y := fun eq => cross (congrArg owner eq)
  let B := {f : Perfect E | f.val x=y}
  let A := {u : E // u≠x}
  letI : Nonempty A := ⟨⟨y,xy.symm⟩⟩
  let e := forceEquiv x y xy
  let pool := ports owner x ∪ ports owner y
  let U := {f : Perfect E | f.val x≠y ∧ owner (f.val x)=owner (f.val y)} ∩ G
  let W := {f : Perfect E | f.val x∈pool} ∩ G
  let R := {f : Perfect E | f.val x≠y ∧ ∃ i j,f.val i=j ∧ owner i=owner (f.val x) ∧ owner j=owner (f.val y) ∧
      s(i,j)≠s(x,f.val x) ∧ s(i,j)≠s(y,f.val y)} ∩ G
  let C := {f : Perfect E | ∃ i j,f.val i=j ∧ owner i=owner x ∧ owner j=owner y} ∩ G
  let D := {f : Perfect E | f∈G ∧ (e f).1.val∉G}
  have incl : D⊆U∪(W∪(R∪C)) := by
    rintro f ⟨old,broken⟩
    obtain ⟨fresh,h⟩ := original_nonloop_switch_damage owner xy cross f T none (by simp) old broken
    rcases original_nonloop_damage_price_events owner xy f none fresh h with a | w | r | ⟨i,j,m,oi,oj,_⟩
    · exact Or.inl ⟨a,old⟩
    · exact Or.inr (Or.inl ⟨w,old⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨r,old⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨⟨i,j,m,oi,oj⟩,old⟩))
  have u := partner_owner_collision_price owner one cap sparse T xy
  have w := original_partner_pool_price owner one cap sparse T x pool
  have r := original_parallel_to_repair_price owner one cap sparse T xy
  have c := original_old_parallel_price owner one cap sparse T x y
  have poolSize : (pool.card:ℝ)≤2*(Δ:ℝ) := by
    exact_mod_cast (show pool.card≤2*Δ by have h := card_union_le (ports owner x) (ports owner y); dsimp only [pool]; have := cap x; have := cap y; omega)
  have sq : (Δ:ℝ)≤(Δ:ℝ)^2 := by
    have h : 1≤(Δ:ℝ) := by exact_mod_cast one
    nlinarith only [mul_nonneg (Nat.cast_nonneg Δ) (sub_nonneg.mpr h)]
  have dist : P.real D≤P.real U+(P.real W+(P.real R+P.real C)) :=
    (measureReal_mono incl).trans ((measureReal_union_le U _).trans
      (add_le_add_left ((measureReal_union_le W _).trans (add_le_add_left (measureReal_union_le R C) _)) _))
  have price : P.real D≤(36*(Δ:ℝ)^2/L)*P.real G := by
    apply dist.trans ((add_le_add u (add_le_add w (add_le_add r c))).trans ?_)
    simp only [←add_mul,←add_div]
    apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith only [sq,poolSize]
  have bound := forcing_lower_after_damage B G e (36*(Δ:ℝ)^2/L) price
  have num : 1≤Fintype.card E := by have := Nat.one_le_pow 2 Δ one; omega
  have sz : (Fintype.card A:ℝ)=L-1 := by simp [A,Fintype.card_subtype_compl,Nat.cast_sub num,L]
  dsimp only [A] at sz
  simp only [←Nat.card_eq_fintype_card] at bound sz
  rw [sz] at bound
  exact bound
end GTAll.Enumeration
