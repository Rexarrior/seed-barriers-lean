import GTAll.MatchingAtomBound

namespace GTAll.Enumeration
open Finset
open scoped Classical
set_option autoImplicit false
variable {E V : Type*} [Fintype E] [DecidableEq E]

noncomputable def ports (owner : E → V) (x : E) : Finset E := univ.filter (fun y => owner y=owner x)
noncomputable def portPairs (owner : E → V) : Finset (E × E) :=
  univ.biUnion (fun x => ({x}:Finset E) ×ˢ ports owner x)
noncomputable def atPort (owner : E → V) (x : E) : Finset (E × E) :=
  (({x}:Finset E) ×ˢ ports owner x) ∪ (ports owner x ×ˢ ({x}:Finset E))
noncomputable def atTwins (owner : E → V) (x : E) :=
  (atPort owner x ×ˢ portPairs owner) ∪ (portPairs owner ×ˢ atPort owner x)

theorem pair_iff (owner : E → V) (a b : E) :
    (a,b)∈portPairs owner ↔ owner a=owner b := by simp [portPairs,ports,eq_comm]

theorem at_iff (owner : E → V) (a b x : E) :
    (a,b)∈atPort owner x ↔ owner a=owner b ∧ (a=x ∨ b=x) := by
  simp only [atPort,mem_union,mem_product,mem_singleton,ports,mem_filter,mem_univ,true_and]
  constructor
  · rintro (⟨rfl,h⟩|⟨h,rfl⟩)
    · exact ⟨h.symm,Or.inl rfl⟩
    · exact ⟨h,Or.inr rfl⟩
  · rintro ⟨h,rfl|rfl⟩
    · exact Or.inl ⟨rfl,h.symm⟩
    · exact Or.inr ⟨h,rfl⟩

theorem pool_sizes (owner : E → V) {Δ : ℕ} (cap : ∀ x,(ports owner x).card≤Δ) :
    (portPairs owner).card≤Fintype.card E*Δ ∧
    ∀ x,(atPort owner x).card≤2*Δ ∧ (atTwins owner x).card≤4*Fintype.card E*Δ^2 := by
  have a : (portPairs owner).card≤Fintype.card E*Δ := by
    apply card_biUnion_le.trans
    simpa using sum_le_sum (s:=univ) (fun x (_ : x∈univ) => cap x)
  refine ⟨a,?_⟩
  intro x
  have b : (atPort owner x).card≤2*Δ := by
    apply (card_union_le _ _).trans
    simp only [card_product,card_singleton,one_mul,mul_one]; have bound := cap x; omega
  refine ⟨b,(card_union_le _ _).trans ?_⟩
  simp only [card_product]
  convert add_le_add (Nat.mul_le_mul b a) (Nat.mul_le_mul a b) using 1; ring

omit [DecidableEq E] in
theorem cost_nonneg (owner : E → V) (j : DefectIndex E) : 0≤defectCost owner j := by
  rcases j with j|j <;> simp [defectCost] <;> split_ifs <;> positivity

omit [DecidableEq E] in
/-- Any collection of valid obstruction descriptors contained in these
    two pools has total weight at most the weighted cardinalities. -/
theorem cost_by_pools (owner : E → V) (S : Finset (DefectIndex E)) (A : Finset (E × E))
    (B : Finset ((E × E) × (E × E)))
    (cover : ∀ i∈S,admissible owner i → i∈A.disjSum B) :
    (∑ i∈S,defectCost owner i)≤A.card*(2/(Fintype.card E:ℝ))+B.card*(4/(Fintype.card E:ℝ)^2) := by
  classical
  let good := S.filter (admissible owner)
  have restrict : (∑ i∈S,defectCost owner i)=∑ i∈good,defectCost owner i := by
    apply (sum_subset (filter_subset _ _) ?_).symm
    intro j h no
    have bad : ¬admissible owner j := fun b => no (mem_filter.mpr ⟨h,b⟩)
    simp [defectCost,bad]
  rw [restrict]
  apply (sum_le_sum_of_subset_of_nonneg (fun i hi => cover i (mem_filter.mp hi).1 (mem_filter.mp hi).2)
    (fun j _ _ => cost_nonneg owner j)).trans
  rw [Finset.sum_disj_sum]
  have l (z : E × E) : defectCost owner (.inl z)≤2/(Fintype.card E:ℝ) := by
    rcases z with ⟨x,y⟩; unfold defectCost; split_ifs <;> first | exact le_rfl | positivity
  have r (z : (E × E) × (E × E)) : defectCost owner (.inr z)≤4/(Fintype.card E:ℝ)^2 := by
    rcases z with ⟨⟨x,u⟩,⟨y,v⟩⟩; unfold defectCost; split_ifs <;> first | exact le_rfl | positivity
  simpa using add_le_add (sum_le_sum (s:=A) (fun j _ => l j)) (sum_le_sum (s:=B) (fun j _ => r j))

theorem total_cost (owner : E → V) {Δ : ℕ} (cap : ∀ x,(ports owner x).card≤Δ) (Np : 0<Fintype.card E) :
    (∑ j,defectCost owner j)≤2*Δ+4*(Δ:ℝ)^2 := by
  let A := portPairs owner
  have bound := cost_by_pools owner univ A (A ×ˢ A) (by
    rintro (⟨x,y⟩|⟨⟨x,u⟩,⟨y,v⟩⟩) _ h
    · simpa [A,pair_iff] using h.2
    · simpa [A,pair_iff] using (show owner x=owner u ∧ owner y=owner v from ⟨h.2.2.1,h.2.2.2.1⟩))
  have pool := (pool_sizes owner cap).1
  have sq := Nat.mul_le_mul pool pool
  have lift : (A.card:ℝ)≤(Fintype.card E:ℝ)*Δ := by exact_mod_cast pool
  have lift₂ : ((A ×ˢ A).card:ℝ)≤((Fintype.card E:ℝ)*Δ)^2 := by rw [card_product]; exact_mod_cast Nat.mul_le_mul pool pool |>.trans_eq (pow_two _).symm
  have pos : (0:ℝ)<Fintype.card E := by exact_mod_cast Np
  apply bound.trans
  convert add_le_add (mul_le_mul_of_nonneg_right lift (by positivity : 0≤2/(Fintype.card E:ℝ)))
    (mul_le_mul_of_nonneg_right lift₂ (by positivity : 0≤4/(Fintype.card E:ℝ)^2)) using 1; field_simp; ring

end GTAll.Enumeration
