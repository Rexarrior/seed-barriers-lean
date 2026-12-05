import GTAll.EnumerationLockedRepairFamily
namespace GTAll.Enumeration
open Finset GTAll.Pairing MeasureTheory
open scoped Classical
variable {E V : Type*} [Fintype E] [DecidableEq E]

omit [Fintype E] [DecidableEq E] in
private theorem off_protected_end {x a b v : E} (ax : x≠a) (bx : x≠b) : s(x,v)≠s(a,b) :=
  fun eq => (Sym2.eq_iff.mp eq).elim (fun h => ax h.1) (fun h => bx h.1)

/-- Partner-in-pool estimate with the simultaneous protected original
pair recorded. This covers a repair parallel to that pair as well as a
repair parallel to the newly forced edge. -/
theorem original_locked_partner_pool_price [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)] [DiscreteMeasurableSpace (Perfect E)]
    (owner : E → V) {Δ : ℕ} (one : 1≤Δ) (cap : ∀ x,(ports owner x).card≤Δ) (sparse : 2560*Δ^2≤Fintype.card E)
    (T : Finset (DefectIndex E)) (a b x : E) (xa : x≠a) (xb : x≠b) (pool : Finset E) :
    let P := (PMF.uniformOfFintype (Perfect E)).toMeasure
    P.real (({f : Perfect E | f.val a=b}∩{f | f.val x∈pool})∩avoids (defect owner) T)≤
      (8*pool.card/(Fintype.card E:ℝ)^2)*P.real (avoids (defect owner) T) := by
  intro P
  let W (v : E) := ({(x,v)} : Finset (E × E))
  have witness (f : Perfect E) (h : f.val x∈pool) (_ : f.val a=b) :
      ∃ j∈pool,nonoverlappingPairs (W j) ∧ (W j).card=1 ∧ f∈pairingCylinder (W j) ∧ ∀ z∈W j,s(z.1,z.2)≠s(a,b) := by
    refine ⟨f.val x,h,?_,card_singleton _,?_,?_⟩
    · rintro z hz
      obtain rfl := mem_singleton.mp hz
      exact ⟨(f.property.moves x (mem_univ _)).symm,fun q hq ne => (ne (mem_singleton.mp hq)).elim⟩
    · intro z hz; obtain rfl := mem_singleton.mp hz; rfl
    · intro z hz; obtain rfl := mem_singleton.mp hz
      exact off_protected_end xa xb
  apply (original_repair_price_with_locked_edge owner one cap sparse T pool W a b 1 (by decide) _ witness).trans_eq
  ring

/-- Simultaneous price of the protected edge and an original loop among the
partners of the two free ends. The three matching constraints stay distinct. -/
theorem original_locked_partner_collision [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)] [DiscreteMeasurableSpace (Perfect E)]
    (owner : E → V) {Δ : ℕ} (one : 1≤Δ) (cap : ∀ x,(ports owner x).card≤Δ) (sparse : 2560*Δ^2≤Fintype.card E)
    (T : Finset (DefectIndex E)) {a b x y : E} (xy : x≠y) (xa : x≠a) (xb : x≠b) (ya : y≠a) (yb : y≠b) :
    let P := (PMF.uniformOfFintype (Perfect E)).toMeasure
    P.real (({f : Perfect E | f.val a=b}∩{f | f.val x≠y ∧ owner (f.val x)=owner (f.val y)})∩avoids (defect owner) T)≤
      (16*Δ/(Fintype.card E:ℝ)^2)*P.real (avoids (defect owner) T) := by
  intro P
  let W (j : E × E) := ({(x,j.1),(y,j.2)} : Finset (E × E))
  let bad := {f : Perfect E | f.val x≠y ∧ owner (f.val x)=owner (f.val y)}
  have witness (f : Perfect E) (h : f∈bad) (_ : f.val a=b) : ∃ j∈portPairs owner,
      nonoverlappingPairs (W j) ∧ (W j).card=2 ∧ f∈pairingCylinder (W j) ∧ ∀ z∈W j,s(z.1,z.2)≠s(a,b) := by
    let j := (f.val x,f.val y)
    have key : s(x,f.val x)≠s(y,f.val y) := fun eq => (Sym2.eq_iff.mp eq).elim (fun z => xy z.1) (fun z => h.1 z.2)
    have distinct : (x,f.val x)≠(y,f.val y) := fun eq => xy (congrArg Prod.fst eq)
    have matched : f∈pairingCylinder (W j) := by
      intro z hz
      simp only [W,j,mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl <;> rfl
    refine ⟨j,(pair_iff owner _ _).mpr h.2,nonoverlap_of_actual_unoriented_pairs _ f matched ?_,
      card_eq_two.mpr ⟨_,_,distinct,rfl⟩,matched,?_⟩
    · intro u hu v hv ne
      simp only [W,j,mem_insert,mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> first | exact (ne rfl).elim | exact key | exact key.symm
    · intro z hz
      simp only [W,j,mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact off_protected_end xa xb
      · exact off_protected_end ya yb
  have cost := original_repair_price_with_locked_edge owner one cap sparse T (portPairs owner) W a b 2 (by decide) bad witness
  have cnt : ((portPairs owner).card:ℝ)≤Fintype.card E*(Δ:ℝ) := by exact_mod_cast (pool_sizes owner cap).1
  have nz : (Fintype.card E:ℝ)≠0 := by
    have := Nat.one_le_pow 2 Δ one
    exact_mod_cast (by omega : Fintype.card E≠0)
  apply cost.trans
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  calc _ ≤ _ := mul_le_mul_of_nonneg_right cnt (by positivity : 0≤2*(2/(Fintype.card E:ℝ))^(2+1))
       _ = _ := by field_simp; ring
end GTAll.Enumeration
