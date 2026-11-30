import GTAll.EnumerationFirstNonloopHazard
import GTAll.EnumerationSecondSwitchLoss
import GTAll.EnumerationProtectedReverseForcing
namespace GTAll.Enumeration
open Finset GTAll.Pairing MeasureTheory
open scoped Classical

/-- Multiply the two exact free-partner denominators, paying second-switch
damage in its original absolute units. -/
theorem double_hazard_from_two_switches {L D g first both : ℝ} (many : 3<L) (dn : 0≤D) (gn : 0≤g)
    (one : (1-36*D/L)/(L-1)*g≤first)
    (two : first≤(L-3)*both+(72*D/L^2)*g) :
    (1-108*D/L)/((L-3)*(L-1))*g≤both := by
  have lp : 0<L := by linarith
  have p : 0<L-1 := by linarith
  have q : 0<L-3 := by linarith
  rw [div_mul_eq_mul_div] at one ⊢
  have firstCost := (div_le_iff₀ p).mp one
  have fee : (72*D/L^2)*g*(L-1)≤(72*D/L)*g := by
    calc _ ≤ (72*D/L^2)*g*L := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
         _ = _ := by field_simp; ring
  have step := mul_le_mul_of_nonneg_right two p.le
  apply (div_le_iff₀ (mul_pos q p)).mpr
  rw [add_mul] at step
  calc (1-108*D/L)*g = (1-36*D/L)*g-72*D/L*g := by ring
       _ ≤ first*(L-1)-72*D/L*g := sub_le_sub_right firstCost _
       _ ≤ (L-3)*both*(L-1) := (sub_le_iff_le_add).mpr (step.trans (add_le_add_left fee _))
       _ = _ := by ring

/-- Exact leading reciprocal (L-1)(L-3) for every canonical double
conditional on any earlier canonical simple-graph history, including
zero-mass histories. The conclusion concerns the same original pairing. -/
theorem canonical_double_conditional_lower {E V : Type*} [Fintype E] [LinearOrder E] [LinearOrder V]
    [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)] [DiscreteMeasurableSpace (Perfect E)]
    (owner : E → V) {Δ : ℕ} (one : 1≤Δ) (cap : ∀ x,(ports owner x).card≤Δ) (sparse : 2560*Δ^2≤Fintype.card E)
    {a x b y : E} (canon : .inr ((a,x),(b,y))∈canonicalWitnesses owner)
    (T : Finset (DefectIndex E)) (prior : T⊆canonicalWitnesses owner) (outside : .inr ((a,x),(b,y))∉T) :
    let L := (Fintype.card E:ℝ)
    let P := (PMF.uniformOfFintype (Perfect E)).toMeasure
    let G := avoids (defect owner) T
    (1-108*(Δ:ℝ)^2/L)/((L-3)*(L-1))*P.real G≤P.real (defect owner (.inr ((a,x),(b,y)))∩G) := by
  intro L P G
  let W : Finset (E × E) := {(a,b)}
  have valid := (mem_filter.mp canon).2.1
  obtain ⟨ax,by',ox,oy,cross⟩ := valid
  have ab : a≠b := fun eq => cross (congrArg owner eq)
  have xy : x≠y := fun eq => cross (ox.trans ((congrArg owner eq).trans oy.symm))
  have xb : x≠b := fun eq => cross (ox.trans (congrArg owner eq))
  have ya : y≠a := fun eq => cross (((congrArg owner eq).symm).trans oy.symm)
  have ends : lockedEnds W={a,b} := by simp [lockedEnds,W]
  have xf : x∉lockedEnds W := by simp [ends,ax.symm,xb]
  have yf : y∉lockedEnds W := by simp [ends,ya,by'.symm]
  have num : 4≤Fintype.card E := by have := Nat.one_le_pow 2 Δ one; omega
  have left : (Fintype.card E:ℝ)-3=((Fintype.card E-(lockedEnds W).card-1:ℕ):ℝ) := by
    rw [ends,card_pair ab]
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast; ring
  have first : pairingCylinder W={f : Perfect E | f.val a=b} := by ext f; simp [pairingCylinder,W]
  have both : pairingCylinder (insert (x,y) W)=defect owner (.inr ((a,x),(b,y))) := by
    ext f
    simp [pairingCylinder,W,defect,constraints,(mem_filter.mp canon).2.1,and_comm]
  have firstPrice := original_first_nonloop_hazard owner one cap sparse T cross
  have secondPrice := original_second_double_switch_loss owner one cap sparse canon T prior outside
  have secondCount := reverse_forcing_preserving_original_pairs W xy xf yf G
  rw [←left,first,both] at secondCount
  apply double_hazard_from_two_switches (show (3:ℝ)<(Fintype.card E:ℝ) by exact_mod_cast (by omega : 3<Fintype.card E))
    (sq_nonneg _) measureReal_nonneg firstPrice
  exact secondCount.trans (add_le_add_left secondPrice _)
end GTAll.Enumeration
