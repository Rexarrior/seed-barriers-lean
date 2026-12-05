import GTAll.EnumerationWitnessUnion
import GTAll.EnumerationLoopMoment
namespace GTAll.Enumeration
open Finset MeasureTheory GTAll.Pairing GTAll.GraphPorts
open scoped Classical

private def forwardPairs {E : Type*} [LinearOrder E] (s : Finset E) : Finset (E×E) :=
  s.offDiag.filter (fun p => p.1<p.2)

private theorem twice_forward_pairs {E : Type*} [LinearOrder E] (s : Finset E) :
    2*(forwardPairs s).card=s.card.descFactorial 2 := by
  classical
  let all := s.offDiag
  let lo := forwardPairs s
  let hi := all.filter (fun p => ¬p.1<p.2)
  have equal : lo.card=hi.card := by
    refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · rintro ⟨a,b⟩ h
      obtain ⟨distinct,lt⟩ := mem_filter.mp h
      obtain ⟨aIn,bIn,ne⟩ := mem_offDiag.mp distinct
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨bIn,aIn,ne.symm⟩,not_lt_of_ge lt.le⟩
    · rintro ⟨a,b⟩ h
      obtain ⟨distinct,neg⟩ := mem_filter.mp h
      obtain ⟨aIn,bIn,ne⟩ := mem_offDiag.mp distinct
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨bIn,aIn,ne.symm⟩,lt_of_le_of_ne (le_of_not_gt neg) ne.symm⟩
    · intro _ _; rfl
    · intro _ _; rfl
  have cover : lo.card+hi.card=all.card := filter_card_add_filter_neg_card_eq_card _
  change 2*lo.card=_
  calc _ = all.card := by omega
       _ = s.card*(s.card-1) := by rw [show all.card=s.card*s.card-s.card from offDiag_card s, Nat.mul_sub_left_distrib,Nat.mul_one]
       _ = _ := by simp [Nat.descFactorial_succ,Nat.mul_comm]

/-- For the physical pairing, the probability of at least one loop is
bounded to second order from both sides by its exact first moment.
The coefficient counts each possible undirected same-vertex stub pair once. -/
theorem original_loop_probability_two_sided {E V : Type*} [Fintype E] [LinearOrder E]
    [Fintype V] [DecidableEq V] [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)] [DiscreteMeasurableSpace (Perfect E)]
    (owner : E → V) :
    let P := (PMF.uniformOfFintype (Perfect E)).toMeasure
    let T := ∑ v : V,((Fintype.card (Port owner v)).descFactorial 2:ℝ)
    let L₁ : ℝ := (Fintype.card E-1:ℕ)
    let L₃ : ℝ := (Fintype.card E-3:ℕ)
    let seen := {f : Perfect E | ∃ x,owner x=owner (f.val x)}
    0≤T/(2*L₁)-P.real seen ∧ T/(2*L₁)-P.real seen≤T^2/(8*L₃*L₁) := by
  classical
  intro P T L₁ L₃ seen
  let fiber (v : V) := univ.filter (fun x => owner x=v)
  let s := univ.biUnion (fun v => forwardPairs (fiber v))
  have dis : (univ : Finset V).toSet.PairwiseDisjoint (fun v => forwardPairs (fiber v)) := by
    intro u _ v _ ne
    apply Finset.disjoint_left.mpr
    intro p hu hv
    have u' := (mem_filter.mp (mem_offDiag.mp (mem_filter.mp hu).1).1).2
    have v' := (mem_filter.mp (mem_offDiag.mp (mem_filter.mp hv).1).1).2
    exact ne (u'.symm.trans v')
  have count : 2*(s.card:ℝ)=T := by
    have h : 2*s.card=∑ v : V,(Fintype.card (Port owner v)).descFactorial 2 := by
      rw [show s.card=∑ v : V,(forwardPairs (fiber v)).card from card_biUnion dis,mul_sum]
      apply sum_congr rfl
      intro v _
      rw [twice_forward_pairs]
      exact congrArg (fun n : ℕ => n.descFactorial 2) (Fintype.card_subtype (fun x => owner x=v)).symm
    dsimp only [T]
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum] using congrArg (fun k : ℕ => (k:ℝ)) h
  have mem (p : E×E) : p∈s ↔ owner p.1=owner p.2 ∧ p.1<p.2 := by
    constructor
    · intro hp
      obtain ⟨v,_,h⟩ := mem_biUnion.mp hp
      obtain ⟨dist,lt⟩ := mem_filter.mp h
      obtain ⟨a,b,_⟩ := mem_offDiag.mp dist
      exact ⟨(mem_filter.mp a).2.trans (mem_filter.mp b).2.symm,lt⟩
    · rintro ⟨same,lt⟩
      exact mem_biUnion.mpr ⟨owner p.1,mem_univ _,mem_filter.mpr
        ⟨mem_offDiag.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,mem_filter.mpr ⟨mem_univ _,same.symm⟩,lt.ne⟩,lt⟩⟩
  have events : {f : Perfect E | ∃ p∈s,f.val p.1=p.2}=seen := by
    ext f
    constructor
    · rintro ⟨p,hp,hit⟩
      exact ⟨p.1,((mem p).mp hp).1.trans (congrArg owner hit.symm)⟩
    · rintro ⟨a,same⟩
      have moved := f.property.moves a (mem_univ _)
      rcases lt_or_gt_of_ne moved with lt|lt
      · exact ⟨(f.val a,a),(mem _).mpr ⟨same.symm,lt⟩,f.property.reverse a (mem_univ _)⟩
      · exact ⟨(a,f.val a),(mem _).mpr ⟨same,lt⟩,rfl⟩
  have price := original_loop_site_probability s (fun p hp => ((mem p).mp hp).2)
  dsimp only at price
  rw [events] at price
  rw [←count]
  constructor
  · convert price.1 using 1
    ring
  · convert price.2 using 1 <;> dsimp only [L₁,L₃] <;> ring
end GTAll.Enumeration
