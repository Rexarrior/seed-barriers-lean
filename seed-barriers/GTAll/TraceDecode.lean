import GTAll.TraceTapes
import GTAll.PairingOutput

namespace GTAll.Clocks
open Finset MeasureTheory GTAll.Pairing GTAll.ClockQueue
set_option autoImplicit false

def ranksOf : (k : ℕ) → TimeTrace k → RankTape k
  | 0,_ => ()
  | k+1,t => (t.1,ranksOf k t.2.2)

def waitsOf : (k : ℕ) → TimeTrace k → WaitTape k
  | 0,_ => ()
  | k+1,t => (t.2.1,waitsOf k t.2.2)

def splitTapes (k : ℕ) (t : TimeTrace k) := (ranksOf k t,waitsOf k t)

theorem split_merge (k : ℕ) (z : RankTape k × WaitTape k) : splitTapes k (mergeTapes k z)=z := by
  induction k with
  | zero => cases z with | mk r s => cases r; cases s; rfl
  | succ k ih =>
    rcases z with ⟨⟨j,r⟩,⟨t,s⟩⟩
    have h := ih (r,s)
    change ((j,ranksOf k (mergeTapes k (r,s))),(t,waitsOf k (mergeTapes k (r,s))))=_
    rw [show ranksOf k (mergeTapes k (r,s))=r from congrArg Prod.fst h,
      show waitsOf k (mergeTapes k (r,s))=s from congrArg Prod.snd h]

theorem merge_split (k : ℕ) (t : TimeTrace k) : mergeTapes k (splitTapes k t)=t := by
  induction k with
  | zero => cases t; rfl
  | succ k ih =>
    rcases t with ⟨j,g,t⟩
    change (j,g,mergeTapes k (splitTapes k t))=(j,g,t)
    rw [ih]

theorem split_measurable (k : ℕ) : Measurable (splitTapes k) := by
  induction k with
  | zero => exact (measurable_const.prodMk measurable_const : Measurable (fun _ : Unit => ((),())))
  | succ k ih =>
    have tails : Measurable (fun t : Fin (endCount k+1) × (ℝ × TimeTrace k) => splitTapes k t.2.2) := ih.comp (measurable_snd.comp measurable_snd)
    exact (measurable_fst.prodMk (measurable_fst.comp tails)).prodMk
      ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp tails))

theorem split_law (k : ℕ) : MeasurePreserving (splitTapes k) (traceLaw k) ((rankLaw k).prod (waitingLaw k)) := by
  have h := merge_law k
  refine ⟨split_measurable k,?_⟩
  rw [←h.map_eq,Measure.map_map (split_measurable k) h.measurable]
  have eq : splitTapes k ∘ mergeTapes k=id := funext (split_merge k)
  rw [eq,Measure.map_id]

def waitList : (k : ℕ) → WaitTape k → List ℝ
  | 0,_ => []
  | k+1,g => g.1 :: waitList k g.2

noncomputable def rankPairs {E H : Type*} [Fintype E] [DecidableEq E] (reserve : H → Finset E → E) (update : H → E → E → H)
    (valid : ∀ h R,R.Nonempty → reserve h R∈R) : (k : ℕ) → H → (Fin (endCount k) ↪ E) → RankTape k → List (E × E)
  | 0,_,_,_ => []
  | k+1,h,labels,t =>
    let r := localReservation reserve valid h labels
    let a := labels r
    let b := labels (r.succAbove t.1)
    (a,b)::rankPairs reserve update valid k (update h a b) (removeLabel (removeLabel labels r) t.1) t.2

theorem decode_separated {E H : Type*} [Fintype E] [DecidableEq E] (reserve : H → Finset E → E)
    (update : H → E → E → H) (valid : ∀ h R,R.Nonempty → reserve h R∈R) (k : ℕ)
    (h : H) (labels : Fin (endCount k) ↪ E) (tr : TimeTrace k) :
    (decodeTrace reserve update valid k h labels tr).map Prod.fst=rankPairs reserve update valid k h labels (ranksOf k tr) ∧
      (decodeTrace reserve update valid k h labels tr).map Prod.snd=waitList k (waitsOf k tr) := by
  induction k generalizing h with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rcases tr with ⟨j,t,more⟩
    dsimp only [decodeTrace,rankPairs,ranksOf,waitsOf,waitList,List.map_cons]
    obtain ⟨a,b⟩ := ih _ _ more
    exact ⟨congrArg (List.cons _) a,congrArg (List.cons _) b⟩

theorem physical_records_separate {k : ℕ} [Nonempty (Fin (endCount k))] {V : Type*} [Fintype V] [DecidableEq V]
    (owner : Fin (endCount k) → V) (R : V → ℕ) (s : Finset V) :
    ∃ F : (Fin (endCount k) → ℝ) → RankTape k × WaitTape k,
      MeasurePreserving F (clockProduct (endCount k)) ((rankLaw k).prod (waitingLaw k)) ∧
      ∀ᵐ w ∂clockProduct (endCount k),
      let p := allPairs owner R s k w
      let r := rankPairs (reserveEnd owner R s) (addMark owner R s) (reserve_valid owner R s) k ∅
        (Function.Embedding.refl _) (F w).1
      p=r ∧ (withGaps w 0 p).map Prod.snd=waitList k (F w).2 := by
  obtain ⟨T,law,eq⟩ := physical_transcript_law k owner R s
  refine ⟨(splitTapes k) ∘ T,(split_law k).comp law,?_⟩
  filter_upwards [eq] with w rec
  have sep := decode_separated (reserveEnd owner R s) (addMark owner R s) (reserve_valid owner R s) k ∅ (Function.Embedding.refl _) (T w)
  rw [rec.1] at sep
  have first (p : List (Fin (endCount k) × Fin (endCount k))) (u : ℝ) : (withGaps w u p).map Prod.fst=p := by
    induction p generalizing u with
    | nil => rfl
    | cons v l ih => simp only [withGaps,List.map_cons,ih]
  dsimp only
  exact ⟨(first _ 0).symm.trans sep.1,sep.2⟩

end GTAll.Clocks
