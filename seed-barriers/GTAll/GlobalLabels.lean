import GTAll.AdaptiveTrace
import GTAll.ClockBootstrap

namespace GTAll.Clocks

open Finset GTAll.Pairing
variable {E H : Type*} [DecidableEq E]

noncomputable def population {n : ℕ} (labels : Fin n ↪ E) := univ.map labels

def removeLabel {n : ℕ} (labels : Fin (n+1) ↪ E) (r : Fin (n+1)) := r.succAboveEmb.trans labels

theorem population_erase {n : ℕ} (labels : Fin (n+1) ↪ E) (r : Fin (n+1)) :
    population (removeLabel labels r)=(population labels).erase (labels r) := by
  ext e
  simp only [population,removeLabel,mem_map,mem_univ,true_and,mem_erase,Function.Embedding.trans_apply]
  change (∃ i,labels (r.succAbove i)=e) ↔ e≠labels r ∧ ∃ i,labels i=e
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨fun eq => r.succAbove_ne i (labels.injective eq),⟨r.succAbove i,rfl⟩⟩
  · rintro ⟨ne,i,rfl⟩
    obtain ⟨j,eq⟩ := (Fin.exists_succAbove_eq_iff (x:=r) (y:=i)).mpr (fun id => ne (congrArg labels id))
    exact ⟨j,congrArg labels eq⟩

variable (reserve : H → Finset E → E) (update : H → E → E → H)
variable (valid : ∀ h (s : Finset E),s.Nonempty → reserve h s∈s)

noncomputable def localReservation {n : ℕ} (h : H) (labels : Fin (n+1) ↪ E) : Fin (n+1) := by
  have live : (population labels).Nonempty := ⟨labels 0,mem_map.mpr ⟨0,mem_univ _,rfl⟩⟩
  exact (mem_map.mp (valid h _ live)).choose

omit [DecidableEq E] in
theorem localReservation_spec {n : ℕ} (h : H) (labels : Fin (n+1) ↪ E) :
    labels (localReservation reserve valid h labels)=reserve h (population labels) := by
  have live : (population labels).Nonempty := ⟨labels 0,mem_map.mpr ⟨0,mem_univ _,rfl⟩⟩
  exact (mem_map.mp (valid h _ live)).choose_spec.2

noncomputable def globalTree : (k : ℕ) → H → (Fin (endCount k) ↪ E) → ReservationTree k
  | 0,_,_ => ()
  | k+1,h,labels =>
    let r := localReservation reserve valid h labels
    (r,fun j => globalTree k (update h (labels r) (labels (r.succAbove j))) (removeLabel (removeLabel labels r) j))

/-- Decode every physical pair and numerical waiting time, starting from
    arbitrary original labels and the complete rank-adaptive reservation state. -/
noncomputable def decodeTrace : (k : ℕ) → H → (Fin (endCount k) ↪ E) → TimeTrace k → List ((E × E) × ℝ)
  | 0,_,_,_ => []
  | k+1,h,labels,tr =>
    let r := localReservation reserve valid h labels
    let j := tr.1
    let a := labels r
    let w := labels (r.succAbove j)
    ((a,w),tr.2.1)::decodeTrace k (update h a w) (removeLabel (removeLabel labels r) j) tr.2.2

def withGaps (time : E → ℝ) : ℝ → List (E × E) → List ((E × E) × ℝ)
  | _,[] => []
  | u,e::p => (e,time e.2-u)::withGaps time (time e.2) p

end GTAll.Clocks
