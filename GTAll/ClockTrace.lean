import GTAll.BootstrapMarks

namespace GTAll.ClockQueue

open Finset

variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

noncomputable def expiredSet (time : E → ℝ) (u : ℝ) := univ.filter (fun e => time e≤u)

/-- One actual partner ring; the active reservation is omitted before taking
    the minimum. The real time stored in the state is the last partner's time. -/
inductive ClockTrace (owner : E → V) (R : V → ℕ) (seed : Finset V) (time : E → ℝ) :
    ℝ → Finset E → Finset E → Prop
  | start : ClockTrace owner R seed time 0 univ ∅
  | ring {u s b r w} : ClockTrace owner R seed time u s b → r∈s → owner r∈active owner R seed b →
      w∈s.erase r → (∀ e∈s.erase r,time w≤time e) →
      ClockTrace owner R seed time (time w) ((s.erase r).erase w) (insert w b)

structure MarkState (owner : E → V) (R : V → ℕ) (seed : Finset V) (time : E → ℝ)
    (u : ℝ) (s b : Finset E) : Prop where
  ahead : ∀ e∈s,u<time e
  marked : ∀ e∈b,time e≤u
  removed : ∀ e,e∉s → e∉b → owner e∈active owner R seed b
  disj : Disjoint b s

theorem mark_state (owner : E → V) (R : V → ℕ) (seed : Finset V) (time : E → ℝ)
    (positive : ∀ e,0<time e) (distinct : Function.Injective time)
    {u s b} (tr : ClockTrace owner R seed time u s b) : MarkState owner R seed time u s b := by
  induction tr with
  | start => exact ⟨fun e _ => positive e,by simp,by simp,by simp⟩
  | @ring u s b r w _ hr legal hw first ih =>
    have up := ih.ahead _ (mem_erase.mp hw).2
    refine ⟨?_,?_,?_,?_⟩
    · intro e he
      obtain ⟨ne,h⟩ := mem_erase.mp he
      exact lt_of_le_of_ne (first _ h) (fun eq => ne (distinct eq).symm)
    · intro e he
      rcases mem_insert.mp he with rfl|h
      · exact le_rfl
      · exact (ih.marked e h).trans up.le
    · intro e gone unmarked
      have no := not_or.mp (fun h => unmarked (mem_insert.mpr h))
      apply active_mono owner R seed (subset_insert _ _)
      by_cases eq : e=r
      · exact eq ▸ legal
      · exact ih.removed e (fun h => gone (mem_erase.mpr ⟨no.1,mem_erase.mpr ⟨eq,h⟩⟩)) no.2
    · apply Finset.disjoint_left.mpr
      intro e hb hs
      obtain ⟨ne,h⟩ := mem_erase.mp hs
      rcases mem_insert.mp hb with eq|old
      · exact ne eq
      · exact Finset.disjoint_left.mp ih.disj old (mem_erase.mp h).2

/-- Relate the latent threshold test to the actual received marks. During waiting
    only already removed ends and the active reservation may ring. -/
theorem latent_agreement (owner : E → V) (R : V → ℕ) (seed : Finset V) (time : E → ℝ)
    {u v s b} (st : MarkState owner R seed time u s b) (past : u≤v)
    (safe : ∀ e∈s,owner e∉active owner R seed b → v<time e) :
    active owner R seed (expiredSet time v)=active owner R seed b ∧
      Invariant owner R seed (expiredSet time v) s := by
  classical
  let t := expiredSet time v
  have sub : b⊆t := fun e he => mem_filter.mpr ⟨mem_univ _,(st.marked e he).trans past⟩
  have back (e : E) (he : owner e∉active owner R seed b) (hb : e∈t) : e∈b := by
    by_contra no
    by_cases hs : e∈s
    · exact not_le_of_gt (safe e hs he) (mem_filter.mp hb).2
    · exact he (st.removed e hs no)
  have eq : active owner R seed t=active owner R seed b := by
    apply Subset.antisymm _ (active_mono owner R seed sub)
    intro i hi
    by_contra no
    rcases mem_union.mp hi with se|hit
    · exact no (mem_union_left _ se)
    · have incl : row owner t i⊆row owner b i := by
        intro e he
        obtain ⟨ht,own⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨back e (own ▸ no) ht,own⟩
      exact no (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hit).2.trans (card_le_card incl)⟩))
  refine ⟨eq,⟨?_,?_⟩⟩
  · intro e hs inact he
    exact not_le_of_gt (safe _ hs (eq ▸ inact)) (mem_filter.mp he).2
  · intro e gone late
    exact eq ▸ st.removed e gone (fun h => late (sub h))

/-- At any time between a legal reservation and its next partner, Q is nonnegative. -/
theorem waiting_queue (owner : E → V) (R : V → ℕ) (seed : Finset V) (time : E → ℝ)
    {u v s b r w} (st : MarkState owner R seed time u s b) (past : u≤v)
    (hr : r∈s) (legal : owner r∈active owner R seed b) (first : ∀ e∈s.erase r,time w≤time e)
    (wait : v<time w) :
    0≤(s.card:ℤ)-1-(inactive owner R seed (expiredSet time v):ℤ) := by
  have safe (e : E) (hs : e∈s) (ha : owner e∉active owner R seed b) : v<time e := by
    have ne : e≠r := fun h => ha (h ▸ legal)
    exact wait.trans_le (first _ (mem_erase.mpr ⟨ne,hs⟩))
  obtain ⟨eq,inv⟩ := latent_agreement owner R seed time st past safe
  exact (queue_sign owner R seed inv).1.mpr ⟨r,hr,eq ▸ legal⟩

theorem stopped_queue (owner : E → V) (R : V → ℕ) (seed : Finset V) (time : E → ℝ)
    {u s b} (st : MarkState owner R seed time u s b) (stop : ∀ e∈s,owner e∉active owner R seed b) :
    (s.card:ℤ)-1-(inactive owner R seed (expiredSet time u):ℤ)= -1 := by
  obtain ⟨eq,inv⟩ := latent_agreement owner R seed time st le_rfl (fun e hs _ => st.ahead e hs)
  exact (queue_sign owner R seed inv).2.mpr (fun e he => eq ▸ stop e he)

end GTAll.ClockQueue
