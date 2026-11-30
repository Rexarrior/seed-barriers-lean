import GTAll.PhysicalExposureFromObservedHistory
import GTAll.PhysicalObservedMarkTimestamp
namespace GTAll.ClockQueue
open GTAll.Clocks GTAll.Pairing MeasureTheory Finset Set
variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

def remainingFromMarks (s : Finset E) (S : Finset (E × E)) :=
  (s \ S.image Prod.fst) \ S.image Prod.snd

def exhaustedBySet (owner : E → V) (R : V → ℕ) (seed : Finset V) (s b : Finset E) (S : Finset (E × E)) : Prop :=
  ∀ e∈remainingFromMarks s S,owner e∉active owner R seed (b∪S.image Prod.snd)

omit [Fintype E] in
theorem halt_depends_on_seen_set (owner : E → V) (R : V → ℕ) (seed : Finset V) (s b : Finset E)
    (p : List (E × E)) : haltAfterMarks owner R seed s b p ↔ exhaustedBySet owner R seed s b p.toFinset := by
  induction p generalizing s b with
  | nil => simp [haltAfterMarks,exhaustedBySet,remainingFromMarks]
  | cons e p ih =>
    rcases e with ⟨a,v⟩
    rw [haltAfterMarks,ih]
    have rem : remainingFromMarks ((s.erase a).erase v) p.toFinset =
        remainingFromMarks s (insert (a,v) p.toFinset) := by
      ext x
      simp [remainingFromMarks,Finset.mem_sdiff,Finset.mem_erase,Finset.image_insert]
      tauto
    have hits : insert v b ∪ p.toFinset.image Prod.snd=b ∪ (insert (a,v) p.toFinset).image Prod.snd := by
      ext x;simp [Finset.image_insert]
    simp only [exhaustedBySet,List.toFinset_cons,rem,hits]

omit [Fintype E] [DecidableEq E] in
theorem visible_pairs_filter {w : E → ℝ} (p : List (E × E))
    (ord : p.Pairwise (fun e f => w e.2≤w f.2)) (t : ℝ) :
    p.takeWhile (fun e => decide (w e.2≤t))=p.filter (fun e => decide (w e.2≤t)) := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    obtain ⟨above,tail⟩ := List.pairwise_cons.mp ord
    by_cases seen : w e.2≤t
    · simp [seen,ih tail]
    · have empty : p.filter (fun a => decide (w a.2≤t))=[] :=
        List.filter_eq_nil_iff.mpr (fun a ha => by simpa using (lt_of_not_ge seen).trans_le (above a ha))
      simp [seen,empty]

noncomputable def announcedMarks {n : ℕ} [Nonempty (Fin n)] (owner : Fin n → V) (R : V → ℕ)
    (seed : Finset V) (k : ℕ) (t : NNReal) (w : Fin n → ℝ) :=
  univ.filter (fun e => 0<observedMarkCounts owner R seed k t w e)

theorem announced_set_measurable {n : ℕ} [Nonempty (Fin n)] (owner : Fin n → V) (R : V → ℕ)
    (seed : Finset V) (k : ℕ) (t : NNReal) (S : Finset (Fin n × Fin n)) :
    MeasurableSet[markedRingFiltration owner R seed k t] {w | announcedMarks owner R seed k t w=S} := by
  have eq : {w | announcedMarks owner R seed k t w=S}=
      ⋂ e : Fin n × Fin n,{w | (0<observedMarkCounts owner R seed k t w e) ↔ e∈S} := by
    ext w
    simp [announcedMarks,Finset.ext_iff]
  rw [eq]
  apply MeasurableSet.iInter
  intro e
  have m := measurableSet_lt (measurable_const (a:=(0:ℝ))) (observed_mark_coordinate owner R seed k e t)
  by_cases he : e∈S
  · simpa [he] using m
  · simp only [he,iff_false];exact m.compl

theorem physical_stop_observable_version {n : ℕ} [Nonempty (Fin n)] (owner : Fin n → V)
    (R : V → ℕ) (seed : Finset V) (k : ℕ) (even : n=2*k) (t : NNReal) :
    ∃ A : Set (Fin n → ℝ),MeasurableSet[markedRingFiltration owner R seed k t] A ∧
      A=ᵐ[clockProduct n] {w | haltTime owner R seed k w≤t} := by
  let test := exhaustedBySet owner R seed univ ∅
  let seen := announcedMarks owner R seed k t
  refine ⟨{w | test (seen w)},?_,?_⟩
  · have eq : {w | test (seen w)}=⋃ S : Finset (Fin n × Fin n),⋃ (_ : test S),{w | seen w=S} := by
      ext w;simp only [mem_setOf_eq,mem_iUnion,exists_prop];constructor
      · intro h;exact ⟨seen w,h,rfl⟩
      · rintro ⟨S,hs,eq⟩;exact eq ▸ hs
    rw [eq]
    exact MeasurableSet.iUnion fun S => MeasurableSet.iUnion fun _ => announced_set_measurable owner R seed k t S
  · filter_upwards [physical_halt_decided_by_marked_prefix owner R seed k even,
      stopped_exploration owner R seed k even,clocks_positive n,clocks_injective n] with w stop run pos inj
    obtain ⟨τ,c,d,p,path,_,same,_⟩ := run
    have ord := strictly_ordered_rings owner R seed w pos inj path ClockTrace.start
    have view : (p.takeWhile (fun e => decide (w e.2≤(t:ℝ)))).toFinset=seen w := by
      rw [visible_pairs_filter p (ord.imp (fun h => h.le)) t]
      ext e
      simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq,seen,announcedMarks,Finset.mem_filter,mem_univ,true_and]
      simp only [observedMarkCounts,←same]
      by_cases hit : w e.2≤(t:ℝ)
      · simp [hit,List.count_pos_iff]
      · simp [hit]
    apply propext
    have obs := stop (t:ℝ) t.coe_nonneg
    dsimp only at obs
    rw [←same,halt_depends_on_seen_set,view] at obs
    exact obs.symm
end GTAll.ClockQueue
