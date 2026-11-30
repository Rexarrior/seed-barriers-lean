import GTAll.DecisionTree
namespace GTAll.Revealment
open Finset
variable {ι α : Type*} [DecidableEq ι]

/-- Cache every read of an unordered graph coordinate. Only values on the
known set are used by the program, even if leaves carry arbitrary outputs. -/
def cacheTree (T : Tree ι α) (known : Finset ι) (values : Bits ι) : Tree ι α :=
  match T with
  | .stop a => .stop a
  | .query i next =>
    if i∈known then cacheTree (next (values i)) known values
    else .query i fun bit => cacheTree (next bit) (insert i known) (Function.update values i bit)

/-- On any extension of the current cache the queried set is exactly the
unseen part of the original query set, and the computed leaf is identical. -/
theorem cache_exact (T : Tree ι α) (known : Finset ι) (values b : Bits ι)
    (agree : ∀ i∈known,values i=b i) :
    (cacheTree T known values).run b=((T.run b).1 \ known,(T.run b).2) := by
  induction T generalizing known values with
  | stop a => simp [cacheTree,Tree.run]
  | query i next ih =>
    by_cases hit : i∈known
    · rw [cacheTree,if_pos hit,agree i hit,ih (b i) known values agree]
      simp only [Tree.run,Prod.mk.injEq,true_and,and_true]
      ext j
      by_cases same : j=i
      · subst j; simp [hit]
      · simp [same]
    · have correct : ∀ j∈insert i known,(Function.update values i (b i)) j=b j := by
        intro j mem
        rcases mem_insert.mp mem with rfl|old
        · simp
        · have neq : j≠i := fun e => hit (e ▸ old)
          simp [Function.update_of_ne neq,agree _ old]
      rw [cacheTree,if_neg hit]
      simp only [Tree.run,ih (b i) (insert i known) _ correct,Prod.mk.injEq,and_true]
      ext j
      by_cases same : j=i
      · subst j; simp [hit]
      · simp [same]

/-- Every branch of the cached tree makes each edge query at most once. -/
def noRepeatedRead (used : Finset ι) : Tree ι α → Prop
  | .stop _ => True
  | .query i next => i∉used ∧ ∀ bit,noRepeatedRead (insert i used) (next bit)

theorem cache_reads_once (T : Tree ι α) (known : Finset ι) (values : Bits ι) :
    noRepeatedRead known (cacheTree T known values) := by
  induction T generalizing known values with
  | stop _ => trivial
  | query i next ih =>
    by_cases hit : i∈known
    · simpa only [cacheTree,if_pos hit] using (ih (values i) known values)
    · simp only [cacheTree,if_neg hit,noRepeatedRead]
      exact ⟨hit,fun bit => ih bit (insert i known) _⟩
end GTAll.Revealment
