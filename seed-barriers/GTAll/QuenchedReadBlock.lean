import GTAll.QuenchedCachedEdgeTree
namespace GTAll.Revealment
open Finset
variable {ι α : Type*} [DecidableEq ι]

/-- Read a finite list of original bit addresses, then choose the following
decision tree from the values obtained on this run. -/
def readBlock (initial : Bits ι) (next : Bits ι → Tree ι α) : List ι → Tree ι α
  | [] => next initial
  | i::rest => .query i (fun v => readBlock (Function.update initial i v) next rest)

theorem read_block_run (l : List ι) (initial b : Bits ι) (next : Bits ι → Tree ι α) :
    let tail := (next (splice l.toFinset b initial)).run b
    (readBlock initial next l).run b=(l.toFinset ∪ tail.1,tail.2) := by
  induction l generalizing initial with
  | nil =>
    have empty : splice ∅ b initial=initial := by funext i; simp [splice]
    simp only [List.toFinset_nil,empty,readBlock,empty_union,Prod.mk.eta]
  | cons i rest ih =>
    have values : splice rest.toFinset b (Function.update initial i (b i))=splice (insert i rest.toFinset) b initial := by
      funext j
      by_cases same : j=i
      · subst j; by_cases old : i∈rest.toFinset <;> simp [splice,old]
      · by_cases old : j∈rest.toFinset <;> simp [splice,old,same,Function.update_of_ne same]
    simp only [List.toFinset_cons,readBlock,Tree.run,ih,values,insert_union]
end GTAll.Revealment
