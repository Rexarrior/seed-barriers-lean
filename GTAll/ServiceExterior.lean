import GTAll.ServiceInit

namespace GTAll.Service

open Finset GTAll.Revealment
variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Writing a graph after deletion means erasing *all incident original
    coordinates*. Further deterministic deletions compose in either order. -/
theorem exterior_union {ι : Type*} [DecidableEq ι] (I J : Finset ι) (b : Bits ι) :
    GTAll.Energy.exterior J (GTAll.Energy.exterior I b) = GTAll.Energy.exterior (I ∪ J) b := by
  funext i
  by_cases h : i ∈ I <;> by_cases g : i ∈ J <;> simp [GTAll.Energy.exterior,splice,h,g]

theorem incident_union (D T : Finset V) : incident (D ∪ T) = incident D ∪ incident T := by
  ext e
  simp only [incident,mem_filter,mem_univ,true_and,mem_union]
  constructor
  · rintro ⟨u,hd | ht,he⟩
    · exact Or.inl ⟨u,hd,he⟩
    · exact Or.inr ⟨u,ht,he⟩
  · rintro (⟨u,hu,he⟩ | ⟨u,hu,he⟩)
    · exact ⟨u,Or.inl hu,he⟩
    · exact ⟨u,Or.inr hu,he⟩

theorem exterior_history_input (D T : Finset V) (b : Edges V) :
    GTAll.Energy.exterior (incident D) (GTAll.Energy.exterior (incident T) b) =
      GTAll.Energy.exterior (incident (T ∪ D)) b := by
  rw [exterior_union,incident_union]

theorem exterior_history_law_input (D T : Finset V) (b : Edges V) :
    GTAll.Energy.exterior (incident (T ∪ D)) (GTAll.Energy.exterior (incident D) b) =
      GTAll.Energy.exterior (incident (T ∪ D)) b := by
  rw [exterior_history_input]
  have same : D ∪ (T ∪ D) = T ∪ D := by ext u; simp [or_comm,or_left_comm,or_assoc]
  rw [same]

end GTAll.Service
