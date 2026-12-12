import Hypercube.MarkedBases
import Hypercube.MarkedLift
import Hypercube.ExtensionMarked

namespace Hypercube.MarkedFamily

theorem family (n : Nat) (hn : 4 ≤ n) (he : Even n) : Nonempty (Family n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨a,ha⟩ := he
    by_cases small : n < 12
    · have h : n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 10 := by omega
      rcases h with rfl|rfl|rfl|rfl
      · exact ⟨base4⟩
      · exact ⟨base6⟩
      · exact ⟨base8⟩
      · exact ⟨base10⟩
    · let m := a-4
      have hm : 4 ≤ 2*m := by dsimp [m]; omega
      have hn' : n = 2*m+8 := by dsimp [m]; omega
      obtain ⟨F⟩ := ih (2*m) (by omega) hm ⟨m,by omega⟩
      rw [hn']
      exact liftFamily m hm F (Extension.marked_extension m)

end Hypercube.MarkedFamily
