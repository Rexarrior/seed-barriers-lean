import Hypercube.UniformTime
import Hypercube.TraceNonzero
import Hypercube.SixDeadline

namespace Hypercube.Time

theorem six_radius_classification (o : Vertex 6) (R : ℕ) :
    tR 6 R o = if R ≤ 3 then ⊤ else 6 := by
  split
  · exact six_tR_eq_top o (by assumption)
  · exact six_tR_eq_six o (by omega)

theorem eleven_time_bounds (o : Vertex 11) :
    11 ≤ t 11 ∧ t 11 ≤ tR 11 8 o ∧ tR 11 8 o ≤ 77 :=
  ⟨eleven_t_lower, t_le_tR _ _ _, eleven_tR_le o (by decide)⟩

end Hypercube.Time
