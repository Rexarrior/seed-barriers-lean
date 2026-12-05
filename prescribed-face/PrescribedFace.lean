import PrescribedFace.Distance
import PrescribedFace.Three
import PrescribedFace.Four
import PrescribedFace.SmallCases
namespace Hypercube.PrescribedFace

/-- Theorem 1, including optimal placement away from the adjacent layers. -/
theorem three : ThreeStatement := classification_three three_exception

/-- Theorem 2, including both one-seed intervals and all small dimensions. -/
theorem four : FourStatement := classification_four four_zero four_one four_two

end Hypercube.PrescribedFace
