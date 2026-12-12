import Hypercube.MarkedSeeds
import Hypercube.MarkedBaseLift

namespace Hypercube.MarkedFamily

def base4 : Family 4 := buildBase Marked.marked4 (by decide)
  ![17,18,36,72] (by unfold BaseChecks; decide +kernel)

def base6 : Family 6 := buildBase Marked.marked6 (by decide)
  ![81,114,132,312] (by unfold BaseChecks; decide +kernel)

def base8 : Family 8 := buildBase Marked.marked8 (by decide)
  ![369,258,740,1272] (by unfold BaseChecks; decide +kernel)

def base10 : Family 10 := buildBase Marked.marked10 (by decide)
  ![1169,1266,2756,4984] (by unfold BaseChecks; decide +kernel)

end Hypercube.MarkedFamily
