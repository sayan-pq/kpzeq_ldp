module

import Verification.Reference
import KPZLDP

/-! Definitional equality checks for (1.6)–(1.9) and the compiled conditional theorem. -/

example : Reference.main = KPZLDP.theorem1_2 := rfl
example : Reference.refined = KPZLDP.theorem1_2aStar := rfl
example : Reference.refined → Reference.main := KPZLDP.main_of_star
