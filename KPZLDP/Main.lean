module

public import KPZLDP.Crossover
public import KPZLDP.GUE

/-! Theorems 1.2(a)* and 1.2, and their corollaries, on the original SHE. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

theorem gueLimit_checked : gueLimit := gueLimit_of_fredholm fredholmInput_checked

theorem smoothedIdentities_checked : smoothedIdentities :=
  smoothedIdentities_of_fredholm fredholmInput_checked

theorem differentiatedExpansion_checked : differentiatedExpansion :=
  differentiatedExpansion_of_fredholm fredholmInput_checked

theorem decomposition_checked : decomposition :=
  decomposition_of_derivatives differentiatedExpansion_checked

theorem theorem1_2aStar_checked : theorem1_2aStar :=
  refined_of_decomposition decomposition_checked

theorem theorem1_2a_checked : theorem1_2a := moments_of_star theorem1_2aStar_checked

theorem integerMoments_checked : integerMoments := integerMoments_of_main theorem1_2a_checked

theorem eq5_1_checked : eq5_1 := eq5_1_of_moments theorem1_2a_checked

theorem ldpUpper_checked : ldpUpper := upper_of_eq5_1 eq5_1_checked

theorem eq5_3_checked : eq5_3 := left_of_moments theorem1_2a_checked

theorem eq5_4_checked : eq5_4 := right_of_moments theorem1_2a_checked

theorem tiltedConcentration_checked : tiltedConcentration :=
  concentration_of_tails eq5_3_checked eq5_4_checked

theorem lowerWithSlack_checked : lowerWithSlack :=
  slack_of_concentration tiltedConcentration_checked theorem1_2a_checked

theorem ldpLower_checked : ldpLower := lower_of_slack lowerWithSlack_checked

theorem theorem1_2b_checked : theorem1_2b := limit_of_bounds ldpUpper_checked ldpLower_checked

theorem theorem1_2_checked : theorem1_2 := main_of_parts theorem1_2a_checked theorem1_2b_checked

theorem strictUpperTail_checked : strictUpperTail := strict_of_closed theorem1_2b_checked

theorem remark1_3_checked : remark1_3 := spatial_of_main theorem1_2_checked

end KPZLDP
