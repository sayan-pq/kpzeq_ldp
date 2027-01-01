module

public import KPZLDP.KernelMap
public import KPZLDP.EigenSeries

/-! Lemma 2.1, the square-root trick. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

open scoped InnerProductSpace ENNReal
namespace KernelMap
variable {J : ℝ → ℝ → ℂ}

theorem parseval_rows (hJ : MemLp (Function.uncurry J) 2 (volume.prod halfLine))
    (e : ONB) : ∀ᵐ r, HasSum (fun i ↦ ‖action hJ (e i) r‖^2) (rowMass halfLine J r) := by
  filter_upwards [rows hJ,ae_all_iff.mpr (fun i ↦ action_ae hJ (e i))] with r hr he
  have h := e.hasSum_norm_inner_sq (hr.star.toLp _)
  rw [sq_toLp] at h
  simp only [Pi.star_apply,norm_star] at h
  apply h.congr_fun
  intro i
  rw [he i,act_eq r hr, norm_inner_symm]

theorem trace_sum (hJ : MemLp (Function.uncurry J) 2 (volume.prod halfLine))
    (e : ONB) : HasSum (fun i ↦ ‖action hJ (e i)‖^2)
      (∫ y, (∫ r, ‖J r y‖^2) ∂halfLine) := by
  let F := fun (i : ℕ) (r : ℝ) ↦ ‖action hJ (e i) r‖^2
  have he := parseval_rows hJ e
  have hi : Integrable (fun r ↦ ∑' i, F i r) :=
    (rowMass_int hJ).congr (he.mono (fun _ h ↦ h.tsum_eq.symm))
  have hs := hasSum_integral_of_dominated_convergence (F := F) F
    (fun i ↦ (sq_integrable (Lp.memLp (action hJ (e i)))).aestronglyMeasurable)
    (fun _ ↦ Eventually.of_forall fun _ ↦ le_of_eq (Real.norm_of_nonneg (sq_nonneg _)))
    (he.mono fun _ h ↦ h.summable) hi he
  rw [← integral_integral_swap (f := fun r y ↦ ‖J r y‖^2) (sq_integrable hJ)]
  exact hs.congr_fun (fun _ ↦ (sq_integral _).symm)

theorem gram_trace (hJ : MemLp (Function.uncurry J) 2 (volume.prod halfLine)) :
    HasTrace ((action hJ).adjoint.comp (action hJ))
      (↑(∫ y, (∫ r, ‖J r y‖^2) ∂halfLine):ℂ) := by
  refine ⟨halfLine_basis,fun e ↦ (Complex.hasSum_ofReal.mpr (trace_sum hJ e)).congr_fun ?_⟩
  intro i
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

end KernelMap

open KernelMap

theorem lemma2_1_checked : lemma2_1 := by
  intro J hJ
  have hp := ContinuousLinearMap.isPositive_adjoint_comp_self (action hJ)
  have ha := gram_trace hJ
  obtain ⟨ht,hn⟩ := Approximation.positive_trace_class hp ha
  exact ⟨_,represents_gram hJ,hp,ht,ha,hn⟩

theorem kernelOperators_checked : kernelOperators := kernelOperators_of_gram lemma2_1_checked
theorem traceFormulas_checked : traceFormulas := traceFormulas_of_gram lemma2_1_checked
theorem eq3_5Corrected_checked : eq3_5Corrected :=
  eq3_5Corrected_of_gram kernelOperators_checked lemma2_1_checked
theorem integralRemainder_checked : integralRemainder :=
  integralRemainder_of_corrected eq3_5Corrected_checked
theorem eq3_5_refuted : ¬ eq3_5Printed := Taylor.incompatible integralRemainder_checked
theorem lemma3_1_checked : lemma3_1 := lemma3_1_of_gram lemma2_1_checked
theorem leadingIntegral_checked : leadingIntegral := leadingIntegral_of_formulas traceFormulas_checked
theorem leadingTail_checked : leadingTail := leadingTail_of_integral leadingIntegral_checked
theorem proposition3_2_checked : proposition3_2 :=
  proposition3_2_of_integral_tail leadingIntegral_checked leadingTail_checked
theorem traceSplit_checked : traceSplit := traceSplit_of_trace traceFormulas_checked
theorem lemma4_1_checked : lemma4_1 := lemma4_1_of_trace traceSplit_checked traceFormulas_checked
theorem minorDifferentiation_checked : minorDifferentiation :=
  minorDifferentiation_of_gram lemma2_1_checked kernelOperators_checked traceFormulas_checked

theorem lemma4_4_of_wedges (hw : wedgeExpansion) : lemma4_4 :=
  lemma4_4_of_minors lemma2_1_checked hw minorDifferentiation_checked

theorem spectralExpansion_of_exterior (hj : lemma4_4) : spectralExpansion :=
  spectralExpansion_of_minors kernelOperators_checked traceFormulas_checked hj

theorem main_of_fredholm_and_wedges (hf : fredholmInput) (hw : wedgeExpansion) : theorem1_2 :=
  main_of_gram_and_wedges hf lemma2_1_checked hw

theorem refined_of_fredholm_and_wedges (hf : fredholmInput) (hw : wedgeExpansion) : theorem1_2aStar :=
  refined_of_gram_and_wedges hf lemma2_1_checked hw

theorem leadingSplit_checked : leadingSplit := leadingSplit_of_bounds proposition3_2_checked
theorem exponentialReduction_checked : exponentialReduction :=
  exponentialReduction_of_trace lemma4_1_checked
theorem proposition4_6_checked : proposition4_6 :=
  proposition4_6_of_regions exponentialReduction_checked lemma4_1_checked

theorem proposition4_5_of_exterior (hs : spectralExpansion) (hj : lemma4_4) : proposition4_5 :=
  proposition4_5_of_spectral hs lemma4_1_checked hj

theorem integratedBound_of_derivatives (h : proposition4_5) : integratedBound :=
  integratedBound_of_estimates h proposition4_6_checked

theorem higherSeriesBound_of_integral (h : integratedBound) : higherSeriesBound :=
  higherSeriesBound_of_estimates h proposition4_6_checked

theorem weightedSummability_of_integral (h : integratedBound) (hw : wedgeExpansion)
    (hj : lemma4_4) : weightedSummability :=
  weightedSummability_of_estimates h proposition4_6_checked hw hj

theorem decomposition_of_integral (hd : differentiatedExpansion) (hi : integratedSeries) :
    decomposition := decomposition_of_series hd hi leadingSplit_checked

theorem refined_of_remainder (hd : decomposition) (he : proposition4_7) : theorem1_2aStar :=
  refined_of_bounds hd proposition3_2_checked he

end KPZLDP
