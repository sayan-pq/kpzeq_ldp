module

public import KPZLDP.Variational
public import KPZLDP.Wedge

/-! The seven statements of docs/kpz-corrections.pdf in the order of the note. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
namespace KPZLDP

/-- Note 2. At the omitted endpoint the integral counts precisely the positive mass. -/
theorem zeroMoment_integral {S : Type*} [MeasurableSpace S] {ν : Measure S}
    [IsProbabilityMeasure ν] {X : S → ℝ} (hm : Measurable X) (hx : ∀ᵐ ω ∂ν, 0 ≤ X ω) :
    (∫ s in Ioi (0 : ℝ), dampedMoment ν X 1 s) = ν.real {ω | 0 < X ω} := by
  let A := {ω | 0 < X ω}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hm
  let F := fun (s : ℝ) (ω : S) ↦ X ω * exp (-s * X ω)
  have hinner (ω : S) (hω : 0 ≤ X ω) :
      IntegrableOn (fun s ↦ F s ω) (Ioi (0 : ℝ)) ∧
      (∫ s in Ioi (0 : ℝ), F s ω) = A.indicator (1 : S → ℝ) ω := by
    rcases hω.eq_or_lt with h|h
    · simp [F, A, ← h]
    have ha : -X ω < 0 := neg_neg_of_pos h
    have he : (fun s ↦ F s ω) = fun s : ℝ ↦ X ω * exp (-X ω * s) := by
      funext s; simp only [F, neg_mul, mul_comm s]
    rw [he, integral_const_mul, integral_exp_mul_Ioi ha, indicator_of_mem (show ω ∈ A from h)]
    refine ⟨(integrableOn_exp_mul_Ioi ha 0).const_mul _, ?_⟩
    simp [h.ne']
  have hf : Integrable (Function.uncurry F) ((volume.restrict (Ioi 0)).prod ν) := by
    refine (integrable_prod_iff' (by unfold F Function.uncurry; fun_prop)).mpr
      ⟨hx.mono fun ω hω ↦ (hinner ω hω).1, ?_⟩
    apply ((integrable_const (1 : ℝ)).indicator hA).congr
    filter_upwards [hx] with ω hω
    refine (hinner ω hω).2.symm.trans ?_
    apply setIntegral_congr_fun measurableSet_Ioi
    exact fun s _ ↦ (Real.norm_of_nonneg (mul_nonneg hω (exp_pos _).le)).symm
  simp only [dampedMoment, pow_one]
  change (∫ s in Ioi (0 : ℝ), ∫ ω, F s ω ∂ν) = ν.real A
  rw [integral_integral_swap hf, ← integral_indicator_one hA]
  exact integral_congr_ae (hx.mono fun ω hω ↦ (hinner ω hω).2)

universe u v w

/-- Each conjunct is the corrected statement used in the paper's dependency graph. -/
theorem correctionNote_checked :
    variationalFamily ∧ fractionalPositive.{u} ∧ eq2_23Corrected ∧ eq3_5Corrected ∧
    traceSplit ∧ fixedPointBound.{v,w} ∧ integratedBound :=
  ⟨variationalFamily_checked, fractionalPositive_checked, eq2_23Corrected_checked,
    eq3_5Corrected_checked, traceSplit_checked, fixedPointBound_checked, integratedBound_checked⟩

end KPZLDP
