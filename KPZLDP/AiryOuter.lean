module

public import KPZLDP.Cutoff

/-! The negative half-line and the part outside the saddle window in Lemma 2.2. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

open HalfSpaceKPZ.Polymer
variable {q t ρ C : ℝ}

theorem continuous_Phi : Continuous Φ := by
  have h : Continuous (deriv airyAi) := continuous_iff_continuousAt.mpr
    fun x ↦ (hasDerivAt_deriv_airyAi x).continuousAt
  rw [show Φ = fun y ↦ (deriv airyAi y)^2-y*airyAi y^2 from
    funext fun y ↦ (airyPrimitive_checked y).2]
  exact (h.pow 2).sub (continuous_id.mul (continuous_airyAi.pow 2))

theorem continuous_airyWeight (q t : ℝ) : Continuous (airyWeight q t) :=
  (show Continuous (fun r : ℝ ↦ exp (q*r*t)) by fun_prop).mul
    (continuous_Phi.comp (continuous_const.mul continuous_id))

def leftEnvelope (q t r : ℝ) := exp (q*r*t)*(√(scale t*|r|)+1)

private theorem integral_leftEnvelope (hq : 0 < q) (ht : 0 < t) :
    IntegrableOn (leftEnvelope q t) (Iio 0) ∧
    (∫ r in Iio 0, leftEnvelope q t r) =
      Gamma (3/2)*q^(-3/2 : ℝ)*t^(-7/6 : ℝ)+q⁻¹*t⁻¹ := by
  let g := fun x : ℝ ↦ x^((3/2 : ℝ)-1)*exp (-(q*t*x))
  let f := fun x : ℝ ↦ √(scale t)*g x + exp (-(q*t)*x)
  have hqt := mul_pos hq ht
  have hg : IntegrableOn g (Ioi 0) := by
    simpa only [g, neg_mul, rpow_one] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (s := (3/2 : ℝ)-1) (by norm_num) one_pos hqt
  have hi : IntegrableOn f (Ioi 0) :=
    (hg.const_mul _).add (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hqt) 0)
  have he (x : ℝ) (hx : 0 < x) : leftEnvelope q t (-x) = f x := by
    dsimp only [leftEnvelope,f,g]
    rw [abs_neg, abs_of_pos hx, sqrt_mul (scale_pos ht).le, sqrt_eq_rpow x,
      show (3/2 : ℝ)-1 = 1/2 by norm_num, show q * -x * t = -(q*t*x) by ring,neg_mul]
    ring
  constructor
  · have hf := hi.comp_neg
    rw [Set.neg_Ioi, neg_zero] at hf
    exact hf.congr_fun (fun r hr ↦ by
      dsimp only
      rw [← he (-r) (neg_pos.mpr hr), neg_neg]) measurableSet_Iio
  · have hneg : (∫ r in Iio 0, leftEnvelope q t r) = ∫ x in Ioi 0, f x := by
      rw [← integral_indicator measurableSet_Iio,← integral_neg_eq_self _ volume,
        ← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      exact Eventually.of_forall fun x ↦ by
        by_cases hx : 0 < x
        · simp [Set.indicator,hx,he x hx]
        · simp [Set.indicator,hx]
    have hg' : (∫ x in Ioi 0, g x) = (1/(q*t))^(3/2 : ℝ)*Gamma (3/2) :=
      integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hqt
    rw [hneg,show f = (fun x ↦ √(scale t)*g x + exp (-(q*t)*x)) from rfl,
      integral_add (hg.const_mul _) (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hqt) 0),
      integral_const_mul,hg',integral_exp_mul_Ioi (neg_lt_zero.mpr hqt),mul_zero,exp_zero,
      neg_div_neg_eq,one_div, inv_rpow hqt.le,← rpow_neg hqt.le, mul_rpow hq.le ht.le,
      sqrt_eq_rpow,scale,← rpow_mul ht.le, mul_inv]
    have hh : t^(-7/6 : ℝ) = t^((2/3 : ℝ)*(1/2))*t^(-(3/2) : ℝ) := by
      rw [← rpow_add ht]; norm_num
    rw [hh,neg_div]; ring

theorem negative_region (hq : 0 < q) (ht : 0 < t)
    (h : ∀ y : ℝ, 0 ≤ y → Φ (-y) ≤ C*(√|y|+1)) :
    IntegrableOn (airyWeight q t) (Iio 0) ∧
    leftPart q t ≤ C * (∫ r in Iio 0, leftEnvelope q t r) ∧
    C * (∫ r in Iio 0, leftEnvelope q t r) =
      (C*Gamma (3/2))*q^(-3/2 : ℝ)*t^(-7/6 : ℝ)+C*q⁻¹*t⁻¹ := by
  obtain ⟨hi,he⟩ := integral_leftEnvelope hq ht
  have hb : airyWeight q t ≤ᵐ[volume.restrict (Iio 0)] fun r ↦ C*leftEnvelope q t r := by
    filter_upwards [ae_restrict_mem measurableSet_Iio] with r hr
    have hr' : r < 0 := hr
    have hs := scale_pos ht
    have hh := h (-(scale t*r)) (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hs.le hr'.le))
    rw [neg_neg,abs_neg,abs_mul,abs_of_pos hs] at hh
    unfold airyWeight leftEnvelope
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left hh (exp_pos _).le
  have hw : IntegrableOn (airyWeight q t) (Iio 0) := by
    apply (hi.const_mul C).mono' (continuous_airyWeight q t).aestronglyMeasurable
    filter_upwards [hb] with r hr
    rwa [Real.norm_of_nonneg (airyWeight_nonneg _ _ _)]
  refine ⟨hw,?_,?_⟩
  · rw [← integral_const_mul]
    exact integral_mono_ae hw (hi.const_mul _) hb
  · rw [he]; ring

def outside (q ρ : ℝ) := Ici (0 : ℝ) \ Icc (q/2-ρ) (q/2+ρ)
def outerDensity (q t x : ℝ) :=
  2*x*exp (-(t/3)*(x-q/2)^2*(4*x+q))/(1+scale t*x^2)

theorem measurable_outside (q ρ : ℝ) : MeasurableSet (outside q ρ) :=
  measurableSet_Ici.diff measurableSet_Icc

private theorem outer_integral (hq : 0 < q) (ht : 0 < t) (hρ : 0 < ρ) :
    IntegrableOn (outerDensity q t) (outside q ρ) ∧
    (∫ x in outside q ρ, outerDensity q t x) ≤
      t^(-4/3 : ℝ)*ρ⁻¹^2*exp (-(q*t*ρ^2)/3) := by
  let c := t*ρ^2
  let d := t^(-1/3 : ℝ)*exp (-(q*t*ρ^2)/3)
  have hc : 0 < c := by dsimp [c]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hs := scale_pos ht
  have hi : IntegrableOn (fun x : ℝ ↦ d * exp (-c*x)) (Ici 0) := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).const_mul _
  have hh (x) (hx : x ∈ outside q ρ) :
      0 ≤ outerDensity q t x ∧ outerDensity q t x ≤ d * exp (-c*x) := by
    have hx₀ : 0 ≤ x := hx.1
    have hx' : ρ^2 ≤ (x-q/2)^2 := by
      rcases not_and_or.mp (show ¬ (q/2-ρ ≤ x ∧ x ≤ q/2+ρ) from hx.2) with h|h
      · nlinarith
      · nlinarith
    have hgap : -(t/3)*(x-q/2)^2*(4*x+q) ≤ -(q*t*ρ^2)/3 + -c*x := by
      dsimp only [c]
      linarith only [mul_nonneg (mul_nonneg ht.le (sub_nonneg.mpr hx'))
        (show 0 ≤ 4*x+q by positivity), mul_nonneg (mul_nonneg ht.le (sq_nonneg ρ)) hx₀]
    unfold outerDensity
    refine ⟨by positivity,?_⟩
    dsimp only [d]
    rw [← div_mul_eq_mul_div,mul_assoc (t^(-1/3 : ℝ)),← exp_add]
    exact mul_le_mul (jacobian_bound ht x) (exp_le_exp.mpr hgap) (exp_pos _).le (by positivity)
  have hf : IntegrableOn (outerDensity q t) (outside q ρ) := by
    apply (hi.mono_set (show outside q ρ ⊆ Ici 0 from sdiff_subset)).mono'
    · apply Measurable.aestronglyMeasurable; unfold outerDensity; fun_prop
    · filter_upwards [ae_restrict_mem (measurable_outside q ρ)] with x hx
      rw [Real.norm_of_nonneg (hh x hx).1]; exact (hh x hx).2
  refine ⟨hf,?_⟩
  refine (setIntegral_mono_on hf (hi.mono_set sdiff_subset) (measurable_outside _ _)
    (fun x hx ↦ (hh x hx).2)).trans ?_
  refine (setIntegral_mono_set (s := outside q ρ) hi (Eventually.of_forall fun _ ↦ mul_nonneg hd.le (exp_pos _).le)
    (Eventually.of_forall fun _ h ↦ h.1)).trans_eq ?_
  rw [integral_Ici_eq_integral_Ioi,integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hc),
    mul_zero,exp_zero,neg_div_neg_eq,show (-4/3 : ℝ) = -1/3-1 by ring, rpow_sub_one ht.ne']
  unfold c d
  ring

theorem outer_region (hq : 0 < q) (ht : 0 < t) (hρ : 0 < ρ) (hr : ρ ≤ q/2)
    (hC : 0 < C) (h : ∀ r : ℝ, 0 ≤ r →
      airyWeight q t r ≤ C * (exp (t*phase q (√r))/(1+scale t*r))) :
    IntegrableOn (airyWeight q t) (Ici 0 \ saddleWindow q ρ) ∧
    awaySaddle q t ρ ≤ C * exp (q^3*t/12) * (∫ x in outside q ρ, outerDensity q t x) ∧
    awaySaddle q t ρ ≤ C*exp (q^3*t/12)*t^(-4/3 : ℝ)*ρ⁻¹^2*exp (-(q*t*ρ^2)/3) := by
  obtain ⟨hi,hu⟩ := outer_integral hq ht hρ
  let D := outside q ρ
  let E := C * exp (q^3*t/12)
  let g := fun x : ℝ ↦ x^2
  have hD := measurable_outside q ρ
  have hE : 0 < E := by dsimp [E]; positivity
  have h₀ : 0 ≤ q/2-ρ := sub_nonneg.mpr hr
  have h₁ : 0 ≤ q/2+ρ := by positivity
  have him : g '' D = Ici 0 \ saddleWindow q ρ := by
    ext r
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hx₀ : 0 ≤ x := hx.1
      refine ⟨sq_nonneg _,fun h' ↦ hx.2 ⟨?_,?_⟩⟩
      · simpa only [sqrt_sq h₀,sqrt_sq hx₀,g] using sqrt_le_sqrt h'.1
      · simpa only [sqrt_sq h₁,sqrt_sq hx₀,g] using sqrt_le_sqrt h'.2
    · intro hr'
      have he := sq_sqrt (show 0 ≤ r from hr'.1)
      refine ⟨√r, ⟨sqrt_nonneg _, fun hx ↦ hr'.2 ⟨?_,?_⟩⟩,he⟩
      · exact (pow_le_pow_left₀ h₀ hx.1 2).trans_eq he
      · exact he.symm.trans_le (pow_le_pow_left₀ (sqrt_nonneg _) hx.2 2)
  have hd : ∀ x ∈ D, HasDerivWithinAt g (2*x) D x := by
    intro x _
    simpa [g] using (hasDerivAt_pow 2 x).hasDerivWithinAt (s := D)
  have hm : MonotoneOn g D := fun _ hx _ _ hxy ↦ pow_le_pow_left₀ hx.1 hxy 2
  let F := fun x : ℝ ↦ 2*x * airyWeight q t (x^2)
  have hb (x) (hx : x ∈ D) : F x ≤ E * outerDensity q t x := by
    have hx₀ : 0 ≤ x := hx.1
    have h' := h (x^2) (sq_nonneg x)
    rw [sqrt_sq hx₀,show t*phase q x = q^3*t/12 + -(t/3)*(x-q/2)^2*(4*x+q) by
      unfold phase; ring, exp_add] at h'
    exact (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ 2*x)).trans_eq (by
      dsimp only [E,outerDensity]; ring)
  have hf : IntegrableOn F D := by
    apply (hi.const_mul E).mono'
    · exact (show Continuous F from (continuous_const.mul continuous_id).mul
        ((continuous_airyWeight q t).comp (continuous_id.pow 2))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hD] with x hx
      rw [Real.norm_of_nonneg (show 0 ≤ F x from mul_nonneg
        (mul_nonneg (by norm_num) hx.1) (airyWeight_nonneg _ _ _))]
      exact hb x hx
  have hsub := integral_image_eq_integral_deriv_smul_of_monotoneOn hD hd hm (airyWeight q t)
  have hI := (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    hD hd hm (airyWeight q t)).mpr hf
  rw [him] at hsub hI
  have hA : awaySaddle q t ρ ≤ E * (∫ x in D, outerDensity q t x) := by
    rw [awaySaddle,hsub, ← integral_const_mul]
    exact setIntegral_mono_on hf (hi.const_mul E) hD hb
  exact ⟨hI,hA,hA.trans ((mul_le_mul_of_nonneg_left hu hE.le).trans_eq (by
    unfold E; ring))⟩

theorem saddle_split (h₁ : IntegrableOn (airyWeight q t) (Iio 0))
    (h₂ : IntegrableOn (airyWeight q t) (Ici 0 \ saddleWindow q ρ)) :
    (∫ r, airyWeight q t r) = nearSaddle q t ρ + leftPart q t + awaySaddle q t ρ := by
  have hs : saddleWindow q ρ ⊆ Ici 0 := fun _ hx ↦ (sq_nonneg _).trans hx.1
  have hi : IntegrableOn (airyWeight q t) (Ici 0) := by
    have h := h₂.union ((continuous_airyWeight q t).integrableOn_Icc
      (a := (q/2-ρ)^2) (b := (q/2+ρ)^2))
    exact h.mono_set (fun r hr ↦ by
      by_cases hr' : r ∈ saddleWindow q ρ
      · exact Or.inr hr'
      · exact Or.inl ⟨hr,hr'⟩)
  rw [← intervalIntegral.integral_Iio_add_Ici h₁ hi, nearSaddle, leftPart, awaySaddle,
    setIntegral_sdiff (t := saddleWindow q ρ) measurableSet_Icc hi hs]
  ring

end KPZLDP
