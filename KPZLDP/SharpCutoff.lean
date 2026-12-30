module

public import KPZLDP.AiryContour

/-! A uniform t⁻¹ bound for the conjectural improvement in Remark 2.4. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

open scoped ENNReal
namespace SharpCutoff

/-- Split off the phase derivative before applying the Gaussian bound. -/
theorem derivative_split {q t b : ℝ} (hq : 0 < q) (ht : 0 < t) (hb : b ∈ Icc 0 (q/2)) :
    (∫ x in Icc 0 b, 2*x*exp (t*phase q x)/(1+scale t*x^2)) ≤
      exp (t*phase q b) / (t*q) +
        4/(q*scale t) * (∫ x in Icc 0 b, exp (t*phase q x)) := by
  let f := fun x ↦ exp (t*phase q x)
  let g := fun x ↦ t*(2*q*x-4*x^2)*f x
  have hf : Continuous f := by unfold f phase; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hs := scale_pos ht
  have he : (∫ x in Icc 0 b, g x) = f b - f 0 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb.1]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ (hg.intervalIntegrable _ _)
    intro x _
    have h : HasDerivAt (phase q) (2*q*x-4*x^2) x := by
      unfold phase
      convert ((hasDerivAt_pow 2 x).const_mul q).sub ((hasDerivAt_pow 3 x).const_mul (4/3)) using 1
      norm_num; ring
    simpa only [f, g, mul_comm (exp _)] using (h.const_mul t).exp
  have hi : Continuous (fun x ↦ 2*x*f x/(1+scale t*x^2)) := by
    exact Continuous.div (by fun_prop) (by fun_prop) (fun _ ↦ by positivity)
  calc
    _ ≤ ∫ x in Icc 0 b, (g x / (t*q) + 4/(q*scale t) * f x) := by
      apply setIntegral_mono_on hi.integrableOn_Icc
        ((hg.integrableOn_Icc.div_const _).add (hf.integrableOn_Icc.const_mul _)) measurableSet_Icc
      intro x hx
      dsimp only [Pi.add_apply]
      have hx' := hx.1
      have hfx : 0 < f x := exp_pos _
      have hp : 0 ≤ 2*q*x-4*x^2 := by nlinarith [hx.2.trans hb.2]
      change 2*x*f x/(1+scale t*x^2) ≤ _
      calc
        _ = ((2*q*x-4*x^2)*f x/q)/(1+scale t*x^2) +
              (4*x^2*f x/q)/(1+scale t*x^2) := by field_simp; ring
        _ ≤ (2*q*x-4*x^2)*f x/q + 4/(q*scale t)*f x := by
          apply add_le_add (div_le_self (by positivity) (by simp [mul_nonneg hs.le (sq_nonneg x)]))
          field_simp
          nlinarith
        _ = _ := by unfold g; field_simp
    _ = (f b - f 0)/(t*q) + 4/(q*scale t) * (∫ x in Icc 0 b, f x) := by
      rw [integral_add (hg.integrableOn_Icc.div_const _) (hf.integrableOn_Icc.const_mul _),
        integral_div, he, integral_const_mul]
    _ ≤ _ := add_le_add_left (div_le_div_of_nonneg_right
      (sub_le_self _ (exp_pos _).le) (by positivity)) _

theorem absorb {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    t^(-7/6 : ℝ) ≤ t₀^(-1/6 : ℝ) * t⁻¹ := by
  have ht' := ht₀.trans_le ht
  rw [show (-7/6 : ℝ) = -1/6 + -1 by norm_num, rpow_add ht', rpow_neg_one]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos ht₀ ht (by norm_num)) (by positivity)

theorem near {t₀ q₀ : ℝ} (ht₀ : 0 < t₀) (hq₀ : 0 < q₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ t q b : ℝ, t₀ ≤ t → q₀ ≤ q → b ∈ Icc 0 (q/2) →
      (∫ r in Icc 0 (b^2), airyWeight q t r) ≤ C*t⁻¹*exp (t*phase q b) := by
  obtain ⟨D,hD,hd⟩ := truncatedSaddle_checked
  obtain ⟨G,hG,hg⟩ := gaussianCutoff_checked
  refine ⟨D*(q₀⁻¹ + 4/q₀*√(G/q₀)*t₀^(-1/6 : ℝ)), by positivity, ?_⟩
  intro t q b ht hq hb
  have ht' := ht₀.trans_le ht
  have hq' := hq₀.trans_le hq
  obtain ⟨hi,he,_,_⟩ := hd q t b hq' ht' hb
  obtain ⟨h₁,h₂,h₃⟩ := hg q t b hq' ht' hb
  have hs := scale_pos ht'
  rw [he] at hi
  have hu := (derivative_split hq' ht' hb).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left ((h₁.trans h₂).trans h₃) (by positivity)) _)
  have hi' := hi.trans (mul_le_mul_of_nonneg_left hu hD.le)
  have hpow : (scale t)⁻¹ * (√t)⁻¹ = t^(-7/6:ℝ) := by
    rw [scale, sqrt_eq_rpow, ← rpow_neg ht'.le, ← rpow_neg ht'.le, ← rpow_add ht']
    norm_num
  calc
    _ ≤ _ := hi'
    _ = D * (q⁻¹*t⁻¹ + 4/q*√(G/q)*t^(-7/6:ℝ)) * exp (t*phase q b) := by
      rw [← hpow, div_mul_eq_div_div G, sqrt_div (by positivity)]
      field_simp
    _ ≤ D * (q₀⁻¹*t⁻¹ + 4/q₀*√(G/q₀)*(t₀^(-1/6:ℝ)*t⁻¹)) * exp (t*phase q b) := by
      have ha := absorb ht₀ ht
      gcongr
    _ = _ := by ring

theorem left {t₀ q₀ : ℝ} (ht₀ : 0 < t₀) (hq₀ : 0 < q₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ t q : ℝ, t₀ ≤ t → q₀ ≤ q → leftPart q t ≤ C*t⁻¹ := by
  obtain ⟨C,hC,hb⟩ := saddleEstimates_checked t₀ q₀ ht₀ hq₀
  refine ⟨C*q₀^(-3/2 : ℝ)*t₀^(-1/6 : ℝ) + C*q₀⁻¹, by positivity, ?_⟩
  intro t q ht hq
  have ht' := ht₀.trans_le ht
  have hq' := hq₀.trans_le hq
  obtain ⟨_,_,_,_,_,⟨_,_,h₁,h₂⟩,_⟩ := hb t q ht hq
  refine (h₁.trans h₂).trans ?_
  rw [add_mul, mul_assoc (C*q₀^(-3/2:ℝ))]
  have ha := absorb ht₀ ht
  have hq₁ := rpow_le_rpow_of_nonpos hq₀ hq (by norm_num : (-3/2 : ℝ) ≤ 0)
  gcongr

end SharpCutoff

theorem remark2_4_checked : remark2_4 := by
  refine ⟨1, by norm_num, ?_⟩
  simp only [rpow_neg_one]
  intro t₀ q₀ ht₀ hq₀
  obtain ⟨C,hC,h⟩ := lemma2_2_checked t₀ q₀ ht₀ hq₀
  obtain ⟨D,hD,hd⟩ := SharpCutoff.near ht₀ hq₀
  obtain ⟨E,hE,he⟩ := SharpCutoff.left ht₀ hq₀
  let K := C * (q₀^(-3/2 : ℝ)*t₀^(-1/6 : ℝ))
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K + (E+D), by positivity, ?_⟩
  intro t q ht hq y
  have ht' := ht₀.trans_le ht
  have hq' := hq₀.trans_le hq
  obtain ⟨hi,hbound⟩ := h t q ht hq
  have hfull (hy : peakTo q y = q^3/12) : (∫ r in below y, airyWeight q t r) ≤
      (K+(E+D))*t⁻¹*exp (t*peakTo q y) := by
    have hf := setIntegral_le_integral (s := below y) hi
      (Eventually.of_forall fun _ ↦ airyWeight_nonneg _ _ _)
    refine (hf.trans hbound.2).trans ?_
    rw [hy, airyScale, show t*(q^3/12) = q^3*t/12 by ring]
    have ha := SharpCutoff.absorb ht₀ ht
    have hv := rpow_le_rpow_of_nonpos hq₀ hq (by norm_num : (-3/2 : ℝ) ≤ 0)
    calc
      _ ≤ C * ((t₀^(-1/6:ℝ)*t⁻¹)*q₀^(-3/2:ℝ)*exp (q^3*t/12)) := by gcongr
      _ = K*t⁻¹*exp (q^3*t/12) := by unfold K; ring
      _ ≤ _ := by gcongr; linarith
  by_cases hy : y = ⊤
  · exact hfull (by rw [peakTo, ite_eq_left hy, (phasePeak_checked q hq').2.2])
  rcases le_total (q/2) (√y.toReal) with hlarge|hsmall
  · exact hfull (by rw [peakTo, ite_eq_right hy, min_eq_right hlarge, (phasePeak_checked q hq').2.2])
  rw [below,peakTo,ite_eq_right hy,ite_eq_right hy,min_eq_left hsmall]
  have h₀ := ENNReal.toReal_nonneg (a := y)
  have h₁ : (∫ r in Iic y.toReal, airyWeight q t r) =
      leftPart q t + ∫ r in Icc 0 y.toReal, airyWeight q t r := by
    rw [leftPart, ← setIntegral_union (s := Iio (0 : ℝ)) (t := Icc 0 y.toReal)
      (disjoint_left.mpr fun _ hx hz ↦ not_lt.mpr hz.1 hx) measurableSet_Icc
      hi.integrableOn hi.integrableOn]
    congr 1
    ext r
    simp
  have hz : √y.toReal ∈ Icc 0 (q/2) := ⟨sqrt_nonneg _,hsmall⟩
  have h₂ := hd t q (√y.toReal) ht hq hz
  rw [sq_sqrt h₀] at h₂
  have h₃ : 0 ≤ phase q (√y.toReal) := by
    have hu := (phasePeak_checked q hq').1.monotoneOn
      (show (0 : ℝ) ∈ Icc 0 (q/2) from ⟨le_rfl,by positivity⟩) hz hz.1
    simpa only [phase,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),mul_zero,sub_zero]
      using hu
  have h₄ := (he t q ht hq).trans (le_mul_of_one_le_right (by positivity)
    (one_le_exp_iff.mpr (mul_nonneg ht'.le h₃)))
  rw [h₁]
  refine (add_le_add h₄ h₂).trans ?_
  rw [← add_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left hK.le) (by positivity)) (by positivity)

end KPZLDP
