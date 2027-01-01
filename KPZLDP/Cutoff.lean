module

public import KPZLDP.CorrectionStatements
public import KPZLDP.Leading
public import KPZLDP.Exponents

/-! Substitution in the truncated Airy integral, (2.21)–(2.22). -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

theorem scale_power {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r) :
    (scale t*r)^(3/2 : ℝ) = t*(√r)^3 := by
  rw [mul_rpow (scale_pos ht).le hr, scale, ← rpow_mul ht.le,
    show (2/3 : ℝ)*(3/2) = 1 by norm_num, rpow_one, rpow_div_two_eq_sqrt _ hr, rpow_ofNat]

theorem positive_weight_comparison {C t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r) (q : ℝ)
    (h : comparable C (Φ (scale t*r))
      (exp (-(4/3) * (scale t*r)^(3/2 : ℝ)) / (scale t*r+1))) :
    comparable C (airyWeight q t r) (exp (t*phase q (√r))/(1+scale t*r)) := by
  have he : exp (t*phase q (√r))/(1+scale t*r) =
      exp (q*r*t) * (exp (-(4/3) * (scale t*r)^(3/2 : ℝ)) / (scale t*r+1)) := by
    rw [scale_power ht hr, ← mul_div_assoc, ← exp_add, phase, sq_sqrt hr, add_comm 1]
    congr 2; ring
  rw [comparable, he, mul_div_assoc, mul_left_comm C]
  exact ⟨mul_le_mul_of_nonneg_left h.1 (exp_pos _).le,
    mul_le_mul_of_nonneg_left h.2 (exp_pos _).le⟩

theorem jacobian_bound {t : ℝ} (ht : 0 < t) (x : ℝ) :
    2*x/(1+scale t*x^2) ≤ t^(-1/3 : ℝ) := by
  have hs := scale_pos ht
  have h : scale t = (t^(1/3 : ℝ))^2 := by
    rw [← rpow_mul_natCast ht.le, scale]; norm_num
  rw [show (-1/3 : ℝ) = -(1/3) by ring, rpow_neg ht.le, ← one_div,
    div_le_div_iff₀ (by positivity) (by positivity), h]
  linarith only [sq_nonneg (t^(1/3 : ℝ)*x - 1)]

theorem square_substitution {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ r in Icc (a^2) (b^2), f r) = ∫ x in Icc a b, 2*x*f (x^2) := by
  let g := fun x : ℝ ↦ x^2
  have hm : MonotoneOn g (Icc a b) := by
    intro x hx y _ h
    exact pow_le_pow_left₀ (ha.trans hx.1) h _
  have hd : ∀ x ∈ Icc a b, HasDerivWithinAt g (2*x) (Icc a b) x := by
    intro x _
    simpa [g] using (hasDerivAt_pow 2 x).hasDerivWithinAt (s := Icc a b)
  have hi := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Icc hd hm f
  rw [ContinuousOn.image_Icc_of_monotoneOn hab (by unfold g; fun_prop) hm] at hi
  exact hi

private theorem phase_slope {b x q : ℝ} (hx : x ∈ Icc 0 b) :
    ∃ z ∈ Icc x b, phase q b - phase q x = deriv (phase q) z * (b-x) ∧
      phase q b - phase q x ≤ q^2/4 * (b-x) := by
  rcases hx.2.eq_or_lt with h|h
  · subst b; exact ⟨x, by simp⟩
  have hd (y : ℝ) : HasDerivAt (phase q) (2*q*y - 4*y^2) y := by
    unfold phase
    convert ((hasDerivAt_pow 2 y).const_mul q).sub ((hasDerivAt_pow 3 y).const_mul (4/3)) using 1
    norm_num; ring
  obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope (phase q) h (by unfold phase; fun_prop)
    (fun y _ ↦ (hd y).differentiableAt.differentiableWithinAt)
  have he' := (eq_div_iff (sub_pos.mpr h).ne').mp he
  refine ⟨z,Ioo_subset_Icc_self hz,he'.symm,?_⟩
  rw [← he', (hd z).deriv]
  exact mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg (q/2-2*z)]) (sub_nonneg.mpr h.le)

theorem truncatedSaddle_of_bounds (ha : airyBounds) : truncatedSaddle := by
  obtain ⟨C,hC,h⟩ := ha
  refine ⟨C,hC,?_⟩
  intro q t b _ ht hb
  let f := fun r ↦ exp (t*phase q (√r))/(1+scale t*r)
  let g := fun x ↦ exp (t*phase q x)
  have hsc := scale_pos ht
  have hf : IntegrableOn f (Icc 0 (b^2)) := by
    apply ContinuousOn.integrableOn_Icc
    apply ContinuousOn.div (by unfold phase; fun_prop) (by fun_prop)
    intro r hr; have := hr.1; positivity
  have he : (∫ r in Icc 0 (b^2), f r) =
      ∫ x in Icc 0 b, 2*x*exp (t*phase q x)/(1+scale t*x^2) := by
    have h' := square_substitution le_rfl hb.1 f
    rw [zero_pow (by decide : 2 ≠ 0)] at h'
    rw [h']
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    dsimp only [f]
    rw [sqrt_sq hx.1, mul_div_assoc]
  refine ⟨?_,he,?_, fun _ _ hx ↦ phase_slope hx⟩
  · rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ airyWeight_nonneg _ _ _)
      (hf.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact (positive_weight_comparison ht hr.1 q (h _ (mul_nonneg hsc.le hr.1)).2).2
  · change (∫ r in Icc 0 (b^2), f r) ≤ _
    rw [he, ← integral_const_mul]
    have hg : Continuous g := by unfold g phase; fun_prop
    have hi : Continuous (fun x ↦ 2*x*exp (t*phase q x)/(1+scale t*x^2)) := by
      apply Continuous.div (by unfold phase; fun_prop) (by fun_prop)
      intro; positivity
    apply setIntegral_mono_on hi.integrableOn_Icc
      (hg.integrableOn_Icc.const_mul _) measurableSet_Icc
    intro x _
    dsimp only [g]
    rw [← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (jacobian_bound ht x) (exp_pos _).le


/-- On the small-cutoff interval the phase gap dominates q(b²-x²)/2.
This factorization integrates the derivative bound in note 3 exactly. -/
theorem eq2_23Corrected_checked : eq2_23Corrected := by
  intro q t b hq ht hb
  have gap (x : ℝ) (hx : x ∈ Icc 0 b) :
      q/2*(b-x)^2 ≤ q/2*(b^2-x^2) ∧ q/2*(b^2-x^2) ≤ phase q b - phase q x := by
    have h₁ := sub_nonneg.mpr hx.2
    have h₂ : 0 ≤ q-4*b := by linarith [hb.2]
    have h₃ := hx.1
    have h₄ := hb.1
    constructor
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [mul_nonneg h₃ h₁]
    · apply sub_nonneg.mp
      rw [show phase q b - phase q x - q/2*(b^2-x^2) =
        (b-x)*((q-4*b)*(b+x)/2 + 2/3*(b-x)*(b+2*x)) by unfold phase; ring]
      positivity
  refine ⟨gap, ?_, ?_⟩
  · let g := fun u : ℝ ↦ exp (-(q*t/2)*u^2)
    have hi : Integrable g := integrable_exp_neg_mul_sq (by positivity)
    have hsub : (∫ x in Icc 0 b, g (b-x)) = ∫ u in Icc 0 b, g u := by
      rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hb.1, ← intervalIntegral.integral_of_le hb.1,
        intervalIntegral.integral_comp_sub_left g b, sub_self, sub_zero]
    calc
      _ ≤ ∫ x in Icc 0 b, exp (t*phase q b) * g (b-x) := by
        have hc : Continuous (fun x ↦ exp (t*phase q x)) := by unfold phase; fun_prop
        refine setIntegral_mono_on hc.integrableOn_Icc
          (((integrable_comp_sub_left g b).mpr hi).const_mul _).integrableOn
          measurableSet_Icc (fun x hx ↦ ?_)
        rw [show g (b-x) = exp (-(q*t/2)*(b-x)^2) from rfl, ← exp_add, exp_le_exp]
        have h := gap x hx
        linarith only [mul_le_mul_of_nonneg_left (h.1.trans h.2) ht.le]
      _ = exp (t*phase q b) * ∫ u in Icc 0 b, g u := by rw [integral_const_mul, hsub]
      _ ≤ _ := by
        rw [← integral_Ici_eq_integral_Ioi]
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        exact setIntegral_mono_set hi.integrableOn (Eventually.of_forall fun _ ↦ (exp_pos _).le)
          (Eventually.of_forall fun _ hx ↦ hx.1)
  · rw [integral_gaussian_Ioi, mul_comm]
    congr 1
    symm
    apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [div_pow, sq_sqrt (by positivity)]
    field_simp

end KPZLDP
