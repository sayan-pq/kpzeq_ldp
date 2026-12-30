module

public import KPZLDP.Reductions

/-! Section 5. Exponential tilting, its two complementary events, and the large-deviation lower bound. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real HalfSpaceKPZ.Polymer
open scoped Topology ENNReal
namespace KPZLDP

open HalfSpaceKPZ

private theorem measurable_V (t : ℝ) (ht : 0 < t) : Measurable (V t) := by
  have h : 0 < 2*t := by positivity
  have hz : Measurable (Z (2*t) 0) := by
    simpa only [show Z (2*t) 0 = ⇑(fullSHEKernel 0 0 (2*t) 0 h) by
      funext η; simp only [Z, dite_eq_left h]] using
        (Lp.stronglyMeasurable (fullSHEKernel 0 0 (2*t) 0 h)).measurable
  exact (measurable_log.comp hz).add_const _

private def restrictedWeight (q t : ℝ) (D : Set ℝ) :=
  (V t ⁻¹' D).indicator (fun η ↦ exp (q * V t η))

private theorem tilt_eq (q t : ℝ) (D : Set ℝ) :
    tilted q t D = (∫ η, restrictedWeight q t D η ∂P) / mgf q t := by
  unfold tilted tiltedIntegral
  congr 1
  apply integral_congr_ae
  filter_upwards with η
  by_cases h : V t η ∈ D <;> simp [restrictedWeight, indicator, h]

private theorem saddle_pos {y ε : ℝ} (hy : 0 < y) (he : 0 < ε) : 0 < saddle y ε := by
  unfold saddle
  positivity

theorem eq5_2_checked : eq5_2 := by
  intro y ε t hy he ht
  let q := saddle y ε
  have hq := saddle_pos hy he
  have hm : 0 < mgf q t := ProbabilityTheory.mgf_pos (mgf_integrable hq ht)
  have hV := measurable_V t ht
  let D := Ici (t*y)
  let J := Icc (t*y) (t*(y+2*ε))
  let f := (V t ⁻¹' D).indicator (fun _ ↦ (1 : ℝ))
  have hf : Integrable f P := (integrable_const _).indicator (hV measurableSet_Ici)
  have htail : tail y t = ∫ η, f η ∂P := (integral_indicator_one (hV measurableSet_Ici)).symm
  constructor
  · rw [htail, tiltedIntegral, div_mul_cancel₀ _ hm.ne']
    apply integral_congr_ae
    filter_upwards with η
    by_cases h : t*y ≤ V t η
    · simp [f, D, indicator, h, ← exp_add]
    · simp [f, D, indicator, h]
  · rw [window, tilt_eq, htail, mul_assoc, mul_div_cancel₀ _ hm.ne', ← integral_const_mul]
    apply integral_mono (((mgf_integrable hq ht).indicator (hV measurableSet_Icc)).const_mul _) hf
    intro η
    change exp _ * restrictedWeight q t J η ≤ f η
    by_cases h : V t η ∈ J
    · have h' : V t η ∈ D := h.1
      rw [restrictedWeight, indicator_of_mem (show η ∈ V t ⁻¹' J from h),
        show f η = 1 from indicator_of_mem (show η ∈ V t ⁻¹' D from h') _, ← exp_add,
        exp_le_one_iff]
      change -t*q*(y+2*ε) + q * V t η ≤ 0
      nlinarith only [mul_le_mul_of_nonneg_left h.2 hq.le]
    · rw [restrictedWeight, indicator_of_notMem (show η ∉ V t ⁻¹' J from h), mul_zero]
      exact indicator_nonneg (fun _ _ ↦ zero_le_one) _

private theorem tilt_shift (q t z : ℝ) :
    tiltedIntegral q t (fun v ↦ exp (z*v)) = mgf (q+z) t / mgf q t := by
  unfold tiltedIntegral mgf
  congr 1
  apply integral_congr_ae
  filter_upwards with η
  rw [← exp_add, add_mul, add_comm]

private theorem tilt_markov {q t z a : ℝ} (hq : 0 < q) (ht : 0 < t) (hz : 0 < q+z)
    {D : Set ℝ} (hD : MeasurableSet D) (h : ∀ x ∈ D, 0 ≤ a + z*x) :
    tilted q t D ≤ exp a * tiltedIntegral q t (fun v ↦ exp (z*v)) := by
  have hm : 0 < mgf q t := ProbabilityTheory.mgf_pos (mgf_integrable hq ht)
  rw [tilt_eq, tilt_shift, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hm.le
  rw [mgf, ← integral_const_mul]
  refine integral_mono ((mgf_integrable hq ht).indicator (measurable_V t ht hD))
    ((mgf_integrable hz ht).const_mul _) ?_
  intro η
  dsimp only [restrictedWeight]
  rw [← exp_add]
  by_cases hh : V t η ∈ D
  · rw [indicator_of_mem (show η ∈ V t ⁻¹' D from hh), exp_le_exp]
    linarith [h _ hh]
  · rw [indicator_of_notMem (show η ∉ V t ⁻¹' D from hh)]
    exact (exp_pos _).le

theorem tiltedTails_checked : tiltedTails := by
  intro y ε t hy he ht q z hz
  have hq : 0 < q := saddle_pos hy he
  refine ⟨tilt_markov hq ht (show 0 < q + -z by linarith [hz.2]) measurableSet_Iio ?_,
    tilt_shift q t (-z), tilt_markov hq ht (add_pos hq hz.1) measurableSet_Ioi ?_, tilt_shift q t z⟩
  · intro x hx
    nlinarith only [mul_lt_mul_of_pos_left (mem_Iio.mp hx) hz.1]
  · intro x hx
    nlinarith only [mul_lt_mul_of_pos_left (mem_Ioi.mp hx) hz.1]

private theorem tilt_partition {y ε t : ℝ} (hy : 0 < y) (he : 0 < ε) (ht : 0 < t) :
    window y ε t = 1 - tilted (saddle y ε) t (Iio (t*y)) -
      tilted (saddle y ε) t (Ioi (t*(y+2*ε))) := by
  let q := saddle y ε
  have hint := mgf_integrable (saddle_pos hy he) ht
  have hm : 0 < mgf q t := ProbabilityTheory.mgf_pos hint
  have hV := measurable_V t ht
  have hi (D : Set ℝ) (hD : MeasurableSet D) : Integrable (restrictedWeight q t D) P :=
    hint.indicator (hV hD)
  have hle : t*y ≤ t*(y+2*ε) := by nlinarith
  rw [window, tilt_eq, tilt_eq, tilt_eq, ← div_self hm.ne', ← sub_div, ← sub_div]
  congr 1
  have hsub : Integrable (fun η ↦ exp (saddle y ε * V t η) -
      restrictedWeight q t (Iio (t*y)) η) P := hint.sub (hi _ measurableSet_Iio)
  rw [mgf, ← integral_sub hint (hi _ measurableSet_Iio),
    ← integral_sub hsub (hi _ measurableSet_Ioi)]
  apply integral_congr_ae
  filter_upwards with η
  rcases lt_or_ge (V t η) (t*y) with hl | hl
  · simp [q, restrictedWeight, indicator, hl, not_le.mpr hl, not_lt.mpr (hl.le.trans hle)]
  rcases le_or_gt (V t η) (t*(y+2*ε)) with hr | hr
  · simp [restrictedWeight, indicator, hl, hr, not_lt.mpr hl, not_lt.mpr hr]
  · simp [q, restrictedWeight, indicator, not_le.mpr hr, not_lt.mpr hl, hr]


private theorem tiltedRate (hm : theorem1_2a) {a p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {f : ℝ → ℝ} (h : ∀ t : ℝ, 0 < t → f t ≤ exp (a*t)*(mgf p t / mgf q t)) :
    UpperRate f (a + growth p - growth q) := by
  intro δ hδ
  filter_upwards [(hm p hp).1.upper _ (half_pos hδ), (hm q hq).1.lower _ (half_pos hδ),
    eventually_gt_atTop (0 : ℝ)] with t hu hl ht
  refine (h t ht).trans ?_
  rw [show (a + growth p - growth q + δ)*t =
    a*t + ((growth p + δ/2)*t - (growth q - δ/2)*t) by ring, exp_add, exp_sub]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  exact div_le_div₀ (exp_pos _).le hu (exp_pos _) hl

theorem left_of_moments (hm : theorem1_2a) : eq5_3 := by
  intro y ε hy he z hz
  apply tiltedRate hm (sub_pos.mpr hz.2) (saddle_pos hy he)
  intro t ht
  obtain ⟨h₁,h₂,_⟩ := tiltedTails_checked y ε t hy he ht z hz
  rw [h₂, show z*t*y = y*z*t by ring] at h₁
  exact h₁

theorem right_of_moments (hm : theorem1_2a) : eq5_4 := by
  intro y ε hy he z hz
  apply tiltedRate hm (add_pos (saddle_pos hy he) hz.1) (saddle_pos hy he)
  intro t ht
  obtain ⟨_,_,h₁,h₂⟩ := tiltedTails_checked y ε t hy he ht z hz
  rw [h₂, show -z*t*(y+2*ε) = -(y+2*ε)*z*t by ring] at h₁
  exact h₁

theorem negativeExponents_checked : negativeExponents := by
  intro y ε hy he
  let q := saddle y ε
  have hq : 0 < q := saddle_pos hy he
  have hq2 : q^2 = 4*(y+ε) := by
    unfold q saddle
    rw [mul_pow, sq_sqrt (by positivity)]
    ring
  let z := min (q/2) (ε/q)
  have hz : 0 < z := by unfold z; positivity
  have hzq : z < q := (min_le_left _ _).trans_lt (half_lt_self hq)
  have hsmall : z*q ≤ ε := (le_div_iff₀ hq).mp (min_le_right _ _)
  have hr : z^2 < z*q := by nlinarith
  refine ⟨z, ⟨hz,hzq⟩, ?_, ?_⟩
  · change y*z + (q-z)^3/12 - q^3/12 < 0
    rw [show y*z + (q-z)^3/12 - q^3/12 = z*(y-q^2/4+q*z/4-z^2/12) by ring]
    exact mul_neg_of_pos_of_neg hz (by nlinarith)
  · change -(y+2*ε)*z + (q+z)^3/12 - q^3/12 < 0
    rw [show -(y+2*ε)*z + (q+z)^3/12 - q^3/12 = z*(-(y+2*ε)+q^2/4+q*z/4+z^2/12) by ring]
    exact mul_neg_of_pos_of_neg hz (by nlinarith)

private theorem exp_decay {a : ℝ} (ha : a < 0) :
    Tendsto (fun t : ℝ ↦ exp (a*t)) atTop (𝓝 0) := by
  simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (-a) (neg_pos.mpr ha)

private theorem tilt_vanish {a q : ℝ} {D : ℝ → Set ℝ} (ha : a < 0)
    (h : UpperRate (fun t ↦ tilted q t (D t)) a) :
    Tendsto (fun t ↦ tilted q t (D t)) atTop (𝓝 0) := by
  have hneg : a + -a/2 < 0 := by linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (exp_decay hneg) ?_ (h _ (half_pos (neg_pos.mpr ha)))
  filter_upwards with t
  rw [tilt_eq]
  exact div_nonneg (integral_nonneg (indicator_nonneg (fun _ _ ↦ (exp_pos _).le)))
    (integral_nonneg fun _ ↦ (exp_pos _).le)

theorem concentration_of_tails (hl : eq5_3) (hr : eq5_4) : tiltedConcentration := by
  intro y ε hy he
  obtain ⟨z,hz,h₁,h₂⟩ := negativeExponents_checked y ε hy he
  have hleft := tilt_vanish (D := fun t ↦ Iio (t*y)) h₁ (hl y ε hy he z hz)
  have hright := tilt_vanish (D := fun t ↦ Ioi (t*(y+2*ε))) h₂ (hr y ε hy he z hz)
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hleft).sub hright
  rw [sub_zero, sub_zero] at h
  exact h.congr' ((eventually_gt_atTop 0).mono fun t ht ↦ (tilt_partition hy he ht).symm)

theorem slack_of_concentration (hw : tiltedConcentration) (hm : theorem1_2a) : lowerWithSlack := by
  intro y ε hy he q
  have hq : 0 < q := saddle_pos hy he
  constructor
  · rw [rate_sqrt (add_pos hy he)]
    unfold q growth saddle
    nlinarith [congrArg (fun x ↦ √(y+ε) * x) (sq_sqrt (add_pos hy he).le)]
  intro δ hδ
  have hsmall := (exp_decay (neg_neg_of_pos (half_pos hδ))).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num))
  filter_upwards [hsmall, (hw y ε hy he).eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)),
    (hm q hq).1.lower _ (half_pos hδ), eventually_gt_atTop (0 : ℝ)] with t hs hwin hl ht
  apply le_trans _ (eq5_2_checked y ε t hy he ht).2
  rw [show (-q*(y+2*ε)+growth q-δ)*t =
    (-t*q*(y+2*ε)+(growth q-δ/2)*t)+(-(δ/2))*t by ring, exp_add, exp_add]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hl (exp_pos _).le)
    (hs.le.trans hwin.le) (exp_pos _).le (mul_nonneg (exp_pos _).le ((exp_pos _).le.trans hl))

theorem lower_of_slack (hs : lowerWithSlack) : ldpLower := by
  intro y hy δ hδ
  have hc : ContinuousAt (fun ε : ℝ ↦ -rate (y+ε) - 2*ε*√(y+ε)) 0 := by
    unfold rate
    fun_prop (disch := positivity)
  have ht : Tendsto (fun ε : ℝ ↦ -rate (y+ε) - 2*ε*√(y+ε)) (𝓝[>] 0) (𝓝 (-rate y)) := by
    simpa using hc.continuousWithinAt (s := Ioi 0) |>.tendsto
  obtain ⟨ε,hε,h⟩ := (eventually_mem_nhdsWithin.and
    (ht.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hδ))))).exists
  obtain ⟨he,hl⟩ := hs y ε hy hε
  rw [he] at hl
  filter_upwards [hl _ (half_pos hδ), eventually_gt_atTop (0 : ℝ)] with t hlo ht'
  exact le_trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) ht'.le)) hlo

theorem ldp_of_moments (hm : theorem1_2a) : theorem1_2b :=
  limit_of_bounds (upper_of_eq5_1 (eq5_1_of_moments hm))
    (lower_of_slack (slack_of_concentration
      (concentration_of_tails (left_of_moments hm) (right_of_moments hm)) hm))

theorem main_of_parts (ha : theorem1_2a) (hb : theorem1_2b) : theorem1_2 := ⟨ha,hb⟩

theorem main_of_star (star : theorem1_2aStar) : theorem1_2 :=
  main_of_parts (moments_of_star star) (ldp_of_moments (moments_of_star star))

end KPZLDP
