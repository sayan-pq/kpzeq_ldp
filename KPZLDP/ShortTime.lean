module

public import KPZLDP.ExteriorProduct

/-! Short-time estimates at s = 1 used to test the literal product in (4.19). -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

open HalfSpaceKPZ.Polymer
namespace ShortTime
variable {s t : ℝ}

theorem row_nonneg (hs : 0 ≤ s) (t r : ℝ) : 0 ≤ jetRow 0 s t r := by
  simp only [jetRow,vJet,ite_true,v]
  exact mul_nonneg (by positivity) (Phi_nonneg _)

theorem continuous_trace (ht : 0 < t) (n : ℕ) :
    ContinuousOn (fun u ↦ trK n u t) (Icc 0 1) :=
  fun _ hu ↦ (trK_deriv hu.1 ht n).continuousWithinAt.mono Icc_subset_Ici_self

theorem trace_nonneg (hs : 0 ≤ s) (ht : 0 < t) : 0 ≤ trK 0 s t := by
  rw [(diagonal_formula hs ht 0).2]
  exact mul_nonneg (scale_pos ht).le (integral_nonneg (row_nonneg hs _))

theorem large (M : ℝ) : ∃ t : ℝ, 0 < t ∧ M ≤ trK 0 1 t := by
  let c := Φ 0 / (1+exp 1)
  have hc : 0 < c := div_pos (Contour.Phi_pos _) (by positivity)
  let u := c / (|M|+1)
  have hu : 0 < u := by unfold u; positivity
  let t := u^3
  have ht : 0 < t := by unfold t; positivity
  have hs : scale t = u^2 := by
    rw [scale, show t = u^3 from rfl, ← Real.rpow_natCast_mul hu.le]
    norm_num
  refine ⟨t, ht, ?_⟩
  rw [(diagonal_formula zero_le_one ht 0).2]
  have hl : (∫ _ : ℝ in Icc (-t⁻¹) 0, c) ≤ ∫ r, jetRow 0 1 t r := by
    have hi := jetRow_integrable zero_le_one ht 0
    refine le_trans ?_ (setIntegral_le_integral (s := Icc (-t⁻¹) 0) hi
      (Eventually.of_forall (row_nonneg zero_le_one t)))
    apply setIntegral_mono_on (integrableOn_const (by simp)) hi.integrableOn measurableSet_Icc
    intro r hr
    have hr' : scale t*r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (scale_pos ht).le hr.2
    have hΦ : Φ 0 ≤ Φ (scale t*r) :=
      setIntegral_mono_set (airyPrimitive_checked _).1
        (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall fun _ h ↦ hr'.trans h)
    have hr₁ : -r*t ≤ 1 := by
      rw [← le_div_iff₀ ht, one_div]; linarith [hr.1]
    simp only [jetRow,vJet,ite_true,v,one_div,inv_mul_eq_div,c]
    exact div_le_div₀ (Phi_nonneg _) hΦ (by positivity) (by gcongr)
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by simp [ht.le]), smul_eq_mul, zero_sub,
    neg_neg] at hl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (scale_pos ht).le)
  rw [hs]
  calc
    _ ≤ |M|+1 := by linarith [le_abs_self M]
    _ = _ := by unfold t u; field_simp

theorem quarter (hs : s ∈ Icc 0 1) (ht : 0 < t) (hT : 2*airyTail 0 ≤ trK 0 1 t) :
    trK 0 s t ≤ (3/4+s/4) * trK 0 1 t := by
  let w := fun r ↦ jetRow 0 1 t r - jetRow 0 s t r
  have hs' := hs.1
  have hw : Integrable w := (jetRow_integrable zero_le_one ht 0).sub (jetRow_integrable hs' ht 0)
  have hd (r : ℝ) : w r = ((1-s)*exp (-r*t)/(s+exp (-r*t))) * jetRow 0 1 t r := by
    simp only [w,jetRow,vJet,ite_true,v]
    field_simp
    ring
  have hn := sub_nonneg.mpr hs.2
  have hb : (1-s)/2 * (∫ r in Iic 0, jetRow 0 1 t r) ≤ ∫ r, w r := by
    rw [← integral_const_mul]
    refine le_trans ?_ (setIntegral_le_integral (s := Iic 0) hw
      (Eventually.of_forall fun r ↦ by
        rw [hd]
        exact mul_nonneg (by positivity) (row_nonneg zero_le_one _ _)))
    apply setIntegral_mono_on ((jetRow_integrable zero_le_one ht 0).integrableOn.const_mul _)
      hw.integrableOn measurableSet_Iic
    intro r hr
    rw [hd]
    apply mul_le_mul_of_nonneg_right _ (row_nonneg zero_le_one _ _)
    have he : 1 ≤ exp (-r*t) := one_le_exp_iff.mpr
      (mul_nonneg (neg_nonneg.mpr (mem_Iic.mp hr)) ht.le)
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (hs.2.trans he) hn]
  have h : tracePart t 0 (Ioi 0) ≤ airyTail 0 := by
    obtain ⟨_,_,h⟩ := traceSplit_checked (t/2) (half_pos ht)
    obtain ⟨_,_,ha,he,_⟩ := h t 0 (by linarith) le_rfl
    simpa using ha.trans_eq he
  have hr : tracePart t 0 (Ioi 0) = scale t * ∫ r in Ioi 0, jetRow 0 1 t r := by
    simp only [tracePart,jetRow,vJet,ite_true,v,zero_mul,zero_sub,neg_mul,
      mul_comm t,one_div,inv_mul_eq_div]
  have he : trK 0 1 t = scale t * (∫ r in Iic 0, jetRow 0 1 t r) + tracePart t 0 (Ioi 0) := by
    rw [hr, ← mul_add, (diagonal_formula zero_le_one ht 0).2,
      ← setIntegral_union (Iic_disjoint_Ioi (le_refl (0:ℝ))) measurableSet_Ioi
        (jetRow_integrable zero_le_one ht 0).integrableOn
        (jetRow_integrable zero_le_one ht 0).integrableOn, Iic_union_Ioi, setIntegral_univ]
  have he' : scale t * (∫ r, w r) = trK 0 1 t - trK 0 s t := by
    rw [(diagonal_formula zero_le_one ht 0).2, (diagonal_formula hs' ht 0).2, ← mul_sub,
      ← integral_sub (jetRow_integrable zero_le_one ht 0) (jetRow_integrable hs' ht 0)]
  have ha := mul_le_mul_of_nonneg_left hb (scale_pos ht).le
  rw [he'] at ha
  have hi : trK 0 1 t / 2 ≤ scale t * ∫ r in Iic 0, jetRow 0 1 t r := by linarith
  linarith [mul_le_mul_of_nonneg_left hi hn]

theorem mean (ht : 0 < t) (hT : 2*airyTail 0 ≤ trK 0 1 t) :
    (∫ s in Ioo (0:ℝ) 1, |trK 0 s t|) ≤ 7/8 * trK 0 1 t := by
  let f := fun s : ℝ ↦ 3/4+s/4
  have hf : Continuous f := by fun_prop
  apply le_trans (b := ∫ s in Ioo (0:ℝ) 1, f s * trK 0 1 t)
  · refine setIntegral_mono_on ((continuous_trace ht 0).abs.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      ((hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self).mul_const _) measurableSet_Ioo ?_
    intro s hs
    rw [abs_of_nonneg (trace_nonneg hs.1.le ht)]
    exact quarter (Ioo_subset_Icc_self hs) ht hT
  · rw [integral_mul_const, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    unfold f
    rw [intervalIntegral.integral_add (intervalIntegrable_const)
      (continuous_id'.div_const 4 |>.intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_div, integral_id]
    norm_num

end ShortTime
end KPZLDP
