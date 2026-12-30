module

public import KPZLDP.Tilt

/-! The strict-tail convention in (1.5) and the two limits at arbitrary spatial points. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real HalfSpaceKPZ.Polymer
open scoped Topology ENNReal
namespace KPZLDP

open HalfSpaceKPZ

theorem strict_of_closed (hb : theorem1_2b) : strictUpperTail := by
  intro y hy
  apply LogLimit.of_bounds
  · intro δ hδ
    filter_upwards [(hb y hy).upper δ hδ] with t h
    apply le_trans _ h
    refine measureReal_mono ?_
    intro η hη
    exact (show t*y < V t η from hη).le
  · intro δ hδ
    have hc : ContinuousAt (fun z ↦ -rate z) y := by
      unfold rate
      fun_prop (disch := positivity)
    obtain ⟨z,hyz,hz⟩ := (eventually_mem_nhdsWithin.and
      ((hc.continuousWithinAt (s := Ioi y)).tendsto.eventually
        (lt_mem_nhds (sub_lt_self _ (half_pos hδ))))).exists
    have hyz' := mem_Ioi.mp hyz
    filter_upwards [(hb z (hy.trans hyz')).lower _ (half_pos hδ), eventually_gt_atTop 0]
      with t h ht
    refine le_trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ ht.le))
      (h.trans (measureReal_mono ?_))
    · linarith
    · exact fun η hη ↦ lt_of_lt_of_le (mul_lt_mul_of_pos_left hyz' ht) hη

private theorem measurable_Z (t x : ℝ) (ht : 0 < t) : Measurable (Z t x) := by
  rw [show Z t x = ⇑(fullSHEKernel 0 0 t x ht) by funext η; simp only [Z, dite_eq_left ht]]
  exact (Lp.stronglyMeasurable _).measurable

private theorem shift_integral {t : ℝ} (ht : 0 < t) (x : ℝ) (f : ℝ → ℝ)
    (hf : Measurable f) :
    (∫ η, f (Z (2*t) 0 η) ∂P) = ∫ η, f (Z (2*t) x η * exp (x^2/(4*t))) ∂P := by
  have h := measurable_Z (2*t) 0 (by positivity)
  have h' := (measurable_Z (2*t) x (by positivity)).mul_const (exp (x^2/(4*t)))
  rw [← integral_map h.aemeasurable hf.aestronglyMeasurable, spatialLaw_checked t x ht,
    integral_map h'.aemeasurable hf.aestronglyMeasurable]

private theorem log_shift {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ∀ᵐ η ∂P, log (Z (2*t) x η * exp (x^2/(4*t))) = H (2*t) x η + x^2/(4*t) := by
  filter_upwards [positiveSHE_checked (2*t) x (by positivity)] with η hη
  rw [log_mul hη.ne' (exp_pos _).ne', log_exp, H]

private theorem LogLimit.transfer {f g : ℝ → ℝ} {a : ℝ} (hf : LogLimit f a)
    (he : ∀ t, 0 < t → f t = g t) : LogLimit g a := by
  constructor
  · filter_upwards [hf.1, eventually_gt_atTop 0] with t h ht
    rwa [← he t ht]
  · apply hf.2.congr'
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [he t ht]

theorem spatial_of_main (h : theorem1_2) : remark1_3 := by
  refine ⟨spatialLaw_checked, fun x _ ↦ ⟨?_,?_⟩⟩
  · intro p hp
    constructor
    · apply (h.1 p hp).1.transfer
      intro t ht
      refine (shift_integral ht x (fun z ↦ exp (p*(log z+t/12))) (by fun_prop)).trans ?_
      apply integral_congr_ae
      filter_upwards [log_shift ht x] with η he
      rw [he]
    · apply (h.1 p hp).2.transfer
      intro t ht
      exact shift_integral ht x (fun z ↦ (z*exp (t/12))^p) (by fun_prop)
  · intro y hy
    apply (h.2 y hy).transfer
    intro t ht
    let D := {z : ℝ | t*y ≤ log z + t/12}
    have hm : MeasurableSet D := measurableSet_le measurable_const (measurable_log.add_const _)
    have h0 := measurable_Z (2*t) 0 (by positivity)
    have hx := (measurable_Z (2*t) x (by positivity)).mul_const (exp (x^2/(4*t)))
    have he := congrArg (fun μ : Measure ℝ ↦ μ D) (spatialLaw_checked t x ht)
    simp only [Measure.map_apply h0 hm, Measure.map_apply hx hm] at he
    refine (congrArg ENNReal.toReal he).trans ?_
    apply measureReal_congr
    filter_upwards [log_shift ht x] with η hη
    simp only [mem_preimage, D, mem_ofPred_eq, hη]

end KPZLDP
