module

public import KPZLDP.Main
import all KPZLDP.Reductions

/-! The smoothing heuristic in §1 as a consequence of §5 and the exterior estimates. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

namespace Proxy

/-- Retain the first exterior trace and bound the rest by a geometric series. -/
theorem error {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hu : |trK 0 s t| ≤ 1/2) :
    |-series t s - trK 0 s t| ≤ 2 * |trK 0 s t|^2 := by
  have hh := (hasSum_nat_add_iff' 1).mpr (fredholm_series hs.le ht).summable.hasSum
  change HasSum _ (series t s - _) at hh
  rw [Finset.sum_range_one, show seriesTerm t 0 s = -trK 0 s t by
    simp [seriesTerm, Exterior.first]] at hh
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (|trK 0 s t|^2)
  have h := hh.neg.norm_le_of_bounded hg (fun i ↦ by
    simp only [seriesTerm, norm_neg, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul]
    refine (wedge_bound hs.le ht (i+1+1)).trans ?_
    have hf : 1 ≤ ((i+1+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
    apply (div_le_self (by positivity) hf).trans
    rw [show i+1+1 = 2+i by omega, pow_add]
    gcongr)
  rw [Real.norm_eq_abs, sub_neg_eq_add, neg_add, ← sub_eq_add_neg] at h
  norm_num at h
  rwa [mul_comm, sq_abs]

/-- A tail threshold gives a uniform pointwise lower bound on the smoothed test. -/
theorem damp {u v : ℝ} (hu : u ≤ 0) (hv : u ≤ v) :
    exp u / 2 ≤ 1 - exp (-exp v) := by
  have he := exp_le_one_iff.mpr hu
  have hp := exp_pos u
  have hi : exp (-exp v) ≤ (exp u + 1)⁻¹ := by
    rw [exp_neg]
    exact inv_anti₀ (by positivity) ((add_le_add_left (exp_le_exp.mpr hv) 1).trans (add_one_le_exp _))
  apply le_trans _ (sub_le_sub_left hi 1)
  rw [le_sub_comm, ← one_div, div_le_iff₀ (by positivity)]
  nlinarith

theorem lower {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    tail x t * (exp (min (x-y) 0 * t) / 2) ≤ -series t (exp (-t*y)) := by
  have hm : Measurable (V t) := by
    have ht' : 0 < 2*t := by positivity
    unfold V H
    simp only [Z, dite_eq_left ht']
    exact (Lp.stronglyMeasurable _).measurable.log.add_const _
  have hi : Integrable (smoothed t y) P := by
    refine (integrable_const (μ := P) (1 : ℝ)).mono' (by unfold smoothed; fun_prop) ?_
    exact Eventually.of_forall fun η ↦ by
      rw [Real.norm_eq_abs, smoothed, abs_of_pos (exp_pos _), exp_le_one_iff]
      exact neg_nonpos.mpr (exp_pos _).le
  have hs : MeasurableSet {ω | t*x ≤ V t ω} := measurableSet_le measurable_const hm
  have he := (smoothedIdentities_checked t y ht).2.tsum_eq
  rw [tsum_neg] at he
  rw [series, he, tail, ← smul_eq_mul, ← integral_indicator_const _ hs]
  apply integral_mono ((integrable_const _).indicator hs) ((integrable_const _).sub hi)
  intro ω
  by_cases hω : t*x ≤ V t ω
  · rw [indicator_of_mem hω]
    exact damp (mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _) ht.le)
      (by nlinarith [mul_le_mul_of_nonneg_right (min_le_left (x-y) 0) ht.le])
  · rw [indicator_of_notMem hω]
    exact sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (exp_pos _).le))

theorem sharp {y : ℝ} (hy : 0 < y) :
    ∃ x : ℝ, 0 < x ∧ min (x-y) 0 - rate x = proxyRate y := by
  by_cases h : y ≤ 1/4
  · exact ⟨y, hy, by rw [proxyRate, ite_eq_left h]; simp⟩
  refine ⟨1/4, by norm_num, ?_⟩
  rw [proxyRate, ite_eq_right h, min_eq_left (by linarith), rate_sqrt (by norm_num),
    show √(1/4:ℝ) = 1/2 from (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)]
  ring

theorem lower_rate {y : ℝ} (hy : 0 < y) :
    LowerRate (fun t ↦ -series t (exp (-t*y))) (proxyRate y) := by
  obtain ⟨x,hx,he⟩ := sharp hy
  intro δ hδ
  have ha := (scaledRate (by norm_num : (0:ℝ) < 1/2) 0 (min (x-y) 0)).lower _ (half_pos hδ)
  filter_upwards [ha, ldpLower_checked x hx _ (half_pos hδ), eventually_gt_atTop 0]
    with t h₁ h₂ ht
  apply le_trans _ (lower ht x y)
  rw [← he, show (min (x-y) 0 - rate x - δ)*t =
    (-rate x - δ/2)*t + (min (x-y) 0 - δ/2)*t by ring, exp_add]
  exact mul_le_mul h₂ (by simpa [div_eq_inv_mul] using h₁) (exp_pos _).le measureReal_nonneg

theorem trace_estimate {y : ℝ} (hy : 0 < y) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      |trK 0 (exp (-t*y)) t| ≤ C*exp (proxyRate y*t) := by
  obtain ⟨C,hC,h⟩ := lemma4_1_checked 1 one_pos
  refine ⟨C,hC,?_⟩
  have he : phase 1 (min (√y) (1/2)) - y = proxyRate y := by
    unfold proxyRate
    split_ifs with h'
    · rw [min_eq_left (sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩), phase, sq_sqrt hy.le,
        rate_sqrt hy]; ring
    · rw [min_eq_right ((le_sqrt (by norm_num) hy.le).mpr (by linarith)), phase]; ring
  filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
  have hb := (h (ENNReal.ofReal y) t ht 1 one_pos).1
  simp only [laplaceParam, traceEnvelope, peakTo, ENNReal.ofReal_ne_top, ite_false,
    ENNReal.toReal_ofReal hy.le] at hb
  rw [← he, show (phase 1 (min (√y) (1/2)) - y)*t =
    t*phase 1 (min (√y) (1/2)) - t*y by ring]
  exact hb

theorem decay {y : ℝ} (hy : 0 < y) :
    Tendsto (fun t ↦ |trK 0 (exp (-t*y)) t|) atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := trace_estimate hy
  have hneg : proxyRate y < 0 := by
    unfold proxyRate rate
    split_ifs
    · exact neg_neg_of_pos (by positivity)
    · linarith
  have he : Tendsto (fun t ↦ exp (proxyRate y*t)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun t ↦ C*exp (proxyRate y*t)) atTop (𝓝 0) by
      simpa using he.const_mul C) (Eventually.of_forall fun _ ↦ abs_nonneg _) h

end Proxy

theorem proxyAsymptotic_checked : proxyAsymptotic := by
  intro y hy
  have hd := Proxy.decay hy
  have he := (hd.eventually_le_const (show (0:ℝ) < 1/2 by norm_num)).and
    (eventually_gt_atTop (0:ℝ))
  have hl : LogLimit (fun t ↦ -series t (exp (-t*y))) (proxyRate y) := by
    refine LogLimit.of_bounds ?_ (Proxy.lower_rate hy)
    obtain ⟨C,hC,hb⟩ := Proxy.trace_estimate hy
    intro δ hδ
    have hu := (scaledRate (show 0 < 2*C by positivity) 0 (proxyRate y)).upper _ hδ
    filter_upwards [hu,hb,he] with t ht h₁ h₂
    simp only [rpow_zero,mul_one] at ht
    apply le_trans _ ht
    have h₃ := (abs_le.mp (Proxy.error (exp_pos _) h₂.2 h₂.1)).2
    have h₄ := mul_le_mul_of_nonneg_right h₂.1 (abs_nonneg (trK 0 (exp (-t*y)) t))
    nlinarith [le_abs_self (trK 0 (exp (-t*y)) t)]
  refine ⟨hl, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun t ↦ 2*|trK 0 (exp (-t*y)) t|) atTop (𝓝 0) by
      simpa using hd.const_mul 2) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hl.1, he] with t hp ht
  have herr := Proxy.error (exp_pos _) ht.2 ht.1
  have hn : trK 0 (exp (-t*y)) t ≠ 0 := by
    intro h
    simp only [h,abs_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at herr
    exact hp.not_ge ((le_abs_self _).trans herr)
  rw [Real.norm_eq_abs, div_sub_one hn, abs_div, div_le_iff₀ (abs_pos.mpr hn)]
  rwa [mul_assoc, ← sq]

end KPZLDP
