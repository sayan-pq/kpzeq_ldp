module

public import KPZLDP.Shift
public import HalfSpaceKPZ.Polymer.FullSpaceAiryLimit
import all HalfSpaceKPZ.Polymer.GumbelSmoothing

/-! Removing Gumbel smoothing at each real threshold in (1.3).
The estimates come from hskpz_bulk's proof of weak convergence. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

open ProbabilityTheory HalfSpaceKPZ.Polymer

theorem cdf_of_smoothing {κ : ℝ → ℝ} (hk : Tendsto κ atTop atTop)
    (μ : ℝ → Measure ℝ) [∀ t, IsProbabilityMeasure (μ t)]
    (h : ∀ s : ℝ, Tendsto (fun t ↦ gumbelSmoothedCDF (μ t) (κ t) s) atTop
      (𝓝 (airyFredholmFunction s))) (z : ℝ) :
    Tendsto (fun t ↦ cdf (μ t) z) atTop (𝓝 (airyFredholmFunction z)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hc := (continuous_airyFredholmFunction.continuousAt (x := z)).tendsto
    obtain ⟨x, hx, hx'⟩ := ((show ∀ᶠ x in 𝓝[<] z, x < z from self_mem_nhdsWithin).and
      ((hc.mono_left nhdsWithin_le_nhds).eventually_const_lt ha)).exists
    have hd := sub_pos.mpr hx
    have hzero : Tendsto (fun t ↦ exp (-exp (κ t*(z-x)))) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_exp_atTop.comp (hk.atTop_mul_const hd)))
    filter_upwards [hk.eventually_ge_atTop 0,
      ((h x).sub hzero).eventually_const_lt (by simpa using hx')] with t ht hlt
    apply hlt.trans_le
    simpa only [sub_sub_cancel] using cdf_lower_of_gumbel (μ t) (δ := z-x) (s := z) ht
  · intro b hb
    have hc := (continuous_airyFredholmFunction.continuousAt (x := z)).tendsto
    obtain ⟨x, hx, hx'⟩ := ((show ∀ᶠ x in 𝓝[>] z, z < x from self_mem_nhdsWithin).and
      ((hc.mono_left nhdsWithin_le_nhds).eventually_lt_const hb)).exists
    have hd := sub_pos.mpr hx
    have hzero : Tendsto (fun t ↦ exp (-κ t*(x-z))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_neg, neg_mul] using
        tendsto_exp_atBot.comp (hk.atTop_mul_const_of_neg (neg_neg_of_pos hd))
    have hone : Tendsto (fun t ↦ exp (-exp (-κ t*(x-z)))) atTop (𝓝 1) := by
      simpa only [neg_zero, exp_zero] using hzero.neg.rexp
    filter_upwards [hk.eventually_ge_atTop 0,
      ((h x).div hone one_ne_zero).eventually_lt_const (by simpa using hx')] with t ht hlt
    apply lt_of_le_of_lt _ hlt
    simpa only [add_sub_cancel, Pi.div_apply] using cdf_upper_of_gumbel (μ t) (δ := x-z) (s := z) ht


theorem gueLimit_of_fredholm (hf : fredholmInput) : gueLimit := by
  intro z
  let κ := fun t : ℝ ↦ t^(1/3:ℝ)
  have hk : Tendsto κ atTop atTop := tendsto_rpow_atTop (by norm_num)
  let X := fun t ω ↦ V t ω / κ t
  have hm (t : ℝ) : Measurable (X t) := by
    dsimp only [X, V, H, Z]
    split
    · exact ((Lp.stronglyMeasurable _).measurable.log.add_const _).div_const _
    · exact measurable_const
  let μ := fun t ↦ P.map (X t)
  have hg (s : ℝ) : Tendsto (fun t ↦ gumbelSmoothedCDF (μ t) (κ t) s)
      atTop (𝓝 (airyFredholmFunction s)) := by
    apply ((tendsto_airyCrossoverFredholm s).comp hk).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have hkt : 0 < κ t := by unfold κ; positivity
    dsimp only [Function.comp_def, μ, gumbelSmoothedCDF]
    rw [crossover_det, ← show laplace P (U t) (exp (-κ t*s)) =
      gramFredholmDet halfLine (airyRealLaplaceKernel (κ t) (exp (-κ t*s))) from
        (hf _ t (exp_pos _) ht).1, integral_map (hm t).aemeasurable (by fun_prop)]
    apply integral_congr_ae
    filter_upwards [positiveSHE_checked (2*t) 0 (by positivity)] with ω hω
    dsimp only [X, V, H, U]
    rw [mul_sub, mul_div_cancel₀ _ hkt.ne', sub_eq_add_neg, exp_add, exp_add, exp_log hω,
      neg_mul, neg_mul]
    ring_nf
  refine (cdf_of_smoothing hk μ hg z).congr fun t ↦ ?_
  dsimp only [μ]
  rw [cdf_eq_real, Measure.real, Measure.map_apply (hm t) measurableSet_Iic]
  rfl

end KPZLDP
