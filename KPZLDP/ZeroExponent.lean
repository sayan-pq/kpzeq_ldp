module

public import KPZLDP.ShortTime

/-! Consequences of the printed (4.19) as the positive exponent decreases to zero. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology ContDiff
namespace KPZLDP

namespace ShortTime

def mellin (f : ℝ → ℝ) (p : ℝ) := ∫ s in Ioo (0:ℝ) 1, s^(-p) * f s

theorem mellin_limit {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    Tendsto (mellin f) (𝓝[>] 0) (𝓝 (∫ s in Ioo (0:ℝ) 1, f s)) := by
  have hi : IntegrableOn (fun s : ℝ ↦ s^(-(1/2):ℝ)) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr (by norm_num)
  have hb := hi.mul_continuousOn_of_subset hf.abs measurableSet_Ioo isCompact_Icc Ioo_subset_Icc_self
  unfold mellin
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hb ?_
  · refine Eventually.of_forall fun p ↦ ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    exact ContinuousOn.mul (continuousOn_id.rpow_const (fun s hs ↦ Or.inl hs.1.ne'))
      (hf.mono Ioo_subset_Icc_self)
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with p hp
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (rpow_pos_of_pos hs.1 _)]
    exact mul_le_mul_of_nonneg_right
      (rpow_le_rpow_of_exponent_ge hs.1 hs.2.le (neg_le_neg hp.le)) (abs_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hc : Continuous (fun p : ℝ ↦ s^(-p) * f s) := by
      have := hs.1
      fun_prop
    simpa using hc.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto

theorem one_order {L : ℕ} {m : Orders L 1} (hm : m ∈ multi L 1) (f : ℕ → ℝ) :
    multiplicity m = 1 / ((L-1).factorial:ℝ) ∧
      ∏ i, f (m i).val = f 1 * (f 0)^(L-1) := by
  have h (i) (hi : i ∈ active m) : (m i).val = 1 := by
    have := (Finset.mem_filter.mp hi).2
    omega
  have hc : (active m).card = 1 := by
    have ha := sum_active hm
    rw [Finset.sum_congr rfl h] at ha
    simpa using ha
  constructor
  · simp [multiplicity,hc]
  · have h' : (Finset.univ.filter fun i ↦ ¬0 < (m i).val).card = L-1 := by
      have hd := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i ↦ 0 < (m i).val)
      rw [Finset.card_univ,Fintype.card_fin] at hd
      unfold active at hc
      omega
    unfold active at h
    rw [← Finset.prod_filter_mul_prod_filter_not _ (fun i ↦ 0 < (m i).val),
      Finset.prod_eq_pow_card (fun i hi ↦ congrArg f (h i hi)),
      Finset.prod_eq_pow_card (s := Finset.univ.filter fun i ↦ ¬0 < (m i).val)
        (fun i hi ↦ congrArg f (Nat.eq_zero_of_not_pos (Finset.mem_filter.mp hi).2)),
      h', show (Finset.univ.filter fun i ↦ 0 < (m i).val).card = 1 from hc,pow_one]

theorem consequence (h : eq4_19Printed) {t : ℝ} (ht : 0 < t) {L : ℕ} (hL : 2 ≤ L)
    {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    |mellin (fun s ↦ wedgeJet L 1 s t) p| ≤
      (L:ℝ) / (L-1).factorial * (mellin (fun s ↦ |trK 1 s t|) p *
        (mellin (fun s ↦ |trK 0 s t|) p)^(L-1)) := by
  have he := h p t hp.1 ht L hL
  have hn : order p = 1 := by simp [order,Nat.floor_eq_zero.mpr hp.2]
  have hf : frac p = p := by simp [frac,Nat.floor_eq_zero.mpr hp.2]
  have hg := gammaFactor_pos hp.1
  unfold BL at he
  generalize order p = n at he hn
  subst n
  simp only [weight,hf,abs_mul,abs_div,abs_pow,abs_neg,abs_one,one_pow,
    abs_of_pos hg,one_div] at he
  have he' := le_of_mul_le_mul_left he (inv_pos.mpr hg)
  refine he'.trans_eq ?_
  let f := fun n ↦ mellin (fun s ↦ |trK n s t|) p
  have hs := (multinomialSum_checked L 1 hL one_pos).1
  rw [pow_one] at hs
  calc
    _ = ∑ m ∈ multi L 1, multinomial m * (1 / ((L-1).factorial:ℝ)) *
        (f 1 * (f 0)^(L-1)) := by
      apply Finset.sum_congr rfl
      intro m hm
      obtain ⟨h₁,h₂⟩ := one_order hm f
      rw [h₁,← h₂]
      rfl
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul, hs, mul_one_div]

theorem integrate {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hd : ∀ u ∈ Ioo (0:ℝ) 1, HasDerivAt f (g u) u) :
    (∫ s in Ioo (0:ℝ) 1, g s) = f 1 - f 0 := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hf hd
    (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact hg))

theorem zero_trace (ht : 0 < t) : trK 0 0 t = 0 := by
  rw [(diagonal_formula le_rfl ht 0).2]
  simp [jetRow,vJet,v]

theorem integral_one (ht : 0 < t) : (∫ s in Ioo (0:ℝ) 1, |trK 1 s t|) = trK 0 1 t := by
  have h := integrate (continuous_trace ht 0) (continuous_trace ht 1)
    (fun u hu ↦ (trK_deriv hu.1.le ht 0).hasDerivAt (Ici_mem_nhds hu.1))
  rw [zero_trace ht, sub_zero] at h
  refine Eq.trans ?_ h
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  apply abs_of_nonneg
  rw [(diagonal_formula hs.1.le ht 1).2]
  refine mul_nonneg (scale_pos ht).le (integral_nonneg (fun r ↦ ?_))
  rw [jetRow]
  exact mul_nonneg (by simp [vJet]; positivity) (Phi_nonneg _)

theorem wedge_integral {t : ℝ} (ht : 0 < t) {L : ℕ} (hL : 0 < L)
    (hc : ContDiffOn ℝ ∞ (fun s ↦ wedgeTrace L s t) unitSegment) :
    (∫ s in Ioo (0:ℝ) 1, wedgeJet L 1 s t) = wedgeTrace L 1 t := by
  have hz : wedgeTrace L 0 t = 0 := by
    have hh := wedge_bound le_rfl ht L
    simpa [zero_trace ht,zero_pow hL.ne'] using hh
  have hg : ContinuousOn (fun s ↦ wedgeJet L 1 s t) (Icc 0 1) :=
    hc.continuousOn_iteratedDerivWithin (by simp) (uniqueDiffOn_Icc one_pos)
  have he : ∀ u ∈ Ioo (0:ℝ) 1, HasDerivAt (fun s ↦ wedgeTrace L s t) (wedgeJet L 1 u t) u := by
    intro u hu
    rw [wedgeJet, ordinary_jet _ _ hu,iteratedDeriv_one]
    exact ((hc.differentiableOn (by simp)) u (Ioo_subset_Icc_self hu)).differentiableAt
      (Icc_mem_nhds hu.1 hu.2) |>.hasDerivAt
  simpa only [hz,sub_zero] using integrate hc.continuousOn hg he

theorem coefficient_bound (h : eq4_19Printed) {t : ℝ} (ht : 0 < t)
    (hs : 2*airyTail 0 ≤ trK 0 1 t) (j : ℕ) :
    wedgeTrace (j+1) 1 t ≤ ((j:ℝ)+1) / j.factorial * (trK 0 1 t * (7/8 * trK 0 1 t)^j) := by
  rcases j.eq_zero_or_pos with rfl|hj
  · simp [Exterior.first]
  obtain ⟨e⟩ := wedgeExpansion_checked.1
  have hc := (lemma4_4_checked (j+1) (by omega) e t ht).1
  have hg : ContinuousOn (fun s ↦ wedgeJet (j+1) 1 s t) (Icc 0 1) :=
    hc.continuousOn_iteratedDerivWithin (by simp) (uniqueDiffOn_Icc one_pos)
  have hi := (mellin_limit (continuous_trace ht 1).abs).mul
    ((mellin_limit (continuous_trace ht 0).abs).pow j)
  have hh := le_of_tendsto_of_tendsto (mellin_limit hg).abs
    (hi.const_mul (((j:ℝ)+1) / j.factorial)) (by
      filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with p hp
      simpa only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
        using consequence h ht (show 2 ≤ j+1 by omega) hp)
  rw [wedge_integral ht (by omega) hc,integral_one ht] at hh
  refine ((le_abs_self _).trans hh).trans ?_
  have ht' := trace_nonneg zero_le_one ht
  have hn : 0 ≤ ∫ s in Ioo (0:ℝ) 1, |trK 0 s t| := integral_nonneg fun _ ↦ abs_nonneg _
  gcongr
  exact mean ht hs

end ShortTime
end KPZLDP
