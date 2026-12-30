module

public import KPZLDP.Uniform
public import KPZLDP.Combinatorics
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! Fredholm differentiation, absolute convergence and integration of the exterior series. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

theorem ordinary_jet (f : ℝ → ℝ) (n : ℕ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    iteratedDerivWithin n f unitSegment s = iteratedDeriv n f s := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [iteratedDerivWithin_succ, iteratedDeriv_succ,
      derivWithin_of_mem_nhds (show unitSegment ∈ 𝓝 s from Icc_mem_nhds hs.1 hs.2)]
    exact EventuallyEq.deriv_eq (eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) (fun _ h ↦ ih h))

theorem differentiatedExpansion_of_series (hf : fredholmInput) (hd : proposition4_5) :
    differentiatedExpansion := by
  intro p t _ ht
  constructor
  · unfold truncated
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    have he : laplace P (U t) =ᶠ[𝓝 s] fun u ↦ 1 + series t u := by
      filter_upwards [Ioi_mem_nhds hs.1] with u hu
      obtain ⟨he, hh⟩ := hf u t hu ht
      rw [he, series, hh.tsum_eq]; ring
    dsimp only
    rw [he.iteratedDeriv_eq, iteratedDeriv_const_add (order_pos p)]
  · unfold truncated
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    exact congrArg (weight p s * ·) (((hd t ht).2 _ s (Ioo_subset_Icc_self hs)).1.tsum_eq.trans
      (ordinary_jet _ _ hs)).symm

theorem smoothedIdentities_of_series (hf : fredholmInput) (hw : wedgeExpansion) :
    smoothedIdentities := by
  intro t y ht
  let s := exp (-t*y)
  have hs : 0 < s := exp_pos _
  obtain ⟨he, h⟩ := hf s t hs ht
  have hi : Integrable (smoothed t y) P := by
    have hm : Measurable (V t) := by
      have ht' : 0 < 2*t := by positivity
      unfold V H
      simp only [Z, dite_eq_left ht']
      exact (Lp.stronglyMeasurable _).measurable.log.add_const _
    refine (integrable_const (μ := P) (1 : ℝ)).mono' (by unfold smoothed; fun_prop) ?_
    exact Eventually.of_forall fun η ↦ by
      rw [Real.norm_eq_abs, smoothed, abs_of_pos (exp_pos _), exp_le_one_iff]
      exact neg_nonpos.mpr (exp_pos _).le
  have hsm : (∫ η, smoothed t y η ∂P) = detK s t := by
    rw [← he]
    apply integral_congr_ae
    filter_upwards [positiveSHE_checked (2*t) 0 (by positivity)] with η hη
    unfold smoothed V H U
    rw [sub_eq_add_neg, exp_add, exp_add, exp_log hη, neg_mul]
    dsimp only [s]; rw [neg_mul, mul_comm (exp (-(t*y)))]
  obtain ⟨e⟩ := hw.1
  have h₀ : seriesTerm t 0 s = -trK 0 s t := by
    simp [seriesTerm, (hw.2 e 1 one_pos s t hs.le ht).2]
  dsimp only
  constructor
  · rw [hsm]
    simpa only [Finset.sum_range_one, h₀, sub_neg_eq_add] using (hasSum_nat_add_iff' 1).mpr h
  · rw [integral_sub (integrable_const _) hi, hsm, integral_const, probReal_univ, one_smul,
      ← neg_sub]
    exact h.neg

theorem weightedJet_integrable (hw : wedgeExpansion) (hj : lemma4_4)
    {p t : ℝ} (hp : 0 < p) (ht : 0 < t) {L : ℕ} (hL : 0 < L) :
    IntegrableOn (fun s ↦ weight p s * wedgeJet L (order p) s t) (Ioo 0 1) := by
  have hwgt : IntegrableOn (weight p) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr (by linarith [(frac_mem hp).2])
  obtain ⟨e⟩ := hw.1
  exact hwgt.mul_continuousOn_of_subset
    ((hj L hL e t ht).1.continuousOn_iteratedDerivWithin (by simp)
      (uniqueDiffOn_Icc zero_lt_one)) measurableSet_Ioo isCompact_Icc Ioo_subset_Icc_self

private theorem weightedAbs {p t : ℝ} (L : ℕ) :
    (∫ s in Ioo (0 : ℝ) 1, |weight p s * wedgeJet L (order p) s t|) =
      ∫ s in Ioo (0 : ℝ) 1, weight p s * |wedgeJet L (order p) s t| := by
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  dsimp only
  rw [abs_mul, abs_of_nonneg (show 0 ≤ weight p s from rpow_nonneg hs.1.le _)]

theorem integratedBound_of_estimates (hd : proposition4_5) (he : proposition4_6) :
    integratedBound := by
  intro p t hp ht L hL
  have hg := gammaFactor_pos hp
  constructor
  · unfold BL
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hg,
      one_div, ← weightedAbs]
    exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by positivity)
  · obtain ⟨C, _, hC⟩ := he (t/2) p (half_pos ht) hp
    let H := fun (m : Orders L (order p)) s ↦
      multinomial m * multiplicity m * (weight p s * trProduct m s t)
    have hi (m) (hm : m ∈ multi L (order p)) : IntegrableOn (H m) (Ioo 0 1) :=
      (hC t p (half_lt_self ht) le_rfl L hL m hm).1.const_mul _
    have hn : 0 ≤ᵐ[volume.restrict (Ioo 0 1)]
        (fun s ↦ weight p s * |wedgeJet L (order p) s t|) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact mul_nonneg (rpow_nonneg hs.1.le _) (abs_nonneg _)
    have hb : (∫ s in Ioo (0 : ℝ) 1, weight p s * |wedgeJet L (order p) s t|) ≤
        ∫ s in Ioo (0 : ℝ) 1, ∑ m ∈ multi L (order p), H m s := by
      apply integral_mono_of_nonneg hn (integrable_finsetSum _ hi)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have h := (hd t ht).2 (order p) s (Ioo_subset_Icc_self hs)
      refine (mul_le_mul_of_nonneg_left (h.2 L (by omega))
        (show 0 ≤ weight p s from rpow_nonneg hs.1.le _)).trans_eq ?_
      rw [jetBound, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ mul_left_comm _ _ _
    refine (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hg.le)).trans_eq ?_
    rw [integral_finsetSum _ hi, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    unfold H productIntegral
    rw [integral_const_mul, mul_left_comm]

private theorem common_majorant (hi : integratedBound) {C p t : ℝ} (hC : 0 < C)
    (hp : 0 < p) (ht : 0 < t)
    (hb : ∀ L : ℕ, 2 ≤ L → ∀ m ∈ multi L (order p),
      productIntegral p t m ≤ (order p : ℝ)*(order p).factorial*C^L*errorScale p t)
    (j : ℕ) :
    let n := order p
    let L := j+2
    (gammaFactor p)⁻¹ * (∫ s in Ioo (0 : ℝ) 1, |weight p s * wedgeJet L n s t|) ≤
      (n : ℝ)*(n.factorial : ℝ)^2*errorScale p t * combinatorialFactor n C j := by
  let n := order p
  let L := j+2
  have hL : 2 ≤ L := by unfold L; omega
  have hE := errorScale_pos p ht
  obtain ⟨hs,hm⟩ := multinomialSum_checked L n hL (order_pos p)
  dsimp only
  rw [weightedAbs]
  refine (hi p t hp ht L hL).2.trans ?_
  let E := (n : ℝ)*n.factorial*C^L*errorScale p t
  have hE' : 0 ≤ E := by dsimp [E]; positivity
  calc
    _ ≤ ∑ m ∈ multi L n, multinomial m * (n.factorial / ((L-n).factorial : ℝ)) * E := by
      apply Finset.sum_le_sum
      intro m h
      have h₀ : 0 ≤ multinomial m := by unfold multinomial; positivity
      have h₁ : 0 ≤ multiplicity m := by unfold multiplicity; positivity
      exact (mul_le_mul_of_nonneg_left (hb L hL m h) (mul_nonneg h₀ h₁)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hm m h) h₀) hE')
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, hs]
      dsimp only [E, combinatorialFactor, L, n]
      ring

theorem higherSeriesBound_of_estimates (hi : integratedBound) (he : proposition4_6) :
    higherSeriesBound := by
  intro t₀ p₀ ht₀ hp₀
  obtain ⟨C,hC,h⟩ := he t₀ p₀ ht₀ hp₀
  obtain ⟨_,_,hS⟩ := summationBound_checked C hC
  refine ⟨C,hC,?_⟩
  intro t p ht hp
  have ht' := ht₀.trans ht
  have hp' := hp₀.trans_le hp
  let n := order p
  let D := (n : ℝ)*(n.factorial : ℝ)^2*errorScale p t
  have hb (j : ℕ) : |higher p t j| ≤ D * combinatorialFactor n C j := by
    have h₁ := (hi p t hp' ht' (j+2) (by omega)).1
    rw [← weightedAbs] at h₁
    exact h₁.trans (common_majorant hi hC hp' ht' (fun L hl m hm ↦ (h t p ht hp L hl m hm).2) j)
  have hs := (hS n (order_pos p)).1.mul_left D
  have h' := Summable.of_nonneg_of_le (fun j ↦ abs_nonneg _) hb hs
  exact ⟨h', (h'.tsum_le_tsum hb hs).trans_eq (tsum_mul_left)⟩

theorem proposition4_7_of_series (hs : higherSeriesBound) : proposition4_7 := by
  intro t₀ p₀ ht₀ hp₀
  obtain ⟨C,hC,h⟩ := hs t₀ p₀ ht₀ hp₀
  obtain ⟨D,hD,hS⟩ := summationBound_checked C hC
  refine ⟨D,hD,?_⟩
  intro t p ht hp
  have ht' := errorScale_pos p (ht₀.trans ht)
  obtain ⟨hs',hb⟩ := h t p ht hp
  refine ⟨hs', hb.trans ?_⟩
  apply (mul_le_mul_of_nonneg_left (hS _ (order_pos p)).2 (by positivity)).trans_eq
  exact mul_right_comm _ _ _

theorem weightedSummability_of_estimates (hi : integratedBound) (he : proposition4_6)
    (hw : wedgeExpansion) (hj : lemma4_4) : weightedSummability := by
  intro p t hp ht
  obtain ⟨C,hC,h⟩ := he (t/2) p (half_pos ht) hp
  obtain ⟨_,_,hS⟩ := summationBound_checked C hC
  refine ⟨fun j ↦ weightedJet_integrable hw hj hp ht (Nat.succ_pos _), ?_⟩
  let n := order p
  let D := (n : ℝ)*(n.factorial : ℝ)^2*errorScale p t
  refine Summable.of_nonneg_of_le (fun j ↦ integral_nonneg (fun _ ↦ abs_nonneg _)) ?_
    ((hS n (order_pos p)).1.mul_left (gammaFactor p * D))
  intro j
  have hb := common_majorant hi hC hp ht
    (fun L hl m hm ↦ (h t p (half_lt_self ht) le_rfl L hl m hm).2) j
  rw [mul_assoc]
  exact (inv_mul_le_iff₀ (gammaFactor_pos hp)).mp hb

theorem integratedSeries_of_summability (ha : weightedSummability) (hw : wedgeExpansion)
    (hj : lemma4_4) : integratedSeries := by
  intro p t hp ht
  let n := order p
  let F := fun (j : ℕ) (s : ℝ) ↦ (-1 : ℝ)^(j+1) * (weight p s * wedgeJet (j+1) n s t)
  have hi (j : ℕ) : IntegrableOn (F j) (Ioo 0 1) :=
    (weightedJet_integrable hw hj hp ht (Nat.succ_pos j)).const_mul _
  have hs : Summable (fun j ↦ ∫ s in Ioo (0 : ℝ) 1, ‖F j s‖) := by
    rw [← summable_nat_add_iff 1]
    refine (ha p t hp ht).2.congr ?_
    intro j
    simp only [F, n, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      Nat.add_assoc]
  have hsum := (hasSum_integral_of_summable_integral_norm hi hs).mul_left
    ((-1 : ℝ)^n / gammaFactor p)
  have hfull : HasSum (fun j ↦ BL p t (j+1)) (truncated p (derivativeSeries p t)) := by
    have he : (∫ s in Ioo (0 : ℝ) 1, ∑' j, F j s) =
        ∫ s in Ioo (0 : ℝ) 1, weight p s * derivativeSeries p t s := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s _
      dsimp only [F, derivativeSeries, n]
      rw [← tsum_mul_left]
      exact tsum_congr fun j ↦ mul_left_comm _ _ _
    rw [he] at hsum
    apply hsum.congr_fun
    intro j
    unfold BL F
    rw [integral_const_mul, pow_add (-1 : ℝ) (order p)]
    dsimp only [n]; ring
  obtain ⟨e⟩ := hw.1
  have he : BL p t 1 = Atilde p t := by
    unfold BL Atilde leadingOn
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs'
    have htr : (fun u ↦ wedgeTrace 1 u t) =ᶠ[𝓝 s] fun u ↦ trK 0 u t := by
      filter_upwards [Ioi_mem_nhds hs'.1] with u hu
      exact (hw.2 e 1 one_pos u t (le_of_lt hu) ht).2
    dsimp only [wedgeJet]
    rw [ordinary_jet _ _ hs', htr.iteratedDeriv_eq]
  have h := (hasSum_nat_add_iff' 1).mpr hfull
  rw [Finset.sum_range_one] at h
  change HasSum _ (_ - BL p t 1) at h
  rw [he] at h
  exact h

theorem decomposition_of_series (hd : differentiatedExpansion) (hi : integratedSeries)
    (hs : leadingSplit) : decomposition :=
  decomposition_of_expansion truncation_checked hd hi hs

/-- All remaining analytic inputs for the main theorem, grouped by the paper's sections. -/
theorem main_of_estimates (hf : fredholmInput) (hw : wedgeExpansion) (hj : lemma4_4)
    (hd : proposition4_5) (he : proposition4_6) (hi : leadingIntegral)
    (hs : lemma2_2) (ht : leadingTail) : theorem1_2 := by
  have ha := proposition3_2_of_estimates hi hs ht
  have hb := integratedBound_of_estimates hd he
  have hsum := weightedSummability_of_estimates hb he hw hj
  have hdec := decomposition_of_series
    (differentiatedExpansion_of_series hf hd) (integratedSeries_of_summability hsum hw hj)
    (leadingSplit_of_bounds ha)
  exact main_of_star (refined_of_bounds hdec ha
    (proposition4_7_of_series (higherSeriesBound_of_estimates hb he)))

end KPZLDP
