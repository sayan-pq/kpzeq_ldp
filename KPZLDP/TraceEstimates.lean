module

public import KPZLDP.AiryLimits
public import HalfSpaceKPZ.Polymer.AiryTraceAsymptotic
public import Mathlib.Analysis.MeanInequalitiesPow

/-! Trace splitting and the scalar estimates in Lemma 4.1. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

open scoped ENNReal
open HalfSpaceKPZ.Polymer

theorem Phi_diagonal (y : ℝ) : Φ y = airyKernel y y :=
  (airyPrimitive_checked y).2.trans (airyKernel_diag_eq_deriv y).symm

theorem tail_primitive (y : ℝ) : (∫ r in Ici y, Φ r) = airyTail y := by
  rw [integral_Ici_eq_integral_Ioi, show Φ = fun r ↦ airyKernel r r from funext Phi_diagonal,
    integral_airyKernel_diagonal_eq_primitive, airyKernel_diag_eq_deriv, airyTail]
  ring

private theorem Phi_integrable (y : ℝ) : IntegrableOn Φ (Ioi y) := by
  rw [show Φ = fun r ↦ airyKernel r r from funext Phi_diagonal]
  exact integrableOn_airyKernel_diagonal y

private theorem airy_tail_bound {C : ℝ} (hC : 0 < C)
    (h : ∀ r : ℝ, 0 ≤ r → Φ r ≤ C*(exp (-(4/3)*r^(3/2 : ℝ))/(r+1)))
    {y : ℝ} (hy : 0 ≤ y) :
    airyTail y ≤ C*exp (1/12)*exp (-(4/3)*y^(3/2 : ℝ)) := by
  let B := C*exp (1/12)*exp (-(4/3)*y^(3/2 : ℝ))
  have he : B = (B * exp y) * ∫ r in Ioi y, exp (-r) := by
    rw [integral_exp_neg_Ioi, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  rw [← tail_primitive, integral_Ici_eq_integral_Ioi]
  refine le_trans ?_ he.ge
  rw [← integral_const_mul]
  refine setIntegral_mono_on (Phi_integrable _) ((integrableOn_exp_neg_Ioi _).const_mul _)
    measurableSet_Ioi ?_
  intro r hr
  have hr' := hy.trans (le_of_lt hr)
  have hd : 0 ≤ r-y := sub_nonneg.mpr (le_of_lt hr)
  have h₁ := Real.add_rpow_le_rpow_add hy hd (by norm_num : (1 : ℝ) ≤ 3/2)
  rw [add_sub_cancel] at h₁
  have h₂ := phase_le_peak one_pos (sqrt_nonneg (r-y))
  rw [phase, sq_sqrt hd, one_pow, ← rpow_ofNat (√(r-y)) 3, ← rpow_div_two_eq_sqrt 3 hd] at h₂
  refine (h r hr').trans ((mul_le_mul_of_nonneg_left (div_le_self (exp_pos _).le
    (show 1 ≤ r+1 by linarith)) hC.le).trans ?_)
  dsimp only [B]
  simp only [mul_assoc, ← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [h₁,h₂])) hC.le

private def logistic (t σ r : ℝ) := Φ (scale t*r)/(1+exp (t*σ-t*r))

private theorem logistic_nonneg (t σ r : ℝ) : 0 ≤ logistic t σ r :=
  div_nonneg (Phi_nonneg _) (by positivity)

private theorem logistic_left (t σ r : ℝ) :
    logistic t σ r ≤ exp (-t*σ)*airyWeight 1 t r := by
  unfold logistic airyWeight
  apply (div_le_div_of_nonneg_left (Phi_nonneg _) (exp_pos _) (le_add_of_nonneg_left one_pos.le)).trans_eq
  rw [div_eq_mul_inv, ← exp_neg, ← mul_assoc, ← exp_add,
    show -(t*σ-t*r) = -t*σ+1*r*t by ring, mul_comm]

private theorem logistic_right (t σ r : ℝ) : logistic t σ r ≤ Φ (scale t*r) :=
  div_le_self (Phi_nonneg _) (le_add_of_nonneg_right (exp_pos _).le)

private theorem logistic_measurable (t σ : ℝ) : Measurable (logistic t σ) := by
  have h := measurable_Phi
  unfold logistic; fun_prop

private theorem logistic_split {t σ : ℝ} (ht : 0 < t) (htr : traceFormulas)
    (hi : IntegrableOn (airyWeight 1 t) (Iic σ)) :
    trK 0 (exp (-t*σ)) t = tracePart t σ (Iic σ) + tracePart t σ (Ioi σ) ∧
    tracePart t σ (Iic σ) ≤ scale t * (exp (-t*σ) * ∫ r in Iic σ, airyWeight 1 t r) ∧
    tracePart t σ (Ioi σ) ≤ (∫ r in Ici (scale t*σ), Φ r) := by
  have hsc := scale_pos ht
  have hL : IntegrableOn (logistic t σ) (Iic σ) :=
    (hi.const_mul (exp (-t*σ))).mono' (logistic_measurable _ _).aestronglyMeasurable
      (Eventually.of_forall fun r ↦ by
        rw [Real.norm_of_nonneg (logistic_nonneg _ _ _)]
        exact logistic_left _ _ _)
  have hr := (integrableOn_Ioi_comp_mul_left_iff Φ σ hsc).mpr (Phi_integrable _)
  have hR : IntegrableOn (logistic t σ) (Ioi σ) :=
    hr.mono' (logistic_measurable _ _).aestronglyMeasurable
      (Eventually.of_forall fun r ↦ by
        rw [Real.norm_of_nonneg (logistic_nonneg _ _ _)]
        exact logistic_right _ _ _)
  refine ⟨?_,?_,?_⟩
  · have he : (fun r ↦ vJet 0 (exp (-t*σ)) t r * Φ (scale t*r)) = logistic t σ := by
      funext r
      simp only [vJet, ite_true, v, logistic]
      rw [show t*σ-t*r = -r*t- -t*σ by ring, exp_sub]
      field_simp
    rw [(htr _ _ _ (exp_pos _).le ht).2.2.2, he, ← intervalIntegral.integral_Iic_add_Ioi hL hR,
      mul_add]
    rfl
  · rw [← integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_mono hL (hi.const_mul _)
      (fun r ↦ logistic_left _ _ _)) hsc.le
  · rw [integral_Ici_eq_integral_Ioi, ← integral_comp_mul_left_Ioi' _ _ hsc]
    exact mul_le_mul_of_nonneg_left (integral_mono hR hr (fun r ↦ logistic_right _ _ _)) hsc.le

private theorem scale_cutoff {t₀ t C q I p : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) (hC : 0 < C)
    (hI : I ≤ C*t^(-5/6 : ℝ)*exp (t*p)) (hq : 0 ≤ q) :
    scale t * (q*I) ≤ C*t₀^(-1/6 : ℝ)*(q*exp (t*p)) := by
  have ht' := ht₀.trans_le ht
  have he : scale t * t^(-5/6 : ℝ) = t^(-1/6 : ℝ) := by
    rw [scale, ← rpow_add ht']; norm_num
  calc
    _ ≤ scale t * (q*(C*t^(-5/6 : ℝ)*exp (t*p))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI hq) (scale_pos ht').le
    _ = C*t^(-1/6 : ℝ)*(q*exp (t*p)) := by rw [← he]; ring
    _ ≤ _ := by
      have hu := rpow_le_rpow_of_nonpos ht₀ ht (by norm_num : (-1/6 : ℝ) ≤ 0)
      gcongr

theorem traceSplit_of_estimates (htr : traceFormulas) (ha : airyBounds) (hs : lemma2_3) :
    traceSplit := by
  intro t₀ ht₀
  obtain ⟨C,hC,h⟩ := hs t₀ 1 ht₀ one_pos
  obtain ⟨D,hD,g⟩ := ha
  refine ⟨C*t₀^(-1/6 : ℝ)+D*exp (1/12),by positivity,?_⟩
  intro t σ ht hσ
  have ht' := ht₀.trans_le ht
  have hb := h t 1 ht le_rfl (ENNReal.ofReal σ)
  simp only [below,peakTo,ENNReal.ofReal_ne_top,ite_false,ENNReal.toReal_ofReal hσ] at hb
  obtain ⟨he,h₁,h₂⟩ := logistic_split ht' htr hb.1
  refine ⟨he,?_,h₂,tail_primitive _,?_⟩
  · have hu := scale_cutoff ht₀ ht hC hb.2 (exp_pos (-t*σ)).le
    rw [← exp_add, show -t*σ + t*phase 1 (min (√σ) (1/2)) =
      t*phase 1 (min (√σ) (1/2)) - t*σ by ring] at hu
    exact (h₁.trans hu).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (exp_pos _).le)
  · exact (airy_tail_bound hD (fun y hy ↦ (g y hy).2.2) (mul_nonneg (scale_pos ht').le hσ)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (exp_pos _).le)

private theorem phase_le_clipped {q r : ℝ} (hq : 0 < q) :
    phase q (√r) ≤ phase q (min (√r) (q/2)) := by
  rcases le_total (√r) (q/2) with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h, (phasePeak_checked q hq).2.2]
    exact phase_le_peak hq (sqrt_nonneg _)

private theorem zero_trace (htr : traceFormulas) {t C : ℝ} (ht : 0 < t) (hC : 0 < C)
    (h : ∀ σ : ℝ, 0 ≤ σ →
      trK 0 (exp (-t*σ)) t = tracePart t σ (Iic σ) + tracePart t σ (Ioi σ) ∧
      tracePart t σ (Iic σ) ≤ C*exp (t*phase 1 (min (√σ) (1/2)) - t*σ) ∧
      tracePart t σ (Ioi σ) ≤ (∫ r in Ici (scale t*σ), Φ r) ∧
      (∫ r in Ici (scale t*σ), Φ r) = airyTail (scale t*σ) ∧
      airyTail (scale t*σ) ≤ C*exp (-(4/3)*(scale t*σ)^(3/2 : ℝ))) (σ : ℝ≥0∞) :
    |trK 0 (laplaceParam t σ) t| ≤ (C+C)*traceEnvelope t σ := by
  by_cases hσ : σ = ⊤
  · simp only [laplaceParam, traceEnvelope, ite_eq_left hσ, mul_zero]
    rw [(htr 0 0 t le_rfl ht).2.2.2]
    simp [vJet,v]
  simp only [laplaceParam, traceEnvelope, peakTo, ite_eq_right hσ]
  obtain ⟨he,h₁,h₂,h₃,h₄⟩ := h σ.toReal ENNReal.toReal_nonneg
  have hn (A) : 0 ≤ tracePart t σ.toReal A :=
    mul_nonneg (scale_pos ht).le (integral_nonneg (logistic_nonneg t σ.toReal))
  rw [he, abs_of_nonneg (add_nonneg (hn _) (hn _)), add_mul]
  refine add_le_add h₁ (((h₂.trans_eq h₃).trans h₄).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hC.le))
  rw [scale_power ht ENNReal.toReal_nonneg]
  have hu := mul_le_mul_of_nonneg_left (phase_le_clipped (r := σ.toReal) one_pos) ht.le
  rw [phase, sq_sqrt ENNReal.toReal_nonneg] at hu
  linarith only [hu]

private def jetDensity (n : ℕ) (t s r : ℝ) :=
  exp (-r*t) * Φ (scale t*r) / (s+exp (-r*t))^(n+1)

private theorem jetDensity_bound {s : ℝ} (hs : 0 ≤ s) (n : ℕ) (t r : ℝ) :
    0 ≤ jetDensity n t s r ∧ jetDensity n t s r ≤ airyWeight n t r := by
  have hp := Phi_nonneg (scale t*r)
  unfold jetDensity airyWeight
  refine ⟨by positivity,?_⟩
  have he : exp (-r*t) ^ (n+1) ≤ (s+exp (-r*t))^(n+1) :=
    pow_le_pow_left₀ (exp_pos _).le (le_add_of_nonneg_left hs) _
  apply (div_le_div_of_nonneg_left (by positivity) (by positivity) he).trans_eq
  rw [pow_succ, ← exp_natCast_mul, show (n : ℝ)*(-r*t) = -(n*r*t) by ring, exp_neg]
  field_simp

private theorem trace_bound_by_density (htr : traceFormulas) {n : ℕ} (hn : 0 < n)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    |trK n s t| ≤ n.factorial * (scale t * ∫ r, jetDensity n t s r) := by
  rw [(htr n s t hs ht).2.2.2, abs_mul, abs_of_pos (scale_pos ht), mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (scale_pos ht).le
  rw [← integral_const_mul]
  refine abs_integral_le_integral_abs.trans_eq ?_
  apply integral_congr_ae
  refine Eventually.of_forall fun r ↦ ?_
  have h := Phi_nonneg (scale t*r)
  simp only [vJet, ite_eq_right hn.ne', jetDensity, abs_mul, abs_div, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_of_nonneg h, abs_of_pos (exp_pos _), abs_of_nonneg (show 0 ≤ (n.factorial : ℝ) by positivity),
    abs_of_pos (add_pos_of_nonneg_of_pos hs (exp_pos _))]
  ring

private theorem density_right {σ t : ℝ} (ht : 0 < t) (n : ℕ) :
    (∫ r in Ioi σ, jetDensity n t (exp (-t*σ)) r) ≤
      t⁻¹ * (exp (n*σ*t) * Φ (scale t*σ)) := by
  let b := exp (-t*σ)
  let c := Φ (scale t*σ) / b^(n+1)
  have he : (∫ r in Ioi σ, c * exp (-t*r)) = t⁻¹ * (exp (n*σ*t) * Φ (scale t*σ)) := by
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr ht)]
    dsimp only [c,b]
    rw [pow_succ, ← exp_natCast_mul, show (n : ℝ)*(-t*σ) = -(n*σ*t) by ring, exp_neg]
    field_simp
  refine le_trans ?_ he.le
  apply integral_mono_of_nonneg (Eventually.of_forall (fun r ↦
    (jetDensity_bound (exp_pos _).le n t r).1))
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) σ).const_mul c)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have h := Phi_antitone (mul_le_mul_of_nonneg_left (le_of_lt hr) (scale_pos ht).le)
  dsimp only [jetDensity,c,b]
  rw [show -r*t = -t*r by ring, div_mul_eq_mul_div, mul_comm (Φ _)]
  have h₀ := Phi_nonneg (scale t*σ)
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h (exp_pos _).le)
    (by positivity) (pow_le_pow_left₀ (exp_pos _).le (le_add_of_nonneg_right (exp_pos _).le) _)

private theorem density_right_scaled {t₀ t D σ : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t)
    (hσ : 0 ≤ σ) (hD : 0 < D) (n : ℕ) (hn : 0 < n)
    (h : Φ (scale t*σ) ≤ D * (exp (-(4/3)*(scale t*σ)^(3/2 : ℝ))/(scale t*σ+1))) :
    scale t * (∫ r in Ioi σ, jetDensity n t (exp (-t*σ)) r) ≤
      D*t₀^(-1/3 : ℝ)*exp (t*phase n (min (√σ) (n/2))) := by
  have ht' := ht₀.trans_le ht
  have hsc := scale_pos ht'
  have hb := h.trans (mul_le_mul_of_nonneg_left (div_le_self (exp_pos _).le
    (le_add_of_nonneg_left (mul_nonneg hsc.le hσ))) hD.le)
  have hc : scale t * t⁻¹ = t^(-1/3 : ℝ) := by
    rw [scale, ← rpow_neg_one, ← rpow_add ht']; norm_num
  have he : exp ((n : ℝ)*σ*t) * exp (-(4/3)*(scale t*σ)^(3/2 : ℝ)) =
      exp (t*phase n (√σ)) := by
    rw [← exp_add, scale_power ht' hσ, phase, sq_sqrt hσ]; congr 1; ring
  refine (mul_le_mul_of_nonneg_left ((density_right ht' n).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (exp_pos _).le)
      (by positivity))) hsc.le).trans ?_
  rw [mul_left_comm (exp _) D,he, ← mul_assoc, hc, mul_left_comm]
  have hx := rpow_le_rpow_of_nonpos ht₀ ht (by norm_num : (-1/3 : ℝ) ≤ 0)
  have hu := phase_le_clipped (r := σ) (show (0 : ℝ) < n by exact_mod_cast hn)
  rw [mul_assoc D]
  gcongr

theorem lemma4_1_of_estimates (hsp : traceSplit) (hs : lemma2_3)
    (htr : traceFormulas) (ha : airyBounds) : lemma4_1 := by
  intro t₀ ht₀
  obtain ⟨C,hC,h⟩ := hs t₀ 1 ht₀ one_pos
  obtain ⟨D,hD,g⟩ := ha
  obtain ⟨E,hE,k⟩ := hsp t₀ ht₀
  let A := C*t₀^(-1/6 : ℝ)
  let B := D*t₀^(-1/3 : ℝ)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  let K := E+E+(A+B)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  intro σ t ht n hn
  have ht' := ht₀.trans ht
  have hsc := scale_pos ht'
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : 0 ≤ laplaceParam t σ := by unfold laplaceParam; split <;> positivity
  have henv : 0 ≤ traceEnvelope t σ := by unfold traceEnvelope; split <;> positivity
  refine ⟨(zero_trace htr ht' hE (fun y hy ↦ k t y ht.le hy) σ).trans
    (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) henv),?_⟩
  refine (trace_bound_by_density htr hn h₀ ht').trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have htop := (h t n ht.le hn' ⊤).1
  simp only [below, ite_true, integrableOn_univ] at htop
  have hm := measurable_Phi
  have hi : Integrable (jetDensity n t (laplaceParam t σ)) := by
    refine htop.mono' (by apply Measurable.aestronglyMeasurable; unfold jetDensity; fun_prop) ?_
    refine Eventually.of_forall fun r ↦ ?_
    obtain ⟨h₁,h₂⟩ := jetDensity_bound h₀ n t r
    rw [Real.norm_of_nonneg h₁]; exact h₂
  have hleft : scale t * (∫ r in below σ, jetDensity n t (laplaceParam t σ) r) ≤
      A*exp (t*peakTo n σ) := by
    have hu := scale_cutoff ht₀ ht.le hC (h t n ht.le hn' σ).2 one_pos.le
    rw [one_mul,one_mul] at hu
    refine le_trans ?_ hu
    exact mul_le_mul_of_nonneg_left (integral_mono hi.integrableOn htop.integrableOn
      (fun r ↦ (jetDensity_bound h₀ n t r).2)) hsc.le
  by_cases hσ : σ = ⊤
  · rw [below,ite_eq_left hσ,setIntegral_univ] at hleft
    exact hleft.trans (mul_le_mul_of_nonneg_right (by unfold K; linarith) (exp_pos _).le)
  · rw [below, ite_eq_right hσ] at hleft
    have hr := density_right_scaled ht₀ ht.le (σ := σ.toReal) ENNReal.toReal_nonneg hD n hn
      (g _ (mul_nonneg hsc.le ENNReal.toReal_nonneg)).2.2
    have hb : scale t * (∫ r in Ioi σ.toReal, jetDensity n t (laplaceParam t σ) r) ≤
        B*exp (t*peakTo n σ) := by
      rw [laplaceParam,peakTo,ite_eq_right hσ,ite_eq_right hσ]; exact hr
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := σ.toReal) hi.integrableOn hi.integrableOn, mul_add]
    refine (add_le_add hleft hb).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by unfold K; linarith) (exp_pos _).le

end KPZLDP
