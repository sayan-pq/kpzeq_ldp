module

public import KPZLDP.Cutoff

/-! From the three saddle regions to the full and truncated estimates. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

open scoped ENNReal

private theorem power_bound {a x r : ℝ} (ha : 0 < a) (hx : 0 < x) (hr : 0 < r) :
    x^r ≤ (r/a)^r * exp (x*a) := by
  have hd := div_pos hr ha
  have hl := log_le_sub_one_of_pos (div_pos hx hd)
  rw [log_div hx.ne' hd.ne'] at hl
  have he : x/(r/a)*r = x*a := by field_simp
  rw [rpow_def_of_pos hx, rpow_def_of_pos hd, ← exp_add, exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hl hr.le]

private theorem left_absorption {q t : ℝ} (hq : 0 < q) (ht : 0 < t) :
    q⁻¹*t⁻¹ ≤ (2 : ℝ)^(1/6 : ℝ) * airyScale q t := by
  have hb := power_bound (by norm_num : (0 : ℝ) < 1/12)
    (show 0 < q^3*t by positivity) (by norm_num : (0 : ℝ) < 1/6)
  rw [mul_rpow (by positivity) ht.le, ← rpow_natCast_mul hq.le,
    show ((3 : ℕ) : ℝ)*(1/6) = 1/2 by norm_num, show (1/6 : ℝ)/(1/12) = 2 by norm_num,
    show q^3*t*(1/12) = q^3*t/12 by ring] at hb
  have h := mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ t^(-7/6 : ℝ)*q^(-3/2 : ℝ))
  refine Eq.trans_le ?_ (h.trans_eq (by unfold airyScale; ring))
  rw [mul_comm (q^(1/2 : ℝ)), mul_mul_mul_comm, ← rpow_add ht, ← rpow_add hq]
  norm_num [rpow_neg_one]
  ring

private theorem away_absorption {t₀ t q ρ : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t)
    (hq : 0 < q) (hρ : 0 < ρ) :
    let a := t₀*ρ^2/3
    exp (q^3*t/12)*t^(-4/3 : ℝ)*ρ⁻¹^2*exp (-(q*t*ρ^2)/3) ≤
      (t₀^(-1/6 : ℝ)*ρ⁻¹^2*((3/2)/a)^(3/2 : ℝ))*airyScale q t := by
  intro a
  have ht' := ht₀.trans_le ht
  have ha : 0 < a := by unfold a; positivity
  have h := power_bound ha hq (by norm_num : (0 : ℝ) < 3/2)
  have he : q*a ≤ q*t*ρ^2/3 := by
    dsimp only [a]
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hq.le) (sq_nonneg ρ)]
  have hb : q^(3/2 : ℝ)*exp (-(q*t*ρ^2)/3) ≤ ((3/2)/a)^(3/2 : ℝ) := by
    rw [neg_div, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    exact h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (by positivity))
  have hd := rpow_le_rpow_of_nonpos ht₀ ht (by norm_num : (-1/6 : ℝ) ≤ 0)
  have hc := mul_le_mul hd hb (by positivity) (by positivity)
  have hh := mul_le_mul_of_nonneg_right hc
    (by unfold airyScale; positivity : 0 ≤ ρ⁻¹^2 * airyScale q t)
  refine Eq.trans_le ?_ (hh.trans_eq (by ring))
  have ht₁ : t^(-4/3 : ℝ) = t^(-1/6 : ℝ)*t^(-7/6 : ℝ) := by rw [← rpow_add ht']; norm_num
  have hq₁ : q^(-3/2 : ℝ) = (q^(3/2 : ℝ))⁻¹ := by rw [neg_div, rpow_neg hq.le]
  rw [ht₁, airyScale, hq₁]
  field_simp

theorem lemma2_2_of_regions (hs : saddleEstimates) : lemma2_2 := by
  intro t₀ q₀ ht₀ hq₀
  obtain ⟨C,hC,h⟩ := hs t₀ q₀ ht₀ hq₀
  let ρ := q₀/4
  let a := t₀*ρ^2/3
  let D := t₀^(-1/6 : ℝ)*ρ⁻¹^2*((3/2)/a)^(3/2 : ℝ)
  let E := C + (C + C*(2 : ℝ)^(1/6 : ℝ)) + C*D
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hD : 0 < D := by dsimp [D,a]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨E,hE,?_⟩
  intro t q ht hq
  have ht' := ht₀.trans_le ht
  have hq' := hq₀.trans_le hq
  have hA : 0 < airyScale q t := by unfold airyScale; positivity
  obtain ⟨he,_,_,hn,hl,⟨_,_,hl₁,hl₂⟩,ha,_,ha'⟩ := h t q ht hq
  have h₁ : airyScale q t / E ≤ ∫ r, airyWeight q t r := by
    have hce : C ≤ E := le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity))
      (by positivity)
    rw [he]
    exact ((hn.enlarge hC hce hA.le).1.trans (le_add_of_nonneg_right hl)).trans
      (le_add_of_nonneg_right ha)
  refine ⟨?_,h₁,?_⟩
  · by_contra h'
    rw [integral_undef h'] at h₁
    exact (div_pos hA hE).not_ge h₁
  · have h₀ : q^(-3/2 : ℝ)*t^(-7/6 : ℝ) ≤ airyScale q t := by
      rw [airyScale,mul_comm]
      exact le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (by positivity))
    have hleft : leftPart q t ≤ (C + C*(2 : ℝ)^(1/6 : ℝ))*airyScale q t := by
      apply (hl₁.trans hl₂).trans
      rw [add_mul, mul_assoc, mul_assoc C _ t⁻¹, mul_assoc C _ (airyScale q t)]
      exact add_le_add (mul_le_mul_of_nonneg_left h₀ hC.le)
        (mul_le_mul_of_nonneg_left (left_absorption hq' ht') hC.le)
    have haway : awaySaddle q t ρ ≤ C*D * airyScale q t := by
      refine ha'.trans ?_
      rw [mul_assoc C D]
      exact Eq.trans_le (by ring) (mul_le_mul_of_nonneg_left (away_absorption ht₀ ht hq' hρ) hC.le)
    rw [he]
    dsimp only [E]
    rw [add_mul,add_mul]
    exact add_le_add (add_le_add hn.2 hleft) haway

private theorem full_cutoff {p q t t₀ q₀ C : ℝ} (ht₀ : 0 < t₀) (hq₀ : 0 < q₀)
    (ht : t₀ ≤ t) (hq : q₀ ≤ q) (hc : 0 < C) (he : p = q^3/12) :
    C * airyScale q t ≤ C * (q₀^(-3/2 : ℝ)*t₀^(-1/3 : ℝ)) * t^(-5/6 : ℝ) * exp (t*p) := by
  have ht' := ht₀.trans_le ht
  have ht₁ : t^(-7/6 : ℝ) = t^(-1/3 : ℝ)*t^(-5/6 : ℝ) := by
    rw [← rpow_add ht']; norm_num
  rw [airyScale,ht₁,he,show t*(q^3/12) = q^3*t/12 by ring]
  have hu := rpow_le_rpow_of_nonpos ht₀ ht (by norm_num : (-1/3 : ℝ) ≤ 0)
  have hv := rpow_le_rpow_of_nonpos hq₀ hq (by norm_num : (-3/2 : ℝ) ≤ 0)
  calc
    _ = C * (q^(-3/2 : ℝ)*t^(-1/3 : ℝ)) * t^(-5/6 : ℝ) * exp (q^3*t/12) := by ring
    _ ≤ _ := by gcongr

private theorem near_cutoff (h : truncatedSaddle) {q₀ : ℝ} (hq₀ : 0 < q₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ t q b : ℝ, 0 < t → q₀ ≤ q → b ∈ Icc 0 (q/2) →
      (∫ r in Icc 0 (b^2), airyWeight q t r) ≤ C*t^(-5/6 : ℝ)*exp (t*phase q b) := by
  obtain ⟨D,hD,hd⟩ := h
  obtain ⟨G₀,hG₀,hg⟩ := gaussianCutoff_checked
  let G := max (π/2) G₀
  have hG : 0 < G := hG₀.trans_le (le_max_right _ _)
  refine ⟨D*√(G/q₀),by positivity,?_⟩
  intro t q b ht hq hb
  have hq' := hq₀.trans_le hq
  obtain ⟨hi,_,hi',_⟩ := hd q t b hq' ht hb
  have cutoff : (∫ x in Icc 0 b, exp (t*phase q x)) ≤ √(G/(q*t))*exp (t*phase q b) := by
    by_cases hsmall : b ≤ q/4
    · obtain ⟨_, h₁, h₂⟩ := eq2_23Corrected_checked q t b hq' ht ⟨hb.1,hsmall⟩
      refine (h₁.trans_eq h₂).trans ?_
      rw [mul_assoc 2, div_mul_eq_div_div π]
      have : π/2 ≤ G := le_max_left _ _
      gcongr
    · obtain ⟨h₁,h₂,h₃⟩ := hg q t b hq' ht hb
      refine ((h₁.trans h₂).trans h₃).trans ?_
      have : G₀ ≤ G := le_max_right _ _
      gcongr
  have hs : √(G/(q*t)) ≤ √(G/q₀)*t^(-(1/2) : ℝ) := by
    rw [div_mul_eq_div_div, sqrt_div (by positivity), rpow_neg ht.le, ← sqrt_eq_rpow,
      ← div_eq_mul_inv]
    gcongr
  have he : t^(-5/6 : ℝ) = t^(-1/3 : ℝ)*t^(-(1/2) : ℝ) := by
    rw [← rpow_add ht]; norm_num
  refine hi.trans ((mul_le_mul_of_nonneg_left (hi'.trans
    (mul_le_mul_of_nonneg_left (cutoff.trans
      (mul_le_mul_of_nonneg_right hs (exp_pos _).le)) (by positivity))) hD.le).trans_eq ?_)
  rw [he]; ring

private theorem left_cutoff (h : saddleEstimates) {t₀ q₀ : ℝ} (ht₀ : 0 < t₀) (hq₀ : 0 < q₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ t q : ℝ, t₀ ≤ t → q₀ ≤ q → leftPart q t ≤ C*t^(-5/6 : ℝ) := by
  obtain ⟨C,hC,hb⟩ := h t₀ q₀ ht₀ hq₀
  refine ⟨C*q₀^(-3/2 : ℝ)*t₀^(-1/3 : ℝ) + C*q₀⁻¹*t₀^(-1/6 : ℝ), by positivity, ?_⟩
  intro t q ht hq
  have ht' := ht₀.trans_le ht
  obtain ⟨_,_,_,_,_,⟨_,_,h₁,h₂⟩,_⟩ := hb t q ht hq
  have hu : t^(-7/6 : ℝ) = t^(-1/3 : ℝ)*t^(-5/6 : ℝ) := by rw [← rpow_add ht']; norm_num
  have hv : t⁻¹ = t^(-1/6 : ℝ)*t^(-5/6 : ℝ) := by rw [← rpow_add ht']; norm_num [rpow_neg_one]
  refine (h₁.trans h₂).trans ?_
  rw [hu, hv, add_mul, ← mul_assoc, ← mul_assoc (C*q⁻¹)]
  have h3 := rpow_le_rpow_of_nonpos ht₀ ht (by norm_num : (-1/3 : ℝ) ≤ 0)
  have h6 := rpow_le_rpow_of_nonpos ht₀ ht (by norm_num : (-1/6 : ℝ) ≤ 0)
  have hq₁ := rpow_le_rpow_of_nonpos hq₀ hq (by norm_num : (-3/2 : ℝ) ≤ 0)
  have hq₂ := inv_anti₀ hq₀ hq
  have hq' := hq₀.trans_le hq
  gcongr

theorem lemma2_3_of_cutoffs (hs : lemma2_2) (hr : saddleEstimates) (hb : truncatedSaddle) :
    lemma2_3 := by
  intro t₀ q₀ ht₀ hq₀
  obtain ⟨C,hC,h⟩ := hs t₀ q₀ ht₀ hq₀
  obtain ⟨D,hD,hd⟩ := near_cutoff hb hq₀
  obtain ⟨E,hE,he⟩ := left_cutoff hr ht₀ hq₀
  let K := C * (q₀^(-3/2 : ℝ)*t₀^(-1/3 : ℝ))
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K + (E+D), by positivity, ?_⟩
  intro t q ht hq y
  have ht' := ht₀.trans_le ht
  have hq' := hq₀.trans_le hq
  obtain ⟨hi,hbound⟩ := h t q ht hq
  refine ⟨hi.integrableOn, ?_⟩
  have hfull (hy : peakTo q y = q^3/12) : (∫ r in below y, airyWeight q t r) ≤
      (K+(E+D))*t^(-5/6 : ℝ)*exp (t*peakTo q y) := by
    have hf := setIntegral_le_integral (s := below y) hi
      (Eventually.of_forall fun _ ↦ airyWeight_nonneg _ _ _)
    refine ((hf.trans hbound.2).trans (full_cutoff ht₀ hq₀ ht hq hC hy)).trans ?_
    change K * _ * _ ≤ _
    gcongr
    linarith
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
  have h₂ := hd t q (√y.toReal) ht' hq hz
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
