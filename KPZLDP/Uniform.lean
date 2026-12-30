module

public import KPZLDP.Fractional
public import KPZLDP.Corollaries

/-! Combine the estimates of §§3 and 4 as in the opening of §5. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

theorem comparable.enlarge {C D a b : ℝ} (h : comparable C a b)
    (hC : 0 < C) (hCD : C ≤ D) (hb : 0 ≤ b) : comparable D a b :=
  ⟨(div_le_div_of_nonneg_left hb hC hCD).trans h.1,
    h.2.trans (mul_le_mul_of_nonneg_right hCD hb)⟩

theorem mainScale_pos {p t : ℝ} (hp : 0 < p) (ht : 0 < t) : 0 < mainScale p t := by
  unfold mainScale
  positivity

theorem proposition3_2_of_estimates (hi : leadingIntegral) (hs : lemma2_2)
    (he : leadingTail) : proposition3_2 := by
  intro t₀ p₀ ht₀ hp₀
  obtain ⟨C, hC, h⟩ := hs t₀ p₀ ht₀ hp₀
  obtain ⟨D, hD, g⟩ := he t₀ p₀ ht₀ hp₀
  let E := D * (t₀^(-1/6 : ℝ) + t₀^(-1/3 : ℝ))
  have hE : 0 < E := by unfold E; positivity
  refine ⟨C+E, by positivity, ?_⟩
  intro t p ht hp
  have ht' := ht₀.trans_le ht
  have hp' := hp₀.trans_le hp
  have hγ := Gamma_pos_of_pos (show 0 < p+1 by positivity)
  constructor
  · apply comparable.enlarge (C := C) _ hC (by linarith) (mainScale_pos hp' ht').le
    have hsc : mainScale p t = scale t * Gamma (p+1) * airyScale p t := by
      have ht1 : t^(-1/2 : ℝ) = scale t * t^(-7/6 : ℝ) := by
        rw [scale, ← rpow_add ht']; norm_num
      unfold mainScale airyScale
      rw [ht1]; ring
    have hs' : 0 ≤ scale t * Gamma (p+1) := by unfold scale; positivity
    rw [(hi p t hp' ht').2.2.2, hsc, comparable, mul_div_assoc, mul_left_comm C]
    exact ⟨mul_le_mul_of_nonneg_left (h t p ht hp).2.1 hs',
      mul_le_mul_of_nonneg_left (h t p ht hp).2.2 hs'⟩
  · obtain ⟨h₀, h₁, _, h₂, _, _, h₃⟩ := g t p ht hp
    rw [abs_of_nonneg h₀]
    refine (h₁.trans (add_le_add h₂ h₃)).trans ?_
    calc
      _ ≤ t₀^(-1/6 : ℝ) * Gamma (p+1) * D + D*t₀^(-1/3 : ℝ)*Gamma (p+1) := by
        have h6 := rpow_le_rpow_of_nonpos ht₀ ht (show (-1/6 : ℝ) ≤ 0 by norm_num)
        have h3 := rpow_le_rpow_of_nonpos ht₀ ht (show (-1/3 : ℝ) ≤ 0 by norm_num)
        gcongr
      _ = Gamma (p+1) * E := by dsimp [E]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hC.le) hγ.le

/-- Nonvanishing of the full leading integral implies its integrability in Lean. -/
theorem leadingSplit_of_bounds (ha : proposition3_2) : leadingSplit := by
  intro p t hp ht
  obtain ⟨C, hC, h⟩ := ha t p ht hp
  have hA := (div_pos (mainScale_pos hp ht) hC).trans_le (h t p le_rfl le_rfl).1.1
  let f := fun s ↦ weight p s * iteratedDeriv (order p) (fun u ↦ trK 0 u t) s
  have hf : IntegrableOn f (Ioi 0) := by
    by_contra hf
    unfold A leadingOn at hA
    rw [integral_undef hf, mul_zero] at hA
    exact lt_irrefl _ hA
  unfold Atilde A Ahat leadingOn
  rw [split_at_one hf, mul_add, add_sub_cancel_right]

theorem gamma_le_order_factorial {p : ℝ} (hp : 0 < p) :
    Gamma (p+1) ≤ ((order p).factorial : ℝ) := by
  have hn : 0 < (order p : ℝ) := by exact_mod_cast order_pos p
  have hs : p+1 ∈ segment ℝ (1 : ℝ) ((order p : ℝ)+1) := by
    rw [segment_eq_Icc (by linarith : (1 : ℝ) ≤ order p + 1)]
    exact ⟨by linarith, add_le_add_left (by unfold order; push_cast; exact (Nat.lt_floor_add_one p).le) _⟩
  refine (convexOn_Gamma.le_on_segment one_pos (by simp; positivity) hs).trans ?_
  rw [Gamma_one, Gamma_nat_eq_factorial]
  exact max_le (by exact_mod_cast Nat.factorial_pos _) le_rfl

theorem errorScale_pos {t : ℝ} (p : ℝ) (ht : 0 < t) : 0 < errorScale p t := by
  unfold errorScale; positivity

private theorem errorScale_lower {t₀ t p : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) (hp : 0 < p) :
    t₀^(1/2 : ℝ) ≤ errorScale p t := by
  have hκ : kappa p ≤ p^3/12 :=
    (min_le_right _ _).trans (by linarith [pow_pos hp 3])
  have h₁ : 1 ≤ exp (p^3*t/12-kappa p*t) := by
    rw [one_le_exp_iff]
    linarith [mul_le_mul_of_nonneg_right hκ (ht₀.le.trans ht)]
  exact (rpow_le_rpow ht₀.le ht (by norm_num : (0 : ℝ) ≤ 1/2)).trans
    (le_mul_of_one_le_right (rpow_nonneg (ht₀.le.trans ht) _) h₁)

private theorem absorb {t₀ t p D : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) (hp : 0 < p)
    (hD : 1 ≤ D) :
    (order p).factorial * (order p : ℝ)^(order p) * (D * t₀^(1/2 : ℝ)) ≤ errorBound D p t := by
  let n := order p
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast order_pos p
  have hf : 1 ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h := (le_mul_of_one_le_left (by positivity : 0 ≤ (n.factorial : ℝ)^2) hn)
  calc
    _ ≤ (n * (n.factorial : ℝ)^2) * (n : ℝ)^n * (D^n * errorScale p t) := by
      have hfac := (le_self_pow₀ hf (by decide : 2 ≠ 0)).trans h
      have hpow := le_self_pow₀ hD (order_pos p).ne'
      have ht' := errorScale_lower ht₀ ht hp
      have hD' := zero_lt_one.trans_le hD
      have he := errorScale_pos p (ht₀.trans_le ht)
      dsimp [n] at *
      gcongr
    _ = _ := by unfold errorBound; dsimp [n]; rw [mul_pow]; ring

theorem uniform_of_bounds (ha : proposition3_2) (hh : proposition4_7) :
    ∀ t₀ p₀ : ℝ, 0 < t₀ → 0 < p₀ → ∃ C : ℝ, 0 < C ∧
      ∀ t p : ℝ, t₀ ≤ t → p₀ ≤ p →
        comparable C (A p t) (mainScale p t) ∧ |B p t| ≤ errorBound C p t := by
  intro t₀ p₀ ht₀ hp₀
  obtain ⟨a, ha₀, hA⟩ := ha t₀ p₀ ht₀ hp₀
  obtain ⟨b, hb₀, hB⟩ := firstError_checked
  obtain ⟨c, hc₀, hH⟩ := hh (t₀/2) p₀ (half_pos ht₀) hp₀
  let d := t₀^(1/2 : ℝ)
  have hd₀ : 0 < d := by dsimp [d]; positivity
  let D := 1 + a + c + (a + b*p₀⁻¹) / d
  have h₀ : 0 < b*p₀⁻¹ := by positivity
  have h₁ : 0 < (a + b*p₀⁻¹) / d := by positivity
  have hD : 1 ≤ D := by unfold D; linarith
  have hD₀ := zero_lt_one.trans_le hD
  have hD' : a + b*p₀⁻¹ ≤ D*d := (div_le_iff₀ hd₀).mp (by unfold D; linarith)
  refine ⟨3*D, by positivity, ?_⟩
  intro t p ht hp
  have ht' := ht₀.trans_le ht
  have hp' := hp₀.trans_le hp
  obtain ⟨hcomp, hhat⟩ := hA t p ht hp
  refine ⟨hcomp.enlarge ha₀ (by unfold D; linarith) (mainScale_pos hp' ht').le, ?_⟩
  let n := order p
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast order_pos p
  have hf : 1 ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hfac : (1 : ℝ) ≤ (n : ℝ)^n := one_le_pow₀ hn
  have hE := absorb ht₀ ht hp' hD
  have h₁' : |Ahat p t| ≤ errorBound D p t := by
    refine hhat.trans (le_trans ?_ hE)
    exact mul_le_mul ((gamma_le_order_factorial hp').trans
      (le_mul_of_one_le_right (by positivity) hfac)) (by linarith : a ≤ D*d) ha₀.le (by positivity)
  have h₂' : |B₁ p t| ≤ errorBound D p t := by
    refine (hB p t hp' ht').2.trans (le_trans ?_ hE)
    rw [mul_comm (b*_)]
    exact mul_le_mul (le_mul_of_one_le_left (by positivity) hf)
      ((mul_le_mul_of_nonneg_left (inv_anti₀ hp₀ hp) hb₀.le).trans (by linarith : b*p₀⁻¹ ≤ D*d))
      (by positivity) (by positivity)
  obtain ⟨hs, hb⟩ := hH t p ((half_lt_self ht₀).trans_le ht) hp
  have he := errorScale_pos p ht'
  have h₃' : |∑' j, higher p t j| ≤ errorBound D p t := by
    have hnorm := norm_tsum_le_tsum_norm hs.of_abs.norm
    simp only [Real.norm_eq_abs] at hnorm
    refine (hnorm.trans hb).trans ?_
    have hcd : c ≤ D := by unfold D; linarith
    simp only [errorBound]
    gcongr
  calc
    _ ≤ |Ahat p t| + (|B₁ p t| + |∑' j, higher p t j|) := by
      unfold B
      apply (abs_add_le _ _).trans
      rw [abs_neg]; exact add_le_add le_rfl (abs_add_le _ _)
    _ ≤ 3 * errorBound D p t := by linarith
    _ ≤ errorBound (3*D) p t := by
      have hpos : 0 ≤ errorBound D p t := by unfold errorBound; positivity
      refine (mul_le_mul_of_nonneg_right
        (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (order_pos p).ne') hpos).trans_eq ?_
      unfold errorBound
      dsimp only
      rw [mul_left_comm (order p : ℝ) 3 D, mul_pow 3]
      ring

theorem refined_of_bounds (hd : decomposition) (ha : proposition3_2)
    (hh : proposition4_7) : theorem1_2aStar := by
  exact ⟨hd, uniform_of_bounds ha hh⟩

end KPZLDP
