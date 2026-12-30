module

public import KPZLDP.Moments
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! The logistic change of variables and beta integral (3.14). -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

private theorem beta_real {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x in Ioo (0 : ℝ) 1, x^(a-1)*(1-x)^(b-1)) = Gamma a * Gamma b / Gamma (a+b) := by
  have h := Complex.betaIntegral_eq_Gamma_mul_div (a : ℂ) (b : ℂ)
    (by rwa [Complex.ofReal_re]) (by rwa [Complex.ofReal_re])
  rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc] at h
  rw [← Complex.ofReal_inj, Complex.ofReal_div, Complex.ofReal_mul, ← h,
    ← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  dsimp only
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.1.le,
    Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le)]
  push_cast
  rfl

private theorem beta_substitution {b : ℝ} (hb : 0 < b) (g : ℝ → ℝ) :
    (∫ v in Ioo (0 : ℝ) 1, g v) =
      ∫ s in Ioi (0 : ℝ), b/(s+b)^2 * g (s/(s+b)) := by
  let f := fun s ↦ s/(s+b)
  have hd : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt f (b/(s+b)^2) (Ioi 0) s := by
    intro s hs
    have hsb : 0 < s+b := add_pos hs hb
    have h := (hasDerivAt_id' s).div ((hasDerivAt_id' s).add_const b) hsb.ne'
    simpa [f, Pi.div_def] using h.hasDerivWithinAt (s := Ioi 0)
  have hm : MonotoneOn f (Ioi 0) := by
    intro x hx y hy hxy
    rw [show f x = x/(x+b) from rfl, show f y = y/(y+b) from rfl,
      div_le_div_iff₀ (add_pos hx hb) (add_pos hy hb)]
    linarith [mul_le_mul_of_nonneg_right hxy hb.le]
  have hi : f '' Ioi 0 = Ioo 0 1 := by
    ext y
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact ⟨div_pos hs (add_pos hs hb),
        (div_lt_one (add_pos hs hb)).mpr (lt_add_of_pos_right _ hb)⟩
    · intro hy
      have hu := sub_pos.mpr hy.2
      have hv := hy.1
      refine ⟨y*b/(1-y), div_pos (mul_pos hv hb) hu, ?_⟩
      unfold f
      field_simp
      ring
  rw [← hi]
  exact integral_image_eq_integral_deriv_smul_of_monotoneOn
    measurableSet_Ioi hd hm g

private theorem beta_density {s b : ℝ} (hs : 0 < s) (hb : 0 < b) (n : ℕ) (α : ℝ) :
    b/(s+b)^2 * ((s/(s+b))^(-α) * (1-s/(s+b))^((n : ℝ)-1+α)) =
      b^((n : ℝ)+α) * (s^(-α)/(s+b)^(n+1)) := by
  have hd := add_pos hs hb
  have hf : 1-s/(s+b) = b/(s+b) := by field_simp; ring
  have h₁ : (s+b)^2 * ((s+b)^(-α) * (s+b)^((n : ℝ)-1+α)) = (s+b)^(n+1) := by
    rw [← rpow_add hd, ← rpow_two, ← rpow_add hd, ← rpow_natCast, Nat.cast_add, Nat.cast_one,
      show (2 : ℝ)+(-α+(n-1+α)) = n+1 by ring]
  have h₂ : b * b^((n : ℝ)-1+α) = b^((n : ℝ)+α) := by
    nth_rw 1 [← rpow_one b]
    rw [← rpow_add hb, show 1+((n : ℝ)-1+α) = n+α by ring]
  rw [hf, div_rpow hs.le hd.le, div_rpow hb.le hd.le, div_mul_div_comm,
    div_mul_div_comm, h₁, ← h₂, ← mul_div_assoc]
  ring

theorem betaIntegral_checked : betaIntegral := by
  intro n hn α ha r t _
  have hα := ha.1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let b := exp (-r*t)
  let F := exp (((n : ℝ)+α)*r*t)
  have hb : 0 < b := exp_pos _
  have hf : F * b^((n : ℝ)+α) = 1 := by
    dsimp only [F,b]
    rw [← exp_mul, ← exp_add, show ((n : ℝ)+α)*r*t+ -r*t*(n+α) = 0 by ring, exp_zero]
  have h := beta_substitution hb (fun x ↦ x^(-α)*(1-x)^((n : ℝ)-1+α))
  have he : (∫ v in Ioo (0 : ℝ) 1, v^(-α)*(1-v)^((n : ℝ)-1+α)) =
      b^((n : ℝ)+α) * ∫ s in Ioi (0 : ℝ), s^(-α)/(s+b)^(n+1) := by
    rw [h, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ hs ↦ beta_density hs hb n α
  have hv := beta_real (sub_pos.mpr ha.2) (show 0 < (n : ℝ)+α by positivity)
  rw [show 1-α-1 = -α by ring, show (n : ℝ)+α-1 = n-1+α by ring,
    show 1-α+(n+α) = n+1 by ring, Gamma_nat_eq_factorial] at hv
  dsimp only
  rw [← hv, he, ← mul_assoc, hf, one_mul]
  exact ⟨rfl,rfl⟩

end KPZLDP
