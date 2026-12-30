module

public import KPZLDP.Checks
public import KPZLDP.Moments
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-! Lemma 1.4 in the positive-exponent regime, and (2.1)–(2.3). -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

section
variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]
  {X : S → ℝ}

private theorem laplace_domain (hm : Measurable X) (hx : ∀ᵐ ω ∂ν, 0 ≤ X ω)
    {s : ℝ} (hs : 0 < s) :
    s ∈ interior (ProbabilityTheory.integrableExpSet (fun ω ↦ -X ω) ν) := by
  apply mem_interior_iff_mem_nhds.mpr
  refine mem_of_superset (Ioi_mem_nhds hs) (fun t (ht : 0 < t) ↦ ?_)
  refine (integrable_const (μ := ν) (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [hx] with ω hω
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff]
  exact mul_nonpos_of_nonneg_of_nonpos ht.le (neg_nonpos.mpr hω)

private theorem laplace_eq_mgf (ν : Measure S) (X : S → ℝ) :
    laplace ν X = ProbabilityTheory.mgf (fun ω ↦ -X ω) ν := by
  funext s
  simp only [laplace, ProbabilityTheory.mgf, neg_mul, mul_neg]

theorem laplace_jet (hm : Measurable X) (hx : ∀ᵐ ω ∂ν, 0 ≤ X ω) (n : ℕ)
    {s : ℝ} (hs : 0 < s) :
    iteratedDeriv n (laplace ν X) s = (-1 : ℝ)^n * dampedMoment ν X n s := by
  rw [laplace_eq_mgf, ProbabilityTheory.iteratedDeriv_mgf (laplace_domain hm hx hs),
    dampedMoment, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun ω ↦ by
    dsimp only
    rw [show -X ω = -1 * X ω by ring, mul_pow, mul_assoc,
      show s * (-1 * X ω) = -s * X ω by ring]

private theorem fractional_kernel {n : ℕ} {α x : ℝ} (hn : 0 < n) (ha : α < 1)
    (hp : 0 < (n : ℝ) - 1 + α) (hx : 0 ≤ x) :
    let f := fun s : ℝ ↦ s ^ (-α) * (x^n * exp (-s*x))
    IntegrableOn f (Ioi 0) ∧
      (∫ s in Ioi (0 : ℝ), f s) = Gamma (1-α) * x^((n : ℝ)-1+α) := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp [zero_pow hn.ne', zero_rpow hp.ne']
  have he : (fun s : ℝ ↦ s ^ (-α) * (x^n * exp (-s*x))) =
      fun s : ℝ ↦ x^n * (s^((1-α)-1) * exp (-(x*s))) := by
    funext s
    rw [show (1-α)-1 = -α by ring, neg_mul, mul_comm s x, mul_left_comm]
  dsimp only
  rw [he, integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi (by linarith) h]
  constructor
  · apply Integrable.const_mul
    simpa only [IntegrableOn, rpow_one, neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (s := (1-α)-1) (by linarith) one_pos h
  · rw [one_div, inv_rpow h.le, ← rpow_neg h.le, ← rpow_natCast,
      ← mul_assoc, ← rpow_add h, show (n : ℝ) + -(1-α) = n-1+α by ring, mul_comm]

theorem fractionalPositive_checked : fractionalPositive := by
  intro S _ ν _ X n α hm hx hn hi ha hp
  let F := fun (s : ℝ) (ω : S) ↦ s ^ (-α) * (X ω^n * exp (-s*X ω))
  have hmoment : Integrable (fun ω ↦ X ω ^ ((n : ℝ)-1+α)) ν := by
    refine ((integrable_const (1 : ℝ)).add hi).mono' (by fun_prop) ?_
    filter_upwards [hx] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg hω _)]
    rcases le_total (X ω) 1 with h | h
    · exact (rpow_le_one hω h hp.le).trans (le_add_of_nonneg_right (pow_nonneg hω _))
    · exact (rpow_le_rpow_of_exponent_le h (show (n : ℝ)-1+α ≤ n by linarith [ha.2])).trans
        (by rw [rpow_natCast]; exact le_add_of_nonneg_left zero_le_one)
  have hF : Integrable (Function.uncurry F) ((volume.restrict (Ioi 0)).prod ν) := by
    refine (integrable_prod_iff' (by unfold F Function.uncurry; fun_prop)).mpr ⟨?_, ?_⟩
    · exact hx.mono fun ω hω ↦ (fractional_kernel hn ha.2 hp hω).1
    · apply (hmoment.const_mul (Gamma (1-α))).congr
      filter_upwards [hx] with ω hω
      refine (fractional_kernel hn ha.2 hp hω).2.symm.trans ?_
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      dsimp only [Function.uncurry, F]
      rw [Real.norm_eq_abs, abs_of_nonneg]
      exact mul_nonneg (rpow_nonneg (le_of_lt hs) _) (mul_nonneg (pow_nonneg hω _) (exp_pos _).le)
  have hf (s : ℝ) : (∫ ω, F s ω ∂ν) = s ^ (-α) * dampedMoment ν X n s :=
    integral_const_mul _ _
  have hd : IntegrableOn (fun s : ℝ ↦ s ^ (-α) * dampedMoment ν X n s) (Ioi 0) := by
    simpa only [IntegrableOn, Function.uncurry_apply_pair, hf] using hF.integral_prod_left
  have he : (∫ s in Ioi (0 : ℝ), s ^ (-α) * dampedMoment ν X n s) =
      Gamma (1-α) * ∫ ω, X ω ^ ((n : ℝ)-1+α) ∂ν := by
    simp_rw [← hf]
    rw [integral_integral_swap hF, ← integral_const_mul]
    exact integral_congr_ae (hx.mono fun ω hω ↦ (fractional_kernel hn ha.2 hp hω).2)
  have hg : (fun s : ℝ ↦ s ^ (-α) * iteratedDeriv n (laplace ν X) s) =ᵐ[volume.restrict (Ioi 0)]
      fun s ↦ (-1 : ℝ)^n * (s ^ (-α) * dampedMoment ν X n s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [laplace_jet hm hx n hs, mul_left_comm]
  have hpos := Gamma_pos_of_pos (sub_pos.mpr ha.2)
  refine ⟨hd, (hd.const_mul _).congr hg.symm, ?_, ?_, ?_⟩
  · rw [laplace_eq_mgf]
    exact fun s hs ↦ (ProbabilityTheory.analyticAt_mgf
      (laplace_domain hm hx hs)).contDiffAt.contDiffWithinAt
  · rw [he, ← mul_assoc, one_div, inv_mul_cancel₀ hpos.ne', one_mul]
  · rw [integral_congr_ae hg, integral_const_mul, he, ← mul_assoc, div_mul_eq_mul_div,
      ← mul_pow, neg_one_mul, neg_neg, one_pow, one_div, inv_mul_cancel_left₀ hpos.ne']

end

theorem order_pos (p : ℝ) : 0 < order p := Nat.succ_pos _

theorem frac_mem {p : ℝ} (hp : 0 < p) : frac p ∈ Ico (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (Nat.floor_le hp.le), sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one p)⟩

theorem order_frac (p : ℝ) : (order p : ℝ) - 1 + frac p = p := by
  unfold order frac
  push_cast
  ring

theorem one_le_gammaFactor {p : ℝ} (hp : 0 < p) : 1 ≤ gammaFactor p := by
  have h := frac_mem hp
  have h' : 1 - frac p ∈ Ioc (0 : ℝ) 1 :=
    ⟨sub_pos.mpr h.2, sub_le_self _ h.1⟩
  exact Gamma_one ▸ Gamma_strictAntiOn_Ioc.antitoneOn h' ⟨one_pos, le_rfl⟩ h'.2

theorem gammaFactor_pos {p : ℝ} (hp : 0 < p) : 0 < gammaFactor p :=
  zero_lt_one.trans_le (one_le_gammaFactor hp)

theorem measurable_U {t : ℝ} (ht : 0 < t) : Measurable (U t) := by
  have h : 0 < 2*t := by positivity
  unfold U
  simp only [Z, dite_eq_left h]
  exact (Lp.stronglyMeasurable _).measurable.mul_const _

theorem U_ae_nonneg {t : ℝ} (ht : 0 < t) : ∀ᵐ ω ∂P, 0 ≤ U t ω :=
  (positiveSHE_checked (2*t) 0 (by positivity)).mono fun _ h ↦
    (mul_pos h (exp_pos _)).le

theorem split_at_one {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    (∫ s in Ioi (0 : ℝ), f s) = (∫ s in Ioo (0 : ℝ) 1, f s) + ∫ s in Ioi (1 : ℝ), f s := by
  rw [setIntegral_congr_set (f := f) (Ioo_ae_eq_Ioc (a := 0) (b := 1)),
    ← setIntegral_union (s := Ioc (0 : ℝ) 1) (t := Ioi 1) (disjoint_left.mpr fun _ hx hy ↦ not_lt.mpr hx.2 hy) measurableSet_Ioi
      (hf.mono_set Ioc_subset_Ioi_self) (hf.mono_set (Ioi_subset_Ioi zero_le_one)),
    Ioc_union_Ioi_eq_Ioi zero_le_one]

theorem truncation_checked : truncation := by
  intro p t hp ht
  have hn : 0 < (order p : ℝ) := by exact_mod_cast order_pos p
  have hi := fractionalPositive_checked P (U t) (order p) (frac p)
    (measurable_U ht) (U_ae_nonneg ht) (order_pos p)
    (by simpa only [rpow_natCast] using finiteMoments_checked _ t hn ht)
    (frac_mem hp) (by rwa [order_frac])
  have hm := hi.2.2.2.1
  dsimp only at hm
  rw [order_frac, split_at_one hi.1] at hm
  unfold moment truncated B₁ weight gammaFactor
  rw [hm, add_comm (_ * _) (_ * _), mul_add, one_div]
  have he : (∫ s in Ioo (0 : ℝ) 1, s^(-frac p) *
      iteratedDeriv (order p) (laplace P (U t)) s) =
      (-1 : ℝ)^(order p) * (∫ s in Ioo (0 : ℝ) 1, s^(-frac p) *
        dampedMoment P (U t) (order p) s) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    dsimp only
    rw [laplace_jet (measurable_U ht) (U_ae_nonneg ht) _ hs.1, mul_left_comm]
  rw [he, ← mul_assoc (_ / _) _ _, div_mul_eq_mul_div, ← mul_pow, neg_one_mul, neg_neg,
    one_pow, one_div, add_comm]

private theorem damped_le {ν : Measure Ω} [IsProbabilityMeasure ν]
    {Y : Ω → ℝ} (hy : ∀ᵐ ω ∂ν, 0 ≤ Y ω) (n : ℕ) {s : ℝ} (hs : 0 < s) :
    0 ≤ dampedMoment ν Y n s ∧ dampedMoment ν Y n s ≤ (n : ℝ)^n / s^n := by
  have h : 0 ≤ᵐ[ν] (fun ω ↦ Y ω^n * exp (-s * Y ω)) :=
    hy.mono fun ω hω ↦ mul_nonneg (pow_nonneg hω _) (exp_pos _).le
  refine ⟨integral_nonneg_of_ae h, ?_⟩
  have hb : ∀ᵐ ω ∂ν, Y ω ^ n * exp (-s * Y ω) ≤ (n : ℝ)^n / s^n := by
    filter_upwards [hy] with ω hω
    have hfac : (n.factorial : ℝ) ≤ (n : ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
    have h₁ := (div_le_iff₀ (by positivity : (0 : ℝ) < n.factorial)).mp
      (pow_div_factorial_le_exp (s * Y ω) (mul_nonneg hs.le hω) n)
    rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by positivity),
      mul_comm, ← mul_pow, mul_comm _ (exp _)]
    exact h₁.trans (mul_le_mul_of_nonneg_left hfac (exp_pos _).le)
  simpa only [dampedMoment, integral_const, probReal_univ, one_smul] using
    integral_mono_of_nonneg h (integrable_const _) hb

theorem firstError_checked : firstError := by
  refine ⟨1, one_pos, ?_⟩
  intro p t hp ht
  let n := order p
  have hg := one_le_gammaFactor hp
  have hn := fun {s : ℝ} (hs : 0 < s) ↦ damped_le (U_ae_nonneg ht) n hs
  let f := fun s : ℝ ↦ weight p s * dampedMoment P (U t) n s
  have hf : 0 ≤ᵐ[volume.restrict (Ioi 1)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have h := zero_lt_one.trans (show 1 < s from hs)
    exact mul_nonneg (rpow_nonneg h.le _) (hn h).1
  have hB : 0 ≤ B₁ p t :=
    mul_nonneg (inv_nonneg.mpr (zero_le_one.trans hg)) (integral_nonneg_of_ae hf)
  refine ⟨hB, ?_⟩
  have he : -p-1 < -1 := by linarith
  have hi := (integrableOn_Ioi_rpow_of_lt he one_pos).mul_const ((n : ℝ)^n)
  have hb : (∫ s in Ioi (1 : ℝ), f s) ≤ ∫ s in Ioi (1 : ℝ), s^(-p-1) * (n : ℝ)^n := by
    apply integral_mono_of_nonneg hf hi
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have h := zero_lt_one.trans (show 1 < s from hs)
    refine (mul_le_mul_of_nonneg_left (hn h).2 (rpow_nonneg h.le (-frac p))).trans ?_
    have hpow : -p-1 = -frac p - (n : ℝ) := by
      dsimp [n]; linarith [order_frac p]
    rw [hpow, rpow_sub h, rpow_natCast, div_mul_eq_mul_div, mul_div_assoc]
  rw [integral_mul_const, integral_Ioi_rpow_of_lt he one_pos, one_rpow,
    sub_add_cancel, neg_div_neg_eq, one_div] at hb
  rw [abs_of_nonneg hB, one_mul]
  exact (mul_le_of_le_one_left (integral_nonneg_of_ae hf) (inv_le_one_of_one_le₀ hg)).trans hb

end KPZLDP
