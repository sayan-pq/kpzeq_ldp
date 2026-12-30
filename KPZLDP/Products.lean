module

public import KPZLDP.TraceEstimates

/-! The exponential substitution (4.21)–(4.24), including integrability of the majorant. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

open scoped ENNReal
variable {L n : ℕ}

private theorem exponential_substitution {t : ℝ} (ht : 0 < t) (g : ℝ → ℝ) :
    (∫ s in Ioo (0 : ℝ) 1, g s) =
      ∫ σ in Ioi (0 : ℝ), t*exp (-t*σ)*g (exp (-t*σ)) := by
  let f := fun σ ↦ exp (-t*σ)
  have hd : ∀ σ ∈ Ioi (0 : ℝ), HasDerivWithinAt f (-t*exp (-t*σ)) (Ioi 0) σ := by
    intro σ _
    simpa [f,mul_comm] using
      ((hasDerivAt_id' σ).const_mul (-t)).exp.hasDerivWithinAt (s := Ioi 0)
  have hinj : InjOn f (Ioi 0) :=
    fun _ _ _ _ h ↦ mul_left_cancel₀ (neg_ne_zero.mpr ht.ne') (exp_injective h)
  have hi : f '' Ioi 0 = Ioo 0 1 := by
    ext s
    constructor
    · rintro ⟨σ,hσ,rfl⟩
      exact ⟨exp_pos _,exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht) hσ)⟩
    · intro hs
      exact ⟨log s / -t, div_pos_of_neg_of_neg (log_neg hs.1 hs.2) (neg_lt_zero.mpr ht),
        by unfold f; rw [mul_div_cancel₀ _ (neg_ne_zero.mpr ht.ne'), exp_log hs.1]⟩
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj g
  simpa only [hi, abs_mul, abs_neg, abs_of_pos ht, abs_of_pos (exp_pos _), smul_eq_mul] using h

theorem integrable_exponentM {p t : ℝ} (hp : 0 < p) (ht : 0 < t) (m : Orders L n) :
    IntegrableOn (fun σ ↦ exp (t*exponentM p m σ)) (Ioi 0) := by
  let A : ℝ := (L-(active m).card : ℕ)*(1/12 : ℝ) +
    ∑ i ∈ active m, ((m i).val : ℝ)^3/12
  have ha := (frac_mem hp).2
  have hd : t*(frac p-1) < 0 := mul_neg_of_pos_of_neg ht (by linarith)
  have hc : Continuous (fun σ ↦ exp (t*exponentM p m σ)) := by
    unfold exponentM clipped phase
    fun_prop
  refine ((integrableOn_exp_mul_Ioi hd 0).const_mul (exp (t*A))).mono'
    hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with σ hσ
  have h₀ : clipped 1 σ ≤ 1/12 := by
    simpa [clipped] using phase_le_peak one_pos (x := min (√σ) (1/2)) (by positivity)
  have hsum : (∑ i ∈ active m, clipped (m i).val σ) ≤
      ∑ i ∈ active m, ((m i).val : ℝ)^3/12 := by
    refine Finset.sum_le_sum fun i hi ↦ phase_le_peak ?_ (by positivity)
    exact_mod_cast (show 0 < (m i).val from (Finset.mem_filter.mp hi).2)
  have hr : (active m).card ≤ L := by simpa using Finset.card_le_univ (active m)
  have hr' : ((active m).card : ℝ) ≤ L := by exact_mod_cast hr
  rw [Real.norm_of_nonneg (exp_pos _).le, ← exp_add, exp_le_exp, mul_assoc, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ ht.le
  dsimp only [A,exponentM]
  linarith only [hsum, mul_le_mul_of_nonneg_left h₀
    (by positivity : (0 : ℝ) ≤ (L-(active m).card : ℕ)),
    mul_le_mul_of_nonneg_right hr' (le_of_lt hσ)]

private theorem transformed_eq (p t : ℝ) (m : Orders L n) (σ : ℝ) :
    transformed p t m σ = t * (∏ i ∈ active m, ((m i).val.factorial : ℝ)) *
      exp (t*exponentM p m σ) := by
  have hr : (active m).card ≤ L := by simpa using Finset.card_le_univ (active m)
  unfold transformed
  rw [Finset.prod_mul_distrib, ← exp_sum, ← exp_natCast_mul]
  have he : t*exponentM p m σ = t*σ*frac p +
      ((L-(active m).card : ℕ) : ℝ)*(t*clipped 1 σ - t*σ) +
      (∑ i ∈ active m, t*clipped (m i).val σ) + -t*σ := by
    simp only [exponentM,Nat.cast_sub hr, ← Finset.mul_sum]
    ring
  rw [he,exp_add,exp_add,exp_add]
  ring

private theorem trace_product {C σ t : ℝ} (hσ : 0 ≤ σ) (hC : 0 < C) (m : Orders L n)
    (hb : ∀ n : ℕ, 0 < n →
      |trK 0 (laplaceParam t (ENNReal.ofReal σ)) t| ≤ C*traceEnvelope t (ENNReal.ofReal σ) ∧
      |trK n (laplaceParam t (ENNReal.ofReal σ)) t| ≤
        n.factorial*C*exp (t*peakTo n (ENNReal.ofReal σ))) :
    trProduct m (exp (-t*σ)) t ≤
      C^L * exp (t*clipped 1 σ - t*σ)^(L-(active m).card) *
      (∏ i ∈ active m, (m i).val.factorial * exp (t*clipped (m i).val σ)) := by
  simp only [laplaceParam,traceEnvelope,peakTo,ENNReal.ofReal_ne_top,ite_false,
    ENNReal.toReal_ofReal hσ] at hb
  let f := fun i ↦ |trK (m i).val (exp (-t*σ)) t|
  let g := fun i ↦ ((m i).val.factorial : ℝ) * exp (t*clipped (m i).val σ)
  let a := exp (t*clipped 1 σ - t*σ)
  have hs := Finset.subset_univ (active m)
  have h₀ : (∏ i ∈ Finset.univ \ active m, f i) ≤
      ∏ _i ∈ Finset.univ \ active m, C*a := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) ?_
    intro i hi
    have hz : (m i).val = 0 := Nat.eq_zero_of_not_pos fun h ↦
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    dsimp [f]; rw [hz]
    exact (hb 1 one_pos).1
  have h₁ : (∏ i ∈ active m, f i) ≤ ∏ i ∈ active m, C*g i := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) ?_
    intro i hi
    dsimp [g]; rw [mul_left_comm, ← mul_assoc]
    exact (hb _ (Finset.mem_filter.mp hi).2).2
  have h₂ := mul_le_mul h₀ h₁ (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
    (Finset.prod_nonneg fun _ _ ↦ mul_nonneg hC.le (exp_pos _).le)
  have hr : (active m).card ≤ L := by simpa using Finset.card_le_univ (active m)
  rw [Finset.prod_sdiff hs, Finset.prod_const, Finset.card_sdiff_of_subset hs,
    Finset.card_univ,Fintype.card_fin,Finset.prod_mul_distrib,Finset.prod_const,mul_pow] at h₂
  refine h₂.trans_eq ?_
  rw [show C^L = C^(L-(active m).card) * C^(active m).card by rw [← pow_add, Nat.sub_add_cancel hr]]
  dsimp only [a,g]; ring

theorem exponentialReduction_of_trace (hb : lemma4_1) : exponentialReduction := by
  intro t₀ p₀ ht₀ hp₀
  obtain ⟨C,hC,h⟩ := hb (t₀/2) (half_pos ht₀)
  refine ⟨C,hC,?_⟩
  intro t p ht hp L _ m hm
  have ht' := ht₀.trans_le ht
  have hp' := hp₀.trans_le hp
  have hg := gammaFactor_pos hp'
  have hi := integrable_exponentM hp' ht' m
  let k := ∏ i ∈ active m, ((m i).val.factorial : ℝ)
  have he : transformed p t m = fun σ ↦ t*k*exp (t*exponentM p m σ) :=
    funext (transformed_eq p t m)
  have hi' : IntegrableOn (transformed p t m) (Ioi 0) := by rw [he]; exact hi.const_mul _
  have hbound : productIntegral p t m ≤
      C^L / gammaFactor p * ∫ σ in Ioi 0, transformed p t m σ := by
    rw [productIntegral, exponential_substitution ht', div_eq_inv_mul, mul_assoc,
      ← integral_const_mul (C^L)]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hg.le)
    apply integral_mono_of_nonneg _ (hi'.const_mul _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with σ hσ
      have hprod := trace_product (le_of_lt hσ) hC m
        (h (ENNReal.ofReal σ) t ((half_lt_self ht₀).trans_le ht))
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod
        (show 0 ≤ weight p (exp (-t*σ)) from rpow_nonneg (exp_pos _).le _))
        (mul_nonneg ht'.le (exp_pos _).le)).trans_eq ?_
      dsimp only [weight,transformed]
      rw [← exp_mul, show -t*σ* -frac p = t*σ*frac p by ring]
      ring
    · refine Eventually.of_forall fun σ ↦ ?_
      dsimp only [Pi.zero_apply,weight,trProduct]
      positivity
  refine ⟨hbound,hbound.trans ?_⟩
  have hfac : k ≤ (order p).factorial := by
    have hd := Nat.prod_factorial_dvd_factorial_sum (active m) (fun i ↦ (m i).val)
    rw [sum_active hm] at hd
    dsimp only [k]
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) hd
  have hn : 0 ≤ ∫ σ in Ioi (0 : ℝ), exp (t*exponentM p m σ) :=
    integral_nonneg fun _ ↦ (exp_pos _).le
  rw [he, integral_const_mul]
  calc
    _ = t*C^L*k / gammaFactor p * (∫ σ in Ioi (0 : ℝ), exp (t*exponentM p m σ)) := by ring
    _ ≤ _ := by gcongr

end KPZLDP
