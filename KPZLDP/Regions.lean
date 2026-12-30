module

public import KPZLDP.Products

/-! Integrate the five cases of (4.25)–(4.31) as two Gaussian pieces and one linear tail. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

variable {L n : ℕ} {p p₀ t : ℝ}

private theorem active_nonempty {m : Orders L n} (hn : 0 < n) (hm : m ∈ multi L n) :
    1 ≤ (active m).card := by
  by_contra h
  have hz := Finset.card_eq_zero.mp (show (active m).card = 0 by omega)
  have he := sum_active hm
  rw [hz, Finset.sum_empty] at he
  omega

private theorem regions (hp₀ : 0 < p₀) (hp : p₀ ≤ p) (hL : 2 ≤ L)
    {m : Orders L (order p)} (hm : m ∈ multi L (order p)) :
    let N : ℝ := order p
    let b := min (p₀/3) (1/3)
    let H := growth p - kappa p
    ∃ c z w : ℝ, 0 ≤ c ∧ c ≤ N^2/4 ∧
      (∀ σ ∈ Ioc 0 c,
        exponentM p m σ ≤ H - b*(√σ-z)^2 ∨ exponentM p m σ ≤ H - b*(√σ-w)^2) ∧
      ∀ σ ∈ Ioi c, exponentM p m σ ≤ H - (1-frac p)*(σ-c) := by
  intro N b H
  let l := (L : ℝ)
  have hp' := hp₀.trans_le hp
  have hl : 2 ≤ l := by dsimp [l]; exact_mod_cast hL
  have hn : 1 ≤ N := by dsimp [N]; exact_mod_cast order_pos p
  have hcases := exponentCases_checked p hp' L hL m hm
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := exponentGaps_checked p hp' L hL
  have hk : kappa p ≤ 1/6 := min_le_left _ _
  have hk' : kappa p ≤ p^3/16 := min_le_right _ _
  have hb : b ≤ 1/3 := min_le_right _ _
  have hb' : b ≤ p/3 := (min_le_left _ _).trans (by linarith)
  have hsmall (σ) (hσ : 0 ≤ σ) (h : σ ≤ 1/4) :
      exponentM p m σ ≤ H - b*(√σ-p/(2*l))^2 := by
    have hu := ((hcases σ hσ).1 h).2
    have hsq := mul_le_mul_of_nonneg_right hb' (sq_nonneg (√σ-p/(2*l)))
    dsimp [H,l] at *
    linarith only [h₁,hk',hu,hsq]
  have hquarter : 1/4 ≤ N^2/4 := by nlinarith
  by_cases hr : (active m).card = 1
  · let w := if l < p then (p-l+1)/2 else 1/2
    refine ⟨N^2/4, p/(2*l), w, by positivity,le_rfl,?_,?_⟩
    · intro σ hσ
      rcases le_or_gt σ (1/4) with h|h
      · exact Or.inl (hsmall σ hσ.1.le h)
      right
      have hu := (hcases σ hσ.1.le).2.2.2.2 hr ⟨h,hσ.2⟩
      have hs := mul_le_mul_of_nonneg_right hb (sq_nonneg (√σ-w))
      by_cases hlt : l < p
      · have hu' := hu.2.2.1 hlt
        have hv := h₄ hlt
        rw [show w = (p-l+1)/2 from ite_eq_left hlt] at hs ⊢
        dsimp [H,l] at *
        linarith only [hu',hv,hk,hs]
      · have hu' := hu.2.2.2 (le_of_not_gt hlt)
        rw [show w = 1/2 from ite_eq_right hlt] at hs ⊢
        have hle : b ≤ 1 := by linarith
        have hv := mul_le_mul_of_nonneg_right hle (sq_nonneg (√σ-1/2))
        dsimp [H,l] at *
        linarith only [hu',h₅,hk,hv]
    · intro σ hσ
      have hu := (hcases σ (le_trans (by positivity : 0 ≤ N^2/4) (le_of_lt hσ))).2.2.2.1 hr hσ
      have hneg := mul_nonneg (show 0 ≤ l-1 by linarith) (sub_nonneg.mpr (le_of_lt hσ))
      dsimp [H,l,N] at *
      linarith only [hu,hneg,h₃,hk]
  · have hr' : 2 ≤ (active m).card := by have := active_nonempty (order_pos p) hm; omega
    have hn' : (2 : ℝ) ≤ order p := by exact_mod_cast hr'.trans (card_active_le hm)
    refine ⟨1/4,p/(2*l),0,by norm_num,hquarter,fun σ h ↦ Or.inl (hsmall σ h.1.le h.2),?_⟩
    intro σ hσ
    have hu := (hcases σ (le_trans (by norm_num : (0 : ℝ) ≤ 1/4) (le_of_lt hσ))).2.2.1 hσ hr'
    dsimp [H]
    linarith only [hu,h₂ hn',hk]

private def gauss (t b z σ : ℝ) := exp (-(t*b)*(√σ-z)^2)

private theorem gaussian_region {b c N : ℝ} (ht : 0 < t) (hb : 0 < b) (hN : 0 ≤ N)
    (hc : 0 ≤ c) (hc' : c ≤ N^2/4) (z : ℝ) :
    (∫ σ in Ioc (0 : ℝ) c, gauss t b z σ) ≤ N * √(π/(t*b)) := by
  let f := fun x : ℝ ↦ exp (-(t*b)*x^2)
  have hi := (integrable_comp_sub_left f z).mpr (integrable_exp_neg_mul_sq (mul_pos ht hb))
  have h := square_substitution le_rfl (sqrt_nonneg c) (gauss t b z)
  rw [zero_pow (by decide : 2 ≠ 0),sq_sqrt hc,integral_Icc_eq_integral_Ioc] at h
  rw [h, ← integral_gaussian, ← integral_sub_left_eq_self f volume z, ← integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s := Icc 0 (√c)) (hi.const_mul N)
    (Eventually.of_forall fun x ↦ mul_nonneg hN (exp_pos _).le))
  have hroot : √c ≤ N/2 := sqrt_le_iff.mpr ⟨by positivity,by linarith⟩
  apply setIntegral_mono_on _ (hi.const_mul _).integrableOn measurableSet_Icc
  · intro x hx
    dsimp only [gauss,f]
    rw [sqrt_sq hx.1,sub_sq_comm x z]
    exact mul_le_mul_of_nonneg_right (by linarith [hx.2]) (exp_pos _).le
  · apply Continuous.integrableOn_Icc
    unfold gauss; fun_prop

private theorem linear_region {c a H : ℝ} (ht : 0 < t) (ha : 0 < a) :
    IntegrableOn (fun σ ↦ exp (t*(H-a*(σ-c)))) (Ioi c) ∧
    (∫ σ in Ioi c, exp (t*(H-a*(σ-c)))) = exp (t*H)/(t*a) := by
  have he : (fun σ ↦ exp (t*(H-a*(σ-c)))) =
      fun σ ↦ exp (t*(H+a*c)) * exp (-(t*a)*σ) := by
    funext σ; rw [← exp_add]; congr 1; ring
  have h := neg_lt_zero.mpr (mul_pos ht ha)
  rw [he,integral_const_mul,integral_exp_mul_Ioi h]
  refine ⟨(integrableOn_exp_mul_Ioi h c).const_mul _,?_⟩
  rw [neg_div_neg_eq, ← mul_div_assoc, ← exp_add]
  congr 2; ring

theorem exponent_integral (hp₀ : 0 < p₀) (hp : p₀ ≤ p) (ht : 0 < t) (hL : 2 ≤ L)
    {m : Orders L (order p)} (hm : m ∈ multi L (order p)) :
    let H := growth p - kappa p
    let b := min (p₀/3) (1/3)
    (∫ σ in Ioi 0, exp (t*exponentM p m σ)) ≤
      exp (t*H) * (2*order p*√(π/(t*b))) + exp (t*H)/(t*(1-frac p)) := by
  intro H b
  obtain ⟨c,z,w,hc,hc',h₁,h₂⟩ := regions hp₀ hp hL hm
  let f := fun σ ↦ exp (t*exponentM p m σ)
  have hp' := hp₀.trans_le hp
  have hb : 0 < b := by unfold b; positivity
  have hi : IntegrableOn f (Ioi 0) := integrable_exponentM hp' ht _
  have hd : Disjoint (Ioc (0 : ℝ) c) (Ioi c) :=
    disjoint_left.mpr fun _ hx hy ↦ not_lt.mpr hx.2 hy
  have hu := hi.mono_set (show Ioc 0 c ⊆ Ioi 0 from Ioc_subset_Ioi_self)
  have hv := hi.mono_set (Ioi_subset_Ioi hc)
  have he := setIntegral_union hd measurableSet_Ioi hu hv
  rw [Ioc_union_Ioi_eq_Ioi hc] at he
  change (∫ σ in Ioi 0, f σ) ≤ _
  rw [he]
  refine add_le_add ?_ ?_
  · have hg (x : ℝ) : IntegrableOn (gauss t b x) (Ioc 0 c) :=
      (Continuous.integrableOn_Icc (a := 0) (b := c)
        (show Continuous (gauss t b x) by unfold gauss; fun_prop)).mono_set Ioc_subset_Icc_self
    have hbound : (∫ σ in Ioc 0 c, f σ) ≤
        ∫ σ in Ioc 0 c, exp (t*H)*(gauss t b z σ + gauss t b w σ) := by
      apply setIntegral_mono_on hu (((hg z).add (hg w)).const_mul _) measurableSet_Ioc
      intro σ hσ
      have hx (y : ℝ) (hy : exponentM p m σ ≤ H-b*(√σ-y)^2) :
          f σ ≤ exp (t*H) * gauss t b y σ := by
        unfold f gauss
        rw [← exp_add,exp_le_exp]
        linarith only [mul_le_mul_of_nonneg_left hy ht.le]
      rw [Pi.add_apply,mul_add]
      rcases h₁ σ hσ with hz|hw
      · exact (hx z hz).trans (le_add_of_nonneg_right (by unfold gauss; positivity))
      · exact (hx w hw).trans (le_add_of_nonneg_left (by unfold gauss; positivity))
    rw [integral_const_mul, integral_add (hg z) (hg w)] at hbound
    refine hbound.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
    have hg' := gaussian_region ht hb (Nat.cast_nonneg (order p)) hc hc'
    exact (add_le_add (hg' z) (hg' w)).trans_eq (by ring)
  · obtain ⟨hi',he'⟩ := linear_region (H := H) (c := c) ht (sub_pos.mpr (frac_mem hp').2)
    exact (setIntegral_mono_on hv hi' measurableSet_Ioi fun σ hσ ↦
      exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h₂ σ hσ) ht.le)).trans_eq he'

private theorem gamma_reciprocal :
    ∃ D : ℝ, 0 < D ∧ ∀ p : ℝ, 0 < p → ((1-frac p)*gammaFactor p)⁻¹ ≤ D := by
  obtain ⟨x,hx,h⟩ := exists_isMinOn_Gamma_Ioi
  have hG := Gamma_pos_of_pos (show 0 < x by linarith [hx.1])
  refine ⟨(Gamma x)⁻¹, by positivity, ?_⟩
  intro p hp
  have ha := sub_pos.mpr (frac_mem hp).2
  rw [gammaFactor, ← Gamma_add_one ha.ne']
  exact inv_anti₀ hG (h (show 1-frac p+1 ∈ Ioi (0 : ℝ) by rw [mem_Ioi]; positivity))

private theorem combine_coefficients {C D b t₀ : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t)
    (hp : 0 < p) (hL : 2 ≤ L) (hC : 0 < C) (hb : 0 < b) (hD : 0 < D)
    (hg : ((1-frac p)*gammaFactor p)⁻¹ ≤ D) :
    let n := order p
    let R := 1+2*√(π/b)+D/√t₀
    let H := growth p - kappa p
    t*C^L*n.factorial/gammaFactor p *
      (exp (t*H) * (2*n*√(π/(t*b))) + exp (t*H)/(t*(1-frac p))) ≤
      (n : ℝ)*n.factorial*(C*R)^L*errorScale p t := by
  intro n R H
  have ht' := ht₀.trans_le ht
  have ht₁ := sqrt_pos.mpr ht'
  have hγ := gammaFactor_pos hp
  have hα := sub_pos.mpr (frac_mem hp).2
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast order_pos p
  have hR : 1 ≤ R := by
    unfold R
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  let J := ((1-frac p)*gammaFactor p)⁻¹
  let K := 2*√(π/b)
  have h₁ : K * (gammaFactor p)⁻¹ ≤ K :=
    mul_le_of_le_one_right (by unfold K; positivity) (inv_le_one_of_one_le₀ (one_le_gammaFactor hp))
  have h₂ : J/√t ≤ D/√t₀ :=
    div_le_div₀ hD.le hg (sqrt_pos.mpr ht₀) (sqrt_le_sqrt ht)
  have h₃ : (n : ℝ)* (K * (gammaFactor p)⁻¹) + J/√t ≤ n * R^L := by
    refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg n))
      (h₂.trans (le_mul_of_one_le_left (by positivity) hn))).trans ?_
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact (show K+D/√t₀ ≤ R by unfold R K; linarith).trans (le_self_pow₀ hR (by omega))
  have he : errorScale p t = √t * exp (t*H) := by
    rw [errorScale, sqrt_eq_rpow, show t*H = p^3*t/12-kappa p*t by dsimp [H,growth]; ring]
  have hs : √(π/(t*b)) = √(π/b)/√t := by
    rw [← sqrt_div (by positivity)]; congr 1; ring
  have h₄ := mul_le_mul_of_nonneg_left h₃
    (by positivity : (0 : ℝ) ≤ n.factorial*C^L*(√t*exp (t*H)))
  rw [he,hs,mul_pow C]
  refine Eq.trans_le ?_ (h₄.trans_eq (by ring))
  dsimp only [J,K]
  field_simp
  ring_nf
  simp only [sq_sqrt ht'.le]
  ring

open HalfSpaceKPZ.Polymer
open scoped ENNReal

theorem measurable_trace (n : ℕ) (t : ℝ) : Measurable (fun s ↦ trK n s t) := by
  have ha := continuous_airyAi.measurable
  unfold trK
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  dsimp only [Function.uncurry,kernelJet]
  by_cases h : n = 0
  · simp only [ite_eq_left h, kernel, airyRealLaplaceKernel]
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    unfold Function.uncurry; fun_prop
  · simp only [ite_eq_right h, vJet]
    apply StronglyMeasurable.const_mul
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    unfold Function.uncurry; fun_prop

theorem trace_uniform (h : lemma4_1) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ unitSegment, ∀ n : ℕ,
      |trK n s t| ≤ n.factorial*C*exp (t*((n : ℝ)+1)^3/12) := by
  obtain ⟨C,hC,g⟩ := h (t/2) (half_pos ht)
  refine ⟨C,hC,?_⟩
  intro s hs n
  have he : ∃ σ : ℝ≥0∞, laplaceParam t σ = s := by
    rcases hs.1.eq_or_lt with h₀|h₀
    · exact ⟨⊤, by simp [laplaceParam,h₀.symm]⟩
    have hl : 0 ≤ -log s/t := div_nonneg (neg_nonneg.mpr (log_nonpos h₀.le hs.2)) ht.le
    refine ⟨ENNReal.ofReal (-log s/t),?_⟩
    simp only [laplaceParam, ENNReal.ofReal_ne_top,ite_false,ENNReal.toReal_ofReal hl]
    rw [show -t*(-log s/t) = log s by field_simp,exp_log h₀]
  obtain ⟨σ,rfl⟩ := he
  have hu (q : ℝ) (hq : 0 < q) : peakTo q σ ≤ q^3/12 := by
    unfold peakTo
    split
    · exact (phasePeak_checked q hq).2.2.le
    · exact phase_le_peak hq (by positivity)
  by_cases hn : n = 0
  · subst n
    simp only [Nat.factorial_zero,Nat.cast_one,one_mul,Nat.cast_zero,zero_add,one_pow,mul_one]
    refine (g σ t (half_lt_self ht) 1 one_pos).1.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    unfold traceEnvelope
    split
    · positivity
    · rw [exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left (hu 1 one_pos) ht.le,
        mul_nonneg ht.le (ENNReal.toReal_nonneg (a := σ))]
  · refine (g σ t (half_lt_self ht) n (Nat.pos_of_ne_zero hn)).2.trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((hu n (by positivity)).trans (by gcongr; linarith)) ht.le

theorem product_integrable (h : lemma4_1) (hp : 0 < p) (ht : 0 < t)
    (m : Orders L n) : IntegrableOn (fun s ↦ weight p s * trProduct m s t) (Ioo 0 1) := by
  obtain ⟨C,hC,hb⟩ := trace_uniform h ht
  have hw : IntegrableOn (weight p) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr (by linarith [(frac_mem hp).2])
  apply hw.mul_bdd (c := ∏ i, (m i).val.factorial*C*exp (t*(((m i).val : ℝ)+1)^3/12))
  · apply Measurable.aestronglyMeasurable
    unfold trProduct
    apply Finset.measurable_prod
    intro i _
    simpa only [Real.norm_eq_abs] using (measurable_trace (m i).val t).norm
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [trProduct,Real.norm_eq_abs,abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hb _ (Ioo_subset_Icc_self hs) _

theorem proposition4_6_of_regions (he : exponentialReduction) (htr : lemma4_1) :
    proposition4_6 := by
  intro t₀ p₀ ht₀ hp₀
  obtain ⟨C,hC,h⟩ := he t₀ p₀ ht₀ hp₀
  obtain ⟨D,hD,g⟩ := gamma_reciprocal
  let b := min (p₀/3) (1/3)
  have hb : 0 < b := by unfold b; positivity
  refine ⟨C*(1+2*√(π/b)+D/√t₀), by positivity, ?_⟩
  intro t p ht hp L hL m hm
  have hp' := hp₀.trans_le hp
  have ht' := ht₀.trans ht
  have hg := gammaFactor_pos hp'
  refine ⟨product_integrable htr hp' ht' m, ?_⟩
  exact (h t p ht.le hp L hL m hm).2.trans ((mul_le_mul_of_nonneg_left
    (exponent_integral hp₀ hp ht' hL hm) (by positivity)).trans
    (combine_coefficients ht₀ ht.le hp' hL hC hb hD (g p hp')))

end KPZLDP
