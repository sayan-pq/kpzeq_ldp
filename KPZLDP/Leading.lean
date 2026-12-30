module

public import KPZLDP.Uniform
public import KPZLDP.Calculus
public import KPZLDP.Beta

/-! Integrating the leading trace in §3. The beta integral is taken first in s. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

open HalfSpaceKPZ.Polymer

theorem Phi_nonneg (x : ℝ) : 0 ≤ Φ x := integral_nonneg fun _ ↦ sq_nonneg _

theorem Phi_antitone : Antitone Φ := by
  intro x y hxy
  exact setIntegral_mono_set (airyPrimitive_checked x).1
    (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall fun _ h ↦ Ici_subset_Ici.mpr hxy h)

theorem measurable_Phi : Measurable Φ := Phi_antitone.measurable

theorem scale_pos {t : ℝ} (ht : 0 < t) : 0 < scale t := rpow_pos_of_pos ht _

theorem airyWeight_nonneg (p t r : ℝ) : 0 ≤ airyWeight p t r :=
  mul_nonneg (exp_pos _).le (Phi_nonneg _)

theorem density_nonneg {p t s : ℝ} (hp : 0 < p) (ht : 0 < t) (hs : 0 < s) (r : ℝ) :
    0 ≤ phiDensity p t s r := by
  have hg := gammaFactor_pos hp
  have hc := scale_pos ht
  have h := Phi_nonneg (scale t*r)
  unfold phiDensity weight
  positivity

theorem density_row {p t : ℝ} (hp : 0 < p) (ht : 0 < t) (r : ℝ) :
    IntegrableOn (fun s ↦ phiDensity p t s r) (Ioi 0) ∧
    (∫ s in Ioi (0 : ℝ), phiDensity p t s r) =
      scale t * Gamma (p+1) * airyWeight p t r := by
  let n := order p
  let b := exp (-r*t)
  let g := fun s : ℝ ↦ s ^ (-frac p) / (s+b)^(n+1)
  have he : (n : ℝ)+frac p = p+1 := by dsimp [n]; linarith [order_frac p]
  have hb : (∫ s in Ioi (0 : ℝ), g s) =
      exp ((p+1)*r*t) * (gammaFactor p * Gamma (p+1) / n.factorial) := by
    rw [← he]
    exact (betaIntegral_checked n (order_pos p) _ (frac_mem hp) r t ht).2
  have hg := gammaFactor_pos hp
  have hi : IntegrableOn g (Ioi 0) := by
    by_contra h
    rw [integral_undef h] at hb
    exact (ne_of_gt (by positivity)) hb.symm
  let c := (n.factorial : ℝ) * scale t / gammaFactor p * (b * Φ (scale t*r))
  have hd : (fun s ↦ phiDensity p t s r) = fun s ↦ c * g s := by
    funext s; dsimp only [phiDensity,c,g,weight,b,n]; ring
  rw [hd, integral_const_mul, hb]
  refine ⟨hi.const_mul _, ?_⟩
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have hexp : b * exp ((p+1)*r*t) = exp (p*r*t) := by
    dsimp only [b]; rw [← exp_add]; congr 1; ring
  dsimp only [c,airyWeight]
  rw [← hexp]
  field_simp

theorem integrable_density (hs : lemma2_2) {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    Integrable (Function.uncurry (phiDensity p t))
      ((volume.restrict (Ioi 0)).prod volume) := by
  have hm := measurable_Phi
  refine (integrable_prod_iff' (by unfold Function.uncurry phiDensity weight; fun_prop)).mpr
    ⟨Eventually.of_forall fun r ↦ (density_row hp ht r).1, ?_⟩
  obtain ⟨_,_,h⟩ := hs t p ht hp
  apply ((h t p le_rfl le_rfl).1.const_mul (scale t * Gamma (p+1))).congr
  refine Eventually.of_forall fun r ↦ (density_row hp ht r).2.symm.trans ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs'
  exact (Real.norm_of_nonneg (density_nonneg hp ht hs' r)).symm

private theorem trace_deriv {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : traceFormulas) (n : ℕ) :
    iteratedDeriv n (fun u ↦ trK 0 u t) s = trK n s t := by
  refine Eq.trans ?_ (h n s t hs.le ht).2.2.1
  clear ht h
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDerivWithin_succ, derivWithin_of_mem_nhds (Ici_mem_nhds hs)]
    exact EventuallyEq.deriv_eq (eventuallyEq_of_mem (Ioi_mem_nhds hs) (fun _ h ↦ ih h))

private theorem leading_density (h : traceFormulas) {p t : ℝ} (ht : 0 < t)
    {D : Set ℝ} (hD : MeasurableSet D) (hd : D ⊆ Ioi 0) :
    leadingOn p t D = ∫ s in D, phi p t s := by
  rw [leadingOn, ← integral_const_mul]
  apply setIntegral_congr_fun hD
  intro s hs
  have hs' : 0 < s := hd hs
  dsimp only
  rw [trace_deriv hs' ht h, (h _ s t hs'.le ht).2.2.2, ← integral_const_mul,
    ← integral_const_mul, ← integral_const_mul, phi]
  apply integral_congr_ae
  refine Eventually.of_forall fun r ↦ ?_
  simp only [phiDensity, vJet, ite_eq_right (order_pos p).ne']
  have hsign : (-1 : ℝ)^(order p+1) * (-1 : ℝ)^(order p-1) = 1 := by
    rw [← pow_add, show order p+1+(order p-1) = 2*order p by have := order_pos p; omega,
      pow_mul]; norm_num
  have hsame := congrArg (fun x ↦ x * phiDensity p t s r) hsign
  unfold phiDensity at hsame
  rw [one_mul] at hsame
  exact Eq.trans (by ring) hsame

theorem leadingIntegral_of_trace (h : traceFormulas) (hs : lemma2_2) : leadingIntegral := by
  intro p t hp ht
  have hi := integrable_density hs hp ht
  have ha : A p t = ∫ s in Ioi 0, phi p t s :=
    leading_density h ht measurableSet_Ioi (Subset.refl _)
  refine ⟨hi.integral_prod_left, ha,
    leading_density h ht measurableSet_Ioi (Ioi_subset_Ioi zero_le_one), ?_⟩
  rw [ha]
  unfold phi
  rw [integral_integral_swap hi, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun r ↦ (density_row hp ht r).2)

private theorem tail_split (hi : leadingIntegral) (hs : lemma2_2)
    {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    0 ≤ Ahat p t ∧ Ahat p t ≤ A₁ p t + A₂ p t := by
  have hf := (integrable_density hs hp ht).mono_measure
    (Measure.prod_mono (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl) le_rfl)
  rw [(hi p t hp ht).2.2.1]
  unfold phi
  rw [integral_integral_swap hf]
  have hn (r : ℝ) : 0 ≤ ∫ s in Ioi (1 : ℝ), phiDensity p t s r :=
    setIntegral_nonneg measurableSet_Ioi (fun _ h ↦ density_nonneg hp ht (one_pos.trans h) _)
  refine ⟨integral_nonneg hn, ?_⟩
  have ha := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hf.integral_prod_right
  rw [compl_Iic] at ha
  unfold A₁ A₂
  rw [integral_Ici_eq_integral_Ioi]
  refine ha.ge.trans (add_le_add_left ?_ _)
  exact integral_mono_of_nonneg (Eventually.of_forall hn) (integrable_density hs hp ht
    |>.integral_prod_right.integrableOn) (Eventually.of_forall fun r ↦
      setIntegral_mono_set (density_row hp ht r).1
        ((ae_restrict_mem measurableSet_Ioi).mono fun _ h ↦ density_nonneg hp ht h r)
        (Eventually.of_forall fun _ h ↦ one_pos.trans h))

private theorem A₁_formula {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    A₁ p t = scale t * Gamma (p+1) * leftPart p t := by
  rw [A₁, integral_Iic_eq_integral_Iio, leftPart, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun r ↦ (density_row hp ht r).2)

private def tailJ (p t : ℝ) :=
  let n := order p
  (n.factorial : ℝ)*scale t / gammaFactor p *
    (∫ s in Ioi (1 : ℝ), s ^ (-1-(n : ℝ))) * (∫ r in Ici (0 : ℝ), exp (-r*t))

private theorem tailJ_eval {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    tailJ p t = ((order p-1).factorial : ℝ) * t^(-1/3 : ℝ) / gammaFactor p := by
  have hn : 0 < (order p : ℝ) := by exact_mod_cast order_pos p
  have hfac : ((order p).factorial : ℝ) = (order p : ℝ)*(order p-1).factorial := by
    unfold order; simp [Nat.factorial_succ]
  have hc : t^(-1/3 : ℝ) = scale t/t := by
    rw [show (-1/3 : ℝ) = 2/3-1 by norm_num, rpow_sub_one ht.ne', scale]
  have hu : (∫ r in Ici (0 : ℝ), exp (-r*t)) = 1/t := by
    rw [integral_Ici_eq_integral_Ioi]
    simp_rw [neg_mul, mul_comm _ t, ← neg_mul]
    rw [integral_exp_mul_Ioi (by linarith : -t < 0)]
    simp
  have hg := gammaFactor_pos hp
  simp only [tailJ, integral_Ioi_rpow_of_lt (by linarith : -1-(order p : ℝ) < -1) one_pos,
    one_rpow, show -1-(order p : ℝ)+1 = -(order p : ℝ) by ring, hu, hfac, hc]
  field_simp

private theorem negative_exp_integrable {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun r ↦ exp (-r*t)) (Ici 0) := by
  rw [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  simp_rw [neg_mul, mul_comm _ t, ← neg_mul]
  exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) 0

private theorem A₂_estimate {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    A₂ p t ≤ Φ 0 * tailJ p t := by
  let n := order p
  let c := (n.factorial : ℝ)*scale t / gammaFactor p
  let d := fun s : ℝ ↦ s ^ (-1-(n : ℝ))
  let I := ∫ s in Ioi (1 : ℝ), d s
  have hn : 0 < (n : ℝ) := by exact_mod_cast order_pos p
  have hi : IntegrableOn d (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  have hc : 0 ≤ c := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (scale_pos ht).le)
    (gammaFactor_pos hp).le
  have hb (r : ℝ) (hr : 0 ≤ r) :
      (∫ s in Ioi (1 : ℝ), phiDensity p t s r) ≤ c*(exp (-r*t)*Φ 0)*I := by
    unfold I
    rw [← integral_const_mul]
    refine setIntegral_mono_on ((density_row hp ht r).1.mono_set (Ioi_subset_Ioi one_pos.le))
      (hi.const_mul _) measurableSet_Ioi ?_
    intro s hs
    have hs' : 0 < s := one_pos.trans hs
    have hw : weight p s ≤ 1 := rpow_le_one_of_one_le_of_nonpos (le_of_lt hs)
      (neg_nonpos.mpr (frac_mem hp).1)
    have hv := Phi_antitone (mul_nonneg (scale_pos ht).le hr)
    have h₀ := Phi_nonneg (scale t*r)
    have he : d s = 1/s^(n+1) := by
      rw [show d s = s^(-1-(n : ℝ)) from rfl, show -1-(n : ℝ) = -((n : ℝ)+1) by ring,
        rpow_neg hs'.le, ← Nat.cast_one (R := ℝ), ← Nat.cast_add, rpow_natCast, Nat.cast_one, one_div]
    have hden : s^(n+1) ≤ (s+exp (-r*t))^(n+1) := by gcongr; exact le_add_of_nonneg_right (exp_pos _).le
    change c * weight p s * (exp (-r*t)*Φ (scale t*r) / (s+exp (-r*t))^(n+1)) ≤
      c*(exp (-r*t)*Φ 0)*d s
    rw [he, mul_one_div, mul_div_assoc c]
    exact mul_le_mul (mul_le_of_le_one_right hc hw)
      (div_le_div₀ (by have := Phi_nonneg 0; positivity)
        (mul_le_mul_of_nonneg_left hv (exp_pos _).le) (by positivity) hden)
      (by positivity) hc
  change A₂ p t ≤ Φ 0 * (c * I * _)
  rw [← mul_assoc, ← integral_const_mul, A₂]
  apply integral_mono_of_nonneg _ ((negative_exp_integrable ht).const_mul _)
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
    exact (hb r hr).trans_eq (by ring)
  · exact Eventually.of_forall fun r ↦ setIntegral_nonneg measurableSet_Ioi fun s h ↦
      density_nonneg hp ht (one_pos.trans h) r

/-- Gamma is increasing on [2,∞). On the first unit interval use its positive minimum. -/
theorem factorial_le_gamma_uniform :
    ∃ D : ℝ, 0 < D ∧ ∀ p : ℝ, 0 < p → ((order p-1).factorial : ℝ) ≤ D*Gamma (p+1) := by
  obtain ⟨x,hx,hmin⟩ := exists_isMinOn_Gamma_Ioi
  have hx' := Gamma_pos_of_pos (show 0 < x by linarith [hx.1])
  refine ⟨1+(Gamma x)⁻¹, by positivity, ?_⟩
  intro p hp
  have hg := Gamma_pos_of_pos (show 0 < p+1 by positivity)
  simp only [order, Nat.add_sub_cancel, add_mul, one_mul]
  rcases Nat.eq_zero_or_pos ⌊p⌋₊ with h|h
  · have hl : Gamma x ≤ Gamma (p+1) := hmin (show p+1 ∈ Ioi (0 : ℝ) by simp; positivity)
    have hu : 1 ≤ (Gamma x)⁻¹ * Gamma (p+1) := (le_inv_mul_iff₀ hx').mpr (by simpa using hl)
    rw [h, Nat.factorial_zero, Nat.cast_one]; linarith
  · have hn : (1 : ℝ) ≤ ⌊p⌋₊ := by exact_mod_cast h
    rw [← Gamma_nat_eq_factorial]
    have h' := Nat.floor_le hp.le
    exact (Gamma_strictMonoOn_Ici.monotoneOn (show (⌊p⌋₊ : ℝ)+1 ∈ Ici 2 by
      rw [mem_Ici]; linarith) (show p+1 ∈ Ici 2 by rw [mem_Ici]; linarith)
      (by linarith)).trans (le_add_of_nonneg_right (by positivity))

theorem leadingTail_of_estimates (hi : leadingIntegral) (hs : lemma2_2) (hts : lemma2_3) :
    leadingTail := by
  intro t₀ p₀ ht₀ hp₀
  obtain ⟨C,hC,h⟩ := hts t₀ p₀ ht₀ hp₀
  obtain ⟨D,hD,g⟩ := factorial_le_gamma_uniform
  have hΦ := Phi_nonneg 0
  let E := C + Φ 0 + Φ 0 * D
  have hE : 0 < E := by unfold E; positivity
  refine ⟨E, hE, ?_⟩
  intro t p ht hp
  have ht' := ht₀.trans_le ht
  have hp' := hp₀.trans_le hp
  have hg := Gamma_pos_of_pos (show 0 < p+1 by positivity)
  have hγ := gammaFactor_pos hp'
  have hc := scale_pos ht'
  have hleft : leftPart p t ≤ C*t^(-5/6 : ℝ) := by
    have hz := (h t p ht hp 0).2
    simp only [below, peakTo, ENNReal.zero_ne_top, ite_false, ENNReal.toReal_zero, sqrt_zero,
      min_eq_left (show (0 : ℝ) ≤ p/2 by positivity), phase, integral_Iic_eq_integral_Iio] at hz
    simpa [leftPart] using hz
  have hJ : tailJ p t ≤ ((order p-1).factorial : ℝ) * t^(-1/3 : ℝ) := by
    rw [tailJ_eval hp' ht']
    exact div_le_self (by positivity) (one_le_gammaFactor hp')
  have hJ₀ : 0 ≤ tailJ p t := by rw [tailJ_eval hp' ht']; positivity
  have hf := A₁_formula hp' ht'
  have ha := A₂_estimate hp' ht'
  obtain ⟨h₀,h₁⟩ := tail_split hi hs hp' ht'
  refine ⟨h₀,h₁,hf,?_,ha.trans (mul_le_mul_of_nonneg_right (by unfold E; linarith [mul_nonneg hΦ hD.le]) hJ₀),hJ,?_⟩
  · rw [hf]
    calc
      _ ≤ scale t * Gamma (p+1) * (C*t^(-5/6 : ℝ)) :=
        mul_le_mul_of_nonneg_left hleft (by positivity)
      _ = t^(-1/6 : ℝ) * Gamma (p+1) * C := by
        have he : t^(-1/6 : ℝ) = scale t * t^(-5/6 : ℝ) := by
          rw [scale, ← rpow_add ht']; norm_num
        rw [he]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by unfold E; linarith [mul_nonneg hΦ hD.le]) (by positivity)
  · refine ha.trans ((mul_le_mul_of_nonneg_left hJ hΦ).trans ?_)
    calc
      _ ≤ Φ 0 * (D * Gamma (p+1) * t^(-1/3 : ℝ)) := by gcongr; exact g p hp'
      _ = Φ 0 * D * t^(-1/3 : ℝ) * Gamma (p+1) := by ring
      _ ≤ _ := by have : Φ 0 * D ≤ E := by unfold E; linarith
                  gcongr

end KPZLDP
