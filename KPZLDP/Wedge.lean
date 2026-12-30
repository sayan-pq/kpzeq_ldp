module

public import KPZLDP.Covariance

/-! The exterior trace identity (4.7) for every Hilbert basis. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

open HalfSpaceKPZ.Polymer KernelMap
open scoped InnerProductSpace ComplexConjugate
namespace Exterior

variable {s t : ℝ} {L : ℕ}

def airyFeature (s t : ℝ) := feature (vJet 0 s t) t

theorem continuous_feature (hs : 0 ≤ s) (t : ℝ) :
    Continuous (Function.uncurry (airyFeature s t)) := by
  have h := (continuous_vJet hs 0 t).comp (continuous_fst (Y := ℝ))
  have h' := continuous_airyAi.comp (show Continuous (fun p : ℝ × ℝ ↦ p.2 + scale t*p.1)
    from continuous_snd.add (continuous_const.mul continuous_fst))
  exact Complex.continuous_ofReal.comp ((continuous_const.mul h.abs).sqrt.mul h')

theorem airyFeature_mem (hs : 0 ≤ s) (ht : 0 < t) :
    MemLp (Function.uncurry (airyFeature s t)) 2 (volume.prod halfLine) :=
  feature_memLp ht (continuous_vJet hs 0 t).measurable (jetRow_integrable hs ht 0)

theorem airyFeature_kernel (hs : 0 ≤ s) (ht : 0 < t) (x y : ℝ) :
    gramKernel (airyFeature s t) x y = (kernel s t x y:ℂ) := by
  have he := feature_gram ht (sign_vJet hs 0 t) x y
  rw [← kernelJet_eq_weighted hs ht 0] at he
  simpa [kernelJet,airyFeature] using he

theorem airyFeature_action (hs : 0 ≤ s) (ht : 0 < t) :
    (action (airyFeature_mem hs ht)).adjoint.comp (action (airyFeature_mem hs ht)) =
      K 0 s t := by
  have h := represents_gram (airyFeature_mem hs ht)
  rw [show gramKernel (airyFeature s t) = (fun x y ↦ (kernel s t x y:ℂ)) from
    funext fun x ↦ funext fun y ↦ airyFeature_kernel hs ht x y] at h
  exact h.unique (kernelOperators_checked 0 s t hs ht).1

theorem cov_integral (hs : 0 ≤ s) (ht : 0 < t) (L : ℕ) :
    (∫ r, cov halfLine (airyFeature s t) r ∂tuples L volume) =
      (L.factorial:ℂ) * (wedgeTrace L s t:ℂ) := by
  rw [cov_swap (airyFeature_mem hs ht) (continuous_feature hs t)]
  let D := fun x : Fin L → ℝ ↦ Matrix.of fun i j ↦ kernel s t (x i) (x j)
  have he (x : Fin L → ℝ) : cov volume (Function.swap (airyFeature s t)) x =
      ((D x).det:ℂ) := by
    rw [show ((D x).det:ℂ) = _ from Complex.ofRealHom.map_det (D x)]
    unfold cov
    congr 1
    ext i j
    exact airyFeature_kernel hs ht (x i) (x j)
  simp_rw [he, integral_complex_ofReal]
  let I := ∫ x, (D x).det ∂tuples L halfLine
  change (I:ℂ) = (L.factorial:ℂ) * ↑((-1:ℝ)^L * ((-1:ℝ)^L/L.factorial*I))
  have hn := Nat.factorial_ne_zero L
  have hh : (-1:ℂ)^L * (-1:ℂ)^L = 1 := by
    rw [← mul_pow]; simp
  push_cast
  field_simp
  linear_combination - (I:ℂ) * hh

variable {J : ℝ → ℝ → ℂ}

def coordinates (hJ : MemLp (Function.uncurry J) 2 (volume.prod halfLine))
    (e : ONB) (a : Indices L) (i : Fin L) (r : ℝ) := action hJ (e (a.val i)) r

theorem expansion_rows (hJ : MemLp (Function.uncurry J) 2 (volume.prod halfLine))
    (e : ONB) (L : ℕ) :
    ∀ᵐ r ∂tuples L volume, HasSum
      (fun a : Indices L ↦ square (coordinates hJ e a) r) (cov halfLine J r) := by
  have he : ∀ᵐ x, ∀ k, action hJ (e k) x = act J (e k) x :=
    ae_all_iff.mpr fun k ↦ action_ae hJ (e k)
  filter_upwards [tuples_ae (rows hJ) L,tuples_ae he L] with r hr hx
  rw [cov_gram hr]
  apply (parseval_det e _).congr_fun
  intro a
  unfold square
  congr 3
  rw [← Matrix.det_transpose]
  congr 1
  ext i j
  rw [Matrix.transpose_apply,Matrix.of_apply,Matrix.of_apply,coordinates,hx,act_eq _ (hr i)]

theorem integral_coordinate (hs : 0 ≤ s) (ht : 0 < t) (e : ONB) (a : Indices L) :
    Integrable (square (coordinates (airyFeature_mem hs ht) e a)) (tuples L volume) ∧
    (∫ r, square (coordinates (airyFeature_mem hs ht) e a) r ∂tuples L volume) =
      (L.factorial:ℂ) * minor e a s t := by
  let A := action (airyFeature_mem hs ht)
  obtain ⟨hi,he⟩ := andreief (μ := volume) (coordinates (airyFeature_mem hs ht) e a)
    (fun i j ↦ (Lp.memLp (A (e (a.val i)))).integrable_mul (Lp.memLp (A (e (a.val j)))).star)
  refine ⟨hi,he.trans ?_⟩
  unfold minor
  congr 2
  ext i j
  change _ = ⟪e (a.val i),K 0 s t (e (a.val j))⟫_ℂ
  rw [← airyFeature_action hs ht,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right,L2.inner_def]
  simp only [Matrix.of_apply,coordinates,RCLike.inner_apply']

theorem minor_summable (hs : 0 ≤ s) (ht : 0 < t) (e : ONB) (L : ℕ) :
    Summable (fun a : Indices L ↦ ‖minor e a s t‖) := by
  have h := (Minor.envelope_sum (fun _ _ ↦ norm_nonneg _)
    (Minor.diagonal_sum kernelOperators_checked traceFormulas_checked hs ht e) L 0).1
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun a ↦ ?_) h
  rw [← minorJet_zero]
  exact (Minor.minorJet_le e a 0 s t).trans
    (Minor.minorAbs_le kernelOperators_checked hs ht e a 0 (fun _ _ ↦ le_rfl))

theorem expansion (hs : 0 ≤ s) (ht : 0 < t) (e : ONB) (L : ℕ) :
    HasSum (fun a : Indices L ↦ minor e a s t) (wedgeTrace L s t:ℂ) := by
  let F := fun a : Indices L ↦ square (coordinates (airyFeature_mem hs ht) e a)
  have hi (a : Indices L) : Integrable (F a) (tuples L volume) :=
    (integral_coordinate hs ht e a).1
  have he (a : Indices L) : (∫ r, F a r ∂tuples L volume) =
      (L.factorial:ℂ) * minor e a s t := (integral_coordinate hs ht e a).2
  have hsum : Summable (fun a ↦ ∫ r, ‖F a r‖ ∂tuples L volume) := by
    apply ((minor_summable hs ht e L).mul_left ‖(L.factorial:ℂ)‖).congr
    intro a
    rw [← norm_mul,← he]
    exact (square_norm _).symm
  have h := hasSum_integral_of_summable_integral_norm hi hsum
  have heq : (∫ r, ∑' a, F a r ∂tuples L volume) = (L.factorial:ℂ)*(wedgeTrace L s t:ℂ) := by
    rw [← cov_integral hs ht L]
    exact integral_congr_ae ((expansion_rows (airyFeature_mem hs ht) e L).mono
      fun _ h ↦ h.tsum_eq)
  simp_rw [he,heq] at h
  have hc : (L.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero L
  simpa only [mul_div_cancel_left₀ _ hc] using h.div_const (L.factorial:ℂ)

theorem first (s t : ℝ) : wedgeTrace 1 s t = trK 0 s t := by
  have h := (measurePreserving_piUnique (fun _ : Fin 1 ↦ halfLine)).integral_comp'
    (fun x ↦ kernel s t x x)
  simpa [wedgeTrace,fredholmTerm,trK,kernelJet,Matrix.det_fin_one,
    MeasurableEquiv.piUnique] using h

end Exterior

theorem wedgeExpansion_checked : wedgeExpansion :=
  ⟨halfLine_basis,fun e L _ s t hs ht ↦
    ⟨Exterior.expansion hs ht e L,Exterior.first s t⟩⟩

theorem lemma4_4_checked : lemma4_4 := lemma4_4_of_wedges wedgeExpansion_checked
theorem spectralExpansion_checked : spectralExpansion := spectralExpansion_of_exterior lemma4_4_checked
theorem proposition4_5_checked : proposition4_5 :=
  proposition4_5_of_exterior spectralExpansion_checked lemma4_4_checked
theorem integratedBound_checked : integratedBound :=
  integratedBound_of_derivatives proposition4_5_checked
theorem higherSeriesBound_checked : higherSeriesBound :=
  higherSeriesBound_of_integral integratedBound_checked
theorem proposition4_7_checked : proposition4_7 := proposition4_7_of_series higherSeriesBound_checked
theorem weightedSummability_checked : weightedSummability :=
  weightedSummability_of_integral integratedBound_checked wedgeExpansion_checked lemma4_4_checked
theorem integratedSeries_checked : integratedSeries :=
  integratedSeries_of_summability weightedSummability_checked wedgeExpansion_checked lemma4_4_checked

theorem smoothedIdentities_of_fredholm (hf : fredholmInput) : smoothedIdentities :=
  smoothedIdentities_of_series hf wedgeExpansion_checked

theorem differentiatedExpansion_of_fredholm (hf : fredholmInput) : differentiatedExpansion :=
  differentiatedExpansion_of_series hf proposition4_5_checked

theorem decomposition_of_derivatives (h : differentiatedExpansion) : decomposition :=
  decomposition_of_integral h integratedSeries_checked

theorem refined_of_decomposition (h : decomposition) : theorem1_2aStar :=
  refined_of_remainder h proposition4_7_checked

theorem refined_of_fredholm (h : fredholmInput) : theorem1_2aStar :=
  refined_of_decomposition (decomposition_of_derivatives (differentiatedExpansion_of_fredholm h))

theorem main_of_fredholm (h : fredholmInput) : theorem1_2 :=
  main_of_star (refined_of_fredholm h)

theorem wedge_bound {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (L : ℕ) :
    |wedgeTrace L s t| ≤ |trK 0 s t|^L / (L.factorial:ℝ) := by
  obtain ⟨_,hc,hp⟩ := kernelOperators_checked 0 s t hs ht
  have hp' : (K 0 s t).IsPositive := by simpa using hp
  obtain ⟨e,_,he,_⟩ := Spectral.positive_basis hp' hc.1 (traceFormulas_checked 0 s t hs ht).1
  have h : HasSum (fun a : Indices L ↦ minorJet e a 0 s t) (wedgeTrace L s t:ℂ) := by
    simp only [minorJet_zero]
    exact Exterior.expansion hs ht e L
  have hm : multi L 0 = {0} := by
    ext m
    rw [show m = 0 by funext i; exact Fin.ext (by simp)]
    simp [multi]
  have hb := le_of_tendsto h.norm (Eventually.of_forall fun A ↦
    Spectral.partial_bound kernelOperators_checked traceFormulas_checked hs ht
      (fun i ↦ (he i).2) 0 A)
  simpa [jetBound,hm,multinomial,multiplicity,active,trProduct,div_eq_inv_mul] using hb

theorem fredholm_series {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    HasSum (fun j ↦ seriesTerm t j s) (detK s t - 1) := by
  have h (L : ℕ) : ‖fredholmTerm halfLine (kernel s t) L‖ ≤
      |trK 0 s t|^L / (L.factorial:ℝ) := by
    simpa [wedgeTrace,abs_mul] using wedge_bound hs ht L
  have hi := Summable.of_norm_bounded (Real.summable_pow_div_factorial |trK 0 s t|) h
  have he := (hasSum_nat_add_iff' 1).mpr hi.hasSum
  rw [Finset.sum_range_one,fredholmTerm_zero] at he
  apply he.congr_fun
  intro j
  unfold seriesTerm wedgeTrace
  rw [← mul_assoc,← mul_pow]
  simp

end KPZLDP
