module

public import KPZLDP.CompactBasis
public import KPZLDP.SpectralCount
public import KPZLDP.MinorSeries

/-! Diagonalize the undifferentiated kernel and estimate the remaining terms, (4.17)–(4.18). -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

open scoped InnerProductSpace
namespace Spectral
open Minor
variable {L n : ℕ} {s t : ℝ} {e : ONB} {eig : ℕ → ℝ}

theorem active_expansion (he : ∀ i, K 0 s t (e i) = (eig i:ℂ) • e i)
    (a : Indices L) (m : Orders L n) :
    (minorMatrix e a m s t).det = ∑ σ ∈ perms (active m),
      ((Equiv.Perm.sign σ:ℤ):ℂ) * ∏ i, minorMatrix e a m s t (σ i) i := by
  rw [Matrix.det_apply']
  symm
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro σ _ hσ
  rw [fixed_iff] at hσ
  push Not at hσ
  obtain ⟨j,hj,hne⟩ := hσ
  rw [Finset.prod_eq_zero (Finset.mem_univ j),mul_zero]
  rw [minorMatrix,Matrix.of_apply,inactive_zero hj,he,inner_smul_right,
    e.orthonormal.inner_eq_zero (a.property.injective.ne hne),mul_zero]

theorem active_bound (hk : kernelOperators) (hs : 0 ≤ s) (ht : 0 < t)
    (he : ∀ i, K 0 s t (e i) = (eig i:ℂ) • e i)
    (a : Indices L) (m : Orders L n) :
    ‖(minorMatrix e a m s t).det‖ ≤
      ∑ σ ∈ perms (active m), factor (diagonal e t s) m σ a := by
  rw [active_expansion he]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
  rw [norm_mul,sign_norm,one_mul,norm_prod]
  apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
  intro j _
  rw [minorMatrix,Matrix.of_apply,mul_comm]
  exact entry_bound hk hs ht e (m j).val _ _

theorem partial_bound (hk : kernelOperators) (htr : traceFormulas) (hs : 0 ≤ s) (ht : 0 < t)
    (he : ∀ i, K 0 s t (e i) = (eig i:ℂ) • e i) (n : ℕ) (A : Finset (Indices L)) :
    ‖∑ a ∈ A, minorJet e a n s t‖ ≤ jetBound L n s t := by
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum fun _ _ ↦ minorJet_le _ _ _ _ _).trans
  unfold minorAbs jetBound
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro m _
  rw [← Finset.mul_sum, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold multinomial; positivity)
  apply (Finset.sum_le_sum fun a _ ↦ active_bound hk hs ht he a m).trans
  exact per_order (fun _ _ ↦ norm_nonneg _) (diagonal_sum hk htr hs ht e) m A

theorem transpose_det (M : Matrix (Fin L) (Fin L) ℂ) :
    M.det = ∑ σ : Perm L, ((Equiv.Perm.sign σ:ℤ):ℂ) * ∏ i, M i (σ i) := by
  rw [← Matrix.det_transpose,Matrix.det_apply']
  rfl

end Spectral

theorem spectralExpansion_of_minors (hk : kernelOperators) (htr : traceFormulas)
    (hj : lemma4_4) : spectralExpansion := by
  intro t ht s hs
  obtain ⟨_,hc,hp⟩ := hk 0 s t hs.1 ht
  have hp' : (K 0 s t).IsPositive := by simpa using hp
  obtain ⟨e,eig,he,ha⟩ := Spectral.positive_basis hp' hc.1 (htr 0 s t hs.1 ht).1
  refine ⟨e,eig,he,ha,fun L hL n ↦ ?_⟩
  have h := ((hj L hL e t ht).2 n).1.hasSum hs
  constructor
  · simp only [minorJet,Spectral.transpose_det] at h
    exact h
  · rw [← Real.norm_eq_abs,← Complex.norm_real]
    exact le_of_tendsto h.norm (Eventually.of_forall fun A ↦
      Spectral.partial_bound hk htr hs.1 ht (fun i ↦ (he i).2) n A)

theorem main_of_gram_and_wedges (hf : fredholmInput) (hg : lemma2_1)
    (hw : wedgeExpansion) : theorem1_2 :=
  main_of_gram_and_spectral hf hg hw (spectralExpansion_of_minors
    (kernelOperators_of_gram hg) (traceFormulas_of_gram hg) (lemma4_4_of_gram hg hw))

theorem refined_of_gram_and_wedges (hf : fredholmInput) (hg : lemma2_1)
    (hw : wedgeExpansion) : theorem1_2aStar := by
  have ht := traceFormulas_of_gram hg
  have hj := lemma4_4_of_gram hg hw
  have htr := lemma4_1_of_trace (traceSplit_of_trace ht) ht
  have hs := spectralExpansion_of_minors (kernelOperators_of_gram hg) ht hj
  have hd := proposition4_5_of_spectral hs htr hj
  have he := proposition4_6_of_regions (exponentialReduction_of_trace htr) htr
  have hi := leadingIntegral_of_formulas ht
  have ha := proposition3_2_of_integral_tail hi (leadingTail_of_integral hi)
  have hb := integratedBound_of_estimates hd he
  have hsum := weightedSummability_of_estimates hb he hw hj
  have hdec := decomposition_of_series (differentiatedExpansion_of_series hf hd)
    (integratedSeries_of_summability hsum hw hj) (leadingSplit_of_bounds ha)
  exact refined_of_bounds hdec ha
    (proposition4_7_of_series (higherSeriesBound_of_estimates hb he))

end KPZLDP
