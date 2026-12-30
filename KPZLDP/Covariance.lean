module

public import KPZLDP.Binet

/-! Interchange the two factors of a complex Gram kernel in each Fredholm coefficient. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

open KernelMap
open scoped InnerProductSpace ComplexConjugate
namespace Exterior
variable {μ ν : Measure ℝ} [SigmaFinite μ] [SigmaFinite ν]
variable {L : ℕ} {J : ℝ → ℝ → ℂ}

abbrev tuples (L : ℕ) (μ : Measure ℝ) := Measure.pi (fun _ : Fin L ↦ μ)

theorem tuples_ae {p : ℝ → Prop} (h : ∀ᵐ x ∂μ, p x) (L : ℕ) :
    ∀ᵐ v ∂tuples L μ, ∀ i, p (v i) :=
  ae_all_iff.mpr fun i ↦ (Measure.quasiMeasurePreserving_eval (fun _ ↦ μ) i).ae h

def cov (ν : Measure ℝ) (J : ℝ → ℝ → ℂ) (v : Fin L → ℝ) :=
  (Matrix.of fun i j ↦ ∫ y, conj (J (v i) y) * J (v j) y ∂ν).det

theorem square_norm {X : Type} [MeasurableSpace X] {ρ : Measure (Fin L → X)}
    (f : Fin L → X → ℂ) :
    (∫ z, ‖square f z‖ ∂ρ) = ‖∫ z, square f z ∂ρ‖ := by
  unfold square
  simp only [Complex.norm_of_nonneg (sq_nonneg _),integral_complex_ofReal,
    Complex.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]

theorem rows_det (hJ : MemLp (Function.uncurry J) 2 (μ.prod ν)) (L : ℕ) :
    ∀ᵐ v ∂tuples L μ, Integrable (square (J ∘ v)) (tuples L ν) ∧
      (∫ x, square (J ∘ v) x ∂tuples L ν) = (L.factorial:ℂ) * cov ν J v := by
  filter_upwards [tuples_ae (rows hJ) L] with v hv
  exact andreief (J ∘ v) fun i j ↦ (hv i).integrable_mul (hv j).star

omit [SigmaFinite ν] in
theorem cov_gram {v : Fin L → ℝ} (hv : ∀ i, MemLp (J (v i)) 2 ν) :
    cov ν J v = (Matrix.of fun i j ↦
      ⟪(hv j).star.toLp _,(hv i).star.toLp _⟫_ℂ).det := by
  unfold cov
  congr 1
  ext i j
  simp only [Matrix.of_apply,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(hv i).star.coeFn_toLp,(hv j).star.coeFn_toLp] with y hi hj
  simp only [hi,hj,RCLike.inner_apply',Pi.star_apply,Complex.star_def,starRingEnd_self_apply]
  rw [mul_comm]

omit [SigmaFinite ν] in
theorem norm_cov {v : Fin L → ℝ} (hv : ∀ i, MemLp (J (v i)) 2 ν) :
    ‖cov ν J v‖ ≤ (L.factorial:ℝ) * ∏ i, rowMass ν J (v i) := by
  let w := fun i ↦ (hv i).star.toLp _
  have he (i) : ‖w i‖^2 = rowMass ν J (v i) := by
    unfold w; rw [sq_toLp]; simp [rowMass]
  rw [cov_gram hv,Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Minor.Perm L, ∏ i, rowMass ν J (v i) := by
      refine Finset.sum_le_sum (fun σ _ ↦ ?_)
      rw [norm_mul,Minor.sign_norm,one_mul,norm_prod]
      apply (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        (fun i _ ↦ norm_inner_le_norm (𝕜 := ℂ) (w i) (w (σ i)))).trans_eq
      rw [Finset.prod_mul_distrib,Equiv.prod_comp σ (fun i ↦ ‖w i‖),← sq,← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ ↦ he i
    _ = _ := by simp [Minor.Perm,Fintype.card_perm]

theorem square_integrable (hJ : MemLp (Function.uncurry J) 2 (μ.prod ν))
    (hc : Continuous (Function.uncurry J)) (L : ℕ) :
    Integrable (fun p ↦ square (J ∘ p.1) p.2) ((tuples L μ).prod (tuples L ν)) := by
  have hm : Continuous (fun p : (Fin L → ℝ) × (Fin L → ℝ) ↦ square (J ∘ p.1) p.2) := by
    have hm : Continuous (fun p : (Fin L → ℝ) × (Fin L → ℝ) ↦
        Matrix.of (fun i j ↦ J (p.1 i) (p.2 j))) :=
      continuous_matrix (fun i j ↦ hc.comp (by fun_prop : Continuous
        (fun p : (Fin L → ℝ) × (Fin L → ℝ) ↦ (p.1 i,p.2 j))))
    exact Complex.continuous_ofReal.comp (hm.matrix_det.norm.pow 2)
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨(rows_det hJ L).mono fun _ h ↦ h.1,?_⟩
  have hi : Integrable (fun v ↦ ∏ i, rowMass ν J (v i)) (tuples L μ) :=
    Integrable.fintype_prod (fun _ ↦ rowMass_int hJ)
  refine ((hi.const_mul (L.factorial:ℝ)).const_mul (L.factorial:ℝ)).mono'
    (hm.aestronglyMeasurable.norm.integral_prod_right') ?_
  filter_upwards [rows_det hJ L,tuples_ae (rows hJ) L] with v h hv
  simp only [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  rw [square_norm (J ∘ v),h.2,norm_mul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_cov hv) (by positivity)

theorem cov_swap (hJ : MemLp (Function.uncurry J) 2 (μ.prod ν))
    (hc : Continuous (Function.uncurry J)) (L : ℕ) :
    (∫ v, cov ν J v ∂tuples L μ) =
      ∫ x, cov μ (Function.swap J) x ∂tuples L ν := by
  have hJ' : MemLp (Function.uncurry (Function.swap J)) 2 (ν.prod μ) :=
    hJ.comp_measurePreserving Measure.measurePreserving_swap
  have he (v x : Fin L → ℝ) : square (J ∘ v) x = square (Function.swap J ∘ x) v := by
    have ht := Matrix.det_transpose (Matrix.of fun i j ↦ J (v i) (x j))
    exact congrArg (fun z : ℂ ↦ (↑(‖z‖^2):ℂ)) ht.symm
  apply mul_left_cancel₀ (show (L.factorial:ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero L)
  rw [← integral_const_mul,← integral_const_mul]
  have h := integral_integral_swap (f := fun v x ↦ square (J ∘ v) x) (square_integrable hJ hc L)
  refine Eq.trans ?_ (h.trans ?_)
  · exact integral_congr_ae ((rows_det hJ L).mono fun v hv ↦ hv.2.symm)
  · simp_rw [he]
    exact integral_congr_ae ((rows_det hJ' L).mono fun x hx ↦ hx.2)

end Exterior
end KPZLDP
