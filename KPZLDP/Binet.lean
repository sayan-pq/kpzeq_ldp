module

public import KPZLDP.SquareRoot
public import HalfSpaceKPZ.Polymer.FredholmFiniteAndreief
public import Mathlib.Data.Fin.Tuple.Sort

/-! A countable Cauchy–Binet identity from Andréief's formula with counting measure. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

open scoped ComplexConjugate InnerProductSpace
open HalfSpaceKPZ.Polymer
namespace Exterior
variable {L : ℕ}

def square {X : Type} (f : Fin L → X → ℂ) (x : Fin L → X) : ℂ :=
  (↑(‖(Matrix.of fun i j ↦ f i (x j)).det‖^2) : ℂ)

theorem square_eq {X : Type} (f : Fin L → X → ℂ) (x : Fin L → X) :
    square f x = (Matrix.of fun i j ↦ f i (x j)).det *
      (Matrix.of fun i j ↦ conj (f i (x j))).det := by
  rw [square,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,
    RingHom.map_det]
  rfl

theorem andreief {X : Type} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    (f : Fin L → X → ℂ) (h : ∀ i j, Integrable (fun x ↦ f i x * conj (f j x)) μ) :
    Integrable (square f) (Measure.pi fun _ ↦ μ) ∧
    (∫ x, square f x ∂Measure.pi (fun _ ↦ μ)) =
      (L.factorial:ℂ) * (Matrix.of fun i j ↦ ∫ x, conj (f i x) * f j x ∂μ).det := by
  rw [show square f = fun x ↦ _ from funext (square_eq f)]
  refine ⟨integrable_det_mul_det_pi μ f (fun i x ↦ conj (f i x)) h,?_⟩
  simpa only [Fintype.card_fin] using
    integral_det_mul_det_pi μ f (fun i x ↦ conj (f i x)) h

theorem count_sum {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
    {f : X → ℂ} (h : Integrable f Measure.count) :
    HasSum f (∫ x, f x ∂Measure.count) := by
  have hs : Summable f := (integrable_count_iff.mp h).of_norm
  rw [integral_countable h]
  simpa [Measure.real] using hs.hasSum

theorem all_tuples (e : ONB) (v : Fin L → Space) :
    HasSum (square (fun i k ↦ ⟪v i,e k⟫_ℂ))
      ((L.factorial:ℂ) * (Matrix.of fun i j ↦ ⟪v j,v i⟫_ℂ).det) := by
  let f := fun i k ↦ ⟪v i,e k⟫_ℂ
  have h (i j) : HasSum (fun k ↦ f i k * conj (f j k)) ⟪v i,v j⟫_ℂ := by
    simp only [f,inner_conj_symm]
    exact e.hasSum_inner_mul_inner _ _
  have hi (i j) : Integrable (fun k ↦ f i k * conj (f j k)) Measure.count :=
    integrable_count_iff.mpr (h i j).summable.norm
  have he (i j) : (∫ k, conj (f i k) * f j k ∂Measure.count) = ⟪v j,v i⟫_ℂ := by
    simp_rw [mul_comm (conj _)]
    exact (count_sum (hi j i)).unique (h j i)
  obtain ⟨hint,hint'⟩ := andreief f hi
  have hpi : Measure.pi (fun _ : Fin L ↦ (Measure.count : Measure ℕ)) = Measure.count :=
    Measure.ext_of_singleton fun x ↦ by simp [Measure.pi_singleton]
  rw [hpi] at hint hint'
  simp_rw [he] at hint'
  rw [← hint']
  exact count_sum hint

theorem outside_zero (f : Fin L → ℕ → ℂ) (x : Fin L → ℕ)
    (hx : x ∉ range (Spectral.assignment (L := L))) : square f x = 0 := by
  have h : ¬ Function.Injective x := by
    intro hi
    let σ := Tuple.sort x
    let a : Indices L := ⟨x ∘ σ,(Tuple.monotone_sort x).strictMono_of_injective
      (hi.comp σ.injective)⟩
    exact hx ⟨(a,σ.symm), by funext j; simp [Spectral.assignment,a]⟩
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,hij,hne⟩ := h
  unfold square
  rw [Matrix.det_zero_of_column_eq hne (fun _ ↦ by simp [hij])]
  simp

theorem sorted_square (f : Fin L → ℕ → ℂ) (a : Indices L) (σ : Minor.Perm L) :
    square f (Spectral.assignment (a,σ)) = square f a.val := by
  let M := Matrix.of fun i j ↦ f i (a.val j)
  change (↑(‖(M.submatrix id σ).det‖^2):ℂ) = ↑(‖M.det‖^2)
  rw [Matrix.det_permute', norm_mul, Minor.sign_norm,one_mul]

theorem parseval_det (e : ONB) (v : Fin L → Space) :
    HasSum (fun a : Indices L ↦ square (fun i k ↦ ⟪v i,e k⟫_ℂ) a.val)
      (Matrix.of fun i j ↦ ⟪v j,v i⟫_ℂ).det := by
  let f := fun i k ↦ ⟪v i,e k⟫_ℂ
  have h := (Spectral.assignment_injective.hasSum_iff (outside_zero f)).mpr (all_tuples e v)
  have h' (a : Indices L) : HasSum (fun σ ↦ (square f ∘ Spectral.assignment) (a,σ))
      ((L.factorial:ℂ) * square f a.val) := by
    simpa only [Function.comp_apply,sorted_square,Finset.sum_const,Finset.card_univ,
      Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul] using
      hasSum_fintype (fun σ ↦ (square f ∘ Spectral.assignment) (a,σ))
  have hc : (L.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero L
  simpa only [mul_div_cancel_left₀ _ hc,f] using (h.prod_fiberwise h').div_const (L.factorial:ℂ)

end Exterior
end KPZLDP
