module

public import KPZLDP.MinorBound
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap

/-! Reindex the compact spectral decomposition by the original countable basis. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

open scoped InnerProductSpace
namespace Spectral

theorem index_equiv (e : ONB) {ι : Type} (b : HilbertBasis ι ℂ Space) : Nonempty (ι ≃ ℕ) := by
  have hn : Nonempty ι := by
    by_contra! he
    have h := (b.hasSum_repr (e 0)).tsum_eq
    exact e.orthonormal.ne_zero 0 (by simpa using h.symm)
  have hi : Infinite ι := by
    rw [← not_finite_iff_infinite]
    intro h
    have hpos : 0 < Nat.card ι := Nat.card_pos
    rw [← b.finrank_eq_natCard,e.finrank_eq_natCard,Nat.card_eq_zero_of_infinite] at hpos
    exact lt_irrefl _ hpos
  have hc : Countable ι := by
    apply countable_univ_iff.mp
    apply (countable_iUnion (fun n ↦
      (b.hasSum_inner_mul_inner (e n) (e n)).summable.countable_support)).mono
    intro i _
    by_contra h
    have hz (n : ℕ) : ⟪b i,e n⟫_ℂ * ⟪e n,b i⟫_ℂ = 0 := by
      rw [mul_comm]
      exact not_ne_iff.mp fun he ↦ h (mem_iUnion.mpr ⟨n,he⟩)
    have hh := (e.hasSum_inner_mul_inner (b i) (b i)).tsum_eq
    simp_rw [hz,tsum_zero] at hh
    exact b.orthonormal.ne_zero i (inner_self_eq_zero.mp hh.symm)
  exact nonempty_equiv_of_countable

theorem compact_basis {T : Op} (hp : T.IsPositive) (hc : IsCompactOperator T) (e : ONB) :
    ∃ b : ONB, ∀ i, ∃ μ : ℂ, T (b i) = μ • b i := by
  let E := Module.End.eigenspace (T : Module.End ℂ Space)
  have (μ : ℂ) : CompleteSpace (E μ) :=
    (T.isClosed_eigenspace μ).completeSpace_coe
  choose S B _ using fun μ ↦ exists_hilbertBasis ℂ (E μ)
  let v : (Σ μ, S μ) → Space := fun i ↦ B i.1 i.2
  have ho : Orthonormal ℂ v := hp.isSymmetric.orthogonalFamily_eigenspaces
    |>.orthonormal_sigma_orthonormal (v_family := fun μ ↦ ⇑(B μ)) (fun μ ↦ (B μ).orthonormal)
  have hd : (Submodule.span ℂ (range v))ᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    rw [← ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hp.isSymmetric,
      ← Submodule.iInf_orthogonal]
    refine le_iInf (fun μ x hx ↦ ?_)
    apply (Submodule.mem_orthogonal' _ _).mpr
    intro y hy
    let z : E μ := ⟨y,hy⟩
    let φ := (innerSL ℂ x).comp (E μ).subtypeL
    have hz := ((B μ).hasSum_repr z).mapL φ
    have hh (j : S μ) : φ (B μ j) = 0 :=
      (Submodule.mem_orthogonal' _ _).mp hx (v ⟨μ,j⟩)
        (Submodule.subset_span ⟨⟨μ,j⟩,rfl⟩)
    have he := hz.tsum_eq
    simp only [map_smul,hh,smul_zero,tsum_zero] at he
    exact he.symm
  let b := HilbertBasis.mkOfOrthogonalEqBot ho hd
  obtain ⟨f⟩ := index_equiv e b
  refine ⟨b.reindex f,fun i ↦ ⟨(f.symm i).1,?_⟩⟩
  simp only [HilbertBasis.reindex_apply,b,HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact Module.End.mem_eigenspace_iff.mp (B _ (f.symm i).2).property

theorem positive_basis {T : Op} {a : ℝ} (hp : T.IsPositive) (hc : IsCompactOperator T)
    (htr : HasTrace T (a:ℂ)) :
    ∃ (e : ONB) (eigen : ℕ → ℝ), (∀ i, 0 ≤ eigen i ∧ T (e i) = (eigen i : ℂ) • e i) ∧
      HasSum eigen a := by
  obtain ⟨e,he⟩ := compact_basis hp hc htr.1.some
  refine ⟨e, fun i ↦ (⟪e i,T (e i)⟫_ℂ).re,fun i ↦ ⟨hp.re_inner_nonneg_right _,?_⟩,
    Complex.hasSum_re (htr.2 e)⟩
  obtain ⟨μ,hμ⟩ := he i
  have hn : (⟪e i,T (e i)⟫_ℂ).im = 0 :=
    (Complex.nonneg_iff.mp (hp.inner_nonneg_right _)).2.symm
  have hh : ⟪e i,T (e i)⟫_ℂ = μ := by
    rw [hμ,inner_smul_right,orthonormal_iff_ite.mp e.orthonormal]; simp
  rw [hh] at hn
  dsimp only
  rw [hh,hμ, show (μ.re:ℂ) = μ from Complex.ext rfl hn.symm]

end Spectral
end KPZLDP
