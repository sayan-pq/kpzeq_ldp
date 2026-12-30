module

public import KPZLDP.MinorCalculus
public import KPZLDP.Permutation

/-! Absolute convergence for the differentiated minors in (4.14). -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

open scoped InnerProductSpace

namespace Minor
variable {L n : ℕ} {s t : ℝ}

theorem positive_CS {T : Op} (h : T.IsPositive) (x y : Space) :
    ‖⟪x, T y⟫_ℂ‖ ≤ √‖⟪x, T x⟫_ℂ‖ * √‖⟪y, T y⟫_ℂ‖ := by
  let core : PreInnerProductSpace.Core ℂ Space := {
    inner := fun x y ↦ ⟪x,T y⟫_ℂ
    conj_inner_symm := fun x y ↦ (inner_conj_symm _ _).trans (h.inner_left_eq_inner_right x y)
    re_inner_nonneg := h.re_inner_nonneg_right
    add_left := fun _ _ _ ↦ inner_add_left _ _ _
    smul_left := fun _ _ _ ↦ inner_smul_left _ _ _ }
  have hh : ‖⟪x, T y⟫_ℂ‖ ≤ √(RCLike.re ⟪x,T x⟫_ℂ) * √(RCLike.re ⟪y,T y⟫_ℂ) :=
    @InnerProductSpace.Core.norm_inner_le_norm ℂ Space _ _ _ core x y
  exact hh.trans (mul_le_mul (sqrt_le_sqrt (RCLike.re_le_norm _))
    (sqrt_le_sqrt (RCLike.re_le_norm _)) (sqrt_nonneg _) (sqrt_nonneg _))

def diagonal (e : ONB) (t s : ℝ) (n i : ℕ) := ‖⟪e i,K n s t (e i)⟫_ℂ‖
def signed (n : ℕ) (s t : ℝ) := ((-1 : ℂ)^(n-1)) • K n s t

theorem signed_norm (x y : Space) (n : ℕ) (s t : ℝ) :
    ‖⟪x,signed n s t y⟫_ℂ‖ = ‖⟪x,K n s t y⟫_ℂ‖ := by
  simp [signed,smul_apply,inner_smul_right]

theorem diag_eq_re (hk : kernelOperators) (hs : 0 ≤ s) (ht : 0 < t)
    (e : ONB) (n i : ℕ) :
    diagonal e t s n i = (⟪e i,signed n s t (e i)⟫_ℂ).re := by
  rw [diagonal,← signed_norm]
  have hp := (hk n s t hs ht).2.2.inner_nonneg_right (e i)
  exact congrArg Complex.re (RCLike.norm_of_nonneg' hp)

theorem diagonal_sum (hk : kernelOperators) (htr : traceFormulas)
    (hs : 0 ≤ s) (ht : 0 < t) (e : ONB) (n : ℕ) :
    HasSum (diagonal e t s n) |trK n s t| := by
  have h := Complex.hasSum_re (((htr n s t hs ht).1.smul ((-1:ℂ)^(n-1))).2 e)
  change HasSum (fun i ↦ (⟪e i,signed n s t (e i)⟫_ℂ).re) _ at h
  simp_rw [← diag_eq_re hk hs ht e n] at h
  have he : (((-1:ℂ)^(n-1)) * ↑(trK n s t)).re = (-1:ℝ)^(n-1) * trK n s t := by
    norm_cast
  rw [he] at h
  have hp := h.nonneg (fun _ ↦ norm_nonneg _)
  have ha := abs_of_nonneg hp
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at ha
  rwa [ha]

theorem entry_bound (hk : kernelOperators) (hs : 0 ≤ s) (ht : 0 < t)
    (e : ONB) (n i j : ℕ) : ‖⟪e i,K n s t (e j)⟫_ℂ‖ ≤
      √(diagonal e t s n i)*√(diagonal e t s n j) := by
  have hp : (signed n s t).IsPositive := (hk n s t hs ht).2.2
  simpa only [signed_norm,diagonal] using positive_CS hp (e i) (e j)

abbrev Perm (L : ℕ) := Equiv.Perm (Fin L)

def factor (D : ℕ → ℕ → ℝ) (m : Orders L n) (σ : Perm L) (a : Indices L) :=
  ∏ j, √(D (m j).val (a.val j)) * √(D (m j).val (a.val (σ j)))

theorem factor_nonneg (D : ℕ → ℕ → ℝ) (m : Orders L n) (σ : Perm L) (a : Indices L) :
    0 ≤ factor D m σ a := Finset.prod_nonneg (fun _ _ ↦ by positivity)

def rawFactor (D : ℕ → ℕ → ℝ) (m : Orders L n) (σ : Perm L) (x : Fin L → ℕ) :=
  ∏ j, √(D (m j).val (x j)) * √(D (m j).val (x (σ j)))

theorem factor_image_bound {ι : Type} {D : ℕ → ℕ → ℝ} {b : ℕ → ℝ}
    (hD : ∀ k i, 0 ≤ D k i) (hb : ∀ k, HasSum (D k) (b k))
    (m : Orders L n) (σ : Perm L) (A : Finset ι) {x : ι → Fin L → ℕ}
    (hx : Function.Injective x) : ∑ a ∈ A, rawFactor D m σ (x a) ≤ ∏ j, b (m j).val := by
  let F : Contraction.Matrices (Fin L) := fun j u v ↦ √(D (m j).val u)*√(D (m j).val v)
  have hF (j u v) : 0 ≤ F j u v := by unfold F; positivity
  let B := A.image x
  let S := B.biUnion fun x ↦ Finset.univ.image x
  have hS (x) (hx : x ∈ B) (i) : x i ∈ S :=
    Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have he : ∑ a ∈ A, rawFactor D m σ (x a) = ∑ a ∈ B, Contraction.entry σ F a :=
    (Finset.sum_image (f := Contraction.entry σ F) hx.injOn).symm
  rw [he]
  refine (Contraction.finite_box σ S F hF B hS).trans ?_
  refine Finset.prod_le_prod₀ ?_ ?_
  · intro j _
    split
    · exact Finset.sum_nonneg fun _ _ ↦ hF _ _ _
    · exact sqrt_nonneg _
  · intro j _
    have hm := (hb (m j).val).summable.sum_le_tsum S (fun i _ ↦ hD _ _)
    rw [(hb _).tsum_eq] at hm
    split
    · simpa only [F,← sq,sq_sqrt (hD _ _)] using hm
    · simp only [F,mul_pow,sq_sqrt (hD _ _),← Finset.mul_sum,← Finset.sum_mul]
      rw [← sq, sqrt_sq (Finset.sum_nonneg fun _ _ ↦ hD _ _)]
      exact hm

theorem factor_sum {D : ℕ → ℕ → ℝ} {b : ℕ → ℝ}
    (hD : ∀ k i, 0 ≤ D k i) (hb : ∀ k, HasSum (D k) (b k))
    (m : Orders L n) (σ : Perm L) :
    Summable (factor D m σ) ∧ (∑' a, factor D m σ a) ≤ ∏ j, b (m j).val := by
  have h (A : Finset (Indices L)) : ∑ a ∈ A, factor D m σ a ≤ ∏ j, b (m j).val :=
    factor_image_bound hD hb m σ A Subtype.val_injective
  have hi := summable_of_sum_le (factor_nonneg D m σ) h
  exact ⟨hi,hi.tsum_le_of_sum_le h⟩

def envelope (D : ℕ → ℕ → ℝ) (L n : ℕ) (a : Indices L) :=
  ∑ m ∈ multi L n, multinomial m * ∑ σ : Perm L, factor D m σ a

theorem envelope_sum {D : ℕ → ℕ → ℝ} {b : ℕ → ℝ}
    (hD : ∀ k i, 0 ≤ D k i) (hb : ∀ k, HasSum (D k) (b k)) (L n : ℕ) :
    Summable (envelope D L n) ∧ (∑' a, envelope D L n a) ≤
      (L.factorial:ℝ) * ∑ m ∈ multi L n, multinomial m * ∏ j, b (m j).val := by
  have hf (m : Orders L n) (σ : Perm L) (_ : σ ∈ Finset.univ) :=
    (factor_sum hD hb m σ).1
  have hg (m : Orders L n) (_ : m ∈ multi L n) :
      Summable (fun a ↦ multinomial m * ∑ σ : Perm L, factor D m σ a) :=
    (summable_sum (hf m)).mul_left _
  refine ⟨summable_sum hg,?_⟩
  unfold envelope
  rw [Summable.tsum_finsetSum hg,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m _
  rw [tsum_mul_left,Summable.tsum_finsetSum (hf m),mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by unfold multinomial; positivity)
  refine (Finset.sum_le_sum (s := Finset.univ) (fun σ _ ↦ (factor_sum hD hb m σ).2)).trans_eq ?_
  simp [Perm,Fintype.card_perm]

theorem sign_norm (σ : Perm L) : ‖((Equiv.Perm.sign σ:ℤ):ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]

theorem det_le (hk : kernelOperators) (hs : 0 ≤ s) (ht : 0 < t)
    (e : ONB) (a : Indices L) (m : Orders L n) {D : ℕ → ℕ → ℝ}
    (hD : ∀ k i, diagonal e t s k i ≤ D k i) :
    ‖(minorMatrix e a m s t).det‖ ≤ ∑ σ : Perm L, factor D m σ a := by
  rw [Matrix.det_apply']
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro σ _
  rw [norm_mul,sign_norm,one_mul,norm_prod]
  apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
  intro j _
  rw [minorMatrix,Matrix.of_apply,mul_comm]
  exact (entry_bound hk hs ht e (m j).val _ _).trans
    (mul_le_mul (sqrt_le_sqrt (hD _ _)) (sqrt_le_sqrt (hD _ _))
      (sqrt_nonneg _) (sqrt_nonneg _))

theorem minorAbs_nonneg (e : ONB) (a : Indices L) (n : ℕ) (s t : ℝ) :
    0 ≤ minorAbs e a n s t := Finset.sum_nonneg fun _ _ ↦ by unfold multinomial; positivity

theorem minorJet_le (e : ONB) (a : Indices L) (n : ℕ) (s t : ℝ) :
    ‖minorJet e a n s t‖ ≤ minorAbs e a n s t := by
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun m _ ↦ ?_)
  rw [norm_mul,Complex.norm_of_nonneg (show 0 ≤ multinomial m by unfold multinomial; positivity)]

theorem minorAbs_le (hk : kernelOperators) (hs : 0 ≤ s) (ht : 0 < t)
    (e : ONB) (a : Indices L) (n : ℕ) {D : ℕ → ℕ → ℝ}
    (hD : ∀ k i, diagonal e t s k i ≤ D k i) :
    minorAbs e a n s t ≤ envelope D L n a :=
  Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (det_le hk hs ht e a m hD)
    (by unfold multinomial; positivity)

end Minor

open Minor

theorem minorDifferentiation_of_gram (hg : lemma2_1) (hk : kernelOperators)
    (htr : traceFormulas) : minorDifferentiation := by
  intro L _ e t ht n s hs
  have hsum (k : ℕ) := diagonal_sum hk htr hs.1 ht e k
  obtain ⟨hi,hb⟩ := envelope_sum (fun k i ↦ norm_nonneg _) hsum L n
  have h (a : Indices L) := minorAbs_le hk hs.1 ht e a n
    (D := diagonal e t s) (fun _ _ ↦ le_rfl)
  have hf := Summable.of_nonneg_of_le (fun a ↦ minorAbs_nonneg e a n s t) h hi
  exact ⟨fun a ↦ minor_derivatives hg hs ht e a n,hf,(hf.tsum_le_tsum h hi).trans hb⟩

end KPZLDP
