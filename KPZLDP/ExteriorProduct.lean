module

public import KPZLDP.Main

/-! The generating function of the exterior traces. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

open scoped InnerProductSpace
open HalfSpaceKPZ.Polymer
namespace Exterior

def subsets (L : ℕ) : Set (Finset ℕ) := Finset.card ⁻¹' {L}

def enumerate (L : ℕ) : Indices L ≃ subsets L where
  toFun a := ⟨Finset.univ.image a.val, by
    change (Finset.univ.image a.val).card = L
    rw [Finset.card_image_of_injective _ a.property.injective, Finset.card_univ, Fintype.card_fin]⟩
  invFun A := ⟨A.val.orderEmbOfFin (show A.val.card = L from A.property),
    (A.val.orderEmbOfFin _).strictMono⟩
  left_inv a := by
    apply Subtype.ext
    exact (Finset.orderEmbOfFin_unique _ (fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))
      a.property).symm
  right_inv A := by
    apply Subtype.ext
    apply Finset.coe_injective
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact Finset.range_orderEmbOfFin _ _

variable {t s : ℝ} {e : ONB} {d : ℕ → ℝ}

theorem diagonal_expansion (hs : 0 ≤ s) (ht : 0 < t)
    (hd : ∀ i, 0 ≤ d i ∧ K 0 s t (e i) = (d i:ℂ) • e i) (L : ℕ) :
    HasSum (fun A : subsets L ↦ ∏ i ∈ A.val, d i) (wedgeTrace L s t) := by
  apply (enumerate L).hasSum_iff.mp
  apply (Complex.hasSum_re (expansion hs ht e L)).congr_fun
  intro a
  have hm : minorMatrix e a (0 : Orders L 0) s t =
      Matrix.diagonal (fun i ↦ (d (a.val i):ℂ)) := by
    ext i j
    simp only [minorMatrix, Matrix.of_apply, Pi.zero_apply, Fin.val_zero, (hd _).2,
      inner_smul_right, orthonormal_iff_ite.mp e.orthonormal, a.property.injective.eq_iff,
      Matrix.diagonal_apply]
    split <;> simp_all only [mul_one, mul_zero]
  change ∏ i ∈ Finset.univ.image a.val, d i = (minor e a s t).re
  rw [Finset.prod_image a.property.injective.injOn, minor, hm, Matrix.det_diagonal,
    ← Complex.ofReal_prod, Complex.ofReal_re]

theorem generating (hs : 0 ≤ s) (ht : 0 < t)
    (hd : ∀ i, 0 ≤ d i ∧ K 0 s t (e i) = (d i:ℂ) • e i) (z : ℝ) :
    HasProd (fun i ↦ 1 + z*d i) (∑' L, z^L * wedgeTrace L s t) ∧
      Summable (fun L ↦ z^L * wedgeTrace L s t) := by
  let f := fun A : Finset ℕ ↦ ∏ i ∈ A, z*d i
  have hL (L : ℕ) : HasSum (fun A : subsets L ↦ f A.val) (z^L * wedgeTrace L s t) := by
    apply ((diagonal_expansion hs ht hd L).mul_left (z^L)).congr_fun
    intro A
    rw [show f A.val = _ from Finset.prod_mul_distrib, Finset.prod_const,
      show A.val.card = L from A.property]
  have ha : Summable (fun L ↦ ‖z^L * wedgeTrace L s t‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun L ↦ ?_) (Real.summable_pow_div_factorial (|z| * |trK 0 s t|))
    rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_pow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (wedge_bound hs ht L) (by positivity)
  have hf : Summable f := by
    apply Summable.of_norm
    have hu (L : ℕ) : HasSum (fun A : subsets L ↦ ‖f A.val‖)
        (‖z^L * wedgeTrace L s t‖) := by
      have hw := diagonal_expansion hs ht hd L
      have hn : 0 ≤ wedgeTrace L s t := hw.nonneg fun A ↦ Finset.prod_nonneg fun i _ ↦ (hd i).1
      rw [norm_mul, Real.norm_eq_abs (wedgeTrace L s t), abs_of_nonneg hn]
      apply (hw.mul_left ‖z^L‖).congr_fun
      intro A
      rw [show f A.val = _ from Finset.prod_mul_distrib, Finset.prod_const,
        show A.val.card = L from A.property, norm_mul, Real.norm_eq_abs (∏ i ∈ A.val, d i),
        abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ (hd i).1)]
    refine (summable_partition (s := subsets) (fun _ ↦ norm_nonneg _)
      (fun A ↦ ⟨A.card, rfl, fun i hi ↦ Eq.symm (show A.card = i from hi)⟩)).mpr
        ⟨fun L ↦ (hu L).summable, ?_⟩
    exact ha.congr fun L ↦ (hu L).tsum_eq.symm
  have h := hf.hasSum.tsum_fiberwise Finset.card
  have hg : HasSum (fun L ↦ z^L * wedgeTrace L s t) (∑' A, f A) :=
    h.congr_fun fun L ↦ (hL L).tsum_eq.symm
  refine ⟨?_,hg.summable⟩
  rw [hg.tsum_eq]
  exact hasProd_one_add_of_hasSum_prod (f := fun i ↦ z*d i) hf.hasSum

theorem det_pos (hs : 0 < s) (ht : 0 < t) : 0 < detK s t := by
  rw [← laplace_eq_detK hs ht,laplace]
  apply integral_exp_pos
  have hm := measurable_U ht
  apply (integrable_const (μ := P) (1:ℝ)).mono' (by fun_prop)
  filter_upwards [U_ae_nonneg ht] with ω hω
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) hω

theorem eigen_ne_one (hs : 0 < s) (ht : 0 < t)
    (hd : ∀ i, 0 ≤ d i ∧ K 0 s t (e i) = (d i:ℂ) • e i) (i : ℕ) : d i ≠ 1 := by
  have hp := (generating hs.le ht hd (-1)).1
  have he (L : ℕ) : (-1:ℝ)^L*wedgeTrace L s t = fredholmTerm halfLine (kernel s t) L := by
    rw [wedgeTrace, ← mul_assoc, ← mul_pow]; simp
  simp_rw [he] at hp
  intro hi
  have hz : Tendsto (fun A : Finset ℕ ↦ ∏ j ∈ A, (1 + -1*d j)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({i} : Finset ℕ)] with A hA
    exact (Finset.prod_eq_zero (show i ∈ A from hA (Finset.mem_singleton_self i))
      (by simp [hi])).symm
  exact (det_pos hs ht).ne' (tendsto_nhds_unique hp hz)

theorem eigen_le_norm (hd : ∀ i, 0 ≤ d i ∧ K 0 s t (e i) = (d i:ℂ) • e i) (i : ℕ) :
    d i ≤ ‖K 0 s t‖ := by
  have h := (K 0 s t).le_opNorm (e i)
  rwa [(hd i).2,norm_smul,Complex.norm_of_nonneg (hd i).1,e.orthonormal.norm_eq_one i,
    mul_one,mul_one] at h

theorem norm_lt_one (ht : 0 < t) : ‖K 0 1 t‖ < 1 := by
  have h₀ : K 0 0 t = 0 := by
    apply (kernelOperators_checked 0 0 t le_rfl ht).1.unique
    intro f
    filter_upwards [Lp.coeFn_zero ℂ 2 halfLine] with x hx
    simp [kernelJet,kernel,airyRealLaplaceKernel]
    exact hx
  have hc : ContinuousOn (fun u ↦ ‖K 0 u t‖) (Icc 0 1) := by
    intro u hu
    exact ((K_deriv lemma2_1_checked hu.1 ht 0).continuousWithinAt.mono Icc_subset_Ici_self).norm
  by_contra! hn
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc zero_le_one hc
    (show (1:ℝ) ∈ Icc ‖K 0 0 t‖ ‖K 0 1 t‖ from ⟨by simp [h₀],hn⟩)
  have hpos : 0 < u := hu.1.lt_of_ne (by rintro rfl; simp [h₀] at he)
  obtain ⟨e,d,hd,htr,_⟩ := spectralExpansion_checked t ht u hu
  obtain ⟨i,_,hmax⟩ := Approximation.maximum htr (fun i ↦ (hd i).1) ∅
  have hp : (K 0 u t).IsPositive := by
    simpa using (kernelOperators_checked 0 u t hu.1 ht).2.2
  have hb := Approximation.cut_bound hp hd ∅ (hd i).1 hmax
  simp only [Approximation.cut, Finset.sum_empty,sub_zero] at hb
  apply eigen_ne_one hpos ht hd i
  exact le_antisymm ((eigen_le_norm hd i).trans_eq he) (he.symm.trans_le hb)


/-- At the right endpoint the determinant of I+K/32 grows at least exp(trace/33). -/
theorem lower (ht : 0 < t) :
    exp (trK 0 1 t / 33) ≤ ∑' L, (1/32:ℝ)^L * wedgeTrace L 1 t := by
  obtain ⟨e,d,hd,htr,_⟩ := spectralExpansion_checked t ht 1 ⟨zero_le_one,le_rfl⟩
  have hp := (generating zero_le_one ht hd (1/32)).1
  have hlim : Tendsto (fun A : Finset ℕ ↦ exp ((∑ i ∈ A, d i) / 33)) atTop
      (𝓝 (exp (trK 0 1 t / 33))) :=
    (show Tendsto (fun A : Finset ℕ ↦ ∑ i ∈ A, d i) atTop (𝓝 (trK 0 1 t)) from htr).div_const 33 |>.rexp
  apply le_of_tendsto_of_tendsto' hlim hp
  intro A
  rw [Finset.sum_div,Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ (exp_pos _).le) ?_
  intro i _
  have h := (eigen_le_norm hd i).trans (norm_lt_one ht).le
  have hn := (hd i).1
  have ha := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + (1/32:ℝ)*d i by positivity)
  apply (Real.le_log_iff_exp_le (by positivity)).mp
  apply le_trans _ ha
  rw [le_sub_comm, ← one_div, div_le_iff₀ (by positivity)]
  nlinarith


end Exterior
end KPZLDP
