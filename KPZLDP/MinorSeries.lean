module

public import KPZLDP.MinorBound

/-! Uniform summability and termwise differentiation on the closed interval, Lemma 4.4. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

open scoped InnerProductSpace ContDiff
namespace Minor
variable {L : ℕ} {s t : ℝ}

def endpoint (n : ℕ) : ℝ := if n = 0 then 1 else 0

theorem diagonal_deriv (hg : lemma2_1) (hs : s ∈ unitSegment) (ht : 0 < t)
    (e : ONB) (n i : ℕ) :
    HasDerivWithinAt (fun u ↦ diagonal e t u n i)
      (if n = 0 then diagonal e t s (n+1) i else -diagonal e t s (n+1) i)
      unitSegment s := by
  have hk := kernelOperators_of_gram hg
  let c := (-1:ℂ)^(n-1)
  have h (x) (hx : x ∈ unitSegment) :
      diagonal e t x n i = (c * ⟪e i, K n x t (e i)⟫_ℂ).re := by
    rw [diag_eq_re hk hx.1 ht,signed,smul_apply,inner_smul_right]
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt s
    ((entry_deriv hg hs ht (e i) (e i) n).const_mul c)
  have he : (if n = 0 then diagonal e t s (n+1) i else -diagonal e t s (n+1) i) =
      (c * ⟪e i, K (n+1) s t (e i)⟫_ℂ).re := by
    simp only [diag_eq_re hk hs.1 ht,signed,smul_apply,inner_smul_right]
    cases n with
    | zero => simp [c]
    | succ n => simp [c, pow_succ (-(1:ℂ)) n]
  rw [he]
  exact hd.congr h (h s hs)

theorem diagonal_dom (hg : lemma2_1) (hs : s ∈ unitSegment) (ht : 0 < t)
    (e : ONB) (n i : ℕ) :
    diagonal e t s n i ≤ diagonal e t (endpoint n) n i := by
  have hd (x) (hx : x ∈ unitSegment) := diagonal_deriv hg hx ht e n i
  have hc : ContinuousOn (fun x ↦ diagonal e t x n i) unitSegment :=
    fun x hx ↦ (hd x hx).continuousWithinAt
  have hdi (x) (hx : x ∈ interior unitSegment) := (hd x (interior_subset hx)).mono interior_subset
  have hconv : Convex ℝ unitSegment := convex_Icc _ _
  unfold endpoint
  split_ifs with hn
  · have hm := monotoneOn_of_hasDerivWithinAt_nonneg hconv hc hdi
      (fun x _ ↦ by rw [ite_eq_left hn]; exact norm_nonneg _)
    exact hm hs (show (1:ℝ) ∈ unitSegment from ⟨zero_le_one,le_rfl⟩) hs.2
  · have hm := antitoneOn_of_hasDerivWithinAt_nonpos hconv hc hdi
      (fun x _ ↦ by rw [ite_eq_right hn]; exact neg_nonpos.mpr (norm_nonneg _))
    exact hm (show (0:ℝ) ∈ unitSegment from ⟨le_rfl,zero_le_one⟩) hs hs.1

theorem uniform_majorant (hg : lemma2_1) (ht : 0 < t)
    (e : ONB) (L n : ℕ) :
    ∃ M : Indices L → ℝ, Summable M ∧
      ∀ a, ∀ s ∈ unitSegment, minorAbs e a n s t ≤ M a := by
  have hk := kernelOperators_of_gram hg
  have htr := traceFormulas_of_gram hg
  let D := fun k ↦ diagonal e t (endpoint k) k
  have he (k : ℕ) : 0 ≤ endpoint k := by unfold endpoint; split <;> simp
  have hsum (k : ℕ) : HasSum (D k) |trK k (endpoint k) t| := diagonal_sum hk htr (he k) ht e k
  exact ⟨envelope D L n,(envelope_sum (fun _ _ ↦ norm_nonneg _) hsum L n).1,
    fun a _ hs ↦ minorAbs_le hk hs.1 ht e a n (diagonal_dom hg hs ht e)⟩

variable {ι : Type}

theorem differentiate_sum {f g : ι → ℝ → ℂ} {M : ι → ℝ}
    (hs : s ∈ unitSegment) (hi : ∀ x ∈ unitSegment, Summable (fun i ↦ f i x))
    (hM : Summable M) (hb : ∀ i, ∀ x ∈ unitSegment, ‖g i x‖ ≤ M i)
    (hd : ∀ i, ∀ x ∈ unitSegment, HasDerivWithinAt (f i) (g i x) unitSegment x) :
    HasDerivWithinAt (fun x ↦ ∑' i, f i x) (∑' i, g i s) unitSegment s := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have h : Tendsto (fun x ↦ ∑' i, slope (f i) s x) (𝓝[unitSegment \ {s}] s)
      (𝓝 (∑' i, g i s)) := by
    refine tendsto_tsum_of_dominated_convergence hM
      (fun i ↦ hasDerivWithinAt_iff_tendsto_slope.mp (hd i s hs)) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    intro i
    have hn : x ≠ s := hx.2
    rw [slope_def_module,norm_smul,norm_inv,inv_mul_le_iff₀
      (norm_pos_iff.mpr (sub_ne_zero.mpr hn)),mul_comm]
    exact (convex_Icc 0 (1:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (hd i) (hb i) hs hx.1
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp only [slope_def_module,Complex.real_smul,tsum_mul_left,(hi x hx.1).tsum_sub (hi s hs)]

def total (e : ONB) (L : ℕ) (t : ℝ) (n : ℕ) (s : ℝ) :=
  ∑' a : Indices L, minorJet e a n s t

theorem total_deriv (hg : lemma2_1) (hm : minorDifferentiation) (ht : 0 < t) (e : ONB)
    (hL : 0 < L) (n : ℕ)
    (hs : s ∈ unitSegment) :
    HasDerivWithinAt (total e L t n) (total e L t (n+1) s) unitSegment s := by
  obtain ⟨M,hM,hb⟩ := uniform_majorant hg ht e L (n+1)
  exact differentiate_sum (f := fun a x ↦ minorJet e a n x t)
    (g := fun a x ↦ minorJet e a (n+1) x t) hs
    (fun x hx ↦ Summable.of_norm_bounded (hm L hL e t ht n x hx).2.1
      (fun a ↦ minorJet_le _ _ _ _ _)) hM
    (fun a x hx ↦ (minorJet_le _ _ _ _ _).trans (hb a x hx))
    (fun a _ hx ↦ minorJet_deriv hg hx ht e a n)

theorem real_deriv {f : ℝ → ℝ} {g : ℝ → ℂ} {v : ℂ} (hs : s ∈ unitSegment)
    (he : ∀ x ∈ unitSegment, g x = (f x : ℂ))
    (hd : HasDerivWithinAt g v unitSegment s) :
    HasDerivWithinAt f v.re unitSegment s ∧ v = ↑(derivWithin f unitSegment s) := by
  have h : HasDerivWithinAt f v.re unitSegment s := by
    have h1 (x) (hx : x ∈ unitSegment) : f x = (Complex.reCLM ∘ g) x := by simp [he x hx]
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt s hd).congr h1 (h1 s hs)
  have h2 : HasDerivWithinAt g (v.re:ℂ) unitSegment s :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt s h).congr he (he s hs)
  have hu := uniqueDiffOn_Icc zero_lt_one s hs
  exact ⟨h,by rw [h.derivWithin hu]; exact hu.eq_deriv _ hd h2⟩

theorem total_eq (hg : lemma2_1) (hw : wedgeExpansion) (hm : minorDifferentiation) (ht : 0 < t)
    (e : ONB) (hL : 0 < L) (n : ℕ) :
    ∀ s ∈ unitSegment, total e L t n s = (wedgeJet L n s t : ℂ) := by
  induction n with
  | zero =>
    intro s hs
    simp only [total,minorJet_zero,wedgeJet,iteratedDerivWithin_zero]
    exact (hw.2 e L hL s t hs.1 ht).1.tsum_eq
  | succ n ih =>
    intro s hs
    have h := real_deriv (f := fun x ↦ wedgeJet L n x t) hs ih
      (total_deriv hg hm ht e hL n hs)
    simpa only [wedgeJet,iteratedDerivWithin_succ] using h.2

end Minor

open Minor

theorem lemma4_4_of_minors (hg : lemma2_1) (hw : wedgeExpansion)
    (hm : minorDifferentiation) : lemma4_4 := by
  intro L hL e t ht
  have he := total_eq hg hw hm ht e hL
  constructor
  · have hd (j : ℕ) : DifferentiableOn ℝ
        (iteratedDerivWithin j (fun x ↦ wedgeTrace L x t) unitSegment) unitSegment := by
      intro s hs
      exact (real_deriv (f := fun x ↦ wedgeJet L j x t) hs (he j)
        (total_deriv hg hm ht e hL j hs)).1.differentiableWithinAt
    apply contDiffOn_infty.mpr
    exact fun _ ↦ contDiffOn_of_continuousOn_differentiableOn_deriv
      (fun j _ ↦ (hd j).continuousOn) (fun j _ ↦ hd j)
  · intro n
    obtain ⟨M,hM,hb⟩ := uniform_majorant hg ht e L n
    constructor
    · refine HasSumUniformlyOn.congr_right (g := total e L t n) ?_ (he n)
      rw [hasSumUniformlyOn_iff_tendstoUniformlyOn]
      exact tendstoUniformlyOn_tsum hM (fun a s hs ↦ (minorJet_le _ _ _ _ _).trans (hb a s hs))
    · apply HasSumUniformlyOn.summableUniformlyOn
        (g := fun s ↦ ∑' a : Indices L, minorAbs e a n s t)
      rw [hasSumUniformlyOn_iff_tendstoUniformlyOn]
      apply tendstoUniformlyOn_tsum hM
      intro a s hs
      rw [Real.norm_of_nonneg (minorAbs_nonneg _ _ _ _ _)]
      exact hb a s hs

theorem lemma4_4_of_gram (hg : lemma2_1) (hw : wedgeExpansion) : lemma4_4 :=
  lemma4_4_of_minors hg hw (minorDifferentiation_of_gram hg
    (kernelOperators_of_gram hg) (traceFormulas_of_gram hg))

theorem main_of_gram_and_spectral (hf : fredholmInput) (hg : lemma2_1)
    (hw : wedgeExpansion) (hs : spectralExpansion) : theorem1_2 :=
  main_of_gram_and_exterior hf hg hw (lemma4_4_of_gram hg hw) hs

end KPZLDP
