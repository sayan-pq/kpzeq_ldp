module

public import KPZLDP.Regions
public import KPZLDP.Series
public import KPZLDP.Differentiate

/-! Apply the closed-interval sum criterion to the signed exterior traces in §4. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

open scoped ContDiff
variable {n L : ℕ}

private theorem orders_all (hL : 2 ≤ L) (n : ℕ) :
    (∑ m ∈ multi L n, multinomial m) = (L : ℝ)^n ∧
    ∀ m ∈ multi L n, multiplicity m ≤ (n.factorial : ℝ)/(L-n).factorial := by
  rcases Nat.eq_zero_or_pos n with hn|hn
  · subst n
    have h : multi L 0 = {0} := by
      ext m
      rw [show m = 0 by funext i; exact Fin.ext (by simp)]
      simp [multi]
    rw [h]
    simp [multinomial,multiplicity,active]
  · exact multinomialSum_checked L n hL hn

private theorem bound_jet {s t K : ℝ} (hL : 2 ≤ L)
    (h : ∀ i ≤ n, |trK i s t| ≤ K) :
    jetBound L n s t ≤ n.factorial * ((L : ℝ)^n * K^L / (L-n).factorial) := by
  obtain ⟨hs,hm⟩ := orders_all hL n
  calc
    _ ≤ ∑ m ∈ multi L n, multinomial m * ((n.factorial : ℝ)/(L-n).factorial) * K^L := by
      apply Finset.sum_le_sum
      intro m hmem
      have h₁ : 0 ≤ multinomial m := by unfold multinomial; positivity
      have h₂ : 0 ≤ trProduct m s t := by unfold trProduct; positivity
      have hp : trProduct m s t ≤ K^L := by
        simpa only [trProduct, Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
          (Finset.prod_le_prod₀ (s := Finset.univ) (f := fun i ↦ |trK (m i).val s t|)
            (g := fun _ ↦ K) (fun _ _ ↦ abs_nonneg _) fun i _ ↦ h _ (Nat.le_of_lt_succ (m i).isLt))
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hm m hmem) h₁) hp h₂ (by positivity)
    _ = _ := by rw [← Finset.sum_mul,← Finset.sum_mul,hs]; ring

private theorem factorial_sum {K : ℝ} (hK : 0 < K) (n : ℕ) :
    Summable (combinatorialFactor n K) := by
  rcases Nat.eq_zero_or_pos n with hn|hn
  · subst n
    unfold combinatorialFactor
    simpa only [pow_zero,one_mul,Nat.sub_zero] using
      (summable_nat_add_iff 2).mpr (NormedSpace.expSeries_div_summable K)
  · obtain ⟨_,_,h⟩ := summationBound_checked K hK
    exact (h n hn).1

private theorem exterior_uniform (hj : lemma4_4) (hs : spectralExpansion) (htr : lemma4_1)
    {t : ℝ} (ht : 0 < t) (n : ℕ) :
    SummableUniformlyOn
      (fun j s ↦ |iteratedDerivWithin n (seriesTerm t j) unitSegment s|) unitSegment := by
  obtain ⟨C,hC,h⟩ := trace_uniform htr ht
  let K := (n.factorial : ℝ)*C*exp (t*((n : ℝ)+1)^3/12)
  have hK : 0 < K := by dsimp only [K]; positivity
  let f := fun j s ↦ |iteratedDerivWithin n (seriesTerm t j) unitSegment s|
  let M := fun j : ℕ ↦ (n.factorial : ℝ) * ((((j+1 : ℕ) : ℝ)^n) * K^(j+1) / (j+1-n).factorial)
  have hM : Summable M := by
    rw [← summable_nat_add_iff 1]
    exact (factorial_sum hK n).mul_left _
  have hbound (j : ℕ) (hj : 1 ≤ j) (s : ℝ) (hs' : s ∈ unitSegment) : ‖f j s‖ ≤ M j := by
    obtain ⟨_,_,_,_,hb⟩ := hs t ht s hs'
    dsimp only [f]
    unfold seriesTerm
    rw [Real.norm_eq_abs, abs_abs, iteratedDerivWithin_const_mul_field, abs_mul, abs_pow,
      abs_neg, abs_one, one_pow, one_mul]
    refine (hb (j+1) (Nat.succ_pos j) n).2.trans (bound_jet (K := K) (by omega) ?_)
    intro i hi
    refine (h s hs' i).trans ?_
    have hfac := Nat.factorial_le hi
    unfold K
    gcongr
  obtain ⟨e,_,_⟩ := hs t ht 0 ⟨le_rfl,zero_le_one⟩
  have hc : ContinuousOn (f 0) unitSegment := by
    have hc := (hj 1 one_pos e t ht).1
    have hc' : ContDiffOn ℝ ∞ (seriesTerm t 0) unitSegment := contDiffOn_const.mul hc
    exact (hc'.continuousOn_iteratedDerivWithin (m := n) (by simp) (uniqueDiffOn_Icc one_pos)).abs
  obtain ⟨B,hfirst⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let w := fun j ↦ if j = 0 then B else M j
  have hw : Summable w := by
    rw [← summable_nat_add_iff 1]
    simpa only [w, Nat.succ_ne_zero, ite_false] using (summable_nat_add_iff 1).mpr hM
  apply HasSumUniformlyOn.summableUniformlyOn (g := fun s ↦ ∑' j, f j s)
  rw [hasSumUniformlyOn_iff_tendstoUniformlyOn]
  apply tendstoUniformlyOn_tsum hw
  intro j s hs'
  rcases Nat.eq_zero_or_pos j with hj|hj
  · subst j; exact hfirst s hs'
  · rw [show w j = M j from ite_eq_right hj.ne']
    exact hbound j hj s hs'

theorem proposition4_5_of_spectral (hs : spectralExpansion) (htr : lemma4_1)
    (hj : lemma4_4) : proposition4_5 := by
  intro t ht
  obtain ⟨e,_,_⟩ := hs t ht 0 ⟨le_rfl,zero_le_one⟩
  have hc (i : ℕ) : ContDiffOn ℝ ∞ (seriesTerm t i) unitSegment :=
    contDiffOn_const.mul (hj (i+1) (Nat.succ_pos _) e t ht).1
  have hsum (s : ℝ) (h : s ∈ unitSegment) : Summable (fun i ↦ |seriesTerm t i s|) := by
    simpa only [iteratedDerivWithin_zero] using (exterior_uniform hj hs htr ht 0).summable h
  have hstep (n : ℕ) := proposition4_2_checked (n+1) (Nat.succ_pos n) (seriesTerm t)
    (fun i ↦ contDiffOn_infty.mp (hc i) _) hsum (fun j _ ↦ exterior_uniform hj hs htr ht j)
  refine ⟨contDiffOn_infty.mpr (fun n ↦ (hstep n).1.of_le (by simp)),?_⟩
  intro n s h
  obtain ⟨_,_,_,_,hb⟩ := hs t ht s h
  refine ⟨?_,fun L hL ↦ (hb L hL n).2⟩
  rcases Nat.eq_zero_or_pos n with hn|hn
  · subst n
    simp only [wedgeJet,iteratedDerivWithin_zero]
    exact (hsum s h).of_abs.hasSum
  · apply ((hstep n).2 n ⟨hn,Nat.le_succ _⟩ s h).congr_fun
    intro i
    unfold seriesTerm wedgeJet
    rw [iteratedDerivWithin_const_mul_field]

/-- The seven remaining inputs on the main path. The first two are external laws,
the others concern Airy integration and the operator and minor formulas. -/
theorem main_of_analytic_inputs (hf : fredholmInput) (ha : airyBounds) (hr : saddleEstimates)
    (ht : traceFormulas) (hw : wedgeExpansion) (hj : lemma4_4) (hs : spectralExpansion) :
    theorem1_2 := by
  have h₂ := lemma2_2_of_regions hr
  have h₃ := lemma2_3_of_cutoffs h₂ hr (truncatedSaddle_of_bounds ha)
  have hi := leadingIntegral_of_trace ht h₂
  have htail := leadingTail_of_estimates hi h₂ h₃
  have htr := lemma4_1_of_estimates (traceSplit_of_estimates ht ha h₃) h₃ ht ha
  have hd := proposition4_5_of_spectral hs htr hj
  have he := proposition4_6_of_regions (exponentialReduction_of_trace htr) htr
  exact main_of_estimates hf hw hj hd he hi h₂ htail

end KPZLDP
