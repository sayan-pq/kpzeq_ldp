module

public import KPZLDP.Fredholm
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Proposition 4.2. Differentiate a series on the closed unit interval by integrating
the uniformly convergent series of derivatives from the left endpoint. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

open scoped ContDiff

section
variable {f g : ℕ → ℝ → ℝ}

private theorem continuous_sum (hg : ∀ i, ContinuousOn (g i) unitSegment)
    (hu : SummableUniformlyOn (fun i s ↦ |g i s|) unitSegment) :
    ContinuousOn (fun s ↦ ∑' i, g i s) unitSegment := by
  have h : TendstoUniformlyOn (fun n s ↦ ∑ i ∈ Finset.range n, g i s)
      (fun s ↦ ∑' i, g i s) atTop unitSegment := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp
      hu.hasSumUniformlyOn.tendstoUniformlyOn_finsetRange ε hε] with n hn
    intro s hs
    have hsum := hu.summable hs
    have hsum' : Summable (fun i ↦ g i s) := hsum.of_abs
    have hdist := hn s hs
    rw [Real.dist_eq, ← hsum.sum_add_tsum_nat_add n, add_sub_cancel_left] at hdist
    rw [Real.dist_eq, ← hsum'.sum_add_tsum_nat_add n, add_sub_cancel_left]
    have htail := norm_tsum_le_tsum_norm ((summable_nat_add_iff n).mpr hsum').norm
    simp only [Real.norm_eq_abs] at htail
    exact (htail.trans (le_abs_self _)).trans_lt hdist
  exact h.continuousOn (Eventually.frequently (Eventually.of_forall
    (fun _ ↦ continuousOn_finsetSum _ (fun i _ ↦ hg i))))

private theorem sum_derivative (hf : ∀ s ∈ unitSegment, Summable (fun i ↦ f i s))
    (hg : ∀ i, ContinuousOn (g i) unitSegment)
    (hd : ∀ i, ∀ s ∈ unitSegment, HasDerivWithinAt (f i) (g i s) unitSegment s)
    (hu : SummableUniformlyOn (fun i s ↦ |g i s|) unitSegment)
    {s : ℝ} (hs : s ∈ unitSegment) :
    HasDerivWithinAt (fun x ↦ ∑' i, f i x) (∑' i, g i s) unitSegment s := by
  let G := fun x ↦ ∑' i, g i x
  let H := fun x : ℝ ↦ G (projIcc 0 1 zero_le_one x)
  have hc : Continuous H :=
    (continuousOn_iff_continuous_domRestrict.mp (continuous_sum hg hu)).comp continuous_projIcc
  have he {x} (hx : x ∈ unitSegment) : H x = G x := by
    dsimp only [H]; rw [projIcc_of_mem _ hx]
  have hzero : (0 : ℝ) ∈ unitSegment := ⟨le_rfl,zero_le_one⟩
  have heq (x) (hx : x ∈ unitSegment) :
      (∑' i, f i x) = (∫ u in (0 : ℝ)..x, H u) + ∑' i, f i 0 := by
    have hsub : Icc 0 x ⊆ unitSegment := Icc_subset_Icc le_rfl hx.2
    have hsub' : Ioc 0 x ⊆ unitSegment := Ioc_subset_Icc_self.trans hsub
    have hi (i) : IntegrableOn (g i) (Ioc 0 x) :=
      ((hg i).mono hsub).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have ha : ContinuousOn (fun u ↦ ∑' i, |g i u|) unitSegment :=
      hu.hasSumUniformlyOn.tendstoUniformlyOn_finsetRange.continuousOn
        (Eventually.frequently (Eventually.of_forall
          (fun _ ↦ continuousOn_finsetSum _ fun i _ ↦ (hg i).abs)))
    have hsum : Summable (fun i ↦ ∫ u in Ioc (0 : ℝ) x, ‖g i u‖) := by
      simp only [Real.norm_eq_abs]
      apply summable_of_sum_le (c := ∫ u in Ioc (0 : ℝ) x, ∑' i, |g i u|)
        (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      intro S
      have hI (i) (_ : i ∈ S) := (hi i).abs
      rw [← integral_finsetSum S hI]
      apply setIntegral_mono_on (integrable_finsetSum _ hI)
        ((ha.mono hsub).integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
      intro y hy
      exact (hu.summable (hsub' hy)).sum_le_tsum _ (fun _ _ ↦ abs_nonneg _)
    have hsum' := hasSum_integral_of_summable_integral_norm hi hsum
    have hint (i) : (∫ u in Ioc (0 : ℝ) x, g i u) = f i x - f i 0 := by
      rw [← intervalIntegral.integral_of_le hx.1]
      have hcont : ContinuousOn (f i) unitSegment :=
        fun z hz ↦ (hd i z hz).continuousWithinAt
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 (hcont.mono hsub) ?_
        (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hx.1]; exact (hg i).mono hsub))
      intro y hy
      exact (hd i y (hsub (Ioo_subset_Icc_self hy))).hasDerivAt
        (Icc_mem_nhds hy.1 (hy.2.trans_le hx.2))
    rw [← sub_eq_iff_eq_add, intervalIntegral.integral_of_le hx.1]
    refine (((hf x hx).hasSum.sub (hf _ hzero).hasSum).unique
      (hsum'.congr_fun fun i ↦ (hint i).symm)).trans ?_
    exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ (he (hsub' hu)).symm
  have h := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const (∑' i, f i 0)
  rw [he hs] at h
  exact h.hasDerivWithinAt.congr heq (heq s hs)
end

theorem proposition4_2_checked : proposition4_2 := by
  intro n hn f hc hf hu
  let F := fun x ↦ ∑' i, f i x
  let J := fun (j i : ℕ) ↦ iteratedDerivWithin j (f i) unitSegment
  let D := fun j s ↦ ∑' i, J j i s
  have huniq : UniqueDiffOn ℝ unitSegment := uniqueDiffOn_Icc zero_lt_one
  have hs (j : ℕ) (hj : j ≤ n+1) (x : ℝ) (hx : x ∈ unitSegment) :
      Summable (fun i ↦ J j i x) := by
    cases j with
    | zero => simpa only [J, iteratedDerivWithin_zero] using (hf x hx).of_abs
    | succ j => exact (hu _ ⟨Nat.succ_pos _,hj⟩ |>.summable hx).of_abs
  have hd (j : ℕ) (hj : j ≤ n) (s : ℝ) (hs' : s ∈ unitSegment) :
      HasDerivWithinAt (D j) (D (j+1) s) unitSegment s := by
    have hle : j+1 ≤ n+1 := by omega
    refine sum_derivative (hs j (by omega)) (fun i ↦
      (hc i).continuousOn_iteratedDerivWithin (by exact_mod_cast hle) huniq)
      ?_ (hu _ ⟨Nat.succ_pos _,hle⟩) hs'
    intro i x hx
    rw [iteratedDerivWithin_succ]
    exact ((hc i).differentiableOn_iteratedDerivWithin
      (by exact_mod_cast Nat.lt_succ_of_le hj) huniq x hx).hasDerivWithinAt
  have he (j : ℕ) (hj : j ≤ n) : EqOn (iteratedDerivWithin j F unitSegment) (D j) unitSegment := by
    induction j with
    | zero => simp [F,D,J]; exact fun _ _ ↦ rfl
    | succ j ih =>
      intro s hs'
      have hi := ih (by omega)
      rw [iteratedDerivWithin_succ, derivWithin_congr hi (hi hs')]
      exact (hd j (by omega) s hs').derivWithin (huniq _ hs')
  have hd' (j : ℕ) (hj : j ≤ n) : DifferentiableOn ℝ (iteratedDerivWithin j F unitSegment)
      unitSegment := fun s hs' ↦
    ((hd j hj s hs').congr (fun _ hx ↦ he j hj hx) (he j hj hs')).differentiableWithinAt
  constructor
  · change ContDiffOn ℝ (↑(n : ℕ∞) : ℕ∞ω) F unitSegment
    refine contDiffOn_of_continuousOn_differentiableOn_deriv
      (fun j hj ↦ (hd' j (by exact_mod_cast hj)).continuousOn)
      (fun j hj ↦ hd' j (by exact_mod_cast hj.le))
  · intro j hj s hs'
    have hh := (hs j (by linarith [hj.2]) s hs').hasSum
    rw [show (∑' i, J j i s) = iteratedDerivWithin j F unitSegment s from (he j hj.2 hs').symm] at hh
    exact hh

end KPZLDP
