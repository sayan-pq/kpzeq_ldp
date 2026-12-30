module

public import KPZLDP.Operators
public import HalfSpaceKPZ.Polymer.AiryDifferentialEquation
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! The Airy primitive, Gaussian cutoff, rescaled kernel and derivatives of its weight. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

open HalfSpaceKPZ.Polymer

theorem airyPrimitive_checked : airyPrimitive := by
  intro y
  constructor
  · rw [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    have hi := (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) y).const_mul
      (airyBoundConstant^2)
    refine hi.mono' (continuous_airyAi.pow 2).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x ↦ by
      rw [norm_pow]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_airyAi_le x) 2).trans_eq ?_
      rw [mul_pow, ← exp_natCast_mul]
      push_cast
      ring_nf
  · rw [← airyKernel_diag_eq_deriv, Φ, integral_Ici_eq_integral_Ioi, airyKernel,
      ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_left_eq_self _ y]
    apply integral_congr_ae
    exact Eventually.of_forall fun x ↦ by simp [Set.indicator, pow_two]

theorem gaussianCutoff_checked : gaussianCutoff := by
  refine ⟨6*π, by positivity, ?_⟩
  intro q t b hq ht hb
  let a := q*t/6
  let g := fun x : ℝ ↦ exp (-a * x^2)
  let f := fun x : ℝ ↦ exp (t*phase q b - q*t/6*(b-x)^2)
  have ha : 0 < a := by unfold a; positivity
  have he : f = fun x ↦ g (b-x) * exp (t*phase q b) := by
    funext x; dsimp only [f,g,a]; rw [← exp_add]; congr 1; ring
  have hi : Integrable f := by
    rw [he]
    exact ((integrable_comp_sub_left g b).mpr (integrable_exp_neg_mul_sq ha)).mul_const _
  have hn (x) : 0 ≤ f x := (exp_pos _).le
  refine ⟨?_, setIntegral_mono_set hi.integrableOn (Eventually.of_forall hn)
    (Eventually.of_forall fun _ h ↦ h.2), ?_⟩
  · have hc : Continuous (fun x ↦ exp (t*phase q x)) := by unfold phase; fun_prop
    apply setIntegral_mono_on hc.integrableOn_Icc hi.integrableOn measurableSet_Icc
    intro x hx
    rw [exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (phaseGap_checked q b x hx.1 hx.2 hb.2) ht.le]
  · refine (setIntegral_le_integral hi (Eventually.of_forall hn)).trans_eq ?_
    rw [he, integral_mul_const, integral_sub_left_eq_self g volume b, show
      (∫ x, g x) = √(π / a) from integral_gaussian a, show π/a = 6*π/(q*t) by unfold a; ring]

theorem vJet_step {s t r : ℝ} (hs : 0 < s + exp (-r*t)) (n : ℕ) :
    HasDerivAt (fun u ↦ vJet n u t r) (vJet (n+1) s t r) s := by
  let b := exp (-r*t)
  have h := (hasDerivAt_id' s).add_const b
  cases n with
  | zero =>
    have hd := (hasDerivAt_id' s).div h hs.ne'
    simpa [vJet, v, Pi.div_def, b] using hd
  | succ n =>
    let c := (-1 : ℝ)^n * (n+1).factorial * b
    have hd := (hasDerivAt_const s c).div (h.pow (n+2)) (pow_ne_zero _ hs.ne')
    simp only [vJet, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    convert hd using 1
    dsimp only [c, b]
    rw [Nat.factorial_succ (n+1), pow_succ (-1 : ℝ) n]
    push_cast
    simp only [Pi.pow_apply, pow_succ (s+exp (-r*t))]
    field_simp
    ring

private theorem v_derivatives {s t r : ℝ} (n : ℕ) (hs : 0 < s + exp (-r*t)) :
    iteratedDeriv n (fun u ↦ v u t r) s = vJet n s t r := by
  induction n generalizing s with
  | zero => simp [vJet]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    refine ((vJet_step hs n).congr_of_eventuallyEq ?_).deriv
    filter_upwards [Ioi_mem_nhds (show -exp (-r*t) < s by linarith)] with x hx
    exact ih (by linarith [mem_Ioi.mp hx])

theorem kernelCalculus_checked : kernelCalculus := by
  intro s t hs ht
  refine ⟨?_, fun n r ↦ v_derivatives n (by positivity)⟩
  intro x y
  let F := fun z ↦ s/(s+exp (-(t^(1/3 : ℝ))*z)) * airyAi (x+z) * airyAi (y+z)
  have hsc : 0 < scale t := by unfold scale; positivity
  have hpow : t^(1/3 : ℝ) * scale t = t := by
    rw [scale, ← rpow_add ht]; norm_num
  change (∫ z, F z) = _
  calc
    _ = scale t * ∫ r, F (scale t*r) := by
      rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hsc), smul_eq_mul,
        mul_inv_cancel_left₀ hsc.ne']
    _ = _ := by
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun r ↦ by
        dsimp only [F,v]
        rw [neg_mul, ← mul_assoc, hpow, neg_mul, mul_comm t r]
        ring

end KPZLDP
