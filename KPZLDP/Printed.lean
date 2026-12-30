module

public import KPZLDP.Saddle

/-! Strict counterexamples to (2.23) and (4.5). Neither display is used in the main proof. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

open HalfSpaceKPZ.Polymer

private theorem strict_near_zero {f g : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    (hs : Ioo (0 : ℝ) 1 ⊆ S) (hf : Continuous f) (hg : Continuous g)
    (hi : IntegrableOn f S) (hj : IntegrableOn g S)
    (hle : ∀ x ∈ S, f x ≤ g x) (h₀ : f 0 < g 0) :
    (∫ x in S, f x) < (∫ x in S, g x) := by
  have hn : 0 ≤ᵐ[volume.restrict S] (fun x ↦ g x - f x) :=
    (ae_restrict_mem hS).mono fun x hx ↦ sub_nonneg.mpr (hle x hx)
  rw [← sub_pos, ← integral_sub hj hi, integral_pos_iff_support_of_nonneg_ae hn (hj.sub hi),
    Measure.restrict_apply' hS]
  obtain ⟨l,u,hlu,hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (isOpen_lt hf hg |>.mem_nhds h₀)
  have hb : 0 < min 1 u := lt_min one_pos hlu.2
  refine lt_of_lt_of_le (show 0 < volume (Ioo 0 (min 1 u)) by
    rw [Real.volume_Ioo,sub_zero]; exact ENNReal.ofReal_pos.mpr hb) (measure_mono ?_)
  intro x hx
  have h := lt_min_iff.mp hx.2
  have he : f x < g x := hu ⟨hlu.1.trans hx.1,h.2⟩
  exact ⟨(sub_pos.mpr he).ne', hs ⟨hx.1,h.1⟩⟩

theorem eq2_23_refuted : ¬ eq2_23Printed := by
  intro h
  have h' := (h 4 1 1 (by norm_num) one_pos (by constructor <;> norm_num)).1
  let f := fun x : ℝ ↦ exp (1*phase 4 1-4^2*1/4*(1-x))
  let g := fun x : ℝ ↦ exp (1*phase 4 x)
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g phase; fun_prop
  refine h'.not_gt (strict_near_zero measurableSet_Icc Ioo_subset_Icc_self hf hg
    hf.integrableOn_Icc hg.integrableOn_Icc ?_ ?_)
  · intro x hx
    dsimp only [f,g,phase]
    exact exp_le_exp.mpr (by linarith only [pow_nonneg (sub_nonneg.mpr hx.2) 3])
  · dsimp only [f,g,phase]
    exact exp_lt_exp.mpr (by norm_num)

theorem eq4_5_refuted : ¬ eq4_5Printed := by
  intro h
  have h' := h 1 0 one_pos le_rfl
  simp only [tracePart,scale,one_rpow,one_mul,mul_zero,zero_sub,integral_Ici_eq_integral_Ioi] at h'
  let f := fun x : ℝ ↦ Φ x/(1+exp (-x))
  have hf : Continuous f :=
    continuous_Phi.div (by fun_prop) (fun _ ↦ by positivity)
  have hi : IntegrableOn Φ (Ioi 0) := by
    rw [show Φ = fun r ↦ airyKernel r r from funext Phi_diagonal]
    exact integrableOn_airyKernel_diagonal 0
  have hle (x) : f x ≤ Φ x :=
    div_le_self (Phi_nonneg _) (le_add_of_nonneg_right (exp_pos _).le)
  have hj : IntegrableOn f (Ioi 0) := by
    refine hi.mono' hf.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ f x from div_nonneg (Phi_nonneg _) (by positivity))]
    exact hle x
  have h₀ : 0 < Φ 0 := (Phi_diagonal 0).symm ▸ airyKernel_zero_pos
  exact (strict_near_zero measurableSet_Ioi Ioo_subset_Ioi_self hf continuous_Phi hj hi
    (fun x _ ↦ hle x) (by dsimp only [f]; rw [neg_zero,exp_zero]; linarith)).ne h'

end KPZLDP
