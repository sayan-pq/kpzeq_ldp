module

public import KPZLDP.HalfLineBasis
public import KPZLDP.Approximation

/-! An L² kernel as a continuous linear map, with the conjugate transpose as adjoint. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

open scoped InnerProductSpace ComplexConjugate
namespace KernelMap

abbrev H (μ : Measure ℝ) := Lp ℂ 2 μ
variable {μ ν : Measure ℝ} {J : ℝ → ℝ → ℂ}

theorem sq_integral (f : H μ) : (∫ x, ‖f x‖^2 ∂μ) = ‖f‖^2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simpa only [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow,RCLike.ofReal_eq_complex_ofReal]
    using (L2.inner_def (𝕜 := ℂ) f f).symm

theorem sq_toLp {g : ℝ → ℂ} (hg : MemLp g 2 μ) :
    ‖hg.toLp g‖^2 = ∫ x, ‖g x‖^2 ∂μ := by
  rw [← sq_integral]
  exact integral_congr_ae (hg.coeFn_toLp.mono (fun _ h ↦ by simp only [h]))

theorem sq_integrable {α : Type} [MeasurableSpace α] {m : Measure α} {g : α → ℂ}
    (hg : MemLp g 2 m) : Integrable (fun x ↦ ‖g x‖^2) m :=
  (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg

def act (J : ℝ → ℝ → ℂ) (f : H ν) (x : ℝ) := ∫ y, J x y * f y ∂ν

theorem act_eq (x : ℝ) (hx : MemLp (J x) 2 ν) (f : H ν) :
    act J f x = ⟪hx.star.toLp (star (J x)), f⟫_ℂ := by
  rw [act,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx.star.coeFn_toLp] with y hy
  rw [RCLike.inner_apply', hy, Pi.star_apply,Complex.star_def,starRingEnd_self_apply]

variable [SFinite ν] [SFinite μ]

theorem rows (hJ : MemLp (Function.uncurry J) 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (J x) 2 ν := by
  filter_upwards [hJ.aestronglyMeasurable.prodMk_left,(sq_integrable hJ).prod_right_ae] with x hm hi
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hi

def rowMass (ν : Measure ℝ) (J : ℝ → ℝ → ℂ) (x : ℝ) := ∫ y, ‖J x y‖^2 ∂ν

omit [SFinite μ] in
theorem rowMass_int (hJ : MemLp (Function.uncurry J) 2 (μ.prod ν)) :
    Integrable (rowMass ν J) μ := (sq_integrable hJ).integral_prod_left

omit [SFinite ν] in
theorem act_bound {x : ℝ} (hx : MemLp (J x) 2 ν) (f : H ν) :
    ‖act J f x‖^2 ≤ rowMass ν J x * ‖f‖^2 := by
  rw [act_eq x hx]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans_eq
  rw [mul_pow,sq_toLp]
  simp [rowMass]

theorem act_mem (hJ : MemLp (Function.uncurry J) 2 (μ.prod ν)) (f : H ν) :
    MemLp (act J f) 2 μ := by
  have hm : AEStronglyMeasurable (act J f) μ :=
    (hJ.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable.comp_snd).integral_prod_right'
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine ((rowMass_int hJ).mul_const (‖f‖^2)).mono' (hm.norm.pow 2) ?_
  filter_upwards [rows hJ] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact act_bound hx f

def actionLinear (hJ : MemLp (Function.uncurry J) 2 (μ.prod ν)) : H ν →ₗ[ℂ] H μ where
  toFun f := (act_mem hJ f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [rows hJ, (act_mem hJ (f+g)).coeFn_toLp,
      Lp.coeFn_add ((act_mem hJ f).toLp _) ((act_mem hJ g).toLp _),
      (act_mem hJ f).coeFn_toLp, (act_mem hJ g).coeFn_toLp] with x hx hfg hh hf hg
    rw [hfg,hh,Pi.add_apply,hf,hg,act_eq x hx,act_eq x hx,act_eq x hx,inner_add_right]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [rows hJ,(act_mem hJ (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((act_mem hJ f).toLp _),(act_mem hJ f).coeFn_toLp] with x hx hcf hh hf
    simp only [RingHom.id_apply,hcf,hh,Pi.smul_apply,hf,act_eq x hx,inner_smul_right,smul_eq_mul]

def action (hJ : MemLp (Function.uncurry J) 2 (μ.prod ν)) : H ν →L[ℂ] H μ :=
  (actionLinear hJ).mkContinuous (√(∫ x, rowMass ν J x ∂μ)) (by
    intro f
    change ‖(act_mem hJ f).toLp _‖ ≤ _
    have hn : 0 ≤ ∫ x, rowMass ν J x ∂μ :=
      integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),sq_toLp,mul_pow,sq_sqrt hn,
      ← integral_mul_const]
    exact integral_mono_ae (sq_integrable (act_mem hJ f)) ((rowMass_int hJ).mul_const _)
      ((rows hJ).mono fun _ hx ↦ act_bound hx f))

theorem action_ae (hJ : MemLp (Function.uncurry J) 2 (μ.prod ν)) (f : H ν) :
    ⇑(action hJ f) =ᵐ[μ] act J f := (act_mem hJ f).coeFn_toLp

def dual (J : ℝ → ℝ → ℂ) (y x : ℝ) := star (J x y)

theorem dual_mem (hJ : MemLp (Function.uncurry J) 2 (μ.prod ν)) :
    MemLp (Function.uncurry (dual J)) 2 (ν.prod μ) :=
  (hJ.comp_measurePreserving Measure.measurePreserving_swap).star

omit [SFinite ν] [SFinite μ] in
theorem triple {f g : ℝ → ℂ} (hJ : MemLp (Function.uncurry J) 2 (μ.prod ν))
    (hg : MemLp g 2 μ) (hf : MemLp f 2 ν) :
    Integrable (fun p ↦ g p.1 * (J p.1 p.2 * f p.2)) (μ.prod ν) := by
  have hm : AEStronglyMeasurable (fun p ↦ g p.1 * f p.2) (μ.prod ν) :=
    hg.aestronglyMeasurable.comp_fst.mul hf.aestronglyMeasurable.comp_snd
  have hi : MemLp (fun p ↦ g p.1 * f p.2) 2 (μ.prod ν) := by
    rw [memLp_two_iff_integrable_sq_norm hm]
    simp only [norm_mul,mul_pow]
    exact (sq_integrable hg).mul_prod (sq_integrable hf)
  exact (hJ.integrable_mul hi).congr (Eventually.of_forall fun p ↦ by
    simp only [Pi.mul_apply,Function.uncurry]; ring)

theorem adjoint (hJ : MemLp (Function.uncurry J) 2 (μ.prod ν)) :
    (action hJ).adjoint = action (dual_mem hJ) := by
  ext1 g
  apply ext_inner_left ℂ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_right,L2.inner_def,L2.inner_def]
  let D := fun x y ↦ conj (J x y * f y) * g x
  have hD : Integrable (Function.uncurry D) (μ.prod ν) := by
    apply (triple (J := fun x y ↦ star (J x y)) hJ.star (Lp.memLp g)
      (Lp.memLp f).star).congr
    refine Eventually.of_forall fun p ↦ ?_
    simp only [D,Function.uncurry,Pi.star_apply,Complex.star_def,map_mul]
    ring
  refine Eq.trans (b := ∫ x, ∫ y, D x y ∂ν ∂μ) ?_
    ((integral_integral_swap hD).trans ?_)
  · apply integral_congr_ae
    filter_upwards [action_ae hJ f] with x hx
    simp only [RCLike.inner_apply',hx,act,D,integral_mul_const,integral_conj]
  · apply integral_congr_ae
    filter_upwards [action_ae (dual_mem hJ) g] with y hy
    simp only [RCLike.inner_apply',hy,act,D,dual,Complex.star_def,map_mul]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)

theorem represents_gram (hJ : MemLp (Function.uncurry J) 2 (volume.prod halfLine)) :
    Represents (gramKernel J) ((action hJ).adjoint.comp (action hJ)) := by
  intro f
  rw [adjoint hJ]
  filter_upwards [rows (dual_mem hJ),action_ae (dual_mem hJ) (action hJ f)] with x hx he
  let D := fun r y ↦ star (J r x) * (J r y * f y)
  have hD : Integrable (Function.uncurry D) (volume.prod halfLine) :=
    triple hJ hx (Lp.memLp f)
  have hg : (fun y ↦ gramKernel J x y * f y) = fun y ↦ ∫ r, D r y := by
    funext y
    simp only [gramKernel,D,← mul_assoc,integral_mul_const]
  rw [hg]
  refine ⟨hD.integral_prod_right,he.trans ?_⟩
  rw [← integral_integral_swap hD]
  apply integral_congr_ae
  filter_upwards [action_ae hJ f] with r hr
  simp only [dual,D,hr,act,integral_const_mul]

end KernelMap
end KPZLDP
