module

public import KPZLDP.Saddle
public import HalfSpaceKPZ.Polymer.AiryContour

/-! Airy asymptotics on the positive half-line from the upstream contour shift. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

open HalfSpaceKPZ.Polymer
namespace Contour

def scaled (a u : ℝ) : ℂ :=
  Complex.exp ((-(u^2 : ℝ) : ℝ) - (((u/√a)^3/3 : ℝ) : ℂ)*Complex.I)

def amplitude (a : ℝ) := (∫ u : ℝ, scaled a u).re / (2*π)

private def vertical (a v : ℝ) :=
  Complex.exp ((((a:ℂ)+(v:ℂ)*Complex.I)^3)/3-((a^2:ℝ):ℂ)*((a:ℂ)+(v:ℂ)*Complex.I))

private theorem shift {a : ℝ} (ha : 0 < a) (u : ℝ) :
    vertical a ((√a)⁻¹ • u) = (exp (-(2/3)*a^3) : ℂ) * scaled a u := by
  unfold vertical scaled
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  rw [smul_eq_mul, inv_mul_eq_div]
  set v := u/√a
  have hv : a*v^2 = u^2 := by
    rw [show v = u/√a from rfl, div_pow, sq_sqrt ha.le]
    field_simp
  have hv' : (a : ℂ)*(v:ℂ)^2 = (u:ℂ)^2 := by exact_mod_cast hv
  push_cast
  linear_combination -hv' + ((a:ℂ)*(v:ℂ)^2+(v:ℂ)^3*Complex.I/3)*Complex.I_sq

theorem representation {a : ℝ} (ha : 0 < a) :
    airyAi (a^2) = exp (-(2/3)*a^3) * amplitude a / √a := by
  have h := Measure.integral_comp_inv_smul (volume : Measure ℝ) (vertical a) (√a)
  simp only [Module.finrank_self,pow_one,abs_of_nonneg (sqrt_nonneg _),
    shift ha, integral_const_mul] at h
  have hr := congrArg Complex.re h
  simp only [Complex.re_ofReal_mul,Complex.smul_re,smul_eq_mul] at hr
  rw [airyAi_eq_real_vertical, airyVerticalIntegral_eq_of_pos one_pos ha]
  change (∫ v, vertical a v).re / (2*π) = _
  unfold amplitude
  apply (eq_div_iff (sqrt_pos.mpr ha).ne').2
  rw [mul_div_assoc', hr]
  ring

theorem amplitude_limit : Tendsto amplitude atTop (𝓝 (√π/(2*π))) := by
  let f := fun u : ℝ ↦ exp (-u^2)
  have hi : Integrable f := by
    simpa only [f, neg_mul, one_mul] using integrable_exp_neg_mul_sq one_pos
  have hg : (∫ u, f u) = √π := by
    simpa only [f, neg_mul, one_mul, div_one] using integral_gaussian 1
  have h : Tendsto (fun a ↦ ∫ u, scaled a u) atTop (𝓝 (∫ u, (f u:ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence f
      (Eventually.of_forall fun a ↦ ?_) (Eventually.of_forall fun a ↦ ?_) hi
      (Eventually.of_forall fun u ↦ ?_)
    · have hc : Continuous (scaled a) := by unfold scaled; fun_prop
      exact hc.aestronglyMeasurable
    · apply Eventually.of_forall
      intro u
      simp only [scaled, Complex.norm_exp, Complex.sub_re, Complex.ofReal_re,
        Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, sub_zero, f, le_refl]
    · have hu : Tendsto (fun a ↦ u/√a) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_sqrt_atTop
      have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp ((hu.pow 3).div_const 3)
      have hl := (tendsto_const_nhds (x := ((-u^2:ℝ):ℂ))).sub (hc.mul_const Complex.I)
      simpa [Function.comp_def,scaled,f,Complex.ofReal_exp] using
        Complex.continuous_exp.continuousAt.tendsto.comp hl
  rw [integral_complex_ofReal,hg] at h
  unfold amplitude
  simpa only [Function.comp_def,Complex.ofReal_re] using
    (Complex.continuous_re.continuousAt.tendsto.comp h).div_const (2*π)

def base (x : ℝ) := exp (-(4/3)*x^(3/2:ℝ)) / √x
def model (x : ℝ) := exp (-(4/3)*x^(3/2:ℝ)) / (x+1)
def density (x : ℝ) := base x * (2*x/(x+1)+√x/(x+1)^2)

theorem square_eq {x : ℝ} (hx : 0 < x) :
    airyAi x ^ 2 = base x * amplitude (√x) ^ 2 := by
  have he := representation (sqrt_pos.mpr hx)
  rw [sq_sqrt hx.le] at he
  rw [he,div_pow,mul_pow,sq_sqrt (sqrt_nonneg x),base,
    rpow_div_two_eq_sqrt 3 hx.le, rpow_ofNat, ← exp_natCast_mul, Nat.cast_ofNat,
    show 2 * (-(2/3)*√x^3) = -(4/3)*√x^3 by ring]
  ring

theorem density_bounds {x : ℝ} (hx : 1 ≤ x) :
    base x ≤ density x ∧ density x ≤ base x * 3 := by
  have hp : 0 < x := zero_lt_one.trans_le hx
  have h0 : 0 ≤ base x := by unfold base; positivity
  have h1 : 1 ≤ 2*x/(x+1) := (one_le_div (by positivity)).mpr (by linarith)
  have h2 : 2*x/(x+1) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h3 : √x/(x+1)^2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [sq_sqrt hp.le, sq_nonneg (√x-1)]
  unfold density
  exact ⟨le_mul_of_one_le_right h0 (h1.trans (le_add_of_nonneg_right (by positivity))),
    mul_le_mul_of_nonneg_left (by linarith only [h2,h3]) h0⟩

theorem model_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y ↦ -model y) (density x) x := by
  have h := ((((hasDerivAt_rpow_const (p := (3/2:ℝ)) (Or.inl hx.ne')).const_mul
    (-(4/3))).exp).div ((hasDerivAt_id' x).add_const 1) (by positivity)).neg
  rw [show (3/2:ℝ)-1 = 1/2 by norm_num, ← sqrt_eq_rpow] at h
  convert h using 1
  · rfl
  unfold density base
  have hs := sqrt_pos.mpr hx
  field_simp
  linear_combination -4*(x+1)*sq_sqrt hx.le

theorem model_limit : Tendsto (fun y ↦ -model y) atTop (𝓝 0) := by
  suffices h : Tendsto model atTop (𝓝 0) by simpa using h.neg
  apply squeeze_zero' _ _ (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop
    (tendsto_atTop_add_const_right _ 1 tendsto_id))
  · filter_upwards [eventually_gt_atTop 0] with y hy
    unfold model; positivity
  · filter_upwards [eventually_gt_atTop 0] with y hy
    unfold model
    exact div_le_div_of_nonneg_right (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))) (by positivity)

theorem eventual_comparison :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ x in atTop,
      a*density x ≤ airyAi x^2 ∧ airyAi x^2 ≤ b*density x := by
  let c := (√π/(2*π))^2
  have hc : 0 < c := by unfold c; positivity
  have ht : Tendsto (fun x ↦ amplitude (√x)^2) atTop (𝓝 c) :=
    (amplitude_limit.comp tendsto_sqrt_atTop).pow 2
  refine ⟨c/6, 2*c, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, ht.eventually (lt_mem_nhds
    (show c/2 < c by linarith)), ht.eventually (gt_mem_nhds
    (show c < 2*c by linarith))] with x hx hl hu
  have hp := zero_lt_one.trans_le hx
  have h0 : 0 ≤ base x := by unfold base; positivity
  obtain ⟨hd,he⟩ := density_bounds hx
  rw [square_eq hp]
  constructor
  · calc
      _ ≤ c/6*(base x*3) := by gcongr
      _ = base x*(c/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_lt hl) h0
  · rw [mul_comm (base x)]
    exact mul_le_mul (le_of_lt hu) hd h0 (by positivity)

theorem positive_tail :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ y in atTop,
      a * model y ≤ Φ y ∧ Φ y ≤ b * model y := by
  obtain ⟨a,b,ha,hb,h⟩ := eventual_comparison
  obtain ⟨R,hR⟩ := eventually_atTop.1 ((eventually_ge_atTop 1).and h)
  refine ⟨a,b,ha,hb, eventually_atTop.2 ⟨R,fun y hy ↦ ?_⟩⟩
  have hd (x : ℝ) (hx : x ∈ Ici y) : HasDerivAt (fun z ↦ -model z) (density x) x :=
    model_deriv (zero_lt_one.trans_le (hR x (hy.trans hx)).1)
  have hn (x : ℝ) (hx : x ∈ Ioi y) : 0 ≤ density x := by
    have hx' := (hR x (hy.trans (le_of_lt hx))).1
    have hp := zero_lt_one.trans_le hx'
    exact le_trans (by unfold base; positivity) (density_bounds hx').1
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd hn model_limit
  have he := integral_Ioi_of_hasDerivAt_of_nonneg' hd hn model_limit
  rw [sub_neg_eq_add, zero_add] at he
  have hf := (airyPrimitive_checked y).1.mono_set Ioi_subset_Ici_self
  unfold Φ
  rw [integral_Ici_eq_integral_Ioi, ← he, ← integral_const_mul, ← integral_const_mul]
  exact ⟨setIntegral_mono_on (hi.const_mul a) hf measurableSet_Ioi fun x hx ↦
    (hR x (hy.trans (le_of_lt hx))).2.1,
    setIntegral_mono_on hf (hi.const_mul b) measurableSet_Ioi fun x hx ↦
    (hR x (hy.trans (le_of_lt hx))).2.2⟩

theorem negative_tail :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ y in atTop,
      a * (√|y| + 1) ≤ Φ (-y) ∧ Φ (-y) ≤ b * (√|y| + 1) := by
  obtain ⟨a,b,ha,hb,h⟩ := exists_airyKernel_negative_diagonal_bounds
  refine ⟨a/2,b,by positivity,hb,?_⟩
  filter_upwards [eventually_ge_atTop 1] with y hy
  rw [Phi_diagonal,abs_of_nonneg (zero_le_one.trans hy)]
  have hs : 1 ≤ √y := by simpa using sqrt_le_sqrt hy
  exact ⟨le_trans (by nlinarith) (h y hy).1, (h y hy).2.trans (by linarith)⟩

theorem Phi_pos (x : ℝ) : 0 < Φ x := by
  obtain ⟨a,_,ha,_,h⟩ := positive_tail
  obtain ⟨y,hy,hy₀,hxy⟩ := (h.and ((eventually_gt_atTop 0).and (eventually_ge_atTop x))).exists
  exact lt_of_lt_of_le (mul_pos ha (by unfold model; positivity)) (hy.1.trans (Phi_antitone hxy))

theorem extend_comparison (f g : ℝ → ℝ)
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hf' : ∀ y, 0 ≤ y → 0 < f y) (hg' : ∀ y, 0 ≤ y → 0 < g y)
    (h : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ y in atTop, a*g y ≤ f y ∧ f y ≤ b*g y) :
    ∃ C, 0 < C ∧ ∀ y, 0 ≤ y → comparable C (f y) (g y) := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  obtain ⟨R,hR⟩ := eventually_atTop.1 ((eventually_ge_atTop 0).and h)
  have hne := nonempty_Icc.mpr (hR R le_rfl).1
  have hfg := (hf.div hg (fun y hy ↦ (hg' y hy).ne')).mono
    (show Icc 0 R ⊆ Ici 0 from Icc_subset_Ici_self)
  obtain ⟨l,hl,hl'⟩ := isCompact_Icc.exists_isMinOn hne hfg
  obtain ⟨u,hu,hu'⟩ := isCompact_Icc.exists_isMaxOn hne hfg
  let m := min a (f l / g l)
  have hm : 0 < m := lt_min ha (div_pos (hf' l hl.1) (hg' l hl.1))
  let C := max m⁻¹ (max b (f u / g u))
  have hC : 0 < C := lt_of_lt_of_le (inv_pos.mpr hm) (le_max_left _ _)
  refine ⟨C,hC,fun y hy ↦ ?_⟩
  have hratio : m ≤ f y / g y ∧ f y / g y ≤ C := by
    rcases le_total R y with hyR|hyR
    · have hh := (hR _ hyR).2
      exact ⟨(min_le_left _ _).trans ((le_div_iff₀ (hg' y hy)).mpr hh.1),
        ((div_le_iff₀ (hg' y hy)).mpr hh.2).trans
          ((le_max_left _ _).trans (le_max_right _ _))⟩
    · exact ⟨(min_le_right _ _).trans (hl' (show y ∈ Icc 0 R from ⟨hy,hyR⟩)),
        le_trans (hu' (show y ∈ Icc 0 R from ⟨hy,hyR⟩))
          ((le_max_right _ _).trans (le_max_right _ _))⟩
  have hcm := inv_anti₀ (inv_pos.mpr hm) (show m⁻¹ ≤ C from le_max_left _ _)
  rw [inv_inv] at hcm
  exact ⟨by rw [div_eq_inv_mul]; exact (le_div_iff₀ (hg' y hy)).mp (hcm.trans hratio.1),
    (div_le_iff₀ (hg' y hy)).mp hratio.2⟩

end Contour
open Contour

theorem airyBounds_checked : airyBounds := by
  have hc : ContinuousOn model (Ici 0) := by
    unfold model
    exact (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr
      (by norm_num : (0:ℝ) ≤ 3/2))).rexp.continuousOn.div
        (continuous_id.add continuous_const).continuousOn (fun x hx ↦
          (show 0 < x + 1 from by linarith [mem_Ici.mp hx]).ne')
  have hp (y : ℝ) (hy : 0 ≤ y) : 0 < model y := by unfold model; positivity
  obtain ⟨A,hA,ha⟩ := extend_comparison Φ model continuous_Phi.continuousOn hc
    (fun y _ ↦ Phi_pos y) hp positive_tail
  obtain ⟨B,hB,hb⟩ := extend_comparison (fun y ↦ Φ (-y)) (fun y ↦ √|y|+1)
    (continuous_Phi.comp continuous_neg).continuousOn (by fun_prop)
    (fun y _ ↦ Phi_pos _) (fun _ _ ↦ by positivity) negative_tail
  exact ⟨max A B,lt_of_lt_of_le hA (le_max_left _ _),fun y hy ↦
    ⟨(hb y hy).enlarge hB (le_max_right _ _) (by positivity),
    (ha y hy).enlarge hA (le_max_left _ _) (hp y hy).le⟩⟩

theorem saddleEstimates_checked : saddleEstimates := saddleEstimates_of_bounds airyBounds_checked
theorem truncatedSaddle_checked : truncatedSaddle := truncatedSaddle_of_bounds airyBounds_checked
theorem lemma2_2_checked : lemma2_2 := lemma2_2_of_regions saddleEstimates_checked
theorem lemma2_3_checked : lemma2_3 :=
  lemma2_3_of_cutoffs lemma2_2_checked saddleEstimates_checked truncatedSaddle_checked

theorem leadingIntegral_of_formulas (h : traceFormulas) : leadingIntegral :=
  leadingIntegral_of_trace h lemma2_2_checked

theorem leadingTail_of_integral (h : leadingIntegral) : leadingTail :=
  leadingTail_of_estimates h lemma2_2_checked lemma2_3_checked

theorem proposition3_2_of_integral_tail (hi : leadingIntegral) (he : leadingTail) :
    proposition3_2 := proposition3_2_of_estimates hi lemma2_2_checked he

theorem traceSplit_of_trace (h : traceFormulas) : traceSplit :=
  traceSplit_of_estimates h airyBounds_checked lemma2_3_checked

theorem lemma4_1_of_trace (hs : traceSplit) (h : traceFormulas) : lemma4_1 :=
  lemma4_1_of_estimates hs lemma2_3_checked h airyBounds_checked

theorem main_of_fredholm_and_traces (hf : fredholmInput) (ht : traceFormulas)
    (hw : wedgeExpansion) (hj : lemma4_4) (hs : spectralExpansion) : theorem1_2 :=
  main_of_operator_inputs hf airyBounds_checked ht hw hj hs

end KPZLDP
