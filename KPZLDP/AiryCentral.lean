module

public import KPZLDP.AiryOuter

/-! The central saddle window. Constants are uniform for t ≥ t₀ and q ≥ q₀. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

variable {t₀ q₀ q t ρ D : ℝ}

theorem saddle_density_bounds (ht₀ : 0 < t₀) (hq₀ : 0 < q₀) (ht : t₀ ≤ t) (hq : q₀ ≤ q)
    (hD : 8 + 2/(scale t₀*q₀^2) ≤ D) {x : ℝ} (hx : x ∈ Icc (-(q₀/4)) (q₀/4)) :
    exp (-D*q*t*x^2)/(D*scale t*q) ≤ saddleDensity q t x ∧
    saddleDensity q t x ≤ D/(scale t*q)*exp (-(1/D)*q*t*x^2) := by
  have ht' := ht₀.trans_le ht
  have hq' := hq₀.trans_le hq
  have hs₀ := scale_pos ht₀
  have hs := scale_pos ht'
  have hD₁ : 8 ≤ D := (le_add_of_nonneg_right (by positivity)).trans hD
  have hd : 0 < D := by linarith
  let y := x+q/2
  have hy : q/4 ≤ y := by dsimp [y]; linarith [hx.1]
  have hy' : y ≤ q := by dsimp [y]; linarith [hx.2]
  have hy₀ : 0 < y := by linarith
  have hbase : 1+scale t*y^2 ≤ D*scale t*q*(2*y) := by
    have hsc : scale t₀ ≤ scale t := rpow_le_rpow ht₀.le ht (by norm_num)
    have hprod : scale t₀*q₀^2 ≤ scale t*q^2 := by gcongr
    have h₂ := (div_le_iff₀ (by positivity : 0 < scale t₀*q₀^2)).mp
      (show 2/(scale t₀*q₀^2) ≤ D-8 by linarith)
    have h₃ := mul_le_mul_of_nonneg_left hprod (by linarith : 0 ≤ D-8)
    have h₄ := mul_le_mul_of_nonneg_left hy (show 0 ≤ D*scale t*q by positivity)
    have h₅ : scale t*y^2 ≤ scale t*q^2 := by gcongr
    linarith only [h₂,h₃,h₄,h₅,show 0 ≤ scale t*q^2 by positivity]
  have hupper : 2*y * (scale t*q) ≤ D*(1+scale t*y^2) := by
    have hh := mul_le_mul_of_nonneg_left hy (show 0 ≤ 8*y*scale t by positivity)
    have hh' := mul_le_mul_of_nonneg_right hD₁ (show 0 ≤ scale t*y^2 by positivity)
    linarith only [hh,hh',hd]
  have hlow : 4/3*x + q ≤ D*q := by linarith [hx.2,mul_le_mul_of_nonneg_right hD₁ hq'.le]
  have hhigh : (1/D)*q ≤ 4/3*x + q := by
    have hu : 1/D ≤ 1/2 := (div_le_iff₀ hd).mpr (by linarith)
    linarith [hx.1,mul_le_mul_of_nonneg_right hu hq'.le]
  change _ ≤ 2*y*exp _/(1+scale t*y^2) ∧ 2*y*exp _/(1+scale t*y^2) ≤ _
  rw [← div_mul_eq_mul_div]
  constructor
  · rw [div_eq_inv_mul]
    apply mul_le_mul _ (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity)
    · rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm (2*y)]
      exact hbase
    · linarith only [mul_le_mul_of_nonneg_right hlow (show 0 ≤ t*x^2 by positivity)]
  · exact mul_le_mul ((div_le_div_iff₀ (by positivity) (by positivity)).mpr hupper)
      (exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hhigh (show 0 ≤ t*x^2 by positivity)])) (exp_pos _).le (by positivity)

private theorem gaussian_local {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (hd' : d ≤ 1)
    (hρ : d ≤ ρ*√a) (hD : 0 < D) :
    exp (-D)*d / √a ≤ ∫ x in Icc (-ρ) ρ, exp (-D*a*x^2) := by
  let b := d/√a
  have hs := sqrt_pos.mpr ha
  have hb : 0 < b := by dsimp [b]; positivity
  have hb' : b ≤ ρ := (div_le_iff₀ hs).mpr hρ
  have hi : Integrable (fun x ↦ exp (-D*a*x^2)) := by
    rw [neg_mul]
    exact integrable_exp_neg_mul_sq (mul_pos hD ha)
  calc
    _ = ∫ _x in Icc 0 b, exp (-D) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hb.le, sub_zero]
      unfold b; ring
    _ ≤ ∫ x in Icc 0 b, exp (-D*a*x^2) := by
      apply setIntegral_mono_on (integrableOn_const (by simp)) hi.integrableOn measurableSet_Icc
      intro x hx
      have h : x*√a ≤ 1 := ((le_div_iff₀ hs).mp hx.2).trans hd'
      have h₁ := pow_le_pow_left₀ (mul_nonneg hx.1 hs.le) h 2
      rw [mul_pow,sq_sqrt ha.le,one_pow] at h₁
      exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left h₁ hD.le])
    _ ≤ _ := setIntegral_mono_set (s := Icc 0 b) (t := Icc (-ρ) ρ) hi.integrableOn (Eventually.of_forall fun _ ↦ (exp_pos _).le)
      (Eventually.of_forall fun _ hx ↦ ⟨by linarith [hx.1],hx.2.trans hb'⟩)

theorem saddle_change (hρ : 0 < ρ) (hr : ρ ≤ q/2) :
    nearSaddle q t ρ = ∫ x in Icc (-ρ) ρ, 2*(x+q/2) * airyWeight q t ((x+q/2)^2) := by
  let f := fun x : ℝ ↦ (x+q/2)^2
  have hm : MonotoneOn f (Icc (-ρ) ρ) := by
    intro x hx y hy hxy
    exact pow_le_pow_left₀ (by linarith [hx.1] : 0 ≤ x+q/2) (by linarith) 2
  have hd (x : ℝ) (_ : x ∈ Icc (-ρ) ρ) :
      HasDerivWithinAt f (2*(x+q/2)) (Icc (-ρ) ρ) x := by
    simpa [f, Pi.pow_def] using (((hasDerivAt_id' x).add_const (q/2)).pow 2).hasDerivWithinAt
      (s := Icc (-ρ) ρ)
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Icc hd hm (airyWeight q t)
  have he : f '' Icc (-ρ) ρ = saddleWindow q ρ := by
    rw [ContinuousOn.image_Icc_of_monotoneOn (by linarith : -ρ ≤ ρ) (by unfold f; fun_prop) hm]
    dsimp only [f,saddleWindow]
    rw [neg_add_eq_sub,add_comm ρ]
  rw [he] at h
  exact h

private theorem scale_identity (hq : 0 < q) (ht : 0 < t) :
    airyScale q t = exp (q^3*t/12)/(scale t*q*√(q*t)) := by
  have h₁ : t^(-7/6 : ℝ) = (t^(2/3 : ℝ)*t^(1/2 : ℝ))⁻¹ := by
    rw [← rpow_add ht,← rpow_neg ht.le]; norm_num
  have h₂ : q^(-3/2 : ℝ) = (q*q^(1/2 : ℝ))⁻¹ := by
    rw [mul_comm q, ← rpow_add_one hq.ne' (1/2)]
    rw [← rpow_neg hq.le]; norm_num
  rw [airyScale, h₁,h₂,scale, sqrt_mul hq.le, sqrt_eq_rpow,sqrt_eq_rpow]
  ring

private theorem saddle_comparison {A : ℝ} {x : ℝ} (hx : 0 ≤ x+q/2)
    (h : ∀ r : ℝ, 0 ≤ r → comparable A (airyWeight q t r)
      (exp (t*phase q (√r))/(1+scale t*r))) :
    comparable A (2*(x+q/2)*airyWeight q t ((x+q/2)^2))
      (exp (q^3*t/12)*saddleDensity q t x) := by
  have hi := h _ (sq_nonneg (x+q/2))
  rw [sqrt_sq hx] at hi
  have he : exp (q^3*t/12)*saddleDensity q t x =
      2*(x+q/2)*(exp (t*phase q (x+q/2))/(1+scale t*(x+q/2)^2)) := by
    rw [saddleDensity,show t*phase q (x+q/2) =
      q^3*t/12 + -t*x^2*(4/3*x+q) by unfold phase; ring,exp_add]; ring
  rw [he,comparable,mul_div_assoc,mul_left_comm A]
  exact ⟨mul_le_mul_of_nonneg_left hi.1 (by positivity),mul_le_mul_of_nonneg_left hi.2 (by positivity)⟩

theorem central_region {A d : ℝ} (ht₀ : 0 < t₀) (hq₀ : 0 < q₀) (ht : t₀ ≤ t) (hq : q₀ ≤ q)
    (hA : 0 < A) (hD : 8 + 2/(scale t₀*q₀^2) ≤ D)
    (hd : 0 < d) (hd' : d ≤ 1) (hρ : d ≤ q₀/4*√(q₀*t₀))
    (h : ∀ r : ℝ, 0 ≤ r → comparable A (airyWeight q t r)
      (exp (t*phase q (√r))/(1+scale t*r))) :
    airyScale q t / (A*D/(exp (-D)*d)) ≤ nearSaddle q t (q₀/4) ∧
    nearSaddle q t (q₀/4) ≤ (A*D*√(π*D))*airyScale q t := by
  let ρ := q₀/4
  let S := Icc (-ρ) ρ
  let F := fun x : ℝ ↦ 2*(x+q/2)*airyWeight q t ((x+q/2)^2)
  let E := exp (q^3*t/12)
  let a := q*t
  have ht' := ht₀.trans_le ht
  have hq' := hq₀.trans_le hq
  have hsc₀ := scale_pos ht₀
  have hsc := scale_pos ht'
  have hD' : 0 < D := lt_of_lt_of_le (by positivity) hD
  have ha : 0 < a := mul_pos hq' ht'
  have he : 0 < E := exp_pos _
  have hr : 0 < ρ := by unfold ρ; positivity
  have hρ' : d ≤ ρ*√a := hρ.trans (by unfold a ρ; gcongr)
  have hi : IntegrableOn F S := by
    have hc := continuous_airyWeight q t
    exact (show Continuous F by unfold F; fun_prop).integrableOn_Icc
  have hb (x) (hx : x ∈ S) := saddle_density_bounds ht₀ hq₀ ht hq hD hx
  have hc (x) (hx : x ∈ S) := saddle_comparison (q := q) (x := x)
    (by dsimp [S,ρ] at hx; linarith [hx.1]) h
  rw [saddle_change hr (by unfold ρ; linarith), scale_identity hq' ht']
  constructor
  · let c := E/(A*D*scale t*q)
    have hcp : 0 < c := by dsimp [c]; positivity
    have hg : IntegrableOn (fun x ↦ exp (-D*a*x^2)) S :=
      (show Continuous (fun x : ℝ ↦ exp (-D*a*x^2)) by fun_prop).integrableOn_Icc
    have hlow := mul_le_mul_of_nonneg_left (gaussian_local ha hd hd' hρ' hD') hcp.le
    refine le_trans (le_trans ?_ hlow) ?_
    · dsimp only [c,E,a]; field_simp; exact le_rfl
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hg.const_mul c) hi measurableSet_Icc ?_
    intro x hx
    refine le_trans ?_ (hc x hx).1
    calc
      _ = E*(exp (-D*q*t*x^2)/(D*scale t*q))/A := by
        dsimp only [c,a]; rw [← mul_assoc (-D)]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hb x hx).1 he.le) hA.le
  · let c := A * E * (D/(scale t*q))
    let b := 1/D*a
    have hcp : 0 < c := by dsimp [c]; positivity
    have hbp : 0 < b := by dsimp [b]; positivity
    have hg := integrable_exp_neg_mul_sq hbp
    have hu : (∫ x in S, F x) ≤ ∫ x in S, c * exp (-b*x^2) := by
      apply setIntegral_mono_on hi (hg.const_mul c).integrableOn measurableSet_Icc
      intro x hx
      refine (hc x hx).2.trans ?_
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb x hx).2 he.le)
        hA.le).trans_eq ?_
      dsimp only [c,E,b,a]
      rw [show -(1/D*(q*t)) = -(1/D)*q*t by ring]; ring
    rw [integral_const_mul] at hu
    refine hu.trans ((mul_le_mul_of_nonneg_left (setIntegral_le_integral hg
      (Eventually.of_forall fun _ ↦ (exp_pos _).le)) hcp.le).trans_eq ?_)
    have hb' : π / b = π * D / a := by unfold b; field_simp
    rw [integral_gaussian, hb', sqrt_div (by positivity)]
    dsimp only [c,a,E]
    ring

end KPZLDP
