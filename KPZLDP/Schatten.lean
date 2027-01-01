module

public import KPZLDP.Taylor
public import KPZLDP.CorrectionStatements

/-! Apply Lemma 2.1 to the remainder, then pass from Schatten 1 to every u ≥ 1. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

open HalfSpaceKPZ.Polymer
open scoped ENNReal

theorem Represents.congr_ae {k l : ℝ → ℝ → ℂ} {T : Op} (h : Represents k T)
    (he : ∀ᵐ x ∂halfLine, k x =ᵐ[halfLine] l x) : Represents l T := by
  intro f
  filter_upwards [h f,he] with x hx hx'
  have hg : (fun y ↦ k x y * f y) =ᵐ[halfLine] (fun y ↦ l x y * f y) :=
    hx'.mono (fun _ hy ↦ congrArg (· * _) hy)
  exact ⟨hx.1.congr hg,hx.2.trans (integral_congr_ae hg)⟩

namespace Taylor
variable {s z t : ℝ}

def row (n : ℕ) (s t x y r : ℝ) :=
  airyAi (x+scale t*r) * airyAi (y+scale t*r) * vJet n s t r

theorem row_integrable (hs : 0 ≤ s) (ht : 0 < t) (n : ℕ) :
    ∀ᵐ x ∂halfLine, ∀ᵐ y ∂halfLine, Integrable (row n s t x y) := by
  have h := (weightedSquare_integrable (t := t)
    (continuous_vJet hs n t).measurable (jetRow_integrable hs ht n)).prod_left_ae
  filter_upwards [h] with x hx
  filter_upwards [h] with y hy
  have hc : Continuous (row n s t x y) :=
    ((continuous_airyAi.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
      (continuous_airyAi.comp (continuous_const.add (continuous_const.mul continuous_id)))).mul
      (continuous_vJet hs n t)
  refine (hx.abs.add hy.abs).mono' hc.aestronglyMeasurable ?_
  refine Eventually.of_forall fun r ↦ ?_
  simp only [Real.norm_eq_abs,row,Function.uncurry,weightedSquare,abs_mul,abs_pow,Pi.add_apply]
  rw [← mul_add, mul_comm _ |vJet n s t r|]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  nlinarith [sq_nonneg (|airyAi (x+scale t*r)| - |airyAi (y+scale t*r)|),
    sq_nonneg |airyAi (x+scale t*r)|,sq_nonneg |airyAi (y+scale t*r)|]

theorem diff_represents (h : kernelOperators) (hs : 0 ≤ s) (hz : 0 ≤ z)
    (ht : 0 < t) (n : ℕ) :
    Represents (fun x y ↦ weightedKernel (err n s z t) t x y) (diffError n s z t) := by
  have hf := (((h n z t hz ht).1.sub (h n s t hs ht).1).smul
    (↑((z-s)⁻¹:ℝ):ℂ)).sub (h (n+1) s t hs ht).1
  have hsml (a : ℝ) (T : Op) : (a:ℂ) • T = a • T := by
    ext1 f
    rw [smul_apply,smul_apply,Complex.coe_smul]
    rfl
  rw [hsml] at hf
  refine hf.congr_ae ?_
  filter_upwards [row_integrable hz ht n,row_integrable hs ht n,row_integrable hs ht (n+1)]
    with x hx hx' hx''
  filter_upwards [hx,hx',hx''] with y hy hy' hy''
  simp only [kernelJet_eq_weighted hz ht,kernelJet_eq_weighted hs ht,← Complex.ofReal_sub,
    ← Complex.ofReal_mul]
  congr 1
  change (z-s)⁻¹ * (scale t * (∫ r, row n z t x y r) - scale t * (∫ r, row n s t x y r)) -
    scale t * (∫ r, row (n+1) s t x y r) = _
  have hsub : Integrable (fun r ↦ row n z t x y r - row n s t x y r) := hy.sub hy'
  rw [← mul_sub,mul_left_comm,← mul_sub, ← integral_sub hy hy',← integral_const_mul,
    ← integral_sub (hsub.const_mul _) hy'', weightedKernel]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun r ↦ ?_
  simp only [row,err]
  ring

theorem diff_mass (h : kernelOperators) (hg : lemma2_1) (hs : 0 ≤ s) (hz : 0 ≤ z)
    (hne : s ≠ z) (ht : 0 < t) (n : ℕ) :
    schatten 1 (diffError n s z t) = ENNReal.ofReal (taylorMass 1 n s z t) := by
  have he (r) : sign n s z * err n s z t r = |err n s z t r| :=
    (signed_remainder hs hz hne n t r).trans (abs_remainder hs hz hne n t r).symm
  obtain ⟨T,hT,-,-,-,hn⟩ := signed_gram hg ht (sign_cases n s z) he
    (err_continuous hs hz n t).measurable (err_int hs hz ht n)
  rw [(diff_represents h hs hz ht n).unique hT, mass one_pos hs hz hne,div_one,hn]

end Taylor

theorem eq3_5Corrected_of_gram (h : kernelOperators) (hg : lemma2_1) : eq3_5Corrected :=
  fun n _ _ _ hs hz hne ht ↦ ⟨Taylor.diff_mass h hg hs.le hz.le hne ht n,
    Taylor.mass_bound_half hs.le hz.le hne ht n⟩

theorem integralRemainder_of_corrected (h : eq3_5Corrected) : integralRemainder := by
  intro n s z t hs hz hne ht
  obtain ⟨he,hb⟩ := h n s z t hs hz hne ht
  exact ⟨he,Taylor.weaken_mass_bound ht n hb⟩

theorem integralRemainder_of_gram (h : kernelOperators) (hg : lemma2_1) : integralRemainder :=
  integralRemainder_of_corrected (eq3_5Corrected_of_gram h hg)

theorem printed_factor_incompatible_with_gram (hg : lemma2_1) : ¬ eq3_5Printed :=
  Taylor.incompatible (integralRemainder_of_gram (kernelOperators_of_gram hg) hg)

theorem singular_zero (T : Op) : singular T 0 = ‖T‖ := by
  have he : {r | ∃ S : Op, r = ‖T - S‖ ∧ ∃ v : Fin 0 → Space,
      ∀ f, S f ∈ Submodule.span ℂ (range v)} = {‖T‖} := by
    ext r
    constructor
    · rintro ⟨S,rfl,v,hv⟩
      have h : S = 0 := by
        ext1 f
        simpa using hv f
      simp [h]
    · rintro (rfl : r = ‖T‖)
      exact ⟨0,by simp,Fin.elim0,by simp⟩
  rw [singular,he,csInf_singleton]

theorem schatten_one (T : Op) :
    schatten 1 T = ∑' j, ENNReal.ofReal (singular T j) := by simp [schatten]

theorem schatten_le_one {u : ℝ≥0∞} (hu : 1 ≤ u) (T : Op) :
    schatten u T ≤ schatten 1 T := by
  rw [schatten_one,schatten]
  split_ifs with ht
  · rw [← singular_zero]
    exact le_tsum (fun j ↦ ENNReal.ofReal (singular T j)) 0
  · have hu' : 1 ≤ u.toReal := by simpa using ENNReal.toReal_mono ht hu
    have h0 := zero_lt_one.trans_le hu'
    let f := fun j ↦ ENNReal.ofReal (singular T j)
    have he : (∑' j, f j ^ u.toReal) ≤ (∑' j, f j) ^ u.toReal := by
      rw [tsum_eq_iSup_sum]
      exact iSup_le fun a ↦ (ENNReal.sum_rpow_le_rpow_sum a f hu').trans
        (ENNReal.rpow_le_rpow (sum_le_tsum a) h0.le)
    exact (ENNReal.rpow_le_rpow he (inv_nonneg.mpr h0.le)).trans_eq
      (ENNReal.rpow_rpow_inv h0.ne' _)

theorem schatten_limit {s t : ℝ} {n : ℕ} {u : ℝ≥0∞} (hu : 1 ≤ u)
    {l : Filter ℝ} (hl : l ≤ 𝓝 s)
    (hb : ∀ᶠ z in l, schatten 1 (diffError n s z t) ≤ ENNReal.ofReal
      (((n+2).factorial:ℝ)/1 * scale t * |z-s| * ∫ r, airyWeight (n+2) t r)) :
    Tendsto (fun z ↦ schatten u (diffError n s z t)) l (𝓝 0) := by
  have h := ((((tendsto_id.mono_left hl).sub_const s).abs.const_mul
    (((n+2).factorial:ℝ)/1 * scale t)).mul_const (∫ r, airyWeight (n+2) t r))
  have h' := ENNReal.tendsto_ofReal h
  simp only [sub_self,abs_zero,mul_zero,zero_mul,ENNReal.ofReal_zero] at h'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h'
    (Eventually.of_forall fun _ ↦ bot_le) (hb.mono fun _ he ↦ (schatten_le_one hu _).trans he)

theorem lemma3_1_of_remainder (hk : kernelOperators) (hr : integralRemainder) : lemma3_1 := by
  refine ⟨hk,fun n u hu t s ht hs ↦ schatten_limit hu nhdsWithin_le_nhds ?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs)] with z hz hz'
  obtain ⟨he,hb⟩ := hr n s z t hs hz' (Ne.symm hz) ht
  exact he.trans_le (ENNReal.ofReal_le_ofReal hb)

theorem lemma3_1_of_gram (hg : lemma2_1) : lemma3_1 :=
  lemma3_1_of_remainder (kernelOperators_of_gram hg)
    (integralRemainder_of_gram (kernelOperators_of_gram hg) hg)

theorem K_deriv (hg : lemma2_1) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (n : ℕ) :
    HasDerivWithinAt (fun u ↦ K n u t) (K (n+1) s t) (Ici 0) s := by
  have h : Tendsto (fun z ↦ schatten ⊤ (diffError n s z t)) (𝓝[Ici 0 \ {s}] s) (𝓝 0) := by
    refine schatten_limit le_top nhdsWithin_le_nhds ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hn : s ≠ z := Ne.symm hz.2
    rw [Taylor.diff_mass (kernelOperators_of_gram hg) hg hs hz.1 hn ht]
    exact ENNReal.ofReal_le_ofReal (Taylor.mass_bound hs hz.1 hn ht n)
  simp only [schatten,ite_true] at h
  have hh := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  simp only [Function.comp_def,ENNReal.toReal_ofReal (norm_nonneg _),ENNReal.toReal_zero] at hh
  rw [hasDerivWithinAt_iff_tendsto_slope,tendsto_iff_norm_sub_tendsto_zero]
  simpa only [diffError,slope_def_module] using hh

end KPZLDP
