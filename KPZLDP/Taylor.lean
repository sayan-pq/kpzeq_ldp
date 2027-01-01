module

public import KPZLDP.Gram

/-! The signed integral remainder in (3.5) and its mass in (3.6). -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP


def err (n : ℕ) (s z t r : ℝ) :=
  (vJet n z t r - vJet n s t r)/(z-s) - vJet (n+1) s t r

namespace Taylor
variable {s z t : ℝ}

def remainder (n : ℕ) (s z t r u : ℝ) :=
  (z-u)/(z-s) * vJet (n+2) u t r

def sign (n : ℕ) (s z : ℝ) := if s < z then (-1:ℝ)^(n+1) else -((-1:ℝ)^(n+1))

theorem sign_cases (n : ℕ) (s z : ℝ) : sign n s z = 1 ∨ sign n s z = -1 := by
  unfold sign
  rcases neg_one_pow_eq_or ℝ (n+1) with h|h <;> rw [h] <;> split <;> simp

theorem integral_remainder (hs : 0 ≤ s) (hz : 0 ≤ z) (hne : s ≠ z) (n : ℕ) (t r : ℝ) :
    err n s z t r = ∫ u in s..z, remainder n s z t r u := by
  let g := fun u ↦ (vJet n u t r + (z-u)*vJet (n+1) u t r)/(z-s)
  have hp (x : ℝ) (hx : x ∈ uIcc s z) : 0 < x + exp (-r*t) :=
    add_pos_of_nonneg_of_pos ((le_min hs hz).trans hx.1) (exp_pos _)
  have hd (x) (hx : x ∈ uIcc s z) : HasDerivAt g (remainder n s z t r x) x := by
    have h := hp x hx
    have had := ((vJet_step h n).add (((hasDerivAt_id' x).const_sub z).mul
      (vJet_step h (n+1)))).div_const (z-s)
    convert had using 1
    unfold remainder
    ring
  have hc : ContinuousOn (remainder n s z t r) (uIcc s z) := by
    intro x hx
    exact ((((hasDerivAt_id' x).const_sub z).div_const (z-s)).mul
      (vJet_step (hp x hx) (n+2))).continuousAt.continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  unfold err g
  have hn := sub_ne_zero.mpr hne.symm
  field_simp
  ring

theorem ratio {x : ℝ} (hx : x ∈ Ioo (min s z) (max s z)) :
    0 ≤ (z-x)/(z-s) ∧ (z-x)/(z-s) ≤ 1 := by
  rcases le_total s z with h|h
  · rw [min_eq_left h,max_eq_right h] at hx
    exact ⟨div_nonneg (by linarith [hx.2]) (by linarith),
      (div_le_one (by linarith [hx.1,hx.2])).mpr (by linarith [hx.1])⟩
  · rw [min_eq_right h,max_eq_left h] at hx
    rw [← neg_div_neg_eq]
    exact ⟨div_nonneg (by linarith [hx.1]) (by linarith),
      (div_le_one (by linarith [hx.1,hx.2])).mpr (by linarith [hx.2])⟩

theorem signed_remainder (hs : 0 ≤ s) (hz : 0 ≤ z) (hne : s ≠ z) (n : ℕ) (t r : ℝ) :
    sign n s z * err n s z t r =
      ∫ u in Ioo (min s z) (max s z), |remainder n s z t r u| := by
  have hl : (∫ u in Ioo (min s z) (max s z), |remainder n s z t r u|) =
      (-1:ℝ)^(n+1) * ∫ u in Ioo (min s z) (max s z), remainder n s z t r u := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo (fun x hx ↦ ?_)
    have ha := sign_vJet ((le_min hs hz).trans (le_of_lt hx.1)) (n+2) t r
    rw [show n+2-1 = n+1 by omega] at ha
    rw [remainder,abs_mul,abs_of_nonneg (ratio hx).1,mul_left_comm,← ha]
  rw [hl,Measure.restrict_congr_set Ioo_ae_eq_Ioc,integral_remainder hs hz hne,sign]
  rcases lt_or_gt_of_ne hne with h|h
  · rw [ite_eq_left h,min_eq_left h.le,max_eq_right h.le,intervalIntegral.integral_of_le h.le]
  · rw [ite_eq_right (not_lt_of_ge h.le),min_eq_right h.le,max_eq_left h.le,
      intervalIntegral.integral_symm,intervalIntegral.integral_of_le h.le,neg_mul_neg]

theorem abs_remainder (hs : 0 ≤ s) (hz : 0 ≤ z) (hne : s ≠ z) (n : ℕ) (t r : ℝ) :
    |err n s z t r| = ∫ u in Ioo (min s z) (max s z), |remainder n s z t r u| := by
  have h := congrArg abs (signed_remainder hs hz hne n t r)
  have hc : |sign n s z| = 1 := by rcases sign_cases n s z with he|he <;> simp [he]
  rwa [abs_mul,hc,one_mul,abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h

/-- The linear weight integrates to half the interval length in either orientation. -/
theorem weight_integral (hne : s ≠ z) :
    (∫ u in Ioo (min s z) (max s z), |(z-u)/(z-s)|) = |z-s|/2 := by
  have hh : (∫ u in Ioo (min s z) (max s z), |(z-u)/(z-s)|) =
      ∫ u in Ioo (min s z) (max s z), (z-u)/(z-s) :=
    setIntegral_congr_fun measurableSet_Ioo (fun _ hu ↦ abs_of_nonneg (ratio hu).1)
  rw [hh, integral_div, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le min_le_max,
    intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u) z, integral_id]
  have hn := sub_ne_zero.mpr hne.symm
  rcases lt_or_gt_of_ne hne with h|h
  · rw [min_eq_left h.le, max_eq_right h.le, abs_of_pos (sub_pos.mpr h)]
    field_simp
    ring
  · rw [min_eq_right h.le, max_eq_left h.le, abs_of_neg (sub_neg.mpr h)]
    field_simp
    ring

theorem err_bound (hs : 0 ≤ s) (hz : 0 ≤ z) (hne : s ≠ z) (n : ℕ) (t r : ℝ) :
    |err n s z t r| ≤ ((n+2).factorial:ℝ) * exp ((n+2)*r*t) * (|z-s|/2) := by
  rw [abs_remainder hs hz hne, ← weight_integral hne, ← integral_const_mul]
  have hi : IntegrableOn (fun u : ℝ ↦ |(z-u)/(z-s)|) (Ioo (min s z) (max s z)) :=
    (show Continuous (fun u : ℝ ↦ |(z-u)/(z-s)|) by fun_prop).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _) (hi.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [remainder, abs_mul, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  simpa using jet_bound ((le_min hs hz).trans (le_of_lt hu.1)) (n := n+2) (by omega) t r

theorem err_continuous (hs : 0 ≤ s) (hz : 0 ≤ z) (n : ℕ) (t : ℝ) :
    Continuous (err n s z t) :=
  (((continuous_vJet hz n t).sub (continuous_vJet hs n t)).div_const _).sub
    (continuous_vJet hs _ t)

theorem err_int (hs : 0 ≤ s) (hz : 0 ≤ z) (ht : 0 < t) (n : ℕ) :
    Integrable (fun r ↦ err n s z t r * Φ (scale t*r)) := by
  apply ((((jetRow_integrable hz ht n).sub (jetRow_integrable hs ht n)).div_const
    (z-s)).sub (jetRow_integrable hs ht (n+1))).congr
  refine Eventually.of_forall fun r ↦ ?_
  simp only [Pi.sub_apply,jetRow,err]
  ring

theorem abs_err_int (hs : 0 ≤ s) (hz : 0 ≤ z) (ht : 0 < t) (n : ℕ) :
    Integrable (fun r ↦ |err n s z t r| * Φ (scale t*r)) := by
  apply (err_int hs hz ht n).abs.congr
  exact Eventually.of_forall fun r ↦ by simp [abs_mul, abs_of_nonneg (Phi_nonneg _)]

theorem mass {d : ℝ} (hd : 0 < d) (hs : 0 ≤ s) (hz : 0 ≤ z) (hne : s ≠ z) (n : ℕ) (t : ℝ) :
    taylorMass d n s z t =
      scale t * (∫ r, |err n s z t r| * Φ (scale t*r)) / d := by
  unfold taylorMass
  rw [mul_div_assoc,← integral_div]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun r ↦ ?_
  have he (u : ℝ) :
      |(z-u)/(d*(z-s)) * vJet (n+2) u t r| = |remainder n s z t r u|/d := by
    rw [show (z-u)/(d*(z-s)) * vJet (n+2) u t r = remainder n s z t r u / d
      by unfold remainder; rw [div_mul_eq_div_div]; ring,abs_div,abs_of_pos hd]
  simp only [he, integral_const_mul,integral_div,← abs_remainder hs hz hne n t r,
    integral_mul_const,show (∫ x in Ici (0:ℝ), HalfSpaceKPZ.Polymer.airyAi
      (x+scale t*r)^2) = Φ (scale t*r) from (shifted_Airy_sq _).2]
  ring

theorem mass_bound_half (hs : 0 ≤ s) (hz : 0 ≤ z) (hne : s ≠ z) (ht : 0 < t) (n : ℕ) :
    taylorMass 1 n s z t ≤ ((n+2).factorial:ℝ)/2 * scale t * |z-s| *
      (∫ r, airyWeight (n+2) t r) := by
  rw [mass one_pos hs hz hne,div_one,
    show ((n+2).factorial:ℝ)/2 * scale t * |z-s| =
      scale t * (((n+2).factorial:ℝ)/2 * |z-s|) by ring,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (scale_pos ht).le
  rw [← integral_const_mul]
  refine integral_mono (abs_err_int hs hz ht n)
    ((airyWeight_integrable (by positivity) ht).const_mul _) (fun r ↦ ?_)
  apply (mul_le_mul_of_nonneg_right (err_bound hs hz hne n t r) (Phi_nonneg _)).trans_eq
  unfold airyWeight
  ring

/-- Recover the earlier, coarser bound used by the Schatten limit argument. -/
theorem weaken_mass_bound (ht : 0 < t) (n : ℕ)
    (h : taylorMass 1 n s z t ≤ ((n+2).factorial:ℝ)/2 * scale t * |z-s| *
      (∫ r, airyWeight (n+2) t r)) :
    taylorMass 1 n s z t ≤ ((n+2).factorial:ℝ)/1 * scale t * |z-s| *
      (∫ r, airyWeight (n+2) t r) := by
  apply h.trans
  have hh := scale_pos ht
  have hi : 0 ≤ ∫ r, airyWeight ((n:ℝ)+2) t r := integral_nonneg fun r ↦ airyWeight_nonneg _ _ r
  gcongr
  norm_num

theorem mass_bound (hs : 0 ≤ s) (hz : 0 ≤ z) (hne : s ≠ z) (ht : 0 < t) (n : ℕ) :
    taylorMass 1 n s z t ≤ ((n+2).factorial:ℝ)/1 * scale t * |z-s| *
      (∫ r, airyWeight (n+2) t r) :=
  weaken_mass_bound ht n (mass_bound_half hs hz hne ht n)

theorem masses_differ :
    taylorMass 2 0 1 2 1 < taylorMass 1 0 1 2 1 := by
  have h1 : (0:ℝ) ≤ 1 := zero_le_one
  have h2 : (0:ℝ) ≤ 2 := by norm_num
  have hne : (1:ℝ) ≠ 2 := by norm_num
  rw [mass two_pos h1 h2 hne, mass one_pos h1 h2 hne,div_one]
  apply half_lt_self
  apply mul_pos (scale_pos one_pos)
  rw [integral_pos_iff_support_of_nonneg (fun r ↦
    mul_nonneg (abs_nonneg _) (Phi_nonneg _)) (abs_err_int h1 h2 one_pos 0)]
  have hc : Continuous (fun r ↦ |err 0 1 2 1 r| * Φ (scale 1*r)) :=
    (err_continuous h1 h2 0 1).abs.mul (continuous_Phi.comp (continuous_const.mul continuous_id))
  apply hc.isOpen_support.measure_pos volume
  refine ⟨0,mul_ne_zero ?_ (Contour.Phi_pos _).ne'⟩
  norm_num [err,vJet,v]

theorem incompatible (h : integralRemainder) : ¬ eq3_5Printed := by
  intro hp
  have h1 := (h 0 1 2 1 one_pos two_pos (by norm_num) one_pos).1
  have h2 := (hp 0 1 2 1 one_pos two_pos (by norm_num) one_pos).1
  have hpos : 0 < taylorMass 1 0 1 2 1 := by
    apply lt_of_le_of_lt _ masses_differ
    unfold taylorMass
    exact mul_nonneg (scale_pos one_pos).le (integral_nonneg fun _ ↦
      integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (abs_nonneg _))
  exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr masses_differ |>.ne (h2.symm.trans h1)

end Taylor
end KPZLDP
