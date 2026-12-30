module

public import KPZLDP.Higher
public import KPZLDP.Checks
public import Mathlib.Probability.Moments.Basic

/-! Checked reductions from the quantitative theorem to the moment limits and the upper bound. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real HalfSpaceKPZ.Polymer
open scoped Topology ENNReal
namespace KPZLDP

theorem LogLimit.upper {f : ℝ → ℝ} {a : ℝ} (h : LogLimit f a) : UpperRate f a := by
  intro δ hδ
  filter_upwards [h.1, h.2.eventually (gt_mem_nhds (lt_add_of_pos_right a hδ)),
    eventually_gt_atTop (0 : ℝ)] with t hp hu ht
  exact (log_le_iff_le_exp hp).mp ((div_le_iff₀ ht).mp (le_of_lt hu))

theorem LogLimit.lower {f : ℝ → ℝ} {a : ℝ} (h : LogLimit f a) : LowerRate f a := by
  intro δ hδ
  filter_upwards [h.1, h.2.eventually (lt_mem_nhds (sub_lt_self a hδ)),
    eventually_gt_atTop (0 : ℝ)] with t hp hl ht
  exact (le_log_iff_exp_le hp).mp ((le_div_iff₀ ht).mp (le_of_lt hl))

private theorem scaledRate {c : ℝ} (hc : 0 < c) (r a : ℝ) :
    LogLimit (fun t : ℝ ↦ c*t^r*exp (a*t)) a := by
  refine ⟨(eventually_gt_atTop 0).mono (fun t ht ↦ by dsimp; positivity), ?_⟩
  have hlog : Tendsto (fun t : ℝ ↦ log t / t) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hconst : Tendsto (fun t : ℝ ↦ log c / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hl := (hconst.add (hlog.const_mul r)).add_const a
  rw [mul_zero, add_zero, zero_add] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [log_mul (by positivity) (exp_pos _).ne', log_mul hc.ne' (by positivity),
    log_exp, log_rpow ht]
  field_simp

private theorem smaller {a b : ℝ} {f g : ℝ → ℝ} (hf : LogLimit f a) (hg : LogLimit g b)
    (hab : a < b) : ∀ᶠ t in atTop, f t ≤ g t := by
  have hd := half_pos (sub_pos.mpr hab)
  filter_upwards [hf.upper _ hd, hg.lower _ hd] with t h₁ h₂
  rw [show a + (b-a)/2 = b - (b-a)/2 by ring] at h₁
  exact h₁.trans h₂

theorem moments_of_star (star : theorem1_2aStar) : theorem1_2a := by
  intro p hp
  obtain ⟨C, hC, h⟩ := star.2 1 p one_pos hp
  let c := p^(-3/2 : ℝ) * Gamma (p+1)
  have hc : 0 < c := mul_pos (rpow_pos_of_pos hp _) (Gamma_pos_of_pos (by positivity))
  have hk : 0 < kappa p := by unfold kappa; positivity
  have ha (d : ℝ) (hd : 0 < d) : LogLimit (fun t ↦ d * mainScale p t) (growth p) := by
    have he : (fun t ↦ d * mainScale p t) =
        (fun t : ℝ ↦ (d*c)*t^(-1/2 : ℝ)*exp (growth p*t)) := by
      funext t
      unfold mainScale growth
      rw [show p^3*t/12 = p^3/12*t by ring]
      dsimp [c]
      ring
    rw [he]
    exact scaledRate (mul_pos hd hc) _ _
  have hb : LogLimit (errorBound C p) (growth p - kappa p) := by
    let n := order p
    have hn : 0 < n := Nat.succ_pos _
    have hf := Nat.factorial_pos n
    let d := (n : ℝ) * (n.factorial : ℝ)^2 * (n*C)^n
    have hd : 0 < d := by unfold d; positivity
    have he : errorBound C p = (fun t : ℝ ↦ d*t^(1/2 : ℝ)*exp ((growth p-kappa p)*t)) := by
      funext t
      change d * errorScale p t = _
      rw [errorScale, growth, show p^3*t/12-kappa p*t = (p^3/12-kappa p)*t by ring]
      ring
    rw [he]
    exact scaledRate hd _ _
  let d := 1/(2*C)
  have hd : 0 < d := by unfold d; positivity
  have lo := ha d hd
  have hi := ha (C+d) (by positivity)
  have bounds : ∀ᶠ t in atTop,
      d * mainScale p t ≤ moment p t ∧ moment p t ≤ (C+d)*mainScale p t := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), smaller hb lo (sub_lt_self _ hk)]
      with t ht he
    obtain ⟨⟨hl,hu⟩, hB⟩ := h t p ht le_rfl
    have hle : |B p t| ≤ d * mainScale p t := hB.trans he
    rw [star.1 p t hp (one_pos.trans_le ht)]
    rw [show mainScale p t / C = 2 * (d * mainScale p t) by unfold d; field_simp] at hl
    constructor <;> linarith [(abs_le.mp hle).1, (abs_le.mp hle).2]
  have hm : LogLimit (moment p) (growth p) := by
    have hpos : ∀ᶠ t in atTop, 0 < moment p t :=
      (lo.1.and bounds).mono fun _ h' ↦ h'.1.trans_le h'.2.1
    refine ⟨hpos, tendsto_of_tendsto_of_tendsto_of_le_of_le' lo.2 hi.2 ?_ ?_⟩
    · filter_upwards [bounds, lo.1, eventually_gt_atTop (0 : ℝ)] with t he ht ht'
      exact div_le_div_of_nonneg_right (log_le_log ht he.1) ht'.le
    · filter_upwards [bounds, hpos, eventually_gt_atTop (0 : ℝ)] with t he ht ht'
      exact div_le_div_of_nonneg_right (log_le_log ht he.2) ht'.le
  refine ⟨⟨?_,hm.2.congr' ?_⟩, hm⟩
  · filter_upwards [hm.1, eventually_gt_atTop (0 : ℝ)] with t he ht
    rwa [← moment_eq_mgf ht]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [moment_eq_mgf ht]

theorem mgf_integrable {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    Integrable (fun η ↦ exp (p * V t η)) P := by
  apply (finiteMoments_checked p t hp ht).congr
  filter_upwards [positiveSHE_checked (2*t) 0 (by positivity)] with η hη
  unfold U V H
  rw [rpow_def_of_pos (mul_pos hη (exp_pos _)), log_mul hη.ne' (exp_pos _).ne',
    log_exp, mul_comm _ p]

theorem markovBound_checked : markovBound := by
  intro y p t _ hp ht
  rw [show -p*y*t = -p*(t*y) by ring]
  exact ProbabilityTheory.measure_ge_le_exp_mul_mgf (t*y) hp.le (mgf_integrable hp ht)

theorem eq5_1_of_moments (hm : theorem1_2a) : eq5_1 := by
  intro y p hy hp δ hδ
  filter_upwards [(hm p hp).1.upper δ hδ, eventually_gt_atTop (0 : ℝ)] with t hu ht
  refine (markovBound_checked y p t hy hp ht).trans ?_
  rw [show (-p*y+growth p+δ)*t = -p*y*t + (growth p+δ)*t by ring, exp_add]
  exact mul_le_mul_of_nonneg_left hu (exp_pos _).le

theorem rate_sqrt {y : ℝ} (hy : 0 < y) : rate y = 4/3 * (√y)^3 := by
  rw [rate, rpow_div_two_eq_sqrt _ hy.le, rpow_ofNat]

theorem legendre_checked : legendre := by
  intro y hy
  have hs := sqrt_pos.mpr hy
  have he := sq_sqrt hy.le
  rw [rate_sqrt hy]
  constructor
  · refine ⟨2*√y, by exact mem_Ioi.mpr (by positivity), ?_⟩
    unfold growth
    nlinarith [congrArg (fun x ↦ √y * x) he]
  · rintro _ ⟨p,hp,rfl⟩
    have hp' := mem_Ioi.mp hp
    unfold growth
    nlinarith [congrArg (fun x ↦ p * x) he,
      show 0 ≤ (p-2*√y)^2*(p+4*√y) by positivity]

theorem upper_of_eq5_1 (h : eq5_1) : ldpUpper := by
  intro y hy
  obtain ⟨p,hp,he⟩ := (legendre_checked y hy).1
  rw [← he]
  exact h y p hy hp

end KPZLDP
