module

public import KPZLDP.Reductions

/-! The variational obstruction in (1.14) and the positive-rate family. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

private theorem rate_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : rate x ≤ rate y := by
  unfold rate; gcongr

private theorem quarter : rate (1/4) = 1/6 := by
  rw [rate_sqrt (by norm_num), show √(1/4 : ℝ) = 1/2 by
    exact (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)]
  norm_num

private theorem tangent {x : ℝ} (hx : 0 < x) : x-1/12 ≤ rate x := by
  rw [rate_sqrt hx]
  linarith only [sq_sqrt hx.le, mul_nonneg (sq_nonneg (√x-1/2))
    (show 0 ≤ 4*√x+1 by positivity)]

private theorem before_peak {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1/4) :
    x - rate x ≤ y - rate y := by
  have h : √y ≤ 1/2 := sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have h' := sqrt_le_sqrt hxy
  have hb := (phasePeak_checked 1 one_pos).1.monotoneOn
    ⟨sqrt_nonneg x, h'.trans h⟩ ⟨sqrt_nonneg y,h⟩ h'
  rw [phase, phase, sq_sqrt hx.le, sq_sqrt (hx.le.trans hxy), one_mul, one_mul] at hb
  rwa [rate_sqrt hx, rate_sqrt (hx.trans_le hxy)]

theorem variationalFamily_checked : variationalFamily := by
  intro F ha hb y hy
  have hq := (ha _ (show (1/4 : ℝ) ∈ Ioc 0 (1/4) by constructor <;> norm_num)).trans quarter
  apply IsGreatest.isLUB
  constructor
  · by_cases h : y ≤ 1/4
    · exact ⟨y, hy, by simp only [ha y ⟨hy,h⟩, proxyRate, ite_eq_left h, sub_self, min_self, zero_sub]⟩
    · exact ⟨1/4, show (0 : ℝ) < 1/4 by norm_num, by
        dsimp only
        rw [proxyRate, ite_eq_right h, hq, min_eq_left (by linarith)]; ring⟩
  · rintro _ ⟨x,hx,rfl⟩
    change 0 < x at hx
    dsimp only
    rw [proxyRate]
    split_ifs with h
    · rcases le_total x y with hxy|hyx
      · rw [ha x ⟨hx,hxy.trans h⟩, min_eq_left (by linarith)]
        linarith [before_peak hx hxy h]
      · rw [min_eq_right (by linarith)]
        rcases le_or_gt x (1/4) with hx'|hx'
        · rw [ha x ⟨hx,hx'⟩]; linarith [rate_mono hy hyx]
        · linarith [rate_mono hy h, quarter, (hb x hx').1]
    · have ht : x-1/12 ≤ F x := by
        rcases le_or_gt x (1/4) with hx'|hx'
        · rw [ha x ⟨hx,hx'⟩]; exact tangent hx
        · exact (hb x hx').1
      linarith [min_le_left (x-y) 0]

theorem variationalRate_checked : variationalRate :=
  variationalFamily_checked _ (fun _ _ ↦ rfl)
    (fun _ hx ↦ ⟨tangent (by linarith), le_rfl⟩)

theorem nonuniqueness_checked : nonuniqueness := by
  let f := fun (c x : ℝ) ↦ if x ≤ 0 then (0 : ℝ) else
    if x ≤ 1/4 then rate x else x-1/12 + c*(rate x - (x-1/12))
  have hi : InjOn f (Icc 0 1) := by
    intro c _ d _ h
    have he := congrFun h 1
    norm_num [f, rate] at he
    linarith
  refine Infinite.mono ?_ (Infinite.image hi (Icc_infinite zero_lt_one))
  rintro _ ⟨c,hc,rfl⟩
  refine ⟨variationalFamily_checked _ ?_ ?_, fun x hx ↦ by simp [f,hx]⟩
  · intro x hx; simp only [f, ite_eq_right (not_le.mpr hx.1), ite_eq_left hx.2]
  · intro x hx
    have hx' : 0 < x := by linarith
    have ht := sub_nonneg.mpr (tangent hx')
    simp only [f, ite_eq_right (not_le.mpr hx'), ite_eq_right (not_le.mpr hx)]
    exact ⟨le_add_of_nonneg_right (mul_nonneg hc.1 ht),
      by linarith [mul_le_of_le_one_left ht hc.2]⟩

end KPZLDP
