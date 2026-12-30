module

public import KPZLDP.ZeroExponent

/-! Refutation of the literal product of integrals in (4.19). -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

open HalfSpaceKPZ.Polymer
namespace ShortTime

theorem majorant (T : ℝ) (hT : 0 ≤ T) (j : ℕ) :
    (1/32:ℝ)^(j+1) * (((j:ℝ)+1) / j.factorial * (T*(7/8*T)^j)) ≤
      T/2 * ((119*T/4096)^j / j.factorial) := by
  have hb : (j:ℝ) + 1 ≤ 16*(17/16:ℝ)^j := by
    have he := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/16) j
    rw [show (1:ℝ)+1/16 = 17/16 by norm_num] at he
    linarith
  calc
    _ ≤ (1/32:ℝ)^(j+1) * ((16*(17/16:ℝ)^j) / j.factorial * (T*(7/8*T)^j)) := by
      gcongr
    _ = _ := by
      rw [show 119*T/4096 = 1/32*(17/16)*(7/8*T) by ring,
        mul_pow ((1/32:ℝ)*(17/16)), mul_pow (1/32:ℝ), pow_succ]
      ring

theorem upper (h : eq4_19Printed) {t : ℝ} (ht : 0 < t) (hT : 2*airyTail 0 ≤ trK 0 1 t) :
    (∑' L, (1/32:ℝ)^L * wedgeTrace L 1 t) ≤
      1 + trK 0 1 t/2 * exp (119*trK 0 1 t/4096) := by
  obtain ⟨e,d,hd,_,_⟩ := spectralExpansion_checked t ht 1 ⟨zero_le_one,le_rfl⟩
  have ha := (Exterior.generating zero_le_one ht hd (1/32)).2
  have hh := (hasSum_nat_add_iff' 1).mpr ha.hasSum
  rw [Finset.sum_range_one,pow_zero,one_mul,
    show wedgeTrace 0 1 t = 1 by simp [wedgeTrace,fredholmTerm_zero]] at hh
  have hb := (Real.summable_pow_div_factorial (119*trK 0 1 t/4096)).hasSum.mul_left (trK 0 1 t/2)
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div,add_comm,← sub_le_iff_le_add]
  exact hasSum_le (fun j ↦ (mul_le_mul_of_nonneg_left (coefficient_bound h ht hT j)
    (by positivity)).trans (majorant _ (trace_nonneg zero_le_one ht) j)) hh hb

theorem separated {T : ℝ} (hT : 2000000 ≤ T) :
    1 + T/2 * exp (119*T/4096) < exp (T/33) := by
  have ht : 0 < T := by linarith
  let q := 119*T/4096
  have hq : 1 ≤ exp q := one_le_exp_iff.mpr (by unfold q; positivity)
  have hb := pow_div_factorial_le_exp (T/1024) (by positivity) 2
  norm_num [Nat.factorial] at hb
  have hs : 1 + T/2 < exp (T/1024) := by
    nlinarith [mul_le_mul_of_nonneg_right hT ht.le]
  calc
    _ ≤ (1 + T/2) * exp q := by rw [add_mul,one_mul]; exact add_le_add_left hq _
    _ < exp (T/1024) * exp q := mul_lt_mul_of_pos_right hs (exp_pos _)
    _ ≤ _ := by rw [← exp_add,exp_le_exp]; unfold q; linarith

end ShortTime

theorem eq4_19_refuted : ¬ eq4_19Printed := by
  intro h
  obtain ⟨t,ht,hT⟩ := ShortTime.large (max (2*airyTail 0) 2000000)
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hT
  exact (ShortTime.separated h₂).not_ge ((Exterior.lower ht).trans (ShortTime.upper h ht h₁))

end KPZLDP
