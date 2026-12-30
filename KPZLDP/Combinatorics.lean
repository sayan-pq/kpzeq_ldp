module

public import KPZLDP.Higher
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Counting and summability for the last estimate in §4. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

variable {L n : ℕ} {m : Orders L n}

theorem sum_orders (hm : m ∈ multi L n) : (∑ i, (m i).val) = n :=
  (Finset.mem_filter.mp hm).2

theorem sum_active (hm : m ∈ multi L n) : ∑ i ∈ active m, (m i).val = n := by
  refine Eq.trans (Finset.sum_subset (Finset.subset_univ _) ?_) (sum_orders hm)
  intro i hi h
  exact Nat.eq_zero_of_not_pos fun hp ↦ h (Finset.mem_filter.mpr ⟨hi,hp⟩)

theorem card_active_le (hm : m ∈ multi L n) : (active m).card ≤ n := by
  calc
    _ = ∑ _i ∈ active m, 1 := by simp
    _ ≤ ∑ i ∈ active m, (m i).val :=
      Finset.sum_le_sum fun _ hi ↦ (Finset.mem_filter.mp hi).2
    _ = _ := sum_active hm

theorem multinomialSum_checked : multinomialSum := by
  intro L n _ _
  constructor
  · have h := Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun _ : Fin L ↦ (1 : ℝ)) n
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      one_pow, Finset.prod_const_one] at h
    rw [h]
    refine Finset.sum_bij (fun m _ i ↦ (m i).val) ?_ ?_ ?_ ?_
    · intro m hm
      exact Finset.mem_piAntidiag.mpr ⟨sum_orders hm, fun _ _ ↦ Finset.mem_univ _⟩
    · intro m _ m' _ he
      exact funext fun i ↦ Fin.ext (congrFun he i)
    · intro k hk
      have he := (Finset.mem_piAntidiag.mp hk).1
      have hb (i : Fin L) : k i ≤ n := (Finset.single_le_sum
        (f := k) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq he
      exact ⟨fun i ↦ ⟨k i, Nat.lt_succ_of_le (hb i)⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, he⟩, rfl⟩
    · intro m hm
      have he := Nat.multinomial_spec Finset.univ (fun i ↦ (m i).val)
      rw [sum_orders hm] at he
      unfold multinomial
      rw [div_eq_iff (by positivity), mul_comm]
      exact_mod_cast he.symm
  · intro m hm
    have hr := card_active_le hm
    exact div_le_div₀ (by positivity) (by exact_mod_cast Nat.factorial_le hr)
      (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.sub_le_sub_left hr L))

private theorem exponential_majorant (C : ℝ) (hC : 0 < C) (L n : ℕ) :
    (L : ℝ)^n * C^L ≤ (n : ℝ)^n * (1 + exp 1 * C)^L := by
  have h := (div_le_iff₀ (by positivity : (0 : ℝ) < n.factorial)).mp
    (pow_div_factorial_le_exp L (by positivity) n)
  have hf : (n.factorial : ℝ) ≤ (n : ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
  calc
    _ ≤ (exp L * (n : ℝ)^n) * C^L := by gcongr; exact h.trans (by gcongr)
    _ = (n : ℝ)^n * (exp 1 * C)^L := by rw [mul_pow, ← exp_natCast_mul, mul_one]; ring
    _ ≤ _ := by gcongr; linarith [exp_pos 1]

theorem summationBound_checked : summationBound := by
  intro C hC
  let M := 1 + exp 1 * C
  have hM : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  have hM' := one_pos.trans_le hM
  let S := ∑' i : ℕ, M^i / (i.factorial : ℝ)
  have hS : 0 ≤ S := tsum_nonneg (fun i ↦ by positivity)
  refine ⟨M * (2*(1+S)), by positivity, ?_⟩
  intro n hn
  let f := fun L : ℕ ↦ M^L / ((L-n).factorial : ℝ)
  have hf : (fun i ↦ f (i+n)) = fun i : ℕ ↦ M^n * (M^i / (i.factorial : ℝ)) := by
    funext i; simp only [f, Nat.add_sub_cancel, pow_add]; ring
  have hs : Summable f := by
    rw [← summable_nat_add_iff n, hf]
    exact (NormedSpace.expSeries_div_summable M).mul_left _
  have hsum : (∑' L, f L) ≤ M^n * (2*(1+S))^n := by
    rw [← hs.sum_add_tsum_nat_add n, hf, tsum_mul_left]
    have hpre : ∑ i ∈ Finset.range n, f i ≤ (n : ℝ) * M^n := by
      calc
        _ ≤ ∑ _i ∈ Finset.range n, M^n := by
          apply Finset.sum_le_sum
          intro i hi
          have hi' := (Finset.mem_range.mp hi).le
          simpa only [f, Nat.sub_eq_zero_of_le hi', Nat.factorial_zero, Nat.cast_one, div_one]
            using pow_le_pow_right₀ hM hi'
        _ = _ := by simp
    have htwo : (n : ℝ) ≤ (2 : ℝ)^n := by exact_mod_cast (@Nat.lt_two_pow_self n).le
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    refine (add_le_add_left hpre _).trans ?_
    calc
      _ ≤ M^n * (n * (1+S)) := by
        have h := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hS hn') (pow_nonneg hM'.le n)
        linarith only [h]
      _ ≤ _ := by rw [mul_pow]; gcongr; exact le_self_pow₀ (by linarith) hn.ne'
  have hb (i : ℕ) : combinatorialFactor n C i ≤ (n : ℝ)^n * f (i+2) := by
    dsimp only [combinatorialFactor, f]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (exponential_majorant C hC _ _) (by positivity)
  have h := hs.mul_left ((n : ℝ)^n)
  have ht : Summable (combinatorialFactor n C) :=
    Summable.of_nonneg_of_le (fun i ↦ by simp only [combinatorialFactor]; positivity)
      hb ((summable_nat_add_iff 2).mpr h)
  refine ⟨ht, ?_⟩
  have hle := ht.tsum_le_tsum_of_inj (fun i ↦ i+2) (fun _ _ e ↦ Nat.add_right_cancel e)
    (fun _ _ ↦ by dsimp only [f]; positivity) hb h
  rw [tsum_mul_left] at hle
  exact hle.trans (by rw [mul_pow (n : ℝ), mul_pow M]; gcongr)

end KPZLDP
