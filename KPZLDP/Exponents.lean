module

public import KPZLDP.Uniform
public import KPZLDP.Combinatorics

/-! The five domains for M and the corresponding exponential gaps in §4.2. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

private theorem gaps {p a N l : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hn : 1 ≤ N)
    (hl : 2 ≤ l) (he : N-1+a = p) :
    p^3/(12*l^2) ≤ growth p - p^3/16 ∧
    (2 ≤ N → ((N-1)^3+1)/12-(1-a)/4 ≤ growth p-1/6) ∧
    (N^3+l-1)/12-N^2*(l-a)/4 ≤ growth p-1/6 ∧
    (l < p → ((p-l+1)^3+l-1)/12 ≤ growth p-1/2) ∧
    (3*p-2*l)/12 ≤ growth p-1/6 := by
  unfold growth
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h : 48 ≤ 12*l^2 := by nlinarith
    exact (div_le_div_of_nonneg_left (by positivity) (by norm_num) h).trans_eq (by ring)
  · intro h
    have h₁ : 1 ≤ p*(N-1) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    have h₂ := mul_nonneg (sub_nonneg.mpr h₁) ha
    rw [← he] at h₂ ⊢
    linarith only [h₂, pow_nonneg ha 3]
  · have h : 1 ≤ N^2 := one_le_pow₀ hn
    have h₁ := mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 3*N^2-1 by linarith)
    have h₂ := mul_nonneg (sq_nonneg (1-a)) (show 0 ≤ p+2*N by linarith)
    rw [← he] at h₂ ⊢
    linarith only [h, h₁, h₂]
  · intro h
    let u := p-l+1
    have hu : 1 ≤ u := by unfold u; linarith
    have hv : 1 ≤ p-1 := by linarith
    have hb : 0 ≤ (p-1)^2 + (p-1)*u + u^2 - 1 := by
      linarith [one_le_pow₀ (n := 2) hv, one_le_mul_of_one_le_of_one_le hv hu, sq_nonneg u]
    have h₁ := mul_nonneg (sub_nonneg.mpr hl) hb
    have h₂ := mul_nonneg (show 0 ≤ p-2 by linarith) (show 0 ≤ p+1 by linarith)
    dsimp [u] at h₁
    linarith only [h₁,h₂]
  · linarith only [hl, mul_nonneg (sq_nonneg (p-1)) (show 0 ≤ p+2 by linarith)]

theorem exponentGaps_checked : exponentGaps := by
  intro p hp L hL
  exact gaps hp (frac_mem hp).1 (by exact_mod_cast order_pos p)
    (by exact_mod_cast hL) (order_frac p)

variable {L n : ℕ} {m : Orders L n}

private theorem cubic_sum (hm : m ∈ multi L n) (hr : 2 ≤ (active m).card) :
    ∑ i ∈ active m, ((m i).val : ℝ)^3/12 ≤ (((n : ℝ)-1)^3+1)/12 := by
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hr
  let a := fun k ↦ ((m k).val : ℝ)
  let T := (active m).erase i
  let u := ∑ k ∈ T, a k
  have h₁ (k) (hk : k ∈ active m) : 1 ≤ a k := by
    dsimp [a]
    exact_mod_cast (show 1 ≤ (m k).val from (Finset.mem_filter.mp hk).2)
  have h₂ (k) (hk : k ∈ T) : a k ≤ u := Finset.single_le_sum
    (f := a) (fun l _ ↦ by dsimp [a]; positivity) hk
  have hu := (h₁ j hj).trans (h₂ j (Finset.mem_erase.mpr ⟨hij.symm,hj⟩))
  have he : u + a i = n := by
    dsimp [u,T]
    rw [Finset.sum_erase_add _ _ hi]
    dsimp [a]
    exact_mod_cast sum_active hm
  have hb : (∑ k ∈ T, (a k)^3) ≤ u^3 := by
    calc
      _ ≤ ∑ k ∈ T, a k * u^2 := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [show a k ^ 3 = a k * a k ^ 2 by ring]
        have hk₀ : 0 ≤ a k := Nat.cast_nonneg _
        gcongr
        exact h₂ k hk
      _ = u^3 := by rw [← Finset.sum_mul]; change u*u^2 = u^3; ring
  rw [← Finset.sum_div, ← Finset.sum_erase_add _ _ hi, ← he]
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (h₁ i hi)))
    (show 0 ≤ u + a i by linarith [h₁ i hi])
  change ((∑ k ∈ T, (a k)^3) + (a i)^3)/12 ≤ _
  linarith only [h,hb]

theorem phase_le_peak {q x : ℝ} (hq : 0 < q) (hx : 0 ≤ x) : phase q x ≤ q^3/12 := by
  obtain ⟨ha,hb,he⟩ := phasePeak_checked q hq
  rw [← he]
  rcases le_total x (q/2) with h|h
  · exact ha.monotoneOn ⟨hx,h⟩ ⟨by positivity,le_rfl⟩ h
  · exact hb.antitoneOn (mem_Ici.mpr le_rfl) h h

private theorem exponent_small {p σ : ℝ} {m : Orders L (order p)} (hm : m ∈ multi L (order p))
    (hL : 2 ≤ L) (hs : 0 ≤ σ) (hs' : σ ≤ 1/4) :
    exponentM p m σ = p*σ - 4*(L : ℝ)/3*σ^(3/2 : ℝ) ∧
    exponentM p m σ ≤ p^3/(12*(L : ℝ)^2)-p/3*(√σ-p/(2*(L : ℝ)))^2 := by
  have hclip (q : ℝ) (hq : 1 ≤ q) : clipped q σ = q*σ - 4/3*(√σ)^3 := by
    have hb : √σ ≤ q/2 := sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    rw [clipped, min_eq_left hb, phase, sq_sqrt hs]
  have hsum : ∑ i ∈ active m, clipped (m i).val σ =
      (order p : ℝ)*σ - (active m).card * (4/3*(√σ)^3) := by
    have he : ∑ i ∈ active m, ((m i).val : ℝ) = order p := by exact_mod_cast sum_active hm
    rw [← he, Finset.sum_mul, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ hclip _ ?_
    exact_mod_cast (show 1 ≤ (m i).val from (Finset.mem_filter.mp hi).2)
  have hr : (active m).card ≤ L := by simpa using Finset.card_le_univ (active m)
  have he : exponentM p m σ = p*σ - 4*(L : ℝ)/3*(√σ)^3 := by
    simp only [exponentM, Nat.cast_sub hr, hclip 1 le_rfl, hsum]
    linarith only [congrArg (· * σ) (order_frac p)]
  rw [he, rpow_div_two_eq_sqrt _ hs, rpow_ofNat]
  refine ⟨rfl, ?_⟩
  have hl : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have h₀ := mul_nonneg (sqrt_nonneg σ)
    (sq_nonneg (2*(L : ℝ)*√σ-p))
  have hid : p^3/(12*(L : ℝ)^2)-p/3*(√σ-p/(2*(L : ℝ)))^2 -
      (p*σ - 4*(L : ℝ)/3*(√σ)^3) = √σ*(2*(L : ℝ)*√σ-p)^2/(3*L) := by
    conv_lhs => arg 2; arg 1; arg 2; rw [← sq_sqrt hs]
    field_simp
    ring
  exact sub_nonneg.mp (hid.symm ▸ div_nonneg h₀ (by positivity))

private theorem sqrt_quarter {σ : ℝ} (hs : 1/4 < σ) : 1/2 ≤ √σ :=
  (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)

private theorem clipped_one {σ : ℝ} (hs : 1/4 < σ) : clipped 1 σ = 1/12 := by
  rw [clipped, min_eq_right (sqrt_quarter hs), (phasePeak_checked 1 one_pos).2.2, one_pow]

private theorem exponent_many {p σ : ℝ} (m : Orders L n) (hs : 1/4 < σ) :
    exponentM p m σ ≤ σ*(frac p-1) + ∑ i ∈ active m, ((m i).val : ℝ)^3/12 := by
  have hr : (active m).card ≤ L := by simpa using Finset.card_le_univ (active m)
  have hl : ((active m).card : ℝ) ≤ L := by exact_mod_cast hr
  simp only [exponentM, Nat.cast_sub hr, clipped_one hs]
  refine add_le_add ?_ (Finset.sum_le_sum ?_)
  · linarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ σ-1/12 by linarith)]
  · intro i hi
    have hq : (0 : ℝ) < (m i).val := by
      exact_mod_cast (show 0 < (m i).val from (Finset.mem_filter.mp hi).2)
    exact phase_le_peak hq (le_min (sqrt_nonneg _) (by positivity))

private theorem exponent_single {p σ : ℝ} (hm : m ∈ multi L n)
    (hr : (active m).card = 1) (hs : 1/4 < σ) :
    exponentM p m σ = σ*(frac p-L) + ((L : ℝ)-1)/12 + clipped n σ := by
  have hL : (active m).card ≤ L := by simpa using Finset.card_le_univ (active m)
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hr
  have hn := sum_active hm
  rw [hi, Finset.sum_singleton] at hn
  rw [hr] at hL
  simp only [exponentM, Nat.cast_sub hL, Nat.cast_one, clipped_one hs, hi,
    Finset.sum_singleton, hn, Finset.card_singleton]
  ring

theorem exponentCases_checked : exponentCases := by
  intro p _ L hL m hm σ hs
  dsimp only
  refine ⟨exponent_small hm hL hs, fun h _ ↦ exponent_many _ h,
    fun h hr ↦ (exponent_many _ h).trans (add_le_add_right (cubic_sum hm hr) _), ?_, ?_⟩
  · intro hr h
    have hn : (1 : ℝ) ≤ order p := by exact_mod_cast order_pos p
    have hq : (order p : ℝ)/2 ≤ √σ :=
      (le_sqrt (by positivity) hs).mpr (by linarith)
    rw [exponent_single hm hr (by nlinarith), clipped, min_eq_right hq, phase]
    ring
  · intro hr h
    have hq : √σ ≤ (order p : ℝ)/2 :=
      sqrt_le_iff.mpr ⟨by positivity, by linarith [h.2]⟩
    have he := exponent_single (p := p) hm hr h.1
    rw [clipped, min_eq_left hq] at he
    refine ⟨he, ?_, ?_, ?_⟩
    · rw [he, phase, sq_sqrt hs, rpow_div_two_eq_sqrt _ hs, rpow_ofNat]
      ring
    · intro hl
      have hid : p-L+1 = (order p : ℝ) + frac p - L := by linarith [order_frac p]
      rw [he, phase, hid]
      have hc : 0 ≤ (order p : ℝ) + frac p - L + 4*√σ - 1 := by
        linarith [order_frac p, sqrt_nonneg σ]
      have hgap := mul_nonneg hc (sq_nonneg (√σ-((order p : ℝ) + frac p - L)/2))
      have hsq := congrArg (fun x ↦ x*(frac p-L)) (sq_sqrt hs)
      linarith only [hgap, hsq]
    · intro hl
      rw [he, phase]
      have hgap := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h.1.le)
      have hgap' := mul_nonneg (sub_nonneg.mpr (sqrt_quarter h.1)) (sq_nonneg (√σ-1/2))
      have hsq := congrArg (fun x ↦ x*(order p : ℝ)) (sq_sqrt hs)
      have hrel := congrArg (fun x ↦ x*σ) (order_frac p)
      linarith only [hgap,hgap',hsq,hrel,sq_sqrt hs]

end KPZLDP
