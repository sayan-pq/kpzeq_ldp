module

public import KPZLDP.Schatten

/-! Higher derivatives of the basis minors in (4.13). -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

open scoped InnerProductSpace
variable {L n : ℕ}

namespace Orders

def bump (i : Fin L) (m : Orders L n) : Orders L (n+1) :=
  fun j ↦ ⟨(m j).val + if j = i then 1 else 0, by split <;> omega⟩

theorem bump_mem (i : Fin L) {m : Orders L n} (h : m ∈ multi L n) :
    bump i m ∈ multi L (n+1) := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  simp [bump,Finset.sum_add_distrib,sum_orders h]

theorem bump_injective (i : Fin L) : Function.Injective (bump (n := n) i) := by
  intro a b hab
  ext j
  exact Nat.add_right_cancel (congrArg Fin.val (congrFun hab j))

theorem bump_surj (i : Fin L) {m : Orders L (n+1)} (hm : m ∈ multi L (n+1))
    (hi : 0 < (m i).val) : ∃ a ∈ multi L n, bump i a = m := by
  let b := fun j ↦ (m j).val - if j = i then 1 else 0
  have he (j) : b j + (if j = i then 1 else 0) = (m j).val := by
    unfold b
    split_ifs with h
    · subst j; omega
    · omega
  have hb : ∑ j, b j = n := by
    have hh := sum_orders hm
    simp_rw [← he,Finset.sum_add_distrib] at hh
    simpa using hh
  have hle (j) := (Finset.single_le_sum (f := b) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ j)).trans_eq hb
  exact ⟨fun j ↦ ⟨b j,Nat.lt_succ_of_le (hle j)⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩, funext fun j ↦ Fin.ext (he j)⟩

theorem coeff (i : Fin L) (m : Orders L n) :
    (multinomial m:ℂ) = (multinomial (bump i m):ℂ) * ((bump i m i).val:ℂ) / (n+1) := by
  have h : ∏ j, (((bump i m j).val.factorial):ℝ) =
      ((m i).val+1 : ℝ) * ∏ j, ((m j).val.factorial:ℝ) := by
    calc
      _ = ∏ j, (if j = i then (↑(m i).val+1:ℝ) else 1) * ((m j).val.factorial:ℝ) := by
        apply Finset.prod_congr rfl
        intro j _
        by_cases hj : j = i
        · subst j; simp [bump,Nat.factorial_succ]
        · simp [bump,hj]
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  unfold multinomial
  rw [h,Nat.factorial_succ n]
  simp only [bump, ite_true]
  push_cast
  have hh : ((m i).val:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (m i).val)
  have hh' : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  field_simp

theorem collect (F : Orders L (n+1) → ℂ) :
    (∑ m ∈ multi L n, (multinomial m:ℂ) * ∑ i, F (bump i m)) =
      ∑ m ∈ multi L (n+1), (multinomial m:ℂ) * F m := by
  let G (i : Fin L) (m : Orders L (n+1)) :=
    (multinomial m:ℂ) * ((m i).val:ℂ) / (n+1) * F m
  have h (i : Fin L) : (∑ m ∈ multi L n, (multinomial m:ℂ) * F (bump i m)) =
      ∑ m ∈ multi L (n+1), G i m := by
    let S := (multi L (n+1)).filter (fun m ↦ 0 < (m i).val)
    refine Eq.trans (b := ∑ m ∈ S, G i m) ?_ ?_
    · refine Finset.sum_bij (fun m _ ↦ bump i m) (fun m hm ↦
        Finset.mem_filter.mpr ⟨bump_mem i hm,by simp [bump]⟩)
        (fun _ _ _ _ he ↦ bump_injective i he) ?_ ?_
      · intro m hm
        obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hm
        obtain ⟨a,h₁,h₂⟩ := bump_surj i ha hb
        exact ⟨a,h₁,h₂⟩
      · exact fun m _ ↦ congrArg (· * F (bump i m)) (coeff i m)
    · refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro m hm hnot
      have he := Nat.eq_zero_of_not_pos (fun h ↦ hnot (Finset.mem_filter.mpr ⟨hm,h⟩))
      simp [G,he]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m hm ↦ ?_)
  unfold G
  rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum, ← Nat.cast_sum, sum_orders hm]
  push_cast
  rw [mul_div_cancel_right₀ _ (show (n:ℂ)+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)]

end Orders

variable {s t : ℝ}

theorem entry_deriv (hg : lemma2_1) (hs : s ∈ unitSegment) (ht : 0 < t) (x y : Space) (n : ℕ) :
    HasDerivWithinAt (fun u ↦ ⟪x, K n u t y⟫_ℂ)
      ⟪x, K (n+1) s t y⟫_ℂ unitSegment s := by
  let ev : Op →L[ℝ] Space := (ContinuousLinearMap.apply ℂ Space y).restrictScalars ℝ
  have h : HasDerivWithinAt (fun u ↦ K n u t y) (K (n+1) s t y) unitSegment s :=
    ev.hasFDerivAt.comp_hasDerivWithinAt s
      ((K_deriv hg hs.1 ht n).mono Icc_subset_Ici_self)
  simpa using (hasDerivWithinAt_const s unitSegment x).inner ℂ h

open Orders

theorem minorMatrix_deriv (hg : lemma2_1) (hs : s ∈ unitSegment) (ht : 0 < t)
    (e : ONB) (a : Indices L) (m : Orders L n) :
    HasDerivWithinAt (fun u ↦ (minorMatrix e a m u t).det)
      (∑ i, (minorMatrix e a (bump i m) s t).det) unitSegment s := by
  let F (σ : Equiv.Perm (Fin L)) (i : Fin L) (x : ℝ) := minorMatrix e a m x t (σ i) i
  let G (σ : Equiv.Perm (Fin L)) (i : Fin L) := minorMatrix e a (bump i m) s t (σ i) i
  have h (σ : Equiv.Perm (Fin L)) : HasDerivWithinAt (fun x ↦ ∏ i, F σ i x)
      (∑ i, ∏ j, minorMatrix e a (bump i m) s t (σ j) j) unitSegment s := by
    have hd (i : Fin L) : HasDerivWithinAt (F σ i) (G σ i) unitSegment s := by
      simpa only [F,G,bump,minorMatrix,Matrix.of_apply,ite_true] using
        entry_deriv hg hs ht (e (a.val (σ i))) (e (a.val i)) (m i).val
    have h' := HasDerivWithinAt.fun_finsetProd (u := Finset.univ) (f := F σ)
      (f' := G σ) (fun i _ ↦ hd i)
    convert h' using 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.prod_erase_mul _ _ hi,smul_eq_mul]
    congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by
      simp [F,minorMatrix,bump,(Finset.mem_erase.mp hj).1]
  simp_rw [Matrix.det_apply']
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  exact HasDerivWithinAt.fun_sum fun σ _ ↦ (h σ).const_mul _

theorem minorJet_deriv (hg : lemma2_1) (hs : s ∈ unitSegment) (ht : 0 < t)
    (e : ONB) (a : Indices L) (n : ℕ) :
    HasDerivWithinAt (fun u ↦ minorJet e a n u t) (minorJet e a (n+1) s t) unitSegment s := by
  unfold minorJet
  rw [← collect (n := n) (fun m ↦ (minorMatrix e a m s t).det)]
  exact HasDerivWithinAt.fun_sum fun m _ ↦ (minorMatrix_deriv hg hs ht e a m).const_mul _

theorem minorJet_zero (e : ONB) (a : Indices L) (s t : ℝ) :
    minorJet e a 0 s t = minor e a s t := by
  have he : multi L 0 = {0} := by
    ext m
    rw [show m = 0 from funext fun i ↦ Fin.ext (by simp [Fin.val_eq_zero]) ]
    simp [multi]
  simp [minorJet,he,multinomial,minor]

theorem minor_derivatives (hg : lemma2_1) (hs : s ∈ unitSegment) (ht : 0 < t)
    (e : ONB) (a : Indices L) (n : ℕ) :
    iteratedDerivWithin n (fun u ↦ minor e a u t) unitSegment s = minorJet e a n s t := by
  induction n generalizing s with
  | zero => simp [minorJet_zero]
  | succ n ih =>
    rw [iteratedDerivWithin_succ]
    exact ((minorJet_deriv hg hs ht e a n).congr (fun _ hu ↦ ih hu) (ih hs)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one s hs)

end KPZLDP
