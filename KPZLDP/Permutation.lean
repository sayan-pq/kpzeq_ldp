module

public import KPZLDP.Fredholm

/-! Finite Cauchy–Schwarz contraction of a permutation, followed by exhaustion of the
basis indices. At a fixed point the contraction is a diagonal sum. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

namespace Contraction
variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev Matrices (ι : Type) := ι → ℕ → ℕ → ℝ

def entry (σ : Equiv.Perm ι) (F : Matrices ι) (x : ι → ℕ) :=
  ∏ j, F j (x j) (x (σ j))

def side (T : Finset ℕ) (S : Finset ι) (i : ι) :=
  if i ∈ S then T else {0}

def cost (σ : Equiv.Perm ι) (T : Finset ℕ) (S : Finset ι) (F : Matrices ι) (j : ι) : ℝ :=
  if σ j = j then ∑ u ∈ side T S j, F j u u
  else √(∑ u ∈ side T S j, ∑ v ∈ side T S (σ j), F j u v ^ 2)

/-- Eliminate the index at i. Only the two incident entries change. -/
def reduce (σ : Equiv.Perm ι) (T : Finset ℕ) (i : ι) (F : Matrices ι) : Matrices ι :=
  fun j u v ↦
    if j = i then
      if σ j = i then ∑ k ∈ T, F j k k
      else √(∑ k ∈ T, F j k v ^ 2)
    else if σ j = i then √(∑ k ∈ T, F j u k ^ 2)
    else F j u v

variable (σ : Equiv.Perm ι) (T : Finset ℕ) (F : Matrices ι)

omit [Fintype ι] in
private theorem cost_reduce {S : Finset ι} {i : ι} (hi : i ∉ S) (j : ι) :
    cost σ T S (reduce σ T i F) j = cost σ T (insert i S) F j := by
  by_cases hj : j = i
  · subst j
    by_cases h : σ i = i
    · simp [cost,side,reduce,h,hi]
    · simp only [cost,reduce,side,h,hi,Finset.mem_insert,or_false,false_or,
        ite_false,ite_true, Finset.sum_singleton, sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      rw [Finset.sum_comm]
  · by_cases h : σ j = i
    · simp [cost,side,reduce,hi,hj,h,Ne.symm hj,
        sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    · simp [cost,side,reduce,hj,h]

omit [Fintype ι] in
private theorem reduce_nonneg (hF : ∀ j u v, 0 ≤ F j u v) (i j : ι) (u v : ℕ) :
    0 ≤ reduce σ T i F j u v := by
  unfold reduce
  split_ifs
  · exact Finset.sum_nonneg fun _ _ ↦ hF _ _ _
  · positivity
  · positivity
  · exact hF _ _ _

private theorem reduce_entry (hF : ∀ j u v, 0 ≤ F j u v) (i : ι) (x : ι → ℕ) :
    (∑ k ∈ T, entry σ F (Function.update x i k)) ≤ entry σ (reduce σ T i F) x := by
  let J := Finset.univ.erase i
  have hrest (j : ι) (hj : j ∈ J) (h : σ j ≠ i) (k) :
      F j (Function.update x i k j) (Function.update x i k (σ j)) =
        reduce σ T i F j (x j) (x (σ j)) := by
    have hn := (Finset.mem_erase.mp hj).1
    simp [reduce,hn,h]
  unfold entry
  simp_rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  by_cases h : σ i = i
  · let R := ∏ j ∈ J, reduce σ T i F j (x j) (x (σ j))
    have hr (k : ℕ) :
        (∏ j ∈ J, F j (Function.update x i k j) (Function.update x i k (σ j))) = R :=
      Finset.prod_congr rfl fun j hj ↦ hrest _ hj (fun he ↦
        (Finset.mem_erase.mp hj).1 (σ.injective (he.trans h.symm))) k
    change (∑ k ∈ T, _ * ∏ j ∈ J, _) ≤ _ * R
    simp_rw [hr,h,Function.update_self]
    rw [← Finset.sum_mul]
    simp [reduce,h]
  · let l := σ.symm i
    have hl : σ l = i := σ.apply_symm_apply _
    have hli : l ≠ i := fun he ↦ h (he ▸ hl)
    have hlJ : l ∈ J := Finset.mem_erase.mpr ⟨hli, Finset.mem_univ _⟩
    let R := ∏ j ∈ J.erase l, reduce σ T i F j (x j) (x (σ j))
    have hr (k : ℕ) :
        (∏ j ∈ J.erase l, F j (Function.update x i k j) (Function.update x i k (σ j))) = R :=
      Finset.prod_congr rfl fun j hj ↦ hrest _ (Finset.mem_erase.mp hj).2 (fun he ↦
        (Finset.mem_erase.mp hj).1 (σ.injective (he.trans hl.symm))) k
    have hR : 0 ≤ R := Finset.prod_nonneg fun _ _ ↦ reduce_nonneg σ T F hF _ _ _ _
    change (∑ k ∈ T, _ * ∏ j ∈ J, _) ≤ _ * ∏ j ∈ J, _
    simp_rw [← Finset.mul_prod_erase J _ hlJ,hr,hl,Function.update_self,Function.update_of_ne h,
      Function.update_of_ne hli, ← mul_assoc]
    rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ hR
    simp only [reduce,h,hl,hli,ite_true,ite_false]
    exact Real.sum_mul_le_sqrt_mul_sqrt T (fun k ↦ F i k (x (σ i))) (fun k ↦ F l (x l) k)

private theorem finite_bound (S : Finset ι) (hF : ∀ j u v, 0 ≤ F j u v)
    (A : Finset (ι → ℕ)) (hA : ∀ x ∈ A, ∀ i, x i ∈ side T S i) :
    ∑ x ∈ A, entry σ F x ≤ ∏ j, cost σ T S F j := by
  classical
  induction S using Finset.induction_on generalizing F A with
  | empty =>
    have h : A ⊆ {0} := by
      intro x hx
      refine Finset.mem_singleton.mpr (funext fun i ↦ ?_)
      simpa [side] using hA x hx i
    refine (Finset.sum_le_sum_of_subset_of_nonneg h
      (fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hF _ _ _)).trans_eq ?_
    rw [Finset.sum_singleton]
    refine Finset.prod_congr rfl (fun j _ ↦ ?_)
    simp [side,cost,sqrt_sq (hF _ _ _)]
  | @insert i S hi ih =>
    let drop := fun x : ι → ℕ ↦ Function.update x i 0
    let B := A.image drop
    let encode := fun x : ι → ℕ ↦ (drop x,x i)
    let decode := fun y : (ι → ℕ) × ℕ ↦ Function.update y.1 i y.2
    have hdecode (x) : decode (encode x) = x := by simp [decode,encode,drop]
    have hmem : A.image encode ⊆ B ×ˢ T := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem drop hx,
        by simpa [side,encode] using hA x hx i⟩
    have hB : ∀ x ∈ B, ∀ j, x j ∈ side T S j := by
      intro x hx j
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      by_cases hj : j = i
      · subst j; simp [drop,side,hi]
      · simpa [drop,side,hj] using hA y hy j
    calc
      _ = ∑ y ∈ A.image encode, entry σ F (decode y) := by
        rw [Finset.sum_image (show InjOn encode ↑A from
          (show Function.LeftInverse decode encode from hdecode).injective.injOn)]
        simp_rw [hdecode]
      _ ≤ ∑ y ∈ B ×ˢ T, entry σ F (decode y) := Finset.sum_le_sum_of_subset_of_nonneg
        hmem (fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hF _ _ _)
      _ ≤ ∑ x ∈ B, entry σ (reduce σ T i F) x := by
        rw [Finset.sum_product]
        exact Finset.sum_le_sum fun x _ ↦ reduce_entry σ T F hF i x
      _ ≤ ∏ j, cost σ T S (reduce σ T i F) j := ih _ (reduce_nonneg σ T F hF i) B hB
      _ = _ := Finset.prod_congr rfl fun j _ ↦ cost_reduce σ T F hi j

theorem finite_box (hF : ∀ j u v, 0 ≤ F j u v)
    (A : Finset (ι → ℕ)) (hA : ∀ x ∈ A, ∀ i, x i ∈ T) :
    ∑ x ∈ A, entry σ F x ≤ ∏ j, if σ j = j then ∑ u ∈ T, F j u u
      else √(∑ u ∈ T, ∑ v ∈ T, F j u v ^ 2) := by
  simpa only [cost, side, Finset.mem_univ, ite_true] using
    finite_bound σ T F Finset.univ hF A (by simpa [side] using hA)
end Contraction

theorem fixedPointBound_checked : fixedPointBound := by
  intro 𝕜 E _ _ _ _ e k _ σ T _ hT hd
  let F := fun j u v ↦ ‖inner 𝕜 (e u) (T (σ j) (e v))‖
  let B := fun j ↦ if σ j = j then (∑' i, diagonalAbs e T j i) else hs e T j
  have hF (j u v) : 0 ≤ F j u v := norm_nonneg _
  have hb (A : Finset (Fin k → ℕ)) : ∑ x ∈ A, permEntry e T σ x ≤ ∏ j, B j := by
    let S := A.biUnion fun x ↦ Finset.univ.image x
    have hS (x) (hx : x ∈ A) (i) : x i ∈ S := Finset.mem_biUnion.mpr
      ⟨x,hx,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    change ∑ x ∈ A, Contraction.entry σ F x ≤ ∏ j, B j
    refine (Contraction.finite_box σ S F hF A hS).trans ?_
    rw [← Equiv.prod_comp σ B]
    refine Finset.prod_le_prod₀ ?_ ?_
    · intro j _
      split
      · exact Finset.sum_nonneg fun _ _ ↦ hF _ _ _
      · exact sqrt_nonneg _
    · intro j _
      dsimp only [B]
      simp only [Equiv.apply_eq_iff_eq]
      split_ifs with h
      · dsimp only [F]; rw [h]
        exact (hd j h).sum_le_tsum S fun _ _ ↦ norm_nonneg _
      · unfold hs
        apply sqrt_le_sqrt
        rw [Finset.sum_comm]
        exact (Finset.sum_le_sum (fun v _ ↦ e.orthonormal.sum_inner_products_le
          (s := S) (T (σ j) (e v)))).trans ((hT (σ j)).sum_le_tsum _ (fun _ _ ↦ sq_nonneg _))
  have hsum := summable_of_sum_le (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hb
  exact ⟨hsum,hsum.tsum_le_of_sum_le hb⟩

theorem cycleBound_checked : cycleBound := by
  intro 𝕜 E _ _ _ _ e k hk T ha hs'
  have hn (i : Fin k) : finRotate k i ≠ i := by
    obtain ⟨n,rfl⟩ : ∃ n, k = n+2 := ⟨k-2,by omega⟩
    rw [finRotate_apply]
    intro h
    have he : (1 : Fin (n+2)) = 0 := add_left_cancel (h.trans (add_zero i).symm)
    have hv := congrArg Fin.val he
    simp at hv
  have h := fixedPointBound_checked e k (by omega) (finRotate k) T ha hs'
    (fun i he ↦ (hn i he).elim)
  simpa only [ite_eq_right (hn _)] using h

end KPZLDP
