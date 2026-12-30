module

public import KPZLDP.Operators
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Function.L2Space

/-! The complex half-line space admits a basis indexed by all natural numbers. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

open scoped InnerProductSpace ENNReal
namespace Basis

abbrev cell (n : ℕ) := Ico (n:ℝ) (n+1)

theorem cell_measure (n : ℕ) : halfLine (cell n) = 1 := by
  have h : cell n ⊆ Ici 0 := fun _ hx ↦ le_trans (Nat.cast_nonneg n) hx.1
  rw [halfLine,Measure.restrict_apply measurableSet_Ico,inter_eq_self_of_subset_left h,
    cell,Real.volume_Ico]
  simp

def probe (n : ℕ) : Space :=
  indicatorConstLp 2 (s := cell n) measurableSet_Ico (by rw [cell_measure]; simp) 1

theorem disjoint_cells {i j : ℕ} (h : i < j) : Disjoint (cell i) (cell j) := by
  refine Set.disjoint_left.mpr fun x hx hy ↦ ?_
  have hi : (i:ℝ)+1 ≤ j := by exact_mod_cast h
  exact hx.2.not_ge (hi.trans hy.1)

theorem probe_orthonormal : Orthonormal ℂ probe := by
  apply orthonormal_iff_ite.mpr
  intro i j
  unfold probe
  rw [L2.inner_indicatorConstLp_one_indicatorConstLp_one (s := cell i) (t := cell j)
    (μ := halfLine) _ _ ((cell_measure i).trans_ne ENNReal.one_ne_top)
    ((cell_measure j).trans_ne ENNReal.one_ne_top)]
  split_ifs with h
  · subst j
    simp [Measure.real]
  · have he : Disjoint (cell i) (cell j) := by
      rcases lt_or_gt_of_ne h with h|h
      · exact disjoint_cells h
      · exact (disjoint_cells h).symm
    rw [Set.disjoint_iff_inter_eq_empty.mp he]
    simp

theorem countable_family {ι : Type} {v : ι → Space} (h : Orthonormal ℂ v) : Countable ι := by
  classical
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have hsep : TopologicalSpace.SeparableSpace Space := by infer_instance
  have hd : (univ : Set ι).PairwiseDisjoint (fun i ↦ Metric.ball (v i) (1/2)) := by
    intro i _ j _ hij
    apply Metric.ball_disjoint_ball
    have he := norm_inner_le_norm (𝕜 := ℂ) (v i) (v i - v j)
    rw [inner_sub_right,h.inner_eq_zero hij,sub_zero,orthonormal_iff_ite.mp h i i,ite_eq_left rfl,
      norm_one,h.1 i,one_mul] at he
    rw [dist_eq_norm]; linarith
  exact countable_univ_iff.mp (hd.countable_of_isOpen (fun _ _ ↦ Metric.isOpen_ball)
    fun _ _ ↦ Metric.nonempty_ball.mpr (by norm_num))

end Basis

open KPZLDP.Basis

theorem halfLine_basis : Nonempty ONB := by
  have hi := probe_orthonormal.linearIndependent.injective
  let f := Equiv.ofInjective probe hi
  have ho : Orthonormal ℂ ((↑) : range probe → Space) := by
    have he : probe ∘ f.symm = ((↑) : range probe → Space) := by
      exact funext fun x ↦ congrArg Subtype.val (f.apply_symm_apply x)
    rw [← he]
    exact probe_orthonormal.comp _ f.symm.injective
  obtain ⟨w,b,hw,_⟩ := ho.exists_hilbertBasis_extension
  have : Infinite w := Infinite.of_injective
    (fun n ↦ (⟨probe n,hw (mem_range_self n)⟩ : w)) (fun i j h ↦ hi (congrArg Subtype.val h))
  have : Countable w := countable_family b.orthonormal
  obtain ⟨g⟩ := nonempty_equiv_of_countable (α := w) (β := ℕ)
  exact ⟨b.reindex g⟩

end KPZLDP
