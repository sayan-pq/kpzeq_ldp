module

public import KPZLDP.MinorBound

/-! Count active permutations and remove the ordering constraint in (4.18). -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

namespace Spectral
open Minor Equiv.Perm
variable {L n : ℕ}

def perms (S : Finset (Fin L)) : Finset (Perm L) :=
  Finset.univ.image (fun f : Equiv.Perm ↥S ↦ ofSubtype f)

theorem card_perms (S : Finset (Fin L)) : (perms S).card = S.card.factorial := by
  unfold perms
  rw [Finset.card_image_of_injective _ ofSubtype_injective,Finset.card_univ,
    Fintype.card_perm,Fintype.card_coe]

theorem fixed_iff {S : Finset (Fin L)} {σ : Perm L} :
    σ ∈ perms S ↔ ∀ j, j ∉ S → σ j = j := by
  constructor
  · intro h
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp h
    exact fun _ hj ↦ ofSubtype_apply_of_not_mem f hj
  · intro h
    have he (j : Fin L) : σ j ∈ S ↔ j ∈ S := by
      constructor
      · intro hh
        by_contra hn
        rw [h j hn] at hh
        exact hn hh
      · intro hj
        by_contra hn
        exact hn ((σ.injective (h _ hn)).symm ▸ hj)
    exact Finset.mem_image.mpr ⟨σ.subtypePerm he, Finset.mem_univ _,
      ofSubtype_subtypePerm he (fun j hj ↦ by_contra fun hn ↦ hj (h j hn))⟩

theorem preserves {S : Finset (Fin L)} {σ : Perm L} (h : σ ∈ perms S) {j} (hj : j ∈ S) :
    σ j ∈ S := by
  by_contra hn
  exact hn ((σ.injective (fixed_iff.mp h _ hn)).symm ▸ hj)

def assignment (p : Indices L × Perm L) : Fin L → ℕ := p.1.val ∘ p.2

theorem assignment_injective : Function.Injective (assignment (L := L)) := by
  rintro ⟨a,σ⟩ ⟨b,τ⟩ h
  change a.val ∘ σ = b.val ∘ τ at h
  have ha : a = b := by
    apply Subtype.ext
    apply (a.property.range_inj_of_wellFoundedLT b.property).mp
    rw [← σ.surjective.range_comp a.val,h,τ.surjective.range_comp]
  subst b
  have hστ : σ = τ := Equiv.ext fun j ↦ a.property.injective (congrFun h j)
  rw [hστ]

theorem inactive_zero {m : Orders L n} {j} (hj : j ∉ active m) : (m j).val = 0 :=
  Nat.eq_zero_of_not_pos (fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))

theorem shuffle {m : Orders L n} {σ ρ : Perm L} (hσ : σ ∈ perms (active m))
    (hρ : ρ ∈ perms (active m)ᶜ) (D : ℕ → ℕ → ℝ) (a : Indices L) :
    rawFactor D m σ (assignment (a,ρ)) = factor D m σ a := by
  unfold factor
  rw [← Equiv.prod_comp ρ]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  change √(D (m j).val (a.val (ρ j))) * √(D (m j).val (a.val (ρ (σ j)))) = _
  by_cases hj : j ∈ active m
  · have he (i) (hi : i ∈ active m) : ρ i = i :=
      fixed_iff.mp hρ i (by simpa using hi)
    rw [he _ hj,he _ (preserves hσ hj)]
  · have hn := Finset.mem_compl.mp (preserves hρ (Finset.mem_compl.mpr hj))
    rw [inactive_zero hj,inactive_zero hn,fixed_iff.mp hσ j hj,fixed_iff.mp hσ (ρ j) hn]

theorem ordered_sum {D : ℕ → ℕ → ℝ} {b : ℕ → ℝ}
    (hD : ∀ k i, 0 ≤ D k i) (hb : ∀ k, HasSum (D k) (b k))
    {m : Orders L n} {σ : Perm L} (hσ : σ ∈ perms (active m)) (A : Finset (Indices L)) :
    ∑ a ∈ A, factor D m σ a ≤ (∏ j, b (m j).val) / (L-(active m).card).factorial := by
  have h := factor_image_bound hD hb m σ (A ×ˢ perms (active m)ᶜ) assignment_injective
  rw [Finset.sum_product] at h
  rw [le_div_iff₀ (by positivity),Finset.sum_mul]
  apply le_trans _ h
  refine Finset.sum_le_sum (fun a _ ↦ le_of_eq ?_)
  rw [Finset.sum_congr (s₂ := perms (active m)ᶜ) (g := fun _ ↦ factor D m σ a)
    rfl (fun ρ hρ ↦ shuffle hσ hρ D a),Finset.sum_const,card_perms,Finset.card_compl,
    Fintype.card_fin,nsmul_eq_mul,mul_comm]

theorem per_order {D : ℕ → ℕ → ℝ} {b : ℕ → ℝ}
    (hD : ∀ k i, 0 ≤ D k i) (hb : ∀ k, HasSum (D k) (b k))
    (m : Orders L n) (A : Finset (Indices L)) :
    ∑ a ∈ A, ∑ σ ∈ perms (active m), factor D m σ a ≤
      multiplicity m * ∏ j, b (m j).val := by
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun _ hσ ↦ ordered_sum hD hb hσ A).trans_eq ?_
  rw [Finset.sum_const,card_perms,nsmul_eq_mul,multiplicity]
  ring

end Spectral
end KPZLDP
