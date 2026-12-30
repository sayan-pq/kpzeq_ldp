module

public import KPZLDP.CompactBasis

/-! Approximation numbers on positive compact operators with a finite basis trace. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

open scoped InnerProductSpace ENNReal
namespace Approximation
variable {n : ℕ} {T S : Op} {e : ONB} {d : ℕ → ℝ} {c a : ℝ}

theorem singular_nonneg (T : Op) (n : ℕ) : 0 ≤ singular T n := by
  apply le_csInf
  · exact ⟨‖T - 0‖,0,rfl,fun _ ↦ 0,by simp⟩
  · rintro _ ⟨_,rfl,_⟩
    exact norm_nonneg _

theorem coordinate (hp : T.IsPositive) (hd : ∀ i, 0 ≤ d i ∧ T (e i) = (d i:ℂ) • e i)
    (i : ℕ) (x : Space) : ‖⟪e i, T x⟫_ℂ‖ = d i * ‖⟪e i,x⟫_ℂ‖ := by
  rw [← hp.inner_left_eq_inner_right,(hd i).2,inner_smul_left,norm_mul,
    RCLike.norm_conj,Complex.norm_of_nonneg (hd i).1]

def cut (T : Op) (e : ONB) (F : Finset ℕ) : Op :=
  ∑ i ∈ F, ((innerSL ℂ (e i)).comp T).smulRight (e i)

theorem cut_bound (hp : T.IsPositive) (hd : ∀ i, 0 ≤ d i ∧ T (e i) = (d i:ℂ) • e i)
    (F : Finset ℕ) (hc : 0 ≤ c) (h : ∀ i, i ∉ F → d i ≤ c) : ‖T - cut T e F‖ ≤ c := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow]
  refine hasSum_le (fun i ↦ ?_) (e.hasSum_norm_inner_sq ((T - cut T e F) x))
    ((e.hasSum_norm_inner_sq x).mul_left (c^2))
  have he : ⟪e i,cut T e F x⟫_ℂ = if i ∈ F then ⟪e i,T x⟫_ℂ else 0 := by
    simp [cut,inner_sum,inner_smul_right,
      orthonormal_iff_ite.mp e.orthonormal]
  rw [sub_apply,inner_sub_right,he]
  split_ifs with hi
  · simp; positivity
  · rw [sub_zero,coordinate hp hd,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hd i).1 (h i hi) 2) (sq_nonneg _)

theorem upper (hp : T.IsPositive) (hd : ∀ i, 0 ≤ d i ∧ T (e i) = (d i:ℂ) • e i)
    (F : Finset ℕ) (hc : 0 ≤ c) (h : ∀ i, i ∉ F → d i ≤ c) : singular T F.card ≤ c := by
  apply le_trans _ (cut_bound hp hd F hc h)
  refine csInf_le ⟨0,?_⟩ ⟨cut T e F,rfl,fun i ↦ e (F.equivFin.symm i).val,?_⟩
  · rintro _ ⟨_,rfl,_⟩
    exact norm_nonneg _
  · intro x
    rw [cut,sum_apply]
    refine Submodule.sum_mem _ (fun i hi ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨F.equivFin ⟨i,hi⟩,?_⟩))
    simp

theorem maximum (hs : HasSum d a) (hd : ∀ i, 0 ≤ d i) (F : Finset ℕ) :
    ∃ i ∉ F, ∀ j ∉ F, d j ≤ d i := by
  by_cases h : ∃ i ∉ F, 0 < d i
  · obtain ⟨i,hi,hp⟩ := h
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hs.summable.tendsto_atTop_zero.eventually
      (gt_mem_nhds hp))
    let B := Finset.range N \ F
    have hi' : i ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr
      (lt_of_not_ge (fun h ↦ lt_irrefl _ (hN i h))),hi⟩
    obtain ⟨j,hj,hmax⟩ := B.exists_max_image d ⟨i,hi'⟩
    refine ⟨j,(Finset.mem_sdiff.mp hj).2, fun k hk ↦ ?_⟩
    rcases lt_or_ge k N with hlt|hle
    · exact hmax k (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hlt,hk⟩)
    · exact (le_of_lt (hN k hle)).trans (hmax i hi')
  · obtain ⟨i,hi⟩ := Infinite.exists_notMem_finset F
    exact ⟨i,hi,fun j hj ↦ (le_of_not_gt fun h' ↦ h ⟨j,hj,h'⟩).trans (hd _)⟩

theorem partial_upper (hp : T.IsPositive) (hd : ∀ i, 0 ≤ d i ∧ T (e i) = (d i:ℂ) • e i)
    (hs : HasSum d a) (n : ℕ) :
    ∃ F : Finset ℕ, F.card = n ∧ ∑ i ∈ Finset.range n, singular T i ≤ ∑ i ∈ F, d i := by
  induction n with
  | zero => exact ⟨∅, by simp⟩
  | succ n ih =>
    obtain ⟨F,hF,hb⟩ := ih
    obtain ⟨i,hi,hm⟩ := maximum hs (fun j ↦ (hd j).1) F
    refine ⟨insert i F,by simp [hi,hF],?_⟩
    rw [Finset.sum_insert hi, Finset.sum_range_succ,add_comm]
    apply add_le_add _ hb
    rw [← hF]
    exact upper hp hd F (hd _).1 hm

theorem finite_kernel (e : ONB) (F : Finset ℕ) (hn : n < F.card)
    (v : Fin n → Space) (hv : ∀ x, S x ∈ Submodule.span ℂ (range v)) :
    ∃ x : Space, x ≠ 0 ∧ S x = 0 ∧ ∀ i ∉ F, ⟪e i,x⟫_ℂ = 0 := by
  let f := fun i : F ↦ e i.val
  let M := Submodule.span ℂ (range f)
  let N := Submodule.span ℂ (range v)
  let A := (S.toLinearMap.comp M.subtype).codRestrict N (fun x ↦ hv x)
  have hA : ¬ Function.Injective A := by
    intro h
    have h₁ : Module.finrank ℂ M = F.card := by
      have hf : LinearIndependent ℂ f :=
        e.orthonormal.linearIndependent.comp (fun i : F ↦ i.val) Subtype.val_injective
      exact (finrank_span_eq_card hf).trans (Fintype.card_coe F)
    have : Module.Finite ℂ N := Module.Finite.span_of_finite ℂ (finite_range v)
    have h₂ : Module.finrank ℂ N ≤ n :=
      (finrank_range_le_card (R := ℂ) v).trans_eq (Fintype.card_fin _)
    exact (hn.not_ge (h₁.symm.trans_le ((LinearMap.finrank_le_finrank_of_injective h).trans h₂)))
  unfold Function.Injective at hA
  push Not at hA
  obtain ⟨x,y,he,hn'⟩ := hA
  let z := x-y
  have hz : A z = 0 := by rw [show z = x-y from rfl,map_sub,he,sub_self]
  refine ⟨z.val, fun h ↦ hn' (sub_eq_zero.mp (Subtype.ext h)),
    congrArg Subtype.val hz, ?_⟩
  intro i hi
  have hm : z.val ∈ Submodule.span ℂ (range f) := z.property
  generalize z.val = w at hm ⊢
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    exact e.orthonormal.inner_eq_zero (fun h ↦ hi (h.symm ▸ j.property))
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_right,hx,hy,add_zero]
  | smul c x _ hx => rw [inner_smul_right,hx,mul_zero]

theorem lower (hp : T.IsPositive) (hd : ∀ i, 0 ≤ d i ∧ T (e i) = (d i:ℂ) • e i)
    (F : Finset ℕ) (hn : n < F.card) (hc : 0 ≤ c) (h : ∀ i ∈ F, c ≤ d i) :
    c ≤ singular T n := by
  apply le_csInf
  · exact ⟨‖T - 0‖,0,rfl,fun _ ↦ 0,by simp⟩
  rintro r ⟨S,rfl,v,hv⟩
  obtain ⟨x,hx,hz,he⟩ := finite_kernel e F hn v hv
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
  apply le_trans _ ((T-S).le_opNorm x)
  rw [sub_apply,hz,sub_zero,← sq_le_sq₀ (by positivity) (norm_nonneg _),mul_pow]
  refine hasSum_le (fun i ↦ ?_) ((e.hasSum_norm_inner_sq x).mul_left (c^2))
    (e.hasSum_norm_inner_sq (T x))
  rw [coordinate hp hd,mul_pow]
  by_cases hi : i ∈ F
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc (h i hi) 2) (sq_nonneg _)
  · simp [he i hi]

theorem partial_lower (hp : T.IsPositive) (hd : ∀ i, 0 ≤ d i ∧ T (e i) = (d i:ℂ) • e i)
    (F : Finset ℕ) : ∑ i ∈ F, d i ≤ ∑ i ∈ Finset.range F.card, singular T i := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨i,hi,hmin⟩ := F.exists_min_image d h
    have hb := ih (F.erase i) (Finset.erase_ssubset hi)
    have he : F.card = (F.erase i).card + 1 := (Finset.card_erase_add_one hi).symm
    rw [he,Finset.sum_range_succ,← Finset.sum_erase_add _ _ hi]
    exact add_le_add hb (lower hp hd F (by omega) (hd i).1 hmin)

theorem hasSum_singular (hp : T.IsPositive) (hc : IsCompactOperator T)
    (ha : HasTrace T (a:ℂ)) : HasSum (singular T) a := by
  obtain ⟨b,w,hd,hs⟩ := Spectral.positive_basis hp hc ha
  have hu (n : ℕ) : ∑ i ∈ Finset.range n, singular T i ≤ a := by
    obtain ⟨F,_,hb⟩ := partial_upper hp hd hs n
    exact hb.trans ((hs.summable.sum_le_tsum F (fun i _ ↦ (hd i).1)).trans_eq hs.tsum_eq)
  have ht := summable_of_sum_range_le (singular_nonneg T) hu
  have hl : a ≤ ∑' i, singular T i := by
    rw [← hs.tsum_eq]
    exact hs.summable.tsum_le_of_sum_le fun F ↦ (partial_lower hp hd F).trans
      (ht.sum_le_tsum _ (fun i _ ↦ singular_nonneg T i))
  exact (le_antisymm (ht.tsum_le_of_sum_range_le hu) hl) ▸ ht.hasSum

theorem traceClass_of_hasTrace (hp : T.IsPositive) (hc : IsCompactOperator T)
    (ha : HasTrace T (a:ℂ)) : TraceClass T ∧ schatten 1 T = ENNReal.ofReal a := by
  have h := hasSum_singular hp hc ha
  refine ⟨⟨hc,h.summable⟩,?_⟩
  rw [schatten_one,← ENNReal.ofReal_tsum_of_nonneg (singular_nonneg T) h.summable,h.tsum_eq]

theorem compact_cut (T : Op) (e : ONB) (F : Finset ℕ) : IsCompactOperator (cut T e F) := by
  unfold cut
  induction F using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isCompactOperator_zero
  | @insert i F hi ih =>
    rw [Finset.sum_insert hi]
    exact ((isCompactOperator_of_locallyCompactSpace_rng
      (ContinuousLinearMap.toSpanSingleton ℂ (e i))).comp_clm
        ((innerSL ℂ (e i)).comp T)).add ih

theorem hasSum_diagonal (hp : T.IsPositive) (ha : HasTrace T (a:ℂ)) (e : ONB) :
    HasSum (fun i ↦ ‖⟪e i,T (e i)⟫_ℂ‖) a := by
  apply (Complex.hasSum_re (ha.2 e)).congr_fun
  exact fun i ↦ congrArg Complex.re (RCLike.norm_of_nonneg' (hp.inner_nonneg_right (e i)))

theorem cut_error (hp : T.IsPositive) (ha : HasTrace T (a:ℂ)) (e : ONB) (F : Finset ℕ) :
    ‖T - cut T e F‖ ≤ √((a - ∑ i ∈ F, ‖⟪e i,T (e i)⟫_ℂ‖) * ‖T‖) := by
  let d := fun i ↦ ‖⟪e i,T (e i)⟫_ℂ‖
  have hd := hasSum_diagonal hp ha e
  have hsum : HasSum (fun i ↦ if i ∈ F then d i else 0) (∑ i ∈ F,d i) := by
    convert hasSum_sum_of_ne_finset_zero (s := F) (f := fun i ↦ if i ∈ F then d i else 0)
      (fun i hi ↦ ite_eq_right hi) using 1
    · exact Finset.sum_congr rfl fun i hi ↦ (ite_eq_left hi).symm
    · infer_instance
  have hn : 0 ≤ a - ∑ i ∈ F,d i := sub_nonneg.mpr
    ((hd.summable.sum_le_tsum _ (fun _ _ ↦ norm_nonneg _)).trans_eq hd.tsum_eq)
  apply ContinuousLinearMap.opNorm_le_bound _ (sqrt_nonneg _)
  intro x
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,sq_sqrt (mul_nonneg hn (norm_nonneg T)),
    mul_assoc]
  refine hasSum_le (fun i ↦ ?_) (e.hasSum_norm_inner_sq ((T - cut T e F) x))
    ((hd.sub hsum).mul_right (‖T‖*‖x‖^2))
  have he : ⟪e i,cut T e F x⟫_ℂ = if i ∈ F then ⟪e i,T x⟫_ℂ else 0 := by
    simp [cut,inner_sum,inner_smul_right,orthonormal_iff_ite.mp e.orthonormal]
  rw [sub_apply,inner_sub_right,he]
  split_ifs with hi
  · simp [d]
  rw [sub_zero,sub_zero]
  apply (pow_le_pow_left₀ (norm_nonneg _) (Minor.positive_CS hp (e i) x) 2).trans
  rw [mul_pow,sq_sqrt (norm_nonneg _),sq_sqrt (norm_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_inner_le_norm _ _).trans
  rw [sq,← mul_assoc,mul_comm _ ‖x‖]
  exact mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg _)

theorem compact_of_trace (hp : T.IsPositive) (ha : HasTrace T (a:ℂ)) : IsCompactOperator T := by
  obtain ⟨e⟩ := ha.1
  have he := hasSum_diagonal hp ha e
  have h : Tendsto (cut T e) atTop (𝓝 T) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht : Tendsto (fun F : Finset ℕ ↦ √((a - ∑ i ∈ F, ‖⟪e i,T (e i)⟫_ℂ‖)*‖T‖))
        atTop (𝓝 0) := by
      simpa using (((tendsto_const_nhds (x := a)).sub he).mul_const ‖T‖).sqrt
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun F ↦ by rw [norm_sub_rev]; exact cut_error hp ha e F) ht
  exact isCompactOperator_of_tendsto h (Eventually.of_forall (compact_cut T e))

theorem positive_trace_class (hp : T.IsPositive) (ha : HasTrace T (a:ℂ)) :
    TraceClass T ∧ schatten 1 T = ENNReal.ofReal a :=
  traceClass_of_hasTrace hp (compact_of_trace hp ha) ha

end Approximation
end KPZLDP
