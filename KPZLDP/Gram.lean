module

public import KPZLDP.Diagonal

/-! The square-root factorization in §3, assuming precisely Lemma 2.1. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

open HalfSpaceKPZ.Polymer
open scoped InnerProductSpace ENNReal

section
variable {k l : ℝ → ℝ → ℂ} {T S : Op}

theorem Represents.unique (h : Represents k T) (g : Represents k S) : T = S := by
  ext f
  filter_upwards [h f,g f] with x hx gx
  exact hx.2.trans gx.2.symm

theorem Represents.smul (h : Represents k T) (c : ℂ) :
    Represents (fun x y ↦ c * k x y) (c • T) := by
  intro f
  filter_upwards [h f, Lp.coeFn_smul c (T f)] with x hx hx'
  simp only [mul_assoc, smul_apply, hx', Pi.smul_apply,
    smul_eq_mul, hx.2, integral_const_mul, and_true]
  exact hx.1.const_mul c

theorem Represents.sub (h : Represents k T) (g : Represents l S) :
    Represents (fun x y ↦ k x y - l x y) (T - S) := by
  intro f
  filter_upwards [h f,g f,Lp.coeFn_sub (T f) (S f)] with x hx gx hx'
  simp only [sub_mul,sub_apply,hx',Pi.sub_apply,hx.2,gx.2,
    integral_sub hx.1 gx.1,and_true]
  exact hx.1.sub gx.1

theorem HasTrace.smul {a : ℂ} (ht : HasTrace T a) (c : ℂ) : HasTrace (c • T) (c*a) := by
  refine ⟨ht.1,fun e ↦ ?_⟩
  simp only [smul_apply,inner_smul_right]
  exact (ht.2 e).mul_left _

theorem singular_neg (T : Op) (n : ℕ) : singular (-T) n = singular T n := by
  unfold singular
  congr 1
  ext r
  constructor
  · rintro ⟨S,rfl,v,hv⟩
    refine ⟨-S,?_,v,fun f ↦ Submodule.neg_mem _ (hv f)⟩
    rw [sub_neg_eq_add,← norm_neg (T+S),neg_add,sub_eq_add_neg]
  · rintro ⟨S,rfl,v,hv⟩
    refine ⟨-S,?_,v,fun f ↦ Submodule.neg_mem _ (hv f)⟩
    rw [neg_sub_neg,norm_sub_rev]

theorem neg_one_op (T : Op) : (-1:ℂ) • T = -T := by
  ext1 f
  rw [smul_apply,neg_one_smul,neg_apply]

theorem schatten_sign {c : ℝ} (hc : c = 1 ∨ c = -1) (u : ℝ≥0∞) (T : Op) :
    schatten u ((c:ℂ) • T) = schatten u T := by
  rcases hc with rfl|rfl
  · simp
  · simp only [Complex.ofReal_neg,Complex.ofReal_one,neg_one_op,schatten,singular_neg,norm_neg]

theorem traceClass_sign {c : ℝ} (hc : c = 1 ∨ c = -1) (h : TraceClass T) :
    TraceClass ((c:ℂ) • T) := by
  rcases hc with rfl|rfl
  · simpa using h
  · simp only [Complex.ofReal_neg,Complex.ofReal_one,neg_one_op]
    refine ⟨h.1.neg,?_⟩
    simpa only [show singular (-T) = singular T from funext (singular_neg T)] using h.2

end

def feature (w : ℝ → ℝ) (t r x : ℝ) : ℂ :=
  (↑(√(scale t * |w r|) * airyAi (x + scale t*r)) : ℂ)

variable {t c : ℝ} {w : ℝ → ℝ}

theorem feature_norm_sq (ht : 0 < t) (w : ℝ → ℝ) (r x : ℝ) :
    ‖feature w t r x‖^2 = scale t * |weightedSquare w t r x| := by
  have h := scale_pos ht
  rw [feature, Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,sq_sqrt (by positivity),
    weightedSquare,abs_mul,abs_pow, sq_abs,mul_assoc]

theorem feature_memLp (ht : 0 < t) (hm : Measurable w)
    (hi : Integrable (fun r ↦ w r * Φ (scale t*r))) :
    MemLp (Function.uncurry (feature w t)) 2 (volume.prod halfLine) := by
  have hc := continuous_airyAi.measurable
  have hf : Measurable (Function.uncurry (feature w t)) := by
    unfold Function.uncurry feature
    fun_prop
  rw [memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable]
  exact ((weightedSquare_integrable hm hi).abs.const_mul (scale t)).congr
    (Eventually.of_forall fun p ↦ (feature_norm_sq ht w p.1 p.2).symm)

theorem feature_gram (ht : 0 < t) (hw : ∀ r, c * w r = |w r|) (x y : ℝ) :
    gramKernel (feature w t) x y = (c:ℂ) * (weightedKernel w t x y:ℂ) := by
  have h := scale_pos ht
  rw [gramKernel,weightedKernel,← Complex.ofReal_mul,← integral_const_mul,
    ← integral_const_mul,← integral_complex_ofReal]
  apply integral_congr_ae
  refine Eventually.of_forall fun r ↦ ?_
  simp only [feature,Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul]
  congr 1
  rw [mul_mul_mul_comm,← sq,sq_sqrt (by positivity),← hw]
  ring

theorem feature_mass (ht : 0 < t) (hm : Measurable w)
    (hi : Integrable (fun r ↦ w r * Φ (scale t*r))) :
    (∫ y, (∫ r, ‖feature w t r y‖^2) ∂halfLine) =
      scale t * ∫ r, |w r| * Φ (scale t*r) := by
  have h := weightedSquare_integrable hm hi
  simp only [feature_norm_sq ht,integral_const_mul]
  congr 1
  rw [← integral_integral_swap (f := fun r y ↦ |weightedSquare w t r y|) h.abs]
  apply integral_congr_ae
  exact Eventually.of_forall fun r ↦ by
    simp only [weightedSquare,abs_mul,abs_pow, sq_abs,integral_const_mul,
      (shifted_Airy_sq (scale t*r)).2]

theorem signed_gram (h : lemma2_1) (ht : 0 < t) (hc : c = 1 ∨ c = -1)
    (hw : ∀ r, c*w r = |w r|) (hm : Measurable w)
    (hi : Integrable (fun r ↦ w r * Φ (scale t*r))) :
    ∃ T : Op, Represents (fun x y ↦ (weightedKernel w t x y:ℂ)) T ∧ TraceClass T ∧
      ((c:ℂ) • T).IsPositive ∧ HasTrace T (↑(scale t * ∫ r, w r * Φ (scale t*r)) : ℂ) ∧
      schatten 1 T = ENNReal.ofReal (scale t * ∫ r, |w r| * Φ (scale t*r)) := by
  obtain ⟨U,hU,hp,hcU,htU,hn⟩ := h _ (feature_memLp ht hm hi)
  have he : (c:ℂ) * (c:ℂ) = 1 := by rcases hc with rfl|rfl <;> simp
  refine ⟨(c:ℂ) • U, ?_, traceClass_sign hc hcU, ?_, ?_, ?_⟩
  · simpa only [feature_gram ht hw,← mul_assoc,he,one_mul] using hU.smul (c:ℂ)
  · rw [smul_smul,he,one_smul]
    exact hp
  · rw [feature_mass ht hm hi] at htU
    have ha : (c:ℂ) * ↑(scale t * ∫ r, |w r| * Φ (scale t*r)) =
        (↑(scale t * ∫ r, w r * Φ (scale t*r)):ℂ) := by
      simp_rw [← hw, mul_assoc c, integral_const_mul]
      rw [← Complex.ofReal_mul]
      congr 1
      rcases hc with rfl|rfl <;> ring
    exact ha ▸ htU.smul (c:ℂ)
  · rw [schatten_sign hc,← feature_mass ht hm hi]
    exact hn

theorem K_spec (h : lemma2_1) {s : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (n : ℕ) :
    Represents (fun x y ↦ kernelJet n s t x y) (K n s t) ∧ TraceClass (K n s t) ∧
    (((-1 : ℂ)^(n-1)) • K n s t).IsPositive ∧ HasTrace (K n s t) (trK n s t) := by
  obtain ⟨T,hT,hc,hp,ha,-⟩ := signed_gram h ht (neg_one_pow_eq_or ℝ (n-1))
    (sign_vJet hs n t) (continuous_vJet hs n t).measurable (jetRow_integrable hs ht n)
  rw [← kernelJet_eq_weighted hs ht n] at hT
  have hr : Represents (fun x y ↦ kernelJet n s t x y) (K n s t) := by
    unfold K
    rw [dite_eq_left (show ∃ U : Op, Represents (fun x y ↦ kernelJet n s t x y) U from ⟨T,hT⟩)]
    exact Classical.choose_spec _
  rw [hr.unique hT,(diagonal_formula hs ht n).2]
  push_cast at hp
  exact ⟨hT,hc,hp,ha⟩

theorem kernelOperators_of_gram (h : lemma2_1) : kernelOperators := by
  intro n s t hs ht
  obtain ⟨hr,hc,hp,-⟩ := K_spec h hs ht n
  exact ⟨hr,hc,hp⟩

theorem traceFormulas_of_gram (h : lemma2_1) : traceFormulas := by
  intro n s t hs ht
  exact ⟨(K_spec h hs ht n).2.2.2,(diagonal_formula hs ht n).1,
    trK_iterated hs ht n,(diagonal_formula hs ht n).2⟩

theorem main_of_gram_and_exterior (hf : fredholmInput) (hg : lemma2_1)
    (hw : wedgeExpansion) (hj : lemma4_4) (hs : spectralExpansion) : theorem1_2 :=
  main_of_fredholm_and_traces hf (traceFormulas_of_gram hg) hw hj hs

end KPZLDP
