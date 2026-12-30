module

public import KPZLDP.Discussion
public import KPZLDP.Tail
public import HalfSpaceKPZ.Probability.SHEContinuousPositivity
public import HalfSpaceKPZ.Probability.SHEInitial
public import HalfSpaceKPZ.Probability.SHEUniqueness
public import HalfSpaceKPZ.Probability.OrderedChaosMoment

/-! Upstream SHE bridges and checks on the printed claims. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real HalfSpaceKPZ.Polymer
open scoped Topology ENNReal lp
namespace KPZLDP

open HalfSpaceKPZ

def deltaInitial : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → ∀ M : ℝ, (∀ y, |f y| ≤ M) →
    Tendsto (testedSHEKernel fullSHEKernelBound 0 0 f) (𝓝[>] 0) (𝓝 (whiteNoiseConst (f 0)))

theorem deltaInitial_checked : deltaInitial :=
  fun _ hf _ hm ↦ tendsto_testedFullSHEKernel 0 0 hf hm

def continuousVersion : Prop :=
  ∃ F : ContinuousSHEVersion fullSHEKernelBound univ,
    ∀ᵐ η ∂P, ∀ u, 0 < F.kernel u η

theorem continuousVersion_checked : continuousVersion := by
  obtain ⟨F⟩ := nonempty_continuousSHEVersion_full
  exact ⟨F, F.ae_pos_full⟩

/-- Uniqueness in the ordered-chaos formulation. -/
def mildUniqueness : Prop :=
  ∀ F : (n : ℕ) → SpaceTime × SpaceTime × (Fin n → SpaceTime) → ℝ,
    (∀ n, Measurable (F n)) →
    (∀ a b : SpaceTime, a.2 < b.2 →
      (fun z ↦ F 0 (a,b,z)) =ᵐ[volume] fun _ ↦ fullChainKernel (b.2-a.2) a.1 b.1) →
    (∀ n (a b : SpaceTime), a.2 < b.2 →
      (fun z ↦ F (n+1) (a,b,z)) =ᵐ[volume] appendHeatFactor fullChainKernel (F n) a b) →
    ∀ (t x : ℝ) (ht : 0 < t) (T : ∀ n, OrderedWienerTests n),
      (∀ n, ⇑(T n).val =ᵐ[volume] fun z ↦ F n ((0,0),(x,t),z)) →
      (∑' n, orderedWienerIntegral n (T n)) = fullSHEKernel 0 0 t x ht

theorem mildUniqueness_checked : mildUniqueness := by
  intro F hm h₀ hstep t x ht T hT
  apply tsum_orderedWienerIntegral_eq_sheChaosKernel (a := (0,0)) (b := (x,t))
    (fullSHEKernelBound (t-0)) ht
  exact fun n ↦ (hT n).trans
    (ae_eq_kernelChain_of_mildCoefficients measurable_fullChainKernel F hm h₀ hstep n _ _ ht)

theorem positiveSHE_checked : positiveSHE := by
  intro t x ht
  obtain ⟨F⟩ := nonempty_continuousSHEVersion_full
  let u : SHEEndpointDomain univ := ⟨((0,0),(x,t)),mem_univ _,mem_univ _,ht⟩
  have h : ⇑(fullSHEKernel 0 0 t x ht) =ᵐ[P] F.kernel u := F.ae_eq u
  filter_upwards [F.ae_pos_full, h] with η hp heq
  simpa only [Z, dite_eq_left ht, heq] using hp u

theorem spatialLaw_checked : spatialLaw := by
  intro t x ht
  have ht' : 0 < 2*t := by positivity
  have h := map_fullSHEKernel_spatialAffineOnTime (J := Unit) (ε := 1) (by norm_num)
    (x/(2*t)) 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 2*t) (fun _ ↦ 0) (fun _ ↦ ht')
  have hc : (x/(2*t))^2 * (2*t) / 2 = x^2 / (4*t) := by field_simp; ring
  simp only [zero_add, add_zero, sub_zero, mul_zero, div_mul_cancel₀ _ ht'.ne',
    zero_sub, hc] at h
  let f := fun z : Unit → ℝ ↦ z () * exp (x^2/(4*t))
  have hf : Measurable f := (measurable_pi_apply ()).mul_const _
  have hZ (y : ℝ) : Measurable (fun η ↦ fullSHEKernel 0 0 (2*t) y ht' η) :=
    (Lp.stronglyMeasurable _).measurable
  have h' := congrArg (fun μ ↦ Measure.map f μ) h
  rw [Measure.map_map hf (Measurable.of_eval fun _ ↦ hZ x),
    Measure.map_map hf (Measurable.of_eval fun _ ↦ (hZ 0).const_mul _)] at h'
  have cancel (a z : ℝ) : exp (-a) * z * exp a = z := by
    rw [mul_right_comm, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  rw [show Z (2*t) 0 = ⇑(fullSHEKernel 0 0 (2*t) 0 ht') by
    funext η; simp only [Z, dite_eq_left ht']]
  simpa only [Z, dite_eq_left ht', f, Function.comp_def, cancel] using h'.symm

theorem moment_eq_mgf {t : ℝ} (ht : 0 < t) (p : ℝ) : moment p t = mgf p t := by
  apply integral_congr_ae
  filter_upwards [positiveSHE_checked (2*t) 0 (by positivity)] with η hη
  unfold U V H
  rw [rpow_def_of_pos (mul_pos hη (exp_pos _)), log_mul hη.ne' (exp_pos _).ne',
    log_exp, mul_comm _ p]

theorem finiteMoments_checked : finiteMoments := by
  intro p t hp ht
  obtain ⟨m, hm⟩ := exists_nat_gt p
  have hm' : 0 < m := by exact_mod_cast (hp.trans hm)
  have ht' : 0 < 2*t := by positivity
  let b : SpaceTime := (0,2*t)
  let h := fullSHEKernelBound (2*t-0)
  obtain ⟨D, hD, hbound⟩ := exists_lp_tsum_orderedWienerIntegral_le m hm'.ne'
  obtain ⟨X, hX, _⟩ := hbound (kernelChainTest (a := (0,0)) (b := b) h ht') _
    (summable_pow_mul_norm_sheChaosTerm (a := (0,0)) (b := b) h ht' (zero_le_one.trans hD))
    (fun n ↦ by rw [sheChaosTerm, (orderedWienerIntegral n).norm_map])
  have hs : ⇑X =ᵐ[P] Z (2*t) 0 := by
    have hZ : Z (2*t) 0 = ⇑(fullSHEKernel 0 0 (2*t) 0 ht') := by
      funext η; simp only [Z, dite_eq_left ht']
    rw [hZ, fullSHEKernel, sheChaosKernel_eq_tsum]
    exact hX
  have hle : ENNReal.ofReal p ≤ ((2*m : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    push_cast
    linarith
  have hu : MemLp (U t) (ENNReal.ofReal p) P :=
    (((Lp.memLp X).ae_eq hs).mul_const (exp (t/12))).mono_exponent hle
  have hi := hu.integrable_norm_rpow'
  rw [ENNReal.toReal_ofReal hp.le] at hi
  apply hi.congr
  filter_upwards [positiveSHE_checked (2*t) 0 ht'] with η hη
  rw [Real.norm_eq_abs, abs_of_pos (show 0 < U t η from mul_pos hη (exp_pos _))]

theorem lemma1_4_refuted : ¬ lemma1_4.{0} := by
  intro h
  have he := (h (Measure.dirac (0 : ℝ)) (fun _ ↦ 0) 1 0 measurable_const
    (Filter.Eventually.of_forall fun _ ↦ le_rfl) one_pos
    (by simp) ⟨le_rfl, one_pos⟩).2.2.2.1
  simp [dampedMoment] at he

open InnerProductSpace in
/-- For k = 1, a two-dimensional orthogonal projection would require 2 ≤ √2. -/
theorem lemma4_3_refuted : ¬ lemma4_3.{0,0} := by
  intro h
  let E := ℓ²(ℕ, ℝ)
  let e : HilbertBasis ℕ ℝ E := default
  let T : Fin 1 → E →L[ℝ] E := fun _ ↦
    rankOne ℝ (e 0) (e 0) + rankOne ℝ (e 1) (e 1)
  have hinner := orthonormal_iff_ite.mp e.orthonormal
  have hself (j : Fin 1) : IsSelfAdjoint (T j) := by
    change ContinuousLinearMap.adjoint (T j) = T j
    simp [T]
  have hs (j : Fin 1) : HasSum (hsSq e T j) 2 := by
    have hzero : ∀ i ∉ ({0,1} : Finset ℕ), hsSq e T j i = 0 := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [hsSq, T, hinner, Ne.symm hi.1, Ne.symm hi.2]
    have hsum : HasSum (hsSq e T j) (∑ i ∈ ({0,1} : Finset ℕ), hsSq e T j i) :=
      hasSum_sum_of_ne_finset_zero hzero
    norm_num [hsSq, T, hinner, e.orthonormal.norm_eq_one] at hsum ⊢
    exact hsum
  obtain ⟨hsum, hle⟩ := h e 1 one_pos 1 T hself (fun j ↦ (hs j).summable)
  let a : Fin 1 → ℕ := fun _ ↦ 0
  let b : Fin 1 → ℕ := fun _ ↦ 1
  have hab : a ≠ b := fun he ↦ Nat.zero_ne_one (congrFun he 0)
  have hlo := hsum.sum_le_tsum {a,b} (fun i _ ↦ by unfold permEntry; positivity)
  have hbad := hlo.trans hle
  rw [Finset.sum_pair hab, Fintype.prod_unique, KPZLDP.hs, (hs _).tsum_eq] at hbad
  norm_num [permEntry, T, a, b, hinner, e.orthonormal.norm_eq_one] at hbad

end KPZLDP
