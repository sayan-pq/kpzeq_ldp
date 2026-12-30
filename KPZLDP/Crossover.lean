module

public import KPZLDP.Shift
public import HalfSpaceKPZ.Polymer.ACQBackwardFredholmEquality

/-! The all-positive-time Laplace identity in (1.10).

The upstream FullSHEAiryCrossoverLaw states the result for κ ≥ 4.
Here we use its finite determinant comparison and vertical limit directly.
Only the lattice rank, not the fixed time, needs to be large.
See ACQSaddleRightLineShift and ACQCircleSaddleReduction in hskpz_bulk. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

open HalfSpaceKPZ HalfSpaceKPZ.Polymer

theorem circle_eq_vertical {t : ℝ} (ht : 0 < t) (s : ℝ) :
    let κ := (t/2)^(1/3 : ℝ)
    ∀ᶠ N : ℕ in atTop, fullOriginSquareCircleDet t s N =
      fredholmPlusDet volume (squareVerticalMellinKernel κ N s) := by
  intro κ
  have hT : 2*κ^3 = t := by
    unfold κ
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ t/2)]
    norm_num
    ring
  have hScale : Tendsto (fun N : ℕ ↦ t*(N:ℝ)/2) atTop atTop :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop ht).atTop_div_const two_pos
  filter_upwards [hScale.eventually_ge_atTop 7, eventually_gt_atTop (0:ℕ)] with N hL hN
  have hd : 8 ≤ ⌊t*(N:ℝ)/2⌋.toNat+1 := by
    have hf : (7:ℤ) ≤ ⌊t*(N:ℝ)/2⌋ := Int.le_floor.mpr (by simpa using hL)
    have hf' := Int.toNat_le_toNat hf
    omega
  have hγ : (3/2:ℝ) ≤ 2*latticeTheta N := by
    unfold latticeTheta
    have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
    linarith [Real.one_le_sqrt.mpr hN']
  have hS := squareVerticalMellinFredholm_eq_initial_pureRight hN κ s (by rwa [hT])
  dsimp only at hS
  rw [hT] at hS
  rw [fullOriginSquareCircleDet, fredholmPlusDet_homogeneousCircle_eq_initialSplit _ hγ, hS]
  exact fredholmPlusDet_initial_eq_rightMellin _ (by omega) hγ (by positivity)

theorem full_crossover (F : ContinuousSHEVersion fullSHEKernelBound univ)
    {t : ℝ} (ht : 0 < t) (s : ℝ) :
    let κ := (t/2)^(1/3:ℝ)
    (∫ ω, exp (-(exp (t/24-κ*s)*F.kernel ⟨((0,0),(0,t)),mem_univ _,mem_univ _,ht⟩ ω))
      ∂whiteNoiseLaw) = gramFredholmDet (volume.restrict (Ioi s)) (airyCrossoverKernel κ) := by
  intro κ
  have hk : 0 < κ := by unfold κ; positivity
  have hv := (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_acqSquareVerticalFredholm hk s)).congr'
    ((eventually_integrable_acqSquareLeftWeight (show 0 < 2*κ^3 by positivity)).mono fun N hN ↦
      (squareVerticalMellinFredholm_eq_gram hk N s hN).symm)
  have ha := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_laplace_fullOriginLogGammaApproximation F ht (exp_nonneg (t/24-κ*s)))
  have hb := ha.congr' (eventually_fullOriginLaplace_eq_squareCircleDet_of_Barnes ht s)
  exact Complex.ofReal_injective (tendsto_nhds_unique (hb.congr' (circle_eq_vertical ht s)) hv)

theorem laplace_eq_detK {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    laplace P (U t) s = detK s t := by
  obtain ⟨F, _⟩ := continuousVersion_checked
  have ht' : 0 < 2*t := by positivity
  let u : SHEEndpointDomain univ := ⟨((0,0),(0,2*t)),mem_univ _,mem_univ _,ht'⟩
  have h : ⇑(fullSHEKernel 0 0 (2*t) 0 ht') =ᵐ[P] F.kernel u := F.ae_eq u
  let κ := t^(1/3:ℝ)
  have hk : 0 < κ := by unfold κ; positivity
  let b := -log s / κ
  have harg : -κ*b = log s := by unfold b; field_simp
  have hc := full_crossover F ht' b
  dsimp only at hc
  have hs' : exp (-(t^(1/3:ℝ))*b) = s := by
    change exp (-κ*b) = s
    rw [harg, exp_log hs]
  rw [show 2*t/2 = t by ring, crossover_det, hs'] at hc
  unfold detK kernel
  rw [← hc]
  apply integral_congr_ae
  filter_upwards [h] with ω hω
  have he : exp (2*t/24 - κ*b) = exp (t/12)*s := by
    rw [sub_eq_add_neg, ← neg_mul, harg, exp_add, exp_log hs, show 2*t/24 = t/12 by ring]
  change exp (-s * U t ω) = exp (-(exp (2*t/24 - κ*b) * F.kernel u ω))
  rw [he, U, Z, dite_eq_left ht', hω]
  ring_nf

theorem fredholmInput_checked : fredholmInput :=
  fun _ _ hs ht ↦ ⟨laplace_eq_detK hs ht, fredholm_series hs.le ht⟩

end KPZLDP
