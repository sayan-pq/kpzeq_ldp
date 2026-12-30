module

public import KPZLDP.Wedge
public import HalfSpaceKPZ.Polymer.AiryCrossover

/-! The full-space crossover determinant in the Laplace coordinates of (1.10). -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

open HalfSpaceKPZ.Polymer

theorem crossover_shift (κ b x y : ℝ) :
    airyCrossoverKernel κ (x+b) (y+b) = airyRealLaplaceKernel κ (exp (-κ*b)) x y := by
  unfold airyCrossoverKernel airyRealLaplaceKernel
  rw [← integral_sub_right_eq_self _ b]
  apply integral_congr_ae
  refine Eventually.of_forall fun r ↦ ?_
  dsimp only [airyCrossoverWeight]
  rw [show x+b+(r-b) = x+r by ring, show y+b+(r-b) = y+r by ring,
    show -κ*(r-b) = -κ*r - -κ*b by ring, exp_sub]
  field_simp

theorem crossover_det (κ b : ℝ) :
    gramFredholmDet (volume.restrict (Ioi b)) (airyCrossoverKernel κ) =
      gramFredholmDet halfLine (airyRealLaplaceKernel κ (exp (-κ*b))) := by
  have h : MeasurePreserving (fun x : ℝ ↦ x+b) halfLine (volume.restrict (Ioi b)) := by
    rw [Measure.restrict_congr_set Ioi_ae_eq_Ici]
    have hm := (measurePreserving_add_right volume b).restrict_preimage_emb
      (Homeomorph.addRight b).measurableEmbedding (Ici b)
    rwa [show (fun x ↦ x+b) ⁻¹' Ici b = Ici 0 by ext; simp] at hm
  unfold gramFredholmDet
  apply tsum_congr
  intro n
  have hp := measurePreserving_pi (fun _ : Fin n ↦ halfLine)
    (fun _ ↦ volume.restrict (Ioi b)) (fun _ ↦ h)
  unfold fredholmTerm
  rw [← hp.integral_comp (Homeomorph.addRight (fun _ : Fin n ↦ b)).measurableEmbedding]
  simp only [crossover_shift]

end KPZLDP
