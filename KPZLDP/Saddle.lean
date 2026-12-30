module

public import KPZLDP.AiryCentral
public import KPZLDP.ExteriorSeries

/-! Combine the three region estimates with a single uniform constant. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

theorem saddleEstimates_of_bounds (ha : airyBounds) : saddleEstimates := by
  intro t₀ q₀ ht₀ hq₀
  obtain ⟨A,hA,h⟩ := ha
  let D := 8 + 2/(scale t₀*q₀^2)
  let ρ := q₀/4
  let d := min 1 (ρ*√(q₀*t₀))
  have hs₀ := scale_pos ht₀
  have hD : 0 < D := by dsimp [D]; positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  let L := A*D/(exp (-D)*d)
  let U := A*D*√(π*D)
  let G := A*Gamma (3/2)
  let C := A+D+L+U+G
  have hL : 0 < L := by unfold L; positivity
  have hU : 0 < U := by unfold U; positivity
  have hG : 0 < G := by unfold G; positivity
  have hC : 0 < C := by unfold C; positivity
  have hAC : A ≤ C := by unfold C; linarith
  have hDC : D ≤ C := by unfold C; linarith
  have hLC : L ≤ C := by unfold C; linarith
  have hUC : U ≤ C := by unfold C; linarith
  have hGC : G ≤ C := by unfold C; linarith
  refine ⟨C,hC,?_⟩
  intro t q ht hq
  have ht' := ht₀.trans_le ht
  have hq' := hq₀.trans_le hq
  have hs := scale_pos ht'
  have hc (r : ℝ) (hr : 0 ≤ r) :=
    positive_weight_comparison ht' hr q (h _ (mul_nonneg hs.le hr)).2
  have hc' (r : ℝ) (hr : 0 ≤ r) := (hc r hr).enlarge hA hAC (by positivity)
  obtain ⟨h₁,hleft,hleft'⟩ := negative_region hq' ht' (fun y hy ↦ (h y hy).1.2)
  obtain ⟨h₂,haway,haway'⟩ := outer_region hq' ht' hρ (by unfold ρ;linarith) hC
    (fun r hr ↦ (hc' r hr).2)
  obtain ⟨hl,hu⟩ := central_region ht₀ hq₀ ht hq hA (D := D) le_rfl hd
    (min_le_left _ _) (min_le_right _ _) hc
  have hscale : 0 ≤ airyScale q t := by unfold airyScale; positivity
  refine ⟨saddle_split h₁ h₂,hc',fun _ hx ↦ saddle_density_bounds ht₀ hq₀ ht hq hDC hx,
    ⟨(div_le_div_of_nonneg_left hscale hL hLC).trans hl,
      hu.trans (mul_le_mul_of_nonneg_right hUC hscale)⟩,
    integral_nonneg (airyWeight_nonneg _ _), ⟨A,hA,hleft,?_⟩,
    integral_nonneg (airyWeight_nonneg _ _),haway,haway'⟩
  apply hleft'.trans_le
  change G*q^(-3/2 : ℝ)*t^(-7/6 : ℝ) + _ ≤ _
  gcongr

theorem main_of_operator_inputs (hf : fredholmInput) (ha : airyBounds)
    (ht : traceFormulas) (hw : wedgeExpansion) (hj : lemma4_4) (hs : spectralExpansion) :
    theorem1_2 :=
  main_of_analytic_inputs hf ha (saddleEstimates_of_bounds ha) ht hw hj hs

end KPZLDP
