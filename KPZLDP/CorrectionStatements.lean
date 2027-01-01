module

public import KPZLDP.Operators

/-! Exact constants in items 3 and 4 of docs/kpz-corrections.pdf.
The other five corrected propositions are already part of the frozen library. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set
namespace KPZLDP

/-- Note 3, (2.23). The cutoff b is √y. The Gaussian integral is on a half-line. -/
def eq2_23Corrected : Prop :=
  ∀ q t b : ℝ, 0 < q → 0 < t → b ∈ Icc 0 (q/4) →
    (∀ x ∈ Icc 0 b, q/2*(b-x)^2 ≤ q/2*(b^2-x^2) ∧
      q/2*(b^2-x^2) ≤ phase q b - phase q x) ∧
    (∫ x in Icc 0 b, exp (t*phase q x)) ≤
      exp (t*phase q b) * (∫ u in Ioi (0 : ℝ), exp (-(q*t/2)*u^2)) ∧
    exp (t*phase q b) * (∫ u in Ioi (0 : ℝ), exp (-(q*t/2)*u^2)) =
      √(π/(2*q*t)) * exp (t*phase q b)

/-- Note 4, (3.5)–(3.6). The trace identity uses the full remainder.
The factor 1/2 appears only after integrating the linear weight. -/
def eq3_5Corrected : Prop :=
  ∀ n : ℕ, ∀ s z t : ℝ, 0 < s → 0 < z → s ≠ z → 0 < t →
    schatten 1 (diffError n s z t) = ENNReal.ofReal (taylorMass 1 n s z t) ∧
    taylorMass 1 n s z t ≤ ((n+2).factorial : ℝ)/2 * scale t * |z-s| *
      (∫ r, airyWeight (n+2) t r)

end KPZLDP
