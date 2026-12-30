module

public import HalfSpaceKPZ.Polymer.ACQRealLaplace
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! The Airy integral estimates of §2, including the two cutoffs in Lemma 2.3. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set HalfSpaceKPZ.Polymer
open scoped ENNReal
namespace KPZLDP

def comparable (C a b : ℝ) := b / C ≤ a ∧ a ≤ C*b

/-- (2.7), distinct from the KPZ rate function. -/
def Φ (y : ℝ) := ∫ x in Ici y, airyAi x ^ 2

def airyPrimitive : Prop :=
  ∀ y : ℝ, IntegrableOn (fun x ↦ airyAi x ^ 2) (Ici y) ∧
    Φ y = (deriv airyAi y)^2 - y * airyAi y ^ 2

def airyBounds : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 0 ≤ y →
    comparable C (Φ (-y)) (√|y| + 1) ∧
    comparable C (Φ y) (exp (-(4/3) * y^(3/2 : ℝ)) / (y+1))

def phase (q x : ℝ) := q*x^2 - 4/3*x^3
def phasePeak : Prop :=
  ∀ q : ℝ, 0 < q → StrictMonoOn (phase q) (Icc 0 (q/2)) ∧
    StrictAntiOn (phase q) (Ici (q/2)) ∧ phase q (q/2) = q^3/12

theorem phasePeak_checked : phasePeak := by
  intro q hq
  have diff (x y : ℝ) : phase q y - phase q x =
      (y-x) * ((q-2*y)*(x+y) + (2/3)*(y-x)*(y+2*x)) := by
    unfold phase
    ring
  refine ⟨?_, ?_, by unfold phase; ring⟩
  · intro x hx y hy hxy
    apply sub_pos.mp
    rw [diff]
    have hx' := hx.1
    have hy' : 0 < y := hx'.trans_lt hxy
    have h := sub_pos.mpr hxy
    have : 0 ≤ q-2*y := by linarith [hy.2]
    positivity
  · intro x hx y _ hxy
    have hx' : 0 < x := lt_of_lt_of_le (by positivity) hx
    have hy : 0 < y := hx'.trans hxy
    have h := sub_pos.mpr hxy
    have : 0 ≤ 2*x-q := by linarith [mem_Ici.mp hx]
    apply sub_pos.mp
    rw [show phase q x - phase q y =
      (y-x) * ((2*x-q)*(x+y) + (2/3)*(y-x)*(x+2*y)) by unfold phase; ring]
    positivity

def scale (t : ℝ) := t ^ (2/3 : ℝ)
def airyWeight (q t r : ℝ) := exp (q*r*t) * Φ (scale t*r)
def airyScale (q t : ℝ) := t ^ (-7/6 : ℝ) * q ^ (-3/2 : ℝ) * exp (q^3*t/12)

def lemma2_2 : Prop :=
  ∀ t₀ q₀ : ℝ, 0 < t₀ → 0 < q₀ → ∃ C : ℝ, 0 < C ∧
    ∀ t q : ℝ, t₀ ≤ t → q₀ ≤ q → Integrable (airyWeight q t) ∧
      comparable C (∫ r, airyWeight q t r) (airyScale q t)

/-- (2.13)–(2.19). The radius depends only on the lower cutoff for q. -/
def saddleWindow (q ρ : ℝ) := Icc ((q/2-ρ)^2) ((q/2+ρ)^2)
def nearSaddle (q t ρ : ℝ) := ∫ r in saddleWindow q ρ, airyWeight q t r
def leftPart (q t : ℝ) := ∫ r in Iio 0, airyWeight q t r
def awaySaddle (q t ρ : ℝ) := ∫ r in Ici 0 \ saddleWindow q ρ, airyWeight q t r
def saddleDensity (q t x : ℝ) :=
  2*(x+q/2)*exp (-t*x^2*(4/3*x+q))/(1+scale t*(x+q/2)^2)

def saddleEstimates : Prop :=
  ∀ t₀ q₀ : ℝ, 0 < t₀ → 0 < q₀ → ∃ C : ℝ, 0 < C ∧
    ∀ t q : ℝ, t₀ ≤ t → q₀ ≤ q →
    let ρ := q₀/4
    (∫ r, airyWeight q t r) = nearSaddle q t ρ + leftPart q t + awaySaddle q t ρ ∧
    (∀ r : ℝ, 0 ≤ r →
      comparable C (airyWeight q t r) (exp (t*phase q (√r))/(1+scale t*r))) ∧
    (∀ x ∈ Icc (-ρ) ρ, exp (-C*q*t*x^2)/(C*scale t*q) ≤ saddleDensity q t x ∧
      saddleDensity q t x ≤ C/(scale t*q)*exp (-(1/C)*q*t*x^2)) ∧
    comparable C (nearSaddle q t ρ) (airyScale q t) ∧
    0 ≤ leftPart q t ∧
    (∃ D : ℝ, 0 < D ∧ leftPart q t ≤ D * (∫ r in Iio 0, exp (q*r*t)*(√(scale t*|r|)+1)) ∧
      D * (∫ r in Iio 0, exp (q*r*t)*(√(scale t*|r|)+1)) ≤
        C*q^(-3/2 : ℝ)*t^(-7/6 : ℝ) + C*q⁻¹*t⁻¹) ∧
    0 ≤ awaySaddle q t ρ ∧
    awaySaddle q t ρ ≤ C * exp (q^3*t/12) * (∫ x in Ici 0 \ Icc (q/2-ρ) (q/2+ρ),
      2*x*exp (-(t/3)*(x-q/2)^2*(4*x+q))/(1+scale t*x^2)) ∧
    awaySaddle q t ρ ≤ C*exp (q^3*t/12)*t^(-4/3 : ℝ)*ρ⁻¹^2*exp (-(q*t*ρ^2)/3)

def peakTo (q : ℝ) (y : ℝ≥0∞) :=
  phase q (if y = ⊤ then q/2 else min (√y.toReal) (q/2))

def below (y : ℝ≥0∞) : Set ℝ := if y = ⊤ then univ else Iic y.toReal

def lemma2_3 : Prop :=
  ∀ t₀ q₀ : ℝ, 0 < t₀ → 0 < q₀ → ∃ C : ℝ, 0 < C ∧
    ∀ t q : ℝ, t₀ ≤ t → q₀ ≤ q → ∀ y : ℝ≥0∞,
      IntegrableOn (airyWeight q t) (below y) ∧
      (∫ r in below y, airyWeight q t r) ≤ C*t^(-5/6 : ℝ)*exp (t*peakTo q y)

/-- (2.21)–(2.22), with b = √y. -/
def truncatedSaddle : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ q t b : ℝ, 0 < q → 0 < t → b ∈ Icc 0 (q/2) →
    let I := ∫ r in Icc 0 (b^2), exp (t*phase q (√r))/(1+scale t*r)
    (∫ r in Icc 0 (b^2), airyWeight q t r) ≤ C*I ∧
    I = (∫ x in Icc 0 b, 2*x*exp (t*phase q x)/(1+scale t*x^2)) ∧
    I ≤ t^(-1/3 : ℝ) * (∫ x in Icc 0 b, exp (t*phase q x)) ∧
    (b ≤ q/4 → ∀ x ∈ Icc 0 b, ∃ z ∈ Icc x b,
      phase q b - phase q x = deriv (phase q) z * (b-x) ∧
      phase q b - phase q x ≤ q^2/4 * (b-x))

/-- (2.23) as printed. The preceding mean-value estimate gives the reverse first
inequality. This display is excluded from the repaired route. -/
def eq2_23Printed : Prop :=
  ∀ q t b : ℝ, 0 < q → 0 < t → b ∈ Icc 0 (q/4) →
    let f := fun x ↦ exp (t*phase q b - q^2*t/4*(b-x))
    (∫ x in Icc 0 b, exp (t*phase q x)) ≤ (∫ x in Icc 0 b, f x) ∧
    (∫ x in Icc 0 b, f x) ≤ (∫ x in Iic b, f x) ∧
    (∫ x in Iic b, f x) ≤ 4/(q^2*t)*exp (t*phase q b)

/-- The quadratic gap in (2.24) works on both regions, including the one in (2.23). -/
def phaseGap : Prop :=
  ∀ q b x : ℝ, 0 ≤ x → x ≤ b → b ≤ q/2 →
    q/6 * (b-x)^2 ≤ phase q b - phase q x

theorem phaseGap_checked : phaseGap := by
  intro q b x hx hxb hb
  have hq : 0 ≤ q-2*b := by linarith
  have h : 0 ≤ b-x := sub_nonneg.mpr hxb
  have hb' := hx.trans hxb
  apply sub_nonneg.mp
  rw [show phase q b - phase q x - q/6*(b-x)^2 =
    (b-x) * ((q-2*b)*(5*b+7*x)/6 + (b-x)*(b+4*x)/3) by unfold phase; ring]
  positivity

def gaussianCutoff : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ q t b : ℝ, 0 < q → 0 < t → b ∈ Icc 0 (q/2) →
    let f := fun x ↦ exp (t*phase q b - q*t/6*(b-x)^2)
    (∫ x in Icc 0 b, exp (t*phase q x)) ≤ (∫ x in Icc 0 b, f x) ∧
    (∫ x in Icc 0 b, f x) ≤ (∫ x in Iic b, f x) ∧
    (∫ x in Iic b, f x) ≤ √(C/(q*t))*exp (t*phase q b)

end KPZLDP
