module

public import KPZLDP.Model
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Section 5. The tilted law is given by its density on the original noise space. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real HalfSpaceKPZ.Polymer
open scoped Topology ENNReal
namespace KPZLDP

/-- Eventual exponential bounds express limsup and liminf, also at zero mass. -/
def UpperRate (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ t : ℝ in atTop, f t ≤ exp ((a+δ)*t)
def LowerRate (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ t : ℝ in atTop, exp ((a-δ)*t) ≤ f t

def markovBound : Prop :=
  ∀ y p t : ℝ, 0 < y → 0 < p → 0 < t → tail y t ≤ exp (-p*y*t) * mgf p t

def eq5_1 : Prop :=
  ∀ y p : ℝ, 0 < y → 0 < p → UpperRate (tail y) (-p*y + growth p)

def legendre : Prop :=
  ∀ y : ℝ, 0 < y → IsLeast ((fun p ↦ -p*y + growth p) '' Ioi 0) (-rate y)

def ldpUpper : Prop := ∀ y : ℝ, 0 < y → UpperRate (tail y) (-rate y)

def saddle (y ε : ℝ) := 2*√(y+ε)

def tiltedIntegral (q t : ℝ) (f : ℝ → ℝ) :=
  (∫ ω, f (V t ω) * exp (q*V t ω) ∂P) / mgf q t

def tilted (q t : ℝ) (D : Set ℝ) := tiltedIntegral q t (D.indicator (fun _ ↦ 1))
def window (y ε t : ℝ) := tilted (saddle y ε) t (Icc (t*y) (t*(y+2*ε)))

def eq5_2 : Prop :=
  ∀ y ε t : ℝ, 0 < y → 0 < ε → 0 < t →
    let q := saddle y ε;
    tail y t = tiltedIntegral q t ((Ici (t*y)).indicator (fun v ↦ exp (-q*v))) * mgf q t ∧
    exp (-t*q*(y+2*ε)) * mgf q t * window y ε t ≤ tail y t

def tiltedTails : Prop :=
  ∀ y ε t : ℝ, 0 < y → 0 < ε → 0 < t →
    let q := saddle y ε;
    ∀ z ∈ Ioo 0 q,
      tilted q t (Iio (t*y)) ≤ exp (z*t*y) * tiltedIntegral q t (fun v ↦ exp (-z*v)) ∧
      tiltedIntegral q t (fun v ↦ exp (-z*v)) = mgf (q-z) t / mgf q t ∧
      tilted q t (Ioi (t*(y+2*ε))) ≤
        exp (-z*t*(y+2*ε)) * tiltedIntegral q t (fun v ↦ exp (z*v)) ∧
      tiltedIntegral q t (fun v ↦ exp (z*v)) = mgf (q+z) t / mgf q t

def leftExponent (y ε z : ℝ) :=
  let q := saddle y ε;
  y*z + growth (q-z) - growth q
def rightExponent (y ε z : ℝ) :=
  let q := saddle y ε;
  -(y+2*ε)*z + growth (q+z) - growth q

def eq5_3 : Prop :=
  ∀ y ε : ℝ, 0 < y → 0 < ε → ∀ z ∈ Ioo 0 (saddle y ε),
    UpperRate (fun t ↦ tilted (saddle y ε) t (Iio (t*y))) (leftExponent y ε z)

def eq5_4 : Prop :=
  ∀ y ε : ℝ, 0 < y → 0 < ε → ∀ z ∈ Ioo 0 (saddle y ε),
    UpperRate (fun t ↦ tilted (saddle y ε) t (Ioi (t*(y+2*ε)))) (rightExponent y ε z)

def negativeExponents : Prop :=
  ∀ y ε : ℝ, 0 < y → 0 < ε → ∃ z ∈ Ioo 0 (saddle y ε),
    leftExponent y ε z < 0 ∧ rightExponent y ε z < 0

def tiltedConcentration : Prop :=
  ∀ y ε : ℝ, 0 < y → 0 < ε → Tendsto (window y ε) atTop (𝓝 1)

def lowerWithSlack : Prop :=
  ∀ y ε : ℝ, 0 < y → 0 < ε →
    let q := saddle y ε;
    -q*(y+2*ε) + growth q = -rate (y+ε) - 2*ε*√(y+ε) ∧
    LowerRate (tail y) (-q*(y+2*ε) + growth q)

def ldpLower : Prop := ∀ y : ℝ, 0 < y → LowerRate (tail y) (-rate y)

theorem LogLimit.of_bounds {f : ℝ → ℝ} {a : ℝ} (hu : UpperRate f a)
    (hl : LowerRate f a) : LogLimit f a := by
  have pos : ∀ᶠ t in atTop, 0 < f t :=
    (hl 1 one_pos).mono fun _ h ↦ (exp_pos _).trans_le h
  refine ⟨pos, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [hu (ε/2) (half_pos hε), hl (ε/2) (half_pos hε),
    pos, eventually_gt_atTop (0 : ℝ)] with t hi lo hp ht
  have hu' := (div_le_iff₀ ht).mpr ((log_le_iff_le_exp hp).mpr hi)
  have hl' := (le_div_iff₀ ht).mpr ((le_log_iff_exp_le hp).mpr lo)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem limit_of_bounds (hu : ldpUpper) (hl : ldpLower) : theorem1_2b :=
  fun y hy ↦ LogLimit.of_bounds (hu y hy) (hl y hy)

end KPZLDP
