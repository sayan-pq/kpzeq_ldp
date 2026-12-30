module

public import HalfSpaceKPZ.Probability.SHESpatialSymmetry
public import HalfSpaceKPZ.Polymer.ACQRealLaplace
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Tactic.FieldSimp

/-! Das–Tsai, arXiv:1910.09271v2, §1. Time in the limit statements is half the SHE time. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real HalfSpaceKPZ HalfSpaceKPZ.Polymer
open scoped Topology
namespace KPZLDP

abbrev Ω := NoiseTests → ℝ
abbrev P := whiteNoiseLaw

/-- (1.1), (1.3). Positive-time delta-to-point solution from the origin.
The value at nonpositive time is used only to totalize real functions for filters. -/
def Z (t x : ℝ) (ω : Ω) : ℝ :=
  if h : 0 < t then fullSHEKernel 0 0 t x h ω else 0

/-- The full-line Itô equation with a delta source, in ordered Wiener chaos. -/
def mildEquation : Prop :=
  ∀ (t x : ℝ) (ht : 0 < t),
    fullSHEKernel 0 0 t x ht = whiteNoiseConst (fullChainKernel (t - 0) 0 x) +
      adaptedChaosItoIntegral (sheConvolutionChaosTests (a := (0, 0)) (b := (x,t))
        (fullSHEKernelBound (t - 0)) ht)

theorem mildEquation_checked : mildEquation :=
  fun t x ht ↦ sheChaosKernel_mild_orderedChaos (a := (0,0)) (b := (x,t))
    (fullSHEKernelBound (t - 0)) ht

def positiveSHE : Prop := ∀ t x : ℝ, 0 < t → ∀ᵐ ω ∂P, 0 < Z t x ω

/-- (1.2) in the paper's Hopf–Cole sense. -/
def H (t x : ℝ) (ω : Ω) := log (Z t x ω)
def V (t : ℝ) (ω : Ω) := H (2*t) 0 ω + t/12
def U (t : ℝ) (ω : Ω) := Z (2*t) 0 ω * exp (t/12)
def moment (p t : ℝ) := ∫ ω, (U t ω) ^ p ∂P
def mgf (p t : ℝ) := ∫ ω, exp (p * V t ω) ∂P
def tail (y t : ℝ) := P.real {ω | t*y ≤ V t ω}
def rate (y : ℝ) := 4/3 * y ^ (3/2 : ℝ)
def growth (p : ℝ) := p^3 / 12

/-- Finite logarithmic rate. The positivity clause prevents log 0 from counting as 0. -/
def LogLimit (f : ℝ → ℝ) (a : ℝ) : Prop :=
  (∀ᶠ t in atTop, 0 < f t) ∧ Tendsto (fun t ↦ log (f t) / t) atTop (𝓝 a)

def finiteMoments : Prop :=
  ∀ p t : ℝ, 0 < p → 0 < t → Integrable (fun ω ↦ U t ω ^ p) P

/-- The introductory GUE fluctuation law at continuity points (the CDF is continuous). -/
def gueLimit : Prop :=
  ∀ z : ℝ, Tendsto (fun t : ℝ ↦ P.real {ω | V t ω / t^(1/3 : ℝ) ≤ z})
    atTop (𝓝 (airyFredholmFunction z))

/-- (1.4) describes the speed without specifying the lower-tail rate. -/
def lowerTailSpeed : Prop :=
  ∃ Φ : ℝ → ℝ, ∀ y : ℝ, y < 0 → 0 < Φ y ∧
    (∀ᶠ t : ℝ in atTop, 0 < P.real {ω | V t ω < t*y}) ∧
    Tendsto (fun t : ℝ ↦ log (P.real {ω | V t ω < t*y}) / t^2) atTop (𝓝 (-Φ y))

def strictUpperTail : Prop :=
  ∀ y : ℝ, 0 < y → LogLimit (fun t ↦ P.real {ω | t*y < V t ω}) (-rate y)

/-- (1.6), both limits. -/
def theorem1_2a : Prop :=
  ∀ p : ℝ, 0 < p → LogLimit (mgf p) (growth p) ∧ LogLimit (moment p) (growth p)

/-- (1.7), including the closed threshold. -/
def theorem1_2b : Prop := ∀ y : ℝ, 0 < y → LogLimit (tail y) (-rate y)

def theorem1_2 : Prop := theorem1_2a ∧ theorem1_2b

def integerMoments : Prop := ∀ n : ℕ, 0 < n → LogLimit (mgf n) (growth n)

theorem integerMoments_of_main (ha : theorem1_2a) : integerMoments :=
  fun n hn ↦ (ha n (by exact_mod_cast hn)).1

def spatialLaw : Prop :=
  ∀ t x : ℝ, 0 < t → P.map (Z (2*t) 0) =
    P.map (fun ω ↦ Z (2*t) x ω * exp (x^2 / (4*t)))

def remark1_3 : Prop :=
  spatialLaw ∧ ∀ x : ℝ, x ≠ 0 →
    (∀ p : ℝ, 0 < p →
      LogLimit (fun t ↦ ∫ ω, exp (p * (H (2*t) x ω + x^2/(4*t) + t/12)) ∂P) (growth p) ∧
      LogLimit (fun t ↦ ∫ ω, (Z (2*t) x ω * exp (x^2/(4*t)) * exp (t/12)) ^ p ∂P)
        (growth p)) ∧
    (∀ y : ℝ, 0 < y →
      LogLimit (fun t ↦ P.real {ω | t*y ≤ H (2*t) x ω + x^2/(4*t) + t/12}) (-rate y))

section Fractional
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) (Y : X → ℝ)
def laplace (s : ℝ) := ∫ ω, exp (-s * Y ω) ∂μ

def dampedMoment (n : ℕ) (s : ℝ) := ∫ ω, Y ω ^ n * exp (-s * Y ω) ∂μ

/-- (1.16) as two equalities, with the existence of the integrals and derivatives. -/
def fractionalIdentity (n : ℕ) (α : ℝ) : Prop :=
  let f := fun s : ℝ ↦ s ^ (-α) * dampedMoment μ Y n s
  let g := fun s : ℝ ↦ s ^ (-α) * iteratedDeriv n (laplace μ Y) s
  let m := ∫ ω, Y ω ^ ((n : ℝ) - 1 + α) ∂μ
  IntegrableOn f (Ioi 0) ∧ IntegrableOn g (Ioi 0) ∧
  ContDiffOn ℝ n (laplace μ Y) (Ioi 0) ∧
  m = (1 / Gamma (1-α)) * ∫ s in Ioi 0, f s ∧
  m = ((-1 : ℝ)^n / Gamma (1-α)) * ∫ s in Ioi 0, g s

/-- The literal claim also covers exponent zero and mass at zero. -/
def lemma1_4 : Prop :=
  ∀ {S : Type*} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
    (X : S → ℝ) (n : ℕ) (α : ℝ), Measurable X → (∀ᵐ ω ∂ν, 0 ≤ X ω) →
    0 < n → Integrable (fun ω ↦ X ω ^ n) ν → α ∈ Ico 0 1 → fractionalIdentity ν X n α

/-- The subcase needed in (2.1), where the target exponent is strictly positive. -/
def fractionalPositive : Prop :=
  ∀ {S : Type*} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
    (X : S → ℝ) (n : ℕ) (α : ℝ), Measurable X → (∀ᵐ ω ∂ν, 0 ≤ X ω) →
    0 < n → Integrable (fun ω ↦ X ω ^ n) ν → α ∈ Ico 0 1 →
    0 < (n : ℝ) - 1 + α → fractionalIdentity ν X n α

end Fractional

end KPZLDP
