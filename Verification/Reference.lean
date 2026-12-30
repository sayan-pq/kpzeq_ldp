module

public import HalfSpaceKPZ.Probability.SHEChaos
public import HalfSpaceKPZ.Polymer.ACQRealLaplace
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! Independent reference for the two main statements of arXiv:1910.09271v2.
Only the upstream SHE and Airy/Fredholm primitives are shared with the implementation. -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Real Set HalfSpaceKPZ HalfSpaceKPZ.Polymer
open scoped Topology

namespace Reference

def z (t : ℝ) (ω : NoiseTests → ℝ) :=
  if h : 0 < 2*t then fullSHEKernel 0 0 (2*t) 0 h ω else 0

def m (p t : ℝ) := ∫ ω, (z t ω * exp (t/12))^p ∂whiteNoiseLaw

def limit (g : ℝ → ℝ) (r : ℝ) :=
  (∀ᶠ t in atTop, 0 < g t) ∧ Tendsto (fun t ↦ log (g t) / t) atTop (𝓝 r)

def main : Prop :=
  (∀ p : ℝ, 0 < p →
    limit (fun t ↦ ∫ ω, exp (p * (log (z t ω) + t/12)) ∂whiteNoiseLaw) (p^3/12) ∧
    limit (m p) (p^3/12)) ∧
  (∀ y : ℝ, 0 < y → limit
    (fun t ↦ whiteNoiseLaw.real {ω | t*y ≤ log (z t ω) + t/12}) (-(4/3*y^(3/2 : ℝ))))

def K (s t : ℝ) := airyRealLaplaceKernel (t^(1/3 : ℝ)) s
def μ := (volume : Measure ℝ).restrict (Ici 0)
def trace (t s : ℝ) := ∫ x, K s t x x ∂μ

def lead (p t a : ℝ) :=
  let n := ⌊p⌋₊+1
  let α := p - ⌊p⌋₊
  ((-1 : ℝ)^(n+1)/Gamma (1-α)) * ∫ s in Ioi a, s^(-α) * iteratedDeriv n (trace t) s

def remainder (p t : ℝ) :=
  let n := ⌊p⌋₊+1
  let α := p - ⌊p⌋₊
  let b := (Gamma (1-α))⁻¹ * ∫ s in Ioi (1 : ℝ), s^(-α) *
    ∫ ω, (z t ω * exp (t/12))^n * exp (-s*(z t ω * exp (t/12))) ∂whiteNoiseLaw
  let term := fun L : ℕ ↦
    ((-1 : ℝ)^(n+L)/Gamma (1-α)) * ∫ s in Ioo (0 : ℝ) 1, s^(-α) *
      iteratedDerivWithin n (fun u ↦ (-1 : ℝ)^L * fredholmTerm μ (K u t) L) (Icc 0 1) s
  (-lead p t 1) + (b + ∑' j, term (j+2))

def refined : Prop :=
  (∀ p t : ℝ, 0 < p → 0 < t → m p t = lead p t 0 + remainder p t) ∧
  ∀ t₀ p₀ : ℝ, 0 < t₀ → 0 < p₀ → ∃ C : ℝ, 0 < C ∧ ∀ t p : ℝ, t₀ ≤ t → p₀ ≤ p →
    let n := ⌊p⌋₊+1
    let M := p^(-3/2 : ℝ)*Gamma (p+1)*t^(-1/2 : ℝ)*exp (p^3*t/12)
    (M/C ≤ lead p t 0 ∧ lead p t 0 ≤ C*M) ∧
    |remainder p t| ≤ (n : ℝ)*(n.factorial : ℝ)^2*(n*C)^n *
      (t^(1/2 : ℝ)*exp (p^3*t/12 - min (1/6) (p^3/16)*t))

end Reference
