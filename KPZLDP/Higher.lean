module

public import KPZLDP.Moments

/-! The higher exterior powers and all five regions of the exponent estimate in §4.2. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real HalfSpaceKPZ.Polymer
open scoped Topology ENNReal
namespace KPZLDP

variable {L n : ℕ}

def productIntegral (p t : ℝ) (m : Orders L n) :=
  (gammaFactor p)⁻¹ * ∫ s in Ioo (0 : ℝ) 1, weight p s * trProduct m s t

/-- Literal (4.19) has the product outside the integral. -/
def eq4_19Printed : Prop :=
  ∀ p t : ℝ, 0 < p → 0 < t → ∀ L : ℕ, 2 ≤ L →
    |BL p t L| ≤ (gammaFactor p)⁻¹ *
      ∑ m ∈ multi L (order p), multinomial m * multiplicity m *
        ∏ i, ∫ s in Ioo (0 : ℝ) 1, weight p s * |trK (m i).val s t|

def integratedBound : Prop :=
  ∀ p t : ℝ, 0 < p → 0 < t → ∀ L : ℕ, 2 ≤ L →
    |BL p t L| ≤ (gammaFactor p)⁻¹ *
      (∫ s in Ioo (0 : ℝ) 1, weight p s * |wedgeJet L (order p) s t|) ∧
    (gammaFactor p)⁻¹ * (∫ s in Ioo (0 : ℝ) 1, weight p s * |wedgeJet L (order p) s t|) ≤
      ∑ m ∈ multi L (order p), multinomial m * multiplicity m * productIntegral p t m

def clipped (q σ : ℝ) := phase q (min (√σ) (q/2))

/-- (4.23), summing over the support instead of first permuting its coordinates. -/
def exponentM (p : ℝ) (m : Orders L n) (σ : ℝ) :=
  let r := (active m).card
  (frac p-L+r-1)*σ + (L-r : ℕ)*clipped 1 σ + ∑ i ∈ active m, clipped (m i).val σ

def transformed (p t : ℝ) (m : Orders L n) (σ : ℝ) :=
  exp (t*σ*frac p) * exp (t*clipped 1 σ - t*σ)^(L-(active m).card) *
    (∏ i ∈ active m, (m i).val.factorial * exp (t*clipped (m i).val σ)) * t*exp (-t*σ)

def exponentialReduction : Prop :=
  ∀ t₀ p₀ : ℝ, 0 < t₀ → 0 < p₀ → ∃ C : ℝ, 0 < C ∧
    ∀ t p : ℝ, t₀ ≤ t → p₀ ≤ p → ∀ L : ℕ, 2 ≤ L → ∀ m ∈ multi L (order p),
      productIntegral p t m ≤ C^L / gammaFactor p * (∫ σ in Ioi 0, transformed p t m σ) ∧
      productIntegral p t m ≤ t*C^L*(order p).factorial / gammaFactor p *
        (∫ σ in Ioi (0 : ℝ), exp (t*exponentM p m σ))

/-- (4.25)–(4.31). Each conditional applies on its own region, with the
boundary 1/4 in case 1 and the boundary n²/4 in cases 4 and 5. -/
def exponentCases : Prop :=
  ∀ p : ℝ, 0 < p → ∀ L : ℕ, 2 ≤ L → ∀ m ∈ multi L (order p),
    ∀ σ : ℝ, 0 ≤ σ →
    let r := (active m).card
    let a := frac p
    let N : ℝ := order p
    let l : ℝ := L
    let M := exponentM p m σ
    (σ ≤ 1/4 → M = p*σ - 4*l/3*σ^(3/2 : ℝ) ∧
      M ≤ p^3/(12*l^2)-p/3*(√σ-p/(2*l))^2) ∧
    (1/4 < σ → 2 ≤ r → M ≤ σ*(a-1) + ∑ i ∈ active m, ((m i).val : ℝ)^3/12) ∧
    (1/4 < σ → 2 ≤ r → M ≤ σ*(a-1) + ((N-1)^3+1)/12) ∧
    (r = 1 → N^2/4 < σ → M = σ*(a-l) + (N^3+l-1)/12) ∧
    (r = 1 → σ ∈ Ioc (1/4) (N^2/4) →
      M = σ*(a-l) + (l-1)/12 + phase N (√σ) ∧
      M = σ*(N+a-l) + (l-1)/12 - 4/3*σ^(3/2 : ℝ) ∧
      (l < p → M ≤ (p-l+1)^3/12 + (l-1)/12 - 1/3*(√σ-(p-l+1)/2)^2) ∧
      (p ≤ l → M ≤ (3*p-2*l)/12 - (√σ-1/2)^2))

def exponentGaps : Prop :=
  ∀ p : ℝ, 0 < p → ∀ L : ℕ, 2 ≤ L →
    let l : ℝ := L
    let N : ℝ := order p
    let a := frac p
    p^3/(12*l^2) ≤ growth p - p^3/16 ∧
    (2 ≤ N → ((N-1)^3+1)/12-(1-a)/4 ≤ growth p-1/6) ∧
    (N^3+l-1)/12-N^2*(l-a)/4 ≤ growth p-1/6 ∧
    (l < p → ((p-l+1)^3+l-1)/12 ≤ growth p-1/2) ∧
    (3*p-2*l)/12 ≤ growth p-1/6

def proposition4_6 : Prop :=
  ∀ t₀ p₀ : ℝ, 0 < t₀ → 0 < p₀ → ∃ C : ℝ, 0 < C ∧
    ∀ t p : ℝ, t₀ < t → p₀ ≤ p → ∀ L : ℕ, 2 ≤ L → ∀ m ∈ multi L (order p),
      IntegrableOn (fun s ↦ weight p s * trProduct m s t) (Ioo 0 1) ∧
      productIntegral p t m ≤ (order p : ℝ)*(order p).factorial*C^L*errorScale p t

def combinatorialFactor (n : ℕ) (C : ℝ) (j : ℕ) :=
  let L := j+2
  (L : ℝ)^n * C^L / (L-n).factorial

def multinomialSum : Prop :=
  ∀ L n : ℕ, 2 ≤ L → 0 < n →
    (∑ m ∈ multi L n, multinomial m) = (L : ℝ)^n ∧
    ∀ m ∈ multi L n, multiplicity m ≤ (n.factorial : ℝ) / (L-n).factorial

def summationBound : Prop :=
  ∀ C : ℝ, 0 < C → ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 0 < n →
    Summable (combinatorialFactor n C) ∧ (∑' j, combinatorialFactor n C j) ≤ (n*D)^n

def higherSeriesBound : Prop :=
  ∀ t₀ p₀ : ℝ, 0 < t₀ → 0 < p₀ → ∃ C : ℝ, 0 < C ∧
    ∀ t p : ℝ, t₀ < t → p₀ ≤ p →
      let n := order p
      Summable (fun j ↦ |higher p t j|) ∧
      (∑' j, |higher p t j|) ≤ (n : ℝ)*(n.factorial : ℝ)^2*errorScale p t *
        (∑' j, combinatorialFactor n C j)

def proposition4_7 : Prop :=
  ∀ t₀ p₀ : ℝ, 0 < t₀ → 0 < p₀ → ∃ C : ℝ, 0 < C ∧
    ∀ t p : ℝ, t₀ < t → p₀ ≤ p →
      Summable (fun j ↦ |higher p t j|) ∧ (∑' j, |higher p t j|) ≤ errorBound C p t

end KPZLDP
