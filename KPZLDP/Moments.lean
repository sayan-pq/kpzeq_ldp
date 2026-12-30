module

public import KPZLDP.Fredholm

/-! Moment expansion, truncation and leading term. The letters A, Ahat, Atilde and B follow §5. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real HalfSpaceKPZ.Polymer
open scoped Topology ENNReal
namespace KPZLDP

def order (p : ℝ) := ⌊p⌋₊ + 1
def frac (p : ℝ) := p - ⌊p⌋₊
def gammaFactor (p : ℝ) := Gamma (1 - frac p)
def kappa (p : ℝ) := min (1/6) (p^3/16)
def weight (p s : ℝ) := s ^ (-frac p)

/-- (2.2), with n = floor(p)+1 even at positive integer p. -/
def B₁ (p t : ℝ) := (gammaFactor p)⁻¹ *
  ∫ s in Ioi 1, weight p s * dampedMoment P (U t) (order p) s

def truncated (p : ℝ) (f : ℝ → ℝ) :=
  ((-1 : ℝ)^(order p) / gammaFactor p) * ∫ s in Ioo 0 1, weight p s * f s

def truncation : Prop :=
  ∀ p t : ℝ, 0 < p → 0 < t →
    moment p t = truncated p (iteratedDeriv (order p) (laplace P (U t))) + B₁ p t

def firstError : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ p t : ℝ, 0 < p → 0 < t →
    0 ≤ B₁ p t ∧ |B₁ p t| ≤ C*p⁻¹*(order p : ℝ)^(order p)

def derivativeSeries (p t s : ℝ) :=
  ∑' j, (-1 : ℝ)^(j+1) * wedgeJet (j+1) (order p) s t

def differentiatedExpansion : Prop :=
  ∀ p t : ℝ, 0 < p → 0 < t →
    truncated p (iteratedDeriv (order p) (laplace P (U t))) =
      truncated p (iteratedDeriv (order p) (series t)) ∧
    truncated p (iteratedDeriv (order p) (series t)) = truncated p (derivativeSeries p t)

/-- (2.5), (3.10). The integrals use interior derivatives, since endpoints are null. -/
def leadingOn (p t : ℝ) (D : Set ℝ) :=
  ((-1 : ℝ)^(order p+1) / gammaFactor p) *
    ∫ s in D, weight p s * iteratedDeriv (order p) (fun u ↦ trK 0 u t) s
def Atilde (p t : ℝ) := leadingOn p t (Ioo 0 1)
def A (p t : ℝ) := leadingOn p t (Ioi 0)
def Ahat (p t : ℝ) := leadingOn p t (Ioi 1)

def BL (p t : ℝ) (L : ℕ) :=
  ((-1 : ℝ)^(order p+L) / gammaFactor p) *
    ∫ s in Ioo 0 1, weight p s * wedgeJet L (order p) s t
def higher (p t : ℝ) (j : ℕ) := BL p t (j+2)
def B (p t : ℝ) := -Ahat p t + (B₁ p t + ∑' j, higher p t j)

def leadingSplit : Prop :=
  ∀ p t : ℝ, 0 < p → 0 < t → Atilde p t = A p t - Ahat p t

def phiDensity (p t s r : ℝ) :=
  (order p).factorial * scale t / gammaFactor p * weight p s *
    (exp (-r*t)*Φ (scale t*r) / (s+exp (-r*t))^(order p+1))
def phi (p t s : ℝ) := ∫ r, phiDensity p t s r

def betaIntegral : Prop :=
  ∀ n : ℕ, 0 < n → ∀ α : ℝ, α ∈ Ico 0 1 → ∀ r t : ℝ, 0 < t →
    let factor := exp ((n+α)*r*t)
    let I := ∫ s in Ioi (0 : ℝ), s ^ (-α) / (s + exp (-r*t))^(n+1)
    I = factor * (∫ v in Ioo (0 : ℝ) 1, v^(-α)*(1-v)^((n : ℝ)-1+α)) ∧
    I = factor * (Gamma (1-α) * Gamma (n+α) / n.factorial)

def leadingIntegral : Prop :=
  ∀ p t : ℝ, 0 < p → 0 < t →
    IntegrableOn (phi p t) (Ioi 0) ∧
    A p t = (∫ s in Ioi 0, phi p t s) ∧ Ahat p t = (∫ s in Ioi 1, phi p t s) ∧
    A p t = scale t * Gamma (p+1) * (∫ r, airyWeight p t r)

def A₁ (p t : ℝ) := ∫ r in Iic (0 : ℝ), ∫ s in Ioi (0 : ℝ), phiDensity p t s r
def A₂ (p t : ℝ) := ∫ r in Ici (0 : ℝ), ∫ s in Ioi (1 : ℝ), phiDensity p t s r

def leadingTail : Prop :=
  ∀ t₀ p₀ : ℝ, 0 < t₀ → 0 < p₀ → ∃ C : ℝ, 0 < C ∧
    ∀ t p : ℝ, t₀ ≤ t → p₀ ≤ p →
      let n := order p
      let J := (n.factorial : ℝ)*scale t / gammaFactor p *
        (∫ s in Ioi (1 : ℝ), s ^ (-1-(n : ℝ))) * (∫ r in Ici (0 : ℝ), exp (-r*t))
      0 ≤ Ahat p t ∧ Ahat p t ≤ A₁ p t + A₂ p t ∧
      A₁ p t = scale t * Gamma (p+1) * leftPart p t ∧
      A₁ p t ≤ t^(-1/6 : ℝ) * Gamma (p+1) * C ∧
      A₂ p t ≤ C*J ∧ J ≤ (n-1).factorial * t^(-1/3 : ℝ) ∧
      A₂ p t ≤ C*t^(-1/3 : ℝ)*Gamma (p+1)

def mainScale (p t : ℝ) := p^(-3/2 : ℝ)*Gamma (p+1)*t^(-1/2 : ℝ)*exp (p^3*t/12)
def errorScale (p t : ℝ) := t^(1/2 : ℝ)*exp (p^3*t/12-kappa p*t)
def errorBound (C p t : ℝ) :=
  let n := order p
  (n : ℝ)*(n.factorial : ℝ)^2*(n*C)^n*errorScale p t

def proposition3_2 : Prop :=
  ∀ t₀ p₀ : ℝ, 0 < t₀ → 0 < p₀ → ∃ C : ℝ, 0 < C ∧
    ∀ t p : ℝ, t₀ ≤ t → p₀ ≤ p →
      comparable C (A p t) (mainScale p t) ∧ |Ahat p t| ≤ Gamma (p+1)*C

/-- Absolute integrability for interchanging the L-series and the weighted s-integral.
An absolute bound on the integrated terms alone would not justify this step. -/
def weightedSummability : Prop :=
  ∀ p t : ℝ, 0 < p → 0 < t →
    let f := fun (j : ℕ) (s : ℝ) ↦ weight p s * wedgeJet (j+2) (order p) s t
    (∀ j, IntegrableOn (f j) (Ioo 0 1)) ∧
    Summable (fun j ↦ ∫ s in Ioo (0 : ℝ) 1, |f j s|)

def integratedSeries : Prop :=
  ∀ p t : ℝ, 0 < p → 0 < t →
    HasSum (higher p t) (truncated p (derivativeSeries p t) - Atilde p t)

def decomposition : Prop :=
  ∀ p t : ℝ, 0 < p → 0 < t → moment p t = A p t + B p t

/-- Theorem 1.2(a)*, including the common uniform constant in (1.8) and (1.9). -/
def theorem1_2aStar : Prop :=
  decomposition ∧ ∀ t₀ p₀ : ℝ, 0 < t₀ → 0 < p₀ → ∃ C : ℝ, 0 < C ∧
    ∀ t p : ℝ, t₀ ≤ t → p₀ ≤ p →
      comparable C (A p t) (mainScale p t) ∧ |B p t| ≤ errorBound C p t

theorem decomposition_of_expansion (ht : truncation) (hd : differentiatedExpansion)
    (hi : integratedSeries) (hs : leadingSplit) : decomposition := by
  intro p t hp ht'
  have h := (hi p t hp ht').tsum_eq
  rw [ht p t hp ht', (hd p t hp ht').1, (hd p t hp ht').2, B, h, hs p t hp ht']
  ring

end KPZLDP
