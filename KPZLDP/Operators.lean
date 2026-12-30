module

public import KPZLDP.Airy
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Integral operators, Schatten norms and trace identities in §§2–4. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real HalfSpaceKPZ.Polymer
open scoped Topology ENNReal InnerProductSpace
namespace KPZLDP

abbrev halfLine := (volume : Measure ℝ).restrict (Ici 0)
abbrev Space := Lp ℂ 2 halfLine
abbrev Op := Space →L[ℂ] Space
abbrev ONB := HilbertBasis ℕ ℂ Space

/-- An actual bounded operator represented by a kernel, with row integrability. -/
def Represents (k : ℝ → ℝ → ℂ) (T : Op) : Prop :=
  ∀ f : Space, ∀ᵐ x ∂halfLine, Integrable (fun y ↦ k x y * f y) halfLine ∧
    T f x = ∫ y, k x y * f y ∂halfLine

/-- Approximation numbers. On compact Hilbert-space operators these are the
singular values in decreasing order, indexed from zero. -/
def singular (T : Op) (n : ℕ) : ℝ :=
  sInf {r | ∃ S : Op, r = ‖T - S‖ ∧ ∃ v : Fin n → Space,
    ∀ f, S f ∈ Submodule.span ℂ (range v)}

def TraceClass (T : Op) : Prop := IsCompactOperator T ∧ Summable (singular T)

def schatten (u : ℝ≥0∞) (T : Op) : ℝ≥0∞ :=
  if u = ⊤ then ENNReal.ofReal ‖T‖ else
    (∑' j, ENNReal.ofReal (singular T j) ^ u.toReal) ^ u.toReal⁻¹

def HasTrace (T : Op) (z : ℂ) : Prop :=
  Nonempty ONB ∧ ∀ e : ONB, HasSum (fun i ↦ ⟪e i, T (e i)⟫_ℂ) z

def gramKernel (J : ℝ → ℝ → ℂ) (x y : ℝ) :=
  ∫ r, star (J r x) * J r y

/-- The product measure is ordered (r,y). -/
def lemma2_1 : Prop :=
  ∀ J : ℝ → ℝ → ℂ, MemLp (Function.uncurry J) 2 (volume.prod halfLine) →
    let a := ∫ y, (∫ r, ‖J r y‖ ^ 2) ∂halfLine
    ∃ T : Op, Represents (gramKernel J) T ∧ T.IsPositive ∧ TraceClass T ∧
      HasTrace T a ∧ schatten 1 T = ENNReal.ofReal a

/-- (1.11), using the real-Laplace normalization from hskpz_bulk. -/
def kernel (s t : ℝ) := airyRealLaplaceKernel (t ^ (1/3 : ℝ)) s
def v (s t r : ℝ) := s / (s + exp (-r*t))

/-- (3.4) at positive order, continuously extended to the right endpoint s = 0. -/
def vJet (n : ℕ) (s t r : ℝ) : ℝ :=
  if n = 0 then v s t r else
    (-1 : ℝ)^(n-1) * n.factorial * exp (-r*t) / (s + exp (-r*t))^(n+1)

def kernelJet (n : ℕ) (s t x y : ℝ) :=
  if n = 0 then kernel s t x y else
    scale t * ∫ r, airyAi (x + scale t*r) * airyAi (y + scale t*r) * vJet n s t r

def kernelCalculus : Prop :=
  ∀ s t : ℝ, 0 ≤ s → 0 < t →
    (∀ x y : ℝ, kernel s t x y =
      scale t * ∫ r, airyAi (x + scale t*r) * airyAi (y + scale t*r) * v s t r) ∧
    (∀ n : ℕ, ∀ r : ℝ, iteratedDeriv n (fun u ↦ v u t r) s = vJet n s t r)

/-- Choice is used only to name an operator. Its existence and properties are
explicit obligations in kernelOperators and Lemma 3.1. -/
def K (n : ℕ) (s t : ℝ) : Op := by
  classical
  exact if h : ∃ T, Represents (fun x y ↦ kernelJet n s t x y) T then h.choose else 0

def kernelOperators : Prop :=
  ∀ n : ℕ, ∀ s t : ℝ, 0 ≤ s → 0 < t →
    Represents (fun x y ↦ kernelJet n s t x y) (K n s t) ∧ TraceClass (K n s t) ∧
    (((-1 : ℂ)^(n-1)) • K n s t).IsPositive

def diffError (n : ℕ) (s s' t : ℝ) : Op :=
  ((s'-s)⁻¹ : ℝ) • (K n s' t - K n s t) - K (n+1) s t

def lemma3_1 : Prop :=
  kernelOperators ∧ ∀ n : ℕ, ∀ u : ℝ≥0∞, 1 ≤ u → ∀ t s : ℝ, 0 < t → 0 < s →
    Tendsto (fun s' ↦ schatten u (diffError n s s' t)) (𝓝[≠] s) (𝓝 0)

/-- The Taylor integral remainder with denominator d(s'-s).
The paper uses d=2 in (3.5). Integration of the second derivative gives d=1. -/
def taylorMass (d : ℝ) (n : ℕ) (s s' t : ℝ) :=
  scale t * ∫ r : ℝ, ∫ x in Ici (0 : ℝ), ∫ σ in Ioo (min s s') (max s s'),
    airyAi (x + scale t*r)^2 * |(s'-σ)/(d*(s'-s))*vJet (n+2) σ t r|

def taylorEstimate (d : ℝ) : Prop :=
  ∀ n : ℕ, ∀ s s' t : ℝ, 0 < s → 0 < s' → s ≠ s' → 0 < t →
    schatten 1 (diffError n s s' t) = ENNReal.ofReal (taylorMass d n s s' t) ∧
    taylorMass d n s s' t ≤
      ((n+2).factorial : ℝ)/d * scale t * |s'-s| * (∫ r, airyWeight (n+2) t r)

def eq3_5Printed : Prop := taylorEstimate 2
def integralRemainder : Prop := taylorEstimate 1

def trK (n : ℕ) (s t : ℝ) := ∫ x, kernelJet n s t x x ∂halfLine

/-- (3.7)–(3.8) and the diagonal trace formula. Right derivatives at zero. -/
def traceFormulas : Prop :=
  ∀ n : ℕ, ∀ s t : ℝ, 0 ≤ s → 0 < t →
    HasTrace (K n s t) (trK n s t) ∧
    Integrable (fun x ↦ kernelJet n s t x x) halfLine ∧
    iteratedDerivWithin n (fun u ↦ trK 0 u t) (Ici 0) s = trK n s t ∧
    trK n s t = scale t * ∫ r, vJet n s t r * Φ (scale t*r)

def laplaceParam (t : ℝ) (σ : ℝ≥0∞) := if σ = ⊤ then 0 else exp (-t*σ.toReal)
def traceEnvelope (t : ℝ) (σ : ℝ≥0∞) :=
  if σ = ⊤ then 0 else exp (t*peakTo 1 σ - t*σ.toReal)

def lemma4_1 : Prop :=
  ∀ t₀ : ℝ, 0 < t₀ → ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ≥0∞, ∀ t : ℝ, t₀ < t →
    ∀ n : ℕ, 0 < n →
      |trK 0 (laplaceParam t σ) t| ≤ C*traceEnvelope t σ ∧
      |trK n (laplaceParam t σ) t| ≤ n.factorial*C*exp (t*peakTo n σ)

def tracePart (t σ : ℝ) (A : Set ℝ) :=
  scale t * ∫ r in A, Φ (scale t*r)/(1 + exp (t*σ-t*r))

def airyTail (y : ℝ) :=
  (2*y^2*airyAi y^2 - 2*y*(deriv airyAi y)^2 - airyAi y*deriv airyAi y)/3

/-- (4.5) as typeset, retaining the logistic factor from (4.3) in I₂. -/
def eq4_5Printed : Prop :=
  ∀ t σ : ℝ, 0 < t → 0 ≤ σ → tracePart t σ (Ioi σ) = ∫ r in Ici (scale t*σ), Φ r

def traceSplit : Prop :=
  ∀ t₀ : ℝ, 0 < t₀ → ∃ C : ℝ, 0 < C ∧ ∀ t σ : ℝ, t₀ ≤ t → 0 ≤ σ →
    trK 0 (exp (-t*σ)) t = tracePart t σ (Iic σ) + tracePart t σ (Ioi σ) ∧
    tracePart t σ (Iic σ) ≤ C*exp (t*phase 1 (min (√σ) (1/2)) - t*σ) ∧
    tracePart t σ (Ioi σ) ≤ (∫ r in Ici (scale t*σ), Φ r) ∧
    (∫ r in Ici (scale t*σ), Φ r) = airyTail (scale t*σ) ∧
    airyTail (scale t*σ) ≤ C*exp (-(4/3)*(scale t*σ)^(3/2 : ℝ))

end KPZLDP
