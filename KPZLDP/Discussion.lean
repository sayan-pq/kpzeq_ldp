module

public import KPZLDP.Fredholm
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

/-! Introductory examples, the variational obstruction, and the conjectural remark in §2. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real HalfSpaceKPZ.Polymer
open scoped Topology ENNReal
namespace KPZLDP

open ProbabilityTheory

/-- The Gaussian directed polymer cited in Remark 1.1, in the one-dimensional
simple random walk normalization with site weights at times 0,...,N-1. -/
def walkSite {N : ℕ} (w : Fin N → Bool) (j : Fin N) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ i < j), if w i then 1 else -1

def polymer {S : Type*} (W : ℕ × ℤ → S → ℝ) (N : ℕ) (η : S) :=
  (2 : ℝ)⁻¹^N * ∑ w : Fin N → Bool, exp (∑ j : Fin N, W (j.val, walkSite w j) η)

def remark1_1 : Prop :=
  ∀ {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (W : ℕ × ℤ → S → ℝ), iIndepFun W μ →
    (∀ i, HasLaw (W i) (gaussianReal 0 1) μ) →
    ∃ a : ℝ, (∀ᵐ η ∂μ, Tendsto (fun N : ℕ ↦ log (polymer W N η) / N) atTop (𝓝 a)) ∧
      ∀ δ : ℝ, 0 < δ → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop,
        let speed := (N : ℝ)^2 / log N
        let prob := μ.real {η | log (polymer W N η) ≤ N*(a-δ)}
        exp (-C*speed) ≤ prob ∧ prob ≤ exp (-c*speed)

def proxyRate (y : ℝ) := if y ≤ 1/4 then -rate y else 1/12-y

def proxyAsymptotic : Prop :=
  ∀ y : ℝ, 0 < y →
    LogLimit (fun t ↦ -series t (exp (-t*y))) (proxyRate y) ∧
    Tendsto (fun t ↦ -series t (exp (-t*y)) / trK 0 (exp (-t*y)) t) atTop (𝓝 1)

def variational (F : ℝ → ℝ) : Prop :=
  ∀ y : ℝ, 0 < y → IsLUB ((fun x ↦ min (x-y) 0 - F x) '' Ioi 0) (proxyRate y)

def variationalRate : Prop := variational rate

/-- (1.15) exactly as printed, with its signs. -/
def printedFamily (F : ℝ → ℝ) : Prop :=
  (∀ y ∈ Ioc 0 (1/4 : ℝ), F y = -rate y) ∧
  (∀ y : ℝ, 1/4 < y → 1/12-y ≤ F y ∧ F y ≤ rate y)
def eq1_15Printed : Prop := ∀ F, printedFamily F → variational F

theorem eq1_15_refuted : ¬ eq1_15Printed := by
  let F := fun y : ℝ ↦ if y ≤ 1/4 then -rate y else 0
  have h : printedFamily F := by
    refine ⟨fun y hy ↦ ite_eq_left hy.2, ?_⟩
    intro y hy
    simp only [F, ite_eq_right (not_le.mpr hy)]
    have : 0 < y := by linarith
    exact ⟨by linarith, by unfold rate; positivity⟩
  intro hsol
  have hx := (hsol F h 1 one_pos).1
    (show min (1-1 : ℝ) 0 - F 1 ∈ (fun x ↦ min (x-1) 0 - F x) '' Ioi 0 from
      ⟨1, one_pos, rfl⟩)
  norm_num [F, proxyRate] at hx

def nonuniqueness : Prop := Set.Infinite {F : ℝ → ℝ | variational F ∧
  ∀ x : ℝ, x ≤ 0 → F x = 0}

/-- A sufficient family for (1.14) with the nonnegative rate convention. -/
def variationalFamily : Prop :=
  ∀ F : ℝ → ℝ, (∀ y ∈ Ioc 0 (1/4 : ℝ), F y = rate y) →
    (∀ y : ℝ, 1/4 < y → y-1/12 ≤ F y ∧ F y ≤ rate y) → variational F

/-- One precise reading of “likely suboptimal” in Remark 2.4. This is a
conjectural improvement of the prefactor in (2.20). -/
def remark2_4 : Prop :=
  ∃ β : ℝ, 5/6 < β ∧ ∀ t₀ q₀ : ℝ, 0 < t₀ → 0 < q₀ → ∃ C : ℝ, 0 < C ∧
    ∀ t q : ℝ, t₀ ≤ t → q₀ ≤ q → ∀ y : ℝ≥0∞,
      (∫ r in below y, airyWeight q t r) ≤ C*t^(-β)*exp (t*peakTo q y)

end KPZLDP
