module

public import KPZLDP.Operators
public import KPZLDP.Model
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Fredholm series, exterior traces, and differentiation on the closed interval. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real HalfSpaceKPZ.Polymer
open scoped Topology ENNReal InnerProductSpace ContDiff
namespace KPZLDP

/-- Positive-order series are reindexed by L = j+1. The factor in fredholmTerm
already includes (-1)^L. This removes that sign for the exterior trace. -/
def wedgeTrace (L : ℕ) (s t : ℝ) := (-1 : ℝ)^L * fredholmTerm halfLine (kernel s t) L
def seriesTerm (t : ℝ) (j : ℕ) (s : ℝ) := (-1 : ℝ)^(j+1) * wedgeTrace (j+1) s t
def series (t s : ℝ) := ∑' j, seriesTerm t j s
def detK (s t : ℝ) := gramFredholmDet halfLine (kernel s t)

def fredholmInput : Prop :=
  ∀ s t : ℝ, 0 < s → 0 < t → laplace P (U t) s = detK s t ∧
    HasSum (fun j ↦ seriesTerm t j s) (detK s t - 1)

def smoothed (t y : ℝ) (η : Ω) := exp (-exp (V t η - t*y))

def smoothedIdentities : Prop :=
  ∀ t y : ℝ, 0 < t →
    let s := exp (-t*y)
    HasSum (fun j ↦ seriesTerm t (j+1) s)
      ((∫ η, smoothed t y η ∂P) - 1 + trK 0 s t) ∧
    HasSum (fun j ↦ -seriesTerm t j s) (∫ η, 1 - smoothed t y η ∂P)

def unitSegment : Set ℝ := Icc 0 1

/-- Proposition 4.2. The countable sums start at zero by reindexing k = i+1.
Derivatives on [0,1] are one-sided at either endpoint. -/
def proposition4_2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ f : ℕ → ℝ → ℝ,
    (∀ i, ContDiffOn ℝ (n+1 : ℕ) (f i) unitSegment) →
    (∀ s ∈ unitSegment, Summable (fun i ↦ |f i s|)) →
    (∀ j ∈ Icc 1 (n+1), SummableUniformlyOn
      (fun i s ↦ |iteratedDerivWithin j (f i) unitSegment s|) unitSegment) →
    let F := fun s ↦ ∑' i, f i s
    ContDiffOn ℝ n F unitSegment ∧
    ∀ j ∈ Icc 1 n, ∀ s ∈ unitSegment,
      HasSum (fun i ↦ iteratedDerivWithin j (f i) unitSegment s)
        (iteratedDerivWithin j F unitSegment s)

section Permutations
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] {k : ℕ} (e : HilbertBasis ℕ 𝕜 E) (T : Fin k → E →L[𝕜] E)

def hsSq (j : Fin k) (i : ℕ) := ‖T j (e i)‖^2
def hs (j : Fin k) := √(∑' i, hsSq e T j i)
def permEntry (perm : Equiv.Perm (Fin k)) (a : Fin k → ℕ) :=
  ∏ j, ‖inner 𝕜 (e (a j)) (T (perm j) (e (a (perm j))))‖

def permBound (perm : Equiv.Perm (Fin k)) (bound : ℝ) : Prop :=
  Summable (permEntry e T perm) ∧ (∑' a, permEntry e T perm a) ≤ bound

/-- Literal (4.10), which includes permutations with fixed points. -/
def lemma4_3 : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] (e : HilbertBasis ℕ 𝕜 E) (k : ℕ), 0 < k →
    ∀ (perm : Equiv.Perm (Fin k)) (T : Fin k → E →L[𝕜] E),
      (∀ i, IsSelfAdjoint (T i)) → (∀ i, Summable (hsSq e T i)) →
      permBound e T perm (∏ i, hs e T i)

/-- (4.11) for cycles of length at least two, and the fixed-point repair of
(4.10). A one-cycle requires the absolute diagonal sum in this basis. -/
def diagonalAbs (j : Fin k) (i : ℕ) := ‖inner 𝕜 (e i) (T j (e i))‖

def cycleBound : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] (e : HilbertBasis ℕ 𝕜 E) (k : ℕ), 2 ≤ k →
    ∀ T : Fin k → E →L[𝕜] E, (∀ i, IsSelfAdjoint (T i)) →
      (∀ i, Summable (hsSq e T i)) →
      permBound e T (finRotate k) (∏ i, hs e T i)

def fixedPointBound : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] (e : HilbertBasis ℕ 𝕜 E) (k : ℕ), 0 < k →
    ∀ (perm : Equiv.Perm (Fin k)) (T : Fin k → E →L[𝕜] E),
      (∀ i, IsSelfAdjoint (T i)) → (∀ i, Summable (hsSq e T i)) →
      (∀ i, perm i = i → Summable (diagonalAbs e T i)) →
      permBound e T perm (∏ i, if perm i = i then ∑' j, diagonalAbs e T i j else hs e T i)
end Permutations

/-- Increasing basis indices and the finite weak compositions in (4.7)–(4.9). -/
abbrev Indices (L : ℕ) := {a : Fin L → ℕ // StrictMono a}
abbrev Orders (L n : ℕ) := Fin L → Fin (n+1)
def multi (L n : ℕ) : Finset (Orders L n) :=
  Finset.univ.filter fun m ↦ (∑ i, (m i).val) = n

variable {L n : ℕ}
def multinomial (m : Orders L n) : ℝ :=
  (n.factorial : ℝ) / ∏ i, ((m i).val.factorial : ℝ)
def active (m : Orders L n) := Finset.univ.filter fun i ↦ 0 < (m i).val
def multiplicity (m : Orders L n) : ℝ :=
  ((active m).card.factorial : ℝ) / (L - (active m).card).factorial

def minorMatrix (e : ONB) (a : Indices L) (m : Orders L n) (s t : ℝ) :=
  Matrix.of fun i j ↦ ⟪e (a.val i), K (m j).val s t (e (a.val j))⟫_ℂ

def minor (e : ONB) (a : Indices L) (s t : ℝ) :=
  (minorMatrix e a (0 : Orders L 0) s t).det

def minorJet (e : ONB) (a : Indices L) (j : ℕ) (s t : ℝ) : ℂ :=
  ∑ m ∈ multi L j, (multinomial m : ℂ) * (minorMatrix e a m s t).det

def minorAbs (e : ONB) (a : Indices L) (j : ℕ) (s t : ℝ) : ℝ :=
  ∑ m ∈ multi L j, multinomial m * ‖(minorMatrix e a m s t).det‖

def trProduct (m : Orders L n) (s t : ℝ) := ∏ i, |trK (m i).val s t|
def wedgeJet (L j : ℕ) (s t : ℝ) :=
  iteratedDerivWithin j (fun u ↦ wedgeTrace L u t) unitSegment s

def wedgeExpansion : Prop :=
  Nonempty ONB ∧ ∀ (e : ONB) (L : ℕ), 0 < L → ∀ s t : ℝ, 0 ≤ s → 0 < t →
    HasSum (fun a : Indices L ↦ minor e a s t) (wedgeTrace L s t : ℂ) ∧
    wedgeTrace 1 s t = trK 0 s t

def minorDifferentiation : Prop :=
  ∀ (L : ℕ), 0 < L → ∀ (e : ONB) (t : ℝ), 0 < t → ∀ (n : ℕ) (s : ℝ), s ∈ unitSegment →
    (∀ a : Indices L, iteratedDerivWithin n (fun u ↦ minor e a u t) unitSegment s =
      minorJet e a n s t) ∧
    Summable (fun a : Indices L ↦ minorAbs e a n s t) ∧
    (∑' a : Indices L, minorAbs e a n s t) ≤
      (L.factorial : ℝ) * ∑ m ∈ multi L n, multinomial m * trProduct m s t

def lemma4_4 : Prop :=
  ∀ (L : ℕ), 0 < L → ∀ (e : ONB) (t : ℝ), 0 < t →
    ContDiffOn ℝ ∞ (fun s ↦ wedgeTrace L s t) unitSegment ∧ ∀ n : ℕ,
    HasSumUniformlyOn (fun (a : Indices L) s ↦ minorJet e a n s t)
      (fun s ↦ (wedgeJet L n s t : ℂ)) unitSegment ∧
    SummableUniformlyOn (fun (a : Indices L) s ↦ minorAbs e a n s t) unitSegment

def jetBound (L n : ℕ) (s t : ℝ) :=
  ∑ m ∈ multi L n, multinomial m * multiplicity m * trProduct m s t

def spectralExpansion : Prop :=
  ∀ t : ℝ, 0 < t → ∀ s ∈ unitSegment, ∃ (e : ONB) (eigen : ℕ → ℝ),
    (∀ i, 0 ≤ eigen i ∧ K 0 s t (e i) = (eigen i : ℂ) • e i) ∧
    HasSum eigen (trK 0 s t) ∧ ∀ L : ℕ, 0 < L → ∀ n : ℕ,
      HasSum (fun a : Indices L ↦ ∑ m ∈ multi L n, (multinomial m : ℂ) *
        ∑ perm : Equiv.Perm (Fin L), (Equiv.Perm.sign perm : ℤ) *
          ∏ i, minorMatrix e a m s t i (perm i)) (wedgeJet L n s t : ℂ) ∧
      |wedgeJet L n s t| ≤ jetBound L n s t

def proposition4_5 : Prop :=
  ∀ t : ℝ, 0 < t → ContDiffOn ℝ ∞ (series t) unitSegment ∧
    ∀ n : ℕ, ∀ s ∈ unitSegment,
      HasSum (fun j ↦ (-1 : ℝ)^(j+1)*wedgeJet (j+1) n s t)
        (iteratedDerivWithin n (series t) unitSegment s) ∧
      ∀ L : ℕ, 0 < L → |wedgeJet L n s t| ≤ jetBound L n s t

end KPZLDP
