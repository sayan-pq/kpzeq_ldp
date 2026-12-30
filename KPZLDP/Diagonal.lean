module

public import KPZLDP.AiryContour

/-! Fubini and differentiation for all the diagonal integrals in (3.7)–(3.8). -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace KPZLDP

open HalfSpaceKPZ.Polymer

theorem airyWeight_integrable {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    Integrable (airyWeight p t) := by
  obtain ⟨_,_,h⟩ := lemma2_2_checked t p ht hp
  exact (h t p le_rfl le_rfl).1

theorem continuous_vJet {s : ℝ} (hs : 0 ≤ s) (n : ℕ) (t : ℝ) :
    Continuous (vJet n s t) := by
  change Continuous (fun r ↦ vJet n s t r)
  by_cases hn : n = 0
  · simp only [hn, vJet, ite_true, v]
    exact continuous_const.div (by fun_prop) (fun x ↦ by positivity)
  · simp only [vJet, ite_eq_right hn]
    exact Continuous.div (by fun_prop) (by fun_prop) (fun x ↦ by positivity)

theorem sign_vJet {s : ℝ} (hs : 0 ≤ s) (n : ℕ) (t r : ℝ) :
    (-1:ℝ)^(n-1) * vJet n s t r = |vJet n s t r| := by
  by_cases hn : n = 0
  · simp [hn,vJet,v]
    exact (abs_of_nonneg (by positivity)).symm
  · have he : ((-1:ℝ)^(n-1))^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    simp only [vJet,ite_eq_right hn,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,
      abs_of_nonneg (show 0 ≤ (n.factorial:ℝ) by positivity), abs_of_pos (exp_pos _),
      abs_of_pos (add_pos_of_nonneg_of_pos hs (exp_pos _)), ← mul_div_assoc, ← mul_assoc,
      ← sq, he]

theorem jet_bound {s : ℝ} (hs : 0 ≤ s) {n : ℕ} (hn : 0 < n) (t r : ℝ) :
    |vJet n s t r| ≤ n.factorial * exp (n*r*t) := by
  simp only [vJet,ite_eq_right hn.ne',abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,
    abs_of_nonneg (show 0 ≤ (n.factorial:ℝ) by positivity), abs_of_pos (exp_pos _),
    abs_of_pos (add_pos_of_nonneg_of_pos hs (exp_pos _)),one_mul]
  apply (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (exp_pos _).le (le_add_of_nonneg_left hs) (n+1))).trans_eq
  rw [pow_succ, ← exp_natCast_mul, show (n:ℝ)*(-r*t) = -(n*r*t) by ring, exp_neg]
  field_simp

def jetRow (n : ℕ) (s t r : ℝ) := vJet n s t r * Φ (scale t*r)

theorem jetRow_continuous {s : ℝ} (hs : 0 ≤ s) (n : ℕ) (t : ℝ) : Continuous (jetRow n s t) :=
  (continuous_vJet hs n t).mul (continuous_Phi.comp (continuous_const.mul continuous_id))

theorem jetRow_bound {s : ℝ} (hs : 0 ≤ s) {n : ℕ} (hn : 0 < n) (t r : ℝ) :
    ‖jetRow n s t r‖ ≤ n.factorial * airyWeight n t r := by
  rw [jetRow,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Phi_nonneg _),airyWeight,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (jet_bound hs hn t r) (Phi_nonneg _)

theorem jetRow_integrable {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (n : ℕ) :
    Integrable (jetRow n s t) := by
  have hm := (jetRow_continuous hs n t).aestronglyMeasurable (μ := volume)
  rcases n.eq_zero_or_pos with rfl|hn
  · refine ((airyWeight_integrable one_pos ht).const_mul s).mono' hm
      (Eventually.of_forall fun r ↦ ?_)
    rw [jetRow,vJet,ite_eq_left rfl,v,Real.norm_eq_abs,abs_of_nonneg
      (mul_nonneg (by positivity) (Phi_nonneg _)),airyWeight,one_mul,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Phi_nonneg _)
    apply (div_le_div_of_nonneg_left hs (exp_pos _) (le_add_of_nonneg_left hs)).trans_eq
    rw [neg_mul,exp_neg,div_inv_eq_mul]
  · exact ((airyWeight_integrable (Nat.cast_pos.mpr hn) ht).const_mul (n.factorial:ℝ)).mono'
      hm (Eventually.of_forall (jetRow_bound hs hn t))

theorem shifted_Airy_sq (z : ℝ) :
    Integrable (fun x ↦ airyAi (x+z)^2) halfLine ∧
    (∫ x, airyAi (x+z)^2 ∂halfLine) = Φ z := by
  have he : MeasurableEmbedding (fun u : ℝ ↦ u+z) :=
    (Homeomorph.addRight z).isClosedEmbedding.measurableEmbedding
  have h := measurePreserving_add_right volume z
  have heq : (fun u : ℝ ↦ u+z) ⁻¹' Ici z = Ici 0 := by ext; simp
  have hi := (h.integrableOn_comp_preimage he).mpr (airyPrimitive_checked z).1
  have hv := h.setIntegral_preimage_emb he (fun x ↦ airyAi x^2) (Ici z)
  rw [heq] at hi hv
  exact ⟨hi,hv⟩

def weightedSquare (w : ℝ → ℝ) (t r x : ℝ) := w r * airyAi (x+scale t*r)^2

theorem weightedSquare_integrable {w : ℝ → ℝ} {t : ℝ} (hm : Measurable w)
    (hi : Integrable (fun r ↦ w r * Φ (scale t*r))) :
    Integrable (Function.uncurry (weightedSquare w t)) (volume.prod halfLine) := by
  have hc := continuous_airyAi.measurable
  rw [integrable_prod_iff]
  · refine ⟨Eventually.of_forall fun r ↦ (shifted_Airy_sq (scale t*r)).1.const_mul (w r), ?_⟩
    refine hi.norm.congr (Eventually.of_forall fun r ↦ ?_)
    simp only [Function.uncurry,weightedSquare,norm_mul,Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (Phi_nonneg _),integral_const_mul,(shifted_Airy_sq (scale t*r)).2]
  · exact (show Measurable (Function.uncurry (weightedSquare w t)) by
      unfold Function.uncurry weightedSquare; fun_prop).aestronglyMeasurable

def weightedKernel (w : ℝ → ℝ) (t x y : ℝ) :=
  scale t * ∫ r, airyAi (x+scale t*r) * airyAi (y+scale t*r) * w r

theorem kernelJet_eq_weighted {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (n : ℕ) :
    kernelJet n s t = weightedKernel (vJet n s t) t := by
  funext x y
  rcases n.eq_zero_or_pos with rfl|hn
  · simpa only [kernelJet,vJet,ite_true,weightedKernel] using
      (kernelCalculus_checked s t hs ht).1 x y
  · simp only [kernelJet,ite_eq_right hn.ne',weightedKernel]

theorem diagonal_formula {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (n : ℕ) :
    Integrable (fun x ↦ kernelJet n s t x x) halfLine ∧
    trK n s t = scale t * ∫ r, jetRow n s t r := by
  have hi := weightedSquare_integrable (t := t) (continuous_vJet hs n t).measurable
    (jetRow_integrable hs ht n)
  have he : (fun x ↦ kernelJet n s t x x) =
      (fun x ↦ scale t * ∫ r, weightedSquare (vJet n s t) t r x) := by
    funext x
    rw [kernelJet_eq_weighted hs ht,weightedKernel]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun r ↦ by simp only [weightedSquare,pow_two,mul_comm (vJet _ _ _ _)]
  unfold trK
  rw [he,integral_const_mul,← integral_integral_swap hi]
  refine ⟨hi.integral_prod_right.const_mul _,?_⟩
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun r ↦ by
    rw [jetRow]
    simp only [weightedSquare, integral_const_mul,(shifted_Airy_sq (scale t*r)).2]

theorem jetRow_deriv {s : ℝ} (hs : 0 ≤ s) (n : ℕ) (t r : ℝ) :
    HasDerivWithinAt (fun u ↦ jetRow n u t r) (jetRow (n+1) s t r) (Ici 0) s :=
  ((vJet_step (s := s) (t := t) (r := r) (by positivity) n).mul_const
    (Φ (scale t*r))).hasDerivWithinAt

theorem jetRow_integral_deriv {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (n : ℕ) :
    HasDerivWithinAt (fun u ↦ ∫ r, jetRow n u t r)
      (∫ r, jetRow (n+1) s t r) (Ici 0) s := by
  let F := fun (u r : ℝ) ↦ slope (fun x ↦ jetRow n x t r) s u
  let M := fun r ↦ ((n+1).factorial:ℝ) * airyWeight (n+1:ℕ) t r
  have hm : Integrable M :=
    (airyWeight_integrable (Nat.cast_pos.mpr n.succ_pos) ht).const_mul _
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have h : Tendsto (fun u ↦ ∫ r, F u r) (𝓝[Ici 0 \ {s}] s)
      (𝓝 (∫ r, jetRow (n+1) s t r)) := by
    refine tendsto_integral_filter_of_dominated_convergence M ?_ ?_ hm ?_
    · filter_upwards [self_mem_nhdsWithin] with u hu
      have hv := jetRow_continuous hu.1 n t
      have hs' := jetRow_continuous hs n t
      simp only [F,slope_def_field]
      exact ((hv.sub hs').div_const _).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with u hu
      refine Eventually.of_forall fun r ↦ ?_
      have he : u ≠ s := hu.2
      rw [show F u r = _ from slope_def_field _ _ _, norm_div,
        div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr he))]
      exact (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x hx ↦ jetRow_deriv hx n t r) (fun x hx ↦ jetRow_bound hx n.succ_pos t r)
        hs hu.1
    · exact Eventually.of_forall fun r ↦
        hasDerivWithinAt_iff_tendsto_slope.mp (jetRow_deriv hs n t r)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  simp only [F,slope_def_field,integral_div,
    integral_sub (jetRow_integrable hu.1 ht n) (jetRow_integrable hs ht n)]

theorem trK_deriv {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (n : ℕ) :
    HasDerivWithinAt (fun u ↦ trK n u t) (trK (n+1) s t) (Ici 0) s := by
  rw [(diagonal_formula hs ht _).2]
  exact ((jetRow_integral_deriv hs ht n).const_mul (scale t)).congr
    (fun _ hu ↦ (diagonal_formula hu ht n).2) (diagonal_formula hs ht n).2

theorem trK_iterated {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (n : ℕ) :
    iteratedDerivWithin n (fun u ↦ trK 0 u t) (Ici 0) s = trK n s t := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [iteratedDerivWithin_succ]
    exact ((trK_deriv hs ht n).congr (fun _ hu ↦ ih hu) (ih hs)).derivWithin
      (uniqueDiffOn_Ici 0 s hs)

end KPZLDP
