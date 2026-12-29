import Mathlib

/-!
F02-B, R03: continuous probability-cell moments. The measure can be the
unit-mass restriction of an ordinary density to a bounded interval.
No integrated inequality, moment finiteness, or custom axiom is assumed.
Strict interiority and density-specific Cauchy-Schwarz belong to later modules.
-/
open MeasureTheory Set
open scoped ENNReal

namespace Wariorge.CellMeasure

noncomputable def mean (μ : Measure ℝ) : ℝ := ∫ x, x ∂μ

noncomputable def cellDefect (μ : Measure ℝ) (f : ℝ → ℝ) : ℝ :=
  f (mean μ) - ∫ x, f x ∂μ

theorem prob_integral_const (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ) :
    (∫ _ : ℝ, c ∂μ) = c := by
  simp [integral_const, measureReal_def]

theorem bounded_moments_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (l r : ℝ) (h : ∀ᵐ x ∂μ, x ∈ Icc l r) :
    Integrable (fun x : ℝ => x) μ ∧ Integrable (fun x : ℝ => x ^ 2) μ := by
  have h1 : Integrable (fun x : ℝ => x) μ :=
    Integrable.of_mem_Icc l r continuous_id.aemeasurable h
  have hc : Integrable (fun x : ℝ => (l + r) * x - l * r) μ :=
    (h1.const_mul (l+r)).sub (integrable_const (l*r))
  refine ⟨h1, hc.mono' (continuous_id.pow 2).aestronglyMeasurable ?_⟩
  filter_upwards [h] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]
  have hp := mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
  nlinarith only [hp]

theorem mean_mem_Icc (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (l r : ℝ) (h : ∀ᵐ x ∂μ, x ∈ Icc l r) : mean μ ∈ Icc l r := by
  have hi := (bounded_moments_integrable μ l r h).1
  have hl := integral_mono_ae (integrable_const l) hi (by
    filter_upwards [h] with x hx
    exact hx.1)
  have hr := integral_mono_ae hi (integrable_const r) (by
    filter_upwards [h] with x hx
    exact hx.2)
  rw [prob_integral_const] at hl hr
  exact ⟨hl, hr⟩

theorem cell_defect_const (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ) :
    cellDefect μ (fun _ => c) = 0 := by
  simp [cellDefect, prob_integral_const]

theorem cell_defect_linear (μ : Measure ℝ) :
    cellDefect μ (fun x => x) = 0 := by
  simp [cellDefect, mean]

theorem centered_first_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (l r : ℝ) (h : ∀ᵐ x ∂μ, x ∈ Icc l r) :
    (∫ x, x - mean μ ∂μ) = 0 := by
  rw [integral_sub (bounded_moments_integrable μ l r h).1 (integrable_const _),
    prob_integral_const]
  simp [mean]

theorem centered_square_identity (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (l r : ℝ) (h : ∀ᵐ x ∂μ, x ∈ Icc l r) (q : ℝ) :
    (∫ x, (x - q)^2 ∂μ) = (∫ x, x^2 ∂μ) - 2*q*mean μ + q^2 := by
  obtain ⟨h1,h2⟩ := bounded_moments_integrable μ l r h
  calc
    (∫ x, (x-q)^2 ∂μ) = ∫ x, (x^2 - (2*q)*x) + q^2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      ring
    _ = (∫ x, x^2 - (2*q)*x ∂μ) + (∫ _ : ℝ, q^2 ∂μ) := by
      exact integral_add (f := fun x : ℝ => x^2 - (2*q)*x)
        (g := fun _ : ℝ => q^2)
        (h2.sub (h1.const_mul (2*q))) (integrable_const _)
    _ = ((∫ x, x^2 ∂μ) - (∫ x, (2*q)*x ∂μ)) +
        (∫ _ : ℝ, q^2 ∂μ) := by
      have he : (∫ x, x^2 - (2*q)*x ∂μ) =
          (∫ x, x^2 ∂μ) - (∫ x, (2*q)*x ∂μ) :=
        integral_sub h2 (h1.const_mul (2*q))
      rw [he]
    _ = (∫ x, x^2 ∂μ) - 2*q*mean μ + q^2 := by
      have hm : (∫ x : ℝ, (2*q)*x ∂μ) = 2*q*(∫ x : ℝ, x ∂μ) :=
        integral_const_mul (μ := μ) (2*q) (fun x : ℝ => x)
      have he := congrArg (fun z : ℝ => (∫ x : ℝ, x^2 ∂μ) - z + q^2) hm
      simpa only [prob_integral_const, mean] using he

theorem variance_nonneg (μ : Measure ℝ) :
    0 ≤ ∫ x, (x - mean μ)^2 ∂μ := by
  exact integral_nonneg (fun x => sq_nonneg _)

theorem variance_le_quarter (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (l r : ℝ) (h : ∀ᵐ x ∂μ, x ∈ Icc l r) :
    (∫ x, (x-mean μ)^2 ∂μ) ≤ (r-l)^2/4 := by
  obtain ⟨h1,h2⟩ := bounded_moments_integrable μ l r h
  have hc : Integrable (fun x : ℝ => (l+r)*x-l*r) μ :=
    (h1.const_mul (l+r)).sub (integrable_const (l*r))
  have hle := integral_mono_ae h2 hc (by
    filter_upwards [h] with x hx
    have hp := mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
    show x^2 ≤ (l+r)*x-l*r
    nlinarith only [hp])
  rw [integral_sub (h1.const_mul (l+r)) (integrable_const (l*r)),
    integral_const_mul, prob_integral_const] at hle
  change (∫ x, x^2 ∂μ) ≤ (l+r)*mean μ-l*r at hle
  rw [centered_square_identity μ l r h (mean μ)]
  have hs := sq_nonneg (mean μ-(l+r)/2)
  nlinarith only [hle, hs]

#print axioms prob_integral_const
#print axioms bounded_moments_integrable
#print axioms mean_mem_Icc
#print axioms cell_defect_const
#print axioms cell_defect_linear
#print axioms centered_first_zero
#print axioms centered_square_identity
#print axioms variance_nonneg
#print axioms variance_le_quarter

end Wariorge.CellMeasure

/-!
F02-C R02: the exact Taylor factor 1/2 and integrated defect estimate.
The preceding F02-B R03 text is retained verbatim because the current
verifier compiles each standalone file in an isolated temporary module.
The derivative hypotheses certify ordinary derivatives on the closed cell,
and AE strong measurability of f is explicit. No Taylor remainder inequality
is assumed in the final curvature theorem.
-/
namespace Wariorge.CellTaylor
open Wariorge.CellMeasure

theorem slope_witness (f d : ℝ → ℝ) (l r a b : ℝ)
    (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) (hab : a < b)
    (hd : ∀ z ∈ Icc l r, HasDerivAt f (d z) z) :
    ∃ z ∈ Ioo a b, f b - f a = d z * (b-a) := by
  have hsub : Icc a b ⊆ Icc l r :=
    fun z hz => ⟨ha.1.trans hz.1, hz.2.trans hb.2⟩
  have hc : ContinuousOn f (Icc a b) :=
    fun z hz => (hd z (hsub hz)).continuousAt.continuousWithinAt
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f d hab hc
    (fun z hz => hd z (hsub (Ioo_subset_Icc_self hz)))
  exact ⟨z,hz,((eq_div_iff (sub_ne_zero.mpr (ne_of_gt hab))).mp he).symm⟩

theorem derivative_monotone_on (d dd : ℝ → ℝ) (l r : ℝ)
    (hd : ∀ z ∈ Icc l r, HasDerivAt d (dd z) z)
    (hn : ∀ z ∈ Icc l r, 0 ≤ dd z) : MonotoneOn d (Icc l r) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with he | hlt
  · simp [he]
  obtain ⟨z,hz,he⟩ := slope_witness d dd l r a b ha hb hlt hd
  have hz' : z ∈ Icc l r := ⟨ha.1.trans hz.1.le, hz.2.le.trans hb.2⟩
  have hp := mul_nonneg (hn z hz') (sub_nonneg.mpr hab)
  linarith only [he,hp]

theorem tangent_of_nonneg_second (f d dd : ℝ → ℝ) (l r m x : ℝ)
    (hm : m ∈ Icc l r) (hx : x ∈ Icc l r)
    (hd : ∀ z ∈ Icc l r, HasDerivAt f (d z) z)
    (hdd : ∀ z ∈ Icc l r, HasDerivAt d (dd z) z)
    (hn : ∀ z ∈ Icc l r, 0 ≤ dd z) :
    0 ≤ f x - f m - d m*(x-m) := by
  have hmon := derivative_monotone_on d dd l r hdd hn
  rcases lt_trichotomy m x with hlt | heq | hgt
  · obtain ⟨z,hz,he⟩ := slope_witness f d l r m x hm hx hlt hd
    have hz' : z ∈ Icc l r := ⟨hm.1.trans hz.1.le, hz.2.le.trans hx.2⟩
    have hp := mul_le_mul_of_nonneg_right (hmon hm hz' hz.1.le)
      (sub_nonneg.mpr hlt.le)
    linarith only [he,hp]
  · subst x
    simp
  · obtain ⟨z,hz,he⟩ := slope_witness f d l r x m hx hm hgt hd
    have hz' : z ∈ Icc l r := ⟨hx.1.trans hz.1.le, hz.2.le.trans hm.2⟩
    have hp := mul_le_mul_of_nonneg_right (hmon hz' hm hz.2.le)
      (sub_nonneg.mpr hgt.le)
    nlinarith only [he,hp]

theorem quadratic_derivative (M z : ℝ) :
    HasDerivAt (fun y : ℝ => M/2*y^2) (M*z) z := by
  convert ((hasDerivAt_id z).pow 2).const_mul (M/2) using 1 <;>
    simp only [id_eq] <;> ring

theorem pointwise_taylor_bound (f d dd : ℝ → ℝ) (l r m x M : ℝ)
    (hm : m ∈ Icc l r) (hx : x ∈ Icc l r)
    (hd : ∀ z ∈ Icc l r, HasDerivAt f (d z) z)
    (hdd : ∀ z ∈ Icc l r, HasDerivAt d (dd z) z)
    (hcurv : ∀ z ∈ Icc l r, |dd z| ≤ M) :
    |f x - (f m + d m*(x-m))| ≤ M/2*(x-m)^2 := by
  have hlin (z : ℝ) : HasDerivAt (fun y : ℝ => M*y) M z := by
    simpa only [mul_one] using (hasDerivAt_id z).const_mul M
  have hu := tangent_of_nonneg_second
    (fun y => M/2*y^2 - f y) (fun y => M*y - d y) (fun y => M-dd y)
    l r m x hm hx
    (fun z hz => (quadratic_derivative M z).sub (hd z hz))
    (fun z hz => (hlin z).sub (hdd z hz))
    (fun z hz => sub_nonneg.mpr (abs_le.mp (hcurv z hz)).2)
  have hl := tangent_of_nonneg_second
    (fun y => M/2*y^2 + f y) (fun y => M*y + d y) (fun y => M+dd y)
    l r m x hm hx
    (fun z hz => (quadratic_derivative M z).add (hd z hz))
    (fun z hz => (hlin z).add (hdd z hz))
    (fun z hz => by
      change 0 ≤ M + dd z
      have hlow : -M ≤ dd z := (abs_le.mp (hcurv z hz)).1
      linarith only [hlow])
  change 0 ≤ (M/2*x^2 - f x) - (M/2*m^2 - f m) -
    (M*m - d m)*(x-m) at hu
  change 0 ≤ (M/2*x^2 + f x) - (M/2*m^2 + f m) -
    (M*m + d m)*(x-m) at hl
  apply abs_le.mpr
  constructor <;> nlinarith only [hu,hl]

theorem centered_square_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (l r q : ℝ) (h : ∀ᵐ x ∂μ, x ∈ Icc l r) :
    Integrable (fun x : ℝ => (x-q)^2) μ := by
  obtain ⟨h1,h2⟩ := bounded_moments_integrable μ l r h
  have hp : Integrable (fun x : ℝ => (x^2 - (2*q)*x) + q^2) μ :=
    (h2.sub (h1.const_mul (2*q))).add (integrable_const _)
  apply hp.congr
  filter_upwards [] with x
  ring

-- The integration step in isolation, from an AE pointwise remainder.
-- In the next theorem the bound is proved from actual derivatives.
theorem integrated_remainder (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (l r : ℝ) (h : ∀ᵐ x ∂μ, x ∈ Icc l r)
    (f : ℝ → ℝ) (A M : ℝ) (hfmeas : AEStronglyMeasurable f μ)
    (hrem : ∀ᵐ x ∂μ, |f x - (f (mean μ) + A*(x-mean μ))| ≤
      M/2*(x-mean μ)^2) :
    Integrable f μ ∧
    |cellDefect μ f| ≤ M/2*(∫ x, (x-mean μ)^2 ∂μ) := by
  let m := mean μ
  let P : ℝ → ℝ := fun x => f m + A*(x-m)
  let R : ℝ → ℝ := fun x => f x - P x
  have hc : Integrable (fun x : ℝ => x-m) μ :=
    (bounded_moments_integrable μ l r h).1.sub (integrable_const _)
  have hp : Integrable P μ :=
    (integrable_const (f m)).add (hc.const_mul A)
  have hs := centered_square_integrable μ l r m h
  have hmajor : Integrable (fun x : ℝ => M/2*(x-m)^2) μ := hs.const_mul (M/2)
  have hdom : ∀ᵐ x ∂μ, ‖R x‖ ≤ M/2*(x-m)^2 := by
    simpa only [R,P,m,Real.norm_eq_abs] using hrem
  have hR : Integrable R μ :=
    hmajor.mono' (hfmeas.sub hp.aestronglyMeasurable) hdom
  have hf : Integrable f μ := by
    apply (hR.add hp).congr
    filter_upwards [] with x
    change f x - P x + P x = f x
    ring
  have hlin : (∫ x : ℝ, A*(x-m) ∂μ) = 0 := by
    calc
      (∫ x : ℝ, A*(x-m) ∂μ) = A*(∫ x : ℝ, x-m ∂μ) :=
        integral_const_mul (μ := μ) A (fun x : ℝ => x-m)
      _ = 0 := by
        rw [show (∫ x : ℝ, x-m ∂μ) = 0 from centered_first_zero μ l r h, mul_zero]
  have hpint : (∫ x, P x ∂μ) = f m := by
    calc
      (∫ x, P x ∂μ) = (∫ _ : ℝ, f m ∂μ) + (∫ x : ℝ, A*(x-m) ∂μ) :=
        integral_add (f := fun _ : ℝ => f m) (g := fun x : ℝ => A*(x-m))
          (integrable_const _) (hc.const_mul A)
      _ = f m := by rw [prob_integral_const,hlin,add_zero]
  have hRint : (∫ x, R x ∂μ) = (∫ x, f x ∂μ) - f m := by
    calc
      (∫ x, R x ∂μ) = (∫ x, f x ∂μ) - (∫ x, P x ∂μ) :=
        integral_sub hf hp
      _ = (∫ x, f x ∂μ) - f m := by rw [hpint]
  have hscale : (∫ x : ℝ, M/2*(x-m)^2 ∂μ) =
      M/2*(∫ x : ℝ, (x-m)^2 ∂μ) :=
    integral_const_mul (μ := μ) (M/2) (fun x : ℝ => (x-m)^2)
  have hbnd : ‖∫ x, R x ∂μ‖ ≤ ∫ x : ℝ, M/2*(x-m)^2 ∂μ :=
    norm_integral_le_of_norm_le hmajor hdom
  rw [Real.norm_eq_abs,hRint,hscale] at hbnd
  refine ⟨hf, ?_⟩
  calc
    |cellDefect μ f| = |(∫ x, f x ∂μ) - f m| := by
      change |f m - (∫ x, f x ∂μ)| = |(∫ x, f x ∂μ) - f m|
      exact abs_sub_comm _ _
    _ ≤ M/2*(∫ x, (x-mean μ)^2 ∂μ) := hbnd

theorem integrated_taylor_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (l r : ℝ) (h : ∀ᵐ x ∂μ, x ∈ Icc l r)
    (f d dd : ℝ → ℝ) (M : ℝ) (hfmeas : AEStronglyMeasurable f μ)
    (hd : ∀ z ∈ Icc l r, HasDerivAt f (d z) z)
    (hdd : ∀ z ∈ Icc l r, HasDerivAt d (dd z) z)
    (hcurv : ∀ z ∈ Icc l r, |dd z| ≤ M) :
    Integrable f μ ∧
    |cellDefect μ f| ≤ M/2*(∫ x, (x-mean μ)^2 ∂μ) := by
  apply integrated_remainder μ l r h f (d (mean μ)) M hfmeas
  filter_upwards [h] with x hx
  exact pointwise_taylor_bound f d dd l r (mean μ) x M
    (mean_mem_Icc μ l r h) hx hd hdd hcurv

theorem cell_response_le_eighth (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (l r : ℝ) (h : ∀ᵐ x ∂μ, x ∈ Icc l r)
    (f d dd : ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hfmeas : AEStronglyMeasurable f μ)
    (hd : ∀ z ∈ Icc l r, HasDerivAt f (d z) z)
    (hdd : ∀ z ∈ Icc l r, HasDerivAt d (dd z) z)
    (hcurv : ∀ z ∈ Icc l r, |dd z| ≤ M) :
    Integrable f μ ∧ |cellDefect μ f| ≤ M*(r-l)^2/8 := by
  obtain ⟨hf,hb⟩ := integrated_taylor_bound μ l r h f d dd M hfmeas hd hdd hcurv
  refine ⟨hf, ?_⟩
  calc
    |cellDefect μ f| ≤ M/2*(∫ x, (x-mean μ)^2 ∂μ) := hb
    _ ≤ M/2*((r-l)^2/4) :=
      mul_le_mul_of_nonneg_left (variance_le_quarter μ l r h) (div_nonneg hM (by norm_num))
    _ = M*(r-l)^2/8 := by ring

#print axioms slope_witness
#print axioms derivative_monotone_on
#print axioms tangent_of_nonneg_second
#print axioms quadratic_derivative
#print axioms pointwise_taylor_bound
#print axioms centered_square_integrable
#print axioms integrated_remainder
#print axioms integrated_taylor_bound
#print axioms cell_response_le_eighth

end Wariorge.CellTaylor


/-!
F02-D R02. Integral Cauchy-Schwarz and the reciprocal-density width bound.
The product integrability, square-root factorization, integrated quadratic
nonnegativity, Lebesgue cell length, and bounded-density integrability are
proved, not assumed. The general reciprocal estimate requires finite
integrals of p and its inverse; the final bounded-density version proves
these obligations from measurability and positive lower and finite upper
bounds. No custom axioms.
-/
open MeasureTheory Set
open scoped ENNReal

namespace Wariorge.ReciprocalWidth

variable {α : Type*} [MeasurableSpace α]

theorem product_integrable (μ : Measure α) (f g : α → ℝ)
    (hfm : AEMeasurable f μ) (hgm : AEMeasurable g μ)
    (hf : Integrable (fun x => (f x)^2) μ)
    (hg : Integrable (fun x => (g x)^2) μ) :
    Integrable (fun x => f x*g x) μ := by
  have hsum : Integrable (fun x => (f x)^2 + (g x)^2) μ := hf.add hg
  refine hsum.mono' (hfm.mul hgm).aestronglyMeasurable ?_
  filter_upwards [] with x
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · nlinarith only [sq_nonneg (f x+g x), sq_nonneg (f x), sq_nonneg (g x)]
  · nlinarith only [sq_nonneg (f x-g x), sq_nonneg (f x), sq_nonneg (g x)]

theorem integral_cauchy_schwarz (μ : Measure α) (f g : α → ℝ)
    (hfm : AEMeasurable f μ) (hgm : AEMeasurable g μ)
    (hf : Integrable (fun x => (f x)^2) μ)
    (hg : Integrable (fun x => (g x)^2) μ) :
    (∫ x, f x*g x ∂μ)^2 ≤ (∫ x, (f x)^2 ∂μ)*(∫ x, (g x)^2 ∂μ) := by
  have hfg := product_integrable μ f g hfm hgm hf hg
  have hquad : ∀ t : ℝ, 0 ≤ (∫ x, (f x)^2 ∂μ)*(t*t) +
      (-2*(∫ x, f x*g x ∂μ))*t + (∫ x, (g x)^2 ∂μ) := by
    intro t
    have hft : Integrable (fun x => (t*t)*(f x)^2) μ :=
      hf.const_mul (t*t)
    have hct : Integrable (fun x => (-2*t)*(f x*g x)) μ :=
      hfg.const_mul (-2*t)
    have hsum : Integrable (fun x => (t*t)*(f x)^2 + (-2*t)*(f x*g x)) μ :=
      hft.add hct
    have hn : 0 ≤ ∫ x, ((t*t)*(f x)^2 + (-2*t)*(f x*g x)) + (g x)^2 ∂μ := by
      apply integral_nonneg_of_ae
      filter_upwards [] with x
      change 0 ≤ ((t*t)*(f x)^2 + (-2*t)*(f x*g x)) + (g x)^2
      nlinarith only [sq_nonneg (t*f x-g x)]
    have he1 :
        (∫ x, ((t*t)*(f x)^2 + (-2*t)*(f x*g x)) + (g x)^2 ∂μ) =
        (∫ x, (t*t)*(f x)^2 + (-2*t)*(f x*g x) ∂μ) +
        (∫ x, (g x)^2 ∂μ) :=
      integral_add hsum hg
    have he2 :
        (∫ x, (t*t)*(f x)^2 + (-2*t)*(f x*g x) ∂μ) =
        (∫ x, (t*t)*(f x)^2 ∂μ) + (∫ x, (-2*t)*(f x*g x) ∂μ) :=
      integral_add hft hct
    have he3 : (∫ x, (t*t)*(f x)^2 ∂μ) = (t*t)*(∫ x, (f x)^2 ∂μ) :=
      integral_const_mul (μ := μ) (t*t) (fun x => (f x)^2)
    have he4 : (∫ x, (-2*t)*(f x*g x) ∂μ) = (-2*t)*(∫ x, f x*g x ∂μ) :=
      integral_const_mul (μ := μ) (-2*t) (fun x => f x*g x)
    rw [he1,he2,he3,he4] at hn
    nlinarith only [hn]
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  nlinarith only [hd]

theorem sqrt_factors (μ : Measure α) (p : α → ℝ)
    (hpos : ∀ᵐ x ∂μ, 0 < p x) :
    (∀ᵐ x ∂μ, (Real.sqrt (p x))^2 = p x) ∧
    (∀ᵐ x ∂μ, ((Real.sqrt (p x))⁻¹)^2 = (p x)⁻¹) ∧
    (∀ᵐ x ∂μ, Real.sqrt (p x)*(Real.sqrt (p x))⁻¹ = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hpos] with x hx
    exact Real.sq_sqrt hx.le
  · filter_upwards [hpos] with x hx
    rw [inv_pow, Real.sq_sqrt hx.le]
  · filter_upwards [hpos] with x hx
    exact mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hx))

theorem reciprocal_cauchy_schwarz (μ : Measure α) [IsFiniteMeasure μ]
    (p : α → ℝ) (hpos : ∀ᵐ x ∂μ, 0 < p x)
    (hp : Integrable p μ) (hi : Integrable (fun x => (p x)⁻¹) μ) :
    (μ.real univ)^2 ≤ (∫ x, p x ∂μ)*(∫ x, (p x)⁻¹ ∂μ) := by
  let f : α → ℝ := fun x => Real.sqrt (p x)
  let g : α → ℝ := fun x => (Real.sqrt (p x))⁻¹
  have hfm : AEMeasurable f μ :=
    Real.continuous_sqrt.measurable.comp_aemeasurable hp.aemeasurable
  have hgm : AEMeasurable g μ := hfm.inv
  obtain ⟨hf_eq,hg_eq,hfg_eq⟩ := sqrt_factors μ p hpos
  have hf : Integrable (fun x => (f x)^2) μ := by
    apply hp.congr
    filter_upwards [hf_eq] with x hx
    exact hx.symm
  have hg : Integrable (fun x => (g x)^2) μ := by
    apply hi.congr
    filter_upwards [hg_eq] with x hx
    exact hx.symm
  have hcs := integral_cauchy_schwarz μ f g hfm hgm hf hg
  have he1 : (∫ x, (f x)^2 ∂μ) = ∫ x, p x ∂μ :=
    integral_congr_ae hf_eq
  have he2 : (∫ x, (g x)^2 ∂μ) = ∫ x, (p x)⁻¹ ∂μ :=
    integral_congr_ae hg_eq
  have he3 : (∫ x, f x*g x ∂μ) = μ.real univ := by
    calc
      (∫ x, f x*g x ∂μ) = ∫ _ : α, (1 : ℝ) ∂μ :=
        integral_congr_ae hfg_eq
      _ = μ.real univ := by simp [integral_const]
  rw [he1,he2,he3] at hcs
  exact hcs

theorem volume_cell_width (l r : ℝ) (hlr : l ≤ r) :
    ((volume : Measure ℝ).restrict (Icc l r)).real univ = r-l := by
  rw [measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le hlr]

theorem reciprocal_width_le (l r : ℝ) (hlr : l ≤ r) (p : ℝ → ℝ)
    (hpos : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Icc l r)), 0 < p x)
    (hp : IntegrableOn p (Icc l r) volume)
    (hi : IntegrableOn (fun x => (p x)⁻¹) (Icc l r) volume)
    (hmass : (∫ x in Icc l r, p x ∂volume) = 1) :
    (r-l)^2 ≤ ∫ x in Icc l r, (p x)⁻¹ ∂volume := by
  have hcs := reciprocal_cauchy_schwarz
    ((volume : Measure ℝ).restrict (Icc l r)) p hpos hp hi
  rw [volume_cell_width l r hlr] at hcs
  change (r-l)^2 ≤ (∫ x in Icc l r, p x ∂volume)*
    (∫ x in Icc l r, (p x)⁻¹ ∂volume) at hcs
  rw [hmass,one_mul] at hcs
  exact hcs

theorem bounded_density_integrable (μ : Measure α) [IsFiniteMeasure μ]
    (p : α → ℝ) (a b : ℝ) (ha : 0 < a)
    (hm : AEMeasurable p μ) (h : ∀ᵐ x ∂μ, p x ∈ Icc a b) :
    Integrable p μ ∧ Integrable (fun x => (p x)⁻¹) μ := by
  refine ⟨Integrable.of_mem_Icc a b hm h, ?_⟩
  refine Integrable.of_mem_Icc 0 a⁻¹ hm.inv ?_
  filter_upwards [h] with x hx
  have hxpos : 0 < p x := ha.trans_le hx.1
  refine ⟨inv_nonneg.mpr hxpos.le, ?_⟩
  simpa only [one_div] using
    (div_le_div_of_nonneg_left (show 0 ≤ (1 : ℝ) by norm_num) ha hx.1)

theorem reciprocal_width_of_bounds (l r : ℝ) (hlr : l ≤ r)
    (p : ℝ → ℝ) (a b : ℝ) (ha : 0 < a)
    (hm : AEMeasurable p ((volume : Measure ℝ).restrict (Icc l r)))
    (h : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Icc l r)), p x ∈ Icc a b)
    (hmass : (∫ x in Icc l r, p x ∂volume) = 1) :
    (r-l)^2 ≤ ∫ x in Icc l r, (p x)⁻¹ ∂volume := by
  obtain ⟨hp,hi⟩ := bounded_density_integrable
    ((volume : Measure ℝ).restrict (Icc l r)) p a b ha hm h
  apply reciprocal_width_le l r hlr p _ hp hi hmass
  filter_upwards [h] with x hx
  exact ha.trans_le hx.1

#print axioms product_integrable
#print axioms integral_cauchy_schwarz
#print axioms sqrt_factors
#print axioms reciprocal_cauchy_schwarz
#print axioms volume_cell_width
#print axioms reciprocal_width_le
#print axioms bounded_density_integrable
#print axioms reciprocal_width_of_bounds

end Wariorge.ReciprocalWidth

/-!
F02-E R02: actual density measure and canonical Jordan signed integration.
The preceding verified F02-C and F02-D proofs are retained (only the second
import command is omitted, as imports must occur at the beginning).
A DensityCell packages exactly the local analytic hypotheses. Signed
integration is explicitly defined using Mathlib's canonical Jordan parts;
integrability with respect to total variation is separately established.
-/
namespace Wariorge.CellResponse
open Wariorge.CellMeasure Wariorge.CellTaylor Wariorge.ReciprocalWidth

noncomputable def base (l r : ℝ) : Measure ℝ :=
  (volume : Measure ℝ).restrict (Icc l r)

structure DensityCell where
  l : ℝ
  r : ℝ
  ordered : l ≤ r
  p : ℝ → ℝ
  positive : ∀ᵐ x ∂(base l r), 0 < p x
  density_integrable : Integrable p (base l r)
  reciprocal_integrable : Integrable (fun x => (p x)⁻¹) (base l r)
  mass_one : (∫ x, p x ∂(base l r)) = 1

noncomputable def DensityCell.measure (c : DensityCell) : Measure ℝ :=
  (base c.l c.r).withDensity (fun x => ENNReal.ofReal (c.p x))

theorem density_measure_probability (c : DensityCell) :
    IsProbabilityMeasure c.measure := by
  constructor
  change (base c.l c.r).withDensity (fun x => ENNReal.ofReal (c.p x)) univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal c.density_integrable]
  · rw [c.mass_one]
    simp
  · filter_upwards [c.positive] with x hx
    exact hx.le

instance (c : DensityCell) : IsProbabilityMeasure c.measure :=
  density_measure_probability c

theorem density_measure_support (c : DensityCell) :
    ∀ᵐ x ∂c.measure, x ∈ Icc c.l c.r := by
  change ∀ᵐ x ∂((base c.l c.r).withDensity (fun x => ENNReal.ofReal (c.p x))),
    x ∈ Icc c.l c.r
  rw [ae_withDensity_iff' c.density_integrable.aemeasurable.ennreal_ofReal]
  have hs : ∀ᵐ x ∂(base c.l c.r), x ∈ Icc c.l c.r :=
    ae_restrict_mem measurableSet_Icc
  filter_upwards [hs] with x hx
  exact fun _ => hx

theorem density_integral (c : DensityCell) (f : ℝ → ℝ) :
    (∫ x, f x ∂c.measure) = ∫ x, c.p x * f x ∂(base c.l c.r) := by
  change (∫ x, f x ∂((base c.l c.r).withDensity (fun x => ENNReal.ofReal (c.p x)))) =
    ∫ x, c.p x * f x ∂(base c.l c.r)
  have ht : ∀ᵐ x ∂(base c.l c.r), ENNReal.ofReal (c.p x) < ∞ :=
    Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top)
  rw [integral_withDensity_eq_integral_toReal_smul₀
    c.density_integrable.aemeasurable.ennreal_ofReal ht f]
  apply integral_congr_ae
  filter_upwards [c.positive] with x hx
  rw [ENNReal.toReal_ofReal hx.le, smul_eq_mul]

theorem density_integrable_iff (c : DensityCell) (f : ℝ → ℝ) :
    Integrable f c.measure ↔ Integrable (fun x => c.p x*f x) (base c.l c.r) := by
  change Integrable f ((base c.l c.r).withDensity (fun x => ENNReal.ofReal (c.p x))) ↔
    Integrable (fun x => c.p x*f x) (base c.l c.r)
  have ht : ∀ᵐ x ∂(base c.l c.r), ENNReal.ofReal (c.p x) < ∞ :=
    Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top)
  rw [integrable_withDensity_iff_integrable_smul₀'
    c.density_integrable.aemeasurable.ennreal_ofReal ht]
  apply integrable_congr
  filter_upwards [c.positive] with x hx
  rw [ENNReal.toReal_ofReal hx.le, smul_eq_mul]

theorem density_no_atom (c : DensityCell) (q : ℝ) :
    c.measure {q} = 0 := by
  have hbase : base c.l c.r ≪ (volume : Measure ℝ) :=
    Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hden : c.measure ≪ base c.l c.r :=
    withDensity_absolutelyContinuous _ _
  exact (hden.trans hbase) (by simp : (volume : Measure ℝ) {q} = 0)

theorem barycenter_formula (c : DensityCell) :
    mean c.measure = ∫ x in Icc c.l c.r, c.p x*x ∂volume := by
  exact density_integral c (fun x => x)

theorem barycenter_in_cell (c : DensityCell) :
    mean c.measure ∈ Icc c.l c.r :=
  mean_mem_Icc c.measure c.l c.r (density_measure_support c)

noncomputable def cellSigned (c : DensityCell) : SignedMeasure ℝ :=
  (Measure.dirac (mean c.measure)).toSignedMeasure - c.measure.toSignedMeasure

noncomputable def cellJordan (c : DensityCell) : JordanDecomposition ℝ where
  posPart := Measure.dirac (mean c.measure)
  negPart := c.measure
  posPart_finite := inferInstance
  negPart_finite := inferInstance
  mutuallySingular := by
    refine ⟨({mean c.measure} : Set ℝ)ᶜ, (measurableSet_singleton (mean c.measure)).compl, ?_, ?_⟩
    · simp [Measure.dirac_apply]
    · simpa only [compl_compl] using density_no_atom c (mean c.measure)

theorem cell_jordan_exact (c : DensityCell) :
    (cellSigned c).toJordanDecomposition = cellJordan c := by
  apply SignedMeasure.toJordanDecomposition_eq
  rfl

-- Standard signed integral, defined on Mathlib's actual SignedMeasure type
-- using its unique Jordan decomposition. Use only with total-variation
-- integrable functions for the mathematical signed integral.
noncomputable def signedIntegral (s : SignedMeasure ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ x, f x ∂s.toJordanDecomposition.posPart) -
  (∫ x, f x ∂s.toJordanDecomposition.negPart)

theorem signed_integral_eq_defect (c : DensityCell) (f : ℝ → ℝ) :
    signedIntegral (cellSigned c) f = cellDefect c.measure f := by
  unfold signedIntegral
  rw [cell_jordan_exact]
  change (∫ x, f x ∂Measure.dirac (mean c.measure)) -
    (∫ x, f x ∂c.measure) = cellDefect c.measure f
  rw [integral_dirac]
  rfl

theorem signed_integrable_of_density_integrable (c : DensityCell) (f : ℝ → ℝ)
    (hf : Integrable f c.measure) :
    Integrable f (cellSigned c).totalVariation := by
  rw [SignedMeasure.totalVariation, cell_jordan_exact]
  change Integrable f (Measure.dirac (mean c.measure) + c.measure)
  exact integrable_dirac.add_measure hf

theorem signed_defect_zero_mass (c : DensityCell) :
    cellSigned c univ = 0 := by
  unfold cellSigned
  rw [Measure.toSignedMeasure_sub_apply MeasurableSet.univ]
  simp [measureReal_def]

theorem signed_defect_zero_first_moment (c : DensityCell) :
    Integrable (fun x : ℝ => x) (cellSigned c).totalVariation ∧
    signedIntegral (cellSigned c) (fun x => x) = 0 := by
  refine ⟨signed_integrable_of_density_integrable c _ ?_, ?_⟩
  · exact (bounded_moments_integrable c.measure c.l c.r (density_measure_support c)).1
  · rw [signed_integral_eq_defect]
    exact cell_defect_linear c.measure

theorem single_cell_response (c : DensityCell) (f d dd : ℝ → ℝ)
    (C W : ℝ) (hC : 0 ≤ C) (hW : 0 ≤ W) (hf : Measurable f)
    (hd : ∀ z ∈ Icc c.l c.r, HasDerivAt f (d z) z)
    (hdd : ∀ z ∈ Icc c.l c.r, HasDerivAt d (dd z) z)
    (hcurv : ∀ z ∈ Icc c.l c.r, |dd z| ≤ C*W) :
    Integrable f (cellSigned c).totalVariation ∧
    Integrable (fun x => c.p x*f x) (base c.l c.r) ∧
    signedIntegral (cellSigned c) f =
      f (mean c.measure) - (∫ x in Icc c.l c.r, c.p x*f x ∂volume) ∧
    |signedIntegral (cellSigned c) f| ≤
      (C*W/8)*(∫ x in Icc c.l c.r, (c.p x)⁻¹ ∂volume) := by
  have hM := mul_nonneg hC hW
  obtain ⟨hfi,hbound⟩ := cell_response_le_eighth c.measure c.l c.r
    (density_measure_support c) f d dd (C*W) hM
    hf.aestronglyMeasurable hd hdd hcurv
  have hw := reciprocal_width_le c.l c.r c.ordered c.p c.positive
    c.density_integrable c.reciprocal_integrable c.mass_one
  refine ⟨signed_integrable_of_density_integrable c f hfi,
    (density_integrable_iff c f).mp hfi, ?_, ?_⟩
  · rw [signed_integral_eq_defect, cellDefect, density_integral]
    rfl
  · rw [signed_integral_eq_defect]
    calc
      |cellDefect c.measure f| ≤ C*W*(c.r-c.l)^2/8 := hbound
      _ = (C*W/8)*(c.r-c.l)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hw (div_nonneg hM (by norm_num))

noncomputable def boundedCell (l r : ℝ) (hlr : l ≤ r) (p : ℝ → ℝ)
    (a b : ℝ) (ha : 0 < a)
    (hm : AEMeasurable p (base l r))
    (hb : ∀ᵐ x ∂(base l r), p x ∈ Icc a b)
    (hmass : (∫ x, p x ∂(base l r)) = 1) : DensityCell where
  l := l
  r := r
  ordered := hlr
  p := p
  positive := by
    filter_upwards [hb] with x hx
    exact ha.trans_le hx.1
  density_integrable := by
    haveI : IsFiniteMeasure (base l r) := by unfold base; infer_instance
    exact (bounded_density_integrable (base l r) p a b ha hm hb).1
  reciprocal_integrable := by
    haveI : IsFiniteMeasure (base l r) := by unfold base; infer_instance
    exact (bounded_density_integrable (base l r) p a b ha hm hb).2
  mass_one := hmass

theorem single_cell_response_bounded (l r : ℝ) (hlr : l ≤ r) (p : ℝ → ℝ)
    (a b : ℝ) (ha : 0 < a)
    (hm : AEMeasurable p (base l r))
    (hb : ∀ᵐ x ∂(base l r), p x ∈ Icc a b)
    (hmass : (∫ x, p x ∂(base l r)) = 1)
    (f d dd : ℝ → ℝ) (C W : ℝ) (hC : 0 ≤ C) (hW : 0 ≤ W)
    (hf : Measurable f)
    (hd : ∀ z ∈ Icc l r, HasDerivAt f (d z) z)
    (hdd : ∀ z ∈ Icc l r, HasDerivAt d (dd z) z)
    (hcurv : ∀ z ∈ Icc l r, |dd z| ≤ C*W) :
    let c := boundedCell l r hlr p a b ha hm hb hmass
    Integrable f (cellSigned c).totalVariation ∧
    |signedIntegral (cellSigned c) f| ≤ (C*W/8)*(∫ x in Icc l r, (p x)⁻¹ ∂volume) := by
  let c := boundedCell l r hlr p a b ha hm hb hmass
  have h := single_cell_response c f d dd C W hC hW hf hd hdd hcurv
  exact ⟨h.1,h.2.2.2⟩

#print axioms density_measure_probability
#print axioms density_measure_support
#print axioms density_integral
#print axioms density_integrable_iff
#print axioms density_no_atom
#print axioms barycenter_formula
#print axioms barycenter_in_cell
#print axioms cell_jordan_exact
#print axioms signed_integral_eq_defect
#print axioms signed_integrable_of_density_integrable
#print axioms signed_defect_zero_mass
#print axioms signed_defect_zero_first_moment
#print axioms single_cell_response
#print axioms single_cell_response_bounded

end Wariorge.CellResponse


/-!
F03-A R02: quantile endpoints on the nonnegative half-line.
Locally integrable densities may be merely measurable and positive almost
everywhere. Unbounded cumulative mass is explicit; a uniform positive
lower bound is independently shown sufficient. The construction uses
the intermediate value theorem, not an assumed inverse function.
The preceding verified F02-E R02 module is preserved verbatim.
-/
namespace Wariorge.Quantile
open Filter Wariorge.CellResponse
open scoped Interval

noncomputable def cumulative (p : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..t, p x

structure HalfLineDensity where
  p : ℝ → ℝ
  local_integrable : ∀ R : ℝ, 0 ≤ R → IntegrableOn p (Icc 0 R) volume
  local_positive : ∀ R : ℝ, 0 ≤ R → ∀ᵐ x ∂(base 0 R), 0 < p x
  unbounded : ∀ y : ℝ, ∃ t : ℝ, 0 ≤ t ∧ y ≤ cumulative p t

theorem cumulative_zero (p : ℝ → ℝ) : cumulative p 0 = 0 := by
  simp [cumulative]

theorem cumulative_eq_closed (p : ℝ → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    cumulative p t = ∫ x in Icc 0 t, p x ∂volume := by
  rw [cumulative, intervalIntegral.integral_of_le ht, integral_Icc_eq_integral_Ioc]

theorem cumulative_continuous_on (p : ℝ → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hp : IntegrableOn p (Icc 0 R) volume) :
    ContinuousOn (cumulative p) (Icc 0 R) := by
  have hi : IntegrableOn p (uIcc 0 R) volume := by
    rw [uIcc_of_le hR]
    exact hp
  have hc := intervalIntegral.continuousOn_primitive_interval hi
  rw [uIcc_of_le hR] at hc
  exact hc

theorem local_integrable_cell (P : HalfLineDensity) (l r : ℝ)
    (hl : 0 ≤ l) (hlr : l ≤ r) :
    IntegrableOn P.p (Icc l r) volume := by
  apply (P.local_integrable r (hl.trans hlr)).mono_set
  intro x hx
  exact ⟨hl.trans hx.1, hx.2⟩

theorem local_positive_cell (P : HalfLineDensity) (l r : ℝ)
    (hl : 0 ≤ l) (hlr : l ≤ r) :
    ∀ᵐ x ∂(base l r), 0 < P.p x := by
  have hsub : Icc l r ⊆ Icc 0 r := fun x hx => ⟨hl.trans hx.1,hx.2⟩
  have hle : base l r ≤ base 0 r := Measure.restrict_mono hsub le_rfl
  exact ae_mono hle (P.local_positive r (hl.trans hlr))

theorem positive_cell_integral (p : ℝ → ℝ) (l r : ℝ) (hlr : l < r)
    (hp : IntegrableOn p (Icc l r) volume)
    (hpos : ∀ᵐ x ∂(base l r), 0 < p x) :
    0 < ∫ x in Icc l r, p x ∂volume := by
  have hn : 0 ≤ᵐ[base l r] p := by
    filter_upwards [hpos] with x hx
    exact hx.le
  have hnonneg : 0 ≤ ∫ x, p x ∂(base l r) := integral_nonneg_of_ae hn
  change 0 < ∫ x, p x ∂(base l r)
  by_contra! hle
  have he : (∫ x, p x ∂(base l r)) = 0 := le_antisymm hle hnonneg
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hp).mp he
  have hfalse : ∀ᵐ x ∂(base l r), False := by
    filter_upwards [hpos,hz] with x hx heq
    change p x = 0 at heq
    exact (ne_of_gt hx) heq
  have hzero : (base l r) univ = 0 := by
    simpa [ae_iff] using hfalse
  change (volume : Measure ℝ).restrict (Icc l r) univ = 0 at hzero
  rw [Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.ofReal_eq_zero] at hzero
  linarith

theorem cumulative_difference (P : HalfLineDensity) (l r : ℝ)
    (hl : 0 ≤ l) (hlr : l ≤ r) :
    cumulative P.p r - cumulative P.p l =
      ∫ x in Icc l r, P.p x ∂volume := by
  have h0 : IntervalIntegrable P.p volume 0 l :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hl).mpr (P.local_integrable l hl)
  have h1 : IntervalIntegrable P.p volume l r :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hlr).mpr
      (local_integrable_cell P l r hl hlr)
  have hadd := intervalIntegral.integral_add_adjacent_intervals h0 h1
  rw [intervalIntegral.integral_of_le hlr, ← integral_Icc_eq_integral_Ioc] at hadd
  change cumulative P.p l + (∫ x in Icc l r, P.p x ∂volume) =
    cumulative P.p r at hadd
  linarith only [hadd]

theorem cumulative_strictMonoOn (P : HalfLineDensity) :
    StrictMonoOn (cumulative P.p) (Ici 0) := by
  intro l hl r hr hlr
  have hd := cumulative_difference P l r hl hlr.le
  have hp := positive_cell_integral P.p l r hlr
    (local_integrable_cell P l r hl hlr.le) (local_positive_cell P l r hl hlr.le)
  linarith only [hd,hp]

theorem cumulative_lower_bound (p : ℝ → ℝ) (a R : ℝ) (hR : 0 ≤ R)
    (hp : IntegrableOn p (Icc 0 R) volume)
    (hlo : ∀ᵐ x ∂(base 0 R), a ≤ p x) :
    a*R ≤ cumulative p R := by
  haveI : IsFiniteMeasure (base 0 R) := by unfold base; infer_instance
  have hi : Integrable (fun _ : ℝ => a) (base 0 R) := integrable_const _
  have hh := integral_mono_ae hi hp hlo
  have hc : (∫ _ : ℝ, a ∂(base 0 R)) = a*R := by
    rw [integral_const]
    change (base 0 R).real univ * a = a*R
    have hw : (base 0 R).real univ = R := by
      change ((volume : Measure ℝ).restrict (Icc 0 R)).real univ = R
      rw [Wariorge.ReciprocalWidth.volume_cell_width 0 R hR, sub_zero]
    rw [hw, mul_comm]
  rw [hc] at hh
  rw [cumulative_eq_closed p R hR]
  exact hh

theorem cumulative_unbounded_of_lower (p : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (hp : ∀ R : ℝ, 0 ≤ R → IntegrableOn p (Icc 0 R) volume)
    (hlo : ∀ R : ℝ, 0 ≤ R → ∀ᵐ x ∂(base 0 R), a ≤ p x) :
    ∀ y : ℝ, ∃ t : ℝ, 0 ≤ t ∧ y ≤ cumulative p t := by
  intro y
  let R := max 0 y / a
  have hR : 0 ≤ R := div_nonneg (le_max_left 0 y) ha.le
  refine ⟨R,hR,?_⟩
  have hlow := cumulative_lower_bound p a R hR (hp R hR) (hlo R hR)
  have he : a*R = max 0 y := by
    dsimp [R]
    field_simp [ne_of_gt ha]
  rw [he] at hlow
  exact (le_max_right 0 y).trans hlow

theorem quantile_exists_unique (P : HalfLineDensity) (t : ℝ) (ht : 0 ≤ t) :
    ∃! x : ℝ, 0 ≤ x ∧ cumulative P.p x = t := by
  obtain ⟨R,hR,hbig⟩ := P.unbounded t
  have hc := cumulative_continuous_on P.p R hR (P.local_integrable R hR)
  have hm : t ∈ Icc (cumulative P.p 0) (cumulative P.p R) := by
    rw [cumulative_zero]
    exact ⟨ht,hbig⟩
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hR hc hm
  refine ⟨x,⟨hx.1,he⟩,?_⟩
  intro z hz
  apply (cumulative_strictMonoOn P).injOn
    (show z ∈ Ici (0 : ℝ) from hz.1)
    (show x ∈ Ici (0 : ℝ) from hx.1)
  exact hz.2.trans he.symm

noncomputable def boundary (P : HalfLineDensity) (n : ℕ) : ℝ :=
  Classical.choose (quantile_exists_unique P (n : ℝ) (Nat.cast_nonneg n)).exists

theorem boundary_spec (P : HalfLineDensity) (n : ℕ) :
    0 ≤ boundary P n ∧ cumulative P.p (boundary P n) = (n : ℝ) :=
  Classical.choose_spec (quantile_exists_unique P (n : ℝ) (Nat.cast_nonneg n)).exists

theorem boundary_zero (P : HalfLineDensity) : boundary P 0 = 0 := by
  apply (cumulative_strictMonoOn P).injOn
    (show boundary P 0 ∈ Ici (0 : ℝ) from (boundary_spec P 0).1)
    (show (0 : ℝ) ∈ Ici (0 : ℝ) from by change (0 : ℝ) ≤ 0; exact le_rfl)
  rw [(boundary_spec P 0).2, cumulative_zero]
  norm_num

theorem boundary_strictMono (P : HalfLineDensity) : StrictMono (boundary P) := by
  intro n m hnm
  have hn := boundary_spec P n
  have hm := boundary_spec P m
  have hcast : (n : ℝ) < (m : ℝ) := by exact_mod_cast hnm
  by_contra! hle
  have hmon := (cumulative_strictMonoOn P).monotoneOn
    (show boundary P m ∈ Ici (0 : ℝ) from hm.1)
    (show boundary P n ∈ Ici (0 : ℝ) from hn.1) hle
  rw [hm.2,hn.2] at hmon
  exact (not_le_of_gt hcast) hmon

theorem boundary_tendsto_atTop (P : HalfLineDensity) :
    Tendsto (boundary P) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  let B : ℝ := max 0 b
  have hB : 0 ≤ B := le_max_left _ _
  obtain ⟨N,hN⟩ := exists_nat_gt (cumulative P.p B)
  refine ⟨N,?_⟩
  intro n hn
  have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hbig : cumulative P.p B < (n : ℝ) := hN.trans_le hcast
  have hs := boundary_spec P n
  have hgt : B < boundary P n := by
    by_contra! hle
    have hmon := (cumulative_strictMonoOn P).monotoneOn
      (show boundary P n ∈ Ici (0 : ℝ) from hs.1)
      (show B ∈ Ici (0 : ℝ) from hB) hle
    rw [hs.2] at hmon
    exact (not_le_of_gt hbig) hmon
  exact (le_max_right 0 b).trans hgt.le

theorem boundary_cell_mass (P : HalfLineDensity) (n : ℕ) :
    (∫ x in Icc (boundary P n) (boundary P (n+1)), P.p x ∂volume) = 1 := by
  have hlt : boundary P n < boundary P (n+1) :=
    boundary_strictMono P (Nat.lt_succ_self n)
  have hd := cumulative_difference P (boundary P n) (boundary P (n+1))
    (boundary_spec P n).1 hlt.le
  rw [(boundary_spec P (n+1)).2, (boundary_spec P n).2] at hd
  push_cast at hd
  linarith only [hd]

noncomputable def quantileCell (P : HalfLineDensity)
    (hrec : ∀ R : ℝ, 0 ≤ R → IntegrableOn (fun x => (P.p x)⁻¹) (Icc 0 R) volume)
    (n : ℕ) : DensityCell where
  l := boundary P n
  r := boundary P (n+1)
  ordered := (boundary_strictMono P (Nat.lt_succ_self n)).le
  p := P.p
  positive := local_positive_cell P _ _ (boundary_spec P n).1
    (boundary_strictMono P (Nat.lt_succ_self n)).le
  density_integrable := local_integrable_cell P _ _ (boundary_spec P n).1
    (boundary_strictMono P (Nat.lt_succ_self n)).le
  reciprocal_integrable := by
    apply (hrec (boundary P (n+1)) (boundary_spec P (n+1)).1).mono_set
    intro x hx
    exact ⟨(boundary_spec P n).1.trans hx.1,hx.2⟩
  mass_one := boundary_cell_mass P n

theorem boundary_cell_normalized (P : HalfLineDensity)
    (hrec : ∀ R : ℝ, 0 ≤ R → IntegrableOn (fun x => (P.p x)⁻¹) (Icc 0 R) volume)
    (n : ℕ) :
    (quantileCell P hrec n).measure univ = 1 ∧
      (∀ᵐ x ∂(quantileCell P hrec n).measure,
        x ∈ Icc (boundary P n) (boundary P (n+1))) := by
  refine ⟨?_,?_⟩
  · exact (density_measure_probability (quantileCell P hrec n)).measure_univ
  · exact density_measure_support (quantileCell P hrec n)

#print axioms cumulative_zero
#print axioms cumulative_eq_closed
#print axioms cumulative_continuous_on
#print axioms local_integrable_cell
#print axioms local_positive_cell
#print axioms positive_cell_integral
#print axioms cumulative_difference
#print axioms cumulative_strictMonoOn
#print axioms cumulative_lower_bound
#print axioms cumulative_unbounded_of_lower
#print axioms quantile_exists_unique
#print axioms boundary_spec
#print axioms boundary_zero
#print axioms boundary_strictMono
#print axioms boundary_tendsto_atTop
#print axioms boundary_cell_mass
#print axioms boundary_cell_normalized

end Wariorge.Quantile


/-!
F03-B R01: strict interiority and discrete populations.
The preceding F03-A R02 source is preserved verbatim.
The strict mean inequalities use only endpoint nullity, probability
normalization and bounded support. The subsequent population is an
actual countable sum of Dirac measures, not an abstract list of weights.
-/
namespace Wariorge.QuantilePopulation
open Filter Wariorge.CellMeasure Wariorge.CellResponse Wariorge.Quantile

theorem ae_ne_of_singleton_null (μ : Measure ℝ) (a : ℝ) (ha : μ {a} = 0) :
    ∀ᵐ x ∂μ, x ≠ a := by
  rw [ae_iff]
  have hset : {x : ℝ | ¬ x ≠ a} = {a} := by
    ext x
    simp
  rw [hset]
  exact ha

theorem prob_integral_strict_positive (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ → ℝ) (hi : Integrable f μ) (hp : ∀ᵐ x ∂μ, 0 < f x) :
    0 < ∫ x, f x ∂μ := by
  have hn : 0 ≤ᵐ[μ] f := by
    filter_upwards [hp] with x hx
    exact hx.le
  have hnn := integral_nonneg_of_ae hn
  by_contra! hle
  have he : (∫ x, f x ∂μ) = 0 := le_antisymm hle hnn
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp he
  have hfalse : ∀ᵐ x ∂μ, False := by
    filter_upwards [hp,hz] with x hx heq
    change f x = 0 at heq
    exact (ne_of_gt hx) heq
  have hzero : μ univ = 0 := by simpa [ae_iff] using hfalse
  have hone : μ univ = 1 := measure_univ
  rw [hone] at hzero
  exact one_ne_zero hzero

theorem mean_strict_interior (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (l r : ℝ) (hs : ∀ᵐ x ∂μ, x ∈ Icc l r)
    (hl : μ {l} = 0) (hr : μ {r} = 0) :
    mean μ ∈ Ioo l r := by
  have hi := (bounded_moments_integrable μ l r hs).1
  have hli : Integrable (fun x : ℝ => x-l) μ := hi.sub (integrable_const l)
  have hri : Integrable (fun x : ℝ => r-x) μ := (integrable_const r).sub hi
  have hlpos : ∀ᵐ x ∂μ, 0 < x-l := by
    filter_upwards [hs,ae_ne_of_singleton_null μ l hl] with x hx hne
    exact sub_pos.mpr (lt_of_le_of_ne hx.1 (Ne.symm hne))
  have hrpos : ∀ᵐ x ∂μ, 0 < r-x := by
    filter_upwards [hs,ae_ne_of_singleton_null μ r hr] with x hx hne
    exact sub_pos.mpr (lt_of_le_of_ne hx.2 hne)
  have hL := prob_integral_strict_positive μ (fun x => x-l) hli hlpos
  have hR := prob_integral_strict_positive μ (fun x => r-x) hri hrpos
  have heL : (∫ x, x-l ∂μ) = mean μ-l := by
    rw [integral_sub hi (integrable_const l), prob_integral_const]
    rfl
  have heR : (∫ x, r-x ∂μ) = r-mean μ := by
    rw [integral_sub (integrable_const r) hi, prob_integral_const]
    rfl
  rw [heL] at hL
  rw [heR] at hR
  exact ⟨sub_pos.mp hL,sub_pos.mp hR⟩

theorem density_barycenter_strict (c : DensityCell) :
    mean c.measure ∈ Ioo c.l c.r :=
  mean_strict_interior c.measure c.l c.r (density_measure_support c)
    (density_no_atom c c.l) (density_no_atom c c.r)

def ReciprocalLocal (P : HalfLineDensity) : Prop :=
  ∀ R : ℝ, 0 ≤ R → IntegrableOn (fun x => (P.p x)⁻¹) (Icc 0 R) volume

noncomputable def barycenter (P : HalfLineDensity) (hrec : ReciprocalLocal P)
    (n : ℕ) : ℝ := mean (quantileCell P hrec n).measure

variable (P : HalfLineDensity) (hrec : ReciprocalLocal P)

theorem barycenter_eq_integral (n : ℕ) :
    barycenter P hrec n =
      ∫ x in Icc (boundary P n) (boundary P (n+1)), P.p x*x ∂volume := by
  exact barycenter_formula (quantileCell P hrec n)

theorem barycenter_interlacing (n : ℕ) :
    boundary P n < barycenter P hrec n ∧
      barycenter P hrec n < boundary P (n+1) :=
  density_barycenter_strict (quantileCell P hrec n)

theorem barycenter_positive (n : ℕ) : 0 < barycenter P hrec n :=
  (boundary_spec P n).1.trans_lt (barycenter_interlacing P hrec n).1

theorem barycenter_strictMono : StrictMono (barycenter P hrec) := by
  intro n m hnm
  have hle : n+1 ≤ m := hnm
  have hbound := (boundary_strictMono P).monotone hle
  exact ((barycenter_interlacing P hrec n).2.trans_le hbound).trans
    (barycenter_interlacing P hrec m).1

theorem barycenter_tendsto_atTop :
    Tendsto (barycenter P hrec) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨N,hN⟩ := (tendsto_atTop_atTop.mp (boundary_tendsto_atTop P)) b
  exact ⟨N,fun n hn => (hN n hn).trans (barycenter_interlacing P hrec n).1.le⟩

theorem bounded_index_finite (R : ℝ) :
    {n : ℕ | barycenter P hrec n ≤ R}.Finite := by
  obtain ⟨N,hN⟩ := (tendsto_atTop_atTop.mp (barycenter_tendsto_atTop P hrec)) (R+1)
  apply (Set.finite_lt_nat N).subset
  intro n hn
  change barycenter P hrec n ≤ R at hn
  change n < N
  by_contra! hle
  have hh := hN n hle
  linarith only [hn,hh]

theorem bounded_population_finite (l r : ℝ) :
    (range (barycenter P hrec) ∩ Icc l r).Finite := by
  apply ((bounded_index_finite P hrec r).image (barycenter P hrec)).subset
  intro x hx
  obtain ⟨n,hn⟩ := hx.1
  refine ⟨n,?_,hn⟩
  change barycenter P hrec n ≤ r
  rw [hn]
  exact hx.2.2

-- Radial-to-energy map for a fixed spin row J.
noncomputable def rowEnergy (J : ℝ) (n : ℕ) : ℝ :=
  |J|+(barycenter P hrec n)^2

theorem row_energy_above_threshold (J : ℝ) (n : ℕ) :
    |J| < rowEnergy P hrec J n := by
  have h := barycenter_positive P hrec n
  unfold rowEnergy
  nlinarith only [sq_pos_of_pos h]

theorem row_energy_strictMono (J : ℝ) : StrictMono (rowEnergy P hrec J) := by
  intro n m hnm
  have hlt := barycenter_strictMono P hrec hnm
  have hp := barycenter_positive P hrec n
  have hm := barycenter_positive P hrec m
  have hprod := mul_pos (sub_pos.mpr hlt) (add_pos hm hp)
  unfold rowEnergy
  nlinarith only [hprod]

theorem row_energy_bounded_indices_finite (J R : ℝ) :
    {n : ℕ | rowEnergy P hrec J n ≤ R}.Finite := by
  apply (bounded_index_finite P hrec (max 1 R)).subset
  intro n hn
  change rowEnergy P hrec J n ≤ R at hn
  change barycenter P hrec n ≤ max 1 R
  by_contra! hlt
  have h1 : 1 < barycenter P hrec n := (le_max_left 1 R).trans_lt hlt
  have hR : R < barycenter P hrec n := (le_max_right 1 R).trans_lt hlt
  have hprod := mul_pos (barycenter_positive P hrec n) (sub_pos.mpr h1)
  unfold rowEnergy at hn
  nlinarith only [hn, hR, hprod, abs_nonneg J]

noncomputable def population : Measure ℝ :=
  Measure.sum (fun n : ℕ => Measure.dirac (barycenter P hrec n))

theorem population_atom_one (n : ℕ) :
    population P hrec {barycenter P hrec n} = 1 := by
  classical
  unfold population
  rw [Measure.sum_apply _ (measurableSet_singleton _)]
  rw [tsum_eq_single n]
  · exact Measure.dirac_apply_of_mem (mem_singleton _)
  · intro m hmn
    have he : barycenter P hrec m ≠ barycenter P hrec n :=
      fun he => hmn ((barycenter_strictMono P hrec).injective he)
    rw [Measure.dirac_apply, indicator_of_not_mem]
    exact fun h => he (mem_singleton_iff.mp h)

theorem population_off_range_zero (x : ℝ) (hx : x ∉ range (barycenter P hrec)) :
    population P hrec {x} = 0 := by
  unfold population
  rw [Measure.sum_apply _ (measurableSet_singleton _)]
  have he : (fun n : ℕ => Measure.dirac (barycenter P hrec n) {x}) = fun _ => 0 := by
    funext n
    rw [Measure.dirac_apply, indicator_of_not_mem]
    intro hn
    exact hx ⟨n,mem_singleton_iff.mp hn⟩
  rw [he]
  simp

theorem population_bounded_measure_finite (R : ℝ) :
    population P hrec (Iic R) < ∞ := by
  classical
  let s := (bounded_index_finite P hrec R).toFinset
  have hz : ∀ n : ℕ, n ∉ s → Measure.dirac (barycenter P hrec n) (Iic R) = 0 := by
    intro n hn
    rw [Measure.dirac_apply, indicator_of_not_mem]
    intro hmem
    apply hn
    change n ∈ (bounded_index_finite P hrec R).toFinset
    exact (Set.Finite.mem_toFinset (bounded_index_finite P hrec R)).mpr hmem
  have he : (∑' n : ℕ, Measure.dirac (barycenter P hrec n) (Iic R)) =
      ∑ n ∈ s, Measure.dirac (barycenter P hrec n) (Iic R) :=
    tsum_eq_sum hz
  unfold population
  rw [Measure.sum_apply _ measurableSet_Iic, he]
  have hle : (∑ n ∈ s, Measure.dirac (barycenter P hrec n) (Iic R)) ≤
      ∑ _n ∈ s, (1 : ℝ≥0∞) := by
    apply Finset.sum_le_sum
    intro n hn
    have hh := measure_mono (subset_univ (Iic R)) (μ := Measure.dirac (barycenter P hrec n))
    simpa only [measure_univ] using hh
  have hfinite : (∑ _n ∈ s, (1 : ℝ≥0∞)) < ∞ := by simp
  exact hle.trans_lt hfinite

#print axioms ae_ne_of_singleton_null
#print axioms prob_integral_strict_positive
#print axioms mean_strict_interior
#print axioms density_barycenter_strict
#print axioms barycenter_eq_integral
#print axioms barycenter_interlacing
#print axioms barycenter_positive
#print axioms barycenter_strictMono
#print axioms barycenter_tendsto_atTop
#print axioms bounded_index_finite
#print axioms bounded_population_finite
#print axioms row_energy_above_threshold
#print axioms row_energy_strictMono
#print axioms row_energy_bounded_indices_finite
#print axioms population_atom_one
#print axioms population_off_range_zero
#print axioms population_bounded_measure_finite

end Wariorge.QuantilePopulation


/-!
F03-C R01: reciprocal cell budgets and thermal displacement.
The certified F03-B R02 source is retained verbatim. Finite blocks
of consecutive quantile cells telescope exactly. A common cumulative
upper bound at a coordinate cutoff controls the index of every
omitted cell. The final comparison uses the actual cell measure.
Global budget integration and countable-row tail assembly are subsequent
obligations; the abstract series comparison below isolates their interface.
-/
namespace Wariorge.GlobalCellEstimates
open Filter Wariorge.CellMeasure Wariorge.CellResponse Wariorge.Quantile
  Wariorge.QuantilePopulation Wariorge.ReciprocalWidth
open scoped Interval BigOperators

variable (P : HalfLineDensity) (hrec : ReciprocalLocal P)

noncomputable def cellWidth (n : ℕ) : ℝ :=
  boundary P (n+1) - boundary P n

noncomputable def reciprocalMass (n : ℕ) : ℝ :=
  ∫ x in Icc (boundary P n) (boundary P (n+1)), (P.p x)⁻¹ ∂volume

theorem cellWidth_nonneg (n : ℕ) : 0 ≤ cellWidth P n :=
  sub_nonneg.mpr ((boundary_strictMono P) (Nat.lt_succ_self n)).le

include hrec in
theorem reciprocalMass_ge_width (n : ℕ) :
    (cellWidth P n)^2 ≤ reciprocalMass P n := by
  let c := quantileCell P hrec n
  exact reciprocal_width_le c.l c.r c.ordered c.p c.positive
    c.density_integrable c.reciprocal_integrable c.mass_one

include hrec in
theorem reciprocalMass_nonneg (n : ℕ) : 0 ≤ reciprocalMass P n :=
  (sq_nonneg _).trans (reciprocalMass_ge_width P hrec n)

include hrec in
theorem reciprocal_cumulative_difference (l r : ℝ) (hl : 0 ≤ l)
    (hlr : l ≤ r) :
    cumulative (fun x => (P.p x)⁻¹) r -
      cumulative (fun x => (P.p x)⁻¹) l =
      ∫ x in Icc l r, (P.p x)⁻¹ ∂volume := by
  have h0 : IntervalIntegrable (fun x => (P.p x)⁻¹) volume 0 l :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hl).mpr (hrec l hl)
  have hi : IntegrableOn (fun x => (P.p x)⁻¹) (Icc l r) volume := by
    apply (hrec r (hl.trans hlr)).mono_set
    intro x hx
    exact ⟨hl.trans hx.1,hx.2⟩
  have h1 : IntervalIntegrable (fun x => (P.p x)⁻¹) volume l r :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hlr).mpr hi
  have hadd := intervalIntegral.integral_add_adjacent_intervals h0 h1
  rw [intervalIntegral.integral_of_le hlr, ← integral_Icc_eq_integral_Ioc] at hadd
  change cumulative (fun x => (P.p x)⁻¹) l +
    (∫ x in Icc l r, (P.p x)⁻¹ ∂volume) =
      cumulative (fun x => (P.p x)⁻¹) r at hadd
  linarith only [hadd]

include hrec in
theorem reciprocal_cumulative_mono (l r : ℝ) (hl : 0 ≤ l)
    (hlr : l ≤ r) :
    cumulative (fun x => (P.p x)⁻¹) l ≤
      cumulative (fun x => (P.p x)⁻¹) r := by
  have hpos := local_positive_cell P l r hl hlr
  have hn : ∀ᵐ x ∂(base l r), 0 ≤ (P.p x)⁻¹ := by
    filter_upwards [hpos] with x hx
    exact inv_nonneg.mpr hx.le
  have hi := integral_nonneg_of_ae hn
  have hd := reciprocal_cumulative_difference P hrec l r hl hlr
  change 0 ≤ ∫ x in Icc l r, (P.p x)⁻¹ ∂volume at hi
  linarith only [hd,hi]

include hrec in
theorem reciprocalMass_block (K N : ℕ) :
    (∑ n ∈ Finset.range N, reciprocalMass P (K+n)) =
      cumulative (fun x => (P.p x)⁻¹) (boundary P (K+N)) -
      cumulative (fun x => (P.p x)⁻¹) (boundary P K) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hd := reciprocal_cumulative_difference P hrec
      (boundary P (K+N)) (boundary P (K+N+1))
      (boundary_spec P (K+N)).1
      ((boundary_strictMono P) (Nat.lt_succ_self (K+N))).le
    change cumulative (fun x => (P.p x)⁻¹) (boundary P (K+N+1)) -
      cumulative (fun x => (P.p x)⁻¹) (boundary P (K+N)) =
      reciprocalMass P (K+N) at hd
    rw [← hd]
    rw [show K + (N+1) = K+N+1 by omega]
    ring

include hrec in
theorem squared_width_block_le (K N : ℕ) :
    (∑ n ∈ Finset.range N, (cellWidth P (K+n))^2) ≤
      cumulative (fun x => (P.p x)⁻¹) (boundary P (K+N)) -
      cumulative (fun x => (P.p x)⁻¹) (boundary P K) := by
  calc
    _ ≤ ∑ n ∈ Finset.range N, reciprocalMass P (K+n) := by
      apply Finset.sum_le_sum
      intro n hn
      exact reciprocalMass_ge_width P hrec (K+n)
    _ = _ := reciprocalMass_block P hrec K N

theorem cutoff_precedes_boundary (U : ℝ) (hU : 0 ≤ U) (K : ℕ)
    (hK : cumulative P.p U ≤ (K : ℝ)) : U ≤ boundary P K := by
  by_contra! hlt
  have h := cumulative_strictMonoOn P
    (show boundary P K ∈ Ici (0 : ℝ) from (boundary_spec P K).1)
    (show U ∈ Ici (0 : ℝ) from hU) hlt
  rw [(boundary_spec P K).2] at h
  exact (not_lt_of_ge hK) h

include hrec in
theorem squared_width_tail_budget (U B : ℝ) (hU : 0 ≤ U) (K N : ℕ)
    (hK : cumulative P.p U ≤ (K : ℝ))
    (hB : cumulative (fun x => (P.p x)⁻¹) (boundary P (K+N)) ≤ B) :
    (∑ n ∈ Finset.range N, (cellWidth P (K+n))^2) ≤
      B - cumulative (fun x => (P.p x)⁻¹) U := by
  have h := squared_width_block_le P hrec K N
  have hm := reciprocal_cumulative_mono P hrec U (boundary P K) hU
    (cutoff_precedes_boundary P U hU K hK)
  linarith only [h,hm,hB]

theorem cell_displacement (n : ℕ) (x : ℝ)
    (hx : x ∈ Icc (boundary P n) (boundary P (n+1))) :
    |x-barycenter P hrec n| ≤ cellWidth P n := by
  have hm := barycenter_interlacing P hrec n
  rw [abs_le]
  constructor <;> unfold cellWidth <;> linarith [hx.1,hx.2,hm.1,hm.2]

theorem thermal_square_bound (x m L : ℝ) (hL : 0 ≤ L)
    (h : |x-m| ≤ L) : x^2/2-L^2 ≤ m^2 := by
  have hp : 0 ≤ L - (x-m) := sub_nonneg.mpr ((abs_le.mp h).2)
  have hm : 0 ≤ L + (x-m) := by linarith [(abs_le.mp h).1]
  have hprod := mul_nonneg hp hm
  nlinarith only [hprod,sq_nonneg (x-2*m)]

theorem thermal_weight_bound (J β x m L : ℝ) (hβ : 0 ≤ β)
    (hL : 0 ≤ L) (h : |x-m| ≤ L) :
    Real.exp (-β*(|J|+m^2)) ≤
      Real.exp (β*L^2) * Real.exp (-(β/2)*(|J|+x^2)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hs := thermal_square_bound x m L hL h
  have h1 := mul_nonneg hβ (sub_nonneg.mpr hs)
  have h2 := mul_nonneg hβ (abs_nonneg J)
  nlinarith only [h1,h2]

theorem thermal_cell_average (J β L : ℝ) (hβ : 0 ≤ β)
    (hL : 0 ≤ L) (n : ℕ) (hw : cellWidth P n ≤ L) :
    Real.exp (-β*rowEnergy P hrec J n) ≤
      Real.exp (β*L^2) *
        (∫ x, Real.exp (-(β/2)*(|J|+x^2)) ∂(quantileCell P hrec n).measure) := by
  let c := quantileCell P hrec n
  haveI : IsProbabilityMeasure c.measure := density_measure_probability c
  let f : ℝ → ℝ := fun x => Real.exp (-(β/2)*(|J|+x^2))
  have hf : Continuous f := by
    unfold f
    fun_prop
  have hi : Integrable f c.measure := by
    refine Integrable.of_mem_Icc 0 1 hf.aemeasurable ?_
    filter_upwards [] with x
    change f x ∈ Icc (0 : ℝ) 1
    refine ⟨(Real.exp_pos _).le,?_⟩
    change Real.exp (-(β/2)*(|J|+x^2)) ≤ 1
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (add_nonneg (abs_nonneg _) (sq_nonneg _))
  have hle : ∀ᵐ x ∂c.measure,
      Real.exp (-β*rowEnergy P hrec J n) ≤ Real.exp (β*L^2)*f x := by
    filter_upwards [density_measure_support c] with x hx
    have hd := (cell_displacement P hrec n x hx).trans hw
    exact thermal_weight_bound J β x (barycenter P hrec n) L hβ hL hd
  have hh := integral_mono_ae (integrable_const _) (hi.const_mul _) hle
  rw [prob_integral_const, integral_const_mul] at hh
  exact hh

-- Countable-row/cell series comparison, once the actual reciprocal budget
-- or thermal majorant has been proved summable.
theorem response_abs_summable {ι : Type*} (a budget : ι → ℝ)
    (hb : Summable budget) (h : ∀ i, |a i| ≤ budget i) :
    Summable (fun i => |a i|) :=
  Summable.of_nonneg_of_le (fun i => abs_nonneg _) h hb

theorem response_total_bound {ι : Type*} (a budget : ι → ℝ)
    (hb : Summable budget) (h : ∀ i, |a i| ≤ budget i) :
    (∑' i, |a i|) ≤ ∑' i, budget i :=
  (response_abs_summable a budget hb h).tsum_le_tsum h hb

#print axioms cellWidth_nonneg
#print axioms reciprocalMass_ge_width
#print axioms reciprocalMass_nonneg
#print axioms reciprocal_cumulative_difference
#print axioms reciprocal_cumulative_mono
#print axioms reciprocalMass_block
#print axioms squared_width_block_le
#print axioms cutoff_precedes_boundary
#print axioms squared_width_tail_budget
#print axioms cell_displacement
#print axioms thermal_square_bound
#print axioms thermal_weight_bound
#print axioms thermal_cell_average
#print axioms response_abs_summable
#print axioms response_total_bound

end Wariorge.GlobalCellEstimates


/-!
F03-D R01: actual infinite cell integrals, coordinate tail domination,
and countable row assembly. The certified F03-C R02 prefix is unchanged.
All global integrability, envelope and thermal hypotheses are explicit.
No assumption of summability of the discrete population is made.
-/
namespace Wariorge.InfiniteCellAssembly
open Filter Wariorge.CellMeasure Wariorge.CellResponse Wariorge.Quantile
  Wariorge.QuantilePopulation Wariorge.GlobalCellEstimates
open scoped Interval BigOperators

variable (P : HalfLineDensity) (hrec : ReciprocalLocal P)

-- Open-left cells are disjoint; the omitted endpoint has zero volume.
def cellSet (K n : ℕ) : Set ℝ :=
  Ioc (boundary P (K+n)) (boundary P (K+n+1))

theorem cellSet_measurable (K n : ℕ) : MeasurableSet (cellSet P K n) :=
  measurableSet_Ioc

theorem cellSet_disjoint (K : ℕ) : Pairwise (fun n m : ℕ => Disjoint (cellSet P K n) (cellSet P K m)) := by
  intro n m hne
  apply Set.disjoint_left.mpr
  intro x hx hy
  change boundary P (K+n) < x ∧ x ≤ boundary P (K+n+1) at hx
  change boundary P (K+m) < x ∧ x ≤ boundary P (K+m+1) at hy
  rcases lt_or_gt_of_ne hne with h | h
  · have hle : K+n+1 ≤ K+m := by omega
    exact (not_lt_of_ge (hx.2.trans ((boundary_strictMono P).monotone hle))) hy.1
  · have hle : K+m+1 ≤ K+n := by omega
    exact (not_lt_of_ge (hy.2.trans ((boundary_strictMono P).monotone hle))) hx.1

theorem cellSet_union (K : ℕ) : (⋃ n : ℕ, cellSet P K n) = Ioi (boundary P K) := by
  ext x
  constructor
  · intro hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    change boundary P (K+n) < x ∧ x ≤ boundary P (K+n+1) at hn
    exact ((boundary_strictMono P).monotone (by omega : K ≤ K+n)).trans_lt hn.1
  · intro hx
    change boundary P K < x at hx
    have hex : ∃ n : ℕ, x ≤ boundary P (K+n) := by
      obtain ⟨N,hN⟩ := (tendsto_atTop_atTop.mp (boundary_tendsto_atTop P)) x
      exact ⟨N,hN (K+N) (by omega)⟩
    let n := Nat.find hex
    have hn : x ≤ boundary P (K+n) := Nat.find_spec hex
    have hn0 : n ≠ 0 := by
      intro he
      rw [he, Nat.add_zero] at hn
      exact (not_le_of_gt hx) hn
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hmin : ¬ x ≤ boundary P (K+m) := by
      apply Nat.find_min hex
      change m < n
      omega
    apply mem_iUnion.mpr
    refine ⟨m,?_⟩
    change boundary P (K+m) < x ∧ x ≤ boundary P (K+m+1)
    refine ⟨lt_of_not_ge hmin,?_⟩
    rw [hm] at hn
    simpa only [Nat.add_assoc, Nat.succ_eq_add_one] using hn

-- A reusable monotonicity lemma for nonnegative integrands on nested sets.
theorem integral_subset_nonneg (f : ℝ → ℝ) (s t : Set ℝ)
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t)
    (hi : IntegrableOn f t volume) (hn : ∀ᵐ x ∂((volume : Measure ℝ).restrict t), 0 ≤ f x) :
    (∫ x in s, f x ∂volume) ≤ ∫ x in t, f x ∂volume := by
  have hle : (volume : Measure ℝ).restrict s ≤ volume.restrict t :=
    Measure.restrict_mono hst le_rfl
  have hsi : IntegrableOn f s volume := hi.mono_set hst
  have hsi' : Integrable (s.indicator f) (volume : Measure ℝ) :=
    (integrable_indicator_iff hs).mpr hsi
  have hti' : Integrable (t.indicator f) (volume : Measure ℝ) :=
    (integrable_indicator_iff ht).mpr hi
  have hn' : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ t → 0 ≤ f x :=
    (ae_restrict_iff' ht).mp hn
  have hpoint : ∀ᵐ x ∂(volume : Measure ℝ), s.indicator f x ≤ t.indicator f x := by
    filter_upwards [hn'] with x hx
    by_cases hxs : x ∈ s
    · rw [indicator_of_mem hxs, indicator_of_mem (hst hxs)]
    · rw [indicator_of_not_mem hxs]
      by_cases hxt : x ∈ t
      · rw [indicator_of_mem hxt]
        exact hx hxt
      · rw [indicator_of_not_mem hxt]
  have hh := integral_mono_ae hsi' hti' hpoint
  rw [integral_indicator hs, integral_indicator ht] at hh
  exact hh

set_option maxHeartbeats 800000 in
theorem cell_integral_exact (f : ℝ → ℝ) (K : ℕ)
    (hi : IntegrableOn f (Ioi (boundary P K)) volume) :
    (∑' n : ℕ, ∫ x in Icc (boundary P (K+n)) (boundary P (K+n+1)), f x ∂volume) =
      ∫ x in Ioi (boundary P K), f x ∂volume := by
  have hu : IntegrableOn f (⋃ n : ℕ, cellSet P K n) volume := by
    rw [cellSet_union P K]
    exact hi
  have he : (∫ x in ⋃ n : ℕ, cellSet P K n, f x ∂volume) =
      ∑' n : ℕ, ∫ x in cellSet P K n, f x ∂volume := by
    first
    | exact integral_iUnion (cellSet_measurable P K) (cellSet_disjoint P K) hu
    | exact integral_iUnion (cellSet_disjoint P K) (cellSet_measurable P K) hu
    | exact integral_iUnion (f := f) (μ := volume) (cellSet_measurable P K) (cellSet_disjoint P K) hu
  rw [cellSet_union P K] at he
  rw [he]
  apply tsum_congr
  intro n
  exact integral_Icc_eq_integral_Ioc

-- Nonnegative finite sums with a uniform upper bound are summable.
theorem summable_from_finite_bound {ι : Type*} (a : ι → ℝ) (B : ℝ)
    (ha : ∀ i, 0 ≤ a i)
    (hB : ∀ s : Finset ι, (∑ i ∈ s, a i) ≤ B) : Summable a := by
  first
  | exact summable_of_sum_le ha hB
  | exact summable_of_sum_le ha B hB
  | exact?

theorem summable_from_range_bound (a : ℕ → ℝ) (B : ℝ)
    (ha : ∀ n, 0 ≤ a n)
    (hB : ∀ N, (∑ n ∈ Finset.range N, a n) ≤ B) : Summable a := by
  classical
  apply summable_from_finite_bound a B ha
  intro s
  let N := s.sup id + 1
  have hs : s ⊆ Finset.range N := by
    intro n hn
    apply Finset.mem_range.mpr
    have h := Finset.le_sup (f := id) hn
    change n ≤ s.sup id at h
    dsimp [N]
    omega
  exact (Finset.sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => ha n)).trans (hB N)

-- Arbitrary weighted cell integrals telescope over a finite block.
theorem weighted_block (f : ℝ → ℝ) (K N : ℕ)
    (hi : ∀ R : ℝ, 0 ≤ R → IntegrableOn f (Icc 0 R) volume) :
    (∑ n ∈ Finset.range N,
      ∫ x in Icc (boundary P (K+n)) (boundary P (K+n+1)), f x ∂volume) =
      ∫ x in Icc (boundary P K) (boundary P (K+N)), f x ∂volume := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hl : boundary P K ≤ boundary P (K+N) :=
      (boundary_strictMono P).monotone (by omega)
    have hr : boundary P (K+N) ≤ boundary P (K+N+1) :=
      (boundary_strictMono P).monotone (by omega)
    have hlocal (l r : ℝ) (h0 : 0 ≤ l) (hlr : l ≤ r) :
        IntervalIntegrable f volume l r := by
      apply (intervalIntegrable_iff_integrableOn_Icc_of_le hlr).mpr
      apply (hi r (h0.trans hlr)).mono_set
      intro x hx
      exact ⟨h0.trans hx.1,hx.2⟩
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hlocal _ _ (boundary_spec P K).1 hl)
      (hlocal _ _ (boundary_spec P (K+N)).1 hr)
    rw [intervalIntegral.integral_of_le hl, intervalIntegral.integral_of_le hr,
      intervalIntegral.integral_of_le (hl.trans hr)] at hadd
    rw [← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
      ← integral_Icc_eq_integral_Ioc] at hadd
    rw [show K+(N+1) = K+N+1 by omega]
    exact hadd

theorem weighted_cells_summable (f : ℝ → ℝ) (K : ℕ)
    (hi : IntegrableOn f (Ici 0) volume)
    (hn : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ici 0)), 0 ≤ f x) :
    Summable (fun n : ℕ =>
      ∫ x in Icc (boundary P (K+n)) (boundary P (K+n+1)), f x ∂volume) := by
  have hsub (l r : ℝ) (hl : 0 ≤ l) : Icc l r ⊆ Ici (0 : ℝ) :=
    fun x hx => hl.trans hx.1
  have hpos (l r : ℝ) (hl : 0 ≤ l) :
      ∀ᵐ x ∂((volume : Measure ℝ).restrict (Icc l r)), 0 ≤ f x :=
    ae_mono (Measure.restrict_mono (hsub l r hl) le_rfl) hn
  apply summable_from_range_bound _
    (∫ x in Ici (0 : ℝ), f x ∂volume)
  · intro n
    exact integral_nonneg_of_ae (hpos _ _ (boundary_spec P (K+n)).1)
  · intro N
    rw [weighted_block P f K N (fun R hR => hi.mono_set (hsub 0 R le_rfl))]
    exact integral_subset_nonneg f _ _ measurableSet_Icc measurableSet_Ici
      (hsub _ _ (boundary_spec P K).1) hi hn

theorem reciprocal_series_exact (K : ℕ)
    (hi : IntegrableOn (fun x => (P.p x)⁻¹) (Ici 0) volume) :
    (∑' n : ℕ, reciprocalMass P (K+n)) =
      ∫ x in Ioi (boundary P K), (P.p x)⁻¹ ∂volume := by
  apply cell_integral_exact P (fun x => (P.p x)⁻¹) K
  apply hi.mono_set
  intro x hx
  exact (boundary_spec P K).1.trans hx.le

theorem reciprocal_series_summable (K : ℕ)
    (hi : IntegrableOn (fun x => (P.p x)⁻¹) (Ici 0) volume)
    (hn : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ici 0)), 0 ≤ (P.p x)⁻¹) :
    Summable (fun n => reciprocalMass P (K+n)) :=
  weighted_cells_summable P (fun x => (P.p x)⁻¹) K hi hn

include hrec in
theorem width_series_summable (K : ℕ)
    (hi : IntegrableOn (fun x => (P.p x)⁻¹) (Ici 0) volume)
    (hn : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ici 0)), 0 ≤ (P.p x)⁻¹) :
    Summable (fun n => (cellWidth P (K+n))^2) :=
  Summable.of_nonneg_of_le (fun n => sq_nonneg _)
    (fun n => reciprocalMass_ge_width P hrec (K+n))
    (reciprocal_series_summable P K hi hn)

include hrec in
theorem width_series_bound (K : ℕ)
    (hi : IntegrableOn (fun x => (P.p x)⁻¹) (Ici 0) volume)
    (hn : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ici 0)), 0 ≤ (P.p x)⁻¹) :
    (∑' n, (cellWidth P (K+n))^2) ≤
      ∫ x in Ioi (boundary P K), (P.p x)⁻¹ ∂volume := by
  rw [← reciprocal_series_exact P K hi]
  exact (width_series_summable P hrec K hi hn).tsum_le_tsum
    (fun n => reciprocalMass_ge_width P hrec (K+n))
    (reciprocal_series_summable P K hi hn)

-- A common measurable nonnegative reciprocal envelope, independent of p.
theorem reciprocal_envelope_integrable (g : ℝ → ℝ)
    (hp : Measurable P.p) (hg : IntegrableOn g (Ici 0) volume)
    (h : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ici 0)), 0 ≤ (P.p x)⁻¹ ∧ (P.p x)⁻¹ ≤ g x) :
    IntegrableOn (fun x => (P.p x)⁻¹) (Ici 0) volume := by
  apply hg.mono' hp.inv.aestronglyMeasurable
  filter_upwards [h] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
  exact hx.2

include hrec in
theorem width_uniform_coordinate_tail (g : ℝ → ℝ) (hp : Measurable P.p)
    (hg : IntegrableOn g (Ici 0) volume)
    (h : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ici 0)), 0 ≤ (P.p x)⁻¹ ∧ (P.p x)⁻¹ ≤ g x)
    (U : ℝ) (hU : 0 ≤ U) (K : ℕ) (hK : cumulative P.p U ≤ (K : ℝ)) :
    (∑' n, (cellWidth P (K+n))^2) ≤ ∫ x in Ioi U, g x ∂volume := by
  have hi := reciprocal_envelope_integrable P g hp hg h
  have hn : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ici 0)), 0 ≤ (P.p x)⁻¹ := by
    filter_upwards [h] with x hx
    exact hx.1
  have hs : Ioi (boundary P K) ⊆ Ioi U :=
    fun x hx => (cutoff_precedes_boundary P U hU K hK).trans_lt hx
  have ht : Ioi U ⊆ Ici (0 : ℝ) := fun x hx => hU.trans hx.le
  have hle : (volume : Measure ℝ).restrict (Ioi (boundary P K)) ≤ volume.restrict (Ici 0) :=
    Measure.restrict_mono (hs.trans ht) le_rfl
  have hc : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ioi (boundary P K))), (P.p x)⁻¹ ≤ g x := by
    filter_upwards [ae_mono hle h] with x hx
    exact hx.2
  have hm := integral_mono_ae (hi.mono_set (hs.trans ht)) (hg.mono_set (hs.trans ht)) hc
  have hg0 : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ioi U)), 0 ≤ g x := by
    filter_upwards [ae_mono (Measure.restrict_mono ht le_rfl) h] with x hx
    exact hx.1.trans hx.2
  exact (width_series_bound P hrec K hi hn).trans
    (hm.trans (integral_subset_nonneg g _ _ measurableSet_Ioi measurableSet_Ioi hs (hg.mono_set ht) hg0))

-- Upper density gives one common index cutoff for every admissible p.
theorem cumulative_upper_envelope (q : ℝ → ℝ) (U : ℝ) (hU : 0 ≤ U)
    (hq : IntegrableOn q (Icc 0 U) volume)
    (h : ∀ᵐ x ∂(base 0 U), P.p x ≤ q x) :
    cumulative P.p U ≤ ∫ x in Icc 0 U, q x ∂volume := by
  rw [cumulative_eq_closed P.p U hU]
  exact integral_mono_ae (P.local_integrable U hU) hq h

-- Thermal sum within an actual row: continuous half-temperature
-- integrability is sufficient, not discrete summability.
theorem thermal_row_summable (J β L : ℝ) (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (hw : ∀ n, cellWidth P n ≤ L)
    (hi : IntegrableOn (fun x => P.p x * Real.exp (-(β/2)*(|J|+x^2))) (Ici 0) volume)
    (hn : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ici 0)), 0 ≤ P.p x) :
    Summable (fun n => Real.exp (-β*rowEnergy P hrec J n)) := by
  let f : ℝ → ℝ := fun x => P.p x * Real.exp (-(β/2)*(|J|+x^2))
  have hf : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ici 0)), 0 ≤ f x := by
    filter_upwards [hn] with x hx
    exact mul_nonneg hx (Real.exp_pos _).le
  have hs := weighted_cells_summable P f 0 hi hf
  have hs' : Summable (fun n : ℕ => Real.exp (β*L^2) *
      ∫ x in Icc (boundary P n) (boundary P (n+1)), f x ∂volume) := by
    have h' := hs.mul_left (Real.exp (β*L^2))
    simpa only [Nat.zero_add] using h'
  apply Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) _ hs'
  intro n
  have h := thermal_cell_average P hrec J β L hβ hL n (hw n)
  rw [density_integral] at h
  exact h

theorem thermal_row_bound (J β L : ℝ) (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (hw : ∀ n, cellWidth P n ≤ L)
    (hi : IntegrableOn (fun x => P.p x * Real.exp (-(β/2)*(|J|+x^2))) (Ici 0) volume)
    (hn : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ici 0)), 0 ≤ P.p x) :
    (∑' n, Real.exp (-β*rowEnergy P hrec J n)) ≤
      Real.exp (β*L^2) * ∫ x in Ioi (0 : ℝ),
        P.p x * Real.exp (-(β/2)*(|J|+x^2)) ∂volume := by
  let f : ℝ → ℝ := fun x => P.p x * Real.exp (-(β/2)*(|J|+x^2))
  have hf : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ici 0)), 0 ≤ f x := by
    filter_upwards [hn] with x hx
    exact mul_nonneg hx (Real.exp_pos _).le
  have hs := weighted_cells_summable P f 0 hi hf
  have hs0 : Summable (fun n : ℕ =>
      ∫ x in Icc (boundary P n) (boundary P (n+1)), f x ∂volume) := by
    simpa only [Nat.zero_add] using hs
  have hs' := hs0.mul_left (Real.exp (β*L^2))
  have hsum := (thermal_row_summable P hrec J β L hβ hL hw hi hn).tsum_le_tsum
    (show ∀ n, Real.exp (-β*rowEnergy P hrec J n) ≤
      Real.exp (β*L^2) * ∫ x in Icc (boundary P n) (boundary P (n+1)), f x ∂volume from by
        intro n
        have h := thermal_cell_average P hrec J β L hβ hL n (hw n)
        rw [density_integral] at h
        exact h) hs'
  rw [tsum_mul_left] at hsum
  have hsub : Ioi (boundary P 0) ⊆ Ici (0 : ℝ) := by
    rw [boundary_zero P]
    intro x hx
    exact (show (0 : ℝ) < x from hx).le
  have he := cell_integral_exact P f 0 (hi.mono_set hsub)
  rw [boundary_zero P] at he
  simp only [Nat.zero_add] at he
  rw [he] at hsum
  exact hsum

-- Countable spin rows: a finite set of pairs is contained in its
-- rectangular hull. This avoids assuming any Fubini identity.
theorem pair_finite_bound {ι κ : Type*} (a : ι → κ → ℝ) (B : ι → ℝ)
    (ha : ∀ i k, 0 ≤ a i k)
    (hrow : ∀ i (s : Finset κ), (∑ k ∈ s, a i k) ≤ B i)
    (hB : Summable B) (hB0 : ∀ i, 0 ≤ B i)
    (s : Finset (ι × κ)) :
    (∑ z ∈ s, a z.1 z.2) ≤ ∑' i, B i := by
  classical
  let I := s.image Prod.fst
  let K := s.image Prod.snd
  have hsub : s ⊆ I ×ˢ K := by
    intro z hz
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_image.mpr ⟨z,hz,rfl⟩, Finset.mem_image.mpr ⟨z,hz,rfl⟩⟩
  calc
    _ ≤ ∑ z ∈ I ×ˢ K, a z.1 z.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => ha z.1 z.2)
    _ = ∑ i ∈ I, ∑ k ∈ K, a i k := by rw [Finset.sum_product]
    _ ≤ ∑ i ∈ I, B i := Finset.sum_le_sum (fun i _ => hrow i K)
    _ ≤ ∑' i, B i := hB.sum_le_tsum I (fun i _ => hB0 i)

theorem pair_summable_and_bound {ι κ : Type*} (a : ι → κ → ℝ) (B : ι → ℝ)
    (ha : ∀ i k, 0 ≤ a i k)
    (hrow : ∀ i (s : Finset κ), (∑ k ∈ s, a i k) ≤ B i)
    (hB : Summable B) (hB0 : ∀ i, 0 ≤ B i) :
    Summable (fun z : ι × κ => a z.1 z.2) ∧
      (∑' z : ι × κ, a z.1 z.2) ≤ ∑' i, B i := by
  have hs := summable_from_finite_bound (fun z : ι × κ => a z.1 z.2) (∑' i, B i)
    (fun z => ha z.1 z.2) (pair_finite_bound a B ha hrow hB hB0)
  refine ⟨hs,?_⟩
  apply le_of_tendsto hs.hasSum
  exact Filter.Eventually.of_forall (pair_finite_bound a B ha hrow hB hB0)

-- The same bound for arbitrary omitted cells, with row budgets reduced
-- on the finitely many retained rows. The row budgets can be coordinate
-- tail integrals supplied by width_uniform_coordinate_tail.
theorem pair_uniform_omitted_bound {ι κ : Type*} (a : ι → κ → ℝ)
    (keep : ι → κ → Prop) [∀ i k, Decidable (keep i k)] (B : ι → ℝ)
    (ha : ∀ i k, 0 ≤ a i k)
    (hrow : ∀ i (s : Finset κ),
      (∑ k ∈ s, if keep i k then 0 else a i k) ≤ B i)
    (hB : Summable B) (hB0 : ∀ i, 0 ≤ B i) :
    Summable (fun z : ι × κ => if keep z.1 z.2 then 0 else a z.1 z.2) ∧
      (∑' z : ι × κ, if keep z.1 z.2 then 0 else a z.1 z.2) ≤ ∑' i, B i := by
  apply pair_summable_and_bound (fun i k => if keep i k then 0 else a i k) B
    (fun i k => by
      change 0 ≤ (if keep i k then 0 else a i k)
      by_cases hk : keep i k
      · simp [hk]
      · simp [hk, ha i k]) hrow hB hB0

#print axioms cellSet_measurable
#print axioms cellSet_disjoint
#print axioms cellSet_union
#print axioms integral_subset_nonneg
#print axioms cell_integral_exact
#print axioms summable_from_finite_bound
#print axioms summable_from_range_bound
#print axioms weighted_block
#print axioms weighted_cells_summable
#print axioms reciprocal_series_exact
#print axioms reciprocal_series_summable
#print axioms width_series_summable
#print axioms width_series_bound
#print axioms reciprocal_envelope_integrable
#print axioms width_uniform_coordinate_tail
#print axioms cumulative_upper_envelope
#print axioms thermal_row_summable
#print axioms thermal_row_bound
#print axioms pair_finite_bound
#print axioms pair_summable_and_bound
#print axioms pair_uniform_omitted_bound

end Wariorge.InfiniteCellAssembly


/-!
F03-E R01: common finite retention, actual signed response, thermal
populations. All previous certified declarations are preserved verbatim.
The reference partition used to select coordinate cutoffs is fixed, not
a partition belonging to the varying provisional density.
-/
namespace Wariorge.UniformGlobalResponse
open Filter Wariorge.CellMeasure Wariorge.CellTaylor Wariorge.CellResponse
  Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.GlobalCellEstimates
  Wariorge.InfiniteCellAssembly
open scoped Interval BigOperators Topology

theorem envelope_tail_small (P : HalfLineDensity) (g : ℝ → ℝ)
    (hg : IntegrableOn g (Ici 0) volume)
    (hg0 : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ici 0)), 0 ≤ g x)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ U : ℝ, 0 ≤ U ∧ (∫ x in Ioi U, g x ∂volume) < ε := by
  let a : ℕ → ℝ := fun n =>
    ∫ x in Icc (boundary P n) (boundary P (n+1)), g x ∂volume
  have ht := tendsto_sum_nat_add a
  have hev := (Metric.tendsto_nhds.mp ht) ε hε
  obtain ⟨K,hK⟩ := eventually_atTop.mp hev
  have hh := hK K le_rfl
  rw [Real.dist_eq, sub_zero] at hh
  have he : (∑' n : ℕ, a (n+K)) =
      ∫ x in Ioi (boundary P K), g x ∂volume := by
    have hs : Ioi (boundary P K) ⊆ Ici (0 : ℝ) :=
      fun x hx => (boundary_spec P K).1.trans hx.le
    have h := cell_integral_exact P g K (hg.mono_set hs)
    simpa only [a, Nat.add_comm K] using h
  rw [he] at hh
  exact ⟨boundary P K,(boundary_spec P K).1,(abs_lt.mp hh).2⟩

-- The masked sum is the shifted tail, since the first K terms vanish.
theorem masked_row_bound (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hs : Summable a) (K : ℕ) (S : Finset ℕ) :
    (∑ n ∈ S, if n < K then 0 else a n) ≤ ∑' n, a (K+n) := by
  let b : ℕ → ℝ := fun n => if n < K then 0 else a n
  have hb0 : ∀ n, 0 ≤ b n := by
    intro n
    by_cases h : n < K <;> simp [b,h,ha n]
  have hba : ∀ n, b n ≤ a n := by
    intro n
    by_cases h : n < K <;> simp [b,h,ha n]
  have hb := Summable.of_nonneg_of_le hb0 hba hs
  have hz : (∑ n ∈ Finset.range K, b n) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    simp [b, Finset.mem_range.mp hn]
  have hsplit := hb.sum_add_tsum_nat_add K
  rw [hz,zero_add] at hsplit
  have he : (∑' n, b (n+K)) = ∑' n, a (K+n) := by
    apply tsum_congr
    intro n
    have hn : ¬ n+K < K := by omega
    rw [show b (n+K) = a (n+K) by simp only [b,if_neg hn], Nat.add_comm n K]
  rw [he] at hsplit
  exact (hb.sum_le_tsum S (fun n _ => hb0 n)).trans_eq hsplit.symm

-- Uniform finite retention for a family of nonnegative arrays.
-- Row cutoffs are allowed to depend on the row but never on the family
-- parameter. All sums, including the masked sum, are genuinely summable.

theorem uniform_finite_retention {ι α : Type*} [DecidableEq ι]
    (a : α → ι → ℕ → ℝ) (B : ι → ℝ)
    (ha : ∀ v i n, 0 ≤ a v i n) (hB0 : ∀ i, 0 ≤ B i)
    (hB : Summable B)
    (hs : ∀ v i, Summable (a v i))
    (hrow : ∀ v i, (∑' n, a v i n) ≤ B i)
    (htail : ∀ (i : ι) (δ : ℝ), 0 < δ →
      ∃ K : ℕ, ∀ v, (∑' n, a v i (K+n)) ≤ δ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (I : Finset ι) (K : ι → ℕ), ∀ v,
      Summable (fun z : ι × ℕ => if z.1 ∈ I ∧ z.2 < K z.1 then 0 else a v z.1 z.2) ∧
      (∑' z : ι × ℕ, if z.1 ∈ I ∧ z.2 < K z.1 then 0 else a v z.1 z.2) < ε := by
  classical
  have ht : Tendsto (fun I : Finset ι => ∑ i ∈ I, B i) atTop (𝓝 (∑' i, B i)) := hB.hasSum
  obtain ⟨I,hI⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp ht) (ε/2) (by linarith))
  have hI' := hI I le_rfl
  rw [Real.dist_eq] at hI'
  have hmiss : (∑' i, B i) - (∑ i ∈ I, B i) < ε/2 := by
    linarith [(abs_lt.mp hI').1]
  let δ : ℝ := ε / (2*((I.card : ℝ)+1))
  have hden : 0 < 2*((I.card : ℝ)+1) := by positivity
  have hδ : 0 < δ := div_pos hε hden
  have hcard : (I.card : ℝ)*δ ≤ ε/2 := by
    have hmul : δ*(2*((I.card : ℝ)+1)) = ε :=
      div_mul_cancel₀ ε (ne_of_gt hden)
    nlinarith only [hmul,hδ]
  choose K hK using fun i => htail i δ hδ
  let D : ι → ℝ := fun i => if i ∈ I then min (B i) δ else B i
  have hD0 : ∀ i, 0 ≤ D i := by
    intro i
    by_cases hi : i ∈ I
    · simp [D,hi,le_min,hB0 i,hδ.le]
    · simp [D,hi,hB0 i]
  have hDB : ∀ i, D i ≤ B i := by
    intro i
    by_cases hi : i ∈ I
    · simp [D,hi,min_le_left]
    · simp [D,hi]
  have hD := Summable.of_nonneg_of_le hD0 hDB hB
  have hDsmall : (∑' i, D i) ≤ (I.card : ℝ)*δ +
      ((∑' i, B i) - ∑ i ∈ I, B i) := by
    apply le_of_tendsto hD.hasSum
    apply Filter.Eventually.of_forall
    intro S
    have hsplit := Finset.sum_filter_add_sum_filter_not S (fun i => i ∈ I) D
    have hin : (∑ i ∈ S.filter (fun i => i ∈ I), D i) ≤ (I.card : ℝ)*δ := by
      calc
        _ ≤ ∑ i ∈ I, D i :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun i hi => (Finset.mem_filter.mp hi).2) (fun i _ _ => hD0 i)
        _ ≤ ∑ _i ∈ I, δ := by
          apply Finset.sum_le_sum
          intro i hi
          simp [D,hi,min_le_right]
        _ = _ := by simp
    let T := S.filter (fun i => i ∉ I)
    have hd : Disjoint I T := by
      apply Finset.disjoint_left.mpr
      intro i hi ht
      exact (Finset.mem_filter.mp ht).2 hi
    have hsum := hB.sum_le_tsum (I ∪ T) (fun i _ => hB0 i)
    rw [Finset.sum_union hd] at hsum
    have hout : (∑ i ∈ T, D i) = ∑ i ∈ T, B i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [D,(Finset.mem_filter.mp hi).2]
    change (∑ i ∈ S.filter (fun i => i ∈ I), D i) +
      (∑ i ∈ T, D i) = ∑ i ∈ S, D i at hsplit
    linarith only [hsplit,hin,hout,hsum]
  refine ⟨I,K,?_⟩
  intro v
  have hmasked : ∀ i (S : Finset ℕ),
      (∑ n ∈ S, if i ∈ I ∧ n < K i then 0 else a v i n) ≤ D i := by
    intro i S
    have hfull : (∑ n ∈ S, if i ∈ I ∧ n < K i then 0 else a v i n) ≤ B i := by
      calc
        _ ≤ ∑ n ∈ S, a v i n := by
          apply Finset.sum_le_sum
          intro n hn
          by_cases h : i ∈ I ∧ n < K i <;> simp [h,ha v i n]
        _ ≤ ∑' n, a v i n := (hs v i).sum_le_tsum S (fun n _ => ha v i n)
        _ ≤ B i := hrow v i
    by_cases hi : i ∈ I
    · have hDi : D i = min (B i) δ := by simp [D,hi]
      rw [hDi]
      apply le_min hfull
      have hh := masked_row_bound (a v i) (ha v i) (hs v i) (K i) S
      simpa only [hi,true_and] using hh.trans (hK i v)
    · simpa only [D,if_neg hi] using hfull
  obtain ⟨hm,hmb⟩ := pair_uniform_omitted_bound (a v)
    (fun i n => i ∈ I ∧ n < K i) D (ha v) hmasked hD hD0
  exact ⟨hm,lt_of_le_of_lt (hmb.trans hDsmall) (by linarith only [hcard,hmiss])⟩

-- Common upper density q and reciprocal envelope g; the reference
-- quantile partition is used only as an exhaustion of coordinate space.
structure DensityBand (ι α : Type*) where
  p : α → ι → HalfLineDensity
  local_rec : ∀ v i, ReciprocalLocal (p v i)
  ref : ι → HalfLineDensity
  g : ι → ℝ → ℝ
  q : ι → ℝ → ℝ
  measurable_p : ∀ v i, Measurable (p v i).p
  reciprocal_integrable : ∀ i, IntegrableOn (g i) (Ici 0) volume
  reciprocal_nonnegative : ∀ i, ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ici 0)), 0 ≤ g i x
  reciprocal_envelope : ∀ v i, ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ici 0)),
    0 ≤ ((p v i).p x)⁻¹ ∧ ((p v i).p x)⁻¹ ≤ g i x
  upper_local : ∀ i R, 0 ≤ R → IntegrableOn (q i) (Icc 0 R) volume
  upper_envelope : ∀ v i, ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ici 0)),
    0 ≤ (p v i).p x ∧ (p v i).p x ≤ q i x
  budget_summable : Summable (fun i => ∫ x in Ioi (0 : ℝ), g i x ∂volume)

variable {ι α : Type*} (A : DensityBand ι α)

noncomputable def budget (i : ι) : ℝ :=
  ∫ x in Ioi (0 : ℝ), A.g i x ∂volume

noncomputable def widths (v : α) (i : ι) (n : ℕ) : ℝ :=
  (cellWidth (A.p v i) n)^2

theorem budget_nonneg (i : ι) : 0 ≤ budget A i := by
  have hsub : Ioi (0 : ℝ) ⊆ Ici (0 : ℝ) := fun x hx => (show (0 : ℝ) < x from hx).le
  exact integral_nonneg_of_ae (ae_mono (Measure.restrict_mono hsub le_rfl)
    (A.reciprocal_nonnegative i))

theorem widths_row_summable (v : α) (i : ι) : Summable (widths A v i) := by
  have hi := reciprocal_envelope_integrable (A.p v i) (A.g i)
    (A.measurable_p v i) (A.reciprocal_integrable i) (A.reciprocal_envelope v i)
  have hn : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ici 0)), 0 ≤ ((A.p v i).p x)⁻¹ := by
    filter_upwards [A.reciprocal_envelope v i] with x hx
    exact hx.1
  simpa only [widths,Nat.zero_add] using width_series_summable (A.p v i) (A.local_rec v i) 0 hi hn

theorem widths_row_bound (v : α) (i : ι) : (∑' n, widths A v i n) ≤ budget A i := by
  have h := width_uniform_coordinate_tail (A.p v i) (A.local_rec v i) (A.g i)
    (A.measurable_p v i) (A.reciprocal_integrable i) (A.reciprocal_envelope v i)
    0 le_rfl 0 (by rw [cumulative_zero]; norm_num)
  simpa only [widths,budget,Nat.zero_add] using h

theorem widths_common_row_tail (i : ι) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ v, (∑' n, widths A v i (K+n)) ≤ δ := by
  obtain ⟨U,hU,hg⟩ := envelope_tail_small (A.ref i) (A.g i)
    (A.reciprocal_integrable i) (A.reciprocal_nonnegative i) δ hδ
  obtain ⟨K,hK⟩ := exists_nat_ge (∫ x in Icc 0 U, A.q i x ∂volume)
  refine ⟨K,?_⟩
  intro v
  have hsub : Icc (0 : ℝ) U ⊆ Ici (0 : ℝ) := fun x hx => hx.1
  have hupper : ∀ᵐ x ∂(base 0 U), (A.p v i).p x ≤ A.q i x := by
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) (A.upper_envelope v i)] with x hx
    exact hx.2
  have hc := cumulative_upper_envelope (A.p v i) (A.q i) U hU (A.upper_local i U hU) hupper
  have h := width_uniform_coordinate_tail (A.p v i) (A.local_rec v i) (A.g i)
    (A.measurable_p v i) (A.reciprocal_integrable i) (A.reciprocal_envelope v i)
    U hU K (hc.trans hK)
  exact h.trans hg.le

theorem widths_global (v : α) :
    Summable (fun z : ι × ℕ => widths A v z.1 z.2) ∧
    (∑' z : ι × ℕ, widths A v z.1 z.2) ≤ ∑' i, budget A i := by
  apply pair_summable_and_bound (widths A v) (budget A)
    (fun i n => sq_nonneg _) _ A.budget_summable (budget_nonneg A)
  intro i S
  exact ((widths_row_summable A v i).sum_le_tsum S (fun n _ => sq_nonneg _)).trans
    (widths_row_bound A v i)

theorem widths_uniform_finite [DecidableEq ι] (ε : ℝ) (hε : 0 < ε) :
    ∃ (I : Finset ι) (K : ι → ℕ), ∀ v,
      Summable (fun z : ι × ℕ => if z.1 ∈ I ∧ z.2 < K z.1 then 0 else widths A v z.1 z.2) ∧
      (∑' z : ι × ℕ, if z.1 ∈ I ∧ z.2 < K z.1 then 0 else widths A v z.1 z.2) < ε :=
  uniform_finite_retention (widths A) (budget A) (fun v i n => sq_nonneg _)
    (budget_nonneg A) A.budget_summable (widths_row_summable A)
    (widths_row_bound A) (widths_common_row_tail A) ε hε

theorem common_width_bound (v : α) (i : ι) (n : ℕ) :
    cellWidth (A.p v i) n ≤ Real.sqrt (∑' j, budget A j) := by
  have hB : 0 ≤ ∑' j, budget A j := tsum_nonneg (budget_nonneg A)
  have h1 := (widths_row_summable A v i).sum_le_tsum {n} (fun k _ => sq_nonneg (cellWidth (A.p v i) k))
  have h2 : widths A v i n ≤ budget A i := by
    simpa only [Finset.sum_singleton] using h1.trans (widths_row_bound A v i)
  have h3 := A.budget_summable.sum_le_tsum {i} (fun j _ => budget_nonneg A j)
  simp only [Finset.sum_singleton] at h3
  have hh := h2.trans h3
  unfold widths at hh
  have hs := Real.sq_sqrt hB
  have hsn := Real.sqrt_nonneg (∑' j, budget A j)
  have hw := cellWidth_nonneg (A.p v i) n
  by_contra! h
  have hp := mul_pos (sub_pos.mpr h) (show 0 < cellWidth (A.p v i) n +
    Real.sqrt (∑' j, budget A j) by linarith)
  nlinarith only [hh,hs,hp]

-- Actual signed-cell response to a normalized kernel.
noncomputable def response (v : α) (i : ι) (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  signedIntegral (cellSigned (quantileCell (A.p v i) (A.local_rec v i) n)) f

theorem response_width_bound (v : α) (i : ι) (n : ℕ)
    (f d dd : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hf : Measurable f)
    (hd : ∀ x, HasDerivAt f (d x) x)
    (hdd : ∀ x, HasDerivAt d (dd x) x)
    (hcurv : ∀ x, |dd x| ≤ C) :
    |response A v i n f| ≤ (C/8)*widths A v i n := by
  let c := quantileCell (A.p v i) (A.local_rec v i) n
  have h := (cell_response_le_eighth c.measure c.l c.r (density_measure_support c)
    f d dd C hC hf.aestronglyMeasurable (fun x _ => hd x)
    (fun x _ => hdd x) (fun x _ => hcurv x)).2
  change |signedIntegral (cellSigned c) f| ≤ (C/8)*widths A v i n
  rw [signed_integral_eq_defect]
  calc
    _ ≤ C*(c.r-c.l)^2/8 := h
    _ = (C/8)*widths A v i n := by
      change C*(c.r-c.l)^2/8 = (C/8)*(c.r-c.l)^2
      ring

theorem response_global (v : α) (f d dd : ι → ℝ → ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ i, Measurable (f i)) (hd : ∀ i x, HasDerivAt (f i) (d i x) x)
    (hdd : ∀ i x, HasDerivAt (d i) (dd i x) x)
    (hc : ∀ i x, |dd i x| ≤ C) :
    Summable (fun z : ι × ℕ => |response A v z.1 z.2 (f z.1)|) ∧
      (∑' z : ι × ℕ, |response A v z.1 z.2 (f z.1)|) ≤
        (C/8)*(∑' i, budget A i) := by
  obtain ⟨hs,hb⟩ := widths_global A v
  let a : ι × ℕ → ℝ := fun z => response A v z.1 z.2 (f z.1)
  let b : ι × ℕ → ℝ := fun z => (C/8)*widths A v z.1 z.2
  have hbs : Summable b := hs.mul_left _
  have h : ∀ z, |a z| ≤ b z := fun z =>
    response_width_bound A v z.1 z.2 (f z.1) (d z.1) (dd z.1)
      C hC (hf z.1) (hd z.1) (hdd z.1) (hc z.1)
  refine ⟨response_abs_summable a b hbs h,?_⟩
  calc
    _ ≤ ∑' z, b z := response_total_bound a b hbs h
    _ = (C/8)*(∑' z : ι × ℕ, widths A v z.1 z.2) := by simp only [b,tsum_mul_left]
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

-- Finite retention is independent of both density v and output y.
theorem response_uniform_finite {ο : Type*} [DecidableEq ι]
    (f d dd : ο → ι → ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ y i, Measurable (f y i))
    (hd : ∀ y i x, HasDerivAt (f y i) (d y i x) x)
    (hdd : ∀ y i x, HasDerivAt (d y i) (dd y i x) x)
    (hc : ∀ y i x, |dd y i x| ≤ C)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (I : Finset ι) (K : ι → ℕ), ∀ v y,
      Summable (fun z : ι × ℕ => if z.1 ∈ I ∧ z.2 < K z.1 then 0 else
        |response A v z.1 z.2 (f y z.1)|) ∧
      (∑' z : ι × ℕ, if z.1 ∈ I ∧ z.2 < K z.1 then 0 else
        |response A v z.1 z.2 (f y z.1)|) < ε := by
  let δ := ε/(C/8+1)
  have hden : 0 < C/8+1 := by linarith
  have hδ : 0 < δ := div_pos hε hden
  obtain ⟨I,K,hIK⟩ := widths_uniform_finite A δ hδ
  refine ⟨I,K,?_⟩
  intro v y
  obtain ⟨hs,hb⟩ := hIK v
  let a : ι × ℕ → ℝ := fun z => if z.1 ∈ I ∧ z.2 < K z.1 then 0 else
    |response A v z.1 z.2 (f y z.1)|
  let b : ι × ℕ → ℝ := fun z => if z.1 ∈ I ∧ z.2 < K z.1 then 0 else widths A v z.1 z.2
  have ha : ∀ z, 0 ≤ a z := by
    intro z
    by_cases h : z.1 ∈ I ∧ z.2 < K z.1 <;> simp [a,h,abs_nonneg]
  have hle : ∀ z, a z ≤ (C/8)*b z := by
    intro z
    by_cases h : z.1 ∈ I ∧ z.2 < K z.1
    · simp [a,b,h]
    · simpa only [a,b,if_neg h] using
        response_width_bound A v z.1 z.2 (f y z.1) (d y z.1) (dd y z.1)
          C hC (hf y z.1) (hd y z.1) (hdd y z.1) (hc y z.1)
  have hbs : Summable (fun z => (C/8)*b z) := hs.mul_left _
  have has := Summable.of_nonneg_of_le ha hle hbs
  refine ⟨has,?_⟩
  have ht := has.tsum_le_tsum hle hbs
  rw [tsum_mul_left] at ht
  have hprod : δ*(C/8+1) = ε := div_mul_cancel₀ ε (ne_of_gt hden)
  change (∑' z, b z) < δ at hb
  have hmul := mul_le_mul_of_nonneg_left hb.le (show 0 ≤ C/8 by positivity)
  change (∑' z, a z) < ε
  nlinarith only [ht,hprod,hmul,hδ]

-- Actual thermal cell weights and continuum removal.
noncomputable def atomWeight (v : α) (J : ι → ℝ) (β : ℝ) (i : ι) (n : ℕ) : ℝ :=
  Real.exp (-β*rowEnergy (A.p v i) (A.local_rec v i) (J i) n)

noncomputable def removedWeight (v : α) (J : ι → ℝ) (β : ℝ) (i : ι) (n : ℕ) : ℝ :=
  ∫ x, Real.exp (-β*(|J i|+x^2)) ∂(quantileCell (A.p v i) (A.local_rec v i) n).measure

noncomputable def thermalEnvelope (J : ι → ℝ) (β : ℝ) (i : ι) : ℝ :=
  ∫ x in Ioi (0 : ℝ), A.q i x * Real.exp (-β*(|J i|+x^2)) ∂volume

theorem thermal_density_integrable (v : α) (J : ι → ℝ) (β : ℝ) (i : ι)
    (hq : IntegrableOn (fun x => A.q i x * Real.exp (-β*(|J i|+x^2))) (Ici 0) volume) :
    IntegrableOn (fun x => (A.p v i).p x * Real.exp (-β*(|J i|+x^2))) (Ici 0) volume := by
  have hm : Measurable (fun x : ℝ => Real.exp (-β*(|J i|+x^2))) := by fun_prop
  apply hq.mono' ((A.measurable_p v i).mul hm).aestronglyMeasurable
  filter_upwards [A.upper_envelope v i] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hx.1 (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right hx.2 (Real.exp_pos _).le

theorem thermal_envelope_nonneg (v : α) (J : ι → ℝ) (β : ℝ) (i : ι) :
    0 ≤ thermalEnvelope A J β i := by
  have hsub : Ioi (0 : ℝ) ⊆ Ici (0 : ℝ) := fun x hx => (show (0 : ℝ) < x from hx).le
  apply integral_nonneg_of_ae
  filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) (A.upper_envelope v i)] with x hx
  exact mul_nonneg (hx.1.trans hx.2) (Real.exp_pos _).le

theorem thermal_density_bound (v : α) (J : ι → ℝ) (β : ℝ) (i : ι)
    (hq : IntegrableOn (fun x => A.q i x * Real.exp (-β*(|J i|+x^2))) (Ici 0) volume) :
    (∫ x in Ioi (0 : ℝ), (A.p v i).p x * Real.exp (-β*(|J i|+x^2)) ∂volume)
      ≤ thermalEnvelope A J β i := by
  have hsub : Ioi (0 : ℝ) ⊆ Ici (0 : ℝ) := fun x hx => (show (0 : ℝ) < x from hx).le
  apply integral_mono_ae ((thermal_density_integrable A v J β i hq).mono_set hsub) (hq.mono_set hsub)
  filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) (A.upper_envelope v i)] with x hx
  exact mul_le_mul_of_nonneg_right hx.2 (Real.exp_pos _).le

theorem atoms_global_thermal (v : α) (J : ι → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (hq : ∀ i, IntegrableOn (fun x => A.q i x * Real.exp (-(β/2)*(|J i|+x^2))) (Ici 0) volume)
    (hs : Summable (thermalEnvelope A J (β/2))) :
    Summable (fun z : ι × ℕ => atomWeight A v J β z.1 z.2) ∧
      (∑' z : ι × ℕ, atomWeight A v J β z.1 z.2) ≤
        Real.exp (β*(Real.sqrt (∑' i, budget A i))^2) * (∑' i, thermalEnvelope A J (β/2) i) := by
  let L := Real.sqrt (∑' i, budget A i)
  let B : ι → ℝ := fun i => Real.exp (β*L^2)*thermalEnvelope A J (β/2) i
  have hB : Summable B := hs.mul_left _
  have hB0 : ∀ i, 0 ≤ B i := fun i =>
    mul_nonneg (Real.exp_pos _).le (thermal_envelope_nonneg A v J (β/2) i)
  have hr : ∀ i (S : Finset ℕ), (∑ n ∈ S, atomWeight A v J β i n) ≤ B i := by
    intro i S
    have hi := thermal_density_integrable A v J (β/2) i (hq i)
    have hn : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ici 0)), 0 ≤ (A.p v i).p x := by
      filter_upwards [A.upper_envelope v i] with x hx
      exact hx.1
    have hw : ∀ n, cellWidth (A.p v i) n ≤ L := common_width_bound A v i
    have hrow := thermal_row_summable (A.p v i) (A.local_rec v i) (J i) β L hβ (Real.sqrt_nonneg _) hw hi hn
    have hb := thermal_row_bound (A.p v i) (A.local_rec v i) (J i) β L hβ (Real.sqrt_nonneg _) hw hi hn
    have hh := thermal_density_bound A v J (β/2) i (hq i)
    exact (hrow.sum_le_tsum S (fun n _ => (Real.exp_pos _).le)).trans
      (hb.trans (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le))
  obtain ⟨h,hh⟩ := pair_summable_and_bound (atomWeight A v J β) B
    (fun i n => (Real.exp_pos _).le) hr hB hB0
  refine ⟨h,?_⟩
  simpa only [B,L,tsum_mul_left] using hh

theorem removed_row_thermal (v : α) (J : ι → ℝ) (β : ℝ) (i : ι)
    (hq : IntegrableOn (fun x => A.q i x * Real.exp (-β*(|J i|+x^2))) (Ici 0) volume) :
    Summable (removedWeight A v J β i) ∧
      (∑' n, removedWeight A v J β i n) ≤ thermalEnvelope A J β i := by
  let f : ℝ → ℝ := fun x => (A.p v i).p x * Real.exp (-β*(|J i|+x^2))
  have hi := thermal_density_integrable A v J β i hq
  have hn : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ici 0)), 0 ≤ f x := by
    filter_upwards [A.upper_envelope v i] with x hx
    exact mul_nonneg hx.1 (Real.exp_pos _).le
  have he (n : ℕ) : removedWeight A v J β i n =
      ∫ x in Icc (boundary (A.p v i) n) (boundary (A.p v i) (n+1)), f x ∂volume := by
    unfold removedWeight
    rw [density_integral] <;> rfl
  have hss := weighted_cells_summable (A.p v i) f 0 hi hn
  have hs : Summable (removedWeight A v J β i) := by
    simpa only [Nat.zero_add,← he] using hss
  have hsub : Ioi (boundary (A.p v i) 0) ⊆ Ici (0 : ℝ) := by
    rw [boundary_zero]
    intro x hx
    exact (show (0 : ℝ) < x from hx).le
  have ht := cell_integral_exact (A.p v i) f 0 (hi.mono_set hsub)
  rw [boundary_zero] at ht
  simp only [Nat.zero_add,← he] at ht
  exact ⟨hs,ht.le.trans (thermal_density_bound A v J β i hq)⟩

theorem removed_global_thermal (v : α) (J : ι → ℝ) (β : ℝ)
    (hq : ∀ i, IntegrableOn (fun x => A.q i x * Real.exp (-β*(|J i|+x^2))) (Ici 0) volume)
    (hs : Summable (thermalEnvelope A J β)) :
    Summable (fun z : ι × ℕ => removedWeight A v J β z.1 z.2) ∧
      (∑' z : ι × ℕ, removedWeight A v J β z.1 z.2) ≤ ∑' i, thermalEnvelope A J β i := by
  have hn : ∀ i n, 0 ≤ removedWeight A v J β i n := by
    intro i n
    apply integral_nonneg
    intro x
    exact (Real.exp_pos _).le
  apply pair_summable_and_bound (removedWeight A v J β) (thermalEnvelope A J β)
    hn _ hs (thermal_envelope_nonneg A v J β)
  intro i S
  obtain ⟨h,hb⟩ := removed_row_thermal A v J β i (hq i)
  exact (h.sum_le_tsum S (fun n _ => hn i n)).trans hb

#print axioms envelope_tail_small
#print axioms masked_row_bound
#print axioms uniform_finite_retention
#print axioms budget_nonneg
#print axioms widths_row_summable
#print axioms widths_row_bound
#print axioms widths_common_row_tail
#print axioms widths_global
#print axioms widths_uniform_finite
#print axioms common_width_bound
#print axioms response_width_bound
#print axioms response_global
#print axioms response_uniform_finite
#print axioms thermal_density_integrable
#print axioms thermal_envelope_nonneg
#print axioms thermal_density_bound
#print axioms atoms_global_thermal
#print axioms removed_row_thermal
#print axioms removed_global_thermal

end Wariorge.UniformGlobalResponse


/-!
F04-A R02. Moving quantiles and tested cell responses, and integration
of the absolute output response. LocalTestConvergence is the concrete
bounded-interval consequence of the manuscript's weak-star topology;
the construction of the weak-star compact domain is a later stage.
-/
namespace Wariorge.ContinuityThermalOutput
open Filter Wariorge.CellMeasure Wariorge.CellTaylor Wariorge.CellResponse
  Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.GlobalCellEstimates
  Wariorge.InfiniteCellAssembly Wariorge.UniformGlobalResponse
open scoped Interval BigOperators Topology

-- Strict bracketing uses only fixed-coordinate convergence.
theorem boundary_tendsto (P : ℕ → HalfLineDensity) (Q : HalfLineDensity)
    (h : ∀ u : ℝ, 0 ≤ u → Tendsto (fun k => cumulative (P k).p u) atTop (𝓝 (cumulative Q.p u)))
    (n : ℕ) : Tendsto (fun k => boundary (P k) n) atTop (𝓝 (boundary Q n)) := by
  classical
  by_cases hn : n = 0
  · subst n
    simpa only [boundary_zero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  let b := boundary Q n
  have hb : 0 < b := by
    have hh := boundary_strictMono Q (show 0 < n by omega)
    rw [boundary_zero] at hh
    exact hh
  have hbn : cumulative Q.p b = (n : ℝ) := (boundary_spec Q n).2
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let l := max 0 (b-ε/2)
  let r := b+ε/2
  have hl : 0 ≤ l := le_max_left _ _
  have hlb : l < b := max_lt hb (by linarith)
  have hbr : b < r := by dsimp [r]; linarith
  have hr : 0 ≤ r := hb.le.trans hbr.le
  have hlow := cumulative_strictMonoOn Q (show l ∈ Ici (0 : ℝ) from hl)
    (show b ∈ Ici (0 : ℝ) from hb.le) hlb
  have hhigh := cumulative_strictMonoOn Q (show b ∈ Ici (0 : ℝ) from hb.le)
    (show r ∈ Ici (0 : ℝ) from hr) hbr
  rw [hbn] at hlow hhigh
  have hevL := Metric.tendsto_nhds.mp (h l hl) ((n : ℝ)-cumulative Q.p l) (sub_pos.mpr hlow)
  have hevR := Metric.tendsto_nhds.mp (h r hr) (cumulative Q.p r-(n : ℝ)) (sub_pos.mpr hhigh)
  filter_upwards [hevL,hevR] with k hkL hkR
  rw [Real.dist_eq] at hkL hkR
  have hL : cumulative (P k).p l < (n : ℝ) := by linarith [(abs_lt.mp hkL).2]
  have hR : (n : ℝ) < cumulative (P k).p r := by linarith [(abs_lt.mp hkR).1]
  have hs := boundary_spec (P k) n
  have h1 : l < boundary (P k) n := by
    by_contra! hle
    have hh := (cumulative_strictMonoOn (P k)).monotoneOn
      (show boundary (P k) n ∈ Ici (0 : ℝ) from hs.1)
      (show l ∈ Ici (0 : ℝ) from hl) hle
    rw [hs.2] at hh
    exact (not_le_of_gt hL) hh
  have h2 : boundary (P k) n < r := by
    by_contra! hle
    have hh := (cumulative_strictMonoOn (P k)).monotoneOn
      (show r ∈ Ici (0 : ℝ) from hr)
      (show boundary (P k) n ∈ Ici (0 : ℝ) from hs.1) hle
    rw [hs.2] at hh
    exact (not_le_of_gt hR) hh
  have h3 : b-ε/2 ≤ l := le_max_right _ _
  change boundary (P k) n < b+ε/2 at h2
  change dist (boundary (P k) n) b < ε
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

-- Primitive difference for signed locally integrable functions.
theorem primitive_difference (f : ℝ → ℝ) (R l r : ℝ)
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ R)
    (hf : IntegrableOn f (Icc 0 R) volume) :
    cumulative f r-cumulative f l = ∫ x in Icc l r, f x ∂volume := by
  have h0 : IntervalIntegrable f volume 0 l :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hl).mpr
      (hf.mono_set (fun x hx => ⟨hx.1,hx.2.trans (hlr.trans hr)⟩))
  have h1 : IntervalIntegrable f volume l r :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hlr).mpr
      (hf.mono_set (fun x hx => ⟨hl.trans hx.1,hx.2.trans hr⟩))
  have hh := intervalIntegral.integral_add_adjacent_intervals h0 h1
  rw [intervalIntegral.integral_of_le hlr,← integral_Icc_eq_integral_Ioc] at hh
  change cumulative f l + (∫ x in Icc l r, f x ∂volume) = cumulative f r at hh
  linarith only [hh]

theorem primitive_envelope_ordered (f g : ℝ → ℝ) (R l r : ℝ)
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ R)
    (hf : IntegrableOn f (Icc 0 R) volume) (hg : IntegrableOn g (Icc 0 R) volume)
    (h : ∀ᵐ x ∂(base 0 R), |f x| ≤ g x) :
    |cumulative f r-cumulative f l| ≤ |cumulative g r-cumulative g l| := by
  rw [primitive_difference f R l r hl hlr hr hf,primitive_difference g R l r hl hlr hr hg]
  have hsub : Icc l r ⊆ Icc (0 : ℝ) R := fun x hx => ⟨hl.trans hx.1,hx.2.trans hr⟩
  have hh : ∀ᵐ x ∂(base l r), |f x| ≤ g x :=
    ae_mono (Measure.restrict_mono hsub le_rfl) h
  have hi := norm_integral_le_of_norm_le (f := f) (hg.mono_set hsub) (by
    filter_upwards [hh] with x hx
    simpa only [Real.norm_eq_abs] using hx)
  exact (show |∫ x in Icc l r, f x ∂volume| ≤ ∫ x in Icc l r, g x ∂volume from hi).trans (le_abs_self _)

theorem primitive_envelope (f g : ℝ → ℝ) (R l r : ℝ)
    (hl : l ∈ Icc (0 : ℝ) R) (hr : r ∈ Icc (0 : ℝ) R)
    (hf : IntegrableOn f (Icc 0 R) volume) (hg : IntegrableOn g (Icc 0 R) volume)
    (h : ∀ᵐ x ∂(base 0 R), |f x| ≤ g x) :
    |cumulative f r-cumulative f l| ≤ |cumulative g r-cumulative g l| := by
  rcases le_total l r with hle|hle
  · exact primitive_envelope_ordered f g R l r hl.1 hle hr.2 hf hg h
  · have hh := primitive_envelope_ordered f g R r l hr.1 hle hl.2 hf hg h
    simpa only [abs_sub_comm] using hh

-- Absolute continuity of the common envelope controls moving endpoints.
theorem primitive_moving (f : ℕ → ℝ → ℝ) (f0 g : ℝ → ℝ)
    (u : ℕ → ℝ) (u0 R : ℝ) (hu0 : u0 ∈ Icc (0 : ℝ) R)
    (hu : Tendsto u atTop (𝓝 u0))
    (humem : ∀ᶠ k in atTop, u k ∈ Icc (0 : ℝ) R)
    (hf : ∀ k, IntegrableOn (f k) (Icc 0 R) volume)
    (hg : IntegrableOn g (Icc 0 R) volume)
    (hdom : ∀ k, ∀ᵐ x ∂(base 0 R), |f k x| ≤ g x)
    (hfixed : Tendsto (fun k => cumulative (f k) u0) atTop (𝓝 (cumulative f0 u0))) :
    Tendsto (fun k => cumulative (f k) (u k)) atTop (𝓝 (cumulative f0 u0)) := by
  have hR : 0 ≤ R := hu0.1.trans hu0.2
  have hwithin : Tendsto u atTop (𝓝[Icc (0 : ℝ) R] u0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu,humem⟩
  have hc := (cumulative_continuous_on g R hR hg u0 hu0).tendsto.comp hwithin
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hhalf : 0 < ε/2 := by linarith
  have ha := Metric.tendsto_nhds.mp hc (ε/2) hhalf
  have hb := Metric.tendsto_nhds.mp hfixed (ε/2) hhalf
  filter_upwards [humem,ha,hb] with k hk ha hb
  rw [Real.dist_eq] at ha hb ⊢
  change |cumulative g (u k)-cumulative g u0| < ε/2 at ha
  have hh := primitive_envelope (f k) g R u0 (u k) hu0 hk (hf k) hg (hdom k)
  calc
    _ = |(cumulative (f k) (u k)-cumulative (f k) u0) +
      (cumulative (f k) u0-cumulative f0 u0)| := by congr 1 <;> ring
    _ ≤ _ := abs_add_le _ _
    _ < ε := by linarith only [hh,ha,hb]

theorem local_mul_continuous (p f : ℝ → ℝ) (R : ℝ)
    (hp : IntegrableOn p (Icc 0 R) volume) (hf : Continuous f) :
    IntegrableOn (fun x => p x*f x) (Icc 0 R) volume := by
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image (f := fun x => ‖f x‖)
    (hf.norm.continuousOn : ContinuousOn (fun x => ‖f x‖) (Icc (0 : ℝ) R))
  have hb : ∀ᵐ x ∂(base 0 R), ‖f x‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact hM ⟨x,hx,rfl⟩
  have hi := hp.bdd_mul' hf.measurable.aestronglyMeasurable hb
  simpa only [mul_comm] using hi

-- Fixed bounded-interval tests, precisely what weak-star convergence
-- supplies after multiplication by the locally integrable envelope.
def LocalTestConvergence (P : ℕ → HalfLineDensity) (Q : HalfLineDensity) : Prop :=
  ∀ (f : ℝ → ℝ), Continuous f → ∀ u : ℝ, 0 ≤ u →
    Tendsto (fun k => cumulative (fun x => (P k).p x*f x) u) atTop
      (𝓝 (cumulative (fun x => Q.p x*f x) u))

theorem local_tests_cumulative (P : ℕ → HalfLineDensity) (Q : HalfLineDensity)
    (h : LocalTestConvergence P Q) (u : ℝ) (hu : 0 ≤ u) :
    Tendsto (fun k => cumulative (P k).p u) atTop (𝓝 (cumulative Q.p u)) := by
  simpa only [mul_one] using h (fun _ => (1 : ℝ)) continuous_const u hu

theorem moving_test_primitive (P : ℕ → HalfLineDensity) (Q : HalfLineDensity)
    (q : ℝ → ℝ)
    (hq : ∀ R : ℝ, 0 ≤ R → IntegrableOn q (Icc 0 R) volume)
    (hdom : ∀ k R, 0 ≤ R → ∀ᵐ x ∂(base 0 R), 0 ≤ (P k).p x ∧ (P k).p x ≤ q x)
    (h : LocalTestConvergence P Q) (f : ℝ → ℝ) (hf : Continuous f)
    (n : ℕ) :
    Tendsto (fun k => cumulative (fun x => (P k).p x*f x) (boundary (P k) n)) atTop
      (𝓝 (cumulative (fun x => Q.p x*f x) (boundary Q n))) := by
  let u : ℕ → ℝ := fun k => boundary (P k) n
  let u0 := boundary Q n
  let R := u0+1
  have hu0 : 0 ≤ u0 := (boundary_spec Q n).1
  have hR : 0 ≤ R := by dsimp [R]; linarith
  have hu := boundary_tendsto P Q (local_tests_cumulative P Q h) n
  have hm : ∀ᶠ k in atTop, u k ∈ Icc (0 : ℝ) R := by
    have he := Metric.tendsto_nhds.mp hu 1 (by norm_num)
    filter_upwards [he] with k hk
    rw [Real.dist_eq] at hk
    refine ⟨(boundary_spec (P k) n).1,?_⟩
    change boundary (P k) n ≤ boundary Q n+1
    linarith [(abs_lt.mp hk).2]
  apply primitive_moving (fun k x => (P k).p x*f x) (fun x => Q.p x*f x)
    (fun x => q x*|f x|) u u0 R
    ⟨hu0,by dsimp [R]; linarith⟩ hu hm
    (fun k => local_mul_continuous (P k).p f R ((P k).local_integrable R hR) hf)
    (local_mul_continuous q (fun x => |f x|) R (hq R hR) hf.abs) _ (h f hf u0 hu0)
  intro k
  filter_upwards [hdom k R hR] with x hx
  rw [abs_mul,abs_of_nonneg hx.1]
  exact mul_le_mul_of_nonneg_right hx.2 (abs_nonneg _)

theorem moving_cell_test (P : ℕ → HalfLineDensity) (Q : HalfLineDensity)
    (q : ℝ → ℝ)
    (hq : ∀ R : ℝ, 0 ≤ R → IntegrableOn q (Icc 0 R) volume)
    (hdom : ∀ k R, 0 ≤ R → ∀ᵐ x ∂(base 0 R), 0 ≤ (P k).p x ∧ (P k).p x ≤ q x)
    (h : LocalTestConvergence P Q) (f : ℝ → ℝ) (hf : Continuous f) (n : ℕ) :
    Tendsto (fun k => ∫ x in Icc (boundary (P k) n) (boundary (P k) (n+1)), (P k).p x*f x ∂volume)
      atTop (𝓝 (∫ x in Icc (boundary Q n) (boundary Q (n+1)), Q.p x*f x ∂volume)) := by
  have he (D : HalfLineDensity) :
      (∫ x in Icc (boundary D n) (boundary D (n+1)), D.p x*f x ∂volume) =
      cumulative (fun x => D.p x*f x) (boundary D (n+1)) -
      cumulative (fun x => D.p x*f x) (boundary D n) := by
    symm
    exact primitive_difference (fun x => D.p x*f x) (boundary D (n+1))
      (boundary D n) (boundary D (n+1)) (boundary_spec D n).1
      (boundary_strictMono D (Nat.lt_succ_self n)).le le_rfl
      (local_mul_continuous D.p f _ (D.local_integrable _ (boundary_spec D (n+1)).1) hf)
  simpa only [he] using
    (moving_test_primitive P Q q hq hdom h f hf (n+1)).sub
      (moving_test_primitive P Q q hq hdom h f hf n)

theorem barycenter_tendsto (P : ℕ → HalfLineDensity) (Q : HalfLineDensity)
    (hp : ∀ k, ReciprocalLocal (P k)) (hQ : ReciprocalLocal Q) (q : ℝ → ℝ)
    (hq : ∀ R : ℝ, 0 ≤ R → IntegrableOn q (Icc 0 R) volume)
    (hdom : ∀ k R, 0 ≤ R → ∀ᵐ x ∂(base 0 R), 0 ≤ (P k).p x ∧ (P k).p x ≤ q x)
    (h : LocalTestConvergence P Q) (n : ℕ) :
    Tendsto (fun k => barycenter (P k) (hp k) n) atTop (𝓝 (barycenter Q hQ n)) := by
  simpa only [barycenter_eq_integral] using moving_cell_test P Q q hq hdom h (fun x => x) continuous_id n

theorem signed_cell_tendsto (P : ℕ → HalfLineDensity) (Q : HalfLineDensity)
    (hp : ∀ k, ReciprocalLocal (P k)) (hQ : ReciprocalLocal Q) (q : ℝ → ℝ)
    (hq : ∀ R : ℝ, 0 ≤ R → IntegrableOn q (Icc 0 R) volume)
    (hdom : ∀ k R, 0 ≤ R → ∀ᵐ x ∂(base 0 R), 0 ≤ (P k).p x ∧ (P k).p x ≤ q x)
    (h : LocalTestConvergence P Q) (f : ℝ → ℝ) (hf : Continuous f) (n : ℕ) :
    Tendsto (fun k => signedIntegral (cellSigned (quantileCell (P k) (hp k) n)) f)
      atTop (𝓝 (signedIntegral (cellSigned (quantileCell Q hQ n)) f)) := by
  have ht := barycenter_tendsto P Q hp hQ q hq hdom h n
  have h1 := (hf.continuousAt : ContinuousAt f (barycenter Q hQ n)).tendsto.comp ht
  have h2 := moving_cell_test P Q q hq hdom h f hf n
  have he (D : HalfLineDensity) (hD : ReciprocalLocal D) :
      signedIntegral (cellSigned (quantileCell D hD n)) f =
      f (barycenter D hD n) -
      ∫ x in Icc (boundary D n) (boundary D (n+1)), D.p x*f x ∂volume := by
    rw [signed_integral_eq_defect,cellDefect,density_integral]
    rfl
  simpa only [he] using h1.sub h2

-- Integrate the sum of absolute ordinary responses, not just its
-- signed total. The function w includes both W and the Boltzmann factor.
theorem integrated_absolute_budget {X I : Type*} [MeasurableSpace X]
    (μ : Measure X) (r : I → X → ℝ) (w : X → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hw : Integrable w μ) (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hm : ∀ i, AEStronglyMeasurable (r i) μ)
    (h : ∀ᵐ x ∂μ, Summable (fun i => |r i x|) ∧ (∑' i, |r i x|) ≤ B) :
    (∀ i, Integrable (fun x => w x*|r i x|) μ) ∧
    Summable (fun i => ∫ x, w x*|r i x| ∂μ) ∧
    (∑' i, ∫ x, w x*|r i x| ∂μ) ≤ B*(∫ x, w x ∂μ) := by
  classical
  have hb (i : I) : ∀ᵐ x ∂μ, |r i x| ≤ B := by
    filter_upwards [h] with x hx
    have hh := hx.1.sum_le_tsum {i} (fun j _ => abs_nonneg (r j x))
    simpa only [Finset.sum_singleton] using hh.trans hx.2
  have hi (i : I) : Integrable (fun x => w x*|r i x|) μ := by
    have hma : AEStronglyMeasurable (fun x => |r i x|) μ := by
      simpa only [Real.norm_eq_abs] using (hm i).norm
    apply (hw.const_mul B).mono' (hw.aestronglyMeasurable.mul hma)
    filter_upwards [hw0,hb i] with x hx hh
    change ‖w x*|r i x|‖ ≤ B*w x
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hx (abs_nonneg _))]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hh hx
  have hn (i : I) : 0 ≤ ∫ x, w x*|r i x| ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hw0] with x hx
    exact mul_nonneg hx (abs_nonneg _)
  have hfinite (S : Finset I) : (∑ i ∈ S, ∫ x, w x*|r i x| ∂μ) ≤ B*(∫ x, w x ∂μ) := by
    rw [← integral_finset_sum S (fun i _ => hi i),← integral_const_mul]
    apply integral_mono_ae (integrable_finset_sum S (fun i _ => hi i)) (hw.const_mul B)
    filter_upwards [hw0,h] with x hx hh
    rw [← Finset.mul_sum]
    have hle := (hh.1.sum_le_tsum S (fun i _ => abs_nonneg (r i x))).trans hh.2
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hle hx
  have hs := summable_from_finite_bound (fun i => ∫ x, w x*|r i x| ∂μ)
    (B*(∫ x, w x ∂μ)) hn hfinite
  exact ⟨hi,hs,le_of_tendsto hs.hasSum (Filter.Eventually.of_forall hfinite)⟩

variable {ι α : Type*} (A : DensityBand ι α)

theorem normalized_response_budget (v : α) (f d dd : ι → ℝ → ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ i, Measurable (f i)) (hd : ∀ i x, HasDerivAt (f i) (d i x) x)
    (hdd : ∀ i x, HasDerivAt (d i) (dd i x) x) (hc : ∀ i x, |dd i x| ≤ C)
    (hbudget : (C/8)*(∑' i, budget A i) ≤ 1) :
    Summable (fun z : ι × ℕ => |response A v z.1 z.2 (f z.1)|) ∧
      (∑' z : ι × ℕ, |response A v z.1 z.2 (f z.1)|) ≤ 1 := by
  obtain ⟨hs,hb⟩ := response_global A v f d dd C hC hf hd hdd hc
  exact ⟨hs,hb.trans hbudget⟩

-- Output rows with weight W times the actual Boltzmann factor.
-- Measurability of each response in the output variable is explicit;
-- it will be discharged from the joint kernel hypothesis subsequently.
theorem output_thermal_global {ο : Type*} (v : α)
    (f d dd : ο → ℝ → ι → ℝ → ℝ) (W : ο → ℝ → ℝ)
    (J : ο → ℝ) (β C : ℝ) (hC : 0 ≤ C)
    (hbudget : (C/8)*(∑' i, budget A i) ≤ 1)
    (hW : ∀ j, IntegrableOn (fun y => W j y*Real.exp (-β*(|J j|+y^2))) (Ici 0) volume)
    (hW0 : ∀ j, ∀ᵐ y ∂((volume : Measure ℝ).restrict (Ici 0)), 0 ≤ W j y)
    (hthermal : Summable (fun j => ∫ y in Ici (0 : ℝ), W j y*Real.exp (-β*(|J j|+y^2)) ∂volume))
    (hm : ∀ j (z : ι × ℕ), AEStronglyMeasurable
      (fun y => response A v z.1 z.2 (f j y z.1)) ((volume : Measure ℝ).restrict (Ici 0)))
    (hreg : ∀ j, ∀ᵐ y ∂((volume : Measure ℝ).restrict (Ici 0)),
      (∀ i, Measurable (f j y i)) ∧ (∀ i x, HasDerivAt (f j y i) (d j y i x) x) ∧
      (∀ i x, HasDerivAt (d j y i) (dd j y i x) x) ∧ (∀ i x, |dd j y i x| ≤ C)) :
    Summable (fun z : ο × (ι × ℕ) => ∫ y in Ici (0 : ℝ),
      (W z.1 y*Real.exp (-β*(|J z.1|+y^2)))*
        |response A v z.2.1 z.2.2 (f z.1 y z.2.1)| ∂volume) ∧
      (∑' z : ο × (ι × ℕ), ∫ y in Ici (0 : ℝ),
        (W z.1 y*Real.exp (-β*(|J z.1|+y^2)))*
          |response A v z.2.1 z.2.2 (f z.1 y z.2.1)| ∂volume) ≤
      ∑' j, ∫ y in Ici (0 : ℝ), W j y*Real.exp (-β*(|J j|+y^2)) ∂volume := by
  let w : ο → ℝ → ℝ := fun j y => W j y*Real.exp (-β*(|J j|+y^2))
  let B : ο → ℝ := fun j => ∫ y in Ici (0 : ℝ), w j y ∂volume
  let a : ο → (ι × ℕ) → ℝ := fun j z => ∫ y in Ici (0 : ℝ),
    w j y*|response A v z.1 z.2 (f j y z.1)| ∂volume
  have hw0 (j : ο) : ∀ᵐ y ∂((volume : Measure ℝ).restrict (Ici 0)), 0 ≤ w j y := by
    filter_upwards [hW0 j] with y hy
    exact mul_nonneg hy (Real.exp_pos _).le
  have hB0 (j : ο) : 0 ≤ B j := integral_nonneg_of_ae (hw0 j)
  have ha (j : ο) (z : ι × ℕ) : 0 ≤ a j z := by
    apply integral_nonneg_of_ae
    filter_upwards [hw0 j] with y hy
    exact mul_nonneg hy (abs_nonneg _)
  have hr (j : ο) : Summable (a j) ∧ (∑' z, a j z) ≤ B j := by
    have hh : ∀ᵐ y ∂((volume : Measure ℝ).restrict (Ici 0)),
      Summable (fun z : ι × ℕ => |response A v z.1 z.2 (f j y z.1)|) ∧
      (∑' z : ι × ℕ, |response A v z.1 z.2 (f j y z.1)|) ≤ 1 := by
      filter_upwards [hreg j] with y hy
      exact normalized_response_budget A v (f j y) (d j y) (dd j y) C hC
        hy.1 hy.2.1 hy.2.2.1 hy.2.2.2 hbudget
    obtain ⟨_,hs,hb⟩ := integrated_absolute_budget ((volume : Measure ℝ).restrict (Ici 0))
      (fun (z : ι × ℕ) y => response A v z.1 z.2 (f j y z.1)) (w j) 1
      (by norm_num) (hW j) (hw0 j) (hm j) hh
    exact ⟨hs,by simpa only [one_mul] using hb⟩
  apply pair_summable_and_bound a B ha _ hthermal hB0
  intro j S
  exact ((hr j).1.sum_le_tsum S (fun z _ => ha j z)).trans (hr j).2

#print axioms boundary_tendsto
#print axioms primitive_difference
#print axioms primitive_envelope_ordered
#print axioms primitive_envelope
#print axioms primitive_moving
#print axioms local_mul_continuous
#print axioms local_tests_cumulative
#print axioms moving_test_primitive
#print axioms moving_cell_test
#print axioms barycenter_tendsto
#print axioms signed_cell_tendsto
#print axioms integrated_absolute_budget
#print axioms normalized_response_budget
#print axioms output_thermal_global

end Wariorge.ContinuityThermalOutput


/-!
F04-B1 R02: arbitrary-filter continuity of full signed response by
uniform finite retention. Independent branch from certified F03-E R02;
the moving-cell continuity results of F04-A can be connected later.
No summable pointwise common majorant is assumed.
-/
namespace Wariorge.ResponseContinuityAssembly
open Filter Wariorge.UniformGlobalResponse
open scoped BigOperators Topology

theorem signed_sum_summable {I : Type*} (a : I → ℝ)
    (ha : Summable (fun i => |a i|)) : Summable a :=
  Summable.of_norm_bounded _ ha (fun i => by rw [Real.norm_eq_abs])

theorem signed_sum_abs_bound {I : Type*} (a : I → ℝ)
    (ha : Summable (fun i => |a i|)) :
    |∑' i, a i| ≤ ∑' i, |a i| := by
  simpa only [Real.norm_eq_abs] using
    (norm_tsum_le_tsum_norm (f := a) (by simpa only [Real.norm_eq_abs] using ha))

theorem retained_sum_approx {I : Type*} [DecidableEq I] (a : I → ℝ)
    (ha : Summable (fun i => |a i|)) (S : Finset I) :
    |(∑' i, a i) - ∑ i ∈ S, a i| ≤
      ∑' i, if i ∈ S then 0 else |a i| := by
  let b : I → ℝ := fun i => if i ∈ S then a i else 0
  let c : I → ℝ := fun i => if i ∈ S then 0 else a i
  have hb : Summable (fun i => |b i|) :=
    Summable.of_nonneg_of_le (fun i => abs_nonneg _) (fun i => by
      by_cases hi : i ∈ S <;> simp [b,hi,abs_nonneg]) ha
  have hc : Summable (fun i => |c i|) :=
    Summable.of_nonneg_of_le (fun i => abs_nonneg _) (fun i => by
      by_cases hi : i ∈ S <;> simp [c,hi,abs_nonneg]) ha
  have he : (∑' i, b i) = ∑ i ∈ S, a i := by
    rw [tsum_eq_sum (s := S) (f := b) (fun i hi => by simp [b,hi])]
    apply Finset.sum_congr rfl
    intro i hi
    simp [b,hi]
  have hsplit : (∑' i, a i) = (∑' i, b i) + (∑' i, c i) := by
    calc
      _ = ∑' i, (b i+c i) := by
        apply tsum_congr
        intro i
        by_cases hi : i ∈ S <;> simp [b,c,hi]
      _ = _ := (signed_sum_summable b hb).tsum_add (signed_sum_summable c hc)
  rw [hsplit,he,add_sub_cancel_left]
  have hh := signed_sum_abs_bound c hc
  apply hh.trans_eq
  apply tsum_congr
  intro i
  by_cases hi : i ∈ S <;> simp [c,hi]

theorem finite_sum_tendsto {I X : Type*} (L : Filter X)
    (a : X → I → ℝ) (b : I → ℝ) (S : Finset I)
    (h : ∀ i ∈ S, Tendsto (fun x => a x i) L (𝓝 (b i))) :
    Tendsto (fun x => ∑ i ∈ S, a x i) L (𝓝 (∑ i ∈ S, b i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (tendsto_const_nhds : Tendsto (fun _ : X => (0 : ℝ)) L (𝓝 0))
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i S)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

-- Uniform truncation in the parameter is sufficient for continuity.
-- Works for arbitrary filters rather than only sequences.
theorem uniform_retention_tsum_tendsto {I X : Type*} [DecidableEq I]
    (L : Filter X) (a : X → I → ℝ) (b : I → ℝ)
    (ha : ∀ x, Summable (fun i => |a x i|))
    (hb : Summable (fun i => |b i|))
    (h : ∀ i, Tendsto (fun x => a x i) L (𝓝 (b i)))
    (ht : ∀ ε : ℝ, 0 < ε → ∃ S : Finset I,
      (∀ x, (∑' i, if i ∈ S then 0 else |a x i|) < ε) ∧
      (∑' i, if i ∈ S then 0 else |b i|) < ε) :
    Tendsto (fun x => ∑' i, a x i) L (𝓝 (∑' i, b i)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hδ : 0 < ε/3 := by linarith
  obtain ⟨S,hS,hSb⟩ := ht (ε/3) hδ
  have hfin := finite_sum_tendsto L a b S (fun i _ => h i)
  filter_upwards [Metric.tendsto_nhds.mp hfin (ε/3) hδ] with x hx
  rw [Real.dist_eq] at hx ⊢
  have h1 := (retained_sum_approx (a x) (ha x) S).trans_lt (hS x)
  have h2 := (retained_sum_approx b hb S).trans_lt hSb
  have h3 : |(∑ i ∈ S, b i)-(∑' i, b i)| < ε/3 := by
    rw [abs_sub_comm]
    exact h2
  calc
    _ = |((∑' i, a x i)-(∑ i ∈ S, a x i)) +
      (((∑ i ∈ S, a x i)-(∑ i ∈ S, b i)) +
       ((∑ i ∈ S, b i)-(∑' i, b i)))| := by congr 1 <;> ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ |(∑' i, a x i)-(∑ i ∈ S, a x i)| +
        (|(∑ i ∈ S, a x i)-(∑ i ∈ S, b i)| +
          |(∑ i ∈ S, b i)-(∑' i, b i)|) :=
      add_le_add_left (abs_add_le _ _) _
    _ < ε := by linarith only [h1,hx,h3]

theorem retained_pairs_mem {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (K : ι → ℕ) (z : ι × ℕ) :
    z ∈ S.biUnion (fun i => (Finset.range (K i)).image (fun n => (i,n))) ↔
      z.1 ∈ S ∧ z.2 < K z.1 := by
  constructor
  · intro h
    obtain ⟨i,hi,hn⟩ := Finset.mem_biUnion.mp h
    obtain ⟨n,hn,he⟩ := Finset.mem_image.mp hn
    have h1 : i = z.1 := congrArg Prod.fst he
    have h2 : n = z.2 := congrArg Prod.snd he
    subst i
    subst n
    exact ⟨hi,Finset.mem_range.mp hn⟩
  · rintro ⟨hi,hn⟩
    exact Finset.mem_biUnion.mpr ⟨z.1,hi,Finset.mem_image.mpr
      ⟨z.2,Finset.mem_range.mpr hn,Prod.ext rfl rfl⟩⟩

variable {ι α ο : Type*} [DecidableEq ι] (A : DensityBand ι α)

noncomputable def fullResponse (f : ο → ι → ℝ → ℝ) (v : α) (y : ο) : ℝ :=
  ∑' z : ι × ℕ, response A v z.1 z.2 (f y z.1)

theorem full_response_bound (f d dd : ο → ι → ℝ → ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ y i, Measurable (f y i))
    (hd : ∀ y i x, HasDerivAt (f y i) (d y i x) x)
    (hdd : ∀ y i x, HasDerivAt (d y i) (dd y i x) x)
    (hc : ∀ y i x, |dd y i x| ≤ C) (v : α) (y : ο) :
    |fullResponse A f v y| ≤ (C/8)*(∑' i, budget A i) := by
  obtain ⟨hs,hb⟩ := response_global A v (f y) (d y) (dd y) C hC (hf y) (hd y) (hdd y) (hc y)
  exact (signed_sum_abs_bound _ hs).trans hb

set_option maxHeartbeats 1600000 in
theorem full_response_tendsto {X : Type*} (L : Filter X)
    (f d dd : ο → ι → ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ y i, Measurable (f y i))
    (hd : ∀ y i x, HasDerivAt (f y i) (d y i x) x)
    (hdd : ∀ y i x, HasDerivAt (d y i) (dd y i x) x)
    (hc : ∀ y i x, |dd y i x| ≤ C)
    (v : X → α) (y : X → ο) (v0 : α) (y0 : ο)
    (hcell : ∀ (z : ι × ℕ), Tendsto
      (fun x => response A (v x) z.1 z.2 (f (y x) z.1)) L
      (𝓝 (response A v0 z.1 z.2 (f y0 z.1)))) :
    Tendsto (fun x => fullResponse A f (v x) (y x)) L
      (𝓝 (fullResponse A f v0 y0)) := by
  let a : X → (ι × ℕ) → ℝ := fun x z => response A (v x) z.1 z.2 (f (y x) z.1)
  let b : (ι × ℕ) → ℝ := fun z => response A v0 z.1 z.2 (f y0 z.1)
  change Tendsto (fun x => ∑' z, a x z) L (𝓝 (∑' z, b z))
  refine uniform_retention_tsum_tendsto (I := ι × ℕ) L a b ?_ ?_ hcell ?_
  · intro x
    exact (response_global A (v x) (f (y x)) (d (y x)) (dd (y x)) C hC
      (hf (y x)) (hd (y x)) (hdd (y x)) (hc (y x))).1
  · exact (response_global A v0 (f y0) (d y0) (dd y0) C hC
      (hf y0) (hd y0) (hdd y0) (hc y0)).1
  · intro ε hε
    obtain ⟨I,K,hIK⟩ := response_uniform_finite A f d dd C hC hf hd hdd hc ε hε
    let S := I.biUnion (fun i => (Finset.range (K i)).image (fun n => (i,n)))
    refine ⟨S,?_,?_⟩
    · intro x
      simpa only [a,S,retained_pairs_mem] using (hIK (v x) (y x)).2
    · simpa only [b,S,retained_pairs_mem] using (hIK v0 y0).2

theorem full_response_continuous [TopologicalSpace α] [TopologicalSpace ο]
    (f d dd : ο → ι → ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ y i, Measurable (f y i))
    (hd : ∀ y i x, HasDerivAt (f y i) (d y i x) x)
    (hdd : ∀ y i x, HasDerivAt (d y i) (dd y i x) x)
    (hc : ∀ y i x, |dd y i x| ≤ C)
    (hcell : ∀ z : ι × ℕ, Continuous (fun q : α × ο =>
      response A q.1 z.1 z.2 (f q.2 z.1))) :
    Continuous (fun q : α × ο => fullResponse A f q.1 q.2) := by
  rw [continuous_iff_continuousAt]
  intro q
  exact full_response_tendsto A (𝓝 q) f d dd C hC hf hd hdd hc
    Prod.fst Prod.snd q.1 q.2 (fun z => (hcell z).continuousAt.tendsto)

#print axioms signed_sum_summable
#print axioms signed_sum_abs_bound
#print axioms retained_sum_approx
#print axioms finite_sum_tendsto
#print axioms uniform_retention_tsum_tendsto
#print axioms retained_pairs_mem
#print axioms full_response_bound
#print axioms full_response_tendsto
#print axioms full_response_continuous

end Wariorge.ResponseContinuityAssembly


/-! F04-B2 R02: arbitrary-filter moving-cell continuity, joint kernel
continuity, and actual output measurability. The original two certified
branches are preserved verbatim above. -/
namespace Wariorge.JointResponseContinuity
open Filter Wariorge.CellMeasure Wariorge.CellResponse Wariorge.Quantile
  Wariorge.QuantilePopulation Wariorge.ContinuityThermalOutput
  Wariorge.UniformGlobalResponse Wariorge.ResponseContinuityAssembly
open scoped Interval BigOperators Topology

theorem boundary_tendsto_filter {X : Type*} (L : Filter X) (P : X → HalfLineDensity) (Q : HalfLineDensity)
    (h : ∀ u : ℝ, 0 ≤ u → Tendsto (fun k => cumulative (P k).p u) L (𝓝 (cumulative Q.p u)))
    (n : ℕ) : Tendsto (fun k => boundary (P k) n) L (𝓝 (boundary Q n)) := by
  classical
  by_cases hn : n = 0
  · subst n
    simpa only [boundary_zero] using (tendsto_const_nhds : Tendsto (fun _ : X => (0 : ℝ)) L (𝓝 0))
  let b := boundary Q n
  have hb : 0 < b := by
    have hh := boundary_strictMono Q (show 0 < n by omega)
    rw [boundary_zero] at hh
    exact hh
  have hbn : cumulative Q.p b = (n : ℝ) := (boundary_spec Q n).2
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let l := max 0 (b-ε/2)
  let r := b+ε/2
  have hl : 0 ≤ l := le_max_left _ _
  have hlb : l < b := max_lt hb (by linarith)
  have hbr : b < r := by dsimp [r]; linarith
  have hr : 0 ≤ r := hb.le.trans hbr.le
  have hlow := cumulative_strictMonoOn Q (show l ∈ Ici (0 : ℝ) from hl)
    (show b ∈ Ici (0 : ℝ) from hb.le) hlb
  have hhigh := cumulative_strictMonoOn Q (show b ∈ Ici (0 : ℝ) from hb.le)
    (show r ∈ Ici (0 : ℝ) from hr) hbr
  rw [hbn] at hlow hhigh
  have hevL := Metric.tendsto_nhds.mp (h l hl) ((n : ℝ)-cumulative Q.p l) (sub_pos.mpr hlow)
  have hevR := Metric.tendsto_nhds.mp (h r hr) (cumulative Q.p r-(n : ℝ)) (sub_pos.mpr hhigh)
  filter_upwards [hevL,hevR] with k hkL hkR
  rw [Real.dist_eq] at hkL hkR
  have hL : cumulative (P k).p l < (n : ℝ) := by linarith [(abs_lt.mp hkL).2]
  have hR : (n : ℝ) < cumulative (P k).p r := by linarith [(abs_lt.mp hkR).1]
  have hs := boundary_spec (P k) n
  have h1 : l < boundary (P k) n := by
    by_contra! hle
    have hh := (cumulative_strictMonoOn (P k)).monotoneOn
      (show boundary (P k) n ∈ Ici (0 : ℝ) from hs.1)
      (show l ∈ Ici (0 : ℝ) from hl) hle
    rw [hs.2] at hh
    exact (not_le_of_gt hL) hh
  have h2 : boundary (P k) n < r := by
    by_contra! hle
    have hh := (cumulative_strictMonoOn (P k)).monotoneOn
      (show r ∈ Ici (0 : ℝ) from hr)
      (show boundary (P k) n ∈ Ici (0 : ℝ) from hs.1) hle
    rw [hs.2] at hh
    exact (not_le_of_gt hR) hh
  have h3 : b-ε/2 ≤ l := le_max_right _ _
  change boundary (P k) n < b+ε/2 at h2
  change dist (boundary (P k) n) b < ε
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem primitive_moving_filter {X : Type*} (L : Filter X) (f : X → ℝ → ℝ) (f0 g : ℝ → ℝ)
    (u : X → ℝ) (u0 R : ℝ) (hu0 : u0 ∈ Icc (0 : ℝ) R)
    (hu : Tendsto u L (𝓝 u0))
    (humem : ∀ᶠ k in L, u k ∈ Icc (0 : ℝ) R)
    (hf : ∀ k, IntegrableOn (f k) (Icc 0 R) volume)
    (hg : IntegrableOn g (Icc 0 R) volume)
    (hdom : ∀ k, ∀ᵐ x ∂(base 0 R), |f k x| ≤ g x)
    (hfixed : Tendsto (fun k => cumulative (f k) u0) L (𝓝 (cumulative f0 u0))) :
    Tendsto (fun k => cumulative (f k) (u k)) L (𝓝 (cumulative f0 u0)) := by
  have hR : 0 ≤ R := hu0.1.trans hu0.2
  have hwithin : Tendsto u L (𝓝[Icc (0 : ℝ) R] u0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu,humem⟩
  have hc := (cumulative_continuous_on g R hR hg u0 hu0).tendsto.comp hwithin
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hhalf : 0 < ε/2 := by linarith
  have ha := Metric.tendsto_nhds.mp hc (ε/2) hhalf
  have hb := Metric.tendsto_nhds.mp hfixed (ε/2) hhalf
  filter_upwards [humem,ha,hb] with k hk ha hb
  rw [Real.dist_eq] at ha hb ⊢
  change |cumulative g (u k)-cumulative g u0| < ε/2 at ha
  have hh := primitive_envelope (f k) g R u0 (u k) hu0 hk (hf k) hg (hdom k)
  calc
    _ = |(cumulative (f k) (u k)-cumulative (f k) u0) +
      (cumulative (f k) u0-cumulative f0 u0)| := by congr 1 <;> ring
    _ ≤ _ := abs_add_le _ _
    _ < ε := by linarith only [hh,ha,hb]

def LocalTestConvergenceFilter {X : Type*} (L : Filter X) (P : X → HalfLineDensity) (Q : HalfLineDensity) : Prop :=
  ∀ (f : ℝ → ℝ), Continuous f → ∀ u : ℝ, 0 ≤ u →
    Tendsto (fun k => cumulative (fun x => (P k).p x*f x) u) L
      (𝓝 (cumulative (fun x => Q.p x*f x) u))

theorem local_tests_cumulative_filter {X : Type*} (L : Filter X) (P : X → HalfLineDensity) (Q : HalfLineDensity)
    (h : LocalTestConvergenceFilter L P Q) (u : ℝ) (hu : 0 ≤ u) :
    Tendsto (fun k => cumulative (P k).p u) L (𝓝 (cumulative Q.p u)) := by
  simpa only [mul_one] using h (fun _ => (1 : ℝ)) continuous_const u hu

theorem moving_test_primitive_filter {X : Type*} (L : Filter X) (P : X → HalfLineDensity) (Q : HalfLineDensity)
    (q : ℝ → ℝ)
    (hq : ∀ R : ℝ, 0 ≤ R → IntegrableOn q (Icc 0 R) volume)
    (hdom : ∀ k R, 0 ≤ R → ∀ᵐ x ∂(base 0 R), 0 ≤ (P k).p x ∧ (P k).p x ≤ q x)
    (h : LocalTestConvergenceFilter L P Q) (f : ℝ → ℝ) (hf : Continuous f)
    (n : ℕ) :
    Tendsto (fun k => cumulative (fun x => (P k).p x*f x) (boundary (P k) n)) L
      (𝓝 (cumulative (fun x => Q.p x*f x) (boundary Q n))) := by
  let u : X → ℝ := fun k => boundary (P k) n
  let u0 := boundary Q n
  let R := u0+1
  have hu0 : 0 ≤ u0 := (boundary_spec Q n).1
  have hR : 0 ≤ R := by dsimp [R]; linarith
  have hu := boundary_tendsto_filter L P Q (local_tests_cumulative_filter L P Q h) n
  have hm : ∀ᶠ k in L, u k ∈ Icc (0 : ℝ) R := by
    have he := Metric.tendsto_nhds.mp hu 1 (by norm_num)
    filter_upwards [he] with k hk
    rw [Real.dist_eq] at hk
    refine ⟨(boundary_spec (P k) n).1,?_⟩
    change boundary (P k) n ≤ boundary Q n+1
    linarith [(abs_lt.mp hk).2]
  apply primitive_moving_filter L (fun k x => (P k).p x*f x) (fun x => Q.p x*f x)
    (fun x => q x*|f x|) u u0 R
    ⟨hu0,by dsimp [R]; linarith⟩ hu hm
    (fun k => local_mul_continuous (P k).p f R ((P k).local_integrable R hR) hf)
    (local_mul_continuous q (fun x => |f x|) R (hq R hR) hf.abs) _ (h f hf u0 hu0)
  intro k
  filter_upwards [hdom k R hR] with x hx
  rw [abs_mul,abs_of_nonneg hx.1]
  exact mul_le_mul_of_nonneg_right hx.2 (abs_nonneg _)

theorem moving_cell_test_filter {X : Type*} (L : Filter X) (P : X → HalfLineDensity) (Q : HalfLineDensity)
    (q : ℝ → ℝ)
    (hq : ∀ R : ℝ, 0 ≤ R → IntegrableOn q (Icc 0 R) volume)
    (hdom : ∀ k R, 0 ≤ R → ∀ᵐ x ∂(base 0 R), 0 ≤ (P k).p x ∧ (P k).p x ≤ q x)
    (h : LocalTestConvergenceFilter L P Q) (f : ℝ → ℝ) (hf : Continuous f) (n : ℕ) :
    Tendsto (fun k => ∫ x in Icc (boundary (P k) n) (boundary (P k) (n+1)), (P k).p x*f x ∂volume)
      L (𝓝 (∫ x in Icc (boundary Q n) (boundary Q (n+1)), Q.p x*f x ∂volume)) := by
  have he (D : HalfLineDensity) :
      (∫ x in Icc (boundary D n) (boundary D (n+1)), D.p x*f x ∂volume) =
      cumulative (fun x => D.p x*f x) (boundary D (n+1)) -
      cumulative (fun x => D.p x*f x) (boundary D n) := by
    symm
    exact primitive_difference (fun x => D.p x*f x) (boundary D (n+1))
      (boundary D n) (boundary D (n+1)) (boundary_spec D n).1
      (boundary_strictMono D (Nat.lt_succ_self n)).le le_rfl
      (local_mul_continuous D.p f _ (D.local_integrable _ (boundary_spec D (n+1)).1) hf)
  simpa only [he] using
    (moving_test_primitive_filter L P Q q hq hdom h f hf (n+1)).sub
      (moving_test_primitive_filter L P Q q hq hdom h f hf n)

theorem barycenter_tendsto_filter {X : Type*} (L : Filter X) (P : X → HalfLineDensity) (Q : HalfLineDensity)
    (hp : ∀ k, ReciprocalLocal (P k)) (hQ : ReciprocalLocal Q) (q : ℝ → ℝ)
    (hq : ∀ R : ℝ, 0 ≤ R → IntegrableOn q (Icc 0 R) volume)
    (hdom : ∀ k R, 0 ≤ R → ∀ᵐ x ∂(base 0 R), 0 ≤ (P k).p x ∧ (P k).p x ≤ q x)
    (h : LocalTestConvergenceFilter L P Q) (n : ℕ) :
    Tendsto (fun k => barycenter (P k) (hp k) n) L (𝓝 (barycenter Q hQ n)) := by
  simpa only [barycenter_eq_integral] using moving_cell_test_filter L P Q q hq hdom h (fun x => x) continuous_id n

theorem signed_cell_tendsto_filter {X : Type*} (L : Filter X) (P : X → HalfLineDensity) (Q : HalfLineDensity)
    (hp : ∀ k, ReciprocalLocal (P k)) (hQ : ReciprocalLocal Q) (q : ℝ → ℝ)
    (hq : ∀ R : ℝ, 0 ≤ R → IntegrableOn q (Icc 0 R) volume)
    (hdom : ∀ k R, 0 ≤ R → ∀ᵐ x ∂(base 0 R), 0 ≤ (P k).p x ∧ (P k).p x ≤ q x)
    (h : LocalTestConvergenceFilter L P Q) (f : ℝ → ℝ) (hf : Continuous f) (n : ℕ) :
    Tendsto (fun k => signedIntegral (cellSigned (quantileCell (P k) (hp k) n)) f)
      L (𝓝 (signedIntegral (cellSigned (quantileCell Q hQ n)) f)) := by
  have ht := barycenter_tendsto_filter L P Q hp hQ q hq hdom h n
  have h1 := (hf.continuousAt : ContinuousAt f (barycenter Q hQ n)).tendsto.comp ht
  have h2 := moving_cell_test_filter L P Q q hq hdom h f hf n
  have he (D : HalfLineDensity) (hD : ReciprocalLocal D) :
      signedIntegral (cellSigned (quantileCell D hD n)) f =
      f (barycenter D hD n) -
      ∫ x in Icc (boundary D n) (boundary D (n+1)), D.p x*f x ∂volume := by
    rw [signed_integral_eq_defect,cellDefect,density_integral]
    rfl
  simpa only [he] using h1.sub h2

-- Compactness converts ordinary joint continuity into uniform control
-- of the kernel perturbation over the relevant bounded cell.
theorem kernel_uniform_near {Y : Type*} [TopologicalSpace Y]
    (f : Y → ℝ → ℝ) (hf : Continuous (fun z : Y × ℝ => f z.1 z.2))
    (y : Y) (R ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ y' in 𝓝 y, ∀ x ∈ Icc (0 : ℝ) R, |f y' x-f y x| < ε := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro x hx
  have hc : Continuous (fun z : Y × ℝ => |f z.1 z.2-f y z.2|) :=
    (hf.sub (hf.comp (continuous_const.prodMk continuous_snd))).abs
  have he := Metric.tendsto_nhds.mp (hc.continuousAt (x := (y,x))).tendsto ε hε
  filter_upwards [he] with z hz
  simpa only [Real.dist_eq,sub_self,abs_zero,sub_zero,abs_abs] using hz

theorem cell_test_integrable (c : DensityCell) (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable f c.measure := by
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image (f := fun x => ‖f x‖)
    (hf.norm.continuousOn : ContinuousOn (fun x => ‖f x‖) (Icc c.l c.r))
  apply (integrable_const M : Integrable (fun _ : ℝ => M) c.measure).mono'
    hf.measurable.aestronglyMeasurable
  filter_upwards [density_measure_support c] with x hx
  exact hM ⟨x,hx,rfl⟩

theorem cell_kernel_perturbation (c : DensityCell) (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) (R δ : ℝ)
    (hl : 0 ≤ c.l) (hr : c.r ≤ R)
    (h : ∀ x ∈ Icc (0 : ℝ) R, |f x-g x| ≤ δ) :
    |signedIntegral (cellSigned c) f-signedIntegral (cellSigned c) g| ≤ 2*δ := by
  have hsub : Icc c.l c.r ⊆ Icc (0 : ℝ) R := fun x hx =>
    ⟨hl.trans hx.1,hx.2.trans hr⟩
  have hm := h (mean c.measure) (hsub (barycenter_in_cell c))
  have hi : |(∫ x, f x ∂c.measure)-(∫ x, g x ∂c.measure)| ≤ δ := by
    rw [← integral_sub (cell_test_integrable c f hf) (cell_test_integrable c g hg)]
    have hh := norm_integral_le_of_norm_le (f := fun x => f x-g x)
      (integrable_const δ : Integrable (fun _ : ℝ => δ) c.measure) (by
        filter_upwards [density_measure_support c] with x hx
        simpa only [Real.norm_eq_abs] using h x (hsub hx))
    rw [prob_integral_const,Real.norm_eq_abs] at hh
    exact hh
  rw [signed_integral_eq_defect,signed_integral_eq_defect,cellDefect,cellDefect]
  calc
    _ = |(f (mean c.measure)-g (mean c.measure))-
      ((∫ x, f x ∂c.measure)-(∫ x, g x ∂c.measure))| := by congr 1 <;> ring
    _ ≤ |f (mean c.measure)-g (mean c.measure)| +
        |(∫ x, f x ∂c.measure)-(∫ x, g x ∂c.measure)| := by
      simpa only [sub_eq_add_neg,abs_neg] using
        (abs_add_le (f (mean c.measure)-g (mean c.measure))
          (-((∫ x, f x ∂c.measure)-(∫ x, g x ∂c.measure))))
    _ ≤ 2*δ := by linarith only [hm,hi]

theorem kernel_slice_continuous {Y : Type*} [TopologicalSpace Y]
    (f : Y → ℝ → ℝ) (hf : Continuous (fun z : Y × ℝ => f z.1 z.2)) (y : Y) :
    Continuous (f y) :=
  hf.comp (continuous_const.prodMk continuous_id)

theorem joint_signed_cell_tendsto {X Y : Type*} [TopologicalSpace Y] (L : Filter X)
    (P : X → HalfLineDensity) (Q : HalfLineDensity)
    (hp : ∀ k, ReciprocalLocal (P k)) (hQ : ReciprocalLocal Q) (q : ℝ → ℝ)
    (hq : ∀ R : ℝ, 0 ≤ R → IntegrableOn q (Icc 0 R) volume)
    (hdom : ∀ k R, 0 ≤ R → ∀ᵐ x ∂(base 0 R), 0 ≤ (P k).p x ∧ (P k).p x ≤ q x)
    (h : LocalTestConvergenceFilter L P Q) (f : Y → ℝ → ℝ)
    (hf : Continuous (fun z : Y × ℝ => f z.1 z.2))
    (y : X → Y) (y0 : Y) (hy : Tendsto y L (𝓝 y0)) (n : ℕ) :
    Tendsto (fun k => signedIntegral (cellSigned (quantileCell (P k) (hp k) n)) (f (y k)))
      L (𝓝 (signedIntegral (cellSigned (quantileCell Q hQ n)) (f y0))) := by
  let R := boundary Q (n+1)+1
  have ht := boundary_tendsto_filter L P Q (local_tests_cumulative_filter L P Q h) (n+1)
  have hr : ∀ᶠ k in L, boundary (P k) (n+1) ≤ R := by
    filter_upwards [Metric.tendsto_nhds.mp ht 1 (by norm_num)] with k hk
    rw [Real.dist_eq] at hk
    change boundary (P k) (n+1) ≤ boundary Q (n+1)+1
    linarith [(abs_lt.mp hk).2]
  have hfixed := signed_cell_tendsto_filter L P Q hp hQ q hq hdom h
    (f y0) (kernel_slice_continuous f hf y0) n
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hnear := hy.eventually (kernel_uniform_near f hf y0 R (ε/4) (by linarith))
  have hfix := Metric.tendsto_nhds.mp hfixed (ε/2) (by linarith)
  filter_upwards [hr,hnear,hfix] with k hk hkn hfk
  let c := quantileCell (P k) (hp k) n
  let c0 := quantileCell Q hQ n
  have hd := cell_kernel_perturbation c (f (y k)) (f y0)
    (kernel_slice_continuous f hf (y k)) (kernel_slice_continuous f hf y0)
    R (ε/4) (boundary_spec (P k) n).1 hk (fun x hx => (hkn x hx).le)
  change dist (signedIntegral (cellSigned c) (f (y k)))
    (signedIntegral (cellSigned c0) (f y0)) < ε
  rw [Real.dist_eq]
  rw [Real.dist_eq] at hfk
  change |signedIntegral (cellSigned c) (f y0) -
    signedIntegral (cellSigned c0) (f y0)| < ε/2 at hfk
  calc
    _ ≤ |signedIntegral (cellSigned c) (f (y k))-signedIntegral (cellSigned c) (f y0)| +
      |signedIntegral (cellSigned c) (f y0)-signedIntegral (cellSigned c0) (f y0)| :=
      abs_sub_le _ _ _
    _ < ε := by linarith only [hd,hfk]

-- Fixed output dependence needs no topology or convergence assumption
-- on the set of provisional densities.
theorem cell_output_continuous {Y : Type*} [TopologicalSpace Y]
    (c : DensityCell) (hl : 0 ≤ c.l) (f : Y → ℝ → ℝ)
    (hf : Continuous (fun z : Y × ℝ => f z.1 z.2)) :
    Continuous (fun y => signedIntegral (cellSigned c) (f y)) := by
  rw [continuous_iff_continuousAt]
  intro y
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [kernel_uniform_near f hf y c.r (ε/3) (by linarith)] with y' hy'
  rw [Real.dist_eq]
  have hh := cell_kernel_perturbation c (f y') (f y)
    (kernel_slice_continuous f hf y') (kernel_slice_continuous f hf y)
    c.r (ε/3) hl le_rfl (fun x hx => (hy' x hx).le)
  linarith only [hh,hε]

variable {ι α : Type*} (A : DensityBand ι α)

theorem band_local_dom (v : α) (i : ι) (R : ℝ) :
    ∀ᵐ x ∂(base 0 R), 0 ≤ (A.p v i).p x ∧ (A.p v i).p x ≤ A.q i x :=
  ae_mono (Measure.restrict_mono (fun _ hx => hx.1) le_rfl) (A.upper_envelope v i)

theorem output_response_continuous {Y : Type*} [TopologicalSpace Y]
    (v : α) (i : ι) (n : ℕ) (f : Y → ℝ → ℝ)
    (hf : Continuous (fun z : Y × ℝ => f z.1 z.2)) :
    Continuous (fun y => response A v i n (f y)) :=
  cell_output_continuous (quantileCell (A.p v i) (A.local_rec v i) n)
    (boundary_spec (A.p v i) n).1 f hf

theorem output_response_aestronglyMeasurable (v : α) (i : ι) (n : ℕ)
    (f : ℝ → ℝ → ℝ) (hf : Continuous (fun z : ℝ × ℝ => f z.1 z.2))
    (μ : Measure ℝ) :
    AEStronglyMeasurable (fun y => response A v i n (f y)) μ :=
  (output_response_continuous A v i n f hf).measurable.aestronglyMeasurable

-- The topology need only make the actual bounded-interval tests continuous.
def BandTestsContinuous [TopologicalSpace α] : Prop :=
  ∀ (i : ι) (f : ℝ → ℝ), Continuous f → ∀ u : ℝ, 0 ≤ u →
    Continuous (fun v => cumulative (fun x => (A.p v i).p x*f x) u)

theorem band_joint_cell_continuous {Y : Type*} [TopologicalSpace α] [TopologicalSpace Y]
    (h : BandTestsContinuous A) (i : ι) (n : ℕ) (f : Y → ℝ → ℝ)
    (hf : Continuous (fun z : Y × ℝ => f z.1 z.2)) :
    Continuous (fun z : α × Y => response A z.1 i n (f z.2)) := by
  rw [continuous_iff_continuousAt]
  intro z
  apply joint_signed_cell_tendsto (𝓝 z) (fun w : α × Y => A.p w.1 i)
    (A.p z.1 i) (fun w => A.local_rec w.1 i) (A.local_rec z.1 i) (A.q i)
    (A.upper_local i) (fun w R _ => band_local_dom A w.1 i R) _ f hf
    Prod.snd z.2 continuous_snd.continuousAt.tendsto n
  intro g hg u hu
  exact ((h i g hg u hu).comp continuous_fst).continuousAt.tendsto

theorem band_joint_full_response {Y : Type*} [DecidableEq ι]
    [TopologicalSpace α] [TopologicalSpace Y] (h : BandTestsContinuous A)
    (f d dd : Y → ι → ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ i, Continuous (fun z : Y × ℝ => f z.1 i z.2))
    (hd : ∀ y i x, HasDerivAt (f y i) (d y i x) x)
    (hdd : ∀ y i x, HasDerivAt (d y i) (dd y i x) x)
    (hc : ∀ y i x, |dd y i x| ≤ C) :
    Continuous (fun z : α × Y => fullResponse A f z.1 z.2) := by
  apply full_response_continuous A f d dd C hC
    (fun y i => (kernel_slice_continuous (fun y x => f y i x) (hf i) y).measurable)
    hd hdd hc
  intro z
  exact band_joint_cell_continuous A h z.1 z.2 (fun y x => f y z.1 x) (hf z.1)

theorem output_thermal_continuous_kernel {ο : Type*} (v : α)
    (f d dd : ο → ℝ → ι → ℝ → ℝ) (W : ο → ℝ → ℝ)
    (J : ο → ℝ) (β C : ℝ) (hC : 0 ≤ C)
    (hbudget : (C/8)*(∑' i, budget A i) ≤ 1)
    (hW : ∀ j, IntegrableOn (fun y => W j y*Real.exp (-β*(|J j|+y^2))) (Ici 0) volume)
    (hW0 : ∀ j, ∀ᵐ y ∂((volume : Measure ℝ).restrict (Ici 0)), 0 ≤ W j y)
    (hthermal : Summable (fun j => ∫ y in Ici (0 : ℝ), W j y*Real.exp (-β*(|J j|+y^2)) ∂volume))
    (hf : ∀ j i, Continuous (fun z : ℝ × ℝ => f j z.1 i z.2))
    (hd : ∀ j y i x, HasDerivAt (f j y i) (d j y i x) x)
    (hdd : ∀ j y i x, HasDerivAt (d j y i) (dd j y i x) x)
    (hc : ∀ j y i x, |dd j y i x| ≤ C) :
    Summable (fun z : ο × (ι × ℕ) => ∫ y in Ici (0 : ℝ),
      (W z.1 y*Real.exp (-β*(|J z.1|+y^2)))*
        |response A v z.2.1 z.2.2 (f z.1 y z.2.1)| ∂volume) ∧
      (∑' z : ο × (ι × ℕ), ∫ y in Ici (0 : ℝ),
        (W z.1 y*Real.exp (-β*(|J z.1|+y^2)))*
          |response A v z.2.1 z.2.2 (f z.1 y z.2.1)| ∂volume) ≤
      ∑' j, ∫ y in Ici (0 : ℝ), W j y*Real.exp (-β*(|J j|+y^2)) ∂volume := by
  apply output_thermal_global A v f d dd W J β C hC hbudget hW hW0 hthermal
  · intro j z
    exact output_response_aestronglyMeasurable A v z.1 z.2
      (fun y x => f j y z.1 x) (hf j z.1) _
  · intro j
    filter_upwards [] with y
    exact ⟨fun i => (kernel_slice_continuous (fun y x => f j y i x) (hf j i) y).measurable,
      hd j y,hdd j y,hc j y⟩

#print axioms boundary_tendsto_filter
#print axioms primitive_moving_filter
#print axioms local_tests_cumulative_filter
#print axioms moving_test_primitive_filter
#print axioms moving_cell_test_filter
#print axioms barycenter_tendsto_filter
#print axioms signed_cell_tendsto_filter
#print axioms kernel_uniform_near
#print axioms cell_test_integrable
#print axioms cell_kernel_perturbation
#print axioms kernel_slice_continuous
#print axioms joint_signed_cell_tendsto
#print axioms cell_output_continuous
#print axioms band_local_dom
#print axioms output_response_continuous
#print axioms output_response_aestronglyMeasurable
#print axioms band_joint_cell_continuous
#print axioms band_joint_full_response
#print axioms output_thermal_continuous_kernel

end Wariorge.JointResponseContinuity


/-! F04-C R02. Concrete weak-star domain, density reconstruction,
bounded-interval tests, continuous response self-map, and fixed point.
Classical L1 dual representation and Schauder--Tychonoff are explicit
theorem parameters, not new Lean axioms. The forward L1 pairing is built
directly. Compactness is actual Mathlib Banach--Alaoglu plus Tychonoff.
The integral continuity argument uses compact-uniform convergence, not
an invalid dominated convergence theorem for arbitrary nets. -/
namespace Wariorge.WeakStarFixedPoint
noncomputable section
open Filter Wariorge.CellResponse Wariorge.Quantile
  Wariorge.QuantilePopulation Wariorge.ContinuityThermalOutput
  Wariorge.InfiniteCellAssembly Wariorge.UniformGlobalResponse
  Wariorge.ResponseContinuityAssembly Wariorge.JointResponseContinuity
open scoped Interval BigOperators Topology ENNReal

noncomputable def μh : Measure ℝ := (volume : Measure ℝ).restrict (Ici 0)
abbrev Predual := Lp ℝ 1 μh
abbrev WD := WeakDual ℝ Predual

def unitSet : Set WD :=
  WeakDual.toNormedDual ⁻¹' Metric.closedBall (0 : NormedSpace.Dual ℝ Predual) 1

theorem unit_mem (v : WD) :
    v ∈ unitSet ↔ ‖WeakDual.toNormedDual v‖ ≤ 1 := by
  simp [unitSet, Metric.mem_closedBall, dist_zero_right]

theorem unit_compact : IsCompact unitSet :=
  WeakDual.isCompact_closedBall ℝ (0 : NormedSpace.Dual ℝ Predual) 1

theorem unit_convex : Convex ℝ unitSet := by
  intro x hx y hy a b ha hb hab
  apply (unit_mem _).2
  have hx' := (unit_mem x).1 hx
  have hy' := (unit_mem y).1 hy
  rw [map_add,map_smul,map_smul]
  calc
    _ ≤ ‖a • WeakDual.toNormedDual x‖ + ‖b • WeakDual.toNormedDual y‖ := norm_add_le _ _
    _ ≤ a*‖WeakDual.toNormedDual x‖ + b*‖WeakDual.toNormedDual y‖ := by
      have h1 : ‖a • WeakDual.toNormedDual x‖ ≤ ‖a‖ * ‖WeakDual.toNormedDual x‖ :=
        norm_smul_le a (WeakDual.toNormedDual x)
      have h2 : ‖b • WeakDual.toNormedDual y‖ ≤ ‖b‖ * ‖WeakDual.toNormedDual y‖ :=
        norm_smul_le b (WeakDual.toNormedDual y)
      rw [Real.norm_eq_abs,abs_of_nonneg ha] at h1
      rw [Real.norm_eq_abs,abs_of_nonneg hb] at h2
      exact add_le_add h1 h2
    _ ≤ a*1+b*1 := add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
    _ = 1 := by linarith

def domainSet (ι : Type*) : Set (ι → WD) := {v | ∀ i, v i ∈ unitSet}
abbrev Domain (ι : Type*) := ↥(domainSet ι)

theorem domain_compact (ι : Type*) : IsCompact (domainSet ι) :=
  isCompact_pi_infinite (fun _ : ι => unit_compact)

theorem domain_convex (ι : Type*) : Convex ℝ (domainSet ι) := by
  intro x hx y hy a b ha hb hab i
  exact unit_convex (hx i) (hy i) ha hb hab

theorem domain_nonempty (ι : Type*) : (domainSet ι).Nonempty := by
  refine ⟨0,?_⟩
  intro i
  simp [unitSet]

theorem row_eval_continuous {ι : Type*} (i : ι) (g : Predual) :
    Continuous (fun v : Domain ι => v.val i g) :=
  (WeakDual.eval_continuous g).comp ((continuous_apply i).comp continuous_subtype_val)

-- Standard real L1 dual representation on the sigma-finite half-line.
-- The theorem parameter requires measurable representatives with the
-- precise pairing, not merely a bijection of underlying sets.
def L1Representation : Prop :=
  ∀ v : ↥unitSet, ∃ r : ℝ → ℝ, Measurable r ∧
    (∀ᵐ x ∂μh, |r x| ≤ 1) ∧ ∀ g : Predual, v.val g = ∫ x, r x*g x ∂μh

noncomputable def decode (h : L1Representation) (v : ↥unitSet) : ℝ → ℝ :=
  Classical.choose (h v)

theorem decode_spec (h : L1Representation) (v : ↥unitSet) :
    Measurable (decode h v) ∧ (∀ᵐ x ∂μh, |decode h v x| ≤ 1) ∧
      ∀ g : Predual, v.val g = ∫ x, decode h v x*g x ∂μh :=
  Classical.choose_spec (h v)

theorem bounded_mul_integrable (μ : Measure ℝ) (r g : ℝ → ℝ)
    (hr : AEStronglyMeasurable r μ) (hb : ∀ᵐ x ∂μ, |r x| ≤ 1)
    (hg : Integrable g μ) : Integrable (fun x => r x*g x) μ := by
  apply hg.norm.mono' (hr.mul hg.aestronglyMeasurable)
  filter_upwards [hb] with x hx
  change ‖r x*g x‖ ≤ ‖g x‖
  rw [Real.norm_eq_abs,abs_mul,Real.norm_eq_abs]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hx (abs_nonneg (g x))

theorem pairing_bound (r : ℝ → ℝ) (hr : Measurable r)
    (hb : ∀ᵐ x ∂μh, |r x| ≤ 1) (g : Predual) :
    ‖∫ x, r x*g x ∂μh‖ ≤ ‖g‖ := by
  rw [L1.norm_eq_integral_norm]
  apply norm_integral_le_of_norm_le (f := fun x => r x*g x)
    (memLp_one_iff_integrable.mp (Lp.memLp g)).norm
  filter_upwards [hb] with x hx
  rw [Real.norm_eq_abs,abs_mul,Real.norm_eq_abs]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hx (abs_nonneg (g x))

noncomputable def pairingLinear (r : ℝ → ℝ) (hr : Measurable r)
    (hb : ∀ᵐ x ∂μh, |r x| ≤ 1) : Predual →ₗ[ℝ] ℝ where
  toFun g := ∫ x, r x*g x ∂μh
  map_add' g k := by
    calc
      _ = ∫ x, (r x*g x)+(r x*k x) ∂μh := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add g k] with x hx
        change (g+k) x = g x+k x at hx
        rw [hx,mul_add]
      _ = _ := integral_add
        (bounded_mul_integrable μh r g hr.aestronglyMeasurable hb (memLp_one_iff_integrable.mp (Lp.memLp g)))
        (bounded_mul_integrable μh r k hr.aestronglyMeasurable hb (memLp_one_iff_integrable.mp (Lp.memLp k)))
  map_smul' a g := by
    change (∫ x, r x*(a • g) x ∂μh) = a*(∫ x, r x*g x ∂μh)
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul a g] with x hx
    change (a • g) x = a*g x at hx
    rw [hx]
    ring

noncomputable def encode (r : ℝ → ℝ) (hr : Measurable r)
    (hb : ∀ᵐ x ∂μh, |r x| ≤ 1) : WD :=
  NormedSpace.Dual.toWeakDual ((pairingLinear r hr hb).mkContinuous 1
    (fun g => by simpa only [one_mul] using pairing_bound r hr hb g))

theorem encode_eval (r : ℝ → ℝ) (hr : Measurable r)
    (hb : ∀ᵐ x ∂μh, |r x| ≤ 1) (g : Predual) :
    encode r hr hb g = ∫ x, r x*g x ∂μh := rfl

theorem encode_mem (r : ℝ → ℝ) (hr : Measurable r)
    (hb : ∀ᵐ x ∂μh, |r x| ≤ 1) : encode r hr hb ∈ unitSet := by
  apply (unit_mem _).2
  change ‖(pairingLinear r hr hb).mkContinuous 1
    (fun g => by simpa only [one_mul] using pairing_bound r hr hb g)‖ ≤ 1
  exact LinearMap.mkContinuous_norm_le _ (by norm_num) _

-- The actual normalized density is reconstructed from p0 and W.
structure BandInput (ι : Type*) where
  p0 : ι → ℝ → ℝ
  W : ι → ℝ → ℝ
  lower : ι → HalfLineDensity
  p0_meas : ∀ i, Measurable (p0 i)
  W_meas : ∀ i, Measurable (W i)
  p0_local : ∀ i R, 0 ≤ R → IntegrableOn (p0 i) (Icc 0 R) volume
  W_local : ∀ i R, 0 ≤ R → IntegrableOn (W i) (Icc 0 R) volume
  lower_meas : ∀ i, Measurable (lower i).p
  lower_margin : ∀ i, ∀ᵐ x ∂μh,
    0 < (lower i).p x ∧ (lower i).p x ≤ p0 i x-W i x ∧ 0 ≤ W i x
  g : ι → ℝ → ℝ
  g_integrable : ∀ i, IntegrableOn (g i) (Ici 0) volume
  g_bound : ∀ i, ∀ᵐ x ∂μh, 0 ≤ g i x ∧ ((lower i).p x)⁻¹ ≤ g i x
  g_budget : Summable (fun i => ∫ x in Ioi (0 : ℝ), g i x ∂volume)

variable {ι : Type*} (B : BandInput ι) (hrep : L1Representation)

noncomputable def normalized (v : Domain ι) (i : ι) : ℝ → ℝ :=
  decode hrep ⟨v.val i,v.property i⟩

noncomputable def provisional (v : Domain ι) (i : ι) (x : ℝ) : ℝ :=
  B.p0 i x+B.W i x*normalized hrep v i x

theorem normalized_spec (v : Domain ι) (i : ι) :
    Measurable (normalized hrep v i) ∧ (∀ᵐ x ∂μh, |normalized hrep v i x| ≤ 1) ∧
      ∀ g : Predual, v.val i g = ∫ x, normalized hrep v i x*g x ∂μh :=
  decode_spec hrep ⟨v.val i,v.property i⟩

theorem provisional_bounds (v : Domain ι) (i : ι) :
    ∀ᵐ x ∂μh, 0 < (B.lower i).p x ∧
      (B.lower i).p x ≤ provisional B hrep v i x ∧
      provisional B hrep v i x ≤ B.p0 i x+B.W i x := by
  filter_upwards [B.lower_margin i,(normalized_spec hrep v i).2.1] with x hx hr
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hr).1 hx.2.2
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hr).2 hx.2.2
  change 0 < (B.lower i).p x ∧ (B.lower i).p x ≤
    B.p0 i x+B.W i x*normalized hrep v i x ∧
    B.p0 i x+B.W i x*normalized hrep v i x ≤ B.p0 i x+B.W i x
  exact ⟨hx.1,by linarith [hx.2.1],by linarith⟩

theorem local_measure_le (R : ℝ) : base 0 R ≤ μh :=
  Measure.restrict_mono (fun _ hx => hx.1) le_rfl

theorem provisional_local (v : Domain ι) (i : ι) (R : ℝ) (hR : 0 ≤ R) :
    IntegrableOn (provisional B hrep v i) (Icc 0 R) volume := by
  change IntegrableOn (fun x => B.p0 i x+B.W i x*normalized hrep v i x) (Icc 0 R) volume
  apply (B.p0_local i R hR).add
  have hi := bounded_mul_integrable (base 0 R) (normalized hrep v i) (B.W i)
    (normalized_spec hrep v i).1.aestronglyMeasurable
    (ae_mono (local_measure_le R) (normalized_spec hrep v i).2.1) (B.W_local i R hR)
  simpa only [mul_comm] using hi

noncomputable def halfDensity (v : Domain ι) (i : ι) : HalfLineDensity where
  p := provisional B hrep v i
  local_integrable := provisional_local B hrep v i
  local_positive := fun R _ => by
    filter_upwards [ae_mono (local_measure_le R) (provisional_bounds B hrep v i)] with x hx
    exact hx.1.trans_le hx.2.1
  unbounded := by
    intro y
    obtain ⟨R,hR,hy⟩ := (B.lower i).unbounded y
    refine ⟨R,hR,hy.trans ?_⟩
    rw [cumulative_eq_closed _ R hR,cumulative_eq_closed _ R hR]
    apply integral_mono_ae ((B.lower i).local_integrable R hR) (provisional_local B hrep v i R hR)
    filter_upwards [ae_mono (local_measure_le R) (provisional_bounds B hrep v i)] with x hx
    exact hx.2.1

theorem provisional_meas (v : Domain ι) (i : ι) : Measurable (provisional B hrep v i) :=
  (B.p0_meas i).add ((B.W_meas i).mul (normalized_spec hrep v i).1)

theorem provisional_reciprocal (v : Domain ι) (i : ι) :
    ∀ᵐ x ∂μh, 0 ≤ (provisional B hrep v i x)⁻¹ ∧
      (provisional B hrep v i x)⁻¹ ≤ B.g i x := by
  filter_upwards [provisional_bounds B hrep v i,B.g_bound i] with x hx hg
  exact ⟨inv_nonneg.mpr (hx.1.trans_le hx.2.1).le,
    (by simpa only [one_div] using one_div_le_one_div_of_le hx.1 hx.2.1 : 
      (provisional B hrep v i x)⁻¹ ≤ ((B.lower i).p x)⁻¹).trans hg.2⟩

noncomputable def actualBand : DensityBand ι (Domain ι) where
  p := halfDensity B hrep
  local_rec := fun v i R _ => by
    have hi := reciprocal_envelope_integrable (halfDensity B hrep v i) (B.g i)
      (provisional_meas B hrep v i) (B.g_integrable i) (provisional_reciprocal B hrep v i)
    exact hi.mono_set (fun _ hx => hx.1)
  ref := B.lower
  g := B.g
  q := fun i x => B.p0 i x+B.W i x
  measurable_p := provisional_meas B hrep
  reciprocal_integrable := B.g_integrable
  reciprocal_nonnegative := fun i => (B.g_bound i).mono fun _ hx => hx.1
  reciprocal_envelope := provisional_reciprocal B hrep
  upper_local := fun i R hR => (B.p0_local i R hR).add (B.W_local i R hR)
  upper_envelope := fun v i => (provisional_bounds B hrep v i).mono
    fun _ hx => ⟨(hx.1.trans_le hx.2.1).le,hx.2.2⟩
  budget_summable := B.g_budget

-- Test on [0,u]: multiply by W, insert the indicator, and use a
-- genuine L1 predual element. No continuity of representatives assumed.
theorem actual_band_tests : BandTestsContinuous (actualBand B hrep) := by
  intro i f hf u hu
  let k : ℝ → ℝ := (Icc (0 : ℝ) u).indicator (fun x => B.W i x*f x)
  have hk0 : Integrable k volume :=
    (integrable_indicator_iff measurableSet_Icc).2
      (local_mul_continuous (B.W i) f u (B.W_local i u hu) hf)
  have hk : Integrable k μh := hk0.restrict
  let g : Predual := hk.toL1 k
  have he (v : Domain ι) :
      cumulative (fun x => ((actualBand B hrep).p v i).p x*f x) u =
        (∫ x in Icc 0 u, B.p0 i x*f x ∂volume)+v.val i g := by
    rw [cumulative_eq_closed _ u hu,(normalized_spec hrep v i).2.2 g]
    have hg : (∫ x, normalized hrep v i x*g x ∂μh) =
        ∫ x in Icc 0 u, normalized hrep v i x*(B.W i x*f x) ∂volume := by
      calc
        _ = ∫ x, normalized hrep v i x*k x ∂μh := by
          apply integral_congr_ae
          filter_upwards [hk.coeFn_toL1] with x hx
          change g x = k x at hx
          rw [hx]
        _ = ∫ x, (Icc (0 : ℝ) u).indicator (fun x => normalized hrep v i x*(B.W i x*f x)) x ∂μh := by
          apply integral_congr_ae
          filter_upwards [] with x
          by_cases hx : x ∈ Icc (0 : ℝ) u <;> simp [k,hx]
        _ = _ := by
          rw [integral_indicator measurableSet_Icc]
          unfold μh
          rw [Measure.restrict_restrict measurableSet_Icc,inter_eq_left.mpr (fun _ hx => hx.1)]
    rw [hg,← integral_add
      (local_mul_continuous (B.p0 i) f u (B.p0_local i u hu) hf)
      (bounded_mul_integrable (base 0 u) (normalized hrep v i) (fun x => B.W i x*f x)
        (normalized_spec hrep v i).1.aestronglyMeasurable
        (ae_mono (local_measure_le u) (normalized_spec hrep v i).2.1)
        (local_mul_continuous (B.W i) f u (B.W_local i u hu) hf))]
    apply integral_congr_ae
    filter_upwards [] with x
    change (B.p0 i x+B.W i x*normalized hrep v i x)*f x =
      B.p0 i x*f x+normalized hrep v i x*(B.W i x*f x)
    ring
  simp_rw [he]
  exact continuous_const.add (row_eval_continuous i g)

-- Compact tail estimate for integrable predual tests on the output line.
theorem integrable_compact_tail (μ : Measure ℝ) (g : ℝ → ℝ)
    (hg : Integrable g μ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, (∫ x in (Icc (-(N : ℝ)) (N : ℝ))ᶜ, ‖g x‖ ∂μ) < ε := by
  let S : ℕ → Set ℝ := fun n => (Icc (-(n : ℝ)) (n : ℝ))ᶜ
  have hmono : Antitone S := by
    intro n m hnm x hx
    change x ∉ Icc (-(m : ℝ)) (m : ℝ) at hx
    change x ∉ Icc (-(n : ℝ)) (n : ℝ)
    intro h
    apply hx
    have hnm' : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    exact ⟨by linarith [h.1],h.2.trans hnm'⟩
  have hempty : (⋂ n, S n) = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨n,hn⟩ := exists_nat_gt |x|
    have hmem := Set.mem_iInter.mp hx n
    change x ∉ Icc (-(n : ℝ)) (n : ℝ) at hmem
    apply hmem
    exact ⟨by linarith [(abs_lt.mp hn).1],by linarith [(abs_lt.mp hn).2]⟩
  have ht := hmono.tendsto_setIntegral (f := fun x => ‖g x‖) (μ := μ)
    (fun n => measurableSet_Icc.compl) hg.norm.integrableOn
  rw [hempty,setIntegral_empty] at ht
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ht ε hε)
  refine ⟨N,?_⟩
  have hh := hN N le_rfl
  rw [Real.dist_eq,sub_zero] at hh
  exact (le_abs_self _).trans_lt hh

-- Bounded jointly continuous functions can be tested against arbitrary
-- L1 functions, continuously in the parameter, without countability of
-- the parameter neighbourhood filter.
theorem continuous_bounded_pairing {X : Type*} [TopologicalSpace X]
    (μ : Measure ℝ) (r : X → ℝ → ℝ)
    (hr : Continuous (fun z : X × ℝ => r z.1 z.2))
    (hb : ∀ v y, |r v y| ≤ 1) (g : ℝ → ℝ) (hg : Integrable g μ) :
    Continuous (fun v => ∫ y, r v y*g y ∂μ) := by
  have hm (v : X) : Continuous (r v) := kernel_slice_continuous r hr v
  have hi (v : X) : Integrable (fun y => r v y*g y) μ :=
    bounded_mul_integrable μ (r v) g (hm v).measurable.aestronglyMeasurable
      (Eventually.of_forall (hb v)) hg
  rw [continuous_iff_continuousAt]
  intro v
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := integrable_compact_tail μ g hg (ε/4) (by linarith)
  let K : Set ℝ := Icc (-(N : ℝ)) (N : ℝ)
  let M := ∫ y in K, ‖g y‖ ∂μ
  have hM : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
  let δ := ε/(2*(M+1))
  have hden : 0 < 2*(M+1) := by linarith
  have hδ : 0 < δ := div_pos hε hden
  have hδM : δ*M ≤ ε/2 := by
    have he : δ*(2*(M+1)) = ε := div_mul_cancel₀ _ (ne_of_gt hden)
    nlinarith only [he,hδ.le]
  have hnear : ∀ᶠ w in 𝓝 v, ∀ y ∈ K, |r w y-r v y| < δ := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro y _
    have hc : Continuous (fun z : X × ℝ => |r z.1 z.2-r v z.2|) :=
      (hr.sub (hr.comp (continuous_const.prodMk continuous_snd))).abs
    filter_upwards [Metric.tendsto_nhds.mp (hc.continuousAt (x := (v,y))).tendsto δ hδ] with z hz
    simpa only [Real.dist_eq,sub_self,abs_zero,sub_zero,abs_abs] using hz
  filter_upwards [hnear] with w hw
  rw [Real.dist_eq,← integral_sub (hi w) (hi v)]
  let d : ℝ → ℝ := fun y => r w y*g y-r v y*g y
  have hd : Integrable d μ := (hi w).sub (hi v)
  have hsmall : |∫ y in K, d y ∂μ| ≤ δ*M := by
    have hle := norm_integral_le_of_norm_le (f := d) (hg.norm.integrableOn.const_mul δ) (by
      filter_upwards [ae_restrict_mem (show MeasurableSet K from measurableSet_Icc)] with y hy
      change ‖r w y*g y-r v y*g y‖ ≤ δ*‖g y‖
      rw [← sub_mul,Real.norm_eq_abs,abs_mul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hw y hy).le (abs_nonneg _))
    rw [integral_const_mul,Real.norm_eq_abs] at hle
    exact hle
  have hlarge : |∫ y in Kᶜ, d y ∂μ| ≤ 2*(∫ y in Kᶜ, ‖g y‖ ∂μ) := by
    have hle := norm_integral_le_of_norm_le (μ := μ.restrict Kᶜ) (f := d) (hg.norm.integrableOn.const_mul 2) (by
      filter_upwards [] with y
      change ‖r w y*g y-r v y*g y‖ ≤ 2*‖g y‖
      rw [← sub_mul,Real.norm_eq_abs,abs_mul,Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      calc
        _ ≤ |r w y|+|r v y| := by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (r w y) (-r v y)
        _ ≤ 2 := by linarith [hb w y,hb v y])
    rw [integral_const_mul,Real.norm_eq_abs] at hle
    exact hle
  change |∫ y, d y ∂μ| < ε
  rw [← integral_add_compl (show MeasurableSet K from measurableSet_Icc) hd]
  exact (abs_add_le _ _).trans_lt (by linarith only [hsmall,hlarge,hδM,hN])

variable [DecidableEq ι]

-- Actual self-map: take the normalized full response in each output row.
noncomputable def normalizedOutput (f : (ι × ℝ) → ι → ℝ → ℝ)
    (v : Domain ι) (i : ι) (y : ℝ) : ℝ :=
  fullResponse (actualBand B hrep) f v (i,y)

theorem normalized_output_continuous (f d dd : (ι × ℝ) → ι → ℝ → ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ j i, Continuous (fun z : ℝ × ℝ => f (j,z.1) i z.2))
    (hd : ∀ y i x, HasDerivAt (f y i) (d y i x) x)
    (hdd : ∀ y i x, HasDerivAt (d y i) (dd y i x) x)
    (hc : ∀ y i x, |dd y i x| ≤ C) (j : ι) :
    Continuous (fun z : Domain ι × ℝ => normalizedOutput B hrep f z.1 j z.2) :=
  band_joint_full_response (actualBand B hrep) (actual_band_tests B hrep)
    (fun y i x => f (j,y) i x) (fun y i x => d (j,y) i x)
    (fun y i x => dd (j,y) i x) C hC (hf j)
    (fun y => hd (j,y)) (fun y => hdd (j,y)) (fun y => hc (j,y))

theorem normalized_output_bound (f d dd : (ι × ℝ) → ι → ℝ → ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (hbudget : (C/8)*(∑' i, budget (actualBand B hrep) i) ≤ 1)
    (hf : ∀ j i, Continuous (fun z : ℝ × ℝ => f (j,z.1) i z.2))
    (hd : ∀ y i x, HasDerivAt (f y i) (d y i x) x)
    (hdd : ∀ y i x, HasDerivAt (d y i) (dd y i x) x)
    (hc : ∀ y i x, |dd y i x| ≤ C) (v : Domain ι) (j : ι) (y : ℝ) :
    |normalizedOutput B hrep f v j y| ≤ 1 := by
  apply le_trans _ hbudget
  exact full_response_bound (actualBand B hrep) f d dd C hC
    (fun z i => (kernel_slice_continuous (fun y x => f (z.1,y) i x) (hf z.1 i) z.2).measurable)
    hd hdd hc v (j,y)

noncomputable def responseMap (r : Domain ι → ι → ℝ → ℝ)
    (hr : ∀ i, Continuous (fun z : Domain ι × ℝ => r z.1 i z.2))
    (hb : ∀ v i y, |r v i y| ≤ 1) (v : Domain ι) : Domain ι :=
  ⟨fun i => encode (r v i) (by
    exact ( (hr i).comp (continuous_const.prodMk continuous_id)).measurable)
    (Eventually.of_forall (hb v i)),fun i => encode_mem _ _ _⟩

theorem response_map_continuous (r : Domain ι → ι → ℝ → ℝ)
    (hr : ∀ i, Continuous (fun z : Domain ι × ℝ => r z.1 i z.2))
    (hb : ∀ v i y, |r v i y| ≤ 1) :
    Continuous (responseMap r hr hb) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply WeakDual.continuous_of_continuous_eval
  intro g
  change Continuous (fun v : Domain ι => (responseMap r hr hb v).val i g)
  simp only [responseMap,encode_eval]
  exact continuous_bounded_pairing μh (fun v y => r v i y) (hr i)
    (fun v => hb v i) g (memLp_one_iff_integrable.mp (Lp.memLp g))

-- Classical Schauder--Tychonoff in the concrete ambient product of
-- weak duals. This is an explicit parameter, not an added axiom.
def SchauderProduct (ι : Type*) : Prop :=
  ∀ K : Set (ι → WD), IsCompact K → Convex ℝ K → K.Nonempty →
    ∀ T : K → K, Continuous T → ∃ v, T v = v

theorem response_fixed_point (hST : SchauderProduct ι)
    (r : Domain ι → ι → ℝ → ℝ)
    (hr : ∀ i, Continuous (fun z : Domain ι × ℝ => r z.1 i z.2))
    (hb : ∀ v i y, |r v i y| ≤ 1) :
    ∃ v : Domain ι, responseMap r hr hb v = v ∧
      ∀ (i : ι) (g : Predual), v.val i g = ∫ y, r v i y*g y ∂μh := by
  obtain ⟨v,hv⟩ := hST (domainSet ι) (domain_compact ι) (domain_convex ι)
    (domain_nonempty ι) (responseMap r hr hb) (response_map_continuous r hr hb)
  refine ⟨v,hv,?_⟩
  intro i g
  have he := congrArg (fun w : Domain ι => w.val i g) hv
  exact he.symm

theorem actual_response_fixed_point (hST : SchauderProduct ι)
    (f d dd : (ι × ℝ) → ι → ℝ → ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (hbudget : (C/8)*(∑' i, budget (actualBand B hrep) i) ≤ 1)
    (hf : ∀ j i, Continuous (fun z : ℝ × ℝ => f (j,z.1) i z.2))
    (hd : ∀ y i x, HasDerivAt (f y i) (d y i x) x)
    (hdd : ∀ y i x, HasDerivAt (d y i) (dd y i x) x)
    (hc : ∀ y i x, |dd y i x| ≤ C) :
    ∃ v : Domain ι, ∀ (i : ι) (g : Predual),
      (∫ y, normalized hrep v i y*g y ∂μh) =
        ∫ y, normalizedOutput B hrep f v i y*g y ∂μh := by
  obtain ⟨v,_,hv⟩ := response_fixed_point hST (normalizedOutput B hrep f)
    (normalized_output_continuous B hrep f d dd C hC hf hd hdd hc)
    (normalized_output_bound B hrep f d dd C hC hbudget hf hd hdd hc)
  refine ⟨v,?_⟩
  intro i g
  exact ((normalized_spec hrep v i).2.2 g).symm.trans (hv i g)

#print axioms unit_mem
#print axioms unit_compact
#print axioms unit_convex
#print axioms domain_compact
#print axioms domain_convex
#print axioms domain_nonempty
#print axioms row_eval_continuous
#print axioms decode_spec
#print axioms bounded_mul_integrable
#print axioms pairing_bound
#print axioms encode_eval
#print axioms encode_mem
#print axioms normalized_spec
#print axioms provisional_bounds
#print axioms local_measure_le
#print axioms provisional_local
#print axioms provisional_meas
#print axioms provisional_reciprocal
#print axioms actual_band_tests
#print axioms integrable_compact_tail
#print axioms continuous_bounded_pairing
#print axioms normalized_output_continuous
#print axioms normalized_output_bound
#print axioms response_map_continuous
#print axioms response_fixed_point
#print axioms actual_response_fixed_point

end
end Wariorge.WeakStarFixedPoint

/-! Mac M. (1), M02 R02, 2026-12-02 JST. R01 compiler repairs only.
The preceding source is the exact inherited F04C R02 source. No inherited
proofs are edited. Only the new MacM.ST.M02 targets are claimed for this
submission. The L1 representation theorem remains an explicit standard
external dependency; no population, moving-cell, tail, or continuity
conclusion is assumed. Closed interval machinery is related to the
manuscript's half-open cells by null endpoints.
-/
namespace MacM.ST.M02
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal
open Wariorge.CellMeasure Wariorge.CellResponse Wariorge.ReciprocalWidth
  Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.InfiniteCellAssembly
  Wariorge.UniformGlobalResponse Wariorge.ContinuityThermalOutput
  Wariorge.WeakStarFixedPoint

structure DensityInputs (J : Type*) where
  p0 : J → ℝ → ℝ
  W : J → ℝ → ℝ
  p0_meas : ∀ j, Measurable (p0 j)
  W_meas : ∀ j, Measurable (W j)
  p0_local : ∀ j R, 0 ≤ R → IntegrableOn (p0 j) (Icc 0 R) volume
  W_local : ∀ j R, 0 ≤ R → IntegrableOn (W j) (Icc 0 R) volume
  W_pos : ∀ j, ∀ᵐ x ∂μh, 0 < W j x
  lower_local : ∀ j R, 0 < R → ∃ m : ℝ, 0 < m ∧
    ∀ᵐ x ∂(base 0 R), m ≤ p0 j x-W j x
  reciprocal_integrable : ∀ j,
    IntegrableOn (fun x => (p0 j x-W j x)⁻¹) (Ici 0) volume
  reciprocal_summable :
    Summable (fun j => ∫ x in Ioi (0 : ℝ), (p0 j x-W j x)⁻¹ ∂volume)

def d {J : Type*} (P : DensityInputs J) (j : J) (x : ℝ) : ℝ :=
  P.p0 j x-P.W j x

def rowCost {J : Type*} (P : DensityInputs J) (j : J) : ℝ :=
  ∫ x in Ici (0 : ℝ), (d P j x)⁻¹ ∂volume

def totalCost {J : Type*} (P : DensityInputs J) : ℝ :=
  ∑' j, rowCost P j

-- Countable union of the null exceptions on bounded intervals.
theorem ae_on_halfline_of_intervals {q : ℝ → Prop}
    (h : ∀ n : ℕ, ∀ᵐ x ∂(base 0 (n : ℝ)), q x) :
    ∀ᵐ x ∂μh, q x := by
  have hh (n : ℕ) : ∀ᵐ x ∂(volume : Measure ℝ),
      x ∈ Icc (0 : ℝ) (n : ℝ) → q x :=
    (ae_restrict_iff' measurableSet_Icc).mp (h n)
  unfold μh
  apply (ae_restrict_iff' measurableSet_Ici).mpr
  filter_upwards [ae_all_iff.2 hh] with x hx
  intro hx0
  obtain ⟨n,hn⟩ := exists_nat_gt x
  exact hx n ⟨hx0,hn.le⟩

theorem lower_positive {J : Type*} (P : DensityInputs J) (j : J) :
    ∀ᵐ x ∂μh, 0 < d P j x := by
  apply ae_on_halfline_of_intervals
  intro n
  obtain ⟨m,hm,hl⟩ := P.lower_local j ((n : ℝ)+1) (by positivity)
  have hle : base 0 (n : ℝ) ≤ base 0 ((n : ℝ)+1) := by
    apply Measure.restrict_mono _ le_rfl
    intro x hx
    exact ⟨hx.1,by linarith [hx.2]⟩
  filter_upwards [ae_mono hle hl] with x hx
  exact hm.trans_le hx

theorem rowCost_nonneg {J : Type*} (P : DensityInputs J) (j : J) :
    0 ≤ rowCost P j := by
  unfold rowCost
  apply integral_nonneg_of_ae
  filter_upwards [lower_positive P j] with x hx
  exact inv_nonneg.mpr hx.le

theorem rowCost_summable {J : Type*} (P : DensityInputs J) :
    Summable (rowCost P) := by
  have he : rowCost P = (fun j => ∫ x in Ioi (0 : ℝ), (P.p0 j x-P.W j x)⁻¹ ∂volume) := by
    funext j
    unfold rowCost d
    exact integral_Ici_eq_integral_Ioi
  rw [he]
  exact P.reciprocal_summable

-- The actual Cauchy-Schwarz estimate; in particular no infinite mass
-- hypothesis is hidden in DensityInputs.
theorem population_cost_bound (p : ℝ → ℝ)
    (hp : ∀ R : ℝ, 0 ≤ R → IntegrableOn p (Icc 0 R) volume)
    (hpos : ∀ᵐ x ∂μh, 0 < p x)
    (hi : IntegrableOn (fun x => (p x)⁻¹) (Ici 0) volume)
    (R : ℝ) (hR : 0 ≤ R) :
    R^2 ≤ cumulative p R * (∫ x in Ici (0 : ℝ), (p x)⁻¹ ∂volume) := by
  have hr : IntegrableOn (fun x => (p x)⁻¹) (Icc 0 R) volume :=
    hi.mono_set (fun _ hx => hx.1)
  have hposR : ∀ᵐ x ∂(base 0 R), 0 < p x :=
    ae_mono (local_measure_le R) hpos
  letI : IsFiniteMeasure (base 0 R) := by
    unfold base
    infer_instance
  have hc := reciprocal_cauchy_schwarz (base 0 R) p hposR (hp R hR) hr
  have hmass : (base 0 R).real univ = R := by
    change ((volume : Measure ℝ).restrict (Icc 0 R)).real univ = R
    rw [volume_cell_width 0 R hR,sub_zero]
  rw [hmass] at hc
  change R^2 ≤ (∫ x in Icc 0 R, p x ∂volume) *
    (∫ x in Icc 0 R, (p x)⁻¹ ∂volume) at hc
  rw [← cumulative_eq_closed p R hR] at hc
  have hN : 0 ≤ cumulative p R := by
    rw [cumulative_eq_closed p R hR]
    exact integral_nonneg_of_ae (hposR.mono (fun _ hx => hx.le))
  have hI := integral_subset_nonneg (fun x => (p x)⁻¹)
    (Icc 0 R) (Ici 0) measurableSet_Icc measurableSet_Ici
    (fun _ hx => hx.1) hi (hpos.mono (fun _ hx => inv_nonneg.mpr hx.le))
  exact hc.trans (mul_le_mul_of_nonneg_left hI hN)

theorem unbounded_from_reciprocal (p : ℝ → ℝ)
    (hp : ∀ R : ℝ, 0 ≤ R → IntegrableOn p (Icc 0 R) volume)
    (hpos : ∀ᵐ x ∂μh, 0 < p x)
    (hi : IntegrableOn (fun x => (p x)⁻¹) (Ici 0) volume) :
    ∀ y : ℝ, ∃ R : ℝ, 0 ≤ R ∧ y ≤ cumulative p R := by
  intro y
  let M : ℝ := ∫ x in Ici (0 : ℝ), (p x)⁻¹ ∂volume
  have hM : 0 ≤ M := by
    apply integral_nonneg_of_ae
    filter_upwards [hpos] with x hx
    exact inv_nonneg.mpr hx.le
  let R := max 0 y * M + 1
  have hR1 : 1 ≤ R := by
    dsimp [R]
    linarith [mul_nonneg (le_max_left 0 y) hM]
  have hR : 0 ≤ R := by linarith
  have hc : R^2 ≤ cumulative p R * M :=
    population_cost_bound p hp hpos hi R hR
  refine ⟨R,hR,?_⟩
  by_contra hb
  have hn : cumulative p R ≤ y := (lt_of_not_ge hb).le
  have hnM := mul_le_mul_of_nonneg_right hn hM
  have hyM := mul_le_mul_of_nonneg_right (le_max_right 0 y) hM
  have hsq : R ≤ R^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hR1) hR]
  have hdef : R = max 0 y * M + 1 := rfl
  linarith only [hc,hnM,hyM,hsq,hdef]

def lowerDensity {J : Type*} (P : DensityInputs J) (j : J) : HalfLineDensity where
  p := d P j
  local_integrable := fun R hR => (P.p0_local j R hR).sub (P.W_local j R hR)
  local_positive := fun R _ => ae_mono (local_measure_le R) (lower_positive P j)
  unbounded := unbounded_from_reciprocal (d P j)
    (fun R hR => (P.p0_local j R hR).sub (P.W_local j R hR))
    (lower_positive P j) (P.reciprocal_integrable j)

-- Instantiate the inherited machinery using exactly d and 1/d.
def toBandInput {J : Type*} (P : DensityInputs J) : BandInput J where
  p0 := P.p0
  W := P.W
  lower := lowerDensity P
  p0_meas := P.p0_meas
  W_meas := P.W_meas
  p0_local := P.p0_local
  W_local := P.W_local
  lower_meas := fun j => (P.p0_meas j).sub (P.W_meas j)
  lower_margin := fun j => by
    filter_upwards [lower_positive P j,P.W_pos j] with x hx hw
    exact ⟨hx,le_rfl,hw.le⟩
  g := fun j x => (d P j x)⁻¹
  g_integrable := P.reciprocal_integrable
  g_bound := fun j => by
    filter_upwards [lower_positive P j] with x hx
    exact ⟨inv_nonneg.mpr hx.le,le_rfl⟩
  g_budget := P.reciprocal_summable

def actualDensityBand {J : Type*} (P : DensityInputs J) (hrep : L1Representation) :
    DensityBand J (Domain J) :=
  actualBand (toBandInput P) hrep

theorem exact_budget {J : Type*} (P : DensityInputs J) (hrep : L1Representation) :
    (∑' j, budget (actualDensityBand P hrep) j) = totalCost P := by
  unfold totalCost
  apply tsum_congr
  intro j
  change (∫ x in Ioi (0 : ℝ), (d P j x)⁻¹ ∂volume) =
    ∫ x in Ici (0 : ℝ), (d P j x)⁻¹ ∂volume
  exact integral_Ici_eq_integral_Ioi.symm

theorem actual_population_cost {J : Type*} (P : DensityInputs J)
    (hrep : L1Representation) (f : Domain J) (j : J) (R : ℝ) (hR : 0 ≤ R) :
    R^2 ≤ cumulative ((actualDensityBand P hrep).p f j).p R * totalCost P := by
  classical
  let A := actualDensityBand P hrep
  have hd := population_cost_bound (d P j) (lowerDensity P j).local_integrable
    (lower_positive P j) (P.reciprocal_integrable j) R hR
  have hn : cumulative (d P j) R ≤ cumulative (A.p f j).p R := by
    rw [cumulative_eq_closed _ R hR,cumulative_eq_closed _ R hR]
    apply integral_mono_ae ((lowerDensity P j).local_integrable R hR)
      ((A.p f j).local_integrable R hR)
    filter_upwards [ae_mono (local_measure_le R)
      (provisional_bounds (toBandInput P) hrep f j)] with x hx
    exact hx.2.1
  have hp0 : 0 ≤ cumulative (A.p f j).p R := by
    rw [cumulative_eq_closed _ R hR]
    exact integral_nonneg_of_ae (((A.p f j).local_positive R hR).mono
      (fun _ hx => hx.le))
  have hb : rowCost P j ≤ totalCost P := by
    simpa [totalCost] using
      (rowCost_summable P).sum_le_tsum {j} (fun k _ => rowCost_nonneg P k)
  exact hd.trans ((mul_le_mul_of_nonneg_right hn (rowCost_nonneg P j)).trans
    (mul_le_mul_of_nonneg_left hb hp0))

-- The manuscript uses Ico, not the closed intervals of the old library.
def cell (p : HalfLineDensity) (n : ℕ) : Set ℝ :=
  Ico (boundary p n) (boundary p (n+1))

def center (p : HalfLineDensity) (n : ℕ) : ℝ :=
  ∫ x in cell p n, p.p x*x ∂volume

def directResponse (p : HalfLineDensity) (n : ℕ) (k : ℝ → ℝ) : ℝ :=
  k (center p n) - ∫ x in cell p n, p.p x*k x ∂volume

theorem cell_mass (p : HalfLineDensity) (n : ℕ) :
    (∫ x in cell p n, p.p x ∂volume) = 1 := by
  unfold cell
  rw [← integral_Icc_eq_integral_Ico]
  exact boundary_cell_mass p n

theorem cell_test_integrable (p : HalfLineDensity) (n : ℕ)
    (k : ℝ → ℝ) (hk : Continuous k) :
    IntegrableOn (fun x => p.p x*k x) (cell p n) volume := by
  apply (local_mul_continuous p.p k (boundary p (n+1))
    (p.local_integrable _ (boundary_spec p (n+1)).1) hk).mono_set
  intro x hx
  exact ⟨(boundary_spec p n).1.trans hx.1,hx.2.le⟩

theorem center_eq_barycenter (p : HalfLineDensity) (hrec : ReciprocalLocal p)
    (n : ℕ) : center p n = barycenter p hrec n := by
  rw [barycenter_eq_integral,center,cell,integral_Icc_eq_integral_Ico]

theorem center_in_cell (p : HalfLineDensity) (hrec : ReciprocalLocal p)
    (n : ℕ) : center p n ∈ cell p n := by
  rw [center_eq_barycenter p hrec n]
  have h := barycenter_interlacing p hrec n
  exact ⟨h.1.le,h.2⟩

theorem response_formula {J X : Type*} (A : DensityBand J X)
    (f : X) (j : J) (n : ℕ) (k : ℝ → ℝ) :
    response A f j n k = directResponse (A.p f j) n k := by
  let c := quantileCell (A.p f j) (A.local_rec f j) n
  have hcenter : mean c.measure = center (A.p f j) n :=
    (center_eq_barycenter (A.p f j) (A.local_rec f j) n).symm
  change signedIntegral (cellSigned c) k = _
  rw [signed_integral_eq_defect,cellDefect,hcenter,density_integral c k]
  change k (center (A.p f j) n) -
    (∫ x in Icc (boundary (A.p f j) n) (boundary (A.p f j) (n+1)),
      (A.p f j).p x*k x ∂volume) = directResponse (A.p f j) n k
  rw [integral_Icc_eq_integral_Ico]
  rfl

-- Choice of almost-everywhere representative has no effect on a single
-- quantile, barycenter, or response; hence none on the defining series.
theorem density_rep_ae_eq (p0 W r s : ℝ → ℝ) (h : r =ᵐ[μh] s) :
    (fun x => p0 x+W x*r x) =ᵐ[μh] (fun x => p0 x+W x*s x) := by
  filter_upwards [h] with x hx
  rw [hx]

theorem cumulative_ae_eq (p q : ℝ → ℝ) (h : p =ᵐ[μh] q)
    (x : ℝ) (hx : 0 ≤ x) : cumulative p x = cumulative q x := by
  rw [cumulative_eq_closed p x hx,cumulative_eq_closed q x hx]
  exact integral_congr_ae (ae_mono (local_measure_le x) h)

theorem boundary_ae_eq (p q : HalfLineDensity) (h : p.p =ᵐ[μh] q.p)
    (n : ℕ) : boundary p n = boundary q n := by
  apply (cumulative_strictMonoOn q).injOn (boundary_spec p n).1
    (boundary_spec q n).1
  calc
    cumulative q.p (boundary p n) = cumulative p.p (boundary p n) :=
      (cumulative_ae_eq p.p q.p h _ (boundary_spec p n).1).symm
    _ = (n : ℝ) := (boundary_spec p n).2
    _ = cumulative q.p (boundary q n) := (boundary_spec q n).2.symm

theorem directResponse_ae_eq (p q : HalfLineDensity) (h : p.p =ᵐ[μh] q.p)
    (n : ℕ) (k : ℝ → ℝ) : directResponse p n k = directResponse q n k := by
  have hcell : cell p n = cell q n := by
    unfold cell
    rw [boundary_ae_eq p q h n,boundary_ae_eq p q h (n+1)]
  have hle : (volume : Measure ℝ).restrict (cell q n) ≤ μh := by
    apply Measure.restrict_mono _ le_rfl
    intro x hx
    exact (boundary_spec q n).1.trans hx.1
  have hpq := ae_mono hle h
  have hcenter : center p n = center q n := by
    unfold center
    rw [hcell]
    apply integral_congr_ae
    filter_upwards [hpq] with x hx
    rw [hx]
  unfold directResponse
  rw [hcell,hcenter]
  congr 1
  apply integral_congr_ae
  filter_upwards [hpq] with x hx
  rw [hx]

-- Faithfulness of the integral pairing: representatives of the same
-- weak dual element agree a.e. Test the difference on each compact
-- interval, then use the countable exhaustion. No uniqueness premise.
set_option maxHeartbeats 800000 in
theorem pairing_rep_unique (r s : ℝ → ℝ)
    (hr : Measurable r) (hs : Measurable s)
    (hbr : ∀ᵐ x ∂μh, |r x| ≤ 1) (hbs : ∀ᵐ x ∂μh, |s x| ≤ 1)
    (hpair : ∀ g : Predual,
      (∫ x, r x*g x ∂μh) = ∫ x, s x*g x ∂μh) :
    r =ᵐ[μh] s := by
  apply ae_on_halfline_of_intervals
  intro n
  let I : Set ℝ := Icc 0 (n : ℝ)
  let t : ℝ → ℝ := I.indicator (fun x => r x-s x)
  have hbd : ∀ᵐ x ∂(base 0 (n : ℝ)), r x-s x ∈ Icc (-2 : ℝ) 2 := by
    filter_upwards [ae_mono (local_measure_le (n : ℝ)) hbr,
      ae_mono (local_measure_le (n : ℝ)) hbs] with x hx hy
    obtain ⟨hl,hu⟩ := abs_le.mp hx
    obtain ⟨hl',hu'⟩ := abs_le.mp hy
    exact ⟨by linarith,by linarith⟩
  have hloc : IntegrableOn (fun x => r x-s x) I volume :=
    Integrable.of_mem_Icc (-2) 2 (hr.sub hs).aemeasurable hbd
  have ht0 : Integrable t (volume : Measure ℝ) :=
    (integrable_indicator_iff measurableSet_Icc).2 hloc
  have ht : Integrable t μh := ht0.restrict
  let g : Predual := ht.toL1 t
  have hrg : (∫ x, r x*g x ∂μh) = ∫ x, r x*t x ∂μh := by
    apply integral_congr_ae
    filter_upwards [ht.coeFn_toL1] with x hx
    change g x = t x at hx
    rw [hx]
  have hsg : (∫ x, s x*g x ∂μh) = ∫ x, s x*t x ∂μh := by
    apply integral_congr_ae
    filter_upwards [ht.coeFn_toL1] with x hx
    change g x = t x at hx
    rw [hx]
  have heq := hrg.symm.trans ((hpair g).trans hsg)
  have hrt := bounded_mul_integrable μh r t hr.aestronglyMeasurable hbr ht
  have hst := bounded_mul_integrable μh s t hs.aestronglyMeasurable hbs ht
  have hzero : (∫ x, (r x-s x)*t x ∂μh) = 0 := by
    simp_rw [sub_mul]
    rw [integral_sub hrt hst,heq,sub_self]
  have hsquare : (∫ x, I.indicator (fun x => (r x-s x)^2) x ∂μh) = 0 := by
    rw [← hzero]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ I <;> simp [t,hx,pow_two]
  have hμ : μh.restrict I = base 0 (n : ℝ) := by
    unfold μh I base
    rw [Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr (fun _ hx => hx.1)]
  rw [integral_indicator (show MeasurableSet I from measurableSet_Icc),hμ] at hsquare
  have hsbd : ∀ᵐ x ∂(base 0 (n : ℝ)), (r x-s x)^2 ∈ Icc (0 : ℝ) 4 := by
    filter_upwards [hbd] with x hx
    have hl : 0 ≤ (r x-s x)+2 := by linarith [hx.1]
    have hu : 0 ≤ 2-(r x-s x) := by linarith [hx.2]
    have hp := mul_nonneg hl hu
    exact ⟨sq_nonneg _,by nlinarith only [hp]⟩
  letI : IsFiniteMeasure (base 0 (n : ℝ)) := by
    unfold base
    infer_instance
  have hsi : Integrable (fun x => (r x-s x)^2) (base 0 (n : ℝ)) :=
    Integrable.of_mem_Icc 0 4 ((hr.sub hs).pow_const (2 : ℕ)).aemeasurable hsbd
  have hn : (0 : ℝ → ℝ) ≤ᵐ[base 0 (n : ℝ)] (fun x => (r x-s x)^2) :=
    Filter.Eventually.of_forall (fun x => sq_nonneg _)
  have h := (integral_eq_zero_iff_of_nonneg_ae hn hsi).mp hsquare
  filter_upwards [h] with x hx
  change (r x-s x)^2 = 0 at hx
  have hx' : (r x-s x)*(r x-s x) = 0 := by simpa only [pow_two] using hx
  rcases mul_eq_zero.mp hx' with hx'|hx' <;> exact sub_eq_zero.mp hx'

end
end MacM.ST.M02

/-! Mac M. (1), M03 R01, 2026-12-02 JST.
The inherited F04C R02 source above is unchanged. This is an independent
candidate on its DensityBand interface, so M02's pending compilation
cannot obscure errors in the new M03 proofs. M02 instantiation and
half-open response correspondence are required at final integration.
Kernel derivatives are needed only on (0,infinity); no joint continuity
or differentiability at 0 is imposed. Countability gives a common good
set of output coordinates for every input channel. No summability,
tail control or map continuity is an input. -/
namespace MacM.ST.M03
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal
open Wariorge.CellMeasure Wariorge.CellTaylor Wariorge.CellResponse
  Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.GlobalCellEstimates
  Wariorge.UniformGlobalResponse Wariorge.ResponseContinuityAssembly
  Wariorge.WeakStarFixedPoint

structure KernelInputs (J : Type*) where
  C : ℝ
  C_pos : 0 < C
  k : J → J → ℝ → ℝ → ℝ
  k1 : J → J → ℝ → ℝ → ℝ
  k2 : J → J → ℝ → ℝ → ℝ
  joint : ∀ i j, Measurable (fun z : ℝ × ℝ => k i j z.1 z.2)
  slice_good : ∀ i j, ∀ᵐ v ∂μh,
    (∀ u : ℝ, 0 < u → HasDerivAt (k i j v) (k1 i j v u) u) ∧
    (∀ u : ℝ, 0 < u → HasDerivAt (k1 i j v) (k2 i j v u) u) ∧
    (∀ u : ℝ, 0 < u → |k2 i j v u| ≤ C)

variable {J X : Type*}

def Good (K : KernelInputs J) (i : J) (v : ℝ) : Prop :=
  ∀ j,
    (∀ u : ℝ, 0 < u → HasDerivAt (K.k i j v) (K.k1 i j v u) u) ∧
    (∀ u : ℝ, 0 < u → HasDerivAt (K.k1 i j v) (K.k2 i j v u) u) ∧
    (∀ u : ℝ, 0 < u → |K.k2 i j v u| ≤ K.C)

theorem common_good [Countable J] (K : KernelInputs J) (i : J) :
    ∀ᵐ v ∂μh, Good K i v :=
  ae_all_iff.2 (K.slice_good i)

def term (A : DensityBand J X) (K : KernelInputs J) (f : X)
    (i : J) (v : ℝ) (a : J × ℕ) : ℝ :=
  response A f a.1 a.2 (K.k i a.1 v)

def Phi (A : DensityBand J X) (K : KernelInputs J) (f : X)
    (i : J) (v : ℝ) : ℝ :=
  ∑' a : J × ℕ, term A K f i v a

def epsilon (A : DensityBand J X) (K : KernelInputs J) : ℝ :=
  (K.C/8)*(∑' j, budget A j)

theorem kernel_slice_measurable (K : KernelInputs J) (i j : J) (v : ℝ) :
    Measurable (K.k i j v) :=
  (K.joint i j).comp (measurable_const.prodMk measurable_id)

-- A positive barycenter, null endpoint, and local Taylor theorem suffice.
-- This avoids the inherited requirement of differentiability on all R.
theorem positive_cell_taylor (A : DensityBand J X) (f : X) (j : J)
    (n : ℕ) (k k1 k2 : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hk : Measurable k)
    (h1 : ∀ u : ℝ, 0 < u → HasDerivAt k (k1 u) u)
    (h2 : ∀ u : ℝ, 0 < u → HasDerivAt k1 (k2 u) u)
    (hcurv : ∀ u : ℝ, 0 < u → |k2 u| ≤ C) :
    |response A f j n k| ≤ (C/8)*widths A f j n := by
  let c := quantileCell (A.p f j) (A.local_rec f j) n
  have hl : 0 ≤ c.l := (boundary_spec (A.p f j) n).1
  have hm : c.l < mean c.measure :=
    (barycenter_interlacing (A.p f j) (A.local_rec f j) n).1
  have hm0 : 0 < mean c.measure := lt_of_le_of_lt hl hm
  have hs := density_measure_support c
  have hrem : ∀ᵐ x ∂c.measure,
      |k x - (k (mean c.measure) + k1 (mean c.measure)*(x-mean c.measure))|
        ≤ C/2*(x-mean c.measure)^2 := by
    filter_upwards [hs,ae_ne_of_singleton_null c.measure 0 (density_no_atom c 0)] with x hx hne
    have hx0 : 0 < x := lt_of_le_of_ne (hl.trans hx.1) (Ne.symm hne)
    let l := min (mean c.measure) x
    let r := max (mean c.measure) x
    have hl0 : 0 < l := lt_min hm0 hx0
    have hm' : mean c.measure ∈ Icc l r := ⟨min_le_left _ _,le_max_left _ _⟩
    have hx' : x ∈ Icc l r := ⟨min_le_right _ _,le_max_right _ _⟩
    exact pointwise_taylor_bound k k1 k2 l r (mean c.measure) x C hm' hx'
      (fun u hu => h1 u (hl0.trans_le hu.1))
      (fun u hu => h2 u (hl0.trans_le hu.1))
      (fun u hu => hcurv u (hl0.trans_le hu.1))
  have h := (integrated_remainder c.measure c.l c.r hs k (k1 (mean c.measure))
    C hk.aestronglyMeasurable hrem).2
  change |signedIntegral (cellSigned c) k| ≤ _
  rw [signed_integral_eq_defect]
  calc
    _ ≤ C/2*(∫ x, (x-mean c.measure)^2 ∂c.measure) := h
    _ ≤ C/2*((c.r-c.l)^2/4) :=
      mul_le_mul_of_nonneg_left (variance_le_quarter c.measure c.l c.r hs)
        (div_nonneg hC (by norm_num))
    _ = (C/8)*widths A f j n := by
      change C/2*((c.r-c.l)^2/4) = (C/8)*(c.r-c.l)^2
      ring

theorem term_bound (A : DensityBand J X) (K : KernelInputs J)
    (f : X) (i : J) (v : ℝ) (h : Good K i v) (a : J × ℕ) :
    |term A K f i v a| ≤ (K.C/8)*widths A f a.1 a.2 :=
  positive_cell_taylor A f a.1 a.2 (K.k i a.1 v) (K.k1 i a.1 v)
    (K.k2 i a.1 v) K.C K.C_pos.le (kernel_slice_measurable K i a.1 v)
    (h a.1).1 (h a.1).2.1 (h a.1).2.2

theorem absolute_budget_at_good (A : DensityBand J X) (K : KernelInputs J)
    (f : X) (i : J) (v : ℝ) (h : Good K i v) :
    Summable (fun a => |term A K f i v a|) ∧
    (∑' a, |term A K f i v a|) ≤ epsilon A K := by
  obtain ⟨hs,hb⟩ := widths_global A f
  let a : J × ℕ → ℝ := term A K f i v
  let b : J × ℕ → ℝ := fun z => (K.C/8)*widths A f z.1 z.2
  have hbs : Summable b := hs.mul_left _
  have ht : ∀ z, |a z| ≤ b z := term_bound A K f i v h
  refine ⟨response_abs_summable a b hbs ht,?_⟩
  calc
    _ ≤ ∑' z, b z := response_total_bound a b hbs ht
    _ = (K.C/8)*(∑' z : J × ℕ, widths A f z.1 z.2) := by
      simp only [b,tsum_mul_left]
    _ ≤ epsilon A K := mul_le_mul_of_nonneg_left hb (div_nonneg K.C_pos.le (by norm_num))

theorem absolute_budget [Countable J] (A : DensityBand J X)
    (K : KernelInputs J) (i : J) :
    ∀ᵐ v ∂μh, ∀ f : X,
      Summable (fun a => |term A K f i v a|) ∧
      (∑' a, |term A K f i v a|) ≤ epsilon A K := by
  filter_upwards [common_good K i] with v hv
  intro f
  exact absolute_budget_at_good A K f i v hv

theorem Phi_bound [Countable J] (A : DensityBand J X)
    (K : KernelInputs J) (i : J) :
    ∀ᵐ v ∂μh, ∀ f : X, |Phi A K f i v| ≤ epsilon A K := by
  filter_upwards [absolute_budget A K i] with v hv
  intro f
  exact (signed_sum_abs_bound _ (hv f).1).trans (hv f).2

-- One finite retention set works for all f, all i, and a.e. v for each i.
-- The half-tolerance makes the strict essential-supremum assertion valid.
-- The premise of widths_uniform_finite is the reciprocal envelope, not
-- a pre-assumed response tail bound.
theorem uniform_absolute_tail [Countable J] [DecidableEq J] (A : DensityBand J X)
    (K : KernelInputs J) (η : ℝ) (hη : 0 < η) :
    ∃ S : Finset (J × ℕ), ∀ i : J, ∀ᵐ v ∂μh, ∀ f : X,
      Summable (fun a => if a ∈ S then 0 else |term A K f i v a|) ∧
      (∑' a, if a ∈ S then 0 else |term A K f i v a|) ≤ η/2 := by
  classical
  have hC : 0 < K.C/8 := div_pos K.C_pos (by norm_num)
  let δ := (η/2)/(K.C/8)
  have hδ : 0 < δ := div_pos (div_pos hη (by norm_num)) hC
  obtain ⟨I,N,hIN⟩ := widths_uniform_finite A δ hδ
  let S : Finset (J × ℕ) :=
    I.biUnion (fun j => (Finset.range (N j)).image (fun n => (j,n)))
  refine ⟨S,?_⟩
  intro i
  filter_upwards [common_good K i] with v hv
  intro f
  obtain ⟨hs,hb⟩ := hIN f
  let a : J × ℕ → ℝ := fun z => if z ∈ S then 0 else |term A K f i v z|
  let b : J × ℕ → ℝ := fun z =>
    if z.1 ∈ I ∧ z.2 < N z.1 then 0 else widths A f z.1 z.2
  have ha : ∀ z, 0 ≤ a z := by
    intro z
    by_cases h : z ∈ S <;> simp [a,h,abs_nonneg]
  have hle : ∀ z, a z ≤ (K.C/8)*b z := by
    intro z
    have he : z ∈ S ↔ z.1 ∈ I ∧ z.2 < N z.1 := retained_pairs_mem I N z
    by_cases h : z ∈ S
    · simp [a,b,h,he.mp h]
    · have h' : ¬(z.1 ∈ I ∧ z.2 < N z.1) := fun hz => h (he.mpr hz)
      simpa only [a,b,if_neg h,if_neg h'] using term_bound A K f i v hv z
  have hbs : Summable (fun z => (K.C/8)*b z) := hs.mul_left _
  have has := Summable.of_nonneg_of_le ha hle hbs
  refine ⟨has,?_⟩
  have ht := has.tsum_le_tsum hle hbs
  rw [tsum_mul_left] at ht
  change (∑' z, b z) < δ at hb
  have hm := mul_le_mul_of_nonneg_left hb.le hC.le
  have heq : (K.C/8)*δ = η/2 := by
    dsimp [δ]
    rw [mul_comm,div_mul_cancel₀ _ (ne_of_gt hC)]
  change (∑' z, a z) ≤ η/2
  exact ht.trans (hm.trans_eq heq)

theorem uniform_retained_error [Countable J] (A : DensityBand J X)
    (K : KernelInputs J) (η : ℝ) (hη : 0 < η) :
    ∃ S : Finset (J × ℕ), ∀ i : J, ∀ᵐ v ∂μh, ∀ f : X,
      |Phi A K f i v - ∑ a ∈ S, term A K f i v a| ≤ η/2 := by
  classical
  obtain ⟨S,hS⟩ := uniform_absolute_tail A K η hη
  refine ⟨S,?_⟩
  intro i
  filter_upwards [hS i,absolute_budget A K i] with v ht hb
  intro f
  exact (retained_sum_approx (term A K f i v) (hb f).1 S).trans (ht f).2

-- Measurable parameter integrals, using the inherited unit-mass cell.
-- This needs no continuity in the output coordinate.
theorem term_measurable (A : DensityBand J X) (K : KernelInputs J)
    (f : X) (i : J) (a : J × ℕ) :
    Measurable (fun v => term A K f i v a) := by
  let c := quantileCell (A.p f a.1) (A.local_rec f a.1) a.2
  have hk : Measurable (fun v => K.k i a.1 v (mean c.measure)) :=
    (K.joint i a.1).comp (measurable_id.prodMk measurable_const)
  have hi : Measurable (fun v => ∫ u, K.k i a.1 v u ∂c.measure) :=
    ((K.joint i a.1).stronglyMeasurable.integral_prod_right' (ν := c.measure)).measurable
  change Measurable (fun v => signedIntegral (cellSigned c) (K.k i a.1 v))
  simp only [signed_integral_eq_defect,cellDefect]
  exact hk.sub hi

-- A.e. absolute summability gives an a.e. limit along finite subsets.
-- Countability makes this filter countably generated; this is NOT
-- metrizability of the weak-star band.
theorem Phi_aemeasurable [Countable J] (A : DensityBand J X)
    (K : KernelInputs J) (f : X) (i : J) :
    AEMeasurable (Phi A K f i) μh := by
  classical
  apply aemeasurable_of_tendsto_metrizable_ae (atTop : Filter (Finset (J × ℕ)))
    (f := fun S v => ∑ a ∈ S, term A K f i v a)
  · intro S
    exact (Finset.measurable_sum S (fun a _ => term_measurable A K f i a)).aemeasurable
  · filter_upwards [absolute_budget A K i] with v hv
    exact (signed_sum_summable _ (hv f).1).hasSum

def PhiRep [Countable J] (A : DensityBand J X) (K : KernelInputs J)
    (f : X) (i : J) : ℝ → ℝ :=
  (Phi_aemeasurable A K f i).mk (Phi A K f i)

theorem PhiRep_measurable [Countable J] (A : DensityBand J X)
    (K : KernelInputs J) (f : X) (i : J) : Measurable (PhiRep A K f i) :=
  (Phi_aemeasurable A K f i).measurable_mk

theorem PhiRep_eq [Countable J] (A : DensityBand J X) (K : KernelInputs J)
    (f : X) (i : J) : PhiRep A K f i =ᵐ[μh] Phi A K f i :=
  (Phi_aemeasurable A K f i).ae_eq_mk.symm

theorem PhiRep_bound [Countable J] (A : DensityBand J X) (K : KernelInputs J)
    (f : X) (i : J) (hb : epsilon A K ≤ 1) :
    ∀ᵐ v ∂μh, |PhiRep A K f i v| ≤ 1 := by
  filter_upwards [PhiRep_eq A K f i,Phi_bound A K i] with v he hv
  rw [he]
  exact (hv f).trans hb

-- The codomain is the genuine weak-dual ball; the scalar pairing identity
-- guarantees that this is the actual normalized response, not an
-- arbitrary map into that ball.
def barycentricMap [Countable J] (A : DensityBand J (Domain J))
    (K : KernelInputs J) (hb : epsilon A K ≤ 1) (f : Domain J) : Domain J :=
  ⟨fun i => encode (PhiRep A K f i) (PhiRep_measurable A K f i)
    (PhiRep_bound A K f i hb),fun i => encode_mem _ _ _⟩

theorem barycentricMap_eval [Countable J] (A : DensityBand J (Domain J))
    (K : KernelInputs J) (hb : epsilon A K ≤ 1) (f : Domain J)
    (i : J) (h : Predual) :
    (barycentricMap A K hb f).val i h = ∫ v, Phi A K f i v*h v ∂μh := by
  change encode (PhiRep A K f i) (PhiRep_measurable A K f i)
    (PhiRep_bound A K f i hb) h = _
  rw [encode_eval]
  apply integral_congr_ae
  filter_upwards [PhiRep_eq A K f i] with v hv
  rw [hv]

end
end MacM.ST.M03

/-! Mac M. (1), M04 R01, 2026-12-02 JST.
The exact M03 R01 candidate precedes this extension. Continuity uses the
actual M03 map, not an assumed continuous substitute. Affine cancellation
makes an output-tested kernel locally uniformly bounded. Clamp input to a
fixed window and clip its values; clipping is inactive on positive input
points in the cell. The endpoint 0 is null, and barycenters are positive.
Fubini transfers each output pairing to the inherited moving-cell test.
Only ordinary real-parameter dominated convergence is used. Uniform
absolute response tails from M03 give continuity of the full weak pairing.
The supplied input continuity on the closed half-line is made explicit;
no joint continuity, metrizability, net DCT, or fixed point is assumed. -/
namespace MacM.ST.M04
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal
open Wariorge.CellMeasure Wariorge.CellTaylor Wariorge.CellResponse
  Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.UniformGlobalResponse
  Wariorge.ContinuityThermalOutput Wariorge.JointResponseContinuity
  Wariorge.ResponseContinuityAssembly Wariorge.WeakStarFixedPoint
open MacM.ST.M03

def affinePart (k : ℝ → ℝ) (u : ℝ) : ℝ :=
  k 1+(u-1)*(k 2-k 1)

def affineFree (k : ℝ → ℝ) (u : ℝ) : ℝ := k u-affinePart k u

theorem affineFree_bound (k k1 k2 : ℝ → ℝ) (C : ℝ)
    (hd : ∀ u : ℝ, 0 < u → HasDerivAt k (k1 u) u)
    (hdd : ∀ u : ℝ, 0 < u → HasDerivAt k1 (k2 u) u)
    (hc : ∀ u : ℝ, 0 < u → |k2 u| ≤ C)
    (u : ℝ) (hu : 0 < u) :
    |affineFree k u| ≤ C/2*((u-1)^2+|u-1|) := by
  let e : ℝ → ℝ := fun x => k x-(k 1+k1 1*(x-1))
  have ht (x : ℝ) (hx : 0 < x) : |e x| ≤ C/2*(x-1)^2 := by
    let l := min (1:ℝ) x
    let r := max (1:ℝ) x
    have hl : 0 < l := lt_min (by norm_num) hx
    have h1 : (1:ℝ) ∈ Icc l r := ⟨min_le_left _ _,le_max_left _ _⟩
    have h2 : x ∈ Icc l r := ⟨min_le_right _ _,le_max_right _ _⟩
    exact pointwise_taylor_bound k k1 k2 l r 1 x C h1 h2
      (fun t ht => hd t (hl.trans_le ht.1))
      (fun t ht => hdd t (hl.trans_le ht.1))
      (fun t ht => hc t (hl.trans_le ht.1))
  have he2 : |e 2| ≤ C/2 := by
    simpa only [show (2:ℝ)-1=1 by norm_num,one_pow,mul_one] using ht 2 (by norm_num)
  calc
    |affineFree k u| = |e u-(u-1)*e 2| := by
      congr 1
      unfold affineFree affinePart e
      ring
    _ ≤ |e u|+|(u-1)*e 2| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (e u) (-((u-1)*e 2))
    _ ≤ C/2*(u-1)^2 + |u-1| * (C/2) := by
      rw [abs_mul]
      exact add_le_add (ht u hu) (mul_le_mul_of_nonneg_left he2 (abs_nonneg _))
    _ = C/2*((u-1)^2+|u-1|) := by ring

def windowBound (C R : ℝ) : ℝ := C/2*((R+1)^2+(R+1))

theorem affineFree_window_bound (k k1 k2 : ℝ → ℝ) (C R : ℝ)
    (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hd : ∀ u : ℝ, 0 < u → HasDerivAt k (k1 u) u)
    (hdd : ∀ u : ℝ, 0 < u → HasDerivAt k1 (k2 u) u)
    (hc : ∀ u : ℝ, 0 < u → |k2 u| ≤ C)
    (u : ℝ) (hu : 0 < u) (huR : u ≤ R) :
    |affineFree k u| ≤ windowBound C R := by
  have habs : |u-1| ≤ R+1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hp : 0 ≤ (R+1-(u-1))*(R+1+(u-1)) :=
    mul_nonneg (by linarith) (by linarith)
  have hs : (u-1)^2 ≤ (R+1)^2 := by nlinarith only [hp]
  exact (affineFree_bound k k1 k2 C hd hdd hc u hu).trans
    (mul_le_mul_of_nonneg_left (add_le_add hs habs) (by positivity))

def clampCoord (R u : ℝ) : ℝ := min R (max 0 u)
def clipValue (M x : ℝ) : ℝ := max (-M) (min M x)

theorem clampCoord_continuous (R : ℝ) : Continuous (clampCoord R) :=
  continuous_const.min (continuous_const.max continuous_id)

theorem clipValue_continuous (M : ℝ) : Continuous (clipValue M) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem clipValue_bound (M x : ℝ) (hM : 0 ≤ M) : |clipValue M x| ≤ M := by
  apply abs_le.mpr
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem clipValue_eq (M x : ℝ) (h : |x| ≤ M) : clipValue M x = x := by
  unfold clipValue
  rw [min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]

def cutKernel (k : ℝ → ℝ → ℝ) (R M v u : ℝ) : ℝ :=
  clipValue M (affineFree (k v) (clampCoord R u))

theorem cutKernel_measurable (k : ℝ → ℝ → ℝ) (R M : ℝ)
    (hk : Measurable (fun z : ℝ × ℝ => k z.1 z.2)) :
    Measurable (fun z : ℝ × ℝ => cutKernel k R M z.1 z.2) := by
  have ht : Measurable (fun z : ℝ × ℝ => clampCoord R z.2) :=
    (clampCoord_continuous R).measurable.comp measurable_snd
  have h0 : Measurable (fun z : ℝ × ℝ => k z.1 (clampCoord R z.2)) :=
    hk.comp (measurable_fst.prodMk ht)
  have h1 : Measurable (fun z : ℝ × ℝ => k z.1 1) :=
    hk.comp (measurable_fst.prodMk measurable_const)
  have h2 : Measurable (fun z : ℝ × ℝ => k z.1 2) :=
    hk.comp (measurable_fst.prodMk measurable_const)
  exact (clipValue_continuous M).measurable.comp
    (h0.sub (h1.add ((ht.sub measurable_const).mul (h2.sub h1))))

theorem cutKernel_slice_continuous (k : ℝ → ℝ → ℝ) (R M v : ℝ)
    (hR : 0 ≤ R) (hk : ContinuousOn (k v) (Ici (0:ℝ))) :
    Continuous (cutKernel k R M v) := by
  have hc := clampCoord_continuous R
  have hf : Continuous (fun u => k v (clampCoord R u)) :=
    hk.comp_continuous hc (fun u => show 0 ≤ clampCoord R u from le_min hR (le_max_left _ _))
  exact (clipValue_continuous M).comp
    (hf.sub (continuous_const.add ((hc.sub continuous_const).mul continuous_const)))

theorem cutKernel_bound (k : ℝ → ℝ → ℝ) (R M v u : ℝ) (hM : 0 ≤ M) :
    |cutKernel k R M v u| ≤ M :=
  clipValue_bound _ _ hM

theorem cutKernel_eq (k k1 k2 : ℝ → ℝ → ℝ) (C R v u : ℝ)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hu : 0 < u) (huR : u ≤ R)
    (hd : ∀ x : ℝ, 0 < x → HasDerivAt (k v) (k1 v x) x)
    (hdd : ∀ x : ℝ, 0 < x → HasDerivAt (k1 v) (k2 v x) x)
    (hc : ∀ x : ℝ, 0 < x → |k2 v x| ≤ C) :
    cutKernel k R (windowBound C R) v u = affineFree (k v) u := by
  unfold cutKernel clampCoord
  rw [max_eq_right hu.le,min_eq_right huR]
  exact clipValue_eq _ _ (affineFree_window_bound (k v) (k1 v) (k2 v)
    C R hC hR hd hdd hc u hu huR)

-- Barycentric affine cancellation on the actual probability cell. No
-- bound on k(v,1) or k(v,2) as functions of v is needed.
theorem cellDefect_eq_cut (c : DensityCell) (k k1 k2 : ℝ → ℝ → ℝ)
    (C R v : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R) (hl : 0 ≤ c.l) (hr : c.r ≤ R)
    (hk : Measurable (fun z : ℝ × ℝ => k z.1 z.2))
    (hd : ∀ x : ℝ, 0 < x → HasDerivAt (k v) (k1 v x) x)
    (hdd : ∀ x : ℝ, 0 < x → HasDerivAt (k1 v) (k2 v x) x)
    (hc : ∀ x : ℝ, 0 < x → |k2 v x| ≤ C) :
    cellDefect c.measure (k v) =
      cellDefect c.measure (cutKernel k R (windowBound C R) v) := by
  let M := windowBound C R
  let t := cutKernel k R M v
  let a := affinePart (k v)
  have hM : 0 ≤ M := by dsimp [M,windowBound]; positivity
  have he (x : ℝ) (hx : 0 < x) (hxR : x ≤ R) : k v x = t x+a x := by
    rw [show t x = affineFree (k v) x from cutKernel_eq k k1 k2 C R v x hC hR hx hxR hd hdd hc]
    unfold affineFree a
    ring
  have hs := density_measure_support c
  have hm := density_barycenter_strict c
  have hem := he (mean c.measure) (hl.trans_lt hm.1) (hm.2.le.trans hr)
  have htmeas : Measurable t :=
    (cutKernel_measurable k R M hk).comp (measurable_const.prodMk measurable_id)
  have hti : Integrable t c.measure := by
    apply (integrable_const M : Integrable (fun _ : ℝ => M) c.measure).mono'
      htmeas.aestronglyMeasurable
    exact Eventually.of_forall (fun x => by
      simpa only [Real.norm_eq_abs] using cutKernel_bound k R M v x hM)
  have hx := (bounded_moments_integrable c.measure c.l c.r hs).1
  have hshift : Integrable (fun x : ℝ => x-1) c.measure := hx.sub (integrable_const _)
  have hai : Integrable a c.measure :=
    (integrable_const (k v 1)).add (hshift.mul_const (k v 2-k v 1))
  have haint : (∫ x, a x ∂c.measure) = a (mean c.measure) := by
    change (∫ x, k v 1+(x-1)*(k v 2-k v 1) ∂c.measure) = _
    rw [integral_add (integrable_const _) (hshift.mul_const _),
      integral_mul_const,integral_sub hx (integrable_const _),
      prob_integral_const,prob_integral_const]
    rfl
  have hei : (∫ x, k v x ∂c.measure) =
      (∫ x, t x ∂c.measure)+(∫ x, a x ∂c.measure) := by
    rw [← integral_add hti hai]
    apply integral_congr_ae
    filter_upwards [hs,ae_ne_of_singleton_null c.measure 0 (density_no_atom c 0)] with x hx0 hn
    exact he x (lt_of_le_of_ne (hl.trans hx0.1) (Ne.symm hn)) (hx0.2.trans hr)
  change k v (mean c.measure)-(∫ x, k v x ∂c.measure) =
    t (mean c.measure)-(∫ x, t x ∂c.measure)
  rw [hem,hei,haint]
  ring

def integratedKernel (k : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ v, k v u*h v ∂μh

theorem integratedKernel_continuous (k : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (M : ℝ)
    (hk : Measurable (fun z : ℝ × ℝ => k z.1 z.2))
    (hcont : ∀ᵐ v ∂μh, Continuous (k v))
    (hb : ∀ v u, |k v u| ≤ M)
    (hm : Measurable h) (hi : Integrable h μh) :
    Continuous (integratedKernel k h) := by
  rw [continuous_iff_continuousAt]
  intro u
  show Tendsto (fun t => ∫ v, k v t*h v ∂μh) (𝓝 u)
    (𝓝 (∫ v, k v u*h v ∂μh))
  apply tendsto_integral_filter_of_dominated_convergence (fun v => M*‖h v‖)
  · exact Eventually.of_forall (fun t =>
      ((hk.comp (measurable_id.prodMk measurable_const)).mul hm).aestronglyMeasurable)
  · exact Eventually.of_forall (fun t => Eventually.of_forall (fun v => by
      rw [norm_mul,Real.norm_eq_abs (k v t)]
      exact mul_le_mul_of_nonneg_right (hb v t) (norm_nonneg _)))
  · exact hi.norm.const_mul M
  · filter_upwards [hcont] with v hv
    exact hv.continuousAt.tendsto.mul tendsto_const_nhds

-- Standard Fubini on a probability cell. Clipping provides an everywhere
-- bound, including at exceptional output points. The original response
-- is recovered almost everywhere by cellDefect_eq_cut.
theorem bounded_kernel_pairing (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (k : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (M : ℝ)
    (hk : Measurable (fun z : ℝ × ℝ => k z.1 z.2))
    (hb : ∀ v u, |k v u| ≤ M)
    (hm : Measurable h) (hi : Integrable h μh) :
    (∫ v, cellDefect ν (k v)*h v ∂μh) =
      cellDefect ν (integratedKernel k h) := by
  letI : SigmaFinite μh := by
    unfold μh
    infer_instance
  have hprod : Integrable (fun z : ℝ × ℝ => k z.1 z.2*h z.1) (μh.prod ν) := by
    apply (hi.norm.mul_prod (integrable_const M : Integrable (fun _ : ℝ => M) ν)).mono'
      (hk.mul (hm.comp measurable_fst)).aestronglyMeasurable
    filter_upwards [] with z
    rw [norm_mul,Real.norm_eq_abs (k z.1 z.2)]
    calc
      _ ≤ M*‖h z.1‖ := mul_le_mul_of_nonneg_right (hb _ _) (norm_nonneg _)
      _ = ‖h z.1‖*M := mul_comm _ _
  have hfirst : Integrable (fun v => k v (mean ν)*h v) μh := by
    apply (hi.norm.const_mul M).mono'
      ((hk.comp (measurable_id.prodMk measurable_const)).mul hm).aestronglyMeasurable
    exact Eventually.of_forall (fun v => by
      change ‖k v (mean ν)*h v‖ ≤ M*‖h v‖
      rw [norm_mul,Real.norm_eq_abs (k v (mean ν))]
      exact mul_le_mul_of_nonneg_right (hb _ _) (norm_nonneg _))
  have hsecond : Integrable (fun v => (∫ u, k v u ∂ν)*h v) μh := by
    simpa only [integral_mul_const] using hprod.integral_prod_left
  have hswap : (∫ v, (∫ u, k v u ∂ν)*h v ∂μh) =
      ∫ u, (∫ v, k v u*h v ∂μh) ∂ν := by
    simpa only [integral_mul_const] using
      (integral_integral_swap (f := fun v u => k v u*h v) hprod)
  simp only [cellDefect,integratedKernel,sub_mul]
  rw [integral_sub hfirst hsecond,hswap]

variable {J X : Type*}

-- The endpoint-continuity input is precisely the stated continuity of
-- the kernel in its input coordinate on the half-line.
def InputContinuous (K : KernelInputs J) : Prop :=
  ∀ i j, ∀ᵐ v ∂μh, ContinuousOn (K.k i j v) (Ici (0:ℝ))

theorem cell_pairing_identity (A : DensityBand J X) (K : KernelInputs J)
    (f : X) (i j : J) (n : ℕ) (h : ℝ → ℝ) (hm : Measurable h)
    (hi : Integrable h μh) (R : ℝ) (hR : 0 ≤ R)
    (hr : boundary (A.p f j) (n+1) ≤ R) :
    (∫ v, term A K f i v (j,n)*h v ∂μh) =
      response A f j n
        (integratedKernel (cutKernel (K.k i j) R (windowBound K.C R)) h) := by
  let c := quantileCell (A.p f j) (A.local_rec f j) n
  let k := cutKernel (K.k i j) R (windowBound K.C R)
  have hCp : 0 ≤ K.C := K.C_pos.le
  have hM : 0 ≤ windowBound K.C R := by unfold windowBound; positivity
  calc
    _ = ∫ v, cellDefect c.measure (k v)*h v ∂μh := by
      apply integral_congr_ae
      filter_upwards [K.slice_good i j] with v hv
      have he := cellDefect_eq_cut c (K.k i j) (K.k1 i j) (K.k2 i j)
        K.C R v K.C_pos.le hR (boundary_spec (A.p f j) n).1 hr
        (K.joint i j) hv.1 hv.2.1 hv.2.2
      change signedIntegral (cellSigned c) (K.k i j v)*h v =
        cellDefect c.measure (k v)*h v
      rw [signed_integral_eq_defect,he]
    _ = cellDefect c.measure (integratedKernel k h) :=
      bounded_kernel_pairing c.measure k h (windowBound K.C R)
        (cutKernel_measurable _ _ _ (K.joint i j))
        (fun v u => cutKernel_bound _ _ _ _ _ hM) hm hi
    _ = _ := (signed_integral_eq_defect c (integratedKernel k h)).symm

set_option maxHeartbeats 1200000 in
theorem cell_pairing_continuous [TopologicalSpace X]
    (A : DensityBand J X) (K : KernelInputs J)
    (hA : BandTestsContinuous A) (hK : InputContinuous K)
    (i j : J) (n : ℕ) (h : ℝ → ℝ) (hm : Measurable h)
    (hi : Integrable h μh) :
    Continuous (fun f : X => ∫ v, term A K f i v (j,n)*h v ∂μh) := by
  rw [continuous_iff_continuousAt]
  intro f0
  let R := boundary (A.p f0 j) (n+1)+1
  have hR : 0 ≤ R := by dsimp [R]; linarith [(boundary_spec (A.p f0 j) (n+1)).1]
  let k := cutKernel (K.k i j) R (windowBound K.C R)
  let G := integratedKernel k h
  have hCp : 0 ≤ K.C := K.C_pos.le
  have hM : 0 ≤ windowBound K.C R := by unfold windowBound; positivity
  have hGc : Continuous G := by
    apply integratedKernel_continuous k h (windowBound K.C R)
      (cutKernel_measurable _ _ _ (K.joint i j)) _ (fun v u => cutKernel_bound _ _ _ _ _ hM) hm hi
    filter_upwards [hK i j] with v hv
    exact cutKernel_slice_continuous _ _ _ _ hR hv
  have ht : LocalTestConvergenceFilter (𝓝 f0) (fun f => A.p f j) (A.p f0 j) :=
    fun g hg u hu => (hA j g hg u hu).continuousAt.tendsto
  have hq := boundary_tendsto_filter (𝓝 f0) (fun f => A.p f j) (A.p f0 j)
    (fun u hu => local_tests_cumulative_filter (𝓝 f0) (fun f => A.p f j)
      (A.p f0 j) ht u hu) (n+1)
  have hnear : ∀ᶠ f in 𝓝 f0, boundary (A.p f j) (n+1) ≤ R := by
    filter_upwards [Metric.tendsto_nhds.mp hq 1 (by norm_num)] with f hf
    rw [Real.dist_eq] at hf
    dsimp [R]
    linarith [(abs_lt.mp hf).2]
  have hresp : Tendsto (fun f => response A f j n G) (𝓝 f0)
      (𝓝 (response A f0 j n G)) :=
    signed_cell_tendsto_filter (𝓝 f0) (fun f => A.p f j) (A.p f0 j)
      (fun f => A.local_rec f j) (A.local_rec f0 j) (A.q j) (A.upper_local j)
      (fun f L _ => band_local_dom A f j L) ht G hGc n
  have he0 : (∫ v, term A K f0 i v (j,n)*h v ∂μh) = response A f0 j n G :=
    cell_pairing_identity A K f0 i j n h hm hi R hR (by dsimp [R]; linarith)
  have he : (fun f => ∫ v, term A K f i v (j,n)*h v ∂μh) =ᶠ[𝓝 f0]
      (fun f => response A f j n G) := by
    filter_upwards [hnear] with f hf
    exact cell_pairing_identity A K f i j n h hm hi R hR hf
  change Tendsto (fun f => ∫ v, term A K f i v (j,n)*h v ∂μh) (𝓝 f0)
    (𝓝 (∫ v, term A K f0 i v (j,n)*h v ∂μh))
  rw [he0]
  exact (tendsto_congr' he).mpr hresp

theorem term_pair_integrable [Countable J] (A : DensityBand J X)
    (K : KernelInputs J) (f : X) (i : J) (a : J × ℕ)
    (h : ℝ → ℝ) (hi : Integrable h μh) :
    Integrable (fun v => term A K f i v a*h v) μh := by
  apply (hi.norm.const_mul ((K.C/8)*widths A f a.1 a.2)).mono'
    ((term_measurable A K f i a).aestronglyMeasurable.mul hi.aestronglyMeasurable)
  filter_upwards [common_good K i] with v hv
  change ‖term A K f i v a*h v‖ ≤ (K.C/8)*widths A f a.1 a.2*‖h v‖
  rw [norm_mul,Real.norm_eq_abs (term A K f i v a)]
  exact mul_le_mul_of_nonneg_right (term_bound A K f i v hv a) (norm_nonneg _)

def fullPairing (A : DensityBand J X) (K : KernelInputs J)
    (i : J) (h : ℝ → ℝ) (f : X) : ℝ :=
  ∫ v, Phi A K f i v*h v ∂μh

def finitePairing (A : DensityBand J X) (K : KernelInputs J)
    (i : J) (h : ℝ → ℝ) (S : Finset (J × ℕ)) (f : X) : ℝ :=
  ∑ a ∈ S, ∫ v, term A K f i v a*h v ∂μh

-- Uniform approximation of scalar pairings is a consequence of the
-- proved response tail theorem, not an independent continuity premise.
theorem uniform_pairing_approx [Countable J] (A : DensityBand J X)
    (K : KernelInputs J) (hb : epsilon A K ≤ 1)
    (i : J) (h : ℝ → ℝ) (hi : Integrable h μh) (η : ℝ) (hη : 0 < η) :
    ∃ S : Finset (J × ℕ), ∀ f : X,
      |fullPairing A K i h f-finitePairing A K i h S f|
        ≤ (η/2)*(∫ v, ‖h v‖ ∂μh) := by
  classical
  obtain ⟨S,hS⟩ := uniform_retained_error A K η hη
  refine ⟨S,?_⟩
  intro f
  have hp : Integrable (fun v => Phi A K f i v*h v) μh :=
    bounded_mul_integrable μh (Phi A K f i) h
      (Phi_aemeasurable A K f i).aestronglyMeasurable
      ((Phi_bound A K i).mono (fun v hv => (hv f).trans hb)) hi
  have hfin : Integrable (fun v => (∑ a ∈ S, term A K f i v a)*h v) μh := by
    simp_rw [Finset.sum_mul]
    exact integrable_finset_sum S (fun a _ => term_pair_integrable A K f i a h hi)
  have he : (∫ v, (∑ a ∈ S, term A K f i v a)*h v ∂μh) =
      finitePairing A K i h S f := by
    simp_rw [Finset.sum_mul]
    exact integral_finset_sum S (fun a _ => term_pair_integrable A K f i a h hi)
  unfold fullPairing
  rw [← he,← integral_sub hp hfin]
  have hnorm := norm_integral_le_of_norm_le
    (f := fun v => Phi A K f i v*h v-(∑ a ∈ S, term A K f i v a)*h v)
    (hi.norm.const_mul (η/2)) (by
      filter_upwards [hS i] with v hv
      rw [← sub_mul,norm_mul,Real.norm_eq_abs (Phi A K f i v-∑ a ∈ S, term A K f i v a)]
      exact mul_le_mul_of_nonneg_right (hv f) (norm_nonneg _))
  rw [Real.norm_eq_abs,integral_const_mul] at hnorm
  exact hnorm

set_option maxHeartbeats 1200000 in
theorem fullPairing_continuous [Countable J] [TopologicalSpace X]
    (A : DensityBand J X) (K : KernelInputs J) (hb : epsilon A K ≤ 1)
    (hA : BandTestsContinuous A) (hK : InputContinuous K)
    (i : J) (h : ℝ → ℝ) (hm : Measurable h) (hi : Integrable h μh) :
    Continuous (fullPairing A K i h) := by
  classical
  rw [continuous_iff_continuousAt]
  intro f0
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let H := ∫ v, ‖h v‖ ∂μh
  have hH : 0 ≤ H := integral_nonneg (fun _ => norm_nonneg _)
  let η := ε/(3*(H+1))
  have hden : 0 < 3*(H+1) := by linarith
  have hη : 0 < η := div_pos hε hden
  have hprod : η*(3*(H+1)) = ε := div_mul_cancel₀ _ (ne_of_gt hden)
  have hsmall : (η/2)*H ≤ ε/6 := by nlinarith only [hprod,hη.le]
  obtain ⟨S,hS⟩ := uniform_pairing_approx A K hb i h hi η hη
  let P := finitePairing A K i h S
  have ht : Tendsto P (𝓝 f0) (𝓝 (P f0)) := by
    apply finite_sum_tendsto (𝓝 f0)
      (fun f a => ∫ v, term A K f i v a*h v ∂μh)
      (fun a => ∫ v, term A K f0 i v a*h v ∂μh) S
    intro a _
    exact (cell_pairing_continuous A K hA hK i a.1 a.2 h hm hi).continuousAt.tendsto
  filter_upwards [Metric.tendsto_nhds.mp ht (ε/3) (by linarith)] with f hf
  rw [Real.dist_eq] at hf ⊢
  have h1 : |fullPairing A K i h f-P f| ≤ ε/6 := (hS f).trans hsmall
  have h2 : |P f0-fullPairing A K i h f0| ≤ ε/6 := by
    rw [abs_sub_comm]
    exact (hS f0).trans hsmall
  calc
    _ = |(fullPairing A K i h f-P f)+
        ((P f-P f0)+(P f0-fullPairing A K i h f0))| := by congr 1; ring
    _ ≤ |fullPairing A K i h f-P f|+
        |(P f-P f0)+(P f0-fullPairing A K i h f0)| := abs_add_le _ _
    _ ≤ |fullPairing A K i h f-P f|+
        (|P f-P f0|+|P f0-fullPairing A K i h f0|) :=
      add_le_add_left (abs_add_le _ _) _
    _ < ε := by linarith only [h1,h2,hf,hε]

-- The actual M03 weak-dual map, with only the inherited density tests.
theorem barycentricMap_continuous [Countable J] (A : DensityBand J (Domain J))
    (K : KernelInputs J) (hb : epsilon A K ≤ 1)
    (hA : BandTestsContinuous A) (hK : InputContinuous K) :
    Continuous (barycentricMap A K hb) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply WeakDual.continuous_of_continuous_eval
  intro g
  have hg : Integrable (fun v => g v) μh :=
    memLp_one_iff_integrable.mp (Lp.memLp g)
  let h := hg.aemeasurable.mk (fun v => g v)
  have hm : Measurable h := hg.aemeasurable.measurable_mk
  have he : (fun v => g v) =ᵐ[μh] h := hg.aemeasurable.ae_eq_mk
  have hi : Integrable h μh := hg.congr he
  have hc := fullPairing_continuous A K hb hA hK i h hm hi
  have hEq (f : Domain J) : (barycentricMap A K hb f).val i g =
      fullPairing A K i h f := by
    rw [barycentricMap_eval]
    unfold fullPairing
    apply integral_congr_ae
    filter_upwards [he] with v hv
    rw [hv]
  change Continuous (fun f : Domain J => (barycentricMap A K hb f).val i g)
  simp_rw [hEq]
  exact hc

theorem actual_barycentricMap_continuous [Countable J]
    (B : BandInput J) (hrep : L1Representation) (K : KernelInputs J)
    (hb : epsilon (actualBand B hrep) K ≤ 1) (hK : InputContinuous K) :
    Continuous (barycentricMap (actualBand B hrep) K hb) :=
  barycentricMap_continuous _ K hb (actual_band_tests B hrep) hK

end
end MacM.ST.M04

/-! Mac M. (1), M05 R02, terminal assembly candidate, 2026-12-02 JST.
R02 also incorporates the localized M02 R02/M04 R01 compiler repairs.
Exactly one unchanged inherited F04C source, M02 R02, M03/M04 R01 with
localized M03 compiler repairs and explicit nonnegativity facts, then
this terminal layer. No mathematical assumption of continuity, uniform
retention, quantile existence, or fixed point. The sole standard
external dependency is L1Representation; kernel inputs and density
inputs are the stated application hypotheses. This file is a candidate
until independently compiled and audited. -/
namespace MacM.ST.M05
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal
open Wariorge.CellResponse Wariorge.Quantile Wariorge.QuantilePopulation
  Wariorge.UniformGlobalResponse Wariorge.WeakStarFixedPoint
open MacM.ST.M02 MacM.ST.M03 MacM.ST.M04

variable {J : Type*}

theorem weakDual_locallyConvex : LocallyConvexSpace ℝ WD := by
  change LocallyConvexSpace ℝ (WeakBilin (topDualPairing ℝ Predual))
  exact WeakBilin.locallyConvexSpace

theorem ambient_conditions (J : Type*) :
    T2Space (J → WD) ∧ IsTopologicalAddGroup (J → WD) ∧
      ContinuousSMul ℝ (J → WD) ∧ LocallyConvexSpace ℝ (J → WD) := by
  letI : LocallyConvexSpace ℝ WD := weakDual_locallyConvex
  exact ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩

-- The selected representative of each weak dual functional is faithful.
-- The representation existence theorem remains explicit, not an axiom.
theorem normalized_rep_unique (hrep : L1Representation) (f : Domain J)
    (j : J) (r : ℝ → ℝ) (hm : Measurable r)
    (hb : ∀ᵐ u ∂μh, |r u| ≤ 1)
    (hp : ∀ h : Predual, f.val j h = ∫ u, r u*h u ∂μh) :
    r =ᵐ[μh] normalized hrep f j := by
  have hn := normalized_spec hrep f j
  exact pairing_rep_unique r (normalized hrep f j) hm hn.1 hb hn.2.1
    (fun h => (hp h).symm.trans (hn.2.2 h))

def p (P : DensityInputs J) (hrep : L1Representation)
    (f : Domain J) (j : J) : HalfLineDensity :=
  (actualDensityBand P hrep).p f j

theorem actual_density_formula (P : DensityInputs J) (hrep : L1Representation)
    (f : Domain J) (j : J) (u : ℝ) :
    (p P hrep f j).p u = P.p0 j u+P.W j u*normalized hrep f j u := rfl

theorem actual_cells (P : DensityInputs J) (hrep : L1Representation)
    (f : Domain J) (j : J) (n : ℕ) :
    (∃! u : ℝ, 0 ≤ u ∧ cumulative (p P hrep f j).p u = (n : ℝ)) ∧
    (∫ u in cell (p P hrep f j) n, (p P hrep f j).p u ∂volume) = 1 ∧
    center (p P hrep f j) n ∈ cell (p P hrep f j) n := by
  exact ⟨quantile_exists_unique _ (n : ℝ) (Nat.cast_nonneg n),
    cell_mass _ n,center_in_cell _ ((actualDensityBand P hrep).local_rec f j) n⟩

-- Actual manuscript definition, with half-open cells and no abstract
-- response operator in its statement.
def actualTerm (P : DensityInputs J) (hrep : L1Representation)
    (K : KernelInputs J) (f : Domain J) (i : J) (v : ℝ) (a : J × ℕ) : ℝ :=
  directResponse (p P hrep f a.1) a.2 (K.k i a.1 v)

def actualPhi (P : DensityInputs J) (hrep : L1Representation)
    (K : KernelInputs J) (f : Domain J) (i : J) (v : ℝ) : ℝ :=
  ∑' a : J × ℕ, actualTerm P hrep K f i v a

theorem actualTerm_eq (P : DensityInputs J) (hrep : L1Representation)
    (K : KernelInputs J) (f : Domain J) (i : J) (v : ℝ) (a : J × ℕ) :
    actualTerm P hrep K f i v a = term (actualDensityBand P hrep) K f i v a :=
  (response_formula (actualDensityBand P hrep) f a.1 a.2 (K.k i a.1 v)).symm

theorem actualPhi_eq (P : DensityInputs J) (hrep : L1Representation)
    (K : KernelInputs J) (f : Domain J) (i : J) (v : ℝ) :
    actualPhi P hrep K f i v = Phi (actualDensityBand P hrep) K f i v := by
  apply tsum_congr
  intro a
  exact actualTerm_eq P hrep K f i v a

theorem exact_epsilon (P : DensityInputs J) (hrep : L1Representation)
    (K : KernelInputs J) :
    epsilon (actualDensityBand P hrep) K = (K.C/8)*totalCost P := by
  unfold epsilon
  rw [exact_budget]

def actualMap [Countable J] (P : DensityInputs J) (hrep : L1Representation)
    (K : KernelInputs J) (hb : (K.C/8)*totalCost P ≤ 1) : Domain J → Domain J :=
  barycentricMap (actualDensityBand P hrep) K
    ((exact_epsilon P hrep K).trans_le hb)

theorem actualMap_eval [Countable J] (P : DensityInputs J) (hrep : L1Representation)
    (K : KernelInputs J) (hb : (K.C/8)*totalCost P ≤ 1)
    (f : Domain J) (i : J) (h : Predual) :
    (actualMap P hrep K hb f).val i h = ∫ v, actualPhi P hrep K f i v*h v ∂μh := by
  change (barycentricMap (actualDensityBand P hrep) K
    ((exact_epsilon P hrep K).trans_le hb) f).val i h = _
  rw [barycentricMap_eval]
  apply integral_congr_ae
  filter_upwards [] with v
  rw [actualPhi_eq]

theorem actual_absolute_budget [Countable J] (P : DensityInputs J)
    (hrep : L1Representation) (K : KernelInputs J) (i : J) :
    ∀ᵐ v ∂μh, ∀ f : Domain J,
      Summable (fun a => |actualTerm P hrep K f i v a|) ∧
      (∑' a, |actualTerm P hrep K f i v a|) ≤ (K.C/8)*totalCost P := by
  filter_upwards [absolute_budget (actualDensityBand P hrep) K i] with v hv
  intro f
  simp only [actualTerm_eq]
  exact ⟨(hv f).1,(hv f).2.trans (le_of_eq (exact_epsilon P hrep K))⟩

theorem actualPhi_aemeasurable [Countable J] (P : DensityInputs J)
    (hrep : L1Representation) (K : KernelInputs J) (f : Domain J) (i : J) :
    AEMeasurable (actualPhi P hrep K f i) μh := by
  have he : actualPhi P hrep K f i = Phi (actualDensityBand P hrep) K f i :=
    funext (actualPhi_eq P hrep K f i)
  rw [he]
  exact Phi_aemeasurable _ K f i

theorem actualPhi_bound [Countable J] (P : DensityInputs J)
    (hrep : L1Representation) (K : KernelInputs J) (i : J) :
    ∀ᵐ v ∂μh, ∀ f : Domain J,
      |actualPhi P hrep K f i v| ≤ (K.C/8)*totalCost P := by
  filter_upwards [Phi_bound (actualDensityBand P hrep) K i] with v hv
  intro f
  rw [actualPhi_eq,← exact_epsilon P hrep K]
  exact hv f

theorem actual_uniform_tail [Countable J] [DecidableEq J] (P : DensityInputs J)
    (hrep : L1Representation) (K : KernelInputs J) (η : ℝ) (hη : 0 < η) :
    ∃ S : Finset (J × ℕ), ∀ i : J, ∀ᵐ v ∂μh, ∀ f : Domain J,
      Summable (fun a => if a ∈ S then 0 else |actualTerm P hrep K f i v a|) ∧
      (∑' a, if a ∈ S then 0 else |actualTerm P hrep K f i v a|) ≤ η/2 := by
  simpa only [actualTerm_eq] using
    uniform_absolute_tail (actualDensityBand P hrep) K η hη

theorem actualMap_continuous [Countable J] (P : DensityInputs J)
    (hrep : L1Representation) (K : KernelInputs J)
    (hb : (K.C/8)*totalCost P ≤ 1) (hK : InputContinuous K) :
    Continuous (actualMap P hrep K hb) :=
  actual_barycentricMap_continuous (toBandInput P) hrep K
    ((exact_epsilon P hrep K).trans_le hb) hK

-- TERMINAL STATEMENT. No fixed-point invocation or conclusion.
-- The subtype-valued map is a self-map by construction. Its displayed
-- pairing identity determines the manuscript map, and the a.e. bounds
-- explicitly certify well-definedness and the unit-band inequality.
theorem barycentric_ST_conditions [Countable J] [Nonempty J]
    (P : DensityInputs J) (K : KernelInputs J) (hrep : L1Representation)
    (hb : (K.C/8)*totalCost P ≤ 1) (hK : InputContinuous K) :
    (T2Space (J → WD) ∧ IsTopologicalAddGroup (J → WD) ∧
      ContinuousSMul ℝ (J → WD) ∧ LocallyConvexSpace ℝ (J → WD)) ∧
    (domainSet J).Nonempty ∧ IsCompact (domainSet J) ∧ Convex ℝ (domainSet J) ∧
    Continuous (actualMap P hrep K hb) ∧
    (∀ f : Domain J, ∀ j : J, ∀ n : ℕ,
      (∃! u : ℝ, 0 ≤ u ∧ cumulative (p P hrep f j).p u = (n : ℝ)) ∧
      (∫ u in cell (p P hrep f j) n, (p P hrep f j).p u ∂volume) = 1 ∧
      center (p P hrep f j) n ∈ cell (p P hrep f j) n) ∧
    (∀ i : J, ∀ᵐ v ∂μh, ∀ f : Domain J,
      Summable (fun a => |actualTerm P hrep K f i v a|) ∧
      (∑' a, |actualTerm P hrep K f i v a|) ≤ (K.C/8)*totalCost P) ∧
    (∀ f : Domain J, ∀ i : J, AEMeasurable (actualPhi P hrep K f i) μh) ∧
    (∀ i : J, ∀ᵐ v ∂μh, ∀ f : Domain J, |actualPhi P hrep K f i v| ≤ 1) ∧
    (∀ f : Domain J, ∀ i : J, ∀ h : Predual,
      (actualMap P hrep K hb f).val i h = ∫ v, actualPhi P hrep K f i v*h v ∂μh) := by
  refine ⟨ambient_conditions J,domain_nonempty J,domain_compact J,domain_convex J,
    actualMap_continuous P hrep K hb hK,actual_cells P hrep,
    actual_absolute_budget P hrep K,actualPhi_aemeasurable P hrep K,?_,
    actualMap_eval P hrep K hb⟩
  intro i
  filter_upwards [actualPhi_bound P hrep K i] with v hv
  intro f
  exact (hv f).trans hb

end
end MacM.ST.M05

namespace MacM.EMB.C01
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal
open Wariorge.CellMeasure Wariorge.CellTaylor Wariorge.ReciprocalWidth
  Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.InfiniteCellAssembly
  Wariorge.WeakStarFixedPoint

-- I.1: no positive essential lower bound on compact intervals.
def weakDensity (p : ℝ → ℝ)
    (hp : ∀ R : ℝ, 0 ≤ R → IntegrableOn p (Icc 0 R) volume)
    (hpos : ∀ᵐ x ∂μh, 0 < p x)
    (hi : IntegrableOn (fun x => (p x)⁻¹) (Ici 0) volume) : HalfLineDensity where
  p := p
  local_integrable := hp
  local_positive := fun R _ => ae_mono (local_measure_le R) hpos
  unbounded := MacM.ST.M02.unbounded_from_reciprocal p hp hpos hi

theorem reciprocal_from_lower (p L : ℝ → ℝ) (hp : Measurable p)
    (hL : IntegrableOn (fun x => (L x)⁻¹) (Ici 0) volume)
    (hb : ∀ᵐ x ∂μh, 0 < L x ∧ L x ≤ p x) :
    IntegrableOn (fun x => (p x)⁻¹) (Ici 0) volume := by
  apply hL.mono' hp.inv.aestronglyMeasurable
  filter_upwards [hb] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (hx.1.trans_le hx.2).le)]
  simpa only [one_div] using one_div_le_one_div_of_le hx.1 hx.2

def inverse (P : HalfLineDensity) (s : ℝ) : ℝ :=
  if hs : 0 ≤ s then Classical.choose (quantile_exists_unique P s hs).exists else 0

theorem inverse_spec (P : HalfLineDensity) (s : ℝ) (hs : 0 ≤ s) :
    0 ≤ inverse P s ∧ cumulative P.p (inverse P s) = s := by
  unfold inverse
  rw [dif_pos hs]
  exact Classical.choose_spec (quantile_exists_unique P s hs).exists

theorem inverse_boundary (P : HalfLineDensity) (n : ℕ) :
    inverse P (n : ℝ) = boundary P n := by
  apply (cumulative_strictMonoOn P).injOn
    (inverse_spec P _ (Nat.cast_nonneg n)).1 (boundary_spec P n).1
  rw [(inverse_spec P _ (Nat.cast_nonneg n)).2,(boundary_spec P n).2]

theorem inverse_mono (P : HalfLineDensity) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    inverse P s ≤ inverse P t := by
  have ht := hs.trans hst
  by_contra! h
  have hh := cumulative_strictMonoOn P (inverse_spec P t ht).1
    (inverse_spec P s hs).1 h
  rw [(inverse_spec P t ht).2,(inverse_spec P s hs).2] at hh
  exact (not_lt_of_ge hst) hh



-- Tower P. VI: transport geometry, first experimental checkpoint.
-- Inherits Tower V's inverse construction and Ruixiang Xu's corrected P20 scope.
theorem tp06_inverse_le_iff (P : HalfLineDensity) (s u : ℝ)
    (hs : 0 ≤ s) (hu : 0 ≤ u) :
    inverse P s ≤ u ↔ s ≤ cumulative P.p u := by
  constructor
  · intro h
    have hm := (cumulative_strictMonoOn P).monotoneOn
      (show inverse P s ∈ Ici (0 : ℝ) from (inverse_spec P s hs).1)
      (show u ∈ Ici (0 : ℝ) from hu) h
    simpa only [(inverse_spec P s hs).2] using hm
  · intro h
    by_contra! hn
    have hm := cumulative_strictMonoOn P
      (show u ∈ Ici (0 : ℝ) from hu)
      (show inverse P s ∈ Ici (0 : ℝ) from (inverse_spec P s hs).1) hn
    rw [(inverse_spec P s hs).2] at hm
    exact (not_lt_of_ge h) hm

theorem tp06_inverse_monotone (P : HalfLineDensity) : Monotone (inverse P) := by
  intro s t hst
  by_cases hs : 0 ≤ s
  · exact inverse_mono P s t hs hst
  · rw [inverse, dif_neg hs]
    by_cases ht : 0 ≤ t
    · exact (inverse_spec P t ht).1
    · rw [inverse, dif_neg ht]

theorem tp06_inverse_measurable (P : HalfLineDensity) : Measurable (inverse P) :=
  (tp06_inverse_monotone P).measurable

theorem tp06_preimage_Iic (P : HalfLineDensity) (a b u : ℝ)
    (ha : 0 ≤ a) (hu : 0 ≤ u) :
    Icc a b ∩ inverse P ⁻¹' Iic u =
      Icc a (min b (cumulative P.p u)) := by
  ext s
  constructor
  · rintro ⟨⟨has, hsb⟩, hsu⟩
    exact ⟨has, le_min hsb ((tp06_inverse_le_iff P s u (ha.trans has) hu).mp hsu)⟩
  · intro h
    exact ⟨⟨h.1, (le_min_iff.mp h.2).1⟩,
      (tp06_inverse_le_iff P s u (ha.trans h.1) hu).mpr (le_min_iff.mp h.2).2⟩

-- TP06 R02: finite transport distribution and integrability under the map.
theorem tp06_map_Iic (P : HalfLineDensity) (a b u : ℝ)
    (ha : 0 ≤ a) (hu : 0 ≤ u) :
    Measure.map (inverse P) (volume.restrict (Icc a b)) (Iic u) =
      ENNReal.ofReal (min b (cumulative P.p u) - a) := by
  rw [Measure.map_apply (tp06_inverse_measurable P) measurableSet_Iic,
    Measure.restrict_apply ((tp06_inverse_measurable P) measurableSet_Iic),
    inter_comm, tp06_preimage_Iic P a b u ha hu, Real.volume_Icc]

theorem tp06_map_integrable_iff (P : HalfLineDensity) (a b : ℝ)
    (g : ℝ → ℝ) (hg : Measurable g) :
    Integrable g (Measure.map (inverse P) (volume.restrict (Icc a b))) ↔
      IntegrableOn (fun s => g (inverse P s)) (Icc a b) volume := by
  exact integrable_map_measure hg.aestronglyMeasurable
    (tp06_inverse_measurable P).aemeasurable

-- R03: density-weighted distribution, including the zero-mass cases.
theorem tp06_density_Iic (P : HalfLineDensity) (l r u : ℝ)
    (hl : 0 ≤ l) (hlr : l ≤ r) :
    ((volume.restrict (Icc l r)).withDensity
      (fun x => ENNReal.ofReal (P.p x))) (Iic u) =
      ENNReal.ofReal (cumulative P.p (max l (min r u)) - cumulative P.p l) := by
  rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  by_cases h : u < l
  · have he : Iic u ∩ Icc l r = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false]
      intro hx
      exact (not_le_of_gt h) (hx.2.1.trans hx.1)
    rw [he]
    simp [max_eq_left (le_trans (min_le_right r u) h.le)]
  · have hlu : l ≤ u := le_of_not_gt h
    have hm : l ≤ min r u := le_min hlr hlu
    have he : Iic u ∩ Icc l r = Icc l (min r u) := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]
      tauto
    rw [he, max_eq_right hm, cumulative_difference P l (min r u) hl hm]
    exact (ofReal_integral_eq_lintegral_ofReal
      (local_integrable_cell P l (min r u) hl hm)
      (by
        filter_upwards [local_positive_cell P l (min r u) hl hm] with x hx
        exact hx.le)).symm

theorem tp06_transport (P : HalfLineDensity) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    Measure.map (inverse P) (volume.restrict (Icc a b)) =
      (volume.restrict (Icc (inverse P a) (inverse P b))).withDensity
        (fun x => ENNReal.ofReal (P.p x)) := by
  have hb := ha.trans hab
  have hl := (inverse_spec P a ha).1
  have hr := (inverse_spec P b hb).1
  have hlr := inverse_mono P a b ha hab
  apply Measure.ext_of_Iic
  intro u
  rw [tp06_density_Iic P _ _ u hl hlr]
  by_cases hu : 0 ≤ u
  · rw [tp06_map_Iic P a b u ha hu]
    have hmono := (cumulative_strictMonoOn P).monotoneOn
    have hmin : cumulative P.p (min (inverse P b) u) =
        min b (cumulative P.p u) := by
      rcases le_total (inverse P b) u with h | h
      · rw [min_eq_left h, (inverse_spec P b hb).2,
          min_eq_left (by simpa only [(inverse_spec P b hb).2] using hmono hr hu h)]
      · rw [min_eq_right h, min_eq_right (by simpa only [(inverse_spec P b hb).2] using hmono hu hr h)]
    have hmax : cumulative P.p (max (inverse P a) (min (inverse P b) u)) =
        max a (min b (cumulative P.p u)) := by
      rcases le_total (inverse P a) (min (inverse P b) u) with h | h
      · rw [max_eq_right h, hmin, max_eq_right (by
          simpa only [(inverse_spec P a ha).2, hmin] using hmono hl (le_min hr hu) h)]
      · rw [max_eq_left h, (inverse_spec P a ha).2, max_eq_left (by
          simpa only [(inverse_spec P a ha).2, hmin] using hmono (le_min hr hu) hl h)]
    rw [hmax, (inverse_spec P a ha).2]
    rcases le_total a (min b (cumulative P.p u)) with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, sub_self, ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr h)]
  · have hneg : u < 0 := lt_of_not_ge hu
    have he : inverse P ⁻¹' Iic u ∩ Icc a b = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false]
      intro hx
      exact (not_le_of_gt hneg) ((inverse_spec P x (ha.trans hx.2.1)).1.trans hx.1)
    rw [Measure.map_apply (tp06_inverse_measurable P) measurableSet_Iic,
      Measure.restrict_apply ((tp06_inverse_measurable P) measurableSet_Iic), he]
    simp [max_eq_left ((min_le_right (inverse P b) u).trans (hneg.le.trans hl))]

private theorem inverse_lower_of_cumulative_le (P : HalfLineDensity)
    (t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hh : cumulative P.p u ≤ t) :
    u ≤ inverse P t := by
  by_contra! hbad
  have hstrict := cumulative_strictMonoOn P
    (show inverse P t ∈ Ici (0 : ℝ) from (inverse_spec P t ht).1)
    (show u ∈ Ici (0 : ℝ) from hu) hbad
  rw [(inverse_spec P t ht).2] at hstrict
  exact (not_lt_of_ge hh) hstrict

private theorem inverse_upper_of_le_cumulative (P : HalfLineDensity)
    (t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hh : t ≤ cumulative P.p u) :
    inverse P t ≤ u := by
  by_contra! hbad
  have hstrict := cumulative_strictMonoOn P
    (show u ∈ Ici (0 : ℝ) from hu)
    (show inverse P t ∈ Ici (0 : ℝ) from (inverse_spec P t ht).1) hbad
  rw [(inverse_spec P t ht).2] at hstrict
  exact (not_lt_of_ge hh) hstrict

private theorem inverse_error_of_brackets (P Q : HalfLineDensity)
    (t l r : ℝ) (ht : 0 ≤ t) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hpl : cumulative P.p l ≤ t) (hpr : t ≤ cumulative P.p r)
    (hql : cumulative Q.p l ≤ t) (hqr : t ≤ cumulative Q.p r) :
    |inverse P t - inverse Q t| ≤ r - l := by
  have hPlo := inverse_lower_of_cumulative_le P t l ht hl hpl
  have hPhi := inverse_upper_of_le_cumulative P t r ht hr hpr
  have hQlo := inverse_lower_of_cumulative_le Q t l ht hl hql
  have hQhi := inverse_upper_of_le_cumulative Q t r ht hr hqr
  rw [abs_le]
  constructor <;> linarith

private theorem inverse_eventually_local (P : ℕ → HalfLineDensity)
    (Q : HalfLineDensity)
    (h : ∀ u : ℝ, 0 ≤ u → Tendsto (fun m => cumulative (P m).p u)
      atTop (𝓝 (cumulative Q.p u)))
    (s e : ℝ) (hs : 0 ≤ s) (he : 0 < e) :
    ∃ U : Set ℝ, IsOpen U ∧ s ∈ U ∧
      (∀ᶠ m in atTop, ∀ t ∈ U, 0 ≤ t →
        |inverse (P m) t - inverse Q t| ≤ e) := by
  classical
  by_cases hs0 : s = 0
  · subst s
    let r : ℝ := e / 2
    have hr : 0 < r := by dsimp [r]; linarith
    have hQr : 0 < cumulative Q.p r := by
      have hh := cumulative_strictMonoOn Q
        (show (0 : ℝ) ∈ Ici 0 by simp)
        (show r ∈ Ici (0 : ℝ) from hr.le) hr
      rw [cumulative_zero] at hh
      exact hh
    let U : Set ℝ := Iio (cumulative Q.p r / 2)
    refine ⟨U, isOpen_Iio, ?_, ?_⟩
    · change (0 : ℝ) < cumulative Q.p r / 2
      linarith
    have hevent := Metric.tendsto_nhds.mp (h r hr.le)
      (cumulative Q.p r / 2) (by linarith)
    filter_upwards [hevent] with m hm
    intro t ht htn
    rw [Real.dist_eq] at hm
    have hPm : cumulative Q.p r / 2 < cumulative (P m).p r := by
      linarith [(abs_lt.mp hm).1]
    have hP0 : cumulative (P m).p 0 ≤ t := by
      rw [cumulative_zero]
      exact htn
    have hQ0 : cumulative Q.p 0 ≤ t := by
      rw [cumulative_zero]
      exact htn
    have hPr : t ≤ cumulative (P m).p r := by
      dsimp [U] at ht
      exact (le_of_lt ht).trans (le_of_lt hPm)
    have hQr' : t ≤ cumulative Q.p r := by
      change t < cumulative Q.p r / 2 at ht
      linarith
    have hb := inverse_error_of_brackets (P m) Q t 0 r
      htn (le_refl 0) hr.le hP0 hPr hQ0 hQr'
    dsimp [r] at hb
    linarith
  · have hsp : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    let x := inverse Q s
    have hx : 0 < x := by
      have hx0 := (inverse_spec Q s hs).1
      by_contra hbad
      have hle : x ≤ 0 := le_of_not_gt hbad
      have hxz : x = 0 := le_antisymm hle hx0
      have heq := (inverse_spec Q s hs).2
      change cumulative Q.p x = s at heq
      rw [hxz, cumulative_zero] at heq
      linarith
    let l := max 0 (x - e/2)
    let r := x + e/2
    have hl : 0 ≤ l := le_max_left _ _
    have hlx : l < x := max_lt hx (by linarith)
    have hxr : x < r := by dsimp [r]; linarith
    have hr : 0 ≤ r := hx.le.trans hxr.le
    have hwidth : r - l ≤ e := by
      have hh : x-e/2 ≤ l := le_max_right _ _
      dsimp [r]
      linarith
    have hxs : cumulative Q.p x = s := (inverse_spec Q s hs).2
    have hQl : cumulative Q.p l < s := by
      have hh := cumulative_strictMonoOn Q
        (show l ∈ Ici (0 : ℝ) from hl)
        (show x ∈ Ici (0 : ℝ) from hx.le) hlx
      rw [hxs] at hh
      exact hh
    have hQr : s < cumulative Q.p r := by
      have hh := cumulative_strictMonoOn Q
        (show x ∈ Ici (0 : ℝ) from hx.le)
        (show r ∈ Ici (0 : ℝ) from hr) hxr
      rw [hxs] at hh
      exact hh
    let a := (cumulative Q.p l + s) / 2
    let b := (cumulative Q.p r + s) / 2
    have hQla : cumulative Q.p l < a := by dsimp [a]; linarith
    have has : a < s := by dsimp [a]; linarith
    have hsb : s < b := by dsimp [b]; linarith
    have hbQr : b < cumulative Q.p r := by dsimp [b]; linarith
    let U : Set ℝ := Ioo a b
    refine ⟨U, isOpen_Ioo, ⟨has, hsb⟩, ?_⟩
    have heventL := Metric.tendsto_nhds.mp (h l hl)
      (a - cumulative Q.p l) (sub_pos.mpr hQla)
    have heventR := Metric.tendsto_nhds.mp (h r hr)
      (cumulative Q.p r - b) (sub_pos.mpr hbQr)
    filter_upwards [heventL, heventR] with m hmL hmR
    intro t ht htn
    rw [Real.dist_eq] at hmL hmR
    have hPl : cumulative (P m).p l < a := by
      linarith [(abs_lt.mp hmL).2]
    have hPr : b < cumulative (P m).p r := by
      linarith [(abs_lt.mp hmR).1]
    have hptl : cumulative (P m).p l ≤ t := (le_of_lt hPl).trans ht.1.le
    have hptr : t ≤ cumulative (P m).p r := ht.2.le.trans hPr.le
    have hqtl : cumulative Q.p l ≤ t := hQla.le.trans ht.1.le
    have hqtr : t ≤ cumulative Q.p r := ht.2.le.trans hbQr.le
    exact (inverse_error_of_brackets (P m) Q t l r
      htn hl hr hptl hptr hqtl hqtr).trans hwidth

theorem inverse_uniform_from_cumulative (P : ℕ → HalfLineDensity)
    (Q : HalfLineDensity)
    (h : ∀ u : ℝ, 0 ≤ u → Tendsto (fun m => cumulative (P m).p u)
      atTop (𝓝 (cumulative Q.p u))) :
    ∀ n : ℕ, ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ m ≥ N,
      ∀ s ∈ Icc (n : ℝ) ((n : ℝ)+1),
        |inverse (P m) s - inverse Q s| ≤ e := by
  classical
  intro n e he
  let K : Set ℝ := Icc (n : ℝ) ((n : ℝ)+1)
  have hK : IsCompact K := isCompact_Icc
  let V : K → Set ℝ := fun z =>
    Classical.choose (inverse_eventually_local P Q h z.1 e
      (le_trans (Nat.cast_nonneg n) z.2.1) he)
  have hV : ∀ z : K, IsOpen (V z) ∧ z.1 ∈ V z ∧
      (∀ᶠ m in atTop, ∀ t ∈ V z, 0 ≤ t →
        |inverse (P m) t - inverse Q t| ≤ e) := by
    intro z
    exact Classical.choose_spec (inverse_eventually_local P Q h z.1 e
      (le_trans (Nat.cast_nonneg n) z.2.1) he)
  obtain ⟨S,hS⟩ := hK.elim_finite_subcover V (fun z => (hV z).1) (by
    intro s hs
    exact Set.mem_iUnion.mpr ⟨⟨s,hs⟩,(hV ⟨s,hs⟩).2.1⟩)
  have hpoint : ∀ z : K, ∃ N : ℕ, ∀ m ≥ N, ∀ t ∈ V z,
      0 ≤ t → |inverse (P m) t - inverse Q t| ≤ e := by
    intro z
    exact Filter.eventually_atTop.mp (hV z).2.2
  choose N hN using hpoint
  refine ⟨S.sup N, ?_⟩
  intro m hm t ht
  obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (hS ht)
  obtain ⟨hzS,htV⟩ := Set.mem_iUnion.mp hz
  exact hN z m ((Finset.le_sup (f := N) hzS).trans hm) t htV
    (le_trans (Nat.cast_nonneg n) ht.1)

theorem inverse_holder_sq (P : HalfLineDensity)
    (hi : IntegrableOn (fun x => (P.p x)⁻¹) (Ici 0) volume)
    (hpos : ∀ᵐ x ∂μh, 0 < P.p x)
    (B2 : ℝ) (hB : (∫ x in Ici (0 : ℝ), (P.p x)⁻¹ ∂volume) ≤ B2)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    (inverse P t-inverse P s)^2 ≤ (t-s)*B2 := by
  let l := inverse P s
  let r := inverse P t
  have hl : 0 ≤ l := (inverse_spec P s hs).1
  have hlr : l ≤ r := inverse_mono P s t hs hst
  have hsub : Icc l r ⊆ Ici (0 : ℝ) := fun _ hx => hl.trans hx.1
  have hc := reciprocal_cauchy_schwarz ((volume : Measure ℝ).restrict (Icc l r))
    P.p (local_positive_cell P l r hl hlr) (local_integrable_cell P l r hl hlr)
    (hi.mono_set hsub)
  rw [volume_cell_width l r hlr] at hc
  change (r-l)^2 ≤ (∫ x in Icc l r, P.p x ∂volume)*
    (∫ x in Icc l r, (P.p x)⁻¹ ∂volume) at hc
  have hm := cumulative_difference P l r hl hlr
  change cumulative P.p (inverse P t)-cumulative P.p (inverse P s) = _ at hm
  rw [(inverse_spec P t (hs.trans hst)).2,(inverse_spec P s hs).2] at hm
  rw [← hm] at hc
  have hcost := integral_subset_nonneg (fun x => (P.p x)⁻¹)
    (Icc l r) (Ici 0) measurableSet_Icc measurableSet_Ici hsub hi
    (hpos.mono (fun _ hx => inv_nonneg.mpr hx.le))
  exact hc.trans (mul_le_mul_of_nonneg_left (hcost.trans hB) (sub_nonneg.mpr hst))

-- Supporting classical interfaces, not assumptions of the desired variance bound.
-- Substitution for integrable functions against p du, and inverse derivative a.e.
def Substitution (P : HalfLineDensity) : Prop :=
  ∀ (s t : ℝ), 0 ≤ s → s ≤ t → ∀ g : ℝ → ℝ,
    IntegrableOn (fun u => P.p u*g u) (Icc (inverse P s) (inverse P t)) volume →
    IntegrableOn (fun x => g (inverse P x)) (Icc s t) volume ∧
    (∫ x in Icc s t, g (inverse P x) ∂volume) =
      ∫ u in Icc (inverse P s) (inverse P t), P.p u*g u ∂volume

def InverseDerivative (P : HalfLineDensity) : Prop :=
  ∀ᵐ x ∂μh, deriv (inverse P) x = (P.p (inverse P x))⁻¹

-- AC represented by the fundamental theorem on every subinterval.
def UnitPoincare : Prop :=
  ∀ (q : ℝ → ℝ) (n : ℕ),
    IntegrableOn (deriv q) (Icc (n : ℝ) ((n : ℝ)+1)) volume →
    IntegrableOn (fun x => (deriv q x)^2) (Icc (n : ℝ) ((n : ℝ)+1)) volume →
    (∀ s t : ℝ, (n : ℝ) ≤ s → s ≤ t → t ≤ (n : ℝ)+1 →
      q t-q s = ∫ x in Icc s t, deriv q x ∂volume) →
    (∫ x in Icc (n : ℝ) ((n : ℝ)+1),
      (q x-(∫ y in Icc (n : ℝ) ((n : ℝ)+1), q y ∂volume))^2 ∂volume)
      ≤ (∫ x in Icc (n : ℝ) ((n : ℝ)+1), (deriv q x)^2 ∂volume)/Real.pi^2

theorem squared_jacobian (P : HalfLineDensity) (hsub : Substitution P)
    (hd : InverseDerivative P)
    (hi : IntegrableOn (fun x => (P.p x)⁻¹) (Ici 0) volume)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    (∫ x in Icc s t, (deriv (inverse P) x)^2 ∂volume) =
      ∫ u in Icc (inverse P s) (inverse P t), (P.p u)⁻¹ ∂volume := by
  let I := Icc (inverse P s) (inverse P t)
  have hI : I ⊆ Ici (0 : ℝ) := fun _ hx => (inverse_spec P s hs).1.trans hx.1
  have he : (fun u => P.p u*((P.p u)⁻¹)^2) =ᵐ[(volume : Measure ℝ).restrict I]
      (fun u => (P.p u)⁻¹) := by
    filter_upwards [local_positive_cell P _ _ (inverse_spec P s hs).1
      (inverse_mono P s t hs hst)] with u hu
    field_simp [ne_of_gt hu] <;> ring
  have hg := (hi.mono_set hI).congr he.symm
  have hchange := (hsub s t hs hst (fun u => ((P.p u)⁻¹)^2) hg).2
  calc
    _ = ∫ x in Icc s t, ((P.p (inverse P x))⁻¹)^2 ∂volume := by
      apply integral_congr_ae
      filter_upwards [ae_mono (Measure.restrict_mono
        (show Icc s t ⊆ Ici (0 : ℝ) from fun _ hx => hs.trans hx.1) le_rfl) hd] with x hx
      rw [hx]
    _ = ∫ u in I, P.p u*((P.p u)⁻¹)^2 ∂volume := hchange
    _ = _ := integral_congr_ae he

-- Algebraic assembly of both compensation constants from the inherited
-- Taylor and variance estimates and the separately supplied Poincare theorem.
theorem both_constants (a V D ell C : ℝ) (hC : 0 ≤ C)
    (ht : |a| ≤ C/2*V) (hv : V ≤ ell^2/4)
    (hp : V ≤ D/Real.pi^2) :
    |a| ≤ min (C/8*ell^2) (C/(2*Real.pi^2)*D) := by
  apply le_min
  · calc
      _ ≤ C/2*(ell^2/4) := ht.trans (mul_le_mul_of_nonneg_left hv (by positivity))
      _ = _ := by ring
  · calc
      _ ≤ C/2*(D/Real.pi^2) := ht.trans (mul_le_mul_of_nonneg_left hp (by positivity))
      _ = _ := by ring

end
end MacM.EMB.C01

namespace MacM.EMB.C01
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal
open Wariorge.CellMeasure Wariorge.CellTaylor Wariorge.ReciprocalWidth
  Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.CellResponse
  Wariorge.ContinuityThermalOutput Wariorge.WeakStarFixedPoint

theorem thermal_to_local (U : ℝ → ℝ) (a β R : ℝ)
    (h : IntegrableOn (fun x => U x*Real.exp (-β*(a+x^2))) (Ici 0) volume) :
    IntegrableOn U (Icc 0 R) volume := by
  have hi := h.mono_set (show Icc (0:ℝ) R ⊆ Ici 0 from fun _ hx => hx.1)
  have hc : Continuous (fun x : ℝ => Real.exp (β*(a+x^2))) := by fun_prop
  have hh := local_mul_continuous _ _ R hi hc
  apply hh.congr
  filter_upwards [] with x
  rw [mul_assoc,← Real.exp_add]
  simp

-- Standard inverse AC interface, in integral form, for the actual inverse.
def InverseAC (P : HalfLineDensity) : Prop :=
  (∀ n : ℕ, IntegrableOn (deriv (inverse P)) (Icc (n : ℝ) ((n : ℝ)+1)) volume) ∧
  (∀ s t : ℝ, 0 ≤ s → s ≤ t →
    inverse P t-inverse P s = ∫ x in Icc s t, deriv (inverse P) x ∂volume)

theorem squared_jacobian_integrable (P : HalfLineDensity) (hsub : Substitution P)
    (hd : InverseDerivative P)
    (hi : IntegrableOn (fun x => (P.p x)⁻¹) (Ici 0) volume)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    IntegrableOn (fun x => (deriv (inverse P) x)^2) (Icc s t) volume := by
  let I := Icc (inverse P s) (inverse P t)
  have hI : I ⊆ Ici (0 : ℝ) := fun _ hx => (inverse_spec P s hs).1.trans hx.1
  have he : (fun u => P.p u*((P.p u)⁻¹)^2) =ᵐ[(volume : Measure ℝ).restrict I]
      (fun u => (P.p u)⁻¹) := by
    filter_upwards [local_positive_cell P _ _ (inverse_spec P s hs).1
      (inverse_mono P s t hs hst)] with u hu
    field_simp [ne_of_gt hu] <;> ring
  have hg := (hi.mono_set hI).congr he.symm
  apply (hsub s t hs hst (fun u => ((P.p u)⁻¹)^2) hg).1.congr
  filter_upwards [ae_mono (Measure.restrict_mono
    (show Icc s t ⊆ Ici (0 : ℝ) from fun _ hx => hs.trans hx.1) le_rfl) hd] with x hx
  rw [hx]

theorem actual_cell_poincare (P : HalfLineDensity) (hr : ReciprocalLocal P)
    (hi : IntegrableOn (fun x => (P.p x)⁻¹) (Ici 0) volume)
    (hs : Substitution P) (hd : InverseDerivative P) (ha : InverseAC P)
    (hp : UnitPoincare) (n : ℕ) :
    (∫ u, (u-mean (quantileCell P hr n).measure)^2 ∂(quantileCell P hr n).measure)
      ≤ (∫ u in Icc (boundary P n) (boundary P (n+1)), (P.p u)⁻¹ ∂volume)/Real.pi^2 := by
  let c := quantileCell P hr n
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn1 : (n : ℝ) ≤ (n : ℝ)+1 := by linarith
  have hb1 : inverse P ((n : ℝ)+1) = boundary P (n+1) := by
    simpa only [Nat.cast_add,Nat.cast_one] using inverse_boundary P (n+1)
  have hends : Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1)) =
      Icc c.l c.r := by rw [inverse_boundary,hb1]; rfl
  have hfirst : IntegrableOn (fun u => P.p u*u)
      (Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1))) volume := by
    rw [hends]
    exact (density_integrable_iff c (fun u => u)).mp
      (bounded_moments_integrable c.measure c.l c.r (density_measure_support c)).1
  have hm := (hs (n : ℝ) ((n : ℝ)+1) hn hn1 (fun u => u) hfirst).2
  rw [hends] at hm
  have hmean : (∫ x in Icc (n : ℝ) ((n : ℝ)+1), inverse P x ∂volume) = mean c.measure :=
    hm.trans (barycenter_formula c).symm
  have hsecond : IntegrableOn (fun u => P.p u*(u-mean c.measure)^2)
      (Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1))) volume := by
    rw [hends]
    exact (density_integrable_iff c (fun u => (u-mean c.measure)^2)).mp
      (centered_square_integrable c.measure c.l c.r (mean c.measure) (density_measure_support c))
  have hv := (hs (n : ℝ) ((n : ℝ)+1) hn hn1 (fun u => (u-mean c.measure)^2) hsecond).2
  rw [hends] at hv
  have hpi := hp (inverse P) n (ha.1 n)
    (squared_jacobian_integrable P hs hd hi _ _ hn hn1)
    (fun s t hns hst _ => ha.2 s t (hn.trans hns) hst)
  rw [hmean,hv,squared_jacobian P hs hd hi _ _ hn hn1,hends] at hpi
  change (∫ u, (u-mean c.measure)^2 ∂c.measure) ≤ _
  rw [density_integral]
  exact hpi

end
end MacM.EMB.C01

namespace MacM.EMB.C02
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal
open Wariorge.CellMeasure Wariorge.Quantile Wariorge.QuantilePopulation
  Wariorge.UniformGlobalResponse Wariorge.InfiniteCellAssembly
  Wariorge.WeakStarFixedPoint
open MacM.EMB.C01 MacM.ST.M03

variable {J X : Type*}

structure Inputs (J X : Type*) where
  L : J → ℝ → ℝ
  U : J → ℝ → ℝ
  p : X → J → ℝ → ℝ
  Lmeas : ∀ j : J, Measurable (L j)
  pmeas : ∀ (f : X) (j : J), Measurable (p f j)
  lower : ∀ j : J, ∀ᵐ u : ℝ ∂μh, 0 < L j u ∧ L j u ≤ U j u
  bounds : ∀ (f : X) (j : J), ∀ᵐ u : ℝ ∂μh, L j u ≤ p f j u ∧ p f j u ≤ U j u
  upperLocal : ∀ (j : J) (R : ℝ), 0 ≤ R → IntegrableOn (U j) (Icc 0 R) volume
  recInt : ∀ j : J, IntegrableOn (fun u => (L j u)⁻¹) (Ici 0) volume
  recSum : Summable (fun j => ∫ u in Ioi (0 : ℝ), (L j u)⁻¹ ∂volume)

theorem local_of_envelope (p U : ℝ → ℝ) (hm : Measurable p)
    (hU : ∀ R, 0 ≤ R → IntegrableOn U (Icc 0 R) volume)
    (hb : ∀ᵐ u ∂μh, 0 ≤ p u ∧ p u ≤ U u)
    (R : ℝ) (hR : 0 ≤ R) : IntegrableOn p (Icc 0 R) volume := by
  apply (hU R hR).mono' hm.aestronglyMeasurable
  filter_upwards [ae_mono (local_measure_le R) hb] with u hu
  rw [Real.norm_eq_abs,abs_of_nonneg hu.1]
  exact hu.2

def lowerDensity (D : Inputs J X) (j : J) : HalfLineDensity :=
  weakDensity (D.L j)
    (local_of_envelope _ _ (D.Lmeas j) (D.upperLocal j)
      ((D.lower j).mono (fun _ h => ⟨h.1.le,h.2⟩)))
    ((D.lower j).mono (fun _ h => h.1)) (D.recInt j)

theorem pBounds (D : Inputs J X) (f : X) (j : J) :
    ∀ᵐ u ∂μh, 0 < D.p f j u ∧ D.p f j u ≤ D.U j u := by
  filter_upwards [D.lower j,D.bounds f j] with u hl hp
  exact ⟨hl.1.trans_le hp.1,hp.2⟩

theorem pRec (D : Inputs J X) (f : X) (j : J) :
    IntegrableOn (fun u => (D.p f j u)⁻¹) (Ici 0) volume := by
  apply reciprocal_from_lower _ _ (D.pmeas f j) (D.recInt j)
  filter_upwards [D.lower j,D.bounds f j] with u hl hp
  exact ⟨hl.1,hp.1⟩

def provisional (D : Inputs J X) (f : X) (j : J) : HalfLineDensity :=
  weakDensity (D.p f j)
    (local_of_envelope _ _ (D.pmeas f j) (D.upperLocal j)
      ((pBounds D f j).mono (fun _ h => ⟨h.1.le,h.2⟩)))
    ((pBounds D f j).mono (fun _ h => h.1)) (pRec D f j)

def band (D : Inputs J X) : DensityBand J X where
  p := provisional D
  local_rec := fun f j R _ => (pRec D f j).mono_set (fun _ h => h.1)
  ref := lowerDensity D
  g := fun j u => (D.L j u)⁻¹
  q := D.U
  measurable_p := D.pmeas
  reciprocal_integrable := D.recInt
  reciprocal_nonnegative := fun j => (D.lower j).mono (fun _ h => inv_nonneg.mpr h.1.le)
  reciprocal_envelope := fun f j => by
    filter_upwards [D.lower j,D.bounds f j] with u hl hp
    exact ⟨inv_nonneg.mpr (hl.1.trans_le hp.1).le,
      by simpa only [one_div] using one_div_le_one_div_of_le hl.1 hp.1⟩
  upper_local := D.upperLocal
  upper_envelope := fun f j => (pBounds D f j).mono (fun _ h => ⟨h.1.le,h.2⟩)
  budget_summable := D.recSum

-- Use the same kernel with a positive bookkeeping curvature when C=0.
-- The actual response is independent of that bookkeeping constant.
structure Kernels (J : Type*) where
  C : ℝ
  nonneg : 0 ≤ C
  k : J → J → ℝ → ℝ → ℝ
  k1 : J → J → ℝ → ℝ → ℝ
  k2 : J → J → ℝ → ℝ → ℝ
  joint : ∀ i j : J, Measurable (fun z : ℝ × ℝ => k i j z.1 z.2)
  good : ∀ i j : J, ∀ᵐ v : ℝ ∂μh,
    (∀ u : ℝ, 0 < u → HasDerivAt (k i j v) (k1 i j v u) u) ∧
    (∀ u : ℝ, 0 < u → HasDerivAt (k1 i j v) (k2 i j v u) u) ∧
    (∀ u : ℝ, 0 < u → |k2 i j v u| ≤ C)

def positiveWrapper (K : Kernels J) : KernelInputs J where
  C := if K.C = 0 then 1 else K.C
  C_pos := by
    split_ifs with h
    · norm_num
    · exact lt_of_le_of_ne K.nonneg (Ne.symm h)
  k := K.k
  k1 := K.k1
  k2 := K.k2
  joint := K.joint
  slice_good := fun i j => by
    filter_upwards [K.good i j] with v hv
    refine ⟨hv.1,hv.2.1,fun u hu => (hv.2.2 u hu).trans ?_⟩
    split_ifs with h
    · rw [h]; norm_num
    · exact le_rfl

theorem zero_terms [Countable J] (D : Inputs J X) (K : Kernels J)
    (hz : K.C = 0) (i : J) :
    ∀ᵐ v ∂μh, ∀ f : X, ∀ a : J × ℕ,
      term (band D) (positiveWrapper K) f i v a = 0 := by
  filter_upwards [ae_all_iff.2 (K.good i)] with v hv
  intro f a
  have h := positive_cell_taylor (band D) f a.1 a.2 (K.k i a.1 v)
    (K.k1 i a.1 v) (K.k2 i a.1 v) K.C K.nonneg
    (kernel_slice_measurable (positiveWrapper K) i a.1 v)
    (hv a.1).1 (hv a.1).2.1 (hv a.1).2.2
  rw [hz,zero_div,zero_mul] at h
  exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

theorem exact_budget [Countable J] (D : Inputs J X) (K : Kernels J) (i : J) :
    ∀ᵐ v ∂μh, ∀ f : X,
      Summable (fun a => |term (band D) (positiveWrapper K) f i v a|) ∧
      (∑' a, |term (band D) (positiveWrapper K) f i v a|)
        ≤ (K.C/8)*(∑' j, budget (band D) j) := by
  by_cases hz : K.C = 0
  · filter_upwards [zero_terms D K hz i] with v hv
    intro f
    simp [hv f,hz]
    exact summable_zero
  · filter_upwards [absolute_budget (band D) (positiveWrapper K) i] with v hv
    intro f
    simpa [epsilon,positiveWrapper,hz] using hv f

theorem common_tail [Countable J] [DecidableEq J] (D : Inputs J X)
    (K : Kernels J) (η : ℝ) (hη : 0 < η) :
    ∃ S : Finset (J × ℕ), ∀ i : J, ∀ᵐ v ∂μh, ∀ f : X,
      Summable (fun a => if a ∈ S then 0 else |term (band D) (positiveWrapper K) f i v a|) ∧
      (∑' a, if a ∈ S then 0 else |term (band D) (positiveWrapper K) f i v a|) ≤ η/2 :=
  uniform_absolute_tail (band D) (positiveWrapper K) η hη

theorem response_measurable [Countable J] (D : Inputs J X) (K : Kernels J)
    (f : X) (i : J) : AEMeasurable (Phi (band D) (positiveWrapper K) f i) μh :=
  Phi_aemeasurable _ _ _ _

theorem response_bound [Countable J] (D : Inputs J X) (K : Kernels J)
    (hb : (K.C/8)*(∑' j, budget (band D) j) ≤ 1) (i : J) :
    ∀ᵐ v ∂μh, ∀ f : X, |Phi (band D) (positiveWrapper K) f i v| ≤ 1 := by
  filter_upwards [exact_budget D K i] with v hv
  intro f
  exact ((Wariorge.ResponseContinuityAssembly.signed_sum_abs_bound _ (hv f).1).trans (hv f).2).trans hb

end
end MacM.EMB.C02

namespace MacM.EMB.C02.Hilbert
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.ST.M03
variable {J : Type*} [MeasurableSpace J]

def baseMeasure : Measure (J × ℝ) := Measure.count.prod μh

theorem tp07_baseMeasure_rows :
    (baseMeasure : Measure (J × ℝ)) =
      Measure.sum (fun j : J =>
        Measure.map (Prod.mk j) μh) := by
  letI : SFinite μh := by
    unfold μh
    infer_instance
  unfold baseMeasure Measure.count
  rw [Measure.prod_sum_left]
  simp only [Measure.dirac_prod]

def weight (W : J → ℝ → ℝ) (E : J → ℝ → ℝ) (β : ℝ)
    (z : J × ℝ) : ℝ≥0∞ := ENNReal.ofReal (W z.1 z.2 * Real.exp (-β*E z.1 z.2))

def weighted (W E : J → ℝ → ℝ) (β : ℝ) : Measure (J × ℝ) :=
  (baseMeasure : Measure (J × ℝ)).withDensity (weight W E β)

theorem weighted_finite (W E : J → ℝ → ℝ) (β : ℝ)
    (hm : Measurable (weight W E β))
    (hf : (∫⁻ z, weight W E β z ∂(baseMeasure : Measure (J × ℝ))) < ⊤) :
    IsFiniteMeasure (weighted W E β) := by
  constructor
  unfold weighted
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact hf

theorem weighted_ae (W E : J → ℝ → ℝ) (β : ℝ)
    (hm : Measurable (weight W E β))
    (hp : ∀ᵐ z ∂(baseMeasure : Measure (J × ℝ)), 0 < W z.1 z.2)
    (P : J × ℝ → Prop) :
    (∀ᵐ z ∂weighted W E β, P z) ↔ ∀ᵐ z ∂(baseMeasure : Measure (J × ℝ)), P z := by
  unfold weighted
  rw [ae_withDensity_iff hm]
  constructor
  · intro h
    filter_upwards [h,hp] with z hz hw
    apply hz
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (mul_pos hw (Real.exp_pos _)))
  · intro h
    exact h.mono (fun _ hz _ => hz)

variable {Ω : Type*} [MeasurableSpace Ω]
abbrev H (μ : Measure Ω) := Lp ℝ 2 μ

def region (μ : Measure Ω) : Set (H μ) :=
  {f | ∀ᵐ z ∂μ, |f z| ≤ 1}

theorem region_nonempty (μ : Measure Ω) : (region μ).Nonempty := by
  refine ⟨0,?_⟩
  change ∀ᵐ z ∂μ, |(0 : H μ) z| ≤ 1
  filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ)] with z hz
  rw [hz]; norm_num

theorem region_convex (μ : Measure Ω) : Convex ℝ (region μ) := by
  intro f hf g hg a b ha hb hab
  change ∀ᵐ z ∂μ, |(a • f+b • g) z| ≤ 1
  filter_upwards [Lp.coeFn_add (a • f) (b • g), Lp.coeFn_smul a f,
    Lp.coeFn_smul b g,hf,hg] with z hsum hfa hgb h1 h2
  change (a • f+b • g) z = (a • f) z+(b • g) z at hsum
  change (a • f) z = a*f z at hfa
  change (b • g) z = b*g z at hgb
  rw [hsum,hfa,hgb]
  calc
    _ ≤ |a*f z|+|b*g z| := abs_add_le _ _
    _ ≤ a*1+b*1 := by
      rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
      exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    _ = 1 := by linarith

theorem region_norm_bound (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : H μ) (hf : f ∈ region μ) :
    ‖f‖ ≤ measureUnivNNReal μ ^ ((2 : ℝ≥0∞).toReal)⁻¹ * (1 : ℝ) := by
  apply Lp.norm_le_of_ae_bound (by norm_num)
  change ∀ᵐ z ∂μ, |f z| ≤ 1 at hf
  exact hf.mono (fun _ h => by simpa only [Real.norm_eq_abs] using h)

-- Classical L2 subsequence theorem, isolated rather than assuming closedness.
def AESubsequence (μ : Measure Ω) : Prop :=
  ∀ (f : ℕ → H μ) (g : H μ), Tendsto f atTop (𝓝 g) →
    ∃ n : ℕ → ℕ, StrictMono n ∧
      ∀ᵐ z ∂μ, Tendsto (fun k => f (n k) z) atTop (𝓝 (g z))

theorem tp08_aeSubsequence_proved (μ : Measure Ω) : AESubsequence μ := by
  intro f g h
  exact (MeasureTheory.tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae

set_option synthInstance.maxHeartbeats 200000 in
theorem region_closed (μ : Measure Ω) (hs : AESubsequence μ) :
    IsClosed (region μ) := by
  apply IsSeqClosed.isClosed
  intro f g hf ht
  obtain ⟨n,hn,hlim⟩ := hs f g ht
  have hall : ∀ᵐ z ∂μ, ∀ k : ℕ, |f (n k) z| ≤ 1 :=
    ae_all_iff.2 (fun k => hf (n k))
  filter_upwards [hall,hlim] with z hz hlimz
  exact le_of_tendsto hlimz.abs (Eventually.of_forall hz)

def encodeBounded (μ : Measure Ω) [IsFiniteMeasure μ]
    (g : Ω → ℝ) (hm : AEStronglyMeasurable g μ)
    (hb : ∀ᵐ z ∂μ, |g z| ≤ 1) : H μ :=
  (MemLp.of_bound hm 1 (hb.mono (fun _ h => by simpa only [Real.norm_eq_abs] using h))).toLp g

theorem encodeBounded_ae (μ : Measure Ω) [IsFiniteMeasure μ]
    (g : Ω → ℝ) (hm : AEStronglyMeasurable g μ)
    (hb : ∀ᵐ z ∂μ, |g z| ≤ 1) :
    encodeBounded μ g hm hb =ᵐ[μ] g :=
  MemLp.coeFn_toLp _

theorem encodeBounded_mem (μ : Measure Ω) [IsFiniteMeasure μ]
    (g : Ω → ℝ) (hm : AEStronglyMeasurable g μ)
    (hb : ∀ᵐ z ∂μ, |g z| ≤ 1) :
    encodeBounded μ g hm hb ∈ region μ := by
  filter_upwards [encodeBounded_ae μ g hm hb,hb] with z hz h
  rw [hz]; exact h

-- Countable disjoint-union AE and measurability interfaces. These are
-- standard measure-space facts, not response or admissibility assumptions.
def RowAE (μ : Measure (J × ℝ)) : Prop :=
  ∀ P : J × ℝ → Prop, (∀ᵐ z ∂μ, P z) ↔ ∀ j, ∀ᵐ u ∂μh, P (j,u)

theorem tp07_rowAE_proved [Countable J] :
    RowAE (baseMeasure : Measure (J × ℝ)) := by
  intro P
  rw [tp07_baseMeasure_rows, Measure.ae_sum_iff]
  constructor
  · intro h j
    exact ae_of_ae_map measurable_prodMk_left.aemeasurable (h j)
  · intro h
    have hall : ∀ᵐ u ∂μh, ∀ j, P (j,u) := ae_all_iff.mpr h
    let N : Set ℝ := {u | ¬ ∀ j, P (j,u)}
    have hN : μh N = 0 := ae_iff.mp hall
    let M := toMeasurable μh N
    have hM : μh M = 0 := (measure_toMeasurable N).trans hN
    have hm : MeasurableSet M := measurableSet_toMeasurable μh N
    have hsub : N ⊆ M := subset_toMeasurable μh N
    have hae : ∀ᵐ u ∂μh, u ∉ M := by
      rw [ae_iff]
      simpa only [not_not, Set.setOf_mem_eq] using hM
    intro j
    have hc : MeasurableSet {z : J × ℝ | z.2 ∉ M} :=
      measurable_snd hm.compl
    have ht : ∀ᵐ z ∂Measure.map (Prod.mk j) μh, z.2 ∉ M :=
      (ae_map_iff measurable_prodMk_left.aemeasurable hc).2 hae
    filter_upwards [ht] with z hz
    by_contra hn
    apply hz
    apply hsub
    intro hp
    exact hn (hp z.1)

def RowMeas (μ : Measure (J × ℝ)) : Prop :=
  ∀ g : J × ℝ → ℝ, (∀ j, AEMeasurable (fun u => g (j,u)) μh) →
    AEStronglyMeasurable g μ

theorem tp07_rowMeas_proved [Countable J] [MeasurableSingletonClass J]
    (μ : Measure (J × ℝ)) (ha : RowAE μ) : RowMeas μ := by
  classical
  intro g hg
  let G : J × ℝ → ℝ := fun z => (hg z.1).mk (fun u => g (z.1,u)) z.2
  have hG : Measurable G := by
    intro B hB
    have he : G ⁻¹' B = ⋃ j : J, ({j} : Set J) ×ˢ
        ((hg j).mk (fun u => g (j,u)) ⁻¹' B) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
      constructor
      · intro hz
        exact ⟨z.1, rfl, hz⟩
      · rintro ⟨j, hj, hz⟩
        subst j
        exact hz
    rw [he]
    exact MeasurableSet.iUnion (fun j =>
      (measurableSet_singleton j).prod ((hg j).measurable_mk hB))
  have hEq : g =ᵐ[μ] G := (ha _).2 (fun j => (hg j).ae_eq_mk)
  exact hG.stronglyMeasurable.aestronglyMeasurable.congr hEq.symm

def responseFunction (μ : Measure (J × ℝ))
    (D : Inputs J (region μ)) (K : Kernels J) (f : region μ) (z : J × ℝ) : ℝ :=
  Phi (band D) (positiveWrapper K) f z.1 z.2

theorem responseFunction_bound [Countable J] (μ : Measure (J × ℝ))
    (ha : RowAE μ) (D : Inputs J (region μ)) (K : Kernels J)
    (hb : (K.C/8)*(∑' j, budget (band D) j) ≤ 1) (f : region μ) :
    ∀ᵐ z ∂μ, |responseFunction μ D K f z| ≤ 1 := by
  apply (ha _).2
  intro j
  exact (response_bound D K hb j).mono (fun _ h => h f)

theorem responseFunction_meas [Countable J] (μ : Measure (J × ℝ))
    (hm : RowMeas μ) (D : Inputs J (region μ)) (K : Kernels J) (f : region μ) :
    AEStronglyMeasurable (responseFunction μ D K f) μ :=
  hm _ (fun j => response_measurable D K f j)

def hilbertMap [Countable J] (μ : Measure (J × ℝ)) [IsFiniteMeasure μ]
    (ha : RowAE μ) (hm : RowMeas μ) (D : Inputs J (region μ)) (K : Kernels J)
    (hb : (K.C/8)*(∑' j, budget (band D) j) ≤ 1) (f : region μ) : region μ :=
  ⟨encodeBounded μ (responseFunction μ D K f)
    (responseFunction_meas μ hm D K f) (responseFunction_bound μ ha D K hb f),
    encodeBounded_mem μ _ _ _⟩

theorem hilbertMap_ae [Countable J] (μ : Measure (J × ℝ)) [IsFiniteMeasure μ]
    (ha : RowAE μ) (hm : RowMeas μ) (D : Inputs J (region μ)) (K : Kernels J)
    (hb : (K.C/8)*(∑' j, budget (band D) j) ≤ 1) (f : region μ) :
    (fun z => (hilbertMap μ ha hm D K hb f).val z) =ᵐ[μ] responseFunction μ D K f :=
  encodeBounded_ae μ (responseFunction μ D K f)
    (responseFunction_meas μ hm D K f) (responseFunction_bound μ ha D K hb f)

end
end MacM.EMB.C02.Hilbert

namespace MacM.EMB.C02.Hilbert
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.ST.M03
variable {J : Type*} [MeasurableSpace J]

-- Standard counting-measure Tonelli interface, not a finiteness premise.
def RowTonelli : Prop :=
  ∀ g : J × ℝ → ℝ≥0∞, Measurable g →
    (∫⁻ z, g z ∂(baseMeasure : Measure (J × ℝ))) =
      ∑' j, ∫⁻ u, g (j,u) ∂μh

theorem tp07_rowTonelli_proved :
    RowTonelli (J := J) := by
  intro g hg
  rw [tp07_baseMeasure_rows]
  rw [lintegral_sum_measure]
  apply tsum_congr
  intro j
  exact lintegral_map hg measurable_prodMk_left

theorem finite_from_rows (W E : J → ℝ → ℝ) (β : ℝ)
    (ht : RowTonelli (J := J)) (hm : Measurable (weight W E β))
    (hs : (∑' j, ∫⁻ u, weight W E β (j,u) ∂μh) < ⊤) :
    IsFiniteMeasure (weighted W E β) := by
  apply weighted_finite W E β hm
  rw [ht _ hm]
  exact hs

theorem weighted_rows (W E : J → ℝ → ℝ) (β : ℝ)
    (hm : Measurable (weight W E β))
    (ha : RowAE (baseMeasure : Measure (J × ℝ)))
    (hp : ∀ j, ∀ᵐ u ∂μh, 0 < W j u) :
    RowAE (weighted W E β) := by
  intro P
  exact (weighted_ae W E β hm ((ha _).2 hp) P).trans (ha P)

def representative (μ : Measure (J × ℝ)) (f : region μ) : J × ℝ → ℝ :=
  (Lp.aestronglyMeasurable f.val).aemeasurable.mk (fun z => f.val z)

theorem representative_measurable (μ : Measure (J × ℝ)) (f : region μ) :
    Measurable (representative μ f) :=
  (Lp.aestronglyMeasurable f.val).aemeasurable.measurable_mk

theorem representative_ae (μ : Measure (J × ℝ)) (f : region μ) :
    (fun z => f.val z) =ᵐ[μ] representative μ f :=
  (Lp.aestronglyMeasurable f.val).aemeasurable.ae_eq_mk

theorem representative_row_bound (μ : Measure (J × ℝ)) (ha : RowAE μ)
    (f : region μ) (j : J) :
    ∀ᵐ u ∂μh, |representative μ f (j,u)| ≤ 1 := by
  have hglobal : ∀ᵐ z ∂μ, |representative μ f z| ≤ 1 := by
    have hf : ∀ᵐ z ∂μ, |f.val z| ≤ 1 := f.property
    filter_upwards [representative_ae μ f,hf] with z he hb
    rw [← he]
    exact hb
  exact (ha (fun z => |representative μ f z| ≤ 1)).1 hglobal j

structure NormalizedInputs (J : Type*) where
  p0 : J → ℝ → ℝ
  W : J → ℝ → ℝ
  p0meas : ∀ j : J, Measurable (p0 j)
  Wmeas : ∀ j : J, Measurable (W j)
  positive : ∀ j : J, ∀ᵐ u : ℝ ∂μh, 0 < W j u ∧ 0 < p0 j u-W j u
  upperLocal : ∀ (j : J) (R : ℝ), 0 ≤ R → IntegrableOn (fun u => p0 j u+W j u) (Icc 0 R) volume
  recInt : ∀ j : J, IntegrableOn (fun u => (p0 j u-W j u)⁻¹) (Ici 0) volume
  recSum : Summable (fun j => ∫ u in Ioi (0 : ℝ), (p0 j u-W j u)⁻¹ ∂volume)

def normalizedInputs (μ : Measure (J × ℝ)) (ha : RowAE μ)
    (P : NormalizedInputs J) : Inputs J (region μ) where
  L := fun j u => P.p0 j u-P.W j u
  U := fun j u => P.p0 j u+P.W j u
  p := fun f j u => P.p0 j u+P.W j u*representative μ f (j,u)
  Lmeas := fun j => (P.p0meas j).sub (P.Wmeas j)
  pmeas := fun f j => (P.p0meas j).add ((P.Wmeas j).mul
    ((representative_measurable μ f).comp (measurable_const.prodMk measurable_id)))
  lower := fun j => by
    filter_upwards [P.positive j] with u hu
    exact ⟨hu.2,by linarith [hu.1]⟩
  bounds := fun f j => by
    filter_upwards [P.positive j,representative_row_bound μ ha f j] with u hu hb
    obtain ⟨hl,hr⟩ := abs_le.mp hb
    have h1 := mul_le_mul_of_nonneg_left hl hu.1.le
    have h2 := mul_le_mul_of_nonneg_left hr hu.1.le
    exact ⟨by linarith,by linarith⟩
  upperLocal := P.upperLocal
  recInt := P.recInt
  recSum := P.recSum

theorem normalized_formula (μ : Measure (J × ℝ)) (ha : RowAE μ)
    (P : NormalizedInputs J) (f : region μ) (j : J) (u : ℝ) :
    ((band (normalizedInputs μ ha P)).p f j).p u =
      P.p0 j u+P.W j u*representative μ f (j,u) := rfl

theorem normalized_rep_independent (μ : Measure (J × ℝ)) (ha : RowAE μ)
    (P : NormalizedInputs J) (f : region μ) (g : J × ℝ → ℝ)
    (hg : g =ᵐ[μ] (fun z => f.val z)) (j : J) :
    (fun u => P.p0 j u+P.W j u*g (j,u)) =ᵐ[μh]
      (normalizedInputs μ ha P).p f j := by
  have he := (ha _).1 (hg.trans (representative_ae μ f)) j
  filter_upwards [he] with u hu
  change P.p0 j u+P.W j u*g (j,u) =
    P.p0 j u+P.W j u*representative μ f (j,u)
  rw [hu]

-- Terminal C02 assembly on the concrete weighted measure. Standard
-- row interfaces and subsequence theorem remain explicit.
theorem normalized_selfmap [Countable J] (P : NormalizedInputs J)
    (E : J → ℝ → ℝ) (β : ℝ)
    (ht : RowTonelli (J := J)) (hw : Measurable (weight P.W E β))
    (hs : (∑' j, ∫⁻ u, weight P.W E β (j,u) ∂μh) < ⊤)
    (ha : RowAE (baseMeasure : Measure (J × ℝ)))
    (hm : RowMeas (weighted P.W E β))
    (hc : AESubsequence (weighted P.W E β))
    (K : Kernels J)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1) :
    let μ := weighted P.W E β
    (region μ).Nonempty ∧ IsClosed (region μ) ∧ Convex ℝ (region μ) ∧
    (∃ M : ℝ, ∀ f ∈ region μ, ‖f‖ ≤ M) ∧
    ∃ T : region μ → region μ, ∀ f : region μ,
      (fun z => (T f).val z) =ᵐ[μ]
        responseFunction μ (normalizedInputs μ
          (weighted_rows P.W E β hw ha (fun j => (P.positive j).mono (fun _ h => h.1))) P) K f := by
  dsimp only
  let μ := weighted P.W E β
  letI : IsFiniteMeasure μ := finite_from_rows P.W E β ht hw hs
  let hr := weighted_rows P.W E β hw ha (fun j => (P.positive j).mono (fun _ h => h.1))
  let D := normalizedInputs μ hr P
  have hbudget : (K.C/8)*(∑' j, budget (band D) j) ≤ 1 := hb
  refine ⟨region_nonempty μ,region_closed μ hc,region_convex μ,?_,?_⟩
  · exact ⟨_,fun f hf => region_norm_bound μ f hf⟩
  · exact ⟨hilbertMap μ hr hm D K hbudget,hilbertMap_ae μ hr hm D K hbudget⟩

end
end MacM.EMB.C02.Hilbert

namespace MacM.EMB.C03
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.ST.M03

-- Core quantitative cell comparison in inverse coordinates.
-- Standard integration facts are explicit scalar premises, not a
-- premise of cell continuity. The two barycenters are unit means.
theorem inverse_cell_comparison (a b x y L d : ℝ)
    (hL : 0 ≤ L) (hd : 0 ≤ d)
    (hb : |a-b| ≤ d)
    (hk : |x-y| ≤ L*|a-b|)
    (I J : ℝ) (hi : |I-J| ≤ L*d) :
    |(x-I)-(y-J)| ≤ 2*L*d := by
  calc
    _ = |(x-y)-(I-J)| := by congr 1 <;> ring
    _ ≤ |x-y|+|I-J| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (x-y) (-(I-J))
    _ ≤ L*d+L*d := add_le_add (hk.trans (mul_le_mul_of_nonneg_left hb hL)) hi
    _ = _ := by ring

-- Common finite retention is inherited, not assumed. The only new
-- analytic input here is convergence of each individual cell uniformly
-- in the output variables; this must be discharged by inverse coupling.
def CellUniform {J X : Type*} (A : DensityBand J X) (K : KernelInputs J)
    (f : ℕ → X) (g : X) : Prop :=
  ∀ a : J × ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ i : J,
    ∀ᵐ v ∂μh, |term A K (f m) i v a-term A K g i v a| ≤ ε

theorem finite_retention_uniform {J X : Type*} [Countable J]
    (A : DensityBand J X) (K : KernelInputs J)
    (f : ℕ → X) (g : X) (hc : CellUniform A K f g)
    (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ i : J,
      ∀ᵐ v ∂μh, |Phi A K (f m) i v-Phi A K g i v| ≤ ε := by
  classical
  obtain ⟨S,hS⟩ := uniform_retained_error A K (ε/2) (by linarith)
  let δ := ε/(2*((S.card : ℝ)+1))
  have hδ : 0 < δ := div_pos he (by positivity)
  choose N hN using fun a : J × ℕ => hc a δ hδ
  refine ⟨S.sup N,?_⟩
  intro m hm i
  have hall : ∀ᵐ v ∂μh, ∀ a : J × ℕ, a ∈ S →
      |term A K (f m) i v a-term A K g i v a| ≤ δ := by
    apply ae_all_iff.2
    intro a
    by_cases ha : a ∈ S
    · exact (hN a m (le_trans (Finset.le_sup (f := N) ha) hm) i).mono
        (fun _ h _ => h)
    · exact Eventually.of_forall (fun _ h => (ha h).elim)
  filter_upwards [hS i,hall] with v ht hv
  let x := ∑ a ∈ S, term A K (f m) i v a
  let y := ∑ a ∈ S, term A K g i v a
  have hxy : |x-y| ≤ (S.card : ℝ)*δ := by
    dsimp [x,y]
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ a ∈ S, |term A K (f m) i v a-term A K g i v a| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ S, δ := Finset.sum_le_sum (fun a ha => hv a ha)
      _ = _ := by simp
  have hsmall : (S.card : ℝ)*δ ≤ ε/2 := by
    dsimp [δ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < 2*((S.card : ℝ)+1) by positivity)).2
    nlinarith
  calc
    _ = |(Phi A K (f m) i v-x)+(x-y)+(y-Phi A K g i v)| := by congr 1 <;> ring
    _ ≤ |Phi A K (f m) i v-x|+|x-y|+|y-Phi A K g i v| :=
      (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _ ≤ ε/2/2+ε/2+ε/2/2 := by
      apply add_le_add
      · exact add_le_add (ht (f m)) (hxy.trans hsmall)
      · rw [abs_sub_comm]
        exact ht g
    _ = ε := by ring
end
end MacM.EMB.C03

namespace MacM.EMB.C03
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open Wariorge.Quantile Wariorge.QuantilePopulation
open MacM.ST.M03 MacM.EMB.C01

-- Classical inverse bracketing, monotone uniform convergence on compact
-- intervals, substitution, mean-value theorem and unit-mass integral
-- comparison are supplied as explicit standard interfaces.
def InverseUniform (P : ℕ → HalfLineDensity) (Q : HalfLineDensity) : Prop :=
  ∀ n : ℕ, ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ m ≥ N,
    ∀ s ∈ Icc (n : ℝ) ((n : ℝ)+1), |inverse (P m) s-inverse Q s| ≤ e

def ClassicalInverseBridge : Prop :=
  ∀ (P : ℕ → HalfLineDensity) (Q : HalfLineDensity),
    (∀ u : ℝ, 0 ≤ u → Tendsto (fun m => cumulative (P m).p u) atTop
      (𝓝 (cumulative Q.p u))) → InverseUniform P Q

theorem classical_inverse_bridge_proved : ClassicalInverseBridge := by
  intro P Q h
  exact MacM.EMB.C01.inverse_uniform_from_cumulative P Q h

-- Standard unit-interval integral comparison and barycenter identity.
def UnitMeanComparison : Prop :=
  ∀ (P Q : HalfLineDensity) (n : ℕ) (d : ℝ),
    (∀ s ∈ Icc (n : ℝ) ((n : ℝ)+1), |inverse P s-inverse Q s| ≤ d) →
    |MacM.ST.M02.center P n-MacM.ST.M02.center Q n| ≤ d

-- Classical affine normalization: subtract tangent at 1, use MVT
-- twice. The Lipschitz estimate is only on positive input coordinates.
def TangentLipschitz : Prop :=
  ∀ (k k1 k2 : ℝ → ℝ) (C R : ℝ),
    0 ≤ C → 1 ≤ R →
    (∀ u : ℝ, 0 < u → HasDerivAt k (k1 u) u) →
    (∀ u : ℝ, 0 < u → HasDerivAt k1 (k2 u) u) →
    (∀ u : ℝ, 0 < u → |k2 u| ≤ C) →
    ∀ x y : ℝ, 0 < x → x ≤ R → 0 < y → y ≤ R →
      |(k x-k1 1*x)-(k y-k1 1*y)| ≤ C*R*|x-y|

-- Ordinary substitution and affine cancellation, for the actual
-- response; this interface asserts an identity, not convergence.
def InverseResponseIdentity : Prop :=
  ∀ (P : HalfLineDensity) (n : ℕ) (k : ℝ → ℝ) (b : ℝ),
    Measurable k →
    (∀ x : ℝ, 0 < x → ContinuousAt k x) →
    IntegrableOn (fun s => k (inverse P s)-b*inverse P s)
      (Icc (n : ℝ) ((n : ℝ)+1)) volume →
    MacM.ST.M02.directResponse P n k =
      (k (MacM.ST.M02.center P n)-b*MacM.ST.M02.center P n) -
      ∫ s in Icc (n : ℝ) ((n : ℝ)+1),
        (k (inverse P s)-b*inverse P s) ∂volume


-- FV04: exact affine cancellation given a genuine substitution theorem.
-- This is a CONDITIONAL lemma: Substitution P has not been proved.
theorem inverse_response_of_substitution (P : HalfLineDensity) (n : ℕ)
    (k : ℝ → ℝ) (b : ℝ)
    (hsub : Substitution P)
    (hki : IntegrableOn (fun u => P.p u * k u)
      (Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1))) volume)
    (hxi : IntegrableOn (fun u => P.p u * u)
      (Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1))) volume) :
    MacM.ST.M02.directResponse P n k =
      (k (MacM.ST.M02.center P n)-b*MacM.ST.M02.center P n) -
      ∫ s in Icc (n : ℝ) ((n : ℝ)+1),
        (k (inverse P s)-b*inverse P s) ∂volume := by
  have hs : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hst : (n : ℝ) ≤ (n : ℝ)+1 := by linarith
  have hi : IntegrableOn (fun u => P.p u * (k u - b*u))
      (Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1))) volume := by
    have heq : (fun u => P.p u * (k u-b*u)) =
        (fun u => P.p u*k u-b*(P.p u*u)) := by
      funext u
      ring
    rw [heq]
    exact hki.sub (hxi.const_mul b)
  have hSub := (hsub (n : ℝ) ((n : ℝ)+1) hs hst
    (fun u => k u-b*u) hi).2
  have hInt :
      (∫ u in Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1)),
        P.p u*(k u-b*u) ∂volume) =
      (∫ u in Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1)),
        P.p u*k u ∂volume) -
        b*(∫ u in Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1)),
        P.p u*u ∂volume) := by
    have heq : (fun u => P.p u*(k u-b*u)) =
        (fun u => P.p u*k u-b*(P.p u*u)) := by
      funext u
      ring
    rw [heq, integral_sub hki (hxi.const_mul b), integral_const_mul]
  have hr : inverse P ((n : ℝ)+1) = boundary P (n+1) := by
    simpa only [Nat.cast_add,Nat.cast_one] using inverse_boundary P (n+1)
  unfold MacM.ST.M02.directResponse
  rw [hSub, hInt, inverse_boundary, hr,
    integral_Icc_eq_integral_Ico, integral_Icc_eq_integral_Ico]
  unfold MacM.ST.M02.center MacM.ST.M02.cell
  ring

-- R04: exact weighted transport for measurable real functions.
theorem tp06_weighted_integrable (P : HalfLineDensity) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (g : ℝ → ℝ) (hg : Measurable g) :
    IntegrableOn (fun s => g (inverse P s)) (Icc a b) volume ↔
    IntegrableOn (fun u => P.p u*g u) (Icc (inverse P a) (inverse P b)) volume := by
  have hp := local_integrable_cell P _ _ (inverse_spec P a ha).1 (inverse_mono P a b ha hab)
  have ht : ∀ᵐ x ∂(volume.restrict (Icc (inverse P a) (inverse P b))),
      ENNReal.ofReal (P.p x) < ∞ := Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top)
  rw [← tp06_map_integrable_iff P a b g hg, tp06_transport P a b ha hab]
  rw [integrable_withDensity_iff_integrable_smul₀' hp.aemeasurable.ennreal_ofReal ht]
  apply integrable_congr
  filter_upwards [local_positive_cell P _ _ (inverse_spec P a ha).1 (inverse_mono P a b ha hab)] with x hx
  rw [ENNReal.toReal_ofReal hx.le, smul_eq_mul]

theorem tp06_weighted_integral (P : HalfLineDensity) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (g : ℝ → ℝ) (hg : Measurable g) :
    (∫ s in Icc a b, g (inverse P s) ∂volume) =
      ∫ u in Icc (inverse P a) (inverse P b), P.p u*g u ∂volume := by
  have hp := local_integrable_cell P _ _ (inverse_spec P a ha).1 (inverse_mono P a b ha hab)
  have ht : ∀ᵐ x ∂(volume.restrict (Icc (inverse P a) (inverse P b))),
      ENNReal.ofReal (P.p x) < ∞ := Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top)
  rw [← integral_map (tp06_inverse_measurable P).aemeasurable hg.aestronglyMeasurable,
    tp06_transport P a b ha hab,
    integral_withDensity_eq_integral_toReal_smul₀ hp.aemeasurable.ennreal_ofReal ht g]
  apply integral_congr_ae
  filter_upwards [local_positive_cell P _ _ (inverse_spec P a ha).1 (inverse_mono P a b ha hab)] with x hx
  rw [ENNReal.toReal_ofReal hx.le, smul_eq_mul]

theorem tp06_inverse_response_proved : InverseResponseIdentity := by
  intro P n k b hm hcont hp
  have hs : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hst : (n : ℝ) ≤ (n : ℝ)+1 := by linarith
  have hg : Measurable (fun u : ℝ => k u-b*u) := hm.sub (measurable_const.mul measurable_id)
  have hi := (tp06_weighted_integrable P (n : ℝ) ((n : ℝ)+1) hs hst _ hg).mp hp
  have hxi : IntegrableOn (fun u => P.p u*u)
      (Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1))) volume := by
    have hr := (inverse_spec P ((n : ℝ)+1) (hs.trans hst)).1
    apply (Wariorge.ContinuityThermalOutput.local_mul_continuous P.p id _ (P.local_integrable _ hr) continuous_id).mono_set
    intro u hu
    exact ⟨(inverse_spec P (n : ℝ) hs).1.trans hu.1, hu.2⟩
  have hki : IntegrableOn (fun u => P.p u*k u)
      (Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1))) volume := by
    have he : (fun u => P.p u*k u) =
        (fun u => P.p u*(k u-b*u)+b*(P.p u*u)) := by
      funext u
      ring
    rw [he]
    exact hi.add (hxi.const_mul b)
  have hSub := tp06_weighted_integral P (n : ℝ) ((n : ℝ)+1) hs hst _ hg
  have hInt :
      (∫ u in Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1)),
        P.p u*(k u-b*u) ∂volume) =
      (∫ u in Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1)),
        P.p u*k u ∂volume) -
        b*(∫ u in Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1)),
          P.p u*u ∂volume) := by
    have heq : (fun u => P.p u*(k u-b*u)) =
        (fun u => P.p u*k u-b*(P.p u*u)) := by
      funext u
      ring
    rw [heq, integral_sub hki (hxi.const_mul b), integral_const_mul]
  have hr : inverse P ((n : ℝ)+1) = boundary P (n+1) := by
    simpa only [Nat.cast_add,Nat.cast_one] using inverse_boundary P (n+1)
  unfold MacM.ST.M02.directResponse
  rw [hSub, hInt, inverse_boundary, hr,
    integral_Icc_eq_integral_Ico, integral_Icc_eq_integral_Ico]
  unfold MacM.ST.M02.center MacM.ST.M02.cell
  ring

-- Standard integral comparison on a unit interval. Explicit
-- integrability avoids the totalized-integral pitfall.
def UnitIntegralComparison : Prop :=
  ∀ (g h : ℝ → ℝ) (n : ℕ) (D : ℝ),
    IntegrableOn g (Icc (n : ℝ) ((n : ℝ)+1)) volume →
    IntegrableOn h (Icc (n : ℝ) ((n : ℝ)+1)) volume →
    (∀ᵐ s ∂(volume.restrict (Icc (n : ℝ) ((n : ℝ)+1))), |g s-h s| ≤ D) →
    |(∫ s in Icc (n : ℝ) ((n : ℝ)+1), g s ∂volume) -
      (∫ s in Icc (n : ℝ) ((n : ℝ)+1), h s ∂volume)| ≤ D

-- FV05-R01: unit-cell comparison and transported barycenter.
theorem tp07_unit_integral_proved : UnitIntegralComparison := by
  intro g h n D hg hh hp
  let S := Icc (n : ℝ) ((n : ℝ)+1)
  let μ := volume.restrict S
  have hm : μ Set.univ = 1 := by
    simp [μ, S, Measure.restrict_apply, Real.volume_Icc]
  letI : IsFiniteMeasure μ := ⟨by rw [hm]; exact ENNReal.one_lt_top⟩
  have hb := norm_integral_le_of_norm_le (μ := μ)
    (f := fun x => g x-h x)
    (integrable_const D : Integrable (fun _ : ℝ => D) μ) (by
      filter_upwards [hp] with x hx
      simpa only [Real.norm_eq_abs] using hx)
  rw [integral_sub hg hh, integral_const] at hb
  have hreal : μ.real Set.univ = 1 := by
    simp [Measure.real, hm]
  rw [hreal, one_smul] at hb
  simpa only [Real.norm_eq_abs] using hb

theorem tp07_center_transport (P : HalfLineDensity) (n : ℕ) :
    MacM.ST.M02.center P n =
      ∫ s in Icc (n : ℝ) ((n : ℝ)+1), inverse P s ∂volume := by
  have hs : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have ht : (n : ℝ) ≤ (n : ℝ)+1 := by linarith
  have hr : inverse P ((n : ℝ)+1) = boundary P (n+1) := by
    simpa only [Nat.cast_add,Nat.cast_one] using inverse_boundary P (n+1)
  have h := tp06_weighted_integral P (n : ℝ) ((n : ℝ)+1) hs ht id measurable_id
  rw [inverse_boundary, hr] at h
  unfold MacM.ST.M02.center MacM.ST.M02.cell
  rw [← integral_Icc_eq_integral_Ico]
  exact h.symm

theorem tp07_inverse_cell_integrable (P : HalfLineDensity) (n : ℕ) :
    IntegrableOn (inverse P) (Icc (n : ℝ) ((n : ℝ)+1)) volume := by
  have hs : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have ht : (n : ℝ) ≤ (n : ℝ)+1 := by linarith
  apply (tp06_weighted_integrable P (n : ℝ) ((n : ℝ)+1) hs ht id measurable_id).mpr
  apply (Wariorge.ContinuityThermalOutput.local_mul_continuous P.p id _
    (P.local_integrable _ (inverse_spec P _ (hs.trans ht)).1) continuous_id).mono_set
  intro x hx
  exact ⟨(inverse_spec P _ hs).1.trans hx.1,hx.2⟩

theorem tp07_unit_mean_proved : UnitMeanComparison := by
  intro P Q n d h
  rw [tp07_center_transport P n, tp07_center_transport Q n]
  apply tp07_unit_integral_proved _ _ n d
    (tp07_inverse_cell_integrable P n) (tp07_inverse_cell_integrable Q n)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact h x hx

-- Quantitative response comparison using actual inverse representation.
-- Standard integral estimates and tangent Lipschitz bound are separate.
theorem actual_inverse_comparison (P Q : HalfLineDensity) (n : ℕ)
    (k : ℝ → ℝ) (b L d : ℝ) (hL : 0 ≤ L) (hd : 0 ≤ d)
    (hmean : |MacM.ST.M02.center P n-MacM.ST.M02.center Q n| ≤ d)
    (hkernel : |(k (MacM.ST.M02.center P n)-b*MacM.ST.M02.center P n)-
      (k (MacM.ST.M02.center Q n)-b*MacM.ST.M02.center Q n)| ≤ L*|MacM.ST.M02.center P n-MacM.ST.M02.center Q n|)
    (hid : InverseResponseIdentity) (hm : Measurable k)
    (hcont : ∀ x : ℝ, 0 < x → ContinuousAt k x)
    (hint : UnitIntegralComparison)
    (hp : IntegrableOn (fun s => k (inverse P s)-b*inverse P s)
      (Icc (n : ℝ) ((n : ℝ)+1)) volume)
    (hq : IntegrableOn (fun s => k (inverse Q s)-b*inverse Q s)
      (Icc (n : ℝ) ((n : ℝ)+1)) volume)
    (hpoint : ∀ᵐ s ∂(volume.restrict (Icc (n : ℝ) ((n : ℝ)+1))),
      |(k (inverse P s)-b*inverse P s)-(k (inverse Q s)-b*inverse Q s)| ≤ L*d) :
    |MacM.ST.M02.directResponse P n k-MacM.ST.M02.directResponse Q n k| ≤ 2*L*d := by
  rw [hid P n k b hm hcont hp,hid Q n k b hm hcont hq]
  exact inverse_cell_comparison _ _ _ _ L d hL hd hmean hkernel _ _
    (hint _ _ n _ hp hq hpoint)

-- The finite-window geometric inputs to the preceding comparison are
-- recorded explicitly; they must be connected to certified quantiles.
def WindowGeometry (P Q : HalfLineDensity) (n : ℕ) (R : ℝ) : Prop :=
  (0 < MacM.ST.M02.center P n ∧ MacM.ST.M02.center P n ≤ R) ∧
  (0 < MacM.ST.M02.center Q n ∧ MacM.ST.M02.center Q n ≤ R) ∧
  ∀ᵐ s ∂(volume.restrict (Icc (n : ℝ) ((n : ℝ)+1))),
    s ∈ Icc (n : ℝ) ((n : ℝ)+1) ∧
    0 < inverse P s ∧ inverse P s ≤ R ∧
    0 < inverse Q s ∧ inverse Q s ≤ R

theorem window_response_bound (P Q : HalfLineDensity) (n : ℕ)
    (k k1 k2 : ℝ → ℝ) (C R d : ℝ)
    (hC : 0 ≤ C) (hR : 1 ≤ R) (hd : 0 ≤ d)
    (hg : WindowGeometry P Q n R)
    (hclose : ∀ s ∈ Icc (n : ℝ) ((n : ℝ)+1), |inverse P s-inverse Q s| ≤ d)
    (hm : Measurable k)
    (h1 : ∀ u : ℝ, 0 < u → HasDerivAt k (k1 u) u)
    (h2 : ∀ u : ℝ, 0 < u → HasDerivAt k1 (k2 u) u)
    (hc : ∀ u : ℝ, 0 < u → |k2 u| ≤ C)
    (hmean : UnitMeanComparison) (hlip : TangentLipschitz)
    (hid : InverseResponseIdentity) (hint : UnitIntegralComparison)
    (hp : IntegrableOn (fun s => k (inverse P s)-k1 1*inverse P s)
      (Icc (n : ℝ) ((n : ℝ)+1)) volume)
    (hq : IntegrableOn (fun s => k (inverse Q s)-k1 1*inverse Q s)
      (Icc (n : ℝ) ((n : ℝ)+1)) volume) :
    |MacM.ST.M02.directResponse P n k-MacM.ST.M02.directResponse Q n k| ≤ 2*(C*R)*d := by
  have hl := hlip k k1 k2 C R hC hR h1 h2 hc
  apply actual_inverse_comparison P Q n k (k1 1) (C*R) d
    (mul_nonneg hC (by linarith)) hd (hmean P Q n d hclose)
    (hl _ _ hg.1.1 hg.1.2 hg.2.1.1 hg.2.1.2) hid hm
    (fun x hx => (h1 x hx).continuousAt) hint hp hq
  filter_upwards [hg.2.2] with s hs
  exact (hl _ _ hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2).trans
    (mul_le_mul_of_nonneg_left (hclose s hs.1) (mul_nonneg hC (by linarith)))

end
end MacM.EMB.C03

namespace MacM.EMB.C03
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open Wariorge.Quantile Wariorge.QuantilePopulation
open MacM.ST.M03 MacM.EMB.C01

-- Classical support and integrability facts for inverse coordinates.
-- No convergence or response estimate is included in these interfaces.
def WindowSupport : Prop :=
  ∀ (P Q : HalfLineDensity) (n : ℕ) (R : ℝ),
    boundary P (n+1) ≤ R → boundary Q (n+1) ≤ R →
    WindowGeometry P Q n R

def InverseIntegrable : Prop :=
  ∀ (P : HalfLineDensity) (n : ℕ) (k : ℝ → ℝ) (b : ℝ),
    Measurable k → (∀ x : ℝ, 0 < x → ContinuousAt k x) →
    (∀ x : ℝ, 0 < x → ∃ M : ℝ, ∀ y : ℝ, 0 < y → y ≤ x → |k y| ≤ M) →
    IntegrableOn (fun s => k (inverse P s)-b*inverse P s)
      (Icc (n : ℝ) ((n : ℝ)+1)) volume

theorem tp07_inverse_positive (P : HalfLineDensity) (s : ℝ) (hs : 0 < s) :
    0 < inverse P s := by
  obtain ⟨hn,he⟩ := inverse_spec P s hs.le
  by_contra! h
  rw [le_antisymm h hn, cumulative_zero] at he
  linarith

theorem tp07_cell_support (P : HalfLineDensity) (n : ℕ) :
    ∀ᵐ s ∂(volume.restrict (Icc (n : ℝ) ((n : ℝ)+1))),
      s ∈ Icc (n : ℝ) ((n : ℝ)+1) ∧
      0 < inverse P s ∧ inverse P s ≤ boundary P (n+1) := by
  let S := Icc (n : ℝ) ((n : ℝ)+1)
  have hz : (volume.restrict S) {0} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null (inter_subset_left) (by simp)
  have hn : ∀ᵐ s ∂(volume.restrict S), s ≠ 0 := by
    rw [ae_iff]
    simpa using hz
  filter_upwards [ae_restrict_mem (μ := volume) (s := S) measurableSet_Icc, hn] with s hs hne
  have hs0 : 0 ≤ s := (Nat.cast_nonneg n).trans hs.1
  have hb := inverse_mono P s ((n : ℝ)+1) hs0 hs.2
  have hr : inverse P ((n : ℝ)+1) = boundary P (n+1) := by
    simpa only [Nat.cast_add,Nat.cast_one] using inverse_boundary P (n+1)
  exact ⟨hs,tp07_inverse_positive P s (lt_of_le_of_ne hs0 (Ne.symm hne)),hb.trans_eq hr⟩

theorem tp07_center_bounds (P : HalfLineDensity) (n : ℕ) :
    0 < MacM.ST.M02.center P n ∧ MacM.ST.M02.center P n ≤ boundary P (n+1) := by
  let S := Icc (n : ℝ) ((n : ℝ)+1)
  let μ := volume.restrict S
  have hm : μ Set.univ = 1 := by
    simp [μ, S, Measure.restrict_apply, Real.volume_Icc]
  letI : IsProbabilityMeasure μ := ⟨hm⟩
  have hi : Integrable (inverse P) μ := tp07_inverse_cell_integrable P n
  have hp : ∀ᵐ s ∂μ, 0 < inverse P s := by
    filter_upwards [tp07_cell_support P n] with s hs
    exact hs.2.1
  have hb : ∀ᵐ s ∂μ, inverse P s ≤ boundary P (n+1) := by
    filter_upwards [tp07_cell_support P n] with s hs
    exact hs.2.2
  rw [tp07_center_transport]
  constructor
  · have hn : 0 ≤ᵐ[μ] inverse P := hp.mono (fun _ h => h.le)
    have hnn := integral_nonneg_of_ae hn
    by_contra! hle
    have he : (∫ s, inverse P s ∂μ) = 0 := le_antisymm hle hnn
    have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp he
    have hf : ∀ᵐ s ∂μ, False := by
      filter_upwards [hp,hz] with s hs heq
      exact (ne_of_gt hs) heq
    have hzero : μ Set.univ = 0 := by simpa [ae_iff] using hf
    rw [hm] at hzero
    exact one_ne_zero hzero
  · have h := integral_mono_ae hi (integrable_const (boundary P (n+1))) hb
    rw [integral_const] at h
    have hr : μ.real Set.univ = 1 := by simp [Measure.real, hm]
    rwa [hr, one_smul] at h

theorem tp07_window_support_proved : WindowSupport := by
  intro P Q n R hP hQ
  obtain ⟨hp,hp'⟩ := tp07_center_bounds P n
  obtain ⟨hq,hq'⟩ := tp07_center_bounds Q n
  refine ⟨⟨hp,hp'.trans hP⟩,⟨hq,hq'.trans hQ⟩,?_⟩
  filter_upwards [tp07_cell_support P n,tp07_cell_support Q n] with s hs ht
  exact ⟨hs.1,hs.2.1,hs.2.2.trans hP,ht.2.1,ht.2.2.trans hQ⟩

theorem tp07_inverse_integrable_proved : InverseIntegrable := by
  intro P n k b hk hc hb
  let S := Icc (n : ℝ) ((n : ℝ)+1)
  let μ := volume.restrict S
  have hm : μ Set.univ = 1 := by
    simp [μ, S, Measure.restrict_apply, Real.volume_Icc]
  letI : IsFiniteMeasure μ := ⟨by rw [hm]; exact ENNReal.one_lt_top⟩
  have hpos : 0 < boundary P (n+1) :=
    (boundary_spec P n).1.trans_lt (boundary_strictMono P (Nat.lt_succ_self n))
  obtain ⟨M,hM⟩ := hb _ hpos
  have hi : Integrable (fun s => k (inverse P s)) μ := by
    apply (integrable_const M : Integrable (fun _ : ℝ => M) μ).mono'
      (hk.comp (tp06_inverse_measurable P)).aestronglyMeasurable
    filter_upwards [tp07_cell_support P n] with s hs
    rw [Real.norm_eq_abs]
    exact hM _ hs.2.1 hs.2.2
  exact hi.sub ((tp07_inverse_cell_integrable P n).const_mul b)

-- Standard consequence of the mean-value theorem on the positive ray.
def KernelLocalBound : Prop :=
  ∀ (k k1 k2 : ℝ → ℝ) (C : ℝ),
    (∀ u : ℝ, 0 < u → HasDerivAt k (k1 u) u) →
    (∀ u : ℝ, 0 < u → HasDerivAt k1 (k2 u) u) →
    (∀ u : ℝ, 0 < u → |k2 u| ≤ C) →
    ∀ x : ℝ, 0 < x → ∃ M : ℝ, ∀ y : ℝ, 0 < y → y ≤ x → |k y| ≤ M

theorem tp07_ray_slope_bound (f d : ℝ → ℝ) (B R : ℝ)
    (hB : 0 ≤ B) (hd : ∀ z : ℝ, 0 < z → HasDerivAt f (d z) z)
    (hb : ∀ z : ℝ, 0 < z → z ≤ R → |d z| ≤ B)
    (x y : ℝ) (hx : 0 < x) (hxR : x ≤ R) (hy : 0 < y) (hyR : y ≤ R) :
    |f x-f y| ≤ B*|x-y| := by
  have aux : ∀ a b : ℝ, 0 < a → b ≤ R → a < b →
      |f b-f a| ≤ B*|b-a| := by
    intro a b ha hb' hab
    obtain ⟨z,hz,he⟩ := Wariorge.CellTaylor.slope_witness f d a b a b
      ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ hab
      (fun z hz => hd z (ha.trans_le hz.1))
    rw [he,abs_mul]
    exact mul_le_mul_of_nonneg_right (hb z (ha.trans hz.1) (hz.2.le.trans hb')) (abs_nonneg _)
  rcases lt_trichotomy x y with h | h | h
  · simpa only [abs_sub_comm] using aux x y hx hyR h
  · subst y
    simp
  · exact aux y x hy hxR h

theorem tp07_tangent_lipschitz_proved : TangentLipschitz := by
  intro k k1 k2 C R hC hR h1 h2 hc x y hx hxR hy hyR
  apply tp07_ray_slope_bound (fun z => k z-k1 1*z) (fun z => k1 z-k1 1)
    (C*R) R (mul_nonneg hC (by linarith))
  · intro z hz
    simpa only [mul_one] using (h1 z hz).sub ((hasDerivAt_id z).const_mul (k1 1))
  · intro z hz hzR
    have h := tp07_ray_slope_bound k1 k2 C R hC h2 (fun z hz _ => hc z hz)
      z 1 hz hzR (by norm_num) hR
    exact h.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,by linarith⟩) hC)
  · exact hx
  · exact hxR
  · exact hy
  · exact hyR

theorem tp07_kernel_local_bound_proved : KernelLocalBound := by
  intro k k1 k2 C h1 h2 hc x hx
  have hC : 0 ≤ C := (abs_nonneg (k2 1)).trans (hc 1 (by norm_num))
  let R := max 1 x
  have hR : 1 ≤ R := le_max_left _ _
  have hxR : x ≤ R := le_max_right _ _
  refine ⟨C*R*R + |k 1-k1 1| + |k1 1| * R, ?_⟩
  intro y hy hyx
  have hyR := hyx.trans hxR
  have h := tp07_tangent_lipschitz_proved k k1 k2 C R hC hR h1 h2 hc
    y 1 hy hyR (by norm_num) hR
  have hd : |y-1| ≤ R := abs_le.mpr ⟨by linarith,by linarith⟩
  have h' := h.trans (mul_le_mul_of_nonneg_left hd (mul_nonneg hC (by linarith)))
  calc
    |k y| = |((k y-k1 1*y)-(k 1-k1 1*1))+(k 1-k1 1*1)+k1 1*y| := by congr 1 <;> ring
    _ ≤ |(k y-k1 1*y)-(k 1-k1 1*1)|+|k 1-k1 1*1|+|k1 1*y| :=
      (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _ ≤ C*R*R + |k 1-k1 1| + |k1 1| * R := by
      rw [mul_one,abs_mul,abs_of_pos hy]
      simp only [mul_one] at h'
      exact add_le_add (add_le_add_right h' _) (mul_le_mul_of_nonneg_left hyR (abs_nonneg _))

theorem cells_from_cumulative {J X : Type*} [Countable J]
    (A : DensityBand J X) (K : KernelInputs J) (f : ℕ → X) (g : X)
    (hcum : ∀ j u, 0 ≤ u → Tendsto (fun m => cumulative (A.p (f m) j).p u)
      atTop (𝓝 (cumulative (A.p g j).p u)))
    (hinv : ClassicalInverseBridge) (hwin : WindowSupport)
    (hmean : UnitMeanComparison) (hlip : TangentLipschitz)
    (hid : InverseResponseIdentity) (hint : UnitIntegralComparison)
    (hi : InverseIntegrable) (hkb : KernelLocalBound) :
    CellUniform A K f g := by
  intro a e he
  let P := fun m => A.p (f m) a.1
  let Q := A.p g a.1
  let R := max 1 (boundary Q (a.2+1)+1)
  have hR : 1 ≤ R := le_max_left _ _
  have hQ : boundary Q (a.2+1) ≤ R := by
    exact le_trans (by linarith) (le_max_right _ _)
  let d := min 1 (e/(2*(K.C*R)+1))
  have hCR : 0 ≤ K.C*R := mul_nonneg K.C_pos.le (by linarith)
  have hd : 0 < d := lt_min (by norm_num) (div_pos he (by linarith))
  obtain ⟨N,hN⟩ := hinv P Q (hcum a.1) a.2 d hd
  refine ⟨N,?_⟩
  intro m hm i
  have hclose := hN m hm
  have hend := hclose ((a.2 : ℝ)+1) ⟨by linarith,le_rfl⟩
  have heq (p : HalfLineDensity) : inverse p ((a.2 : ℝ)+1) = boundary p (a.2+1) := by
    simpa only [Nat.cast_add,Nat.cast_one] using inverse_boundary p (a.2+1)
  rw [heq,heq] at hend
  have hP : boundary (P m) (a.2+1) ≤ R := by
    have h := (abs_le.mp hend).2
    have hd1 : d ≤ 1 := min_le_left _ _
    have hr := le_max_right (1:ℝ) (boundary Q (a.2+1)+1)
    linarith
  filter_upwards [K.slice_good i a.1] with v hv
  have hk := kernel_slice_measurable K i a.1 v
  have hcont := fun x hx => (hv.1 x hx).continuousAt
  have hbound := hkb _ _ _ K.C hv.1 hv.2.1 hv.2.2
  have hh := window_response_bound (P m) Q a.2 (K.k i a.1 v)
    (K.k1 i a.1 v) (K.k2 i a.1 v) K.C R d K.C_pos.le hR hd.le
    (hwin _ _ _ _ hP hQ) hclose hk hv.1 hv.2.1 hv.2.2
    hmean hlip hid hint (hi _ _ _ _ hk hcont hbound) (hi _ _ _ _ hk hcont hbound)
  change |response A (f m) a.1 a.2 (K.k i a.1 v)-
    response A g a.1 a.2 (K.k i a.1 v)| ≤ e
  rw [MacM.ST.M02.response_formula,MacM.ST.M02.response_formula]
  apply hh.trans
  have hden : 0 < 2*(K.C*R)+1 := by linarith
  have hd2 : d ≤ e/(2*(K.C*R)+1) := min_le_right _ _
  have hh2 := (le_div_iff₀ hden).mp hd2
  nlinarith

theorem full_uniform_from_cumulative {J X : Type*} [Countable J]
    (A : DensityBand J X) (K : KernelInputs J) (f : ℕ → X) (g : X)
    (hcum : ∀ j u, 0 ≤ u → Tendsto (fun m => cumulative (A.p (f m) j).p u)
      atTop (𝓝 (cumulative (A.p g j).p u)))
    (hinv : ClassicalInverseBridge) (hwin : WindowSupport)
    (hmean : UnitMeanComparison) (hlip : TangentLipschitz)
    (hid : InverseResponseIdentity) (hint : UnitIntegralComparison)
    (hi : InverseIntegrable) (hkb : KernelLocalBound)
    (e : ℝ) (he : 0 < e) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ i : J,
      ∀ᵐ v ∂μh, |Phi A K (f m) i v-Phi A K g i v| ≤ e :=
  finite_retention_uniform A K f g
    (cells_from_cumulative A K f g hcum hinv hwin hmean hlip hid hint hi hkb) e he

end
end MacM.EMB.C03

namespace MacM.EMB.C03
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open Wariorge.Quantile MacM.ST.M03
open MacM.EMB.C02 MacM.EMB.C02.Hilbert

-- Classical Hilbert weak convergence is convergence against every
-- continuous real linear functional.
def WeakSeq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℕ → region μ) (g : region μ) : Prop :=
  ∀ l : H μ →L[ℝ] ℝ, Tendsto (fun m => l (f m).val) atTop (𝓝 (l g.val))

-- Standard bounded linear functional represented by the finite-window
-- inverse Boltzmann test. The identity is required on the actual band.
def CumulativeTest {J : Type*} [MeasurableSpace J]
    (μ : Measure (J × ℝ)) (ha : RowAE μ) (P : NormalizedInputs J) : Prop :=
  ∀ j u, 0 ≤ u → ∃ l : H μ →L[ℝ] ℝ, ∃ c : ℝ, ∀ f : region μ,
    cumulative ((band (normalizedInputs μ ha P)).p f j).p u = c+l f.val

def tp07_windowTest {J : Type*} (a : J → ℝ) (β : ℝ) (j : J) (R : ℝ) :
    J × ℝ → ℝ :=
  (({j} : Set J) ×ˢ Icc 0 R).indicator
    (fun z => Real.exp (β * (a j + z.2^2)))

theorem tp07_windowTest_measurable {J : Type*} [MeasurableSpace J]
    [MeasurableSingletonClass J] (a : J → ℝ) (β : ℝ) (j : J) (R : ℝ) :
    Measurable (tp07_windowTest a β j R) := by
  unfold tp07_windowTest
  exact (Real.continuous_exp.measurable.comp
    (measurable_const.mul (measurable_const.add (measurable_snd.pow_const 2)))).indicator
      ((measurableSet_singleton j).prod measurableSet_Icc)

theorem tp07_windowTest_bound {J : Type*} (a : J → ℝ) (β : ℝ)
    (j : J) (R : ℝ) (z : J × ℝ) :
    ‖tp07_windowTest a β j R z‖ ≤ Real.exp (|β| * (|a j| + R^2)) := by
  classical
  unfold tp07_windowTest
  by_cases hz : z ∈ ({j} : Set J) ×ˢ Icc 0 R
  · rw [Set.indicator_of_mem hz, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have h0 : 0 ≤ z.2 := hz.2.1
    have hR : z.2 ≤ R := hz.2.2
    have hs : z.2^2 ≤ R^2 := by nlinarith
    calc
      β * (a j + z.2^2) ≤ |β * (a j + z.2^2)| := le_abs_self _
      _ = |β| * |a j + z.2^2| := abs_mul _ _
      _ ≤ |β| * (|a j| + R^2) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        calc
          |a j + z.2^2| ≤ |a j| + |z.2^2| := abs_add_le _ _
          _ = |a j| + z.2^2 := by rw [abs_of_nonneg (sq_nonneg z.2)]
          _ ≤ |a j| + R^2 := add_le_add_left hs _
  · rw [Set.indicator_of_not_mem hz, norm_zero]
    exact (Real.exp_pos _).le

theorem tp07_windowTest_memLp {J : Type*} [MeasurableSpace J]
    [MeasurableSingletonClass J] (μ : Measure (J × ℝ)) [IsFiniteMeasure μ]
    (a : J → ℝ) (β : ℝ) (j : J) (R : ℝ) :
    MemLp (tp07_windowTest a β j R) 2 μ :=
  MemLp.of_bound (tp07_windowTest_measurable a β j R).stronglyMeasurable.aestronglyMeasurable
    (Real.exp (|β| * (|a j| + R^2)))
    (Filter.Eventually.of_forall (tp07_windowTest_bound a β j R))

def tp07_windowTestLp {J : Type*} [MeasurableSpace J]
    [MeasurableSingletonClass J] (μ : Measure (J × ℝ)) [IsFiniteMeasure μ]
    (a : J → ℝ) (β : ℝ) (j : J) (R : ℝ) : H μ :=
  (tp07_windowTest_memLp μ a β j R).toLp (tp07_windowTest a β j R)

theorem tp07_windowTestLp_ae {J : Type*} [MeasurableSpace J]
    [MeasurableSingletonClass J] (μ : Measure (J × ℝ)) [IsFiniteMeasure μ]
    (a : J → ℝ) (β : ℝ) (j : J) (R : ℝ) :
    tp07_windowTestLp μ a β j R =ᵐ[μ] tp07_windowTest a β j R :=
  MemLp.coeFn_toLp _

theorem tp07_window_cancel_pointwise {J : Type*}
    (W : J → ℝ → ℝ) (a : J → ℝ) (β : ℝ) (j : J) (R : ℝ)
    (g : J × ℝ → ℝ) (z : J × ℝ) (hW : 0 ≤ W z.1 z.2) :
    (weight W (fun k v => a k + v^2) β z).toReal *
        (tp07_windowTest a β j R z * g z) =
      (({j} : Set J) ×ˢ Icc 0 R).indicator
        (fun x => W x.1 x.2 * g x) z := by
  classical
  by_cases hz : z ∈ ({j} : Set J) ×ˢ Icc 0 R
  · have hj : z.1 = j := by
      simpa only [Set.mem_singleton_iff] using hz.1
    unfold tp07_windowTest weight
    rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
    rw [ENNReal.toReal_ofReal (mul_nonneg hW (Real.exp_pos _).le)]
    rw [hj]
    have hexp : Real.exp (-β * (a j + z.2^2)) *
        Real.exp (β * (a j + z.2^2)) = 1 := by
      rw [← Real.exp_add]
      convert Real.exp_zero using 1 <;> ring
    calc
      W j z.2 * Real.exp (-β * (a j + z.2^2)) *
          (Real.exp (β * (a j + z.2^2)) * g z) =
        W j z.2 * (Real.exp (-β * (a j + z.2^2)) *
            Real.exp (β * (a j + z.2^2))) * g z := by ring
      _ = W j z.2 * g z := by rw [hexp, mul_one]
  · unfold tp07_windowTest
    rw [Set.indicator_of_not_mem hz, Set.indicator_of_not_mem hz]
    simp

theorem tp07_window_cancel_integrable {J : Type*} [MeasurableSpace J]
    (W : J → ℝ → ℝ) (a : J → ℝ) (β : ℝ) (j : J) (R : ℝ)
    (g : J × ℝ → ℝ)
    (hw : Measurable (weight W (fun k v => a k + v^2) β))
    (hp : ∀ᵐ z ∂(baseMeasure : Measure (J × ℝ)), 0 < W z.1 z.2)
    (hg : Integrable (fun z => tp07_windowTest a β j R z * g z)
      (weighted W (fun k v => a k + v^2) β)) :
    Integrable ((({j} : Set J) ×ˢ Icc 0 R).indicator
        (fun z => W z.1 z.2 * g z)) (baseMeasure : Measure (J × ℝ)) := by
  have hfin : ∀ᵐ z ∂(baseMeasure : Measure (J × ℝ)),
        weight W (fun k v => a k + v^2) β z < ⊤ :=
    Filter.Eventually.of_forall (fun z => by
        unfold weight
        exact ENNReal.ofReal_lt_top)
  unfold weighted at hg
  have hi := (integrable_withDensity_iff_integrable_smul' hw hfin).mp hg
  apply hi.congr
  filter_upwards [hp] with z hz
  rw [smul_eq_mul]
  exact tp07_window_cancel_pointwise W a β j R g z hz.le

theorem tp07_window_cancel_integral {J : Type*} [MeasurableSpace J]
    (W : J → ℝ → ℝ) (a : J → ℝ) (β : ℝ) (j : J) (R : ℝ)
    (g : J × ℝ → ℝ)
    (hw : Measurable (weight W (fun k v => a k + v^2) β))
    (hp : ∀ᵐ z ∂(baseMeasure : Measure (J × ℝ)), 0 < W z.1 z.2) :
    (∫ z, tp07_windowTest a β j R z * g z
      ∂weighted W (fun k v => a k + v^2) β) =
    ∫ z, (({j} : Set J) ×ˢ Icc 0 R).indicator
      (fun x => W x.1 x.2 * g x) z ∂(baseMeasure : Measure (J × ℝ)) := by
  have hfin : ∀ᵐ z ∂(baseMeasure : Measure (J × ℝ)),
        weight W (fun k v => a k + v^2) β z < ⊤ :=
    Filter.Eventually.of_forall (fun z => by
        unfold weight
        exact ENNReal.ofReal_lt_top)
  unfold weighted
  rw [integral_withDensity_eq_integral_toReal_smul hw hfin]
  apply integral_congr_ae
  filter_upwards [hp] with z hz
  rw [smul_eq_mul]
  exact tp07_window_cancel_pointwise W a β j R g z hz.le

theorem tp07_window_row_isolation {J : Type*} [MeasurableSpace J]
    [MeasurableSingletonClass J] (j : J) (R : ℝ)
    (F : J × ℝ → ℝ) (hF : Measurable F)
    (hi : Integrable ((({j} : Set J) ×ˢ Icc 0 R).indicator F)
      (baseMeasure : Measure (J × ℝ))) :
    (∫ z, (({j} : Set J) ×ˢ Icc 0 R).indicator F z
      ∂(baseMeasure : Measure (J × ℝ))) =
      ∫ u in Icc 0 R, F (j,u) ∂μh := by
  classical
  let G := (({j} : Set J) ×ˢ Icc 0 R).indicator F
  have hG : Measurable G :=
    hF.indicator ((measurableSet_singleton j).prod measurableSet_Icc)
  change (∫ z, G z ∂(baseMeasure : Measure (J × ℝ))) = _
  change Integrable G (baseMeasure : Measure (J × ℝ)) at hi
  rw [tp07_baseMeasure_rows] at hi ⊢
  rw [integral_sum_measure hi]
  have hrow (k : J) :
      (∫ z, G z ∂Measure.map (Prod.mk k) μh) =
        if k = j then (∫ u in Icc 0 R, F (j,u) ∂μh) else 0 := by
    rw [integral_map_of_stronglyMeasurable measurable_prodMk_left
      hG.stronglyMeasurable]
    by_cases hk : k = j
    · subst k
      rw [if_pos rfl, ← integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun u => by
        by_cases hu : u ∈ Icc (0 : ℝ) R <;> simp [G, hu])
    · rw [if_neg hk]
      have hz : (fun u : ℝ => G (k,u)) = fun _ => 0 := by
        funext u
        simp [G, hk]
      rw [hz, integral_zero]
  simp_rw [hrow]
  simp

def tp07_windowFunctional {J : Type*} [MeasurableSpace J]
    [MeasurableSingletonClass J]
    (μ : Measure (J × ℝ)) [IsFiniteMeasure μ]
    (a : J → ℝ) (β : ℝ) (j : J) (R : ℝ) :
    H μ →L[ℝ] ℝ :=
  innerSL ℝ (tp07_windowTestLp μ a β j R)

theorem tp07_windowFunctional_pairing
    {J : Type*} [MeasurableSpace J]
    [MeasurableSingletonClass J]
    (W : J → ℝ → ℝ) (a : J → ℝ) (β : ℝ)
    [IsFiniteMeasure (weighted W (fun k v => a k + v^2) β)]
    (j : J) (R : ℝ)
    (hw : Measurable (weight W (fun k v => a k + v^2) β))
    (hW : Measurable (fun z : J × ℝ => W z.1 z.2))
    (hp : ∀ᵐ z ∂(baseMeasure : Measure (J × ℝ)), 0 < W z.1 z.2)
    (f : region (weighted W (fun k v => a k + v^2) β)) :
    tp07_windowFunctional (weighted W (fun k v => a k + v^2) β)
      a β j R f.val =
    ∫ u in Icc 0 R, W j u *
      representative (weighted W (fun k v => a k + v^2) β) f (j,u) ∂μh := by
  let μ := weighted W (fun k v => a k + v^2) β
  let q := tp07_windowTestLp μ a β j R
  let g := representative μ f
  have hq := tp07_windowTestLp_ae μ a β j R
  have hf := representative_ae μ f
  have hae :
      (fun z => @inner ℝ ℝ _ (q z) (f.val z)) =ᵐ[μ]
      (fun z => tp07_windowTest a β j R z * g z) := by
    filter_upwards [hq, hf] with z hzq hzf
    change q z = _ at hzq
    change f.val z = g z at hzf
    rw [hzq, hzf]
    rw [RCLike.inner_apply', RCLike.conj_to_real]
  have hi :
      Integrable (fun z => tp07_windowTest a β j R z * g z) μ :=
    (MeasureTheory.L2.integrable_inner q f.val).congr hae
  have hib := tp07_window_cancel_integrable W a β j R g hw hp hi
  unfold tp07_windowFunctional
  rw [innerSL_apply, MeasureTheory.L2.inner_def]
  calc
    _ = ∫ z, tp07_windowTest a β j R z * g z ∂μ :=
      integral_congr_ae hae
    _ = ∫ z, (({j} : Set J) ×ˢ Icc 0 R).indicator
          (fun x => W x.1 x.2 * g x) z
          ∂(baseMeasure : Measure (J × ℝ)) :=
      tp07_window_cancel_integral W a β j R g hw hp
    _ = _ :=
      tp07_window_row_isolation j R
        (fun x => W x.1 x.2 * g x)
        (hW.mul (representative_measurable μ f)) hib

theorem tp08_joint_W {J : Type*} [MeasurableSpace J] [Countable J]
    [MeasurableSingletonClass J] (P : NormalizedInputs J) :
    Measurable (fun z : J × ℝ => P.W z.1 z.2) := by
  classical
  intro B hB
  have he : (fun z : J × ℝ => P.W z.1 z.2) ⁻¹' B =
      ⋃ j : J, ({j} : Set J) ×ˢ (P.W j ⁻¹' B) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    constructor
    · intro hz
      exact ⟨z.1, rfl, hz⟩
    · rintro ⟨j, hj, hz⟩
      subst j
      exact hz
  rw [he]
  exact MeasurableSet.iUnion (fun j =>
    (measurableSet_singleton j).prod (P.Wmeas j hB))

theorem tp08_local_inputs {J : Type*} (P : NormalizedInputs J)
    (j : J) (R : ℝ) (hR : 0 ≤ R) :
    IntegrableOn (P.p0 j) (Icc 0 R) volume ∧
    IntegrableOn (P.W j) (Icc 0 R) volume := by
  constructor
  · apply local_of_envelope _ _ (P.p0meas j) (P.upperLocal j) _ R hR
    filter_upwards [P.positive j] with u hu
    constructor <;> linarith [hu.1, hu.2]
  · apply local_of_envelope _ _ (P.Wmeas j) (P.upperLocal j) _ R hR
    filter_upwards [P.positive j] with u hu
    constructor <;> linarith [hu.1, hu.2]

theorem tp08_local_perturbation {J : Type*} [MeasurableSpace J]
    (μ : Measure (J × ℝ)) (ha : RowAE μ) (P : NormalizedInputs J)
    (f : region μ) (j : J) (R : ℝ) (hR : 0 ≤ R) :
    IntegrableOn (fun u => P.W j u * representative μ f (j,u))
      (Icc 0 R) volume := by
  have hm : Measurable (fun u => P.W j u * representative μ f (j,u)) :=
    (P.Wmeas j).mul ((representative_measurable μ f).comp
      (measurable_const.prodMk measurable_id))
  apply (tp08_local_inputs P j R hR).2.mono' hm.aestronglyMeasurable
  filter_upwards [ae_mono (local_measure_le R) (P.positive j),
    ae_mono (local_measure_le R) (representative_row_bound μ ha f j)] with u hp hf
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp.1]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hf hp.1.le

theorem tp08_window_measure (R : ℝ) :
    μh.restrict (Icc 0 R) = (volume : Measure ℝ).restrict (Icc 0 R) := by
  unfold μh
  rw [Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr (fun _ hx => hx.1)]

theorem tp08_cumulative_affine {J : Type*} [MeasurableSpace J]
    [MeasurableSingletonClass J]
    (P : NormalizedInputs J) (a : J → ℝ) (β : ℝ)
    [IsFiniteMeasure (weighted P.W (fun k v => a k + v^2) β)]
    (ha : RowAE (weighted P.W (fun k v => a k + v^2) β))
    (hw : Measurable (weight P.W (fun k v => a k + v^2) β))
    (hW : Measurable (fun z : J × ℝ => P.W z.1 z.2))
    (hp : ∀ᵐ z ∂(baseMeasure : Measure (J × ℝ)), 0 < P.W z.1 z.2)
    (f : region (weighted P.W (fun k v => a k + v^2) β))
    (j : J) (R : ℝ) (hR : 0 ≤ R) :
    cumulative ((band (normalizedInputs (weighted P.W (fun k v => a k + v^2) β)
      ha P)).p f j).p R =
      cumulative (P.p0 j) R +
        tp07_windowFunctional (weighted P.W (fun k v => a k + v^2) β)
          a β j R f.val := by
  rw [cumulative_eq_closed _ _ hR, cumulative_eq_closed _ _ hR]
  simp_rw [normalized_formula]
  rw [integral_add (tp08_local_inputs P j R hR).1
    (tp08_local_perturbation _ ha P f j R hR)]
  rw [tp07_windowFunctional_pairing P.W a β j R hw hW hp f,
    tp08_window_measure R]

theorem tp08_cumulativeTest_proved {J : Type*} [MeasurableSpace J]
    [Countable J] [MeasurableSingletonClass J]
    (P : NormalizedInputs J) (a : J → ℝ) (β : ℝ)
    (hw : Measurable (weight P.W (fun k v => a k + v^2) β))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => a k + v^2) β (j,u) ∂μh) < ⊤) :
    CumulativeTest (weighted P.W (fun k v => a k + v^2) β)
      (weighted_rows P.W (fun k v => a k + v^2) β hw tp07_rowAE_proved
        (fun j => (P.positive j).mono (fun _ h => h.1))) P := by
  letI : IsFiniteMeasure (weighted P.W (fun k v => a k + v^2) β) :=
    finite_from_rows P.W (fun k v => a k + v^2) β tp07_rowTonelli_proved hw hs
  have hp : ∀ᵐ z ∂(baseMeasure : Measure (J × ℝ)), 0 < P.W z.1 z.2 :=
    (tp07_rowAE_proved (J := J) _).2
      (fun j => (P.positive j).mono (fun _ h => h.1))
  intro j R hR
  refine ⟨tp07_windowFunctional (weighted P.W (fun k v => a k + v^2) β)
    a β j R, cumulative (P.p0 j) R, ?_⟩
  intro f
  exact tp08_cumulative_affine P a β _ hw (tp08_joint_W P) hp f j R hR

theorem weak_cumulative {J : Type*} [MeasurableSpace J]
    (μ : Measure (J × ℝ)) (ha : RowAE μ) (P : NormalizedInputs J)
    (ht : CumulativeTest μ ha P) (f : ℕ → region μ) (g : region μ)
    (hw : WeakSeq μ f g) :
    ∀ j u, 0 ≤ u → Tendsto
      (fun m => cumulative ((band (normalizedInputs μ ha P)).p (f m) j).p u)
      atTop (𝓝 (cumulative ((band (normalizedInputs μ ha P)).p g j).p u)) := by
  intro j u hu
  obtain ⟨l,c,hl⟩ := ht j u hu
  simp only [hl]
  exact tendsto_const_nhds.add (hw l)

-- Standard finite-measure L2 bound, expressed as an epsilon modulus.
-- It is independent of the response and of weak convergence.
def UniformToNorm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∀ x y : H μ,
    (∀ᵐ z ∂μ, |x z-y z| ≤ d) → dist x y < e

theorem tp07_uniformToNorm_proved {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] : UniformToNorm μ := by
  intro e he
  let A : ℝ := (measureUnivNNReal μ : ℝ) ^ ((2 : ℝ≥0∞).toReal)⁻¹
  have hA : 0 ≤ A := Real.rpow_nonneg (by positivity) _
  let d : ℝ := e / (1 + A)
  have hd : 0 < d := div_pos he (by linarith)
  refine ⟨d, hd, ?_⟩
  intro x y hxy
  have hb : ∀ᵐ z ∂μ, ‖(x - y) z‖ ≤ d := by
    filter_upwards [Lp.coeFn_sub x y, hxy] with z hz h
    change (x - y) z = x z - y z at hz
    rw [hz, Real.norm_eq_abs]
    exact h
  have hn : ‖x - y‖ ≤ A * d := Lp.norm_le_of_ae_bound hd.le hb
  have hmul : d * (1 + A) = e := div_mul_cancel₀ e (by linarith)
  rw [dist_eq_norm]
  nlinarith

theorem weak_to_strong {J : Type*} [MeasurableSpace J] [Countable J]
    (μ : Measure (J × ℝ)) [IsFiniteMeasure μ]
    (ha : RowAE μ) (hm : RowMeas μ) (P : NormalizedInputs J) (K : Kernels J)
    (hb : (K.C/8)*(∑' j, budget (band (normalizedInputs μ ha P)) j) ≤ 1)
    (ht : CumulativeTest μ ha P) (hnorm : UniformToNorm μ)
    (hinv : ClassicalInverseBridge) (hwin : WindowSupport)
    (hmean : UnitMeanComparison) (hlip : TangentLipschitz)
    (hid : InverseResponseIdentity) (hint : UnitIntegralComparison)
    (hi : InverseIntegrable) (hkb : KernelLocalBound)
    (f : ℕ → region μ) (g : region μ) (hw : WeakSeq μ f g) :
    Tendsto (fun m => (hilbertMap μ ha hm (normalizedInputs μ ha P) K hb (f m)).val)
      atTop (𝓝 (hilbertMap μ ha hm (normalizedInputs μ ha P) K hb g).val) := by
  let D := normalizedInputs μ ha P
  let T := hilbertMap μ ha hm D K hb
  apply Metric.tendsto_nhds.mpr
  intro e he
  obtain ⟨d,hd,hmod⟩ := hnorm e he
  obtain ⟨N,hN⟩ := full_uniform_from_cumulative (band D) (positiveWrapper K)
    f g (weak_cumulative μ ha P ht f g hw) hinv hwin hmean hlip hid hint hi hkb d hd
  filter_upwards [eventually_ge_atTop N] with m hNm
  apply hmod
  have hrows : ∀ᵐ z ∂μ, |responseFunction μ D K (f m) z-responseFunction μ D K g z| ≤ d :=
    (ha _).2 (hN m hNm)
  filter_upwards [hilbertMap_ae μ ha hm D K hb (f m),
    hilbertMap_ae μ ha hm D K hb g,hrows] with z h1 h2 h3
  rw [h1,h2]
  exact h3

end
end MacM.EMB.C03

namespace MacM.EMB.C04
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
open MacM.EMB.C02.Hilbert MacM.EMB.C03
variable {Ω : Type*} [MeasurableSpace Ω]

-- Classical Hilbert weak sequential compactness, restricted to the
-- actual closed bounded convex band.
set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_weakSeq_closed_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} (hc : Convex ℝ S) (hs : IsClosed S)
    (f : ℕ → E) (g : E) (hf : ∀ n, f n ∈ S)
    (hw : ∀ l : E →L[ℝ] ℝ, Tendsto (fun n => l (f n)) atTop (𝓝 (l g))) :
    g ∈ S := by
  by_contra hg
  obtain ⟨l, u, hlu, hug⟩ := geometric_hahn_banach_closed_point hc hs hg
  have hle : l g ≤ u :=
    le_of_tendsto (hw l) (Eventually.of_forall (fun n => (hlu (f n) (hf n)).le))
  exact (not_lt_of_ge hle) hug

set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_region_weakSeq_closed (μ : Measure Ω)
    (f : ℕ → region μ) (g : H μ)
    (hw : ∀ l : H μ →L[ℝ] ℝ,
      Tendsto (fun n => l (f n).val) atTop (𝓝 (l g))) :
    g ∈ region μ := by
  exact tp08_weakSeq_closed_convex (region_convex μ)
    (region_closed μ (tp08_aeSubsequence_proved μ))
    (fun n => (f n).val) g (fun n => (f n).property) hw

-- A11.2: separability of the closed span of a sequence.
set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_isSeparable_subtype {E : Type*} [MetricSpace E]
    {s : Set E} (hs : TopologicalSpace.IsSeparable s) :
    TopologicalSpace.SeparableSpace ↥s := by
  exact hs.separableSpace

set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_countable_closedSpan_separable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℕ → E) :
    TopologicalSpace.SeparableSpace
      ↥((Submodule.span ℝ (Set.range f)).topologicalClosure) := by
  have h₁ : TopologicalSpace.IsSeparable (Set.range f) :=
    (Set.countable_range f).isSeparable
  have h₂ : TopologicalSpace.IsSeparable
      (Submodule.span ℝ (Set.range f) : Set E) := h₁.span
  have h₃ : TopologicalSpace.IsSeparable
      (closure (Submodule.span ℝ (Set.range f) : Set E)) := h₂.closure
  apply tp08_isSeparable_subtype
  change TopologicalSpace.IsSeparable
    (closure (Submodule.span ℝ (Set.range f) : Set E))
  exact h₃

section
open scoped InnerProductSpace

-- A11.3.1: bounded scalar sequences admit convergent subsequences.
theorem tp08_bounded_real_subseq (u : ℕ → ℝ) (B : ℝ)
    (hB : ∀ n, |u n| ≤ B) :
    ∃ L : ℝ, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun n => u (σ n)) atTop (𝓝 L) := by
  have hm : ∀ n, u n ∈ Icc (-B) B := fun n => abs_le.mp (hB n)
  obtain ⟨L, _, σ, hσ, hlim⟩ := isCompact_Icc.tendsto_subseq hm
  exact ⟨L, σ, hσ, hlim⟩



-- A11.3.2-3: pure natural-number refinement machinery.
theorem tp08_subseq_index_ge {f : ℕ → ℕ} (hf : StrictMono f) (k : ℕ) :
    k ≤ f k := by
  have h := hf.add_le_nat k 0
  simp only [Nat.add_zero] at h
  omega

def tp08_refinement (φ : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => id
  | n + 1 => tp08_refinement φ n ∘ φ n

theorem tp08_refinement_strictMono (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ n, StrictMono (φ n)) (n : ℕ) :
    StrictMono (tp08_refinement φ n) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih => exact ih.comp (hφ n)

theorem tp08_refinement_factor (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ n, StrictMono (φ n)) (j n : ℕ) (hjn : j ≤ n) :
    ∀ k : ℕ, ∃ q : ℕ, k ≤ q ∧
      tp08_refinement φ n k = tp08_refinement φ j q := by
  induction n with
  | zero =>
    have hj : j = 0 := by omega
    subst j
    intro k
    exact ⟨k, le_rfl, rfl⟩
  | succ n ih =>
    intro k
    by_cases hj : j ≤ n
    · obtain ⟨q, hq, heq⟩ := ih hj (φ n k)
      exact ⟨q, (tp08_subseq_index_ge (hφ n) k).trans hq, heq⟩
    · have he : j = n + 1 := by omega
      subst j
      exact ⟨k, le_rfl, rfl⟩

def tp08_diagonal (φ : ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  tp08_refinement φ n n

theorem tp08_diagonal_strictMono (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ n, StrictMono (φ n)) : StrictMono (tp08_diagonal φ) := by
  apply strictMono_nat_of_lt_succ
  intro n
  change tp08_refinement φ n n < tp08_refinement φ n (φ n (n + 1))
  apply tp08_refinement_strictMono φ hφ n
  have h := tp08_subseq_index_ge (hφ n) (n + 1)
  omega

theorem tp08_diagonal_factor (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ n, StrictMono (φ n)) (j : ℕ) :
    ∀ᶠ n in atTop, ∃ q : ℕ, n ≤ q ∧
      tp08_diagonal φ n = tp08_refinement φ j q := by
  filter_upwards [eventually_ge_atTop j] with n hn
  exact tp08_refinement_factor φ hφ j n hn n



-- A11.3.4: append after the scalar and nested candidates.
theorem tp08_diagonal_tendsto (a : ℕ → ℝ) (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ n, StrictMono (φ n)) (j : ℕ) (L : ℝ)
    (h : Tendsto (fun n => a (tp08_refinement φ j n)) atTop (𝓝 L)) :
    Tendsto (fun n => a (tp08_diagonal φ n)) atTop (𝓝 L) := by
  intro s hs
  have he : ∀ᶠ n in atTop, a (tp08_refinement φ j n) ∈ s := h hs
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  change ∀ᶠ n in atTop, a (tp08_diagonal φ n) ∈ s
  filter_upwards [eventually_ge_atTop N, tp08_diagonal_factor φ hφ j] with n hn hf
  obtain ⟨q, hq, heq⟩ := hf
  rw [heq]
  exact hN q (hn.trans hq)

theorem tp08_simultaneous_scalar_subseq (a : ℕ → ℕ → ℝ) (B : ℕ → ℝ)
    (hB : ∀ j n, |a j n| ≤ B j) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ j, ∃ L : ℝ, Tendsto (fun n => a j (σ n)) atTop (𝓝 L) := by
  classical
  have hex (j : ℕ) (r : ℕ → ℕ) :
      ∃ L : ℝ, ∃ p : ℕ → ℕ, StrictMono p ∧
        Tendsto (fun n => a j (r (p n))) atTop (𝓝 L) :=
    tp08_bounded_real_subseq (fun n => a j (r n)) (B j) (fun n => hB j (r n))
  choose L p hp ht using hex
  let r : ℕ → ℕ → ℕ := fun j => Nat.rec (motive := fun _ => ℕ → ℕ)
    id (fun k prev => prev ∘ p k prev) j
  let φ : ℕ → ℕ → ℕ := fun j => p j (r j)
  have hφ : ∀ j, StrictMono (φ j) := fun j => hp j (r j)
  have hr : ∀ j, tp08_refinement φ j = r j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      change tp08_refinement φ j ∘ φ j = r j ∘ p j (r j)
      rw [ih]
  refine ⟨tp08_diagonal φ, tp08_diagonal_strictMono φ hφ, ?_⟩
  intro j
  refine ⟨L j (r j), tp08_diagonal_tendsto (a j) φ hφ (j + 1) _ ?_⟩
  change Tendsto (fun n => a j (tp08_refinement φ (j + 1) n)) atTop (𝓝 (L j (r j)))
  rw [hr]
  exact ht j (r j)

-- A11.3.5: dense scalar tests on the separable closed span.
set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_dense_inner_subseq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℕ → E) (M : ℝ) (hM : ∀ n, ‖f n‖ ≤ M) :
    ∃ d : ℕ → ↥((Submodule.span ℝ (Set.range f)).topologicalClosure),
      DenseRange d ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
        ∀ j, ∃ L : ℝ,
          Tendsto (fun n => ⟪(d j : E), f (σ n)⟫_ℝ) atTop (𝓝 L) := by
  let S := (Submodule.span ℝ (Set.range f)).topologicalClosure
  letI : TopologicalSpace.SeparableSpace ↥S :=
    tp08_countable_closedSpan_separable f
  letI : Nonempty ↥S := ⟨0⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq ↥S
  obtain ⟨σ, hσ, hlim⟩ := tp08_simultaneous_scalar_subseq
    (fun j n => ⟪(d j : E), f n⟫_ℝ) (fun j => ‖(d j : E)‖ * M)
    (fun j n => (abs_real_inner_le_norm (d j : E) (f n)).trans
      (mul_le_mul_of_nonneg_left (hM n) (norm_nonneg _)))
  exact ⟨d, hd, σ, hσ, hlim⟩
end

section
open scoped InnerProductSpace

-- A11.4.1: uniform continuity in the test vector.
theorem tp08_inner_test_bound {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v w x : E) (M : ℝ) (hx : ‖x‖ ≤ M) :
    |⟪v, x⟫_ℝ - ⟪w, x⟫_ℝ| ≤ ‖v - w‖ * M := by
  rw [← inner_sub_left]
  exact (abs_real_inner_le_norm (v - w) x).trans
    (mul_le_mul_of_nonneg_left hx (norm_nonneg _))

-- A11.4.2: transfer of scalar Cauchy estimates between tests.
theorem tp08_inner_cauchy_compare {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v w x y : E) (M : ℝ) (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) :
    |⟪v, x⟫_ℝ - ⟪v, y⟫_ℝ| ≤
      2 * M * ‖v - w‖ + |⟪w, x⟫_ℝ - ⟪w, y⟫_ℝ| := by
  have h1 := tp08_inner_test_bound v w x M hx
  have h2 := tp08_inner_test_bound v w y M hy
  have h3 := abs_add (⟪v, x⟫_ℝ - ⟪w, x⟫_ℝ)
    (⟪w, x⟫_ℝ - ⟪w, y⟫_ℝ)
  have h4 := abs_add ((⟪v, x⟫_ℝ - ⟪w, x⟫_ℝ) +
    (⟪w, x⟫_ℝ - ⟪w, y⟫_ℝ)) (-(⟪v, y⟫_ℝ - ⟪w, y⟫_ℝ))
  rw [abs_neg] at h4
  have he : (⟪v, x⟫_ℝ - ⟪w, x⟫_ℝ) +
      (⟪w, x⟫_ℝ - ⟪w, y⟫_ℝ) - (⟪v, y⟫_ℝ - ⟪w, y⟫_ℝ) =
      ⟪v, x⟫_ℝ - ⟪v, y⟫_ℝ := by ring
  rw [← sub_eq_add_neg, he] at h4
  calc
    _ ≤ (‖v - w‖ * M + |⟪w, x⟫_ℝ - ⟪w, y⟫_ℝ|) + ‖v - w‖ * M :=
      h4.trans (add_le_add (h3.trans (add_le_add_right h1 _)) h2)
    _ = _ := by ring

end

section
open scoped InnerProductSpace

-- A11.4.3: extend scalar Cauchy convergence from a dense test family.
set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_dense_inner_cauchy {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) (d : ℕ → S) (hd : DenseRange d)
    (x : ℕ → E) (M : ℝ) (hM : ∀ n, ‖x n‖ ≤ M)
    (hc : ∀ j, CauchySeq (fun n => ⟪(d j : E), x n⟫_ℝ))
    (v : S) : CauchySeq (fun n => ⟪(v : E), x n⟫_ℝ) := by
  have hM0 : 0 ≤ M := (norm_nonneg (x 0)).trans (hM 0)
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hden : 0 < 4 * (M + 1) := by positivity
  obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp hd v
    (ε / (4 * (M + 1))) (div_pos hε hden)
  have hj' : ‖(v : E) - (d j : E)‖ < ε / (4 * (M + 1)) := by
    change dist (v : E) (d j : E) < _ at hj
    simpa only [dist_eq_norm] using hj
  have hb := (lt_div_iff₀ hden).mp hj'
  have hsmall : 2 * M * ‖(v : E) - (d j : E)‖ < ε / 2 := by
    nlinarith [norm_nonneg ((v : E) - (d j : E))]
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hc j) (ε / 2) (by positivity)
  refine ⟨N, ?_⟩
  intro m hm n hn
  have htest := hN m hm n hn
  rw [Real.dist_eq] at htest ⊢
  have hcmp := tp08_inner_cauchy_compare (v : E) (d j : E)
    (x m) (x n) M (hM m) (hM n)
  linarith

-- A11.4.4: completeness of the scalar field supplies the limit.
set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_dense_inner_converges {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) (d : ℕ → S) (hd : DenseRange d)
    (x : ℕ → E) (M : ℝ) (hM : ∀ n, ‖x n‖ ≤ M)
    (hc : ∀ j, CauchySeq (fun n => ⟪(d j : E), x n⟫_ℝ))
    (v : S) : ∃ L : ℝ, Tendsto (fun n => ⟪(v : E), x n⟫_ℝ) atTop (𝓝 L) :=
  cauchySeq_tendsto_of_complete (tp08_dense_inner_cauchy S d hd x M hM hc v)

end

section
open scoped InnerProductSpace

-- A11.4.5: a single subsequence converges against every closed-span test.
set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_closedSpan_inner_subseq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℕ → E) (M : ℝ) (hM : ∀ n, ‖f n‖ ≤ M) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ v : ↥((Submodule.span ℝ (Set.range f)).topologicalClosure),
        ∃ L : ℝ, Tendsto (fun n => ⟪(v : E), f (σ n)⟫_ℝ) atTop (𝓝 L) := by
  obtain ⟨d, hd, σ, hσ, hlim⟩ := tp08_dense_inner_subseq f M hM
  refine ⟨σ, hσ, ?_⟩
  intro v
  apply tp08_dense_inner_converges
    ((Submodule.span ℝ (Set.range f)).topologicalClosure)
    d hd (fun n => f (σ n)) M (fun n => hM (σ n)) _ v
  intro j
  obtain ⟨L, hL⟩ := hlim j
  exact hL.cauchySeq

end

section
open scoped InnerProductSpace

-- A11.5: scalar limits define a bounded real linear functional.
set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_inner_limit_functional {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) (x : ℕ → E) (M : ℝ)
    (hM : ∀ n, ‖x n‖ ≤ M)
    (hlim : ∀ v : S, ∃ L : ℝ,
      Tendsto (fun n => ⟪(v : E), x n⟫_ℝ) atTop (𝓝 L)) :
    ∃ l : S →L[ℝ] ℝ,
      (∀ v : S, Tendsto (fun n => ⟪(v : E), x n⟫_ℝ) atTop (𝓝 (l v))) ∧
      (∀ v : S, ‖l v‖ ≤ M * ‖v‖) := by
  classical
  choose L hL using hlim
  have hadd (v w : S) : L (v + w) = L v + L w := by
    apply tendsto_nhds_unique (hL (v + w))
    simpa only [Submodule.coe_add, inner_add_left] using (hL v).add (hL w)
  have hsmul (r : ℝ) (v : S) : L (r • v) = r * L v := by
    apply tendsto_nhds_unique (hL (r • v))
    simpa only [Submodule.coe_smul, real_inner_smul_left] using
      (tendsto_const_nhds.mul (hL v) :
        Tendsto (fun n => r * ⟪(v : E), x n⟫_ℝ) atTop (𝓝 (r * L v)))
  have hb (v : S) : ‖L v‖ ≤ M * ‖v‖ := by
    apply le_of_tendsto (hL v).norm
    apply Eventually.of_forall
    intro n
    rw [Real.norm_eq_abs]
    calc
      _ ≤ ‖(v : E)‖ * ‖x n‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖(v : E)‖ * M := mul_le_mul_of_nonneg_left (hM n) (norm_nonneg _)
      _ = M * ‖v‖ := by rw [mul_comm]; rfl
  let A : S →ₗ[ℝ] ℝ :=
    { toFun := L
      map_add' := hadd
      map_smul' := by
        intro r v
        exact hsmul r v }
  let l := A.mkContinuous M (fun v => hb v)
  exact ⟨l, fun v => hL v, fun v => hb v⟩

end

section
open scoped InnerProductSpace

-- A11.5.3: Riesz representation of the scalar limit functional.
set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_inner_limit_vector {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) [CompleteSpace S]
    (x : ℕ → E) (M : ℝ) (hM : ∀ n, ‖x n‖ ≤ M)
    (hlim : ∀ v : S, ∃ L : ℝ,
      Tendsto (fun n => ⟪(v : E), x n⟫_ℝ) atTop (𝓝 L)) :
    ∃ g : S, ‖g‖ ≤ M ∧
      ∀ v : S, Tendsto (fun n => ⟪(v : E), x n⟫_ℝ)
        atTop (𝓝 ⟪(v : E), (g : E)⟫_ℝ) := by
  obtain ⟨l, hl, hb⟩ := tp08_inner_limit_functional S x M hM hlim
  let g : S := (InnerProductSpace.toDual ℝ S).symm l
  have hM0 : 0 ≤ M := (norm_nonneg (x 0)).trans (hM 0)
  have hn : ‖g‖ = ‖l‖ := (InnerProductSpace.toDual ℝ S).symm.norm_map l
  refine ⟨g, hn.le.trans (l.opNorm_le_bound hM0 hb), ?_⟩
  intro v
  have he : ⟪g, v⟫_ℝ = l v := InnerProductSpace.toDual_symm_apply
  have he' : ⟪(v : E), (g : E)⟫_ℝ = l v := by
    rw [real_inner_comm]
    exact he
  rw [he']
  exact hl v

-- A11.5.4: integrate extraction and representation on the closed span.
set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_closedSpan_weak_subseq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : ℕ → E) (M : ℝ) (hM : ∀ n, ‖f n‖ ≤ M) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ g : ↥((Submodule.span ℝ (Set.range f)).topologicalClosure),
        ‖g‖ ≤ M ∧
        ∀ v : ↥((Submodule.span ℝ (Set.range f)).topologicalClosure),
          Tendsto (fun n => ⟪(v : E), f (σ n)⟫_ℝ)
            atTop (𝓝 ⟪(v : E), (g : E)⟫_ℝ) := by
  let S := (Submodule.span ℝ (Set.range f)).topologicalClosure
  letI : CompleteSpace S :=
    (Submodule.isClosed_topologicalClosure (Submodule.span ℝ (Set.range f))).completeSpace_coe
  obtain ⟨σ, hσ, hlim⟩ := tp08_closedSpan_inner_subseq f M hM
  obtain ⟨g, hg, hconv⟩ := tp08_inner_limit_vector S
    (fun n => f (σ n)) M (fun n => hM (σ n)) hlim
  exact ⟨σ, hσ, g, hg, hconv⟩

end

section
open scoped InnerProductSpace

-- A11.6.1: projection preserves all pairings with vectors in the span.
theorem tp08_projection_test_pairing {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) [CompleteSpace S] (v : E) (w : S) :
    ⟪(S.orthogonalProjection v : E), (w : E)⟫_ℝ =
      ⟪v, (w : E)⟫_ℝ := by
  exact S.inner_orthogonalProjection_eq_of_mem_right w v

-- A11.6.2: ambient scalar convergence of a bounded subsequence.
set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_ambient_inner_subseq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : ℕ → E) (M : ℝ) (hM : ∀ n, ‖f n‖ ≤ M) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g : E, ‖g‖ ≤ M ∧
      ∀ v : E, Tendsto (fun n => ⟪v, f (σ n)⟫_ℝ)
        atTop (𝓝 ⟪v, g⟫_ℝ) := by
  let S := (Submodule.span ℝ (Set.range f)).topologicalClosure
  letI : CompleteSpace S :=
    (Submodule.isClosed_topologicalClosure (Submodule.span ℝ (Set.range f))).completeSpace_coe
  obtain ⟨σ, hσ, g, hg, hc⟩ := tp08_closedSpan_weak_subseq f M hM
  refine ⟨σ, hσ, (g : E), hg, ?_⟩
  intro v
  have hf (n : ℕ) : f (σ n) ∈ S :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨σ n, rfl⟩)
  have he : (fun n => ⟪(S.orthogonalProjection v : E), f (σ n)⟫_ℝ) =
      (fun n => ⟪v, f (σ n)⟫_ℝ) := by
    funext n
    exact tp08_projection_test_pairing S v ⟨f (σ n), hf n⟩
  have h := hc (S.orthogonalProjection v)
  rw [he, tp08_projection_test_pairing S v g] at h
  exact h

-- A11.6.3: convergence against every ambient continuous linear functional.
set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_ambient_weak_subseq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : ℕ → E) (M : ℝ) (hM : ∀ n, ‖f n‖ ≤ M) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g : E, ‖g‖ ≤ M ∧
      ∀ l : E →L[ℝ] ℝ, Tendsto (fun n => l (f (σ n))) atTop (𝓝 (l g)) := by
  obtain ⟨σ, hσ, g, hg, hc⟩ := tp08_ambient_inner_subseq f M hM
  refine ⟨σ, hσ, g, hg, ?_⟩
  intro l
  let v := (InnerProductSpace.toDual ℝ E).symm l
  have he (w : E) : ⟪v, w⟫_ℝ = l w := InnerProductSpace.toDual_symm_apply
  simpa only [he] using hc v

end

def WeakExtraction (μ : Measure Ω) : Prop :=
  ∀ f : ℕ → region μ, ∃ g : region μ, ∃ n : ℕ → ℕ,
    StrictMono n ∧ WeakSeq μ (fun m => f (n m)) g

-- A11.7: finite-measure weak extraction in the admissible region.
set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_weakExtraction_proved (μ : Measure Ω) [IsFiniteMeasure μ] :
    WeakExtraction μ := by
  intro f
  let M : ℝ := measureUnivNNReal μ ^ ((2 : ℝ≥0∞).toReal)⁻¹ * (1 : ℝ)
  obtain ⟨σ, hσ, g, hg, hw⟩ := tp08_ambient_weak_subseq
    (fun n => (f n).val) M (fun n => region_norm_bound μ (f n).val (f n).property)
  have hmem : g ∈ region μ :=
    tp08_region_weakSeq_closed μ (fun n => f (σ n)) g hw
  exact ⟨⟨g, hmem⟩, σ, hσ, hw⟩

def StrongSequential (μ : Measure Ω) (T : region μ → region μ) : Prop :=
  ∀ f : ℕ → region μ, ∀ g : region μ, WeakSeq μ f g →
    Tendsto (fun m => (T (f m)).val) atTop (𝓝 (T g).val)

-- Standard metric-space criterion, independent of the particular map.
def MetricCompactCriterion (μ : Measure Ω) : Prop :=
  ∀ S : Set (H μ),
    (∀ y : ℕ → H μ, (∀ m, y m ∈ S) →
      ∃ z ∈ S, ∃ n : ℕ → ℕ, StrictMono n ∧
        Tendsto (fun m => y (n m)) atTop (𝓝 z)) → IsCompact S

theorem tp08_metricCompactCriterion_proved (μ : Measure Ω) : MetricCompactCriterion μ := by
  intro S h
  apply IsSeqCompact.isCompact
  intro y hy
  exact h y hy

theorem compact_actual_image (μ : Measure Ω) (T : region μ → region μ)
    (he : WeakExtraction μ) (hs : StrongSequential μ T)
    (hc : MetricCompactCriterion μ) :
    IsCompact (Set.range (fun f : region μ => (T f).val)) := by
  apply hc
  intro y hy
  choose f hf using hy
  obtain ⟨g,n,hn,hw⟩ := he f
  refine ⟨(T g).val,⟨g,rfl⟩,n,hn,?_⟩
  have ht := hs (fun m => f (n m)) g hw
  have hEq : (fun m => y (n m)) = (fun m => (T (f (n m))).val) := by
    funext m
    exact (hf (n m)).symm
  rw [hEq]
  exact ht

-- Standard norm convergence implies weak convergence and the metric
-- sequential criterion for continuity. Neither assumes continuity of T.
def NormImpliesWeak (μ : Measure Ω) : Prop :=
  ∀ f : ℕ → region μ, ∀ g : region μ,
    Tendsto f atTop (𝓝 g) → WeakSeq μ f g

theorem tp08_normImpliesWeak_proved (μ : Measure Ω) : NormImpliesWeak μ := by
  intro f g h l
  exact ((l.continuous.comp continuous_subtype_val).tendsto g).comp h

def MetricContinuityCriterion (μ : Measure Ω) : Prop :=
  ∀ F : region μ → H μ,
    (∀ f : ℕ → region μ, ∀ g : region μ,
      Tendsto f atTop (𝓝 g) →
      Tendsto (fun m => F (f m)) atTop (𝓝 (F g))) → Continuous F

set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_metricContinuityCriterion_proved (μ : Measure Ω) : MetricContinuityCriterion μ := by
  intro F h
  apply SeqContinuous.continuous
  intro f g hf
  exact h f g hf

theorem continuous_actual_map (μ : Measure Ω) (T : region μ → region μ)
    (hw : NormImpliesWeak μ) (hs : StrongSequential μ T)
    (hc : MetricContinuityCriterion μ) :
    Continuous (fun f : region μ => (T f).val) := by
  apply hc
  intro f g hf
  exact hs f g (hw f g hf)

theorem schauder_hypotheses (μ : Measure Ω) [IsFiniteMeasure μ]
    (T : region μ → region μ) (hclosed : AESubsequence μ)
    (he : WeakExtraction μ) (hs : StrongSequential μ T)
    (hc : MetricCompactCriterion μ) (hw : NormImpliesWeak μ)
    (hcont : MetricContinuityCriterion μ) :
    (region μ).Nonempty ∧ IsClosed (region μ) ∧ Convex ℝ (region μ) ∧
    (∃ M : ℝ, ∀ f ∈ region μ, ‖f‖ ≤ M) ∧
    Continuous (fun f : region μ => (T f).val) ∧
    IsCompact (Set.range (fun f : region μ => (T f).val)) := by
  exact ⟨region_nonempty μ,region_closed μ hclosed,region_convex μ,
    ⟨_,fun f hf => region_norm_bound μ f hf⟩,
    continuous_actual_map μ T hw hs hcont,compact_actual_image μ T he hs hc⟩

end
end MacM.EMB.C04

namespace MacM.EMB.C04
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03
open MacM.ST.M03

theorem normalized_schauder_hypotheses {J : Type*} [MeasurableSpace J] [Countable J]
    (μ : Measure (J × ℝ)) [IsFiniteMeasure μ]
    (ha : RowAE μ) (hm : RowMeas μ) (P : NormalizedInputs J) (K : Kernels J)
    (hb : (K.C/8)*(∑' j, budget (band (normalizedInputs μ ha P)) j) ≤ 1)
    (ht : CumulativeTest μ ha P) (hnorm : UniformToNorm μ)
    (hinv : ClassicalInverseBridge) (hwin : WindowSupport)
    (hmean : UnitMeanComparison) (hlip : TangentLipschitz)
    (hid : InverseResponseIdentity) (hint : UnitIntegralComparison)
    (hi : InverseIntegrable) (hkb : KernelLocalBound)
    (hclosed : AESubsequence μ) (he : WeakExtraction μ)
    (hc : MetricCompactCriterion μ) (hw : NormImpliesWeak μ)
    (hcont : MetricContinuityCriterion μ) :
    let T := hilbertMap μ ha hm (normalizedInputs μ ha P) K hb
    (region μ).Nonempty ∧ IsClosed (region μ) ∧ Convex ℝ (region μ) ∧
    (∃ M : ℝ, ∀ f ∈ region μ, ‖f‖ ≤ M) ∧
    Continuous (fun f : region μ => (T f).val) ∧
    IsCompact (Set.range (fun f : region μ => (T f).val)) := by
  dsimp only
  apply schauder_hypotheses μ _ hclosed he _ hc hw hcont
  intro f g hfg
  exact weak_to_strong μ ha hm P K hb ht hnorm hinv hwin hmean hlip hid hint hi hkb f g hfg

end
end MacM.EMB.C04

namespace MacM.EMB.C05
noncomputable section
open scoped BigOperators
-- Summation assembly for the thermal trace and total variation.
-- d is the reciprocal cell cost, a and p the positive atomic and
-- removed thermal weights. The cell inequality is the I.2 Taylor
-- estimate with Gaussian curvature 2 beta and Poincare variance.
theorem thermal_additive {I : Type*} (a p d : I → ℝ)
    (ha : Summable a) (hp : Summable p) (hd : Summable d)
    (β B2 Z : ℝ) (hβ : 0 ≤ β)
    (hc : ∀ i, |a i-p i| ≤ β/Real.pi^2*d i)
    (hD : (∑' i, d i) ≤ B2) (hP : (∑' i, p i) ≤ Z) :
    (∑' i, a i) ≤ Z+β/Real.pi^2*B2 := by
  have h : ∀ i, a i ≤ p i+β/Real.pi^2*d i := by
    intro i
    linarith [le_abs_self (a i-p i),hc i]
  have hh := tsum_le_tsum h ha (hp.add (hd.mul_left (β/Real.pi^2)))
  rw [hp.tsum_add (hd.mul_left (β/Real.pi^2)),tsum_mul_left] at hh
  exact hh.trans (add_le_add hP (mul_le_mul_of_nonneg_left hD (by positivity)))

theorem restored_tv (A P R Z β B2 eps W : ℝ)
    (ha : A ≤ Z+β/Real.pi^2*B2) (hp : P ≤ Z)
    (hr : R ≤ eps*W) (tv : ℝ) (ht : tv ≤ A+P+R) :
    tv ≤ 2*Z+β/Real.pi^2*B2+eps*W := by linarith

-- Same deduction for omitted cells. Common selection of the set
-- comes from simultaneous envelope tails, not from this inequality.
theorem omitted_thermal {I : Type*} [DecidableEq I] (S : Finset I)
    (a p d : I → ℝ) (β D Z : ℝ) (hβ : 0 ≤ β)
    (ha : Summable (fun i => if i ∈ S then 0 else a i))
    (hp : Summable (fun i => if i ∈ S then 0 else p i))
    (hd : Summable (fun i => if i ∈ S then 0 else d i))
    (hc : ∀ i, |a i-p i| ≤ β/Real.pi^2*d i)
    (hD : (∑' i, if i ∈ S then 0 else d i) ≤ D)
    (hP : (∑' i, if i ∈ S then 0 else p i) ≤ Z) :
    (∑' i, if i ∈ S then 0 else a i) ≤ Z+β/Real.pi^2*D := by
  apply thermal_additive _ _ _ ha hp hd β D Z hβ _ hD hP
  intro i
  by_cases h : i ∈ S
  · simp [h]
  · simpa [h] using hc i

end
end MacM.EMB.C05

namespace MacM.EMB.C05
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
open Wariorge.CellMeasure Wariorge.CellTaylor Wariorge.Quantile
  Wariorge.QuantilePopulation Wariorge.UniformGlobalResponse
open MacM.EMB.C01

def gaussian (j β u : ℝ) := Real.exp (-β*(|j|+u^2))
def gaussianD (j β u : ℝ) := -2*β*u*gaussian j β u
def gaussianDD (j β u : ℝ) := 2*β*(2*β*u^2-1)*gaussian j β u

-- Classical elementary calculus interface; no cell estimate assumed.
def GaussianCalculus : Prop :=
  ∀ j β : ℝ, 0 ≤ β →
    (∀ u, HasDerivAt (gaussian j β) (gaussianD j β u) u) ∧
    (∀ u, HasDerivAt (gaussianD j β) (gaussianDD j β u) u) ∧
    (∀ u, |gaussianDD j β u| ≤ 2*β)

theorem gaussian_cell (P : HalfLineDensity) (hr : ReciprocalLocal P)
    (hi : IntegrableOn (fun x => (P.p x)⁻¹) (Ici 0) volume)
    (hs : Substitution P) (hd : InverseDerivative P) (ha : InverseAC P)
    (hp : UnitPoincare) (hg : GaussianCalculus)
    (j β : ℝ) (hβ : 0 ≤ β) (n : ℕ) :
    |cellDefect (quantileCell P hr n).measure (gaussian j β)| ≤
      β/Real.pi^2*(∫ u in Icc (boundary P n) (boundary P (n+1)), (P.p u)⁻¹ ∂volume) := by
  let c := quantileCell P hr n
  obtain ⟨h1,h2,h3⟩ := hg j β hβ
  have hm : Continuous (gaussian j β) := by
    unfold gaussian
    fun_prop
  have ht := (integrated_taylor_bound c.measure c.l c.r (Wariorge.CellResponse.density_measure_support c)
    (gaussian j β) (gaussianD j β) (gaussianDD j β) (2*β)
    hm.aestronglyMeasurable (fun u _ => h1 u) (fun u _ => h2 u)
    (fun u _ => h3 u)).2
  have hv := actual_cell_poincare P hr hi hs hd ha hp n
  calc
    _ ≤ (2*β)/2*(∫ u, (u-mean c.measure)^2 ∂c.measure) := ht
    _ ≤ (2*β)/2*((∫ u in Icc (boundary P n) (boundary P (n+1)), (P.p u)⁻¹ ∂volume)/Real.pi^2) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = _ := by ring

-- A single common retention theorem controls both nonnegative budgets
-- by applying the inherited result to their sum.
theorem simultaneous_retention {I X : Type*} [DecidableEq I]
    (a b : X → I → ℕ → ℝ) (A B : I → ℝ)
    (ha : ∀ x i n, 0 ≤ a x i n) (hb : ∀ x i n, 0 ≤ b x i n)
    (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    (sA : Summable A) (sB : Summable B)
    (sa : ∀ x i, Summable (a x i)) (sb : ∀ x i, Summable (b x i))
    (ra : ∀ x i, (∑' n, a x i n) ≤ A i)
    (rb : ∀ x i, (∑' n, b x i n) ≤ B i)
    (tail : ∀ i δ, 0 < δ → ∃ K : ℕ, ∀ x,
      (∑' n, (a x i (K+n)+b x i (K+n))) ≤ δ)
    (ε : ℝ) (he : 0 < ε) :
    ∃ (S : Finset I) (K : I → ℕ), ∀ x,
      Summable (fun z : I × ℕ => if z.1 ∈ S ∧ z.2 < K z.1 then 0 else a x z.1 z.2+b x z.1 z.2) ∧
      (∑' z : I × ℕ, if z.1 ∈ S ∧ z.2 < K z.1 then 0 else a x z.1 z.2+b x z.1 z.2) < ε := by
  apply uniform_finite_retention (fun x i n => a x i n+b x i n) (fun i => A i+B i)
    (fun x i n => add_nonneg (ha x i n) (hb x i n))
    (fun i => add_nonneg (hA i) (hB i)) (sA.add sB)
    (fun x i => (sa x i).add (sb x i)) _ tail ε he
  intro x i
  rw [(sa x i).tsum_add (sb x i)]
  exact add_le_add (ra x i) (rb x i)

end
end MacM.EMB.C05

namespace MacM.EMB.C05
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
open Wariorge.CellMeasure Wariorge.CellTaylor Wariorge.Quantile
  Wariorge.QuantilePopulation Wariorge.UniformGlobalResponse
open MacM.EMB.C01

-- Actual combined envelope on a provisional density, not an assumed tail.
theorem combined_coordinate_tail (P : HalfLineDensity) (g G : ℝ → ℝ)
    (hg : IntegrableOn g (Ici 0) volume)
    (hG : IntegrableOn G (Ici 0) volume)
    (hb : ∀ᵐ u ∂(volume.restrict (Ici (0 : ℝ))), 0 ≤ g u ∧ g u ≤ G u)
    (R : ℝ) (hR : 0 ≤ R) (K : ℕ) (hK : cumulative P.p R ≤ (K : ℝ)) :
    (∑' n : ℕ, ∫ u in Icc (boundary P (K+n)) (boundary P (K+n+1)), g u ∂volume)
      ≤ ∫ u in Ioi R, G u ∂volume := by
  have hsub : Ioi (boundary P K) ⊆ Ioi R :=
    fun u hu => (Wariorge.GlobalCellEstimates.cutoff_precedes_boundary P R hR K hK).trans_lt hu
  have hRsub : Ioi R ⊆ Ici (0 : ℝ) := fun u hu => hR.trans hu.le
  have hsub' := hsub.trans hRsub
  rw [Wariorge.InfiniteCellAssembly.cell_integral_exact P g K (hg.mono_set hsub')]
  have hle : ∀ᵐ u ∂(volume.restrict (Ioi (boundary P K))), g u ≤ G u := by
    filter_upwards [ae_mono (Measure.restrict_mono hsub' le_rfl) hb] with u hu
    exact hu.2
  have hpos : ∀ᵐ u ∂(volume.restrict (Ioi R)), 0 ≤ G u := by
    filter_upwards [ae_mono (Measure.restrict_mono hRsub le_rfl) hb] with u hu
    exact hu.1.trans hu.2
  have hm := integral_mono_ae (hg.mono_set hsub') (hG.mono_set hsub') hle
  exact hm.trans (Wariorge.InfiniteCellAssembly.integral_subset_nonneg G _ _
    measurableSet_Ioi measurableSet_Ioi hsub (hG.mono_set hRsub) hpos)

end
end MacM.EMB.C05

namespace MacM.EMB.C05
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
open Wariorge.CellResponse Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.InfiniteCellAssembly Wariorge.UniformGlobalResponse

def combinedIntegrand {I X : Type*} (A : DensityBand I X)
    (J : I → ℝ) (β : ℝ) (x : X) (i : I) (u : ℝ) : ℝ :=
  ((A.p x i).p u)⁻¹ + (A.p x i).p u * gaussian (J i) β u

def combinedEnvelope {I X : Type*} (A : DensityBand I X)
    (J : I → ℝ) (β : ℝ) (i : I) (u : ℝ) : ℝ :=
  A.g i u + A.q i u * gaussian (J i) β u

theorem actual_combined_domination {I X : Type*} (A : DensityBand I X)
    (J : I → ℝ) (β : ℝ) (x : X) (i : I) :
    ∀ᵐ u ∂(volume.restrict (Ici (0 : ℝ))),
      0 ≤ combinedIntegrand A J β x i u ∧
      combinedIntegrand A J β x i u ≤ combinedEnvelope A J β i u := by
  filter_upwards [A.reciprocal_envelope x i,A.upper_envelope x i] with u hr ht
  have hpos : 0 ≤ gaussian (J i) β u := (Real.exp_pos _).le
  exact ⟨add_nonneg hr.1 (mul_nonneg ht.1 hpos),
    add_le_add hr.2 (mul_le_mul_of_nonneg_right ht.2 hpos)⟩

theorem actual_common_row_tail {I X : Type*} [Nonempty X] (A : DensityBand I X)
    (J : I → ℝ) (β : ℝ) (i : I)
    (hq : IntegrableOn (fun u => A.q i u * Real.exp (-β*(|J i|+u^2))) (Ici 0) volume)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ x : X,
      (∑' n : ℕ, ∫ u in Icc (boundary (A.p x i) (K+n))
        (boundary (A.p x i) (K+n+1)), combinedIntegrand A J β x i u ∂volume) ≤ δ := by
  have hG : IntegrableOn (combinedEnvelope A J β i) (Ici 0) volume :=
    (A.reciprocal_integrable i).add hq
  have hG0 : ∀ᵐ u ∂(volume.restrict (Ici (0 : ℝ))), 0 ≤ combinedEnvelope A J β i u := by
    filter_upwards [A.reciprocal_nonnegative i,A.upper_envelope (Classical.choice (inferInstance : Nonempty X)) i] with u hr ht
    exact add_nonneg hr (mul_nonneg (ht.1.trans ht.2) (Real.exp_pos _).le)
  obtain ⟨R,hR,hsmall⟩ := envelope_tail_small (A.ref i) _ hG hG0 δ hδ
  obtain ⟨K,hK⟩ := exists_nat_ge (∫ u in Icc 0 R, A.q i u ∂volume)
  refine ⟨K,?_⟩
  intro x
  have hsub : Icc (0 : ℝ) R ⊆ Ici (0 : ℝ) := fun _ h => h.1
  have hu : ∀ᵐ u ∂base 0 R, (A.p x i).p u ≤ A.q i u := by
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) (A.upper_envelope x i)] with u hu
    exact hu.2
  have hc := cumulative_upper_envelope (A.p x i) (A.q i) R hR (A.upper_local i R hR) hu
  have hi := reciprocal_envelope_integrable (A.p x i) (A.g i)
    (A.measurable_p x i) (A.reciprocal_integrable i) (A.reciprocal_envelope x i)
  have hg : IntegrableOn (combinedIntegrand A J β x i) (Ici 0) volume :=
    hi.add (thermal_density_integrable A x J β i hq)
  exact (combined_coordinate_tail (A.p x i) _ _ hg hG
    (actual_combined_domination A J β x i) R hR K (hc.trans hK)).trans hsmall.le

end
end MacM.EMB.C05

namespace MacM.EMB.C05
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.InfiniteCellAssembly
open Wariorge.UniformGlobalResponse

def combinedCell {I X : Type*} (A : DensityBand I X) (J : I → ℝ)
    (β : ℝ) (x : X) (i : I) (n : ℕ) : ℝ :=
  ∫ u in Icc (boundary (A.p x i) n) (boundary (A.p x i) (n+1)),
    combinedIntegrand A J β x i u ∂volume

theorem actual_global_retention {I X : Type*} [Nonempty X] [DecidableEq I]
    (A : DensityBand I X) (J : I → ℝ) (β : ℝ)
    (hq : ∀ i, IntegrableOn (fun u => A.q i u * Real.exp (-β*(|J i|+u^2))) (Ici 0) volume)
    (hs : Summable (thermalEnvelope A J β))
    (e : ℝ) (he : 0 < e) :
    ∃ (S : Finset I) (K : I → ℕ), ∀ x : X,
      Summable (fun z : I × ℕ => if z.1 ∈ S ∧ z.2 < K z.1 then 0 else combinedCell A J β x z.1 z.2) ∧
      (∑' z : I × ℕ, if z.1 ∈ S ∧ z.2 < K z.1 then 0 else combinedCell A J β x z.1 z.2) < e := by
  let B := fun i => budget A i + thermalEnvelope A J β i
  have hG (i : I) : IntegrableOn (combinedEnvelope A J β i) (Ici 0) volume :=
    (A.reciprocal_integrable i).add (hq i)
  have hg (x : X) (i : I) : IntegrableOn (combinedIntegrand A J β x i) (Ici 0) volume :=
    (reciprocal_envelope_integrable (A.p x i) (A.g i) (A.measurable_p x i)
      (A.reciprocal_integrable i) (A.reciprocal_envelope x i)).add
      (thermal_density_integrable A x J β i (hq i))
  have hn (x : X) (i : I) : ∀ᵐ u ∂(volume.restrict (Ici (0 : ℝ))),
      0 ≤ combinedIntegrand A J β x i u :=
    (actual_combined_domination A J β x i).mono (fun _ h => h.1)
  apply uniform_finite_retention (combinedCell A J β) B
  · intro x i n
    apply integral_nonneg_of_ae
    have hsub : Icc (boundary (A.p x i) n) (boundary (A.p x i) (n+1)) ⊆ Ici (0 : ℝ) :=
      fun _ h => (boundary_spec (A.p x i) n).1.trans h.1
    exact ae_mono (Measure.restrict_mono hsub le_rfl) (hn x i)
  · intro i
    exact add_nonneg (budget_nonneg A i) (thermal_envelope_nonneg A (Classical.choice (inferInstance : Nonempty X)) J β i)
  · exact A.budget_summable.add hs
  · intro x i
    simpa [combinedCell] using weighted_cells_summable (A.p x i) _ 0 (hg x i) (hn x i)
  · intro x i
    have hsub : Ioi (0 : ℝ) ⊆ Ici (0 : ℝ) := fun u h => (show 0 < u from h).le
    have ht := combined_coordinate_tail (A.p x i) _ _ (hg x i) (hG i)
      (actual_combined_domination A J β x i) 0 le_rfl 0 (by simp [cumulative_zero])
    have hEq : (∫ u in Ioi (0 : ℝ), combinedEnvelope A J β i u ∂volume) = B i := by
      unfold combinedEnvelope B budget thermalEnvelope gaussian
      exact integral_add ((A.reciprocal_integrable i).mono_set hsub) ((hq i).mono_set hsub)
    rw [hEq] at ht
    simpa [combinedCell] using ht
  · intro i δ hδ
    exact actual_common_row_tail A J β i (hq i) δ hδ
  · exact he

end
end MacM.EMB.C05

namespace MacM.EMB.C05
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
open Wariorge.CellMeasure Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.GlobalCellEstimates Wariorge.InfiniteCellAssembly Wariorge.UniformGlobalResponse
open MacM.EMB.C01

theorem actual_reciprocal_budget {I X : Type*} (A : DensityBand I X) (x : X) :
    Summable (fun z : I × ℕ => reciprocalMass (A.p x z.1) z.2) ∧
    (∑' z : I × ℕ, reciprocalMass (A.p x z.1) z.2) ≤ ∑' i, budget A i := by
  apply pair_summable_and_bound (fun i n => reciprocalMass (A.p x i) n) (budget A)
    (fun i n => reciprocalMass_nonneg (A.p x i) (A.local_rec x i) n)
    _ A.budget_summable (budget_nonneg A)
  intro i S
  have hi := reciprocal_envelope_integrable (A.p x i) (A.g i)
    (A.measurable_p x i) (A.reciprocal_integrable i) (A.reciprocal_envelope x i)
  have hn : ∀ᵐ u ∂(volume.restrict (Ici (0 : ℝ))), 0 ≤ ((A.p x i).p u)⁻¹ := by
    filter_upwards [A.reciprocal_envelope x i] with u hu
    exact hu.1
  have hs := reciprocal_series_summable (A.p x i) 0 hi hn
  have hs' : Summable (reciprocalMass (A.p x i)) := by simpa using hs
  have hb := combined_coordinate_tail (A.p x i) (fun u => ((A.p x i).p u)⁻¹)
    (A.g i) hi (A.reciprocal_integrable i) (A.reciprocal_envelope x i)
    0 le_rfl 0 (by simp [cumulative_zero])
  have hb' : (∑' n, reciprocalMass (A.p x i) n) ≤ budget A i := by
    simpa [reciprocalMass,budget] using hb
  exact (hs'.sum_le_tsum S (fun n _ => reciprocalMass_nonneg (A.p x i) (A.local_rec x i) n)).trans hb'

theorem actual_atomic_additive {I X : Type*} (A : DensityBand I X) (x : X)
    (J : I → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (hq : ∀ i, IntegrableOn (fun u => A.q i u * Real.exp (-β*(|J i|+u^2))) (Ici 0) volume)
    (hs : Summable (thermalEnvelope A J β))
    (hqhalf : ∀ i, IntegrableOn (fun u => A.q i u * Real.exp (-(β/2)*(|J i|+u^2))) (Ici 0) volume)
    (hshalf : Summable (thermalEnvelope A J (β/2)))
    (hsub : ∀ i, Substitution (A.p x i))
    (hder : ∀ i, InverseDerivative (A.p x i))
    (hac : ∀ i, InverseAC (A.p x i))
    (hp : UnitPoincare) (hg : GaussianCalculus) :
    (∑' z : I × ℕ, atomWeight A x J β z.1 z.2) ≤
      (∑' i, thermalEnvelope A J β i)+β/Real.pi^2*(∑' i, budget A i) := by
  obtain ⟨ha,_⟩ := atoms_global_thermal A x J β hβ hqhalf hshalf
  obtain ⟨hr,hrb⟩ := removed_global_thermal A x J β hq hs
  obtain ⟨hd,hdb⟩ := actual_reciprocal_budget A x
  apply thermal_additive _ _ _ ha hr hd β _ _ hβ _ hdb hrb
  intro z
  have hi := reciprocal_envelope_integrable (A.p x z.1) (A.g z.1)
    (A.measurable_p x z.1) (A.reciprocal_integrable z.1) (A.reciprocal_envelope x z.1)
  exact gaussian_cell (A.p x z.1) (A.local_rec x z.1) hi
    (hsub z.1) (hder z.1) (hac z.1) hp hg (J z.1) β hβ z.2

-- TV triangle inequality and weighted compensation integral are
-- separate classical measure inputs, not an atomic thermal estimate.
theorem actual_restored_bound {I X : Type*} (A : DensityBand I X) (x : X)
    (J : I → ℝ) (β eps W tv R : ℝ)
    (hatom : (∑' z : I × ℕ, atomWeight A x J β z.1 z.2) ≤
      (∑' i, thermalEnvelope A J β i)+β/Real.pi^2*(∑' i, budget A i))
    (hq : ∀ i, IntegrableOn (fun u => A.q i u * Real.exp (-β*(|J i|+u^2))) (Ici 0) volume)
    (hs : Summable (thermalEnvelope A J β))
    (hR : R ≤ eps*W)
    (htv : tv ≤ (∑' z : I × ℕ, atomWeight A x J β z.1 z.2)+
      (∑' z : I × ℕ, removedWeight A x J β z.1 z.2)+R) :
    tv ≤ 2*(∑' i, thermalEnvelope A J β i)+
      β/Real.pi^2*(∑' i, budget A i)+eps*W :=
  restored_tv _ _ _ _ _ _ _ _ hatom (removed_global_thermal A x J β hq hs).2 hR tv htv

end
end MacM.EMB.C05

namespace MacM.EMB.C05
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
open Wariorge.CellMeasure Wariorge.CellResponse Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.GlobalCellEstimates Wariorge.InfiniteCellAssembly Wariorge.UniformGlobalResponse
open MacM.EMB.C01

theorem actual_combined_cell_identity {I X : Type*} (A : DensityBand I X)
    (J : I → ℝ) (β : ℝ) (x : X) (i : I) (n : ℕ)
    (hq : IntegrableOn (fun u => A.q i u * Real.exp (-β*(|J i|+u^2))) (Ici 0) volume) :
    combinedCell A J β x i n = reciprocalMass (A.p x i) n + removedWeight A x J β i n := by
  let P := A.p x i
  let c := quantileCell P (A.local_rec x i) n
  have hsub : Icc (boundary P n) (boundary P (n+1)) ⊆ Ici (0 : ℝ) :=
    fun _ h => (boundary_spec P n).1.trans h.1
  have hi := (reciprocal_envelope_integrable P (A.g i) (A.measurable_p x i)
    (A.reciprocal_integrable i) (A.reciprocal_envelope x i)).mono_set hsub
  have ht := (thermal_density_integrable A x J β i hq).mono_set hsub
  unfold combinedCell combinedIntegrand reciprocalMass removedWeight gaussian
  rw [integral_add hi ht]
  congr 1
  exact (density_integral c (fun u => Real.exp (-β*(|J i|+u^2)))).symm

theorem actual_omitted_atomic {I X : Type*} [Nonempty X] [DecidableEq I]
    (A : DensityBand I X) (J : I → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (hq : ∀ i, IntegrableOn (fun u => A.q i u * Real.exp (-β*(|J i|+u^2))) (Ici 0) volume)
    (hs : Summable (thermalEnvelope A J β))
    (hsub : ∀ x i, Substitution (A.p x i))
    (hder : ∀ x i, InverseDerivative (A.p x i))
    (hac : ∀ x i, InverseAC (A.p x i))
    (hp : UnitPoincare) (hg : GaussianCalculus)
    (e : ℝ) (he : 0 < e) :
    ∃ (S : Finset I) (K : I → ℕ), ∀ x : X,
      Summable (fun z : I × ℕ => if z.1 ∈ S ∧ z.2 < K z.1 then 0 else atomWeight A x J β z.1 z.2) ∧
      (∑' z : I × ℕ, if z.1 ∈ S ∧ z.2 < K z.1 then 0 else atomWeight A x J β z.1 z.2) < e := by
  let M := 1+β/Real.pi^2
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨S,K,hSK⟩ := actual_global_retention A J β hq hs (e/M) (div_pos he hM)
  refine ⟨S,K,?_⟩
  intro x
  let a := fun z : I × ℕ => if z.1 ∈ S ∧ z.2 < K z.1 then 0 else atomWeight A x J β z.1 z.2
  let b := fun z : I × ℕ => if z.1 ∈ S ∧ z.2 < K z.1 then 0 else combinedCell A J β x z.1 z.2
  have hb := (hSK x).1
  have ha0 : ∀ z, 0 ≤ a z := by
    intro z
    dsimp [a]
    split
    · exact le_rfl
    · exact (Real.exp_pos _).le
  have hab : ∀ z, a z ≤ M*b z := by
    intro z
    dsimp [a,b]
    split
    · simp
    · rw [actual_combined_cell_identity A J β x z.1 z.2 (hq z.1)]
      have hi := reciprocal_envelope_integrable (A.p x z.1) (A.g z.1)
        (A.measurable_p x z.1) (A.reciprocal_integrable z.1) (A.reciprocal_envelope x z.1)
      have hc := gaussian_cell (A.p x z.1) (A.local_rec x z.1) hi
        (hsub x z.1) (hder x z.1) (hac x z.1) hp hg (J z.1) β hβ z.2
      change |atomWeight A x J β z.1 z.2-removedWeight A x J β z.1 z.2| ≤
        β/Real.pi^2*reciprocalMass (A.p x z.1) z.2 at hc
      have hd := reciprocalMass_nonneg (A.p x z.1) (A.local_rec x z.1) z.2
      have hr : 0 ≤ removedWeight A x J β z.1 z.2 := by
        apply integral_nonneg
        intro u
        positivity
      have hc0 : 0 ≤ β/Real.pi^2 := by positivity
      dsimp [M]
      nlinarith [le_abs_self (atomWeight A x J β z.1 z.2-removedWeight A x J β z.1 z.2),
        mul_nonneg hc0 hr]
  have ha := Summable.of_nonneg_of_le ha0 hab (hb.mul_left M)
  refine ⟨ha,?_⟩
  have hle := tsum_le_tsum hab ha (hb.mul_left M)
  rw [tsum_mul_left] at hle
  exact hle.trans_lt ((mul_lt_mul_of_pos_left (hSK x).2 hM).trans_le
    (by rw [mul_div_cancel₀ _ (ne_of_gt hM)]))

end
end MacM.EMB.C05


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

-- Explicit analytic inputs; no assumed self-map, continuity or compactness.
theorem weighted_certificate {J : Type*} [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
    (P : NormalizedInputs J) (E : J → ℝ → ℝ) (β : ℝ)
    (hw : Measurable (weight P.W E β))
    (hs : (∑' j, ∫⁻ u, weight P.W E β (j,u) ∂μh) < ⊤)
    (K : Kernels J)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hcum : CumulativeTest (weighted P.W E β)
      (weighted_rows P.W E β hw tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))) P)
    (hclosed : AESubsequence (weighted P.W E β))
    (he : WeakExtraction (weighted P.W E β))
    (hc : MetricCompactCriterion (weighted P.W E β))
    (hweak : NormImpliesWeak (weighted P.W E β))
    (hcont : MetricContinuityCriterion (weighted P.W E β)) :
    let μ := weighted P.W E β
    (region μ).Nonempty ∧ IsClosed (region μ) ∧ Convex ℝ (region μ) ∧
    (∃ M : ℝ, ∀ f ∈ region μ, ‖f‖ ≤ M) ∧
    ∃ T : region μ → region μ,
      Continuous (fun f => (T f).val) ∧
      IsCompact (Set.range (fun f => (T f).val)) ∧
      ∀ f : region μ, (fun z => (T f).val z) =ᵐ[μ]
        responseFunction μ (normalizedInputs μ
          (weighted_rows P.W E β hw tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))) P) K f := by
  dsimp only
  let μ := weighted P.W E β
  letI : IsFiniteMeasure μ := finite_from_rows P.W E β tp07_rowTonelli_proved hw hs
  let hr := weighted_rows P.W E β hw tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
  let hm : RowMeas μ := tp07_rowMeas_proved μ hr
  let D := normalizedInputs μ hr P
  have hbudget : (K.C/8)*(∑' j, budget (band D) j) ≤ 1 := hb
  have hinv : ClassicalInverseBridge := classical_inverse_bridge_proved
  obtain ⟨hn,hcl,hcv,hbd,hct,hcp⟩ :=
    normalized_schauder_hypotheses μ hr hm P K hbudget hcum (tp07_uniformToNorm_proved μ)
      hinv tp07_window_support_proved tp07_unit_mean_proved tp07_tangent_lipschitz_proved tp06_inverse_response_proved tp07_unit_integral_proved tp07_inverse_integrable_proved tp07_kernel_local_bound_proved hclosed he hc hweak hcont
  exact ⟨hn,hcl,hcv,hbd,hilbertMap μ hr hm D K hbudget,hct,hcp,
    hilbertMap_ae μ hr hm D K hbudget⟩

theorem physical_weighted_certificate {J : Type*} [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
    (P : NormalizedInputs J) (a : J → ℝ) (β : ℝ)
    (hw : Measurable (weight P.W (fun k v => a k + v^2) β))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => a k + v^2) β (j,u) ∂μh) < ⊤)
    (K : Kernels J)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hclosed : AESubsequence (weighted P.W (fun k v => a k + v^2) β))
    (he : WeakExtraction (weighted P.W (fun k v => a k + v^2) β))
    (hc : MetricCompactCriterion (weighted P.W (fun k v => a k + v^2) β))
    (hweak : NormImpliesWeak (weighted P.W (fun k v => a k + v^2) β))
    (hcont : MetricContinuityCriterion (weighted P.W (fun k v => a k + v^2) β)) :
    let μ := weighted P.W (fun k v => a k + v^2) β
    (region μ).Nonempty ∧ IsClosed (region μ) ∧ Convex ℝ (region μ) ∧
    (∃ M : ℝ, ∀ f ∈ region μ, ‖f‖ ≤ M) ∧
    ∃ T : region μ → region μ,
      Continuous (fun f => (T f).val) ∧
      IsCompact (Set.range (fun f => (T f).val)) ∧
      ∀ f : region μ, (fun z => (T f).val z) =ᵐ[μ]
        responseFunction μ (normalizedInputs μ
          (weighted_rows P.W (fun k v => a k + v^2) β hw tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))) P) K f := by
  exact weighted_certificate P (fun k v => a k + v^2) β hw hs K hb
    (tp08_cumulativeTest_proved P a β hw hs) hclosed he hc hweak hcont

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

-- B01: retain the general-energy cumulative test; discharge five Hilbert interfaces.
theorem tp08_weighted_certificate {J : Type*} [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
    (P : NormalizedInputs J) (E : J → ℝ → ℝ) (β : ℝ)
    (hw : Measurable (weight P.W E β))
    (hs : (∑' j, ∫⁻ u, weight P.W E β (j,u) ∂μh) < ⊤)
    (K : Kernels J)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hcum : CumulativeTest (weighted P.W E β)
      (weighted_rows P.W E β hw tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))) P)
    :
    let μ := weighted P.W E β
    (region μ).Nonempty ∧ IsClosed (region μ) ∧ Convex ℝ (region μ) ∧
    (∃ M : ℝ, ∀ f ∈ region μ, ‖f‖ ≤ M) ∧
    ∃ T : region μ → region μ,
      Continuous (fun f => (T f).val) ∧
      IsCompact (Set.range (fun f => (T f).val)) ∧
      ∀ f : region μ, (fun z => (T f).val z) =ᵐ[μ]
        responseFunction μ (normalizedInputs μ
          (weighted_rows P.W E β hw tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))) P) K f := by
  let μ := weighted P.W E β
  letI : IsFiniteMeasure μ := finite_from_rows P.W E β tp07_rowTonelli_proved hw hs
  exact weighted_certificate P E β hw hs K hb hcum
    (tp08_aeSubsequence_proved μ)
    (tp08_weakExtraction_proved μ)
    (tp08_metricCompactCriterion_proved μ)
    (tp08_normImpliesWeak_proved μ)
    (tp08_metricContinuityCriterion_proved μ)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

-- B02: physical energy, with all external analytical interfaces discharged.
theorem tp08_physical_weighted_certificate {J : Type*} [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
    (P : NormalizedInputs J) (a : J → ℝ) (β : ℝ)
    (hw : Measurable (weight P.W (fun k v => a k + v^2) β))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => a k + v^2) β (j,u) ∂μh) < ⊤)
    (K : Kernels J)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    :
    let μ := weighted P.W (fun k v => a k + v^2) β
    (region μ).Nonempty ∧ IsClosed (region μ) ∧ Convex ℝ (region μ) ∧
    (∃ M : ℝ, ∀ f ∈ region μ, ‖f‖ ≤ M) ∧
    ∃ T : region μ → region μ,
      Continuous (fun f => (T f).val) ∧
      IsCompact (Set.range (fun f => (T f).val)) ∧
      ∀ f : region μ, (fun z => (T f).val z) =ᵐ[μ]
        responseFunction μ (normalizedInputs μ
          (weighted_rows P.W (fun k v => a k + v^2) β hw tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))) P) K f := by
  exact tp08_weighted_certificate P (fun k v => a k + v^2) β hw hs K hb
    (tp08_cumulativeTest_proved P a β hw hs)

end
end WP14.Terminal

-- C01-R02: diagnostic only; no new scientific declarations.
open Lean in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    let s := n.toString.toLower
    if (["brouwer", "schauder", "sperner", "subdivision", "simplicialcomplex", "stdsimplex", "finite_cover", "finite_subcover", "finite_cover", "totallybounded", "isseqcompact", "iscompact_convexhull", "convex.sum_mem", "centermass_mem_convexhull", "iscompact.elim_finite", "iscompact.tendsto", "fixedpoint", "fixedpt"].any fun k => (s.splitOn k).length > 1) then
      count := count + 1
      logInfo m!"C01 DECL {n} : {ci.type}"
  logInfo m!"C01 COMPLETE {count}"

#print axioms Convex.sum_mem
#print axioms Set.Finite.isCompact_convexHull
#print axioms exists_continuous_forall_mem_convex_of_local_const
#print axioms isClosed_fixedPoints
#print axioms WP14.Terminal.tp08_physical_weighted_certificate


namespace WP14.Sperner
open Finset
variable {V : Type*} [DecidableEq V]

theorem face_strict_card {A B : Finset V} (h : A ⊂ B) :
    A.card < B.card := Finset.card_lt_card h

theorem face_one_extension {A B : Finset V} (h : A ⊆ B)
    (hc : B.card = A.card + 1) :
    ∃ x ∈ B, x ∉ A ∧ B = insert x A := by
  obtain ⟨x, hx, hxa⟩ := Finset.exists_mem_not_mem_of_card_lt_card
    (show A.card < B.card by omega)
  refine ⟨x, hx, hxa, ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hx
    · exact h hz
  · rw [Finset.card_insert_of_not_mem hxa, hc]

theorem face_two_difference {A B : Finset V} (h : A ⊆ B)
    (hc : B.card = A.card + 2) :
    ∃ x y : V, x ≠ y ∧ B \ A = {x, y} := by
  apply Finset.card_eq_two.mp
  rw [Finset.card_sdiff h, hc]
  omega

theorem face_two_intermediates {A B : Finset V} (h : A ⊆ B)
    (hc : B.card = A.card + 2) :
    ∃ C D : Finset V, C ≠ D ∧
      ∀ E : Finset V, (A ⊆ E ∧ E ⊆ B ∧ E.card = A.card + 1) ↔
        E = C ∨ E = D := by
  obtain ⟨x, y, hxy, hd⟩ := face_two_difference h hc
  have hx : x ∈ B \ A := by rw [hd]; simp
  have hy : y ∈ B \ A := by rw [hd]; simp
  have hxa := (Finset.mem_sdiff.mp hx).2
  have hya := (Finset.mem_sdiff.mp hy).2
  refine ⟨insert x A, insert y A, ?_, ?_⟩
  · intro he
    have hm : x ∈ insert y A := by rw [← he]; simp
    exact (Finset.mem_insert.mp hm).elim hxy hxa
  · intro E
    constructor
    · rintro ⟨ha, hb, he⟩
      obtain ⟨z, hz, hza, rfl⟩ := face_one_extension ha he
      have hz' : z ∈ B \ A := Finset.mem_sdiff.mpr ⟨hb hz, hza⟩
      rw [hd] at hz'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
      rcases hz' with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · refine ⟨?_, ?_, Finset.card_insert_of_not_mem hxa⟩
        · intro z hz
          exact Finset.mem_insert_of_mem hz
        · intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact (Finset.mem_sdiff.mp hx).1
          · exact h hz
      · refine ⟨?_, ?_, Finset.card_insert_of_not_mem hya⟩
        · intro z hz
          exact Finset.mem_insert_of_mem hz
        · intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact (Finset.mem_sdiff.mp hy).1
          · exact h hz
end WP14.Sperner


namespace WP14.Sperner
open Finset
variable {V : Type*} [DecidableEq V]

theorem chain_rank_injective (C : Finset (Finset V))
    (h : ∀ A ∈ C, ∀ D ∈ C, A ⊆ D ∨ D ⊆ A) :
    Set.InjOn Finset.card (↑C : Set (Finset V)) := by
  intro A ha D hd he
  rcases h A ha D hd with hs | hs
  · exact Finset.eq_of_subset_of_card_le hs (by omega)
  · exact (Finset.eq_of_subset_of_card_le hs (by omega)).symm

theorem chain_rank_bounds (C : Finset (Finset V)) (B : Finset V)
    (h : ∀ A ∈ C, A.Nonempty ∧ A ⊆ B) :
    C.image Finset.card ⊆ Finset.Icc 1 B.card := by
  intro k hk
  obtain ⟨A, ha, rfl⟩ := Finset.mem_image.mp hk
  exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (h A ha).1,
    Finset.card_le_card (h A ha).2⟩

theorem chain_rank_card_le (C : Finset (Finset V)) (B : Finset V)
    (h : ∀ A ∈ C, A ⊆ B ∧ A.Nonempty)
    (hc : ∀ A ∈ C, ∀ D ∈ C, A ⊆ D ∨ D ⊆ A) :
    C.card ≤ B.card := by
  have hi := Finset.card_image_of_injOn (chain_rank_injective C hc)
  have hb := Finset.card_le_card (chain_rank_bounds C B
    (fun A ha => ⟨(h A ha).2, (h A ha).1⟩))
  rw [hi, Nat.card_Icc] at hb
  omega

theorem full_chain_rank_image (C : Finset (Finset V)) (B : Finset V)
    (h : ∀ A ∈ C, A.Nonempty ∧ A ⊆ B)
    (hc : ∀ A ∈ C, ∀ D ∈ C, A ⊆ D ∨ D ⊆ A)
    (hn : C.card = B.card) :
    C.image Finset.card = Finset.Icc 1 B.card := by
  apply Finset.eq_of_subset_of_card_le (chain_rank_bounds C B h)
  rw [Finset.card_image_of_injOn (chain_rank_injective C hc), Nat.card_Icc, hn]
  omega

theorem full_chain_unique_rank (C : Finset (Finset V)) (B : Finset V)
    (h : ∀ A ∈ C, A.Nonempty ∧ A ⊆ B)
    (hc : ∀ A ∈ C, ∀ D ∈ C, A ⊆ D ∨ D ⊆ A)
    (hn : C.card = B.card) (k : ℕ) (hk : k ∈ Finset.Icc 1 B.card) :
    ∃! A : Finset V, A ∈ C ∧ A.card = k := by
  rw [← full_chain_rank_image C B h hc hn] at hk
  obtain ⟨A, ha, he⟩ := Finset.mem_image.mp hk
  refine ⟨A, ⟨ha, he⟩, ?_⟩
  intro D hd
  exact chain_rank_injective C hc hd.1 ha (hd.2.trans he.symm)

theorem chain_missing_rank (C : Finset (Finset V)) (B : Finset V)
    (h : ∀ A ∈ C, A.Nonempty ∧ A ⊆ B)
    (hc : ∀ A ∈ C, ∀ D ∈ C, A ⊆ D ∨ D ⊆ A)
    (hn : C.card + 1 = B.card) :
    ∃! k : ℕ, k ∈ Finset.Icc 1 B.card ∧ k ∉ C.image Finset.card := by
  have he : (Finset.Icc 1 B.card).card = (C.image Finset.card).card + 1 := by
    rw [Nat.card_Icc, Finset.card_image_of_injOn (chain_rank_injective C hc)]
    omega
  obtain ⟨k, hk, hkn, heq⟩ := face_one_extension (chain_rank_bounds C B h) he
  refine ⟨k, ⟨hk, hkn⟩, ?_⟩
  intro j hj
  have hj' := hj.1
  rw [heq] at hj'
  exact (Finset.mem_insert.mp hj').elim id (fun hm => False.elim (hj.2 hm))
end WP14.Sperner


namespace WP14.Sperner
open Finset
variable {V : Type*} [DecidableEq V]

def FaceChain (C : Finset (Finset V)) (B : Finset V) : Prop :=
  (∀ A ∈ C, A.Nonempty ∧ A ⊆ B) ∧
  (∀ A ∈ C, ∀ D ∈ C, A ⊆ D ∨ D ⊆ A)

def MaximalFaceChain (C : Finset (Finset V)) (B : Finset V) : Prop :=
  FaceChain C B ∧ ∀ D : Finset (Finset V), FaceChain D B → C ⊆ D → D = C

theorem face_intermediate_rank {A B : Finset V} (h : A ⊆ B)
    (k : ℕ) (ha : A.card ≤ k) (hb : k ≤ B.card) :
    ∃ E, A ⊆ E ∧ E ⊆ B ∧ E.card = k :=
  Finset.exists_subsuperset_card_eq h ha hb

theorem chain_rank_orders_faces {A D : Finset V}
    (h : A ⊆ D ∨ D ⊆ A) (hc : A.card ≤ D.card) : A ⊆ D := by
  rcases h with h | h
  · exact h
  · have he := Finset.eq_of_subset_of_card_le h hc
    rw [he]

theorem chain_insert_missing_rank (C : Finset (Finset V)) (B : Finset V)
    (h : FaceChain C B) (k : ℕ) (hk : 1 ≤ k) (hkb : k ≤ B.card)
    (hm : k ∉ C.image Finset.card) :
    ∃ E : Finset V, E.card = k ∧ E ∉ C ∧ FaceChain (insert E C) B := by
  classical
  let S := insert (∅ : Finset V) (C.filter fun A => A.card < k)
  have hs : S.Nonempty := ⟨∅, by simp [S]⟩
  let R := S.image Finset.card
  have hr : R.Nonempty := ⟨0, Finset.mem_image.mpr ⟨∅, by simp [S], by simp⟩⟩
  obtain ⟨L, hl, hL⟩ := Finset.mem_image.mp (Finset.max'_mem R hr)
  have hl' : L = ∅ ∨ L ∈ C ∧ L.card < k := by
    simpa [S] using hl
  have hlk : L.card < k := by
    rcases hl' with he | he
    · simp [he]; omega
    · exact he.2
  have hlb : L ⊆ B := by
    rcases hl' with he | he
    · simp [he]
    · exact (h.1 L he.1).2
  let T := insert B (C.filter fun A => k < A.card)
  let Q := T.image Finset.card
  have hq : Q.Nonempty := ⟨B.card, Finset.mem_image.mpr ⟨B, by simp [T], rfl⟩⟩
  obtain ⟨U, hu, hU⟩ := Finset.mem_image.mp (Finset.min'_mem Q hq)
  have hu' : U = B ∨ U ∈ C ∧ k < U.card := by
    simpa [T] using hu
  have huk : k ≤ U.card := by
    rcases hu' with he | he
    · simpa [he] using hkb
    · omega
  have hub : U ⊆ B := by
    rcases hu' with he | he
    · simp [he]
    · exact (h.1 U he.1).2
  have hlu : L ⊆ U := by
    rcases hl' with he | he
    · simp [he]
    · rcases hu' with huB | huC
      · simpa [huB] using hlb
      · exact chain_rank_orders_faces (h.2 L he.1 U huC.1) (by omega)
  obtain ⟨E, hle, heu, hek⟩ := face_intermediate_rank hlu k (by omega) huk
  have hEn : E ∉ C := fun he => hm (Finset.mem_image.mpr ⟨E, he, hek⟩)
  have hcomp : ∀ A ∈ C, A ⊆ E ∨ E ⊆ A := by
    intro A ha
    have hne : A.card ≠ k := fun he => hm (Finset.mem_image.mpr ⟨A, ha, he⟩)
    by_cases hlt : A.card < k
    · left
      have haS : A ∈ S := by simp [S, ha, hlt]
      have hmax := Finset.le_max' R A.card (Finset.mem_image.mpr ⟨A, haS, rfl⟩)
      have haL : A ⊆ L := by
        rcases hl' with he | he
        · apply chain_rank_orders_faces (Or.inr (by simp [he]))
          omega
        · exact chain_rank_orders_faces (h.2 A ha L he.1) (by omega)
      exact haL.trans hle
    · right
      have hgt : k < A.card := by omega
      have haT : A ∈ T := by simp [T, ha, hgt]
      have hmin := Finset.min'_le Q A.card (Finset.mem_image.mpr ⟨A, haT, rfl⟩)
      have hUA : U ⊆ A := by
        rcases hu' with he | he
        · apply chain_rank_orders_faces (Or.inr (by simpa [he] using (h.1 A ha).2))
          omega
        · exact chain_rank_orders_faces (h.2 U he.1 A ha) (by omega)
      exact heu.trans hUA
  refine ⟨E, hek, hEn, ?_, ?_⟩
  · intro A ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact ⟨Finset.card_pos.mp (by omega), heu.trans hub⟩
    · exact h.1 A ha
  · intro A ha D hd
    rcases Finset.mem_insert.mp ha with hAE | haC
    · rcases Finset.mem_insert.mp hd with hDE | hdC
      · rw [hAE, hDE]
        exact Or.inl (fun _ hx => hx)
      · rw [hAE]
        exact (hcomp D hdC).symm
    · rcases Finset.mem_insert.mp hd with hDE | hdC
      · rw [hDE]
        exact hcomp A haC
      · exact h.2 A haC D hdC

theorem full_chain_is_maximal (C : Finset (Finset V)) (B : Finset V)
    (h : FaceChain C B) (hn : C.card = B.card) : MaximalFaceChain C B := by
  refine ⟨h, ?_⟩
  intro D hd hs
  have hb := chain_rank_card_le D B (fun A ha => ⟨(hd.1 A ha).2, (hd.1 A ha).1⟩) hd.2
  exact (Finset.eq_of_subset_of_card_le hs (by omega)).symm

theorem maximal_chain_is_full (C : Finset (Finset V)) (B : Finset V)
    (h : MaximalFaceChain C B) : C.card = B.card := by
  have hb := chain_rank_card_le C B (fun A ha => ⟨(h.1.1 A ha).2, (h.1.1 A ha).1⟩) h.1.2
  by_contra hn
  have hi := Finset.card_image_of_injOn (chain_rank_injective C h.1.2)
  have hc : (C.image Finset.card).card < (Finset.Icc 1 B.card).card := by
    rw [hi, Nat.card_Icc]
    omega
  obtain ⟨k, hk, hm⟩ := Finset.exists_mem_not_mem_of_card_lt_card hc
  obtain ⟨E, _, he, hE⟩ := chain_insert_missing_rank C B h.1 k
    (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 hm
  have heq := h.2 (insert E C) hE (fun _ ha => Finset.mem_insert_of_mem ha)
  exact he (by rw [← heq]; simp)

theorem maximal_chain_iff_full (C : Finset (Finset V)) (B : Finset V)
    (h : FaceChain C B) : MaximalFaceChain C B ↔ C.card = B.card :=
  ⟨maximal_chain_is_full C B, full_chain_is_maximal C B h⟩
end WP14.Sperner


namespace WP14.Sperner
open Finset
variable {V : Type*} [DecidableEq V]

def IsFaceComplex (K : Finset (Finset V)) : Prop :=
  ∀ A ∈ K, ∀ B ⊆ A, B ∈ K

def nonemptyFaces (K : Finset (Finset V)) : Finset (Finset V) :=
  K.filter fun A => A.Nonempty

noncomputable def subdivision (K : Finset (Finset V)) :
    Finset (Finset (Finset V)) := by
  classical
  exact (nonemptyFaces K).powerset.filter
    (fun C => ∀ A ∈ C, ∀ D ∈ C, A ⊆ D ∨ D ⊆ A)

theorem mem_nonemptyFaces (K : Finset (Finset V)) (A : Finset V) :
    A ∈ nonemptyFaces K ↔ A ∈ K ∧ A.Nonempty := by
  unfold nonemptyFaces
  exact Finset.mem_filter

theorem mem_subdivision (K : Finset (Finset V)) (C : Finset (Finset V)) :
    C ∈ subdivision K ↔
      (∀ A ∈ C, A ∈ K ∧ A.Nonempty) ∧
      (∀ A ∈ C, ∀ D ∈ C, A ⊆ D ∨ D ⊆ A) := by
  classical
  unfold subdivision
  rw [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hs, hc⟩
    exact ⟨fun A ha => (mem_nonemptyFaces K A).mp (hs ha), hc⟩
  · rintro ⟨hs, hc⟩
    exact ⟨fun A ha => (mem_nonemptyFaces K A).mpr (hs A ha), hc⟩

theorem subdivision_empty_mem (K : Finset (Finset V)) :
    (∅ : Finset (Finset V)) ∈ subdivision K := by
  apply (mem_subdivision K _).mpr
  simp

theorem subdivision_singleton_mem (K : Finset (Finset V)) (A : Finset V) :
    ({A} : Finset (Finset V)) ∈ subdivision K ↔ A ∈ K ∧ A.Nonempty := by
  rw [mem_subdivision]
  constructor
  · intro h
    exact h.1 A (Finset.mem_singleton_self A)
  · intro h
    refine ⟨?_, ?_⟩
    · intro D hd
      rw [Finset.mem_singleton.mp hd]
      exact h
    · intro D hd E he
      rw [Finset.mem_singleton.mp hd, Finset.mem_singleton.mp he]
      exact Or.inl (fun _ hx => hx)

theorem subdivision_downward_closed (K : Finset (Finset V))
    {C D : Finset (Finset V)} (hc : C ∈ subdivision K) (hd : D ⊆ C) :
    D ∈ subdivision K := by
  have h := (mem_subdivision K C).mp hc
  exact (mem_subdivision K D).mpr
    ⟨fun A ha => h.1 A (hd ha),
      fun A ha E he => h.2 A (hd ha) E (hd he)⟩

theorem subdivision_isFaceComplex (K : Finset (Finset V)) :
    IsFaceComplex (subdivision K) := by
  intro C hc D hd
  exact subdivision_downward_closed K hc hd
end WP14.Sperner


namespace WP14.Sperner
open Finset
variable {V : Type*} [DecidableEq V]

def IsFacet (K : Finset (Finset V)) (A : Finset V) : Prop :=
  A ∈ K ∧ ∀ B ∈ K, A ⊆ B → B = A

def IsPure (K : Finset (Finset V)) (N : ℕ) : Prop :=
  K.Nonempty ∧ ∀ A, IsFacet K A → A.card = N

theorem face_exists_facet (K : Finset (Finset V)) (A : Finset V)
    (ha : A ∈ K) : ∃ B, IsFacet K B ∧ A ⊆ B := by
  classical
  let S := K.filter fun B => A ⊆ B
  let R := S.image Finset.card
  have haS : A ∈ S := by simp [S, ha]
  have hr : R.Nonempty := ⟨A.card, Finset.mem_image.mpr ⟨A, haS, rfl⟩⟩
  obtain ⟨B, hb, hB⟩ := Finset.mem_image.mp (Finset.max'_mem R hr)
  have hb' : B ∈ K ∧ A ⊆ B := Finset.mem_filter.mp hb
  refine ⟨B, ⟨hb'.1, ?_⟩, hb'.2⟩
  intro D hd hbd
  have hdS : D ∈ S := Finset.mem_filter.mpr ⟨hd, hb'.2.trans hbd⟩
  have hm := Finset.le_max' R D.card (Finset.mem_image.mpr ⟨D, hdS, rfl⟩)
  exact (Finset.eq_of_subset_of_card_le hbd (by omega)).symm

theorem subdivision_chain_has_top (K : Finset (Finset V))
    (C : Finset (Finset V)) (hc : C ∈ subdivision K) (hn : C.Nonempty) :
    ∃ B ∈ C, ∀ A ∈ C, A ⊆ B := by
  classical
  let R := C.image Finset.card
  obtain ⟨A, ha⟩ := hn
  have hr : R.Nonempty := ⟨A.card, Finset.mem_image.mpr ⟨A, ha, rfl⟩⟩
  obtain ⟨B, hb, hB⟩ := Finset.mem_image.mp (Finset.max'_mem R hr)
  refine ⟨B, hb, ?_⟩
  intro D hd
  have hm := Finset.le_max' R D.card (Finset.mem_image.mpr ⟨D, hd, rfl⟩)
  exact chain_rank_orders_faces ((mem_subdivision K C).mp hc |>.2 D hd B hb) (by omega)

theorem faceChain_mem_subdivision (K : Finset (Finset V))
    (hK : IsFaceComplex K) {B : Finset V} (hb : B ∈ K)
    {C : Finset (Finset V)} (hc : FaceChain C B) : C ∈ subdivision K :=
  (mem_subdivision K C).mpr
    ⟨fun A ha => ⟨hK B hb A (hc.1 A ha).2, (hc.1 A ha).1⟩, hc.2⟩

theorem subdivision_facet_top_is_facet (K : Finset (Finset V))
    (C : Finset (Finset V)) (hc : IsFacet (subdivision K) C)
    {B : Finset V} (hb : B ∈ C) (ht : ∀ A ∈ C, A ⊆ B) :
    IsFacet K B := by
  have h := (mem_subdivision K C).mp hc.1
  refine ⟨(h.1 B hb).1, ?_⟩
  intro D hd hbd
  have hn : D.Nonempty := by
    obtain ⟨x, hx⟩ := (h.1 B hb).2
    exact ⟨x, hbd hx⟩
  have hi : insert D C ∈ subdivision K := by
    apply (mem_subdivision K _).mpr
    refine ⟨?_, ?_⟩
    · intro A ha
      rcases Finset.mem_insert.mp ha with he | haC
      · rw [he]
        exact ⟨hd, hn⟩
      · exact h.1 A haC
    · intro A ha E he
      rcases Finset.mem_insert.mp ha with haD | haC
      · rcases Finset.mem_insert.mp he with heD | heC
        · rw [haD, heD]
          exact Or.inl (fun _ hx => hx)
        · rw [haD]
          exact Or.inr ((ht E heC).trans hbd)
      · rcases Finset.mem_insert.mp he with heD | heC
        · rw [heD]
          exact Or.inl ((ht A haC).trans hbd)
        · exact h.2 A haC E heC
  have he := hc.2 (insert D C) hi (fun _ ha => Finset.mem_insert_of_mem ha)
  have hdC : D ∈ C := by rw [← he]; exact Finset.mem_insert_self D C
  exact Finset.Subset.antisymm (ht D hdC) hbd

theorem subdivision_facet_iff (K : Finset (Finset V))
    (hK : IsFaceComplex K) (hn : K.Nonempty) (C : Finset (Finset V)) :
    IsFacet (subdivision K) C ↔ ∃ B, IsFacet K B ∧ MaximalFaceChain C B := by
  constructor
  · intro hc
    by_cases hC : C.Nonempty
    · obtain ⟨B, hb, ht⟩ := subdivision_chain_has_top K C hc.1 hC
      have hf := subdivision_facet_top_is_facet K C hc hb ht
      have h := (mem_subdivision K C).mp hc.1
      refine ⟨B, hf, ⟨⟨fun A ha => ⟨(h.1 A ha).2, ht A ha⟩, h.2⟩, ?_⟩⟩
      intro D hd hs
      exact hc.2 D (faceChain_mem_subdivision K hK hf.1 hd) hs
    · have he : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
      obtain ⟨A, ha⟩ := hn
      obtain ⟨B, hb, _⟩ := face_exists_facet K A ha
      have hB : B = ∅ := by
        by_contra hne
        have hbn : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
        have hs := (subdivision_singleton_mem K B).mpr ⟨hb.1, hbn⟩
        have heq := hc.2 {B} hs (by simp [he])
        have hm := Finset.mem_singleton_self B
        rw [heq, he] at hm
        exact Finset.not_mem_empty B hm
      refine ⟨B, hb, (full_chain_is_maximal C B ?_ (by simp [he, hB]))⟩
      simp [FaceChain, he]
  · rintro ⟨B, hb, hc⟩
    refine ⟨faceChain_mem_subdivision K hK hb.1 hc.1, ?_⟩
    intro D hd hs
    by_cases hD : D.Nonempty
    · obtain ⟨E, he, ht⟩ := subdivision_chain_has_top K D hd hD
      have h := (mem_subdivision K D).mp hd
      have hcard := maximal_chain_is_full C B hc
      have hBE : B ⊆ E := by
        by_cases hbn : B.Nonempty
        · have hfull := full_chain_rank_image C B hc.1.1 hc.1.2 hcard
          have hm : B.card ∈ C.image Finset.card := by
            rw [hfull]
            exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hbn, le_rfl⟩
          obtain ⟨A, ha, hA⟩ := Finset.mem_image.mp hm
          have heq := Finset.eq_of_subset_of_card_le (hc.1.1 A ha).2 (by omega)
          rw [← heq]
          exact ht A (hs ha)
        · have heq := Finset.not_nonempty_iff_eq_empty.mp hbn
          simp [heq]
      have heq := hb.2 E (h.1 E he).1 hBE
      exact hc.2 D ⟨fun A ha => ⟨(h.1 A ha).2, by simpa [heq] using ht A ha⟩, h.2⟩ hs
    · have he := Finset.not_nonempty_iff_eq_empty.mp hD
      exact Finset.Subset.antisymm (by simp [he]) hs

theorem subdivision_preserves_purity (K : Finset (Finset V))
    (hK : IsFaceComplex K) (N : ℕ) (hp : IsPure K N) :
    IsPure (subdivision K) N := by
  refine ⟨⟨∅, subdivision_empty_mem K⟩, ?_⟩
  intro C hc
  obtain ⟨B, hb, hchain⟩ := (subdivision_facet_iff K hK hp.1 C).mp hc
  exact (maximal_chain_is_full C B hchain).trans (hp.2 B hb)
end WP14.Sperner


namespace WP14.Sperner
open Finset
variable {V : Type*} [DecidableEq V]

noncomputable def incidentFacets (K : Finset (Finset V)) (A : Finset V) :
    Finset (Finset V) := by
  classical
  exact K.filter fun B => IsFacet K B ∧ A ⊆ B

theorem mem_incidentFacets (K : Finset (Finset V)) (A B : Finset V) :
    B ∈ incidentFacets K A ↔ IsFacet K B ∧ A ⊆ B := by
  classical
  unfold incidentFacets
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.1.1, h⟩⟩

theorem pure_face_card_le (K : Finset (Finset V)) (N : ℕ)
    (hp : IsPure K N) {A : Finset V} (ha : A ∈ K) : A.card ≤ N := by
  obtain ⟨B, hb, hs⟩ := face_exists_facet K A ha
  rw [← hp.2 B hb]
  exact Finset.card_le_card hs

theorem ridge_missing_nonmaximal_rank (C : Finset (Finset V)) (B : Finset V)
    (h : FaceChain C B) (hb : B ∈ C) (hn : C.card + 1 = B.card) :
    ∃ r : ℕ, 1 ≤ r ∧ r < B.card ∧ r ∉ C.image Finset.card ∧
      ∀ k, 1 ≤ k → k ≤ B.card → k ≠ r → k ∈ C.image Finset.card := by
  obtain ⟨r, hr, hu⟩ := chain_missing_rank C B h.1 h.2 hn
  have hrb := Finset.mem_Icc.mp hr.1
  have ht : B.card ∈ C.image Finset.card := Finset.mem_image.mpr ⟨B, hb, rfl⟩
  have hne : r ≠ B.card := fun he => hr.2 (he ▸ ht)
  refine ⟨r, hrb.1, by omega, hr.2, ?_⟩
  intro k hk hkb hkr
  by_contra hm
  exact hkr (hu k ⟨Finset.mem_Icc.mpr ⟨hk, hkb⟩, hm⟩)

theorem ridge_adjacent_faces (C : Finset (Finset V)) (B : Finset V)
    (h : FaceChain C B) (r : ℕ) (hr : 1 ≤ r) (hrb : r < B.card)
    (hall : ∀ k, 1 ≤ k → k ≤ B.card → k ≠ r → k ∈ C.image Finset.card) :
    ∃ L U : Finset V, (L = ∅ ∨ L ∈ C) ∧ U ∈ C ∧
      L.card + 1 = r ∧ U.card = r + 1 ∧ L ⊆ U := by
  obtain ⟨U, hu, huc⟩ := Finset.mem_image.mp (hall (r+1) (by omega) (by omega) (by omega))
  by_cases he : r = 1
  · exact ⟨∅, U, Or.inl rfl, hu, by simp [he], huc, by simp⟩
  · obtain ⟨L, hl, hlc⟩ := Finset.mem_image.mp (hall (r-1) (by omega) (by omega) (by omega))
    exact ⟨L, U, Or.inr hl, hu, by omega, huc,
      chain_rank_orders_faces (h.2 L hl U hu) (by omega)⟩

theorem ridge_intermediate_comparable (C : Finset (Finset V)) (B : Finset V)
    (h : FaceChain C B) (r : ℕ) (hr : 1 ≤ r)
    (hm : r ∉ C.image Finset.card) {L U E : Finset V}
    (hl : L = ∅ ∨ L ∈ C) (hu : U ∈ C)
    (hlc : L.card + 1 = r) (huc : U.card = r + 1)
    (hle : L ⊆ E) (heu : E ⊆ U) (hec : E.card = r) :
    E ∉ C ∧ FaceChain (insert E C) B := by
  have hen : E ∉ C := by
    intro he
    exact hm (Finset.mem_image.mpr ⟨E, he, hec⟩)
  have hcomp : ∀ A ∈ C, A ⊆ E ∨ E ⊆ A := by
    intro A ha
    have hne : A.card ≠ r := fun he => hm (Finset.mem_image.mpr ⟨A, ha, he⟩)
    by_cases ha' : A.card < r
    · left
      apply Finset.Subset.trans _ hle
      rcases hl with he | hl'
      · have hc := Finset.card_pos.mpr (h.1 A ha).1
        rw [he, Finset.card_empty] at hlc
        omega
      · exact chain_rank_orders_faces (h.2 A ha L hl') (by omega)
    · exact Or.inr (heu.trans (chain_rank_orders_faces (h.2 U hu A ha) (by omega)))
  refine ⟨hen, ⟨?_, ?_⟩⟩
  · intro A ha
    rcases Finset.mem_insert.mp ha with he | ha'
    · rw [he]
      exact ⟨Finset.card_pos.mp (by omega), heu.trans (h.1 U hu).2⟩
    · exact h.1 A ha'
  · intro A ha D hd
    rcases Finset.mem_insert.mp ha with he | ha'
    · rcases Finset.mem_insert.mp hd with hd' | hd'
      · rw [he, hd']
        exact Or.inl (fun _ hx => hx)
      · rw [he]
        exact (hcomp D hd').symm
    · rcases Finset.mem_insert.mp hd with he | hd'
      · rw [he]
        exact hcomp A ha'
      · exact h.2 A ha' D hd'

theorem ridge_completion_iff (K : Finset (Finset V)) (hK : IsFaceComplex K)
    (N : ℕ) (hp : IsPure K N) (C : Finset (Finset V)) (B : Finset V)
    (hb : IsFacet K B) (h : FaceChain C B) (ht : B ∈ C)
    (hn : C.card + 1 = N) (r : ℕ) (hr : 1 ≤ r)
    (hm : r ∉ C.image Finset.card) {L U : Finset V}
    (hl : L = ∅ ∨ L ∈ C) (hu : U ∈ C)
    (hlc : L.card + 1 = r) (huc : U.card = r + 1)
    (D : Finset (Finset V)) :
    D ∈ incidentFacets (subdivision K) C ↔
      ∃ E : Finset V, L ⊆ E ∧ E ⊆ U ∧ E.card = r ∧ D = insert E C := by
  have hbc := hp.2 B hb
  constructor
  · intro hd
    obtain ⟨hf, hs⟩ := (mem_incidentFacets _ _ _).mp hd
    have hdc := (subdivision_preserves_purity K hK N hp).2 D hf
    obtain ⟨E, he, hen, heq⟩ := face_one_extension hs (by omega)
    obtain ⟨F, hf', hc⟩ := (subdivision_facet_iff K hK hp.1 D).mp hf
    have hBF := (hc.1.1 B (hs ht)).2
    have hFB := hb.2 F hf'.1 hBF
    have hchain : FaceChain D B := by simpa [hFB] using hc.1
    have hfull := full_chain_rank_image D B hchain.1 hchain.2 (by omega)
    have hrb : r ≤ B.card := by
      have hh := Finset.card_le_card (h.1 U hu).2
      omega
    have hri : r ∈ D.image Finset.card := by
      rw [hfull]
      exact Finset.mem_Icc.mpr ⟨hr, hrb⟩
    obtain ⟨A, ha, hac⟩ := Finset.mem_image.mp hri
    have haE : A = E := by
      rw [heq] at ha
      exact (Finset.mem_insert.mp ha).elim id (fun hh => False.elim (hm (Finset.mem_image.mpr ⟨A, hh, hac⟩)))
    have hec : E.card = r := by simpa [haE] using hac
    refine ⟨E, ?_, ?_, hec, heq⟩
    · rcases hl with hl' | hl'
      · simp [hl']
      · exact chain_rank_orders_faces (hchain.2 L (hs hl') E he) (by omega)
    · exact chain_rank_orders_faces (hchain.2 E he U (hs hu)) (by omega)
  · rintro ⟨E, hle, heu, hec, rfl⟩
    obtain ⟨hen, hc⟩ := ridge_intermediate_comparable C B h r hr hm hl hu hlc huc hle heu hec
    have hcard : (insert E C).card = B.card := by
      rw [Finset.card_insert_of_not_mem hen]
      omega
    exact (mem_incidentFacets _ _ _).mpr
      ⟨(subdivision_facet_iff K hK hp.1 _).mpr ⟨B, hb, full_chain_is_maximal _ _ hc hcard⟩,
        Finset.subset_insert E C⟩

theorem ridge_interior_exactly_two (K : Finset (Finset V)) (hK : IsFaceComplex K)
    (N : ℕ) (hp : IsPure K N) (C : Finset (Finset V)) (B : Finset V)
    (hb : IsFacet K B) (h : FaceChain C B) (ht : B ∈ C)
    (hn : C.card + 1 = N) :
    (incidentFacets (subdivision K) C).card = 2 := by
  classical
  have hbc := hp.2 B hb
  obtain ⟨r, hr, hrb, hm, hall⟩ := ridge_missing_nonmaximal_rank C B h ht (by omega)
  obtain ⟨L, U, hl, hu, hlc, huc, hlu⟩ := ridge_adjacent_faces C B h r hr hrb hall
  obtain ⟨E, F, hef, hiff⟩ := face_two_intermediates hlu (by omega)
  have he := (hiff E).mpr (Or.inl rfl)
  have hf := (hiff F).mpr (Or.inr rfl)
  have hen : E ∉ C := fun hh => hm (Finset.mem_image.mpr ⟨E, hh, by omega⟩)
  have hfn : F ∉ C := fun hh => hm (Finset.mem_image.mpr ⟨F, hh, by omega⟩)
  apply Finset.card_eq_two.mpr
  refine ⟨insert E C, insert F C, ?_, ?_⟩
  · intro heq
    have hh : E ∈ insert F C := by rw [← heq]; exact Finset.mem_insert_self E C
    exact (Finset.mem_insert.mp hh).elim hef hen
  · ext D
    rw [ridge_completion_iff K hK N hp C B hb h ht hn r hr hm hl hu hlc huc]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨G, hlg, hgu, hgc, rfl⟩
      rcases (hiff G).mp ⟨hlg, hgu, by omega⟩ with hg | hg
      · exact Or.inl (by rw [hg])
      · exact Or.inr (by rw [hg])
    · rintro (rfl | rfl)
      · exact ⟨E, he.1, he.2.1, by omega, rfl⟩
      · exact ⟨F, hf.1, hf.2.1, by omega, rfl⟩
end WP14.Sperner


namespace WP14.Sperner
open Finset
variable {V : Type*} [DecidableEq V]

theorem ridge_full_chain_top (C : Finset (Finset V)) (A : Finset V)
    (h : FaceChain C A) (hc : C.card = A.card) (ha : A.Nonempty) :
    A ∈ C := by
  have hi := full_chain_rank_image C A h.1 h.2 hc
  have hm : A.card ∈ C.image Finset.card := by
    rw [hi]
    exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr ha, le_rfl⟩
  obtain ⟨B, hb, hbc⟩ := Finset.mem_image.mp hm
  have he := Finset.eq_of_subset_of_card_le (h.1 B hb).2 (by omega)
  simpa [he] using hb

theorem ridge_top_extension_chain (C : Finset (Finset V)) (A B : Finset V)
    (h : FaceChain C A) (hc : C.card = A.card)
    (hab : A ⊆ B) (hb : A.card + 1 = B.card) :
    B ∉ C ∧ MaximalFaceChain (insert B C) B := by
  have hn : B ∉ C := by
    intro hm
    have hh := Finset.card_le_card (h.1 B hm).2
    omega
  have hbn : B.Nonempty := Finset.card_pos.mp (by omega)
  have hchain : FaceChain (insert B C) B := by
    refine ⟨?_, ?_⟩
    · intro E he
      rcases Finset.mem_insert.mp he with he | he
      · rw [he]
        exact ⟨hbn, fun _ hx => hx⟩
      · exact ⟨(h.1 E he).1, (h.1 E he).2.trans hab⟩
    · intro E he F hf
      rcases Finset.mem_insert.mp he with he | he
      · rcases Finset.mem_insert.mp hf with hf | hf
        · rw [he, hf]
          exact Or.inl (fun _ hx => hx)
        · rw [he]
          exact Or.inr ((h.1 F hf).2.trans hab)
      · rcases Finset.mem_insert.mp hf with hf | hf
        · rw [hf]
          exact Or.inl ((h.1 E he).2.trans hab)
        · exact h.2 E he F hf
  exact ⟨hn, full_chain_is_maximal _ _ hchain (by rw [Finset.card_insert_of_not_mem hn]; omega)⟩

theorem ridge_top_completion_mem (K : Finset (Finset V)) (hK : IsFaceComplex K)
    (N : ℕ) (hp : IsPure K N) (C : Finset (Finset V)) (A B : Finset V)
    (h : FaceChain C A) (hc : C.card = A.card) (ha : A.card + 1 = N)
    (hb : B ∈ incidentFacets K A) :
    insert B C ∈ incidentFacets (subdivision K) C := by
  obtain ⟨hf, hs⟩ := (mem_incidentFacets K A B).mp hb
  have hbc := hp.2 B hf
  obtain ⟨_, hm⟩ := ridge_top_extension_chain C A B h hc hs (by omega)
  exact (mem_incidentFacets _ _ _).mpr
    ⟨(subdivision_facet_iff K hK hp.1 _).mpr ⟨B, hf, hm⟩, Finset.subset_insert B C⟩

theorem ridge_top_completion_iff (K : Finset (Finset V)) (hK : IsFaceComplex K)
    (N : ℕ) (hp : IsPure K N) (C : Finset (Finset V)) (A : Finset V)
    (h : FaceChain C A) (hc : C.card = A.card) (ha : A.card + 1 = N)
    (D : Finset (Finset V)) :
    D ∈ incidentFacets (subdivision K) C ↔
      ∃ B ∈ incidentFacets K A, D = insert B C := by
  constructor
  · intro hd
    obtain ⟨hf, hs⟩ := (mem_incidentFacets _ _ _).mp hd
    obtain ⟨B, hb, hm⟩ := (subdivision_facet_iff K hK hp.1 D).mp hf
    have hbc := hp.2 B hb
    have hab : A ⊆ B := by
      by_cases han : A.Nonempty
      · exact (hm.1.1 A (hs (ridge_full_chain_top C A h hc han))).2
      · have he := Finset.not_nonempty_iff_eq_empty.mp han
        simp [he]
    have hbd : B ∈ D := ridge_full_chain_top D B hm.1
      (maximal_chain_is_full D B hm) (Finset.card_pos.mp (by omega))
    have hbn : B ∉ C := by
      intro hh
      have hle := Finset.card_le_card (h.1 B hh).2
      omega
    have hi : insert B C ⊆ D := by
      intro E he
      rcases Finset.mem_insert.mp he with he | he
      · simpa [he] using hbd
      · exact hs he
    have heq := Finset.eq_of_subset_of_card_le hi (by
      rw [Finset.card_insert_of_not_mem hbn, maximal_chain_is_full D B hm]
      omega)
    exact ⟨B, (mem_incidentFacets K A B).mpr ⟨hb, hab⟩, heq.symm⟩
  · rintro ⟨B, hb, rfl⟩
    exact ridge_top_completion_mem K hK N hp C A B h hc ha hb

theorem ridge_top_completion_injective (K : Finset (Finset V))
    (N : ℕ) (hp : IsPure K N) (C : Finset (Finset V)) (A : Finset V)
    (h : FaceChain C A) (ha : A.card + 1 = N) :
    Set.InjOn (fun B : Finset V => insert B C) (↑(incidentFacets K A) : Set (Finset V)) := by
  intro B hb E he heq
  have hb' := (mem_incidentFacets K A B).mp (Finset.mem_coe.mp hb)
  have hbc := hp.2 B hb'.1
  have hbn : B ∉ C := by
    intro hh
    have hle := Finset.card_le_card (h.1 B hh).2
    omega
  change insert B C = insert E C at heq
  have hh : B ∈ insert E C := by rw [← heq]; exact Finset.mem_insert_self B C
  exact (Finset.mem_insert.mp hh).elim id (fun hh => False.elim (hbn hh))

theorem ridge_inherited_incidence (K : Finset (Finset V)) (hK : IsFaceComplex K)
    (N : ℕ) (hp : IsPure K N) (C : Finset (Finset V)) (A : Finset V)
    (h : FaceChain C A) (hc : C.card = A.card) (ha : A.card + 1 = N) :
    (incidentFacets (subdivision K) C).card = (incidentFacets K A).card := by
  classical
  have heq : incidentFacets (subdivision K) C =
      (incidentFacets K A).image (fun B => insert B C) := by
    ext D
    rw [ridge_top_completion_iff K hK N hp C A h hc ha, Finset.mem_image]
    constructor
    · rintro ⟨B, hb, he⟩
      exact ⟨B, hb, he.symm⟩
    · rintro ⟨B, hb, he⟩
      exact ⟨B, hb, he.symm⟩
  rw [heq]
  exact Finset.card_image_of_injOn (ridge_top_completion_injective K N hp C A h ha)
end WP14.Sperner

namespace WP14.Sperner

open Finset

variable {V : Type*} [DecidableEq V]

theorem subdivision_ridge_classification
    (K : Finset (Finset V))
    (hK : IsFaceComplex K)
    (N : ℕ) (hp : IsPure K N)
    (C : Finset (Finset V))
    (hc : C ∈ subdivision K)
    (hn : C.card + 1 = N) :
    (∃ B, IsFacet K B ∧ FaceChain C B ∧ B ∈ C) ∨
    (∃ A ∈ K, FaceChain C A ∧
      C.card = A.card ∧ A.card + 1 = N) := by
  classical
  obtain ⟨D, hd, hCD⟩ :=
    face_exists_facet (subdivision K) C hc
  obtain ⟨B, hb, hD⟩ :=
    (subdivision_facet_iff K hK hp.1 D).mp hd
  have hbc := hp.2 B hb
  have hCB : FaceChain C B :=
    ⟨fun E he => hD.1.1 E (hCD he),
      fun E he F hf => hD.1.2 E (hCD he) F (hCD hf)⟩
  by_cases ht : B ∈ C
  · exact Or.inl ⟨B, hb, hCB, ht⟩
  · right
    by_cases hne : C.Nonempty
    · obtain ⟨A, ha, htop⟩ :=
        subdivision_chain_has_top K C hc hne
      have hAK := ((mem_subdivision K C).mp hc).1 A ha
      have hAB := (hCB.1 A ha).2
      have hABne : A ≠ B := by
        intro he
        exact ht (he ▸ ha)
      have hlt : A.card < B.card := by
        by_contra h
        exact hABne
          (Finset.eq_of_subset_of_card_le hAB (by omega))
      have hCA : FaceChain C A :=
        ⟨fun E he => ⟨(hCB.1 E he).1, htop E he⟩,
          hCB.2⟩
      have hle := chain_rank_card_le C A
        (fun E he => ⟨(hCA.1 E he).2, (hCA.1 E he).1⟩)
        hCA.2
      exact ⟨A, hAK.1, hCA, by omega, by omega⟩
    · have he : C = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hne
      have hempty : (∅ : Finset V) ∈ K :=
        hK B hb.1 ∅ (by simp)
      refine ⟨∅, hempty, ?_, ?_, ?_⟩
      · simp [FaceChain, he]
      · simp [he]
      · simpa [he] using hn

theorem subdivision_ridge_incidence_one_or_two
    (K : Finset (Finset V))
    (hK : IsFaceComplex K)
    (N : ℕ) (hp : IsPure K N)
    (hinc : ∀ A ∈ K, A.card + 1 = N →
      (incidentFacets K A).card = 1 ∨
      (incidentFacets K A).card = 2)
    (C : Finset (Finset V))
    (hc : C ∈ subdivision K)
    (hn : C.card + 1 = N) :
    (incidentFacets (subdivision K) C).card = 1 ∨
    (incidentFacets (subdivision K) C).card = 2 := by
  rcases subdivision_ridge_classification K hK N hp C hc hn
    with ⟨B, hb, hCB, ht⟩ | ⟨A, ha, hCA, heq, hr⟩
  · exact Or.inr
      (ridge_interior_exactly_two K hK N hp C B hb hCB ht hn)
  · rw [ridge_inherited_incidence K hK N hp C A hCA heq hr]
    exact hinc A ha hr

theorem subdivision_boundary_ridge_iff
    (K : Finset (Finset V))
    (hK : IsFaceComplex K)
    (N : ℕ) (hp : IsPure K N)
    (C : Finset (Finset V))
    (hc : C ∈ subdivision K)
    (hn : C.card + 1 = N) :
    (incidentFacets (subdivision K) C).card = 1 ↔
      ∃ A ∈ K, FaceChain C A ∧
        C.card = A.card ∧ A.card + 1 = N ∧
        (incidentFacets K A).card = 1 := by
  constructor
  · intro hi
    rcases subdivision_ridge_classification K hK N hp C hc hn
      with ⟨B, hb, hCB, ht⟩ | ⟨A, ha, hCA, heq, hr⟩
    · have htwo :=
        ridge_interior_exactly_two K hK N hp C B hb hCB ht hn
      omega
    · refine ⟨A, ha, hCA, heq, hr, ?_⟩
      rw [← ridge_inherited_incidence K hK N hp C A hCA heq hr]
      exact hi
  · rintro ⟨A, ha, hCA, heq, hr, hi⟩
    rw [ridge_inherited_incidence K hK N hp C A hCA heq hr]
    exact hi

end WP14.Sperner

namespace WP14.Sperner

open Finset

variable {V : Type*} [DecidableEq V]

noncomputable def boundaryRidges
    (K : Finset (Finset V)) (N : ℕ) :
    Finset (Finset V) := by
  classical
  exact K.filter fun A =>
    A.card + 1 = N ∧
    (incidentFacets K A).card = 1

noncomputable def boundaryComplex
    (K : Finset (Finset V)) (N : ℕ) :
    Finset (Finset V) := by
  classical
  exact insert ∅
    ((boundaryRidges K N).biUnion
      fun A => A.powerset)

theorem mem_boundaryRidges
    (K : Finset (Finset V)) (N : ℕ)
    (A : Finset V) :
    A ∈ boundaryRidges K N ↔
      A ∈ K ∧ A.card + 1 = N ∧
      (incidentFacets K A).card = 1 := by
  classical
  unfold boundaryRidges
  exact Finset.mem_filter

theorem mem_boundaryComplex
    (K : Finset (Finset V)) (N : ℕ)
    (D : Finset V) :
    D ∈ boundaryComplex K N ↔
      D = ∅ ∨
      ∃ A ∈ K, A.card + 1 = N ∧
        (incidentFacets K A).card = 1 ∧
        D ⊆ A := by
  classical
  unfold boundaryComplex
  rw [Finset.mem_insert]
  constructor
  · rintro (he | h)
    · exact Or.inl he
    · obtain ⟨A, ha, hd⟩ :=
        Finset.mem_biUnion.mp h
      obtain ⟨hk, hr, hi⟩ :=
        (mem_boundaryRidges K N A).mp ha
      exact Or.inr
        ⟨A, hk, hr, hi,
          Finset.mem_powerset.mp hd⟩
  · rintro (he | ⟨A, hk, hr, hi, hd⟩)
    · exact Or.inl he
    · exact Or.inr
        (Finset.mem_biUnion.mpr
          ⟨A,
            (mem_boundaryRidges K N A).mpr
              ⟨hk, hr, hi⟩,
            Finset.mem_powerset.mpr hd⟩)

theorem boundaryComplex_isFaceComplex
    (K : Finset (Finset V)) (N : ℕ) :
    IsFaceComplex (boundaryComplex K N) := by
  intro D hd E he
  apply (mem_boundaryComplex K N E).mpr
  rcases (mem_boundaryComplex K N D).mp hd
    with h | ⟨A, ha, hr, hi, hs⟩
  · left
    subst D
    exact Finset.eq_of_subset_of_card_le
      he (by simp)
  · exact Or.inr
      ⟨A, ha, hr, hi, he.trans hs⟩

theorem boundaryComplex_zero
    (K : Finset (Finset V)) :
    boundaryComplex K 0 = {∅} := by
  classical
  ext D
  rw [mem_boundaryComplex, Finset.mem_singleton]
  constructor
  · rintro (he | ⟨A, ha, hr, hi, hs⟩)
    · exact he
    · omega
  · exact Or.inl

theorem boundaryComplex_one
    (K : Finset (Finset V)) :
    boundaryComplex K 1 = {∅} := by
  classical
  ext D
  rw [mem_boundaryComplex, Finset.mem_singleton]
  constructor
  · rintro (he | ⟨A, ha, hr, hi, hs⟩)
    · exact he
    · have hc := Finset.card_le_card hs
      have hz : D.card = 0 := by omega
      exact Finset.card_eq_zero.mp hz
  · exact Or.inl

theorem faceChain_extend_to_full
    (C : Finset (Finset V))
    (A : Finset V)
    (h : FaceChain C A) :
    ∃ R : Finset (Finset V),
      FaceChain R A ∧
      C ⊆ R ∧ R.card = A.card := by
  classical
  have hK : IsFaceComplex A.powerset := by
    intro B hb D hd
    exact Finset.mem_powerset.mpr
      (hd.trans (Finset.mem_powerset.mp hb))
  have ha : A ∈ A.powerset :=
    Finset.mem_powerset.mpr (fun _ hx => hx)
  have hc : C ∈ subdivision A.powerset :=
    faceChain_mem_subdivision A.powerset hK ha h
  obtain ⟨R, hr, hCR⟩ :=
    face_exists_facet (subdivision A.powerset) C hc
  obtain ⟨B, hb, hm⟩ :=
    (subdivision_facet_iff A.powerset hK
      ⟨A, ha⟩ R).mp hr
  have he : A = B :=
    hb.2 A ha (Finset.mem_powerset.mp hb.1)
  subst B
  exact ⟨R, hm.1, hCR,
    maximal_chain_is_full R A hm⟩

theorem subdivision_boundaryComplex
    (K : Finset (Finset V))
    (hK : IsFaceComplex K)
    (N : ℕ) (hp : IsPure K N) :
    boundaryComplex (subdivision K) N =
      subdivision (boundaryComplex K N) := by
  classical
  ext C
  constructor
  · intro hc
    rcases (mem_boundaryComplex
      (subdivision K) N C).mp hc
      with he | ⟨R, hr, hn, hi, hCR⟩
    · subst C
      exact subdivision_empty_mem _
    · obtain ⟨A, ha, hRA, _, hN, hI⟩ :=
        (subdivision_boundary_ridge_iff
          K hK N hp R hr hn).mp hi
      apply (mem_subdivision
        (boundaryComplex K N) C).mpr
      refine ⟨?_, ?_⟩
      · intro D hd
        have hD := hRA.1 D (hCR hd)
        exact ⟨
          (mem_boundaryComplex K N D).mpr
            (Or.inr ⟨A, ha, hN, hI, hD.2⟩),
          hD.1⟩
      · intro D hd E he
        exact hRA.2 D (hCR hd) E (hCR he)
  · intro hc
    apply (mem_boundaryComplex
      (subdivision K) N C).mpr
    by_cases hne : C.Nonempty
    · right
      obtain ⟨D, hd, ht⟩ :=
        subdivision_chain_has_top
          (boundaryComplex K N) C hc hne
      have hD :=
        ((mem_subdivision
          (boundaryComplex K N) C).mp hc).1 D hd
      rcases (mem_boundaryComplex K N D).mp hD.1
        with he | ⟨A, ha, hN, hI, hDA⟩
      · subst D
        simpa using hD.2
      · have hCA : FaceChain C A :=
          ⟨fun E he =>
            ⟨((mem_subdivision
              (boundaryComplex K N) C).mp hc).1 E he |>.2,
              (ht E he).trans hDA⟩,
            ((mem_subdivision
              (boundaryComplex K N) C).mp hc).2⟩
        obtain ⟨R, hRA, hCR, hcard⟩ :=
          faceChain_extend_to_full C A hCA
        have hr : R ∈ subdivision K :=
          faceChain_mem_subdivision K hK ha hRA
        have hn : R.card + 1 = N := by omega
        have hi :=
          (subdivision_boundary_ridge_iff
            K hK N hp R hr hn).mpr
              ⟨A, ha, hRA, hcard, hN, hI⟩
        exact ⟨R, hr, hn, hi, hCR⟩
    · exact Or.inl
        (Finset.not_nonempty_iff_eq_empty.mp hne)

end WP14.Sperner

namespace WP14.Sperner

universe u

def IterVertex (V : Type u) : ℕ → Type u
  | 0 => V
  | n + 1 => Finset (IterVertex V n)

instance iterVertexDecidableEq
    (V : Type u) [DecidableEq V] (n : ℕ) :
    DecidableEq (IterVertex V n) := by
  induction n with
  | zero =>
      change DecidableEq V
      infer_instance
  | succ n ih =>
      change DecidableEq (Finset (IterVertex V n))
      letI := ih
      infer_instance

variable {V : Type u} [DecidableEq V]

noncomputable def iterSubdivision
    (K : Finset (Finset V)) :
    (n : ℕ) → Finset (Finset (IterVertex V n))
  | 0 => K
  | n + 1 => subdivision (iterSubdivision K n)

theorem iterSubdivision_zero (K : Finset (Finset V)) :
    iterSubdivision K 0 = K := by
  rfl

theorem iterSubdivision_succ (K : Finset (Finset V)) (n : ℕ) :
    iterSubdivision K (n + 1) = subdivision (iterSubdivision K n) := by
  rfl

end WP14.Sperner

namespace WP14.Sperner

universe u
variable {V : Type u} [DecidableEq V]

theorem iterSubdivision_isFaceComplex
    (K : Finset (Finset V))
    (hK : IsFaceComplex K) (n : ℕ) :
    IsFaceComplex (iterSubdivision K n) := by
  cases n with
  | zero =>
      rw [iterSubdivision_zero]
      exact hK
  | succ n =>
      rw [iterSubdivision_succ]
      exact subdivision_isFaceComplex (iterSubdivision K n)

theorem iterSubdivision_preserves_purity
    (K : Finset (Finset V))
    (hK : IsFaceComplex K)
    (N : ℕ) (hp : IsPure K N) (n : ℕ) :
    IsPure (iterSubdivision K n) N := by
  induction n with
  | zero =>
      rw [iterSubdivision_zero]
      exact hp
  | succ n ih =>
      rw [iterSubdivision_succ]
      exact subdivision_preserves_purity (iterSubdivision K n)
        (iterSubdivision_isFaceComplex K hK n) N ih

theorem iterSubdivision_ridge_incidence_one_or_two
    (K : Finset (Finset V))
    (hK : IsFaceComplex K)
    (N : ℕ) (hp : IsPure K N)
    (hinc : ∀ A ∈ K, A.card + 1 = N →
      (incidentFacets K A).card = 1 ∨
      (incidentFacets K A).card = 2)
    (n : ℕ) :
    ∀ C : Finset (IterVertex V n), C ∈ iterSubdivision K n →
      C.card + 1 = N →
      (incidentFacets (iterSubdivision K n) C).card = 1 ∨
      (incidentFacets (iterSubdivision K n) C).card = 2 := by
  induction n with
  | zero =>
      rw [iterSubdivision_zero]
      exact hinc
  | succ n ih =>
      rw [iterSubdivision_succ]
      intro C hc hn
      exact subdivision_ridge_incidence_one_or_two
        (iterSubdivision K n)
        (iterSubdivision_isFaceComplex K hK n) N
        (iterSubdivision_preserves_purity K hK N hp n)
        ih C hc hn

end WP14.Sperner

namespace WP14.Sperner

universe u
variable {V : Type u} [DecidableEq V]

theorem iterSubdivision_boundaryComplex
    (K : Finset (Finset V))
    (hK : IsFaceComplex K)
    (N : ℕ) (hp : IsPure K N)
    (n : ℕ) :
    boundaryComplex (iterSubdivision K n) N =
      iterSubdivision (boundaryComplex K N) n := by
  induction n with
  | zero =>
      simp only [iterSubdivision_zero]
  | succ n ih =>
      simp only [iterSubdivision_succ]
      rw [subdivision_boundaryComplex
        (iterSubdivision K n)
        (iterSubdivision_isFaceComplex K hK n)
        N
        (iterSubdivision_preserves_purity K hK N hp n)]
      rw [ih]

end WP14.Sperner

namespace WP14.Sperner

universe u
variable {V : Type u} [DecidableEq V]

def iterCarrier (V : Type u) [DecidableEq V] :
    (n : ℕ) → IterVertex V n → Finset V
  | 0, v => {v}
  | n + 1, A => A.biUnion (iterCarrier V n)

def faceCarrier (n : ℕ) (F : Finset (IterVertex V n)) : Finset V :=
  F.biUnion (iterCarrier V n)

theorem iterCarrier_zero (v : V) :
    iterCarrier V 0 v = {v} := by
  rfl

theorem iterCarrier_succ (n : ℕ) (A : Finset (IterVertex V n)) :
    iterCarrier V (n + 1) A = A.biUnion (iterCarrier V n) := by
  rfl

theorem faceCarrier_zero (F : Finset V) :
    faceCarrier 0 F = F := by
  ext v
  change v ∈ F.biUnion (iterCarrier V 0) ↔ v ∈ F
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨w, hw, hv⟩
    rw [iterCarrier_zero] at hv
    have he : v = w := Finset.mem_singleton.mp hv
    exact he.symm ▸ hw
  · intro hv
    exact ⟨v, hv, by rw [iterCarrier_zero]; simp⟩

theorem faceCarrier_succ (n : ℕ)
    (C : Finset (IterVertex V (n + 1))) :
    faceCarrier (n + 1) C = C.biUnion (faceCarrier n) := by
  rfl

theorem faceCarrier_mono (n : ℕ)
    {F G : Finset (IterVertex V n)} (h : F ⊆ G) :
    faceCarrier n F ⊆ faceCarrier n G := by
  intro v hv
  unfold faceCarrier at hv ⊢
  obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.mp hv
  exact Finset.mem_biUnion.mpr ⟨w, h hw, hvw⟩

theorem iterCarrier_subset_faceCarrier (n : ℕ)
    {F : Finset (IterVertex V n)} {w : IterVertex V n}
    (hw : w ∈ F) :
    iterCarrier V n w ⊆ faceCarrier n F := by
  intro v hv
  unfold faceCarrier
  exact Finset.mem_biUnion.mpr ⟨w, hw, hv⟩

end WP14.Sperner

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

theorem tp09_fixedpoint_row_cancellation {J : Type*} [MeasurableSpace J]
    (μ : Measure (J × ℝ)) (ha : RowAE μ)
    (P : NormalizedInputs J) (K : Kernels J)
    (T : region μ → region μ)
    (hT : ∀ f : region μ, (fun z => (T f).val z) =ᵐ[μ]
      responseFunction μ (normalizedInputs μ ha P) K f)
    (f : region μ) (hf : T f = f) (j : J) :
    ∀ᵐ u ∂μh, P.p0 j u -
      ((band (normalizedInputs μ ha P)).p f j).p u +
      P.W j u * responseFunction μ (normalizedInputs μ ha P) K f (j,u) = 0 := by
  have hresp := hT f
  rw [hf] at hresp
  have he := (representative_ae μ f).symm.trans hresp
  have hr := (ha (fun z => representative μ f z =
    responseFunction μ (normalizedInputs μ ha P) K f z)).1 he j
  filter_upwards [hr] with u hu
  rw [normalized_formula, hu]
  ring

theorem tp09_physical_fixedpoint_cancellation {J : Type*}
    [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
    (P : NormalizedInputs J) (a : J → ℝ) (β : ℝ)
    (hw : Measurable (weight P.W (fun k v => a k + v^2) β))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => a k + v^2) β (j,u) ∂μh) < ⊤)
    (K : Kernels J)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hfixed : let μ := weighted P.W (fun k v => a k + v^2) β
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) →
        ∃ f, T f = f) :
    let μ := weighted P.W (fun k v => a k + v^2) β
    let ha := weighted_rows P.W (fun k v => a k + v^2) β hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    ∃ f : region μ, ∀ j, ∀ᵐ u ∂μh, P.p0 j u -
      ((band (normalizedInputs μ ha P)).p f j).p u +
      P.W j u * responseFunction μ (normalizedInputs μ ha P) K f (j,u) = 0 := by
  obtain ⟨_, _, _, _, T, hc, hk, hT⟩ :=
    tp08_physical_weighted_certificate P a β hw hs K hb
  obtain ⟨f, hf⟩ := hfixed T hc hk
  exact ⟨f, fun j => tp09_fixedpoint_row_cancellation _ _ P K T hT f hf j⟩

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

-- Global local finiteness of the actual integer-spin discretization.
-- Row finiteness alone does not establish this conclusion.
theorem tp09_integer_spin_bounded_atoms {X : Type*}
    (A : DensityBand ℤ X) (f : X) (R : ℝ) :
    {z : ℤ × ℕ | rowEnergy (A.p f z.1) (A.local_rec f z.1)
      (z.1 : ℝ) z.2 ≤ R}.Finite := by
  classical
  let N : ℤ := ⌈R⌉
  let S : Finset ℤ := Finset.Icc (-N) N
  let B : ℤ → Finset ℕ := fun j =>
    (row_energy_bounded_indices_finite (A.p f j) (A.local_rec f j)
      (j : ℝ) R).toFinset
  let F : Finset (ℤ × ℕ) := S.biUnion (fun j => (B j).image (Prod.mk j))
  apply F.finite_toSet.subset
  intro z hz
  change rowEnergy (A.p f z.1) (A.local_rec f z.1) (z.1 : ℝ) z.2 ≤ R at hz
  have hj : |(z.1 : ℝ)| ≤ R := by
    unfold rowEnergy at hz
    linarith [sq_nonneg (barycenter (A.p f z.1) (A.local_rec f z.1) z.2)]
  have hN : R ≤ (N : ℝ) := Int.le_ceil R
  have hbounds := abs_le.mp (hj.trans hN)
  have hjS : z.1 ∈ S := by
    apply Finset.mem_Icc.mpr
    constructor
    · exact_mod_cast hbounds.1
    · exact_mod_cast hbounds.2
  have hnB : z.2 ∈ B z.1 := by
    exact (Set.Finite.mem_toFinset
      (row_energy_bounded_indices_finite (A.p f z.1) (A.local_rec f z.1)
        (z.1 : ℝ) R)).mpr hz
  change z ∈ F
  exact Finset.mem_biUnion.mpr ⟨z.1, hjS, Finset.mem_image.mpr ⟨z.2, hnB, Prod.eta z⟩⟩

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

-- At the fixed point the residual continuum contributes the zero measure.
theorem tp09_fixedpoint_residual_measure_zero {J : Type*} [MeasurableSpace J]
    (μ : Measure (J × ℝ)) (ha : RowAE μ)
    (P : NormalizedInputs J) (K : Kernels J)
    (T : region μ → region μ)
    (hT : ∀ f : region μ, (fun z => (T f).val z) =ᵐ[μ]
      responseFunction μ (normalizedInputs μ ha P) K f)
    (f : region μ) (hf : T f = f) (j : J) :
    μh.withDensity (fun u => ENNReal.ofReal (|P.p0 j u -
      ((band (normalizedInputs μ ha P)).p f j).p u +
      P.W j u * responseFunction μ (normalizedInputs μ ha P) K f (j,u)|)) = 0 := by
  have he := tp09_fixedpoint_row_cancellation μ ha P K T hT f hf j
  have hz : (fun u => ENNReal.ofReal (|P.p0 j u -
      ((band (normalizedInputs μ ha P)).p f j).p u +
      P.W j u * responseFunction μ (normalizedInputs μ ha P) K f (j,u)|)) =ᵐ[μh]
      (fun _ => (0 : ℝ≥0∞)) := by
    filter_upwards [he] with u hu
    simp [hu]
  rw [withDensity_congr_ae hz]
  simp

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint
open Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert
open MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

theorem tp09_fixedpoint_residual_pairing_zero
    {J : Type*} [MeasurableSpace J]
    (μ : Measure (J × ℝ))
    (ha : RowAE μ)
    (P : NormalizedInputs J)
    (K : Kernels J)
    (T : region μ → region μ)
    (hT : ∀ f : region μ,
      (fun z => (T f).val z) =ᵐ[μ]
        responseFunction μ
          (normalizedInputs μ ha P) K f)
    (f : region μ)
    (hf : T f = f)
    (j : J)
    (g : ℝ → ℝ) :
    (∫ u, g u *
      (P.p0 j u -
        ((band (normalizedInputs μ ha P)).p f j).p u +
        P.W j u *
          responseFunction μ
            (normalizedInputs μ ha P) K f (j,u))
      ∂μh) = 0 := by
  have hr :=
    tp09_fixedpoint_row_cancellation
      μ ha P K T hT f hf j
  calc
    _ = ∫ u, (0 : ℝ) ∂μh := by
      apply integral_congr_ae
      filter_upwards [hr] with u hu
      rw [hu, mul_zero]
    _ = 0 := by simp

end
end WP14.Terminal


namespace Wariorge.ContinuityThermalOutput
open MeasureTheory Set Filter Wariorge.UniformGlobalResponse Wariorge.Quantile Wariorge.QuantilePopulation
open scoped BigOperators Topology
variable {ι α : Type*} (A : DensityBand ι α)
theorem tp10_thermal_assembly {ο : Type*} (v : α) (Jin : ι → ℝ)
    (f d dd : ο → ℝ → ι → ℝ → ℝ) (W : ο → ℝ → ℝ)
    (J : ο → ℝ) (β C : ℝ) (hC : 0 ≤ C)
    (hbudget : (C/8)*(∑' i, budget A i) ≤ 1)
    (hW : ∀ j, IntegrableOn (fun y => W j y*Real.exp (-β*(|J j|+y^2))) (Ici 0) volume)
    (hW0 : ∀ j, ∀ᵐ y ∂((volume : Measure ℝ).restrict (Ici 0)), 0 ≤ W j y)
    (hthermal : Summable (fun j => ∫ y in Ici (0 : ℝ), W j y*Real.exp (-β*(|J j|+y^2)) ∂volume))
    (hm : ∀ j (z : ι × ℕ), AEStronglyMeasurable
      (fun y => response A v z.1 z.2 (f j y z.1)) ((volume : Measure ℝ).restrict (Ici 0)))
    (hreg : ∀ j, ∀ᵐ y ∂((volume : Measure ℝ).restrict (Ici 0)),
      (∀ i, Measurable (f j y i)) ∧ (∀ i x, HasDerivAt (f j y i) (d j y i x) x) ∧
      (∀ i x, HasDerivAt (d j y i) (dd j y i x) x) ∧ (∀ i x, |dd j y i x| ≤ C))
    (hβ : 0 ≤ β)
    (hq : ∀ i, IntegrableOn (fun x => A.q i x * Real.exp (-β*(|Jin i|+x^2))) (Ici 0) volume)
    (hs : Summable (thermalEnvelope A Jin β))
    (hqhalf : ∀ i, IntegrableOn (fun x => A.q i x * Real.exp (-(β/2)*(|Jin i|+x^2))) (Ici 0) volume)
    (hshalf : Summable (thermalEnvelope A Jin (β/2))) :
    Summable (fun z : ι × ℕ => atomWeight A v Jin β z.1 z.2 + removedWeight A v Jin β z.1 z.2) ∧
    Summable (fun z : ο × (ι × ℕ) => ∫ y in Ici (0 : ℝ),
      (W z.1 y*Real.exp (-β*(|J z.1|+y^2)))*
        |response A v z.2.1 z.2.2 (f z.1 y z.2.1)| ∂volume) ∧
      (∑' z : ο × (ι × ℕ), ∫ y in Ici (0 : ℝ),
        (W z.1 y*Real.exp (-β*(|J z.1|+y^2)))*
          |response A v z.2.1 z.2.2 (f z.1 y z.2.1)| ∂volume) ≤
      ∑' j, ∫ y in Ici (0 : ℝ), W j y*Real.exp (-β*(|J j|+y^2)) ∂volume := by
  refine ⟨?_, output_thermal_global A v f d dd W J β C hC hbudget hW hW0 hthermal hm hreg⟩
  exact (atoms_global_thermal A v Jin β hβ hqhalf hshalf).1.add (removed_global_thermal A v Jin β hq hs).1
end Wariorge.ContinuityThermalOutput

namespace Wariorge.ContinuityThermalOutput
open MeasureTheory Set Filter
open scoped BigOperators Topology
theorem tp10_weighted_response_interchange {X I : Type*} [MeasurableSpace X] [Countable I]
    (μ : Measure X)
    (r : I → X → ℝ) (w k : X → ℝ) (e : X → ℝ)
    (hw : Measurable w) (hk : Measurable k)
    (he : Integrable e μ) (he0 : ∀ᵐ x ∂μ, 0 ≤ e x)
    (hdom : ∀ᵐ x ∂μ, |w x*k x| ≤ e x)
    (hr : ∀ i, AEStronglyMeasurable (r i) μ)
    (h : ∀ᵐ x ∂μ, Summable (fun i => |r i x|) ∧ (∑' i, |r i x|) ≤ 1) :
    (∑' i, ∫ x, w x*k x*r i x ∂μ) =
      ∫ x, w x*k x*(∑' i, r i x) ∂μ := by
  obtain ⟨hi,hs,_⟩ := integrated_absolute_budget μ r e 1 zero_le_one he he0 hr h
  let F : I → X → ℝ := fun i x => w x*k x*r i x
  have hb (i : I) : ∀ᵐ x ∂μ, ‖F i x‖ ≤ e x*|r i x| := by
    filter_upwards [hdom] with x hx
    change ‖w x*k x*r i x‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hF (i : I) : Integrable (F i) μ :=
    (hi i).mono' ((hw.mul hk).aestronglyMeasurable.mul (hr i)) (hb i)
  have hn : Summable (fun i => ∫ x, ‖F i x‖ ∂μ) := by
    apply Summable.of_nonneg_of_le (fun i => integral_nonneg (fun _ => norm_nonneg _)) _ hs
    intro i
    exact integral_mono_ae (hF i).norm (hi i) (hb i)
  rw [integral_tsum_of_summable_integral_norm hF hn]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  change (∑' i, w x*k x*r i x) = _
  exact tsum_mul_left

end Wariorge.ContinuityThermalOutput


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

theorem tp10_compensation_interchange
    {J : Type*} [Countable J] {X : Type*}
    (D : Inputs J X) (K : Kernels J) (f : X) (j : J)
    (w k e : ℝ → ℝ) (hw : Measurable w) (hk : Measurable k)
    (he : Integrable e μh) (he0 : ∀ᵐ u ∂μh, 0 ≤ e u)
    (hdom : ∀ᵐ u ∂μh, |w u * k u| ≤ e u)
    (hb : (K.C / 8) * (∑' i, budget (band D) i) ≤ 1) :
    (∑' z : J × ℕ, ∫ u, w u * k u *
      term (band D) (positiveWrapper K) f j u z ∂μh) =
    ∫ u, w u * k u * Phi (band D) (positiveWrapper K) f j u ∂μh := by
  unfold Phi
  apply Wariorge.ContinuityThermalOutput.tp10_weighted_response_interchange
    μh _ w k e hw hk he he0 hdom
  · intro z
    exact (term_measurable (band D) (positiveWrapper K) f j z).aestronglyMeasurable
  · filter_upwards [exact_budget D K j] with u hu
    exact ⟨(hu f).1, (hu f).2.trans hb⟩

theorem tp10_signed_compensation_test
    {J : Type*} [MeasurableSpace J] [Countable J]
    (μ : Measure (J × ℝ)) (ha : RowAE μ)
    (P : NormalizedInputs J) (K : Kernels J)
    (T : region μ → region μ)
    (hT : ∀ f : region μ, (fun z => (T f).val z) =ᵐ[μ]
      responseFunction μ (normalizedInputs μ ha P) K f)
    (f : region μ) (hf : T f = f) (j : J)
    (k e : ℝ → ℝ) (hk : Measurable k)
    (he : Integrable e μh) (he0 : ∀ᵐ u ∂μh, 0 ≤ e u)
    (hdom : ∀ᵐ u ∂μh, |P.W j u * k u| ≤ e u)
    (hb : (K.C / 8) * (∑' i, budget (band (normalizedInputs μ ha P)) i) ≤ 1) :
    (∑' z : J × ℕ, ∫ u, P.W j u * k u *
      term (band (normalizedInputs μ ha P)) (positiveWrapper K) f j u z ∂μh) =
    ∫ u, k u * (((band (normalizedInputs μ ha P)).p f j).p u - P.p0 j u) ∂μh := by
  rw [tp10_compensation_interchange (normalizedInputs μ ha P) K f j
    (P.W j) k e (P.Wmeas j) hk he he0 hdom hb]
  have hr := tp09_fixedpoint_row_cancellation μ ha P K T hT f hf j
  apply integral_congr_ae
  filter_upwards [hr] with u hu
  change P.W j u * k u * responseFunction μ (normalizedInputs μ ha P) K f (j,u) =
    k u * (((band (normalizedInputs μ ha P)).p f j).p u - P.p0 j u)
  linear_combination k u * hu
end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open MacM.ST.M03
theorem tp10_removed_test_sum
    (P : HalfLineDensity)
    (hrec : ∀ R : ℝ, 0 ≤ R → IntegrableOn (fun x => (P.p x)⁻¹) (Icc 0 R) volume)
    (k : ℝ → ℝ)
    (hi : Integrable (fun x => P.p x * k x) Wariorge.WeakStarFixedPoint.μh) :
    (∑' n : ℕ, ∫ x, k x ∂(quantileCell P hrec n).measure) =
      ∫ x, P.p x * k x ∂Wariorge.WeakStarFixedPoint.μh := by
  have hs : Ioi (boundary P 0) ⊆ Ici (0 : ℝ) := by
    rw [boundary_zero]
    exact fun x hx => (show (0 : ℝ) < x from hx).le
  have hi' : IntegrableOn (fun x => P.p x * k x) (Ici 0) volume := by
    simpa only [Wariorge.WeakStarFixedPoint.μh, IntegrableOn] using hi
  have ht := cell_integral_exact P (fun x => P.p x * k x) 0 (hi'.mono_set hs)
  rw [boundary_zero] at ht
  simp only [Nat.zero_add] at ht
  rw [show (∫ x, P.p x * k x ∂Wariorge.WeakStarFixedPoint.μh) =
      ∫ x in Ioi (0 : ℝ), P.p x * k x ∂volume by
        unfold Wariorge.WeakStarFixedPoint.μh
        exact integral_Ici_eq_integral_Ioi]
  rw [← ht]
  apply tsum_congr
  intro n
  rw [density_integral]
  rfl
end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open Wariorge.Quantile Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03
theorem tp10_row_spectral_expansion
    {J : Type*} [MeasurableSpace J] [Countable J]
    (μ : Measure (J × ℝ)) (ha : RowAE μ)
    (P : NormalizedInputs J) (K : Kernels J)
    (T : region μ → region μ)
    (hT : ∀ f : region μ, (fun z => (T f).val z) =ᵐ[μ]
      responseFunction μ (normalizedInputs μ ha P) K f)
    (f : region μ) (hf : T f = f) (j : J)
    (seed : Measure ℝ) (k e : ℝ → ℝ)
    (hk : Measurable k)
    (he : Integrable e μh) (he0 : ∀ᵐ u ∂μh, 0 ≤ e u)
    (hdom : ∀ᵐ u ∂μh, |P.W j u * k u| ≤ e u)
    (hb : (K.C / 8) * (∑' i, budget (band (normalizedInputs μ ha P)) i) ≤ 1)
    (hp : Integrable (fun u => ((band (normalizedInputs μ ha P)).p f j).p u * k u) μh)
    (hp0 : Integrable (fun u => P.p0 j u * k u) μh) :
    let A := band (normalizedInputs μ ha P)
    let F := ∫ u, k u ∂seed
    let S := ∑' n : ℕ, k (Wariorge.QuantilePopulation.barycenter (A.p f j) (A.local_rec f j) n)
    F + S =
      F + (∫ u, P.p0 j u * k u ∂μh) + S -
      (∑' n : ℕ, ∫ u, k u ∂(quantileCell (A.p f j) (A.local_rec f j) n).measure) +
      (∑' z : J × ℕ, ∫ u, P.W j u * k u *
        term A (positiveWrapper K) f j u z ∂μh) := by
  dsimp only
  rw [tp10_removed_test_sum
    ((band (normalizedInputs μ ha P)).p f j)
    ((band (normalizedInputs μ ha P)).local_rec f j) k hp]
  rw [tp10_signed_compensation_test μ ha P K T hT f hf j k e hk he he0 hdom hb]
  have hsub :
      (∫ u, k u * (((band (normalizedInputs μ ha P)).p f j).p u -
        P.p0 j u) ∂μh) =
      (∫ u, ((band (normalizedInputs μ ha P)).p f j).p u * k u ∂μh) -
      (∫ u, P.p0 j u * k u ∂μh) := by
    calc
      _ = ∫ u, (((band (normalizedInputs μ ha P)).p f j).p u * k u -
        P.p0 j u * k u) ∂μh := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun u => by ring)
      _ = _ := integral_sub hp hp0
  rw [hsub]
  ring
end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open scoped BigOperators Topology

def tp10_balanced_contribution {J : Type*}
    (a d : J × ℕ → ℝ) (C : J × (J × ℕ) → ℝ)
    (z : J × ℕ) : ℝ :=
  a z - d z + (tsum (fun j : J => C (j,z)))

theorem tp10_global_spectral_expansion
    {J : Type*} [Countable J]
    (F B : J → ℝ)
    (a d : J × ℕ → ℝ)
    (C : J × (J × ℕ) → ℝ)
    (href : Summable (fun j => F j + B j))
    (ha : Summable (fun z => |a z|))
    (hd : Summable (fun z => |d z|))
    (hC : Summable (fun z => |C z|))
    (hrow : ∀ j : J,
      F j + (tsum (fun n : ℕ => a (j,n))) =
        (F j + B j) + (tsum (fun n : ℕ => a (j,n))) -
        (tsum (fun n : ℕ => d (j,n))) + (tsum (fun z : J × ℕ => C (j,z)))) :
    (tsum (fun j : J => F j + tsum (fun n : ℕ => a (j,n)))) =
      (tsum (fun j : J => F j + B j)) +
      (tsum (tp10_balanced_contribution a d C)) := by
  have ha' : Summable a :=
    Summable.of_norm_bounded _ ha (fun i => by rw [Real.norm_eq_abs])
  have hd' : Summable d :=
    Summable.of_norm_bounded _ hd (fun i => by rw [Real.norm_eq_abs])
  have hC' : Summable C :=
    Summable.of_norm_bounded _ hC (fun i => by rw [Real.norm_eq_abs])
  have hCt : Summable (fun z : J × ℕ => tsum (fun j : J => C (j,z))) :=
    hC'.prod_symm.prod
  have hbalanced :
      (tsum (tp10_balanced_contribution a d C)) =
      (tsum (fun j : J => tsum (fun n : ℕ => a (j,n)))) -
      (tsum (fun j : J => tsum (fun n : ℕ => d (j,n)))) +
      (tsum (fun j : J => tsum (fun z : J × ℕ => C (j,z)))) := by
    unfold tp10_balanced_contribution
    rw [(ha'.sub hd').tsum_add hCt, ha'.tsum_sub hd',
      ha'.tsum_prod, hd'.tsum_prod]
    exact congrArg
      (fun x => (tsum (fun j : J => tsum (fun n : ℕ => a (j,n)))) -
        (tsum (fun j : J => tsum (fun n : ℕ => d (j,n)))) + x)
      hC'.prod_symm.tsum_comm.symm
  have hsum :
      (tsum (fun j : J => F j + tsum (fun n : ℕ => a (j,n)))) =
      (tsum (fun j : J => F j + B j)) +
      (tsum (fun j : J => tsum (fun n : ℕ => a (j,n)))) -
      (tsum (fun j : J => tsum (fun n : ℕ => d (j,n)))) +
      (tsum (fun j : J => tsum (fun z : J × ℕ => C (j,z)))) := by
    calc
      _ = tsum (fun j : J => (F j + B j) + (tsum (fun n : ℕ => a (j,n))) -
          (tsum (fun n : ℕ => d (j,n))) + (tsum (fun z : J × ℕ => C (j,z)))) :=
        tsum_congr hrow
      _ = _ := by
        rw [((href.add ha'.prod).sub hd'.prod).tsum_add hC'.prod,
          (href.add ha'.prod).tsum_sub hd'.prod, href.tsum_add ha'.prod]
  rw [hbalanced, hsum]
  ring
end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

theorem tp10_global_compensation_domination
    {J : Type*} [Countable J] {X : Type*}
    (D : Inputs J X) (K : Kernels J) (f : X)
    (e : J → ℝ → ℝ)
    (he : ∀ j, Integrable (e j) μh)
    (he0 : ∀ j, ∀ᵐ u ∂μh, 0 ≤ e j u)
    (hs : Summable (fun j => ∫ u, e j u ∂μh))
    (hb : (K.C / 8) * (tsum (fun i => budget (band D) i)) ≤ 1) :
    Summable (fun z : J × (J × ℕ) => ∫ u, e z.1 u *
      |term (band D) (positiveWrapper K) f z.1 u z.2| ∂μh) ∧
    (tsum (fun z : J × (J × ℕ) => ∫ u, e z.1 u *
      |term (band D) (positiveWrapper K) f z.1 u z.2| ∂μh)) ≤
      tsum (fun j => ∫ u, e j u ∂μh) := by
  let a : J → (J × ℕ) → ℝ := fun j z => ∫ u, e j u *
    |term (band D) (positiveWrapper K) f j u z| ∂μh
  let B : J → ℝ := fun j => ∫ u, e j u ∂μh
  have ha (j : J) (z : J × ℕ) : 0 ≤ a j z := by
    apply integral_nonneg_of_ae
    filter_upwards [he0 j] with u hu
    exact mul_nonneg hu (abs_nonneg _)
  have hB (j : J) : 0 ≤ B j := integral_nonneg_of_ae (he0 j)
  have hr (j : J) : Summable (a j) ∧ tsum (a j) ≤ B j := by
    obtain ⟨_, hsum, hbound⟩ :=
      Wariorge.ContinuityThermalOutput.integrated_absolute_budget μh
        (fun (z : J × ℕ) u => term (band D) (positiveWrapper K) f j u z)
        (e j) 1 zero_le_one (he j) (he0 j)
        (fun z => (term_measurable (band D) (positiveWrapper K) f j z).aestronglyMeasurable)
        (by
          filter_upwards [exact_budget D K j] with u hu
          exact ⟨(hu f).1, (hu f).2.trans hb⟩)
    exact ⟨hsum, by simpa only [one_mul] using hbound⟩
  apply Wariorge.InfiniteCellAssembly.pair_summable_and_bound a B ha _ hs hB
  intro j S
  exact ((hr j).1.sum_le_tsum S (fun z _ => ha j z)).trans (hr j).2

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

theorem tp10_signed_global_compensation_summable
    {J : Type*} [Countable J] {X : Type*}
    (D : Inputs J X) (K : Kernels J) (f : X)
    (w k e : J → ℝ → ℝ)
    (hw : ∀ j, Measurable (w j)) (hk : ∀ j, Measurable (k j))
    (he : ∀ j, Integrable (e j) μh)
    (he0 : ∀ j, ∀ᵐ u ∂μh, 0 ≤ e j u)
    (hdom : ∀ j, ∀ᵐ u ∂μh, |w j u * k j u| ≤ e j u)
    (hs : Summable (fun j => ∫ u, e j u ∂μh))
    (hb : (K.C / 8) * (tsum (fun i => budget (band D) i)) ≤ 1) :
    Summable (fun z : J × (J × ℕ) => |∫ u, w z.1 u * k z.1 u *
      term (band D) (positiveWrapper K) f z.1 u z.2 ∂μh|) := by
  have hglobal := (tp10_global_compensation_domination D K f e he he0 hs hb).1
  apply Summable.of_nonneg_of_le (fun z => abs_nonneg _) _ hglobal
  intro z
  let R : ℝ → ℝ := fun u => term (band D) (positiveWrapper K) f z.1 u z.2
  let F : ℝ → ℝ := fun u => w z.1 u * k z.1 u * R u
  obtain ⟨hi, _, _⟩ :=
    Wariorge.ContinuityThermalOutput.integrated_absolute_budget μh
      (fun (a : J × ℕ) u => term (band D) (positiveWrapper K) f z.1 u a)
      (e z.1) 1 zero_le_one (he z.1) (he0 z.1)
      (fun a => (term_measurable (band D) (positiveWrapper K) f z.1 a).aestronglyMeasurable)
      (by
        filter_upwards [exact_budget D K z.1] with u hu
        exact ⟨(hu f).1, (hu f).2.trans hb⟩)
  have hbound : ∀ᵐ u ∂μh, ‖F u‖ ≤ e z.1 u * |R u| := by
    filter_upwards [hdom z.1] with u hu
    change ‖w z.1 u * k z.1 u * R u‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)
  have hF : Integrable F μh :=
    (hi z.2).mono' (((hw z.1).mul (hk z.1)).aestronglyMeasurable.mul
      (term_measurable (band D) (positiveWrapper K) f z.1 z.2).aestronglyMeasurable) hbound
  change |∫ u, F u ∂μh| ≤ ∫ u, e z.1 u * |R u| ∂μh
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm F).trans
    (integral_mono_ae hF.norm (hi z.2) hbound)

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open Wariorge.Quantile Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

theorem tp10_thermal_cell_summability
    {J : Type*} [Countable J] {X : Type*}
    (D : Inputs J X) (f : X) (spin : J → ℝ) (β : ℝ)
    (hβ : 0 ≤ β)
    (hq : ∀ j, IntegrableOn (fun u => (band D).q j u *
      Real.exp (-β*(|spin j|+u^2))) (Ici 0) volume)
    (hs : Summable (thermalEnvelope (band D) spin β))
    (hqhalf : ∀ j, IntegrableOn (fun u => (band D).q j u *
      Real.exp (-(β/2)*(|spin j|+u^2))) (Ici 0) volume)
    (hshalf : Summable (thermalEnvelope (band D) spin (β/2))) :
    Summable (fun z : J × ℕ =>
      |Real.exp (-β*(|spin z.1|+
        (Wariorge.QuantilePopulation.barycenter ((band D).p f z.1)
          ((band D).local_rec f z.1) z.2)^2))|) ∧
    Summable (fun z : J × ℕ =>
      |∫ u, Real.exp (-β*(|spin z.1|+u^2))
        ∂(quantileCell ((band D).p f z.1) ((band D).local_rec f z.1) z.2).measure|) := by
  constructor
  · have h := (atoms_global_thermal (band D) f spin β hβ hqhalf hshalf).1
    simpa only [atomWeight, Wariorge.QuantilePopulation.rowEnergy,
      abs_of_nonneg (Real.exp_pos _).le] using h
  · have h := (removed_global_thermal (band D) f spin β hq hs).1
    have hn (z : J × ℕ) : 0 ≤ removedWeight (band D) f spin β z.1 z.2 := by
      unfold removedWeight
      exact integral_nonneg (fun u => (Real.exp_pos _).le)
    have hh : Summable (fun z : J × ℕ => |removedWeight (band D) f spin β z.1 z.2|) := by
      simpa only [abs_of_nonneg (hn _)] using h
    simpa only [removedWeight] using hh

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open Wariorge.Quantile Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

theorem tp10_thermal_global_spectral_expansion
    {J : Type*} [MeasurableSpace J] [Countable J]
    (μ : Measure (J × ℝ)) (ha : RowAE μ)
    (P : NormalizedInputs J) (K : Kernels J)
    (T : region μ → region μ)
    (hT : ∀ f : region μ, (fun z => (T f).val z) =ᵐ[μ]
      responseFunction μ (normalizedInputs μ ha P) K f)
    (f : region μ) (hf : T f = f)
    (seed : J → Measure ℝ) (spin : J → ℝ) (β : ℝ)
    (hβ : 0 ≤ β)
    (hq : ∀ j, IntegrableOn (fun u => (P.p0 j u + P.W j u) *
      Real.exp (-β*(|spin j|+u^2))) (Ici 0) volume)
    (hs : Summable (thermalEnvelope (band (normalizedInputs μ ha P)) spin β))
    (hqhalf : ∀ j, IntegrableOn (fun u => (P.p0 j u + P.W j u) *
      Real.exp (-(β/2)*(|spin j|+u^2))) (Ici 0) volume)
    (hshalf : Summable (thermalEnvelope (band (normalizedInputs μ ha P)) spin (β/2)))
    (hseed : Summable (fun j => ∫ u, Real.exp (-β*(|spin j|+u^2)) ∂seed j))
    (hb : (K.C / 8) * (tsum (fun i => budget (band (normalizedInputs μ ha P)) i)) ≤ 1) :
    let A := band (normalizedInputs μ ha P)
    let k : J → ℝ → ℝ := fun j u => Real.exp (-β*(|spin j|+u^2))
    let F : J → ℝ := fun j => ∫ u, k j u ∂seed j
    let B : J → ℝ := fun j => ∫ u, P.p0 j u * k j u ∂μh
    let a : J × ℕ → ℝ := fun z => k z.1 (Wariorge.QuantilePopulation.barycenter
      (A.p f z.1) (A.local_rec f z.1) z.2)
    let d : J × ℕ → ℝ := fun z => ∫ u, k z.1 u ∂(quantileCell
      (A.p f z.1) (A.local_rec f z.1) z.2).measure
    let C : J × (J × ℕ) → ℝ := fun z => ∫ u, P.W z.1 u * k z.1 u *
      term A (positiveWrapper K) f z.1 u z.2 ∂μh
    (tsum (fun j => F j + tsum (fun n : ℕ => a (j,n)))) =
      tsum (fun j => F j + B j) + tsum (tp10_balanced_contribution a d C) := by
  dsimp only
  let D := normalizedInputs μ ha P
  let A := band D
  let k : J → ℝ → ℝ := fun j u => Real.exp (-β*(|spin j|+u^2))
  let e : J → ℝ → ℝ := fun j u => (P.p0 j u + P.W j u) * k j u
  have hk (j : J) : Measurable (k j) := by dsimp [k]; fun_prop
  have he (j : J) : Integrable (e j) μh := hq j
  have he0 (j : J) : ∀ᵐ u ∂μh, 0 ≤ e j u := by
    filter_upwards [P.positive j] with u hu
    exact mul_nonneg (by linarith [hu.1,hu.2]) (Real.exp_pos _).le
  have hdom (j : J) : ∀ᵐ u ∂μh, |P.W j u * k j u| ≤ e j u := by
    filter_upwards [P.positive j] with u hu
    rw [abs_of_nonneg (mul_nonneg hu.1.le (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right (by linarith [hu.1,hu.2]) (Real.exp_pos _).le
  have heq (j : J) : (∫ u, e j u ∂μh) = thermalEnvelope A spin β j := by
    unfold thermalEnvelope
    exact integral_Ici_eq_integral_Ioi
  have hes : Summable (fun j => ∫ u, e j u ∂μh) := by
    simpa only [heq] using hs
  have hp0 (j : J) : Integrable (fun u => P.p0 j u * k j u) μh := by
    apply (he j).mono' ((P.p0meas j).mul (hk j)).aestronglyMeasurable
    filter_upwards [P.positive j] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [hu.1,hu.2]) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right (by linarith [hu.1]) (Real.exp_pos _).le
  have hBs : Summable (fun j => ∫ u, P.p0 j u * k j u ∂μh) := by
    apply Summable.of_nonneg_of_le _ _ hes
    · intro j
      apply integral_nonneg_of_ae
      filter_upwards [P.positive j] with u hu
      exact mul_nonneg (by linarith [hu.1,hu.2]) (Real.exp_pos _).le
    · intro j
      apply integral_mono_ae (hp0 j) (he j)
      filter_upwards [P.positive j] with u hu
      exact mul_le_mul_of_nonneg_right (by linarith [hu.1]) (Real.exp_pos _).le
  obtain ⟨hat, hdt⟩ := tp10_thermal_cell_summability D f spin β hβ hq hs hqhalf hshalf
  apply tp10_global_spectral_expansion
    (fun j : J => ∫ u, k j u ∂seed j)
    (fun j : J => ∫ u, P.p0 j u * k j u ∂μh)
    (fun z : J × ℕ => k z.1 (Wariorge.QuantilePopulation.barycenter
      (A.p f z.1) (A.local_rec f z.1) z.2))
    (fun z : J × ℕ => ∫ u, k z.1 u ∂(quantileCell
      (A.p f z.1) (A.local_rec f z.1) z.2).measure)
    (fun z : J × (J × ℕ) => ∫ u, P.W z.1 u * k z.1 u *
      term A (positiveWrapper K) f z.1 u z.2 ∂μh)
  · exact hseed.add hBs
  · exact hat
  · exact hdt
  · exact tp10_signed_global_compensation_summable D K f P.W k e P.Wmeas hk he he0 hdom hes hb
  · intro j
    exact tp10_row_spectral_expansion μ ha P K T hT f hf j (seed j) (k j) (e j)
      (hk j) (he j) (he0 j) (hdom j) hb
      (thermal_density_integrable A f spin β j (hq j)) (hp0 j)

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open Wariorge.Quantile Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

theorem tp10_spinful_atomic_test_summability
    {J : Type*} [Countable J] {X : Type*}
    (D : Inputs J X) (f : X) (spin : J → ℝ) (β : ℝ)
    (hβ : 0 ≤ β)
    (hqhalf : ∀ j, IntegrableOn (fun u => (band D).q j u *
      Real.exp (-(β/2)*(|spin j|+u^2))) (Ici 0) volume)
    (hshalf : Summable (thermalEnvelope (band D) spin (β/2)))
    (k : J → ℝ → ℝ)
    (hk : ∀ j u, 0 ≤ u → |k j u| ≤ Real.exp (-β*(|spin j|+u^2))) :
    Summable (fun z : J × ℕ => |k z.1
      (Wariorge.QuantilePopulation.barycenter ((band D).p f z.1)
        ((band D).local_rec f z.1) z.2)|) := by
  have h := (atoms_global_thermal (band D) f spin β hβ hqhalf hshalf).1
  apply Summable.of_nonneg_of_le (fun z => abs_nonneg _) _ h
  intro z
  unfold atomWeight Wariorge.QuantilePopulation.rowEnergy
  exact hk z.1 _ (Wariorge.QuantilePopulation.barycenter_positive
    ((band D).p f z.1) ((band D).local_rec f z.1) z.2).le

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open Wariorge.Quantile Wariorge.CellResponse Wariorge.CellMeasure
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

theorem tp10_spinful_removed_test_summability
    {J : Type*} [Countable J] {X : Type*}
    (D : Inputs J X) (f : X) (spin : J → ℝ) (β : ℝ)
    (hq : ∀ j, IntegrableOn (fun u => (band D).q j u *
      Real.exp (-β*(|spin j|+u^2))) (Ici 0) volume)
    (hs : Summable (thermalEnvelope (band D) spin β))
    (k : J → ℝ → ℝ) (hm : ∀ j, Measurable (k j))
    (hk : ∀ j u, 0 ≤ u → |k j u| ≤ Real.exp (-β*(|spin j|+u^2))) :
    Summable (fun z : J × ℕ => |∫ u, k z.1 u ∂(quantileCell
      ((band D).p f z.1) ((band D).local_rec f z.1) z.2).measure|) := by
  have h := (removed_global_thermal (band D) f spin β hq hs).1
  apply Summable.of_nonneg_of_le (fun z => abs_nonneg _) _ h
  intro z
  let P := (band D).p f z.1
  let c := quantileCell P ((band D).local_rec f z.1) z.2
  let g : ℝ → ℝ := fun u => Real.exp (-β*(|spin z.1|+u^2))
  have hg : Integrable g c.measure := by
    apply (density_integrable_iff c g).2
    have hi := thermal_density_integrable (band D) f spin β z.1 (hq z.1)
    exact hi.mono_set (fun x hx => (boundary_spec P z.2).1.trans hx.1)
  have hdom : ∀ᵐ u ∂c.measure, ‖k z.1 u‖ ≤ g u := by
    filter_upwards [density_measure_support c] with u hu
    rw [Real.norm_eq_abs]
    exact hk z.1 u ((boundary_spec P z.2).1.trans hu.1)
  have hi : Integrable (k z.1) c.measure :=
    hg.mono' (hm z.1).aestronglyMeasurable hdom
  change |∫ u, k z.1 u ∂c.measure| ≤ ∫ u, g u ∂c.measure
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm (k z.1)).trans
    (integral_mono_ae hi.norm hg hdom)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open Wariorge.Quantile Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03
theorem tp10_dominated_global_spectral_expansion
    {J : Type*} [MeasurableSpace J] [Countable J]
    (μ : Measure (J × ℝ)) (ha : RowAE μ)
    (P : NormalizedInputs J) (K : Kernels J)
    (T : region μ → region μ)
    (hT : ∀ f : region μ, (fun z => (T f).val z) =ᵐ[μ]
      responseFunction μ (normalizedInputs μ ha P) K f)
    (f : region μ) (hf : T f = f)
    (seed : J → Measure ℝ) (spin : J → ℝ) (β : ℝ)
    (hβ : 0 ≤ β)
    (hq : ∀ j, IntegrableOn (fun u => (P.p0 j u + P.W j u) *
      Real.exp (-β*(|spin j|+u^2))) (Ici 0) volume)
    (hs : Summable (thermalEnvelope (band (normalizedInputs μ ha P)) spin β))
    (hqhalf : ∀ j, IntegrableOn (fun u => (P.p0 j u + P.W j u) *
      Real.exp (-(β/2)*(|spin j|+u^2))) (Ici 0) volume)
    (hshalf : Summable (thermalEnvelope (band (normalizedInputs μ ha P)) spin (β/2)))
    (k : J → ℝ → ℝ) (hk : ∀ j, Measurable (k j))
    (hkdom : ∀ j u, 0 ≤ u → |k j u| ≤ Real.exp (-β*(|spin j|+u^2)))
    (hseed : Summable (fun j => ∫ u, k j u ∂seed j))
    (hb : (K.C / 8) * (tsum (fun i => budget (band (normalizedInputs μ ha P)) i)) ≤ 1) :
    let A := band (normalizedInputs μ ha P)
    let F : J → ℝ := fun j => ∫ u, k j u ∂seed j
    let B : J → ℝ := fun j => ∫ u, P.p0 j u * k j u ∂μh
    let a : J × ℕ → ℝ := fun z => k z.1 (Wariorge.QuantilePopulation.barycenter
      (A.p f z.1) (A.local_rec f z.1) z.2)
    let d : J × ℕ → ℝ := fun z => ∫ u, k z.1 u ∂(quantileCell
      (A.p f z.1) (A.local_rec f z.1) z.2).measure
    let C : J × (J × ℕ) → ℝ := fun z => ∫ u, P.W z.1 u * k z.1 u *
      term A (positiveWrapper K) f z.1 u z.2 ∂μh
    (tsum (fun j => F j + tsum (fun n : ℕ => a (j,n)))) =
      tsum (fun j => F j + B j) + tsum (tp10_balanced_contribution a d C) := by
  dsimp only
  let D := normalizedInputs μ ha P
  let A := band D
  let e : J → ℝ → ℝ := fun j u => (P.p0 j u + P.W j u) * Real.exp (-β*(|spin j|+u^2))
  have he (j : J) : Integrable (e j) μh := hq j
  have he0 (j : J) : ∀ᵐ u ∂μh, 0 ≤ e j u := by
    filter_upwards [P.positive j] with u hu
    exact mul_nonneg (by linarith [hu.1,hu.2]) (Real.exp_pos _).le
  have hu0 (j : J) : ∀ᵐ u ∂μh, 0 ≤ u := ae_restrict_mem measurableSet_Ici
  have hdom (j : J) : ∀ᵐ u ∂μh, |P.W j u * k j u| ≤ e j u := by
    filter_upwards [P.positive j, hu0 j] with u hu h0
    rw [abs_mul, abs_of_nonneg hu.1.le]
    exact (mul_le_mul_of_nonneg_left (hkdom j u h0) hu.1.le).trans
      (mul_le_mul_of_nonneg_right (by linarith [hu.1,hu.2]) (Real.exp_pos _).le)
  have heq (j : J) : (∫ u, e j u ∂μh) = thermalEnvelope A spin β j := by
    unfold thermalEnvelope
    exact integral_Ici_eq_integral_Ioi
  have hes : Summable (fun j => ∫ u, e j u ∂μh) := by
    simpa only [heq] using hs
  have hp0 (j : J) : Integrable (fun u => P.p0 j u * k j u) μh := by
    apply (he j).mono' ((P.p0meas j).mul (hk j)).aestronglyMeasurable
    filter_upwards [P.positive j, hu0 j] with u hu h0
    have hp : 0 ≤ P.p0 j u := by linarith [hu.1,hu.2]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_left (hkdom j u h0) hp).trans
      (mul_le_mul_of_nonneg_right (by linarith [hu.1]) (Real.exp_pos _).le)
  have hBsabs : Summable (fun j => |∫ u, P.p0 j u * k j u ∂μh|) := by
    apply Summable.of_nonneg_of_le (fun j => abs_nonneg _) _ hes
    intro j
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono_ae (hp0 j).norm (he j)
    filter_upwards [P.positive j, hu0 j] with u hu h0
    have hp : 0 ≤ P.p0 j u := by linarith [hu.1,hu.2]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_left (hkdom j u h0) hp).trans
      (mul_le_mul_of_nonneg_right (by linarith [hu.1]) (Real.exp_pos _).le)
  have hBs : Summable (fun j => ∫ u, P.p0 j u * k j u ∂μh) := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs] using hBsabs
  have hat := tp10_spinful_atomic_test_summability D f spin β hβ hqhalf hshalf k hkdom
  have hdt := tp10_spinful_removed_test_summability D f spin β hq hs k hk hkdom
  have hp (j : J) : Integrable (fun u => (A.p f j).p u * k j u) μh := by
    apply (thermal_density_integrable A f spin β j (hq j)).mono'
      ((A.measurable_p f j).mul (hk j)).aestronglyMeasurable
    filter_upwards [A.upper_envelope f j, hu0 j] with u hu h0
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hu.1]
    exact mul_le_mul_of_nonneg_left (hkdom j u h0) hu.1
  apply tp10_global_spectral_expansion
    (fun j : J => ∫ u, k j u ∂seed j)
    (fun j : J => ∫ u, P.p0 j u * k j u ∂μh)
    (fun z : J × ℕ => k z.1 (Wariorge.QuantilePopulation.barycenter
      (A.p f z.1) (A.local_rec f z.1) z.2))
    (fun z : J × ℕ => ∫ u, k z.1 u ∂(quantileCell
      (A.p f z.1) (A.local_rec f z.1) z.2).measure)
    (fun z : J × (J × ℕ) => ∫ u, P.W z.1 u * k z.1 u *
      term A (positiveWrapper K) f z.1 u z.2 ∂μh)
  · exact hseed.add hBs
  · exact hat
  · exact hdt
  · exact tp10_signed_global_compensation_summable D K f P.W k e P.Wmeas hk he he0 hdom hes hb
  · intro j
    exact tp10_row_spectral_expansion μ ha P K T hT f hf j (seed j) (k j) (e j)
      (hk j) (he j) (he0 j) (hdom j) hb
      (hp j) (hp0 j)

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open scoped BigOperators

theorem tp10_consistency_transfer {T I : Type*}
    (g : T → T) (Z Zref : T → ℝ) (Q : I → T → ℝ)
    (hexp : ∀ t, Z t = Zref t + tsum (fun z => Q z t))
    (href : ∀ t, Zref (g t) = Zref t)
    (hcell : ∀ z t, Q z (g t) = Q z t) :
    ∀ t, Z (g t) = Z t := by
  intro t
  have hc : tsum (fun z => Q z (g t)) = tsum (fun z => Q z t) :=
    tsum_congr (fun z => hcell z t)
  rw [hexp (g t), hexp t, href t, hc]

theorem tp10_spectral_consistency {T J : Type*} [Countable J]
    (g : T → T) (F B : T → J → ℝ)
    (a d : T → J × ℕ → ℝ) (C : T → J × (J × ℕ) → ℝ)
    (hrefsum : ∀ t, Summable (fun j => F t j + B t j))
    (ha : ∀ t, Summable (fun z => |a t z|))
    (hd : ∀ t, Summable (fun z => |d t z|))
    (hC : ∀ t, Summable (fun z => |C t z|))
    (hrow : ∀ t (j : J),
      F t j + tsum (fun n : ℕ => a t (j,n)) =
        (F t j + B t j) + tsum (fun n : ℕ => a t (j,n)) -
        tsum (fun n : ℕ => d t (j,n)) + tsum (fun z : J × ℕ => C t (j,z)))
    (href : ∀ t, tsum (fun j => F (g t) j + B (g t) j) =
      tsum (fun j => F t j + B t j))
    (hcell : ∀ z t, tp10_balanced_contribution (a (g t)) (d (g t)) (C (g t)) z =
      tp10_balanced_contribution (a t) (d t) (C t) z) :
    ∀ t, tsum (fun j : J => F (g t) j + tsum (fun n : ℕ => a (g t) (j,n))) =
      tsum (fun j : J => F t j + tsum (fun n : ℕ => a t (j,n))) := by
  apply tp10_consistency_transfer g
    (fun t => tsum (fun j : J => F t j + tsum (fun n : ℕ => a t (j,n))))
    (fun t => tsum (fun j : J => F t j + B t j))
    (fun z t => tp10_balanced_contribution (a t) (d t) (C t) z)
  · intro t
    exact tp10_global_spectral_expansion (F t) (B t) (a t) (d t) (C t)
      (hrefsum t) (ha t) (hd t) (hC t) (hrow t)
  · exact href
  · exact hcell

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open scoped BigOperators
theorem tp10_simultaneous_spectral_consistency {Λ T J : Type*} [Countable J]
    (g : Λ → T → T) (F B : T → J → ℝ)
    (a d : T → J × ℕ → ℝ) (C : T → J × (J × ℕ) → ℝ)
    (hrefsum : ∀ t, Summable (fun j => F t j + B t j))
    (ha : ∀ t, Summable (fun z => |a t z|))
    (hd : ∀ t, Summable (fun z => |d t z|))
    (hC : ∀ t, Summable (fun z => |C t z|))
    (hrow : ∀ t (j : J),
      F t j + tsum (fun n : ℕ => a t (j,n)) =
        (F t j + B t j) + tsum (fun n : ℕ => a t (j,n)) -
        tsum (fun n : ℕ => d t (j,n)) + tsum (fun z : J × ℕ => C t (j,z)))
    (href : ∀ ell t, tsum (fun j => F (g ell t) j + B (g ell t) j) =
      tsum (fun j => F t j + B t j))
    (hcell : ∀ ell z t, tp10_balanced_contribution (a (g ell t)) (d (g ell t)) (C (g ell t)) z =
      tp10_balanced_contribution (a t) (d t) (C t) z) :
    ∀ ell t, tsum (fun j : J => F (g ell t) j + tsum (fun n : ℕ => a (g ell t) (j,n))) =
      tsum (fun j : J => F t j + tsum (fun n : ℕ => a t (j,n))) := by
  intro ell
  exact tp10_spectral_consistency (g ell) F B a d C hrefsum ha hd hC hrow
    (href ell) (hcell ell)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03
theorem tp10_common_fixedpoint {J : Type*}
    [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
    (P : NormalizedInputs J) (a : J → ℝ) (β : ℝ)
    (hw : Measurable (weight P.W (fun k v => a k + v^2) β))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => a k + v^2) β (j,u) ∂μh) < ⊤)
    (K : Kernels J)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hfixed : let μ := weighted P.W (fun k v => a k + v^2) β
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) →
        ∃ f, T f = f) :
    let μ := weighted P.W (fun k v => a k + v^2) β
    let ha := weighted_rows P.W (fun k v => a k + v^2) β hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    ∃ (T : region μ → region μ) (f : region μ),
      (∀ v : region μ, (fun z => (T v).val z) =ᵐ[μ]
        responseFunction μ (normalizedInputs μ ha P) K v) ∧
      T f = f ∧
      (∀ j, ∀ᵐ u ∂μh, P.p0 j u -
        ((band (normalizedInputs μ ha P)).p f j).p u +
        P.W j u * responseFunction μ (normalizedInputs μ ha P) K f (j,u) = 0) := by
  obtain ⟨_, _, _, _, T, hc, hk, hT⟩ :=
    tp08_physical_weighted_certificate P a β hw hs K hb
  obtain ⟨f, hf⟩ := hfixed T hc hk
  exact ⟨T, f, hT, hf, fun j => tp09_fixedpoint_row_cancellation _ _ P K T hT f hf j⟩

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

def tp10_spectral_measure {J X : Type*} [MeasurableSpace J]
    (A : DensityBand J X) (f : X) (seed : Measure (J × ℝ)) :
    Measure (J × ℝ) :=
  seed + Measure.sum (fun z : J × ℕ =>
    Measure.dirac (z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2))

theorem tp10_spectral_measure_apply {J X : Type*} [MeasurableSpace J]
    (A : DensityBand J X) (f : X) (seed : Measure (J × ℝ))
    (S : Set (J × ℝ)) (hS : MeasurableSet S) :
    tp10_spectral_measure A f seed S =
      seed S + tsum (fun z : J × ℕ =>
        Measure.dirac (z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2) S) := by
  unfold tp10_spectral_measure
  rw [Measure.add_apply, Measure.sum_apply _ hS]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse

theorem tp10_spectral_seed_le {J X : Type*} [MeasurableSpace J]
    (A : DensityBand J X) (f : X) (seed : Measure (J × ℝ)) :
    seed ≤ tp10_spectral_measure A f seed := by
  apply Measure.le_iff.mpr
  intro S hS
  rw [tp10_spectral_measure_apply A f seed S hS]
  exact le_add_of_nonneg_right (zero_le _)

theorem tp10_atom_positive {J X : Type*} (A : DensityBand J X)
    (f : X) (z : J × ℕ) :
    0 < barycenter (A.p f z.1) (A.local_rec f z.1) z.2 :=
  barycenter_positive _ _ _

theorem tp10_atom_injective {J X : Type*} (A : DensityBand J X) (f : X) :
    Function.Injective (fun z : J × ℕ =>
      (z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)) := by
  rintro ⟨j,n⟩ ⟨k,m⟩ h
  have hj : j = k := congrArg Prod.fst h
  subst k
  have hn : n = m := (barycenter_strictMono (A.p f j) (A.local_rec f j)).injective
    (congrArg Prod.snd h)
  subst m
  rfl

theorem tp10_spectral_bounded_finite {X : Type*} [MeasurableSpace ℤ]
    (A : DensityBand ℤ X) (f : X) (seed : Measure (ℤ × ℝ))
    (R : ℝ) (S : Set (ℤ × ℝ)) (hS : MeasurableSet S)
    (hbound : ∀ z ∈ S, |(z.1 : ℝ)| + z.2^2 ≤ R)
    (hseed : seed S < ∞) :
    tp10_spectral_measure A f seed S < ∞ := by
  classical
  let p := fun z : ℤ × ℕ =>
    (z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)
  let B := (tp09_integer_spin_bounded_atoms A f R).toFinset
  have hz : ∀ z : ℤ × ℕ, z ∉ B → Measure.dirac (p z) S = 0 := by
    intro z hn
    rw [Measure.dirac_apply' _ hS, indicator_of_not_mem]
    intro hm
    apply hn
    exact (Set.Finite.mem_toFinset (tp09_integer_spin_bounded_atoms A f R)).mpr
      (hbound (p z) hm)
  rw [tp10_spectral_measure_apply A f seed S hS]
  change seed S + (∑' z, Measure.dirac (p z) S) < ∞
  rw [tsum_eq_sum hz]
  have hle : (∑ z ∈ B, Measure.dirac (p z) S) ≤ ∑ _z ∈ B, (1 : ℝ≥0∞) := by
    apply Finset.sum_le_sum
    intro z _
    simpa only [measure_univ] using
      (measure_mono (subset_univ S) (μ := Measure.dirac (p z)))
  exact ENNReal.add_lt_top.mpr ⟨hseed, hle.trans_lt (by simp)⟩

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse

theorem tp10_spectral_atom_mass {J X : Type*} [MeasurableSpace J]
    [MeasurableSingletonClass J] (A : DensityBand J X) (f : X)
    (seed : Measure (J × ℝ)) (z : J × ℕ) :
    let p := fun w : J × ℕ =>
      (w.1, barycenter (A.p f w.1) (A.local_rec f w.1) w.2)
    tp10_spectral_measure A f seed {p z} = seed {p z} + 1 := by
  classical
  dsimp only
  rw [tp10_spectral_measure_apply A f seed _ (measurableSet_singleton _)]
  congr 1
  rw [tsum_eq_single z]
  · exact Measure.dirac_apply_of_mem (mem_singleton _)
  · intro w hw
    rw [Measure.dirac_apply, indicator_of_not_mem]
    intro hm
    exact hw (tp10_atom_injective A f (mem_singleton_iff.mp hm))

theorem tp10_spectral_off_atoms {J X : Type*} [MeasurableSpace J]
    [MeasurableSingletonClass J] (A : DensityBand J X) (f : X)
    (seed : Measure (J × ℝ)) (x : J × ℝ)
    (hx : x ∉ Set.range (fun w : J × ℕ =>
      (w.1, barycenter (A.p f w.1) (A.local_rec f w.1) w.2))) :
    tp10_spectral_measure A f seed {x} = seed {x} := by
  rw [tp10_spectral_measure_apply A f seed _ (measurableSet_singleton _)]
  have he : (fun w : J × ℕ =>
      Measure.dirac (w.1, barycenter (A.p f w.1) (A.local_rec f w.1) w.2) {x}) =
      fun _ => 0 := by
    funext w
    rw [Measure.dirac_apply, indicator_of_not_mem]
    intro hm
    exact hx ⟨w, mem_singleton_iff.mp hm⟩
  rw [he]
  simp

theorem tp10_spectral_lintegral {J X : Type*} [MeasurableSpace J]
    (A : DensityBand J X) (f : X) (seed : Measure (J × ℝ))
    (k : J × ℝ → ℝ≥0∞) (hk : Measurable k) :
    (∫⁻ x, k x ∂tp10_spectral_measure A f seed) =
      (∫⁻ x, k x ∂seed) + tsum (fun w : J × ℕ =>
        k (w.1, barycenter (A.p f w.1) (A.local_rec f w.1) w.2)) := by
  unfold tp10_spectral_measure
  rw [lintegral_add_measure, lintegral_sum_measure]
  congr 1
  apply tsum_congr
  intro w
  exact lintegral_dirac' _ hk

theorem tp10_spectral_thermal_finite {J X : Type*} [MeasurableSpace J]
    (A : DensityBand J X) (f : X) (seed : Measure (J × ℝ))
    (spin : J → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (hq : ∀ i, IntegrableOn (fun x => A.q i x * Real.exp (-(β/2)*(|spin i|+x^2))) (Ici 0) volume)
    (hs : Summable (thermalEnvelope A spin (β/2)))
    (hk : Measurable (fun x : J × ℝ => ENNReal.ofReal (Real.exp (-β*(|spin x.1|+x.2^2)))))
    (hseed : (∫⁻ x : J × ℝ, ENNReal.ofReal (Real.exp (-β*(|spin x.1|+x.2^2))) ∂seed) < ∞) :
    (∫⁻ x : J × ℝ, ENNReal.ofReal (Real.exp (-β*(|spin x.1|+x.2^2))) ∂tp10_spectral_measure A f seed) < ∞ := by
  rw [tp10_spectral_lintegral A f seed _ hk]
  apply ENNReal.add_lt_top.mpr
  refine ⟨hseed, ?_⟩
  have h := (atoms_global_thermal A f spin β hβ hq hs).1
  change (∑' w : J × ℕ, ENNReal.ofReal (atomWeight A f spin β w.1 w.2)) < ∞
  have hn : ∀ w : J × ℕ, 0 ≤ atomWeight A f spin β w.1 w.2 :=
    fun w => (Real.exp_pos _).le
  have he := ENNReal.ofReal_tsum_of_nonneg hn h
  exact he ▸ ENNReal.ofReal_lt_top

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse

theorem tp10_common_measure_consistency {J X T L : Type*} [MeasurableSpace J]
    (A : DensityBand J X) (f : X) (seed : Measure (J × ℝ))
    (g : L → T → T) (k : T → J × ℝ → ℝ≥0∞)
    (hk : ∀ t, Measurable (k t))
    (B : T → ℝ≥0∞) (Q : T → ℝ≥0∞)
    (hbalance : ∀ t,
      (∫⁻ x, k t x ∂seed) + tsum (fun w : J × ℕ =>
        k t (w.1, barycenter (A.p f w.1) (A.local_rec f w.1) w.2)) = B t + Q t)
    (hB : ∀ l t, B (g l t) = B t)
    (hQ : ∀ l t, Q (g l t) = Q t) :
    ∀ l t, (∫⁻ x, k (g l t) x ∂tp10_spectral_measure A f seed) =
      (∫⁻ x, k t x ∂tp10_spectral_measure A f seed) := by
  intro l t
  rw [tp10_spectral_lintegral A f seed _ (hk (g l t)),
      tp10_spectral_lintegral A f seed _ (hk t),
      hbalance (g l t), hbalance t, hB l t, hQ l t]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

theorem tp10_existential_spectral_certificate {J : Type*}
    [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
    (P : NormalizedInputs J) (a : J → ℝ) (β : ℝ)
    (hw : Measurable (weight P.W (fun k v => a k + v^2) β))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => a k + v^2) β (j,u) ∂μh) < ⊤)
    (K : Kernels J)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hfixed : let μ := weighted P.W (fun k v => a k + v^2) β
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) →
        ∃ f, T f = f)
    (seed : Measure (J × ℝ)) :
    let μ := weighted P.W (fun k v => a k + v^2) β
    let ha := weighted_rows P.W (fun k v => a k + v^2) β hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let A := band (normalizedInputs μ ha P)
    ∃ (T : region μ → region μ) (f : region μ) (ξ : Measure (J × ℝ)),
      (∀ v : region μ, (fun z => (T v).val z) =ᵐ[μ]
        responseFunction μ (normalizedInputs μ ha P) K v) ∧
      T f = f ∧
      (∀ j, ∀ᵐ u ∂μh, P.p0 j u - (A.p f j).p u +
        P.W j u * responseFunction μ (normalizedInputs μ ha P) K f (j,u) = 0) ∧
      ξ = tp10_spectral_measure A f seed ∧ seed ≤ ξ ∧
      (∀ z : J × ℕ, 0 < barycenter (A.p f z.1) (A.local_rec f z.1) z.2) ∧
      (∀ z : J × ℕ, ξ {(z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)} =
        seed {(z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)} + 1) ∧
      (∀ k : J × ℝ → ℝ≥0∞, Measurable k →
        (∫⁻ x, k x ∂ξ) = (∫⁻ x, k x ∂seed) + tsum (fun z : J × ℕ =>
          k (z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2))) := by
  dsimp only
  obtain ⟨T, f, hT, hf, hc⟩ := tp10_common_fixedpoint P a β hw hs K hb hfixed
  let A := band (normalizedInputs (weighted P.W (fun k v => a k + v^2) β)
    (weighted_rows P.W (fun k v => a k + v^2) β hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))) P)
  exact ⟨T, f, tp10_spectral_measure A f seed, hT, hf, hc, rfl,
    tp10_spectral_seed_le A f seed, tp10_atom_positive A f,
    tp10_spectral_atom_mass A f seed, tp10_spectral_lintegral A f seed⟩

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

theorem tp10_full_spectral_certificate
    [MeasurableSpace ℤ] [MeasurableSingletonClass ℤ]
    (P : NormalizedInputs ℤ) (a : ℤ → ℝ) (β : ℝ)
    (hw : Measurable (weight P.W (fun k v => a k + v^2) β))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => a k + v^2) β (j,u) ∂μh) < ⊤)
    (K : Kernels ℤ)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hfixed : let μ := weighted P.W (fun k v => a k + v^2) β
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) →
        ∃ f, T f = f)
    (seed : Measure (ℤ × ℝ)) :
    let μ := weighted P.W (fun k v => a k + v^2) β
    let ha := weighted_rows P.W (fun k v => a k + v^2) β hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let A := band (normalizedInputs μ ha P)
    ∃ (T : region μ → region μ) (f : region μ) (ξ : Measure (ℤ × ℝ)),
      (∀ v : region μ, (fun z => (T v).val z) =ᵐ[μ]
        responseFunction μ (normalizedInputs μ ha P) K v) ∧
      T f = f ∧
      (∀ j, ∀ᵐ u ∂μh, P.p0 j u - (A.p f j).p u +
        P.W j u * responseFunction μ (normalizedInputs μ ha P) K f (j,u) = 0) ∧
      ξ = tp10_spectral_measure A f seed ∧ seed ≤ ξ ∧
      (∀ z : ℤ × ℕ, 0 < barycenter (A.p f z.1) (A.local_rec f z.1) z.2) ∧
      (∀ z : ℤ × ℕ, ξ {(z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)} =
        seed {(z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)} + 1) ∧
      (∀ k : ℤ × ℝ → ℝ≥0∞, Measurable k →
        (∫⁻ x, k x ∂ξ) = (∫⁻ x, k x ∂seed) + tsum (fun z : ℤ × ℕ =>
          k (z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2))) ∧
      (∀ x : ℤ × ℝ, x ∉ Set.range (fun w : ℤ × ℕ =>
        (w.1, barycenter (A.p f w.1) (A.local_rec f w.1) w.2)) → ξ {x} = seed {x}) ∧
      (∀ (R : ℝ) (S : Set (ℤ × ℝ)), MeasurableSet S →
        (∀ z ∈ S, |(z.1 : ℝ)| + z.2^2 ≤ R) → seed S < ∞ → ξ S < ∞) ∧
      (∀ (b : ℝ), 0 ≤ b →
        (∀ i, IntegrableOn (fun x => A.q i x * Real.exp (-(b/2)*(|(i : ℝ)|+x^2))) (Ici 0) volume) →
        Summable (thermalEnvelope A (fun i => (i : ℝ)) (b/2)) →
        Measurable (fun x : ℤ × ℝ => ENNReal.ofReal (Real.exp (-b*(|(x.1 : ℝ)|+x.2^2)))) →
        (∫⁻ x : ℤ × ℝ, ENNReal.ofReal (Real.exp (-b*(|(x.1 : ℝ)|+x.2^2))) ∂seed) < ∞ →
        (∫⁻ x : ℤ × ℝ, ENNReal.ofReal (Real.exp (-b*(|(x.1 : ℝ)|+x.2^2))) ∂ξ) < ∞) := by
  dsimp only
  obtain ⟨T, f, hT, hf, hc⟩ := tp10_common_fixedpoint P a β hw hs K hb hfixed
  let A := band (normalizedInputs (weighted P.W (fun k v => a k + v^2) β)
    (weighted_rows P.W (fun k v => a k + v^2) β hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))) P)
  exact ⟨T, f, tp10_spectral_measure A f seed, hT, hf, hc, rfl,
    tp10_spectral_seed_le A f seed, tp10_atom_positive A f,
    tp10_spectral_atom_mass A f seed, tp10_spectral_lintegral A f seed,
    tp10_spectral_off_atoms A f seed, tp10_spectral_bounded_finite A f seed,
    fun b => tp10_spectral_thermal_finite A f seed (fun i => (i : ℝ)) b⟩

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

theorem tp10_conditional_emb_certificate {L U : Type*}
    [MeasurableSpace ℤ] [MeasurableSingletonClass ℤ]
    (P : NormalizedInputs ℤ) (a : ℤ → ℝ) (β : ℝ)
    (hw : Measurable (weight P.W (fun k v => a k + v^2) β))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => a k + v^2) β (j,u) ∂μh) < ⊤)
    (K : Kernels ℤ)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hfixed : let μ := weighted P.W (fun k v => a k + v^2) β
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) →
        ∃ f, T f = f)
    (seed : Measure (ℤ × ℝ)) :
    let μ := weighted P.W (fun k v => a k + v^2) β
    let ha := weighted_rows P.W (fun k v => a k + v^2) β hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let A := band (normalizedInputs μ ha P)
    ∃ (T : region μ → region μ) (f : region μ) (ξ : Measure (ℤ × ℝ)),
      (∀ v : region μ, (fun z => (T v).val z) =ᵐ[μ]
        responseFunction μ (normalizedInputs μ ha P) K v) ∧
      T f = f ∧
      (∀ j, ∀ᵐ u ∂μh, P.p0 j u - (A.p f j).p u +
        P.W j u * responseFunction μ (normalizedInputs μ ha P) K f (j,u) = 0) ∧
      ξ = tp10_spectral_measure A f seed ∧ seed ≤ ξ ∧
      (∀ z : ℤ × ℕ, 0 < barycenter (A.p f z.1) (A.local_rec f z.1) z.2) ∧
      (∀ z : ℤ × ℕ, ξ {(z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)} =
        seed {(z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)} + 1) ∧
      (∀ k : ℤ × ℝ → ℝ≥0∞, Measurable k →
        (∫⁻ x, k x ∂ξ) = (∫⁻ x, k x ∂seed) + tsum (fun z : ℤ × ℕ =>
          k (z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2))) ∧
      (∀ x : ℤ × ℝ, x ∉ Set.range (fun w : ℤ × ℕ =>
        (w.1, barycenter (A.p f w.1) (A.local_rec f w.1) w.2)) → ξ {x} = seed {x}) ∧
      (∀ (R : ℝ) (S : Set (ℤ × ℝ)), MeasurableSet S →
        (∀ z ∈ S, |(z.1 : ℝ)| + z.2^2 ≤ R) → seed S < ∞ → ξ S < ∞) ∧
      (∀ (b : ℝ), 0 ≤ b →
        (∀ i, IntegrableOn (fun x => A.q i x * Real.exp (-(b/2)*(|(i : ℝ)|+x^2))) (Ici 0) volume) →
        Summable (thermalEnvelope A (fun i => (i : ℝ)) (b/2)) →
        Measurable (fun x : ℤ × ℝ => ENNReal.ofReal (Real.exp (-b*(|(x.1 : ℝ)|+x.2^2)))) →
        (∫⁻ x : ℤ × ℝ, ENNReal.ofReal (Real.exp (-b*(|(x.1 : ℝ)|+x.2^2))) ∂seed) < ∞ →
        (∫⁻ x : ℤ × ℝ, ENNReal.ofReal (Real.exp (-b*(|(x.1 : ℝ)|+x.2^2))) ∂ξ) < ∞) ∧
      (∀ (g : L → U → U) (k : U → ℤ × ℝ → ℝ≥0∞),
        (∀ t, Measurable (k t)) →
        ∀ (B Q : U → ℝ≥0∞),
        (∀ t, (∫⁻ x, k t x ∂seed) + tsum (fun w : ℤ × ℕ =>
          k t (w.1, barycenter (A.p f w.1) (A.local_rec f w.1) w.2)) = B t + Q t) →
        (∀ l t, B (g l t) = B t) →
        (∀ l t, Q (g l t) = Q t) →
        ∀ l t, (∫⁻ x, k (g l t) x ∂ξ) = (∫⁻ x, k t x ∂ξ)) := by
  dsimp only
  obtain ⟨T, f, hT, hf, hc⟩ := tp10_common_fixedpoint P a β hw hs K hb hfixed
  let A := band (normalizedInputs (weighted P.W (fun k v => a k + v^2) β)
    (weighted_rows P.W (fun k v => a k + v^2) β hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))) P)
  exact ⟨T, f, tp10_spectral_measure A f seed, hT, hf, hc, rfl,
    tp10_spectral_seed_le A f seed, tp10_atom_positive A f,
    tp10_spectral_atom_mass A f seed, tp10_spectral_lintegral A f seed,
    tp10_spectral_off_atoms A f seed, tp10_spectral_bounded_finite A f seed,
    fun b => tp10_spectral_thermal_finite A f seed (fun i => (i : ℝ)) b,
    fun g k hk B Q hb hB hQ => tp10_common_measure_consistency A f seed g k hk B Q hb hB hQ⟩

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open Wariorge.CellMeasure Wariorge.CellResponse Wariorge.Quantile Wariorge.QuantilePopulation
open scoped ENNReal

theorem tp10_quantile_balanced_pair (P : HalfLineDensity) (hr : ReciprocalLocal P) (n : ℕ) :
    let c := quantileCell P hr n
    let p := Measure.dirac (barycenter P hr n)
    let q := c.measure
    p.real univ = q.real univ ∧
    (∃ Z : ℝ, 0 ≤ Z ∧ (∀ᵐ z ∂p, |z| ≤ Z) ∧ (∀ᵐ z ∂q, |z| ≤ Z)) ∧
    (∀ f : ℝ → ℝ, Continuous f → Integrable f p ∧ Integrable f q) ∧
    (∀ f : ℝ → ℝ, signedIntegral (cellSigned c) f =
      (∫ x, f x ∂p) - (∫ x, f x ∂q)) := by
  dsimp only
  let c := quantileCell P hr n
  have hb : barycenter P hr n ∈ Icc c.l c.r := barycenter_in_cell c
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [measureReal_def]
  · let Z := max |c.l| |c.r|
    have hz (x : ℝ) (hx : x ∈ Icc c.l c.r) : |x| ≤ Z := by
      apply abs_le.mpr
      constructor
      · have h := le_max_left |c.l| |c.r|
        have h' := neg_abs_le c.l
        dsimp [Z]
        linarith [hx.1]
      · exact hx.2.trans ((le_abs_self c.r).trans (le_max_right _ _))
    refine ⟨Z, (abs_nonneg c.l).trans (le_max_left _ _), ?_, ?_⟩
    · exact (ae_dirac_iff (measurableSet_le measurable_id.abs measurable_const)).2 (hz _ hb)
    · exact (density_measure_support c).mono (fun x hx => hz x hx)
  · intro f hf
    refine ⟨integrable_dirac, ?_⟩
    obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image (f := fun x => ‖f x‖)
      (hf.norm.continuousOn : ContinuousOn (fun x => ‖f x‖) (Icc c.l c.r))
    apply (integrable_const M : Integrable (fun _ : ℝ => M) c.measure).mono'
      hf.measurable.aestronglyMeasurable
    filter_upwards [density_measure_support c] with x hx
    exact hM ⟨x,hx,rfl⟩
  · intro f
    rw [signed_integral_eq_defect, integral_dirac]
    rfl

end
end WP14.Terminal

namespace Wariorge.BalancedPoincare
noncomputable section
open MeasureTheory Set
open scoped BigOperators Topology ENNReal

-- Generic integration properties of a compact signed row, implemented
-- below by a difference of finite positive measures. The domain of
-- the integration identities is continuous functions, not arbitrary
-- functions with potentially undefined integrals.
structure CompactIntegral where
  eval : (ℝ → ℝ) → ℝ
  Z : ℝ
  M : ℝ
  Z_nonneg : 0 ≤ Z
  M_nonneg : 0 ≤ M
  subtract_constant : ∀ (f : ℝ → ℝ) (c : ℝ), Continuous f →
    eval (fun z => f z-c)=eval f-c*eval (fun _ => 1)
  bound : ∀ (f : ℝ → ℝ) (C : ℝ), Continuous f →
    (∀ z, |z| ≤ Z → |f z| ≤ C) → |eval f| ≤ M*C

def signedEval (p n : Measure ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ z, f z ∂p)-(∫ z, f z ∂n)

theorem finite_integral_bound (p : Measure ℝ) [IsFiniteMeasure p]
    (f : ℝ → ℝ) (C Z : ℝ) (hp : ∀ᵐ z ∂p, |z| ≤ Z)
    (hb : ∀ z, |z| ≤ Z → |f z| ≤ C) :
    |∫ z, f z ∂p| ≤ p.real univ*C := by
  have h := norm_integral_le_of_norm_le (f := f)
    (integrable_const C : Integrable (fun _ : ℝ => C) p) (by
      filter_upwards [hp] with z hz
      rw [Real.norm_eq_abs]
      exact hb z hz)
  simpa only [Real.norm_eq_abs,integral_const,smul_eq_mul] using h

def fromMeasures (p n : Measure ℝ) [IsFiniteMeasure p] [IsFiniteMeasure n]
    (Z : ℝ) (hZ : 0 ≤ Z)
    (hp : ∀ᵐ z ∂p, |z| ≤ Z) (hn : ∀ᵐ z ∂n, |z| ≤ Z)
    (hi : ∀ f : ℝ → ℝ, Continuous f → Integrable f p ∧ Integrable f n) :
    CompactIntegral where
  eval := signedEval p n
  Z := Z
  M := p.real univ+n.real univ
  Z_nonneg := hZ
  M_nonneg := by
    unfold Measure.real
    positivity
  subtract_constant := by
    intro f c hf
    unfold signedEval
    rw [integral_sub (hi f hf).1 (integrable_const c),
      integral_sub (hi f hf).2 (integrable_const c)]
    simp only [integral_const,smul_eq_mul,mul_one]
    ring
  bound := by
    intro f C hf hb
    unfold signedEval
    calc
      _ ≤ |∫ z, f z ∂p|+|∫ z, f z ∂n| := abs_sub _ _
      _ ≤ p.real univ*C+n.real univ*C :=
        add_le_add (finite_integral_bound p f C Z hp hb)
          (finite_integral_bound n f C Z hn hb)
      _ = _ := by ring

theorem signed_mass (p n : Measure ℝ) :
    signedEval p n (fun _ => 1)=p.real univ-n.real univ := by
  simp only [signedEval,integral_const,smul_eq_mul,mul_one]

def Balanced (σ : CompactIntegral) : Prop := σ.eval (fun _ => 1)=0

theorem equal_mass_balanced (p n : Measure ℝ) [IsFiniteMeasure p] [IsFiniteMeasure n]
    (Z : ℝ) (hZ : 0 ≤ Z)
    (hp : ∀ᵐ z ∂p, |z| ≤ Z) (hn : ∀ᵐ z ∂n, |z| ≤ Z)
    (hi : ∀ f : ℝ → ℝ, Continuous f → Integrable f p ∧ Integrable f n)
    (hm : p.real univ=n.real univ) :
    Balanced (fromMeasures p n Z hZ hp hn hi) := by
  change signedEval p n (fun _ => 1)=0
  rw [signed_mass,hm,sub_self]


end
end Wariorge.BalancedPoincare

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open Wariorge.CellMeasure Wariorge.CellResponse Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.BalancedPoincare

theorem tp10_quantile_compact_restoration_input (P : HalfLineDensity)
    (hr : ReciprocalLocal P) (n : ℕ) :
    ∃ σ : CompactIntegral, Balanced σ ∧
      (∀ f : ℝ → ℝ, σ.eval f = signedIntegral (cellSigned (quantileCell P hr n)) f) := by
  obtain ⟨hm, ⟨Z,hZ,hp,hq⟩, hi, he⟩ := tp10_quantile_balanced_pair P hr n
  let p := Measure.dirac (barycenter P hr n)
  let q := (quantileCell P hr n).measure
  refine ⟨fromMeasures p q Z hZ hp hq hi, equal_mass_balanced p q Z hZ hp hq hi hm, ?_⟩
  intro f
  exact (he f).symm

end
end WP14.Terminal

namespace Wariorge.SpinfulSpectralTests
noncomputable section
structure Torus where
  x : ℝ
  y : ℝ
  hy : 0 < y

def beta (t : Torus) : ℝ := 2*Real.pi*t.y
def phase (t : Torus) (J : ℤ) : ℝ := 2*Real.pi*t.x*(J : ℝ)
def Tmove (t : Torus) : Torus := ⟨t.x+1,t.y,t.hy⟩
def Smove (t : Torus) : Torus :=
  ⟨-t.x/(t.x^2+t.y^2),t.y/(t.x^2+t.y^2),
    div_pos t.hy (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos t.hy))⟩

theorem beta_pos (t : Torus) : 0 < beta t := by
  unfold beta
  exact mul_pos (mul_pos (by norm_num) Real.pi_pos) t.hy

def energyReading (t : Torus) (J : ℤ) (E : ℝ) : ℂ :=
  ⟨Real.exp (-beta t*E)*Real.cos (phase t J),
   Real.exp (-beta t*E)*Real.sin (phase t J)⟩

theorem energy_reading_exp (t : Torus) (J : ℤ) (E : ℝ) :
    energyReading t J E=Complex.exp (Complex.mk (-beta t*E) (phase t J)) := by
  apply Complex.ext
  · rw [Complex.exp_re]
    rfl
  · rw [Complex.exp_im]
    rfl

theorem phase_T (t : Torus) (J : ℤ) :
    phase (Tmove t) J=phase t J+(J : ℝ)*(2*Real.pi) := by
  unfold phase Tmove
  ring

theorem energy_reading_T (t : Torus) (J : ℤ) (E : ℝ) :
    energyReading (Tmove t) J E=energyReading t J E := by
  have hb : beta (Tmove t)=beta t := rfl
  apply Complex.ext
  · change Real.exp (-beta (Tmove t)*E)*Real.cos (phase (Tmove t) J) =
      Real.exp (-beta t*E)*Real.cos (phase t J)
    rw [hb,phase_T,Real.cos_add_int_mul_two_pi]
  · change Real.exp (-beta (Tmove t)*E)*Real.sin (phase (Tmove t) J) =
      Real.exp (-beta t*E)*Real.sin (phase t J)
    rw [hb,phase_T,Real.sin_add_int_mul_two_pi]


end
end Wariorge.SpinfulSpectralTests
namespace Wariorge.BalancedPoincare
noncomputable section
open MeasureTheory Set Wariorge.SpinfulSpectralTests
open scoped BigOperators Topology ENNReal
def expReading (y z : ℝ) : ℝ := Real.exp (-2*Real.pi*y*z)
def expDifference (y z : ℝ) : ℝ := expReading y z-1

theorem exp_reading_cont (y : ℝ) : Continuous (expReading y) := by
  unfold expReading
  fun_prop

theorem exp_difference_cont (y : ℝ) : Continuous (expDifference y) :=
  (exp_reading_cont y).sub continuous_const

theorem balanced_subtraction (σ : CompactIntegral) (hb : Balanced σ) (y : ℝ) :
    σ.eval (expDifference y)=σ.eval (expReading y) := by
  unfold expDifference
  rw [σ.subtract_constant _ _ (exp_reading_cont y),hb,mul_zero,sub_zero]

-- Standard scalar Taylor/mean value estimate, independent of modularity.
def ExpRemainder : Prop :=
  ∀ r : ℝ, |Real.exp r-1| ≤ |r| * Real.exp |r|

def seedConstant (σ : CompactIntegral) (Y : ℝ) : ℝ :=
  σ.M*(2*Real.pi*σ.Z*Real.exp (2*Real.pi*σ.Z*Y))

theorem exp_difference_bound (H : ExpRemainder) (Z Y y z : ℝ)
    (hZ : 0 ≤ Z) (hy : 0 ≤ y) (hyY : y ≤ Y) (hz : |z| ≤ Z) :
    |expDifference y z| ≤ (2*Real.pi*Z*Real.exp (2*Real.pi*Z*Y))*y := by
  have hp : 0 ≤ 2*Real.pi := by positivity
  have h0 : |-2*Real.pi*y*z| ≤ (2*Real.pi*Z)*y := by
    rw [show -2*Real.pi*y*z= -(2*Real.pi*y*z) by ring,abs_neg,abs_mul,abs_mul,
      abs_of_nonneg hp,abs_of_nonneg hy]
    calc
      _ ≤ (2*Real.pi*y)*Z := mul_le_mul_of_nonneg_left hz (mul_nonneg hp hy)
      _ = _ := by ring
  have h1 : |-2*Real.pi*y*z| ≤ (2*Real.pi*Z)*Y :=
    h0.trans (mul_le_mul_of_nonneg_left hyY (mul_nonneg hp hZ))
  unfold expDifference expReading
  calc
    _ ≤ |-2*Real.pi*y*z| * Real.exp |-2*Real.pi*y*z| := H _
    _ ≤ ((2*Real.pi*Z)*y)*Real.exp ((2*Real.pi*Z)*Y) :=
      mul_le_mul h0 (Real.exp_le_exp.mpr h1) (Real.exp_pos _).le
        (mul_nonneg (mul_nonneg hp hZ) hy)
    _ = _ := by ring

theorem balanced_integral_bound (H : ExpRemainder) (σ : CompactIntegral)
    (Y y : ℝ) (hy : 0 ≤ y) (hyY : y ≤ Y) :
    |σ.eval (expDifference y)| ≤ seedConstant σ Y*y := by
  calc
    _ ≤ σ.M*((2*Real.pi*σ.Z*Real.exp (2*Real.pi*σ.Z*Y))*y) :=
      σ.bound _ _ (exp_difference_cont y)
        (fun z hz => exp_difference_bound H σ.Z Y y z σ.Z_nonneg hy hyY hz)
    _ = _ := by unfold seedConstant; ring

theorem seedConstant_nonneg (σ : CompactIntegral) (Y : ℝ) :
    0 ≤ seedConstant σ Y := by
  have hM := σ.M_nonneg
  have hZ := σ.Z_nonneg
  unfold seedConstant
  positivity

-- Actual spin phase of the already certified reduced torus reading.
def rowPhase (t : Torus) (j : ℤ) : ℂ := energyReading t j 0
def rowTerm (σ : CompactIntegral) (j : ℤ) (t : Torus) : ℂ :=
  ((Real.sqrt t.y*σ.eval (expDifference t.y) : ℝ) : ℂ)*rowPhase t j

theorem rowPhase_norm (t : Torus) (j : ℤ) : ‖rowPhase t j‖=1 := by
  unfold rowPhase
  rw [energy_reading_exp,Complex.norm_exp]
  simp

theorem rowTerm_T (σ : CompactIntegral) (j : ℤ) (t : Torus) :
    rowTerm σ j (Tmove t)=rowTerm σ j t := by
  unfold rowTerm rowPhase
  rw [energy_reading_T]
  rfl

theorem rowTerm_unsubtracted (σ : CompactIntegral) (hb : Balanced σ)
    (j : ℤ) (t : Torus) :
    rowTerm σ j t =
      ((Real.sqrt t.y*σ.eval (expReading t.y) : ℝ) : ℂ)*rowPhase t j := by
  unfold rowTerm
  rw [balanced_subtraction σ hb]

theorem rowTerm_bound (H : ExpRemainder) (σ : CompactIntegral) (j : ℤ)
    (t : Torus) (Y : ℝ) (hyY : t.y ≤ Y) :
    ‖rowTerm σ j t‖ ≤ seedConstant σ Y*(Real.sqrt t.y)^3 := by
  unfold rowTerm
  rw [norm_mul,rowPhase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ Real.sqrt t.y*(seedConstant σ Y*t.y) :=
      mul_le_mul_of_nonneg_left (balanced_integral_bound H σ Y t.y t.hy.le hyY)
        (Real.sqrt_nonneg _)
    _ = _ := by
      rw [show (Real.sqrt t.y)^3=Real.sqrt t.y*t.y by
        rw [pow_succ,Real.sq_sqrt t.hy.le]; ring]
      ring

-- Compact-strip coercivity, with an explicit constant rather than
-- an assumed uniform lower bound on modular denominators.
def rowSquare (r : ℤ × ℤ) : ℝ := (r.1 : ℝ)^2+(r.2 : ℝ)^2
def denominator (t : Torus) (r : ℤ × ℤ) : ℝ :=
  ((r.1 : ℝ)*t.x+(r.2 : ℝ))^2+((r.1 : ℝ)*t.y)^2
def stripK (X δ : ℝ) : ℝ := 2+(1+2*X^2)/δ^2

theorem rowSquare_pos (r : ℤ × ℤ) (hr : r ≠ (0,0)) : 0 < rowSquare r := by
  have h : 0 ≤ rowSquare r := by unfold rowSquare; positivity
  apply lt_of_le_of_ne h
  intro he
  unfold rowSquare at he
  have h1 : (r.1 : ℝ)=0 := by nlinarith [sq_nonneg (r.1 : ℝ),sq_nonneg (r.2 : ℝ)]
  have h2 : (r.2 : ℝ)=0 := by nlinarith [sq_nonneg (r.1 : ℝ),sq_nonneg (r.2 : ℝ)]
  apply hr
  exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)

theorem stripK_ge_two (X δ : ℝ) : 2 ≤ stripK X δ := by
  unfold stripK
  have h : 0 ≤ (1+2*X^2)/δ^2 := by positivity
  linarith

theorem stripK_y (t : Torus) (X δ : ℝ) (hδ : 0 < δ)
    (hx : |t.x| ≤ X) (hy : δ ≤ t.y) :
    1+2*t.x^2 ≤ stripK X δ*t.y^2 := by
  have hX : 0 ≤ X := (abs_nonneg _).trans hx
  have hx2 : t.x^2 ≤ X^2 := by
    have hh := mul_le_mul hx hx (abs_nonneg _) hX
    simpa only [← sq,sq_abs] using hh
  have hy2 : δ^2 ≤ t.y^2 := by
    have hh := mul_le_mul hy hy hδ.le t.hy.le
    simpa only [pow_two] using hh
  have hc : 0 ≤ (1+2*X^2)/δ^2 := by positivity
  have he : ((1+2*X^2)/δ^2)*δ^2=1+2*X^2 := by
    field_simp [hδ.ne']
  calc
    _ ≤ 1+2*X^2 := by linarith only [hx2]
    _ = ((1+2*X^2)/δ^2)*δ^2 := he.symm
    _ ≤ ((1+2*X^2)/δ^2)*t.y^2 := mul_le_mul_of_nonneg_left hy2 hc
    _ ≤ _ := by
      unfold stripK
      nlinarith only [sq_nonneg t.y]

theorem denominator_coercive (t : Torus) (r : ℤ × ℤ) (X δ : ℝ)
    (hδ : 0 < δ) (hx : |t.x| ≤ X) (hy : δ ≤ t.y) :
    rowSquare r ≤ stripK X δ*denominator t r := by
  let m : ℝ := r.1
  let d : ℝ := r.2
  have hK := stripK_ge_two X δ
  have hY := stripK_y t X δ hδ hx hy
  have hd : d^2 ≤ 2*(m*t.x+d)^2+2*m^2*t.x^2 := by
    nlinarith only [sq_nonneg (m*t.x+d+m*t.x)]
  have h1 := mul_le_mul_of_nonneg_left hK (sq_nonneg (m*t.x+d))
  have h2 := mul_le_mul_of_nonneg_left hY (sq_nonneg m)
  change m^2+d^2 ≤ stripK X δ*((m*t.x+d)^2+(m*t.y)^2)
  nlinarith only [hd,h1,h2]

theorem denominator_pos (t : Torus) (r : ℤ × ℤ) (hr : r ≠ (0,0))
    (X δ : ℝ) (hδ : 0 < δ) (hx : |t.x| ≤ X) (hy : δ ≤ t.y) :
    0 < denominator t r := by
  have h := (rowSquare_pos r hr).trans_le (denominator_coercive t r X δ hδ hx hy)
  have hK : 0 < stripK X δ := lt_of_lt_of_le (by norm_num) (stripK_ge_two X δ)
  exact pos_of_mul_pos_right h hK.le

def latticeWeight (r : ℤ × ℤ) : ℝ := ((Real.sqrt (rowSquare r))⁻¹)^3

theorem height_comparison (t : Torus) (r : ℤ × ℤ) (hr : r ≠ (0,0))
    (X δ Y : ℝ) (hδ : 0 < δ) (hx : |t.x| ≤ X) (hy : δ ≤ t.y)
    (hY : t.y ≤ Y) :
    t.y/denominator t r ≤ (Y*stripK X δ)/rowSquare r := by
  have hq := rowSquare_pos r hr
  have hden := denominator_pos t r hr X δ hδ hx hy
  have hYY : 0 ≤ Y := t.hy.le.trans hY
  apply (div_le_div_iff₀ hden hq).mpr
  calc
    _ ≤ Y*rowSquare r := mul_le_mul_of_nonneg_right hY hq.le
    _ ≤ Y*(stripK X δ*denominator t r) :=
      mul_le_mul_of_nonneg_left (denominator_coercive t r X δ hδ hx hy) hYY
    _ = _ := by ring

theorem height_power_comparison (h C : ℝ) (r : ℤ × ℤ)
    (hr : r ≠ (0,0)) (hh : 0 ≤ h) (hC : 0 ≤ C)
    (hle : h ≤ C/rowSquare r) :
    (Real.sqrt h)^3 ≤ (Real.sqrt C)^3*latticeWeight r := by
  have hq := rowSquare_pos r hr
  have hs := Real.sqrt_le_sqrt hle
  rw [Real.sqrt_div hC] at hs
  have hp := pow_le_pow_left₀ (Real.sqrt_nonneg h) hs 3
  unfold latticeWeight
  calc
    _ ≤ (Real.sqrt C/Real.sqrt (rowSquare r))^3 := hp
    _ = _ := by rw [div_eq_mul_inv,mul_pow]

-- Standard arithmetic and group geometry interface: canonical primitive
-- lower rows modulo sign, including the identity (0,1). No convergence
-- or modularity of a Poincare sum is a field of this structure.
structure CosetGeometry (ι : Type*) where
  row : ι → ℤ × ℤ
  row_injective : Function.Injective row
  row_nonzero : ∀ i, row i ≠ (0,0)
  image : ι → Torus → Torus
  image_height : ∀ i t, (image i t).y=t.y/denominator t (row i)

-- Explicit generic summability and reindexing inputs.
structure ClassicalCosetRules (ι : Type*) : Prop where
  lattice_summable : Summable latticeWeight
  restrict_lattice : ∀ r : ι → ℤ × ℤ, Function.Injective r →
    Summable (fun i => latticeWeight (r i))
  permutation_sum : ∀ (e : ι ≃ ι) (f : ι → ℂ), Summable f →
    (∑' i, f (e i))=∑' i, f i

def cosetTerm {ι : Type*} (G : CosetGeometry ι) (σ : CompactIntegral)
    (j : ℤ) (t : Torus) (i : ι) : ℂ := rowTerm σ j (G.image i t)

def poincare {ι : Type*} (G : CosetGeometry ι) (σ : CompactIntegral)
    (j : ℤ) (t : Torus) : ℂ := ∑' i, cosetTerm G σ j t i

-- The integer lattice norm is at least one away from the zero pair.
theorem rowSquare_ge_one (r : ℤ × ℤ) (hr : r ≠ (0,0)) : 1 ≤ rowSquare r := by
  have h : 0 < r.1^2+r.2^2 := by
    have hh := rowSquare_pos r hr
    unfold rowSquare at hh
    exact_mod_cast hh
  have h1 : (1:ℤ) ≤ r.1^2+r.2^2 := by omega
  unfold rowSquare
  exact_mod_cast h1

theorem image_height_bound {ι : Type*} (G : CosetGeometry ι) (t : Torus)
    (i : ι) (X δ Y : ℝ) (hδ : 0 < δ) (hx : |t.x| ≤ X)
    (hy : δ ≤ t.y) (hY : t.y ≤ Y) :
    (G.image i t).y ≤ Y*stripK X δ := by
  have hC : 0 ≤ Y*stripK X δ :=
    mul_nonneg (t.hy.le.trans hY) (le_trans (by norm_num) (stripK_ge_two X δ))
  rw [G.image_height]
  exact (height_comparison t (G.row i) (G.row_nonzero i) X δ Y hδ hx hy hY).trans
    ((div_le_iff₀ (rowSquare_pos _ (G.row_nonzero i))).mpr (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (rowSquare_ge_one _ (G.row_nonzero i)) hC))

def compactMajor {ι : Type*} (G : CosetGeometry ι) (σ : CompactIntegral)
    (X δ Y : ℝ) (i : ι) : ℝ :=
  (seedConstant σ (Y*stripK X δ)*(Real.sqrt (Y*stripK X δ))^3)*latticeWeight (G.row i)

theorem coset_term_majorized {ι : Type*} (H : ExpRemainder) (G : CosetGeometry ι)
    (σ : CompactIntegral) (j : ℤ) (t : Torus) (i : ι)
    (X δ Y : ℝ) (hδ : 0 < δ) (hx : |t.x| ≤ X) (hy : δ ≤ t.y) (hY : t.y ≤ Y) :
    ‖cosetTerm G σ j t i‖ ≤ compactMajor G σ X δ Y i := by
  let C := Y*stripK X δ
  have hC : 0 ≤ C :=
    mul_nonneg (t.hy.le.trans hY) (le_trans (by norm_num) (stripK_ge_two X δ))
  have hH : (G.image i t).y ≤ C/rowSquare (G.row i) := by
    rw [G.image_height]
    exact height_comparison t _ (G.row_nonzero i) X δ Y hδ hx hy hY
  have hpow := height_power_comparison (G.image i t).y C (G.row i)
    (G.row_nonzero i) (G.image i t).hy.le hC hH
  unfold cosetTerm
  calc
    _ ≤ seedConstant σ C*(Real.sqrt (G.image i t).y)^3 :=
      rowTerm_bound H σ j (G.image i t) C (image_height_bound G t i X δ Y hδ hx hy hY)
    _ ≤ seedConstant σ C*((Real.sqrt C)^3*latticeWeight (G.row i)) :=
      mul_le_mul_of_nonneg_left hpow (seedConstant_nonneg σ C)
    _ = _ := by unfold compactMajor C; ring

theorem compact_major_summable {ι : Type*} (G : CosetGeometry ι)
    (L : ClassicalCosetRules ι) (σ : CompactIntegral) (X δ Y : ℝ) :
    Summable (compactMajor G σ X δ Y) :=
  (L.restrict_lattice G.row G.row_injective).mul_left _

-- One summable majorant for every point of the strip, not just one
-- pointwise convergent series. This supplies the classical M-test.
theorem uniform_absolute_majorant {ι : Type*} (H : ExpRemainder)
    (G : CosetGeometry ι) (L : ClassicalCosetRules ι) (σ : CompactIntegral)
    (j : ℤ) (X δ Y : ℝ) (hδ : 0 < δ) :
    ∃ b : ι → ℝ, Summable b ∧ ∀ t : Torus, |t.x| ≤ X → δ ≤ t.y → t.y ≤ Y →
      ∀ i, ‖cosetTerm G σ j t i‖ ≤ b i :=
  ⟨compactMajor G σ X δ Y,compact_major_summable G L σ X δ Y,
    fun t hx hy hY i => coset_term_majorized H G σ j t i X δ Y hδ hx hy hY⟩

theorem coset_abs_summable {ι : Type*} (H : ExpRemainder)
    (G : CosetGeometry ι) (L : ClassicalCosetRules ι) (σ : CompactIntegral)
    (j : ℤ) (t : Torus) : Summable (fun i => ‖cosetTerm G σ j t i‖) := by
  obtain ⟨b,hb,hmajor⟩ := uniform_absolute_majorant H G L σ j |t.x| t.y t.y t.hy
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hmajor t le_rfl le_rfl le_rfl) hb

theorem coset_summable {ι : Type*} (H : ExpRemainder)
    (G : CosetGeometry ι) (L : ClassicalCosetRules ι) (σ : CompactIntegral)
    (j : ℤ) (t : Torus) : Summable (cosetTerm G σ j t) :=
  Summable.of_norm_bounded _ (coset_abs_summable H G L σ j t) (fun _ => le_rfl)

-- Coset right multiplication supplies a permutation and an integral
-- translation of each representative. Encode the classical phase fact
-- as the explicit equality of the unit spin phases, not an equality
-- of completed sums. The height and phase equalities imply equality
-- of the actual seed summands.
theorem term_reindex {ι : Type*} (G : CosetGeometry ι) (σ : CompactIntegral)
    (j : ℤ) (t t' : Torus) (e : ι ≃ ι)
    (hh : ∀ i, (G.image i t').y=(G.image (e i) t).y)
    (hp : ∀ i, rowPhase (G.image i t') j=rowPhase (G.image (e i) t) j) :
    ∀ i, cosetTerm G σ j t' i=cosetTerm G σ j t (e i) := by
  intro i
  unfold cosetTerm rowTerm
  rw [hh i,hp i]

theorem poincare_invariant {ι : Type*} (H : ExpRemainder)
    (G : CosetGeometry ι) (L : ClassicalCosetRules ι) (σ : CompactIntegral)
    (j : ℤ) (t t' : Torus) (e : ι ≃ ι)
    (hh : ∀ i, (G.image i t').y=(G.image (e i) t).y)
    (hp : ∀ i, rowPhase (G.image i t') j=rowPhase (G.image (e i) t) j) :
    poincare G σ j t'=poincare G σ j t := by
  unfold poincare
  calc
    _ = ∑' i, cosetTerm G σ j t (e i) :=
      tsum_congr (term_reindex G σ j t t' e hh hp)
    _ = _ := L.permutation_sum e _ (coset_summable H G L σ j t)

theorem balanced_poincare_original {ι : Type*} (G : CosetGeometry ι)
    (σ : CompactIntegral) (hb : Balanced σ) (j : ℤ) (t : Torus) :
    poincare G σ j t =
      ∑' i, ((Real.sqrt (G.image i t).y*σ.eval (expReading (G.image i t).y) : ℝ) : ℂ)*
        rowPhase (G.image i t) j := by
  unfold poincare cosetTerm
  exact tsum_congr (fun i => rowTerm_unsubtracted σ hb j (G.image i t))


end
end Wariorge.BalancedPoincare

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open Wariorge.CellMeasure Wariorge.CellResponse Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.BalancedPoincare Wariorge.SpinfulSpectralTests

theorem tp10_quantile_poincare_convergence {ι : Type*}
    (H : ExpRemainder) (G : CosetGeometry ι) (L : ClassicalCosetRules ι)
    (P : HalfLineDensity) (hr : ReciprocalLocal P) (n : ℕ) (j : ℤ) :
    ∃ σ : CompactIntegral, Balanced σ ∧
      (∀ f : ℝ → ℝ, σ.eval f = signedIntegral (cellSigned (quantileCell P hr n)) f) ∧
      (∀ t : Torus, Summable (fun i => ‖cosetTerm G σ j t i‖)) ∧
      (∀ t : Torus, Summable (cosetTerm G σ j t)) := by
  obtain ⟨σ,hb,he⟩ := tp10_quantile_compact_restoration_input P hr n
  exact ⟨σ,hb,he,fun t => coset_abs_summable H G L σ j t,
    fun t => coset_summable H G L σ j t⟩

end
end WP14.Terminal

namespace Wariorge.BalancedPoincare
noncomputable section

theorem tp10_exp_remainder_proved : ExpRemainder := by
  intro r
  by_cases hr : 0 ≤ r
  · have he : 1 ≤ Real.exp r := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hr
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-r)) (Real.exp_pos r).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    rw [abs_of_nonneg (sub_nonneg.mpr he), abs_of_nonneg hr]
    linarith
  · have hn : r ≤ 0 := le_of_not_ge hr
    have he : Real.exp r ≤ 1 := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hn
    have h := Real.add_one_le_exp r
    have h1 : 1 ≤ Real.exp (-r) := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (neg_nonneg.mpr hn)
    rw [abs_of_nonpos (sub_nonpos.mpr he), abs_of_nonpos hn]
    calc
      _ ≤ -r := by linarith
      _ ≤ (-r)*Real.exp (-r) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (neg_nonneg.mpr hn)

end
end Wariorge.BalancedPoincare

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open Wariorge.CellMeasure Wariorge.CellResponse Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.BalancedPoincare Wariorge.SpinfulSpectralTests

theorem tp10_quantile_poincare_convergence_exp {ι : Type*}
    (G : CosetGeometry ι) (L : ClassicalCosetRules ι)
    (P : HalfLineDensity) (hr : ReciprocalLocal P) (n : ℕ) (j : ℤ) :
    ∃ σ : CompactIntegral, Balanced σ ∧
      (∀ f : ℝ → ℝ, σ.eval f = signedIntegral (cellSigned (quantileCell P hr n)) f) ∧
      (∀ t : Torus, Summable (fun i => ‖cosetTerm G σ j t i‖)) ∧
      (∀ t : Torus, Summable (cosetTerm G σ j t)) :=
  tp10_quantile_poincare_convergence tp10_exp_remainder_proved G L P hr n j

end
end WP14.Terminal

namespace Wariorge.BalancedPoincare
noncomputable section

def tp10_axisMajor (n : ℤ) : ℝ := (1 + |(n : ℝ)|) ^ (-(3/2 : ℝ))

theorem tp10_axisMajor_summable : Summable tp10_axisMajor := by
  have h := (Real.summable_one_div_nat_add_rpow 1 (3/2)).2 (by norm_num)
  have hn (n : ℕ) : tp10_axisMajor (n : ℤ) = 1 / |(n : ℝ)+1| ^ (3/2 : ℝ) := by
    unfold tp10_axisMajor
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)+1), Real.rpow_neg (by positivity : 0 ≤ 1+(n : ℝ)), one_div, add_comm]
  apply Summable.of_nat_of_neg
  · exact h.congr (fun n => (hn n).symm)
  · apply h.congr
    intro n
    rw [← hn n]
    simp [tp10_axisMajor]

set_option maxHeartbeats 2000000 in
theorem tp10_product_major_summable :
    Summable (fun r : ℤ × ℤ => tp10_axisMajor r.1 * tp10_axisMajor r.2) := by
  have hn (n : ℤ) : 0 ≤ tp10_axisMajor n := by unfold tp10_axisMajor; positivity
  apply (summable_prod_of_nonneg (f := fun r : ℤ × ℤ => tp10_axisMajor r.1 * tp10_axisMajor r.2) (fun r => mul_nonneg (hn r.1) (hn r.2))).2
  refine ⟨fun x => tp10_axisMajor_summable.mul_left (tp10_axisMajor x), ?_⟩
  simp_rw [tsum_mul_left]
  exact tp10_axisMajor_summable.mul_right _

theorem tp10_lattice_major_bound (r : ℤ × ℤ) :
    latticeWeight r ≤ 8 * (tp10_axisMajor r.1 * tp10_axisMajor r.2) := by
  by_cases hr : r = (0,0)
  · subst r
    simp [latticeWeight, rowSquare, tp10_axisMajor]
  have hq := rowSquare_ge_one r hr
  have hq0 : 0 ≤ rowSquare r := by linarith
  have hs := Real.sq_sqrt hq0
  have hs1 : 1 ≤ Real.sqrt (rowSquare r) := by
    simpa using Real.sqrt_le_sqrt hq
  have h1 : |(r.1 : ℝ)| ≤ Real.sqrt (rowSquare r) := by
    have ha := sq_abs (r.1 : ℝ)
    have hb : (r.1 : ℝ)^2 ≤ rowSquare r := by unfold rowSquare; linarith [sq_nonneg (r.2 : ℝ)]
    nlinarith [abs_nonneg (r.1 : ℝ), Real.sqrt_nonneg (rowSquare r)]
  have h2 : |(r.2 : ℝ)| ≤ Real.sqrt (rowSquare r) := by
    have ha := sq_abs (r.2 : ℝ)
    have hb : (r.2 : ℝ)^2 ≤ rowSquare r := by unfold rowSquare; linarith [sq_nonneg (r.1 : ℝ)]
    nlinarith [abs_nonneg (r.2 : ℝ), Real.sqrt_nonneg (rowSquare r)]
  have hm : (1+|(r.1 : ℝ)|)*(1+|(r.2 : ℝ)|) ≤ 4*rowSquare r := by
    calc
      _ ≤ (2*Real.sqrt (rowSquare r))*(2*Real.sqrt (rowSquare r)) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ = _ := by nlinarith
  have hh := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (1+|(r.1 : ℝ)|)*(1+|(r.2 : ℝ)|)) hm (by norm_num : -(3/2 : ℝ) ≤ 0)
  rw [Real.mul_rpow (by norm_num : 0 ≤ (4:ℝ)) hq0,
    Real.mul_rpow (by positivity : 0 ≤ 1+|(r.1 : ℝ)|) (by positivity : 0 ≤ 1+|(r.2 : ℝ)|)] at hh
  have hfour : (4:ℝ) ^ (-(3/2 : ℝ)) = 1/8 := by
    rw [Real.rpow_neg (by norm_num : 0 ≤ (4:ℝ)), Real.rpow_div_two_eq_sqrt 3 (by norm_num : 0 ≤ (4:ℝ))]
    have hs4 : Real.sqrt (4:ℝ) = 2 := by
      have h := Real.sq_sqrt (by norm_num : 0 ≤ (4:ℝ))
      nlinarith [Real.sqrt_nonneg (4:ℝ)]
    rw [hs4]
    norm_num [show (3:ℝ) = (3:ℕ) by norm_num, Real.rpow_natCast]
  rw [hfour] at hh
  unfold tp10_axisMajor
  have he : latticeWeight r = rowSquare r ^ (-(3/2 : ℝ)) := by
    unfold latticeWeight
    rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq0,
      ← Real.rpow_neg hq0]
    congr 1
    norm_num
  change latticeWeight r ≤ _
  rw [he]
  linarith

theorem tp10_lattice_summable : Summable latticeWeight := by
  exact Summable.of_nonneg_of_le (fun r => by unfold latticeWeight; positivity)
    tp10_lattice_major_bound (tp10_product_major_summable.mul_left 8)

end
end Wariorge.BalancedPoincare

namespace Wariorge.BalancedPoincare
noncomputable section

theorem tp10_classical_coset_rules (ι : Type*) : ClassicalCosetRules ι := by
  refine ⟨tp10_lattice_summable, ?_, ?_⟩
  · intro r hr
    exact tp10_lattice_summable.comp_injective hr
  · intro e f hf
    exact e.tsum_eq f

end
end Wariorge.BalancedPoincare

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open Wariorge.CellMeasure Wariorge.CellResponse Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.BalancedPoincare Wariorge.SpinfulSpectralTests

theorem tp10_quantile_poincare_convergence_coset {ι : Type*}
    (G : CosetGeometry ι)
    (P : HalfLineDensity) (hr : ReciprocalLocal P) (n : ℕ) (j : ℤ) :
    ∃ σ : CompactIntegral, Balanced σ ∧
      (∀ f : ℝ → ℝ, σ.eval f = signedIntegral (cellSigned (quantileCell P hr n)) f) ∧
      (∀ t : Torus, Summable (fun i => ‖cosetTerm G σ j t i‖)) ∧
      (∀ t : Torus, Summable (cosetTerm G σ j t)) :=
  tp10_quantile_poincare_convergence_exp G (tp10_classical_coset_rules ι) P hr n j

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open Wariorge.CellMeasure Wariorge.CellResponse Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.BalancedPoincare Wariorge.SpinfulSpectralTests

def tp10_physical_energy (j : ℤ) (u : ℝ) : ℝ := |(j : ℝ)| + u^2

theorem tp10_physical_energy_cont (j : ℤ) : Continuous (tp10_physical_energy j) := by
  unfold tp10_physical_energy
  fun_prop

def tp10_energy_atom (P : HalfLineDensity) (hr : ReciprocalLocal P) (n : ℕ) (j : ℤ) :
    Measure ℝ := Measure.map (tp10_physical_energy j) (Measure.dirac (barycenter P hr n))

def tp10_energy_removed (P : HalfLineDensity) (hr : ReciprocalLocal P) (n : ℕ) (j : ℤ) :
    Measure ℝ := Measure.map (tp10_physical_energy j) (quantileCell P hr n).measure

theorem tp10_energy_defect_pairing (P : HalfLineDensity) (hr : ReciprocalLocal P)
    (n : ℕ) (j : ℤ) (f : ℝ → ℝ) (hf : Continuous f) :
    signedEval (tp10_energy_atom P hr n j) (tp10_energy_removed P hr n j) f =
      signedIntegral (cellSigned (quantileCell P hr n)) (fun u => f (tp10_physical_energy j u)) := by
  obtain ⟨hm, hz, hi, he⟩ := tp10_quantile_balanced_pair P hr n
  unfold signedEval tp10_energy_atom tp10_energy_removed
  rw [integral_map (tp10_physical_energy_cont j).measurable.aemeasurable hf.aestronglyMeasurable,
      integral_map (tp10_physical_energy_cont j).measurable.aemeasurable hf.aestronglyMeasurable]
  exact (he _).symm

theorem tp10_energy_defect_balanced (P : HalfLineDensity) (hr : ReciprocalLocal P)
    (n : ℕ) (j : ℤ) :
    (tp10_energy_atom P hr n j).real univ = (tp10_energy_removed P hr n j).real univ := by
  obtain ⟨hm, hz, hi, he⟩ := tp10_quantile_balanced_pair P hr n
  unfold tp10_energy_atom tp10_energy_removed Measure.real
  rw [Measure.map_apply (tp10_physical_energy_cont j).measurable MeasurableSet.univ,
      Measure.map_apply (tp10_physical_energy_cont j).measurable MeasurableSet.univ]
  simpa only [preimage_univ, Measure.real] using hm

theorem tp10_energy_defect_thermal (P : HalfLineDensity) (hr : ReciprocalLocal P)
    (n : ℕ) (j : ℤ) (y : ℝ) :
    signedEval (tp10_energy_atom P hr n j) (tp10_energy_removed P hr n j) (expReading y) =
      signedIntegral (cellSigned (quantileCell P hr n))
        (fun u => Real.exp (-2*Real.pi*y*(|(j : ℝ)|+u^2))) :=
  tp10_energy_defect_pairing P hr n j (expReading y) (exp_reading_cont y)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open Wariorge.CellMeasure Wariorge.CellResponse Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.BalancedPoincare Wariorge.SpinfulSpectralTests

theorem tp10_energy_map_support (p : Measure ℝ) (j : ℤ) (Z : ℝ)
    (hZ : 0 ≤ Z) (hp : ∀ᵐ u ∂p, |u| ≤ Z) :
    ∀ᵐ E ∂Measure.map (tp10_physical_energy j) p, |E| ≤ |(j : ℝ)| + Z^2 := by
  apply (ae_map_iff (tp10_physical_energy_cont j).measurable.aemeasurable
    (measurableSet_le measurable_id.abs measurable_const)).2
  filter_upwards [hp] with u hu
  change |tp10_physical_energy j u| ≤ |(j : ℝ)| + Z^2
  unfold tp10_physical_energy
  rw [abs_of_nonneg (by positivity : 0 ≤ |(j : ℝ)| + u^2)]
  have h := abs_le.mp hu
  have hsum : 0 ≤ Z + u := by linarith [h.1]
  nlinarith [mul_nonneg (sub_nonneg.mpr h.2) hsum]

theorem tp10_energy_compact_convergence {ι : Type*} (G : CosetGeometry ι)
    (P : HalfLineDensity) (hr : ReciprocalLocal P) (n : ℕ) (j : ℤ) :
    ∃ σ : CompactIntegral, Balanced σ ∧
      (∀ f : ℝ → ℝ, Continuous f →
        σ.eval f = signedIntegral (cellSigned (quantileCell P hr n))
          (fun u => f (tp10_physical_energy j u))) ∧
      (∀ t : Torus, Summable (fun i => ‖cosetTerm G σ j t i‖)) ∧
      (∀ t : Torus, Summable (cosetTerm G σ j t)) := by
  obtain ⟨hm, ⟨Z,hZ,hp,hq⟩, hi, he⟩ := tp10_quantile_balanced_pair P hr n
  let p := tp10_energy_atom P hr n j
  let q := tp10_energy_removed P hr n j
  haveI : IsFiniteMeasure p := by dsimp [p, tp10_energy_atom]; infer_instance
  haveI : IsFiniteMeasure q := by dsimp [q, tp10_energy_removed]; infer_instance
  let B := |(j : ℝ)| + Z^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hp' : ∀ᵐ E ∂p, |E| ≤ B := tp10_energy_map_support _ j Z hZ hp
  have hq' : ∀ᵐ E ∂q, |E| ≤ B := tp10_energy_map_support _ j Z hZ hq
  have hi' : ∀ f : ℝ → ℝ, Continuous f → Integrable f p ∧ Integrable f q := by
    intro f hf
    have hh := hi (fun u => f (tp10_physical_energy j u)) (hf.comp (tp10_physical_energy_cont j))
    constructor
    · exact (integrable_map_measure hf.aestronglyMeasurable
        (tp10_physical_energy_cont j).measurable.aemeasurable).2 hh.1
    · exact (integrable_map_measure hf.aestronglyMeasurable
        (tp10_physical_energy_cont j).measurable.aemeasurable).2 hh.2
  let σ := fromMeasures p q B hB hp' hq' hi'
  have hb : Balanced σ := equal_mass_balanced p q B hB hp' hq' hi'
    (tp10_energy_defect_balanced P hr n j)
  refine ⟨σ,hb,?_,?_,?_⟩
  · intro f hf
    exact tp10_energy_defect_pairing P hr n j f hf
  · intro t
    exact coset_abs_summable tp10_exp_remainder_proved G (tp10_classical_coset_rules ι) σ j t
  · intro t
    exact coset_summable tp10_exp_remainder_proved G (tp10_classical_coset_rules ι) σ j t

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

-- Proposition 2.1: fixed point, sharp perturbation bound, discrete atoms.
-- The fixed point principle is granted only on the certified domain.
theorem proposition_2_1_fixedpoint
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (schauder : let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) → ∃ f, T f = f) :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
    ∃ (T : region μ → region μ) (f : region μ),
      (∀ v : region μ, (fun z => (T v).val z) =ᵐ[μ] responseFunction μ D K v) ∧
      T f = f ∧
      (∀ j, ∀ᵐ u ∂μh, P.p0 j u - (A.p f j).p u +
        P.W j u * responseFunction μ D K f (j,u) = 0) ∧
      (∀ j, ∀ᵐ u ∂μh, |(A.p f j).p u - P.p0 j u| ≤
        (K.C/8)*(∑' i, budget A i)*P.W j u) ∧
      (∀ z : ℤ × ℕ, 0 < barycenter (A.p f z.1) (A.local_rec f z.1) z.2) ∧
      Function.Injective (fun z : ℤ × ℕ =>
        (z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)) ∧
      (∀ R : ℝ, {z : ℤ × ℕ | rowEnergy (A.p f z.1) (A.local_rec f z.1)
        (z.1 : ℝ) z.2 ≤ R}.Finite) := by
  dsimp only
  let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
  let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
  let D := normalizedInputs μ ha P
  let A := band D
  obtain ⟨T,f,hT,hf,hcancel⟩ := tp10_common_fixedpoint P
    (fun j => |(j : ℝ)|) 1 hw hs K hb schauder
  refine ⟨T,f,hT,hf,hcancel,?_,?_,?_,?_⟩
  · intro j
    filter_upwards [hcancel j, P.positive j,
      exact_budget D K j] with u hc hp he
    have hh := (Wariorge.ResponseContinuityAssembly.signed_sum_abs_bound _ (he f).1).trans (he f).2
    have hr : (A.p f j).p u - P.p0 j u =
      P.W j u * responseFunction μ D K f (j,u) := by linarith
    rw [hr, abs_mul, abs_of_nonneg hp.1.le, mul_comm (P.W j u)]
    exact mul_le_mul_of_nonneg_right hh hp.1.le
  · exact tp10_atom_positive _ f
  · exact tp10_atom_injective _ f
  · exact tp09_integer_spin_bounded_atoms _ f

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

-- Proposition 2.1: fixed point, sharp perturbation bound, discrete atoms.
-- The fixed point principle is granted only on the certified domain.
set_option maxHeartbeats 4000000 in
theorem proposition_2_1_thermal
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hq : ∀ b : ℝ, 0 < b → ∀ j : ℤ, IntegrableOn
      (fun u => (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2))) (Ici 0) volume)
    (ht : ∀ b : ℝ, 0 < b → Summable (fun j : ℤ =>
      ∫ u in Ioi (0 : ℝ), (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2)) ∂volume))
    (schauder : let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) → ∃ f, T f = f) :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
    ∃ (T : region μ → region μ) (f : region μ),
      (∀ v : region μ, (fun z => (T v).val z) =ᵐ[μ] responseFunction μ D K v) ∧
      T f = f ∧
      (∀ j, ∀ᵐ u ∂μh, P.p0 j u - (A.p f j).p u +
        P.W j u * responseFunction μ D K f (j,u) = 0) ∧
      (∀ j, ∀ᵐ u ∂μh, |(A.p f j).p u - P.p0 j u| ≤
        (K.C/8)*(∑' i, budget A i)*P.W j u) ∧
      (∀ z : ℤ × ℕ, 0 < barycenter (A.p f z.1) (A.local_rec f z.1) z.2) ∧
      Function.Injective (fun z : ℤ × ℕ =>
        (z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)) ∧
      (∀ R : ℝ, {z : ℤ × ℕ | rowEnergy (A.p f z.1) (A.local_rec f z.1)
        (z.1 : ℝ) z.2 ≤ R}.Finite) ∧
      (∀ b : ℝ, 0 < b → Summable (fun z : ℤ × ℕ =>
        atomWeight A f (fun j => (j : ℝ)) b z.1 z.2)) := by
  dsimp only
  let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
  let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
  let D := normalizedInputs μ ha P
  let A := band D
  obtain ⟨T,f,hT,hf,hc,hbound,hpos,hinj,hfin⟩ :=
    proposition_2_1_fixedpoint P K hw hs hb schauder
  refine ⟨T,f,hT,hf,hc,hbound,hpos,hinj,hfin,?_⟩
  intro b hbp
  have hhalf : 0 < b/2 := by linarith
  have hq' : ∀ j, IntegrableOn (fun u => A.q j u *
      Real.exp (-(b/2)*(|((j : ℤ) : ℝ)|+u^2))) (Ici 0) volume :=
    hq (b/2) hhalf
  have ht' : Summable (thermalEnvelope A (fun j : ℤ => (j : ℝ)) (b/2)) :=
    ht (b/2) hhalf
  exact (atoms_global_thermal A f (fun j : ℤ => (j : ℝ)) b hbp.le hq' ht').1

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03
set_option maxHeartbeats 4000000 in
theorem proposition_2_1_signed
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hq : ∀ b : ℝ, 0 < b → ∀ j : ℤ, IntegrableOn
      (fun u => (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2))) (Ici 0) volume)
    (ht : ∀ b : ℝ, 0 < b → Summable (fun j : ℤ =>
      ∫ u in Ioi (0 : ℝ), (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2)) ∂volume))
    (seed : ℤ → Measure ℝ)
    (schauder : let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) → ∃ f, T f = f) :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
    ∃ (T : region μ → region μ) (f : region μ),
      (∀ v : region μ, (fun z => (T v).val z) =ᵐ[μ] responseFunction μ D K v) ∧
      T f = f ∧
      (∀ j, ∀ᵐ u ∂μh, P.p0 j u - (A.p f j).p u +
        P.W j u * responseFunction μ D K f (j,u) = 0) ∧
      (∀ j, ∀ᵐ u ∂μh, |(A.p f j).p u - P.p0 j u| ≤
        (K.C/8)*(∑' i, budget A i)*P.W j u) ∧
      (∀ z : ℤ × ℕ, 0 < barycenter (A.p f z.1) (A.local_rec f z.1) z.2) ∧
      Function.Injective (fun z : ℤ × ℕ =>
        (z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)) ∧
      (∀ R : ℝ, {z : ℤ × ℕ | rowEnergy (A.p f z.1) (A.local_rec f z.1)
        (z.1 : ℝ) z.2 ≤ R}.Finite) ∧
      (∀ b : ℝ, 0 < b → Summable (fun z : ℤ × ℕ =>
        atomWeight A f (fun j => (j : ℝ)) b z.1 z.2)) ∧
      (∀ (b : ℝ), 0 < b → ∀ (k : ℤ → ℝ → ℝ),
        (∀ j, Measurable (k j)) →
        (∀ j u, 0 ≤ u → |k j u| ≤ Real.exp (-b*(|(j : ℝ)|+u^2))) →
        Summable (fun j => ∫ u, k j u ∂seed j) →
        let F : ℤ → ℝ := fun j => ∫ u, k j u ∂seed j
        let B : ℤ → ℝ := fun j => ∫ u, P.p0 j u * k j u ∂μh
        let a : ℤ × ℕ → ℝ := fun z => k z.1 (barycenter (A.p f z.1) (A.local_rec f z.1) z.2)
        let d : ℤ × ℕ → ℝ := fun z => ∫ u, k z.1 u ∂(quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure
        let C : ℤ × (ℤ × ℕ) → ℝ := fun z => ∫ u, P.W z.1 u * k z.1 u *
          term A (positiveWrapper K) f z.1 u z.2 ∂μh
        (tsum (fun j => F j + tsum (fun n : ℕ => a (j,n)))) =
          tsum (fun j => F j + B j) + tsum (tp10_balanced_contribution a d C)) := by
  dsimp only
  let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
  let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
  let D := normalizedInputs μ ha P
  let A := band D
  obtain ⟨T,f,hT,hf,hc,hbound,hpos,hinj,hfin,hthermal⟩ :=
    proposition_2_1_thermal P K hw hs hb hq ht schauder
  refine ⟨T,f,hT,hf,hc,hbound,hpos,hinj,hfin,hthermal,?_⟩
  intro b hbp k hk hkdom hseed
  have hhalf : 0 < b/2 := by linarith
  have ht' : Summable (thermalEnvelope A (fun j : ℤ => (j : ℝ)) b) := ht b hbp
  have hth : Summable (thermalEnvelope A (fun j : ℤ => (j : ℝ)) (b/2)) := ht (b/2) hhalf
  have hb' : (K.C/8)*(∑' i, budget A i) ≤ 1 := hb
  exact tp10_dominated_global_spectral_expansion μ ha P K T hT f hf seed
    (fun j : ℤ => (j : ℝ)) b hbp.le (hq b hbp) ht' (hq (b/2) hhalf) hth k hk hkdom hseed hb'

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03
set_option maxHeartbeats 4000000 in
theorem proposition_2_1_modular_components
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hq : ∀ b : ℝ, 0 < b → ∀ j : ℤ, IntegrableOn
      (fun u => (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2))) (Ici 0) volume)
    (ht : ∀ b : ℝ, 0 < b → Summable (fun j : ℤ =>
      ∫ u in Ioi (0 : ℝ), (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2)) ∂volume))
    (seed : ℤ → Measure ℝ)
    (schauder : let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) → ∃ f, T f = f)

    {U G : Type*} (act : G → U → U)
    (b : U → ℝ) (k : Bool → U → ℤ → ℝ → ℝ)
    (hbp : ∀ t, 0 < b t)
    (hk : ∀ e t j, Measurable (k e t j))
    (hd : ∀ e t j u, 0 ≤ u → |k e t j u| ≤ Real.exp (-b t*(|(j : ℝ)|+u^2)))
    (hseed : ∀ e t, Summable (fun j => ∫ u, k e t j u ∂seed j))
    (hbackground : ∀ e g t,
      tsum (fun j => (∫ u, k e (act g t) j u ∂seed j) + (∫ u, P.p0 j u * k e (act g t) j u ∂μh)) =
      tsum (fun j => (∫ u, k e t j u ∂seed j) + (∫ u, P.p0 j u * k e t j u ∂μh)))
    (hrestore :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
      ∀ (f : region μ) e g t,
        let Q := fun t => tsum (tp10_balanced_contribution
          (fun z : ℤ × ℕ => k e t z.1 (barycenter (A.p f z.1) (A.local_rec f z.1) z.2))
          (fun z : ℤ × ℕ => ∫ u, k e t z.1 u ∂(quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure)
          (fun z : ℤ × (ℤ × ℕ) => ∫ u, P.W z.1 u * k e t z.1 u *
            term A (positiveWrapper K) f z.1 u z.2 ∂μh))
        Q (act g t) = Q t) :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
    ∃ (T : region μ → region μ) (f : region μ),
      (∀ v : region μ, (fun z => (T v).val z) =ᵐ[μ] responseFunction μ D K v) ∧
      T f = f ∧
      (∀ j, ∀ᵐ u ∂μh, P.p0 j u - (A.p f j).p u +
        P.W j u * responseFunction μ D K f (j,u) = 0) ∧
      (∀ j, ∀ᵐ u ∂μh, |(A.p f j).p u - P.p0 j u| ≤
        (K.C/8)*(∑' i, budget A i)*P.W j u) ∧
      (∀ z : ℤ × ℕ, 0 < barycenter (A.p f z.1) (A.local_rec f z.1) z.2) ∧
      Function.Injective (fun z : ℤ × ℕ =>
        (z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)) ∧
      (∀ R : ℝ, {z : ℤ × ℕ | rowEnergy (A.p f z.1) (A.local_rec f z.1)
        (z.1 : ℝ) z.2 ≤ R}.Finite) ∧
      (∀ b : ℝ, 0 < b → Summable (fun z : ℤ × ℕ =>
        atomWeight A f (fun j => (j : ℝ)) b z.1 z.2)) ∧
      (∀ e g t,
        tsum (fun j => (∫ u, k e (act g t) j u ∂seed j) +
          tsum (fun n : ℕ => k e (act g t) j (barycenter (A.p f j) (A.local_rec f j) n))) =
        tsum (fun j => (∫ u, k e t j u ∂seed j) +
          tsum (fun n : ℕ => k e t j (barycenter (A.p f j) (A.local_rec f j) n)))) := by
  dsimp only
  obtain ⟨T,f,hT,hf,hc,hbound,hpos,hinj,hfin,hthermal,hexp⟩ :=
    proposition_2_1_signed P K hw hs hb hq ht seed schauder
  refine ⟨T,f,hT,hf,hc,hbound,hpos,hinj,hfin,hthermal,?_⟩
  intro e g t
  rw [hexp (b (act g t)) (hbp _) (k e (act g t)) (hk _ _) (hd _ _) (hseed _ _),
      hexp (b t) (hbp _) (k e t) (hk _ _) (hd _ _) (hseed _ _)]
  rw [hbackground e g t]
  have hr := hrestore f e g t
  dsimp only at hr
  rw [hr]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03
set_option maxHeartbeats 4000000 in
theorem proposition_2_1_complex_components
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hq : ∀ b : ℝ, 0 < b → ∀ j : ℤ, IntegrableOn
      (fun u => (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2))) (Ici 0) volume)
    (ht : ∀ b : ℝ, 0 < b → Summable (fun j : ℤ =>
      ∫ u in Ioi (0 : ℝ), (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2)) ∂volume))
    (seed : ℤ → Measure ℝ)
    (schauder : let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) → ∃ f, T f = f)

    {U G : Type*} (act : G → U → U)
    (b : U → ℝ) (k : Bool → U → ℤ → ℝ → ℝ)
    (hbp : ∀ t, 0 < b t)
    (hk : ∀ e t j, Measurable (k e t j))
    (hd : ∀ e t j u, 0 ≤ u → |k e t j u| ≤ Real.exp (-b t*(|(j : ℝ)|+u^2)))
    (hseed : ∀ e t, Summable (fun j => ∫ u, k e t j u ∂seed j))
    (hbackground : ∀ e g t,
      tsum (fun j => (∫ u, k e (act g t) j u ∂seed j) + (∫ u, P.p0 j u * k e (act g t) j u ∂μh)) =
      tsum (fun j => (∫ u, k e t j u ∂seed j) + (∫ u, P.p0 j u * k e t j u ∂μh)))
    (hrestore :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
      ∀ (f : region μ) e g t,
        let Q := fun t => tsum (tp10_balanced_contribution
          (fun z : ℤ × ℕ => k e t z.1 (barycenter (A.p f z.1) (A.local_rec f z.1) z.2))
          (fun z : ℤ × ℕ => ∫ u, k e t z.1 u ∂(quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure)
          (fun z : ℤ × (ℤ × ℕ) => ∫ u, P.W z.1 u * k e t z.1 u *
            term A (positiveWrapper K) f z.1 u z.2 ∂μh))
        Q (act g t) = Q t) :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
    ∃ (T : region μ → region μ) (f : region μ),
      (∀ v : region μ, (fun z => (T v).val z) =ᵐ[μ] responseFunction μ D K v) ∧
      T f = f ∧
      (∀ j, ∀ᵐ u ∂μh, P.p0 j u - (A.p f j).p u +
        P.W j u * responseFunction μ D K f (j,u) = 0) ∧
      (∀ j, ∀ᵐ u ∂μh, |(A.p f j).p u - P.p0 j u| ≤
        (K.C/8)*(∑' i, budget A i)*P.W j u) ∧
      (∀ z : ℤ × ℕ, 0 < barycenter (A.p f z.1) (A.local_rec f z.1) z.2) ∧
      Function.Injective (fun z : ℤ × ℕ =>
        (z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)) ∧
      (∀ R : ℝ, {z : ℤ × ℕ | rowEnergy (A.p f z.1) (A.local_rec f z.1)
        (z.1 : ℝ) z.2 ≤ R}.Finite) ∧
      (∀ b : ℝ, 0 < b → Summable (fun z : ℤ × ℕ =>
        atomWeight A f (fun j => (j : ℝ)) b z.1 z.2)) ∧
      (∀ g t,
        let Z := fun t => Complex.mk
          (tsum (fun j => (∫ u, k false t j u ∂seed j) +
            tsum (fun n : ℕ => k false t j (barycenter (A.p f j) (A.local_rec f j) n))))
          (tsum (fun j => (∫ u, k true t j u ∂seed j) +
            tsum (fun n : ℕ => k true t j (barycenter (A.p f j) (A.local_rec f j) n))))
        Z (act g t) = Z t) := by
  dsimp only
  obtain ⟨T,f,hT,hf,hc,hbound,hpos,hinj,hfin,hthermal,hinv⟩ :=
    proposition_2_1_modular_components P K hw hs hb hq ht seed schauder
      act b k hbp hk hd hseed hbackground hrestore
  refine ⟨T,f,hT,hf,hc,hbound,hpos,hinj,hfin,hthermal,?_⟩
  intro g t
  exact congrArg₂ Complex.mk (hinv false g t) (hinv true g t)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03
def tp12_partition_probe (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) (j : ℤ) (u : ℝ) : ℝ :=
  Real.exp (-(2 * Real.pi * t.val.2) * (|(j : ℝ)| + u^2)) *
    (if e then Real.sin (2 * Real.pi * (j : ℝ) * t.val.1)
     else Real.cos (2 * Real.pi * (j : ℝ) * t.val.1))

theorem tp12_partition_probe_measurable (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) (j : ℤ) :
    Measurable (tp12_partition_probe e t j) := by
  unfold tp12_partition_probe
  fun_prop

theorem tp12_partition_probe_bound (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) (j : ℤ) (u : ℝ) :
    |tp12_partition_probe e t j u| ≤ Real.exp (-(2 * Real.pi * t.val.2) * (|(j : ℝ)| + u^2)) := by
  unfold tp12_partition_probe
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hh : |(if e then Real.sin (2 * Real.pi * (j : ℝ) * t.val.1)
     else Real.cos (2 * Real.pi * (j : ℝ) * t.val.1))| ≤ 1 := by
    cases e <;> simp [Real.abs_sin_le_one, Real.abs_cos_le_one]
  nlinarith [Real.exp_pos (-(2 * Real.pi * t.val.2) * (|(j : ℝ)| + u^2))]

set_option maxHeartbeats 4000000 in
theorem proposition_2_1_physical_partition
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hq : ∀ b : ℝ, 0 < b → ∀ j : ℤ, IntegrableOn
      (fun u => (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2))) (Ici 0) volume)
    (ht : ∀ b : ℝ, 0 < b → Summable (fun j : ℤ =>
      ∫ u in Ioi (0 : ℝ), (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2)) ∂volume))
    (seed : ℤ → Measure ℝ)
    (schauder : let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) → ∃ f, T f = f)

    {G : Type*} (act : G → {t : ℝ × ℝ // 0 < t.2} → {t : ℝ × ℝ // 0 < t.2})
    (hseed : ∀ e t, Summable (fun j => ∫ u, tp12_partition_probe e t j u ∂seed j))
    (hbackground : ∀ e g t,
      tsum (fun j => (∫ u, tp12_partition_probe e (act g t) j u ∂seed j) + (∫ u, P.p0 j u * tp12_partition_probe e (act g t) j u ∂μh)) =
      tsum (fun j => (∫ u, tp12_partition_probe e t j u ∂seed j) + (∫ u, P.p0 j u * tp12_partition_probe e t j u ∂μh)))
    (hrestore :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
      ∀ (f : region μ) e g t,
        let Q := fun t => tsum (tp10_balanced_contribution
          (fun z : ℤ × ℕ => tp12_partition_probe e t z.1 (barycenter (A.p f z.1) (A.local_rec f z.1) z.2))
          (fun z : ℤ × ℕ => ∫ u, tp12_partition_probe e t z.1 u ∂(quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure)
          (fun z : ℤ × (ℤ × ℕ) => ∫ u, P.W z.1 u * tp12_partition_probe e t z.1 u *
            term A (positiveWrapper K) f z.1 u z.2 ∂μh))
        Q (act g t) = Q t) :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
    ∃ (T : region μ → region μ) (f : region μ),
      (∀ v : region μ, (fun z => (T v).val z) =ᵐ[μ] responseFunction μ D K v) ∧
      T f = f ∧
      (∀ j, ∀ᵐ u ∂μh, P.p0 j u - (A.p f j).p u +
        P.W j u * responseFunction μ D K f (j,u) = 0) ∧
      (∀ j, ∀ᵐ u ∂μh, |(A.p f j).p u - P.p0 j u| ≤
        (K.C/8)*(∑' i, budget A i)*P.W j u) ∧
      (∀ z : ℤ × ℕ, 0 < barycenter (A.p f z.1) (A.local_rec f z.1) z.2) ∧
      Function.Injective (fun z : ℤ × ℕ =>
        (z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)) ∧
      (∀ R : ℝ, {z : ℤ × ℕ | rowEnergy (A.p f z.1) (A.local_rec f z.1)
        (z.1 : ℝ) z.2 ≤ R}.Finite) ∧
      (∀ b : ℝ, 0 < b → Summable (fun z : ℤ × ℕ =>
        atomWeight A f (fun j => (j : ℝ)) b z.1 z.2)) ∧
      (∀ g t,
        let Z := fun t => Complex.mk
          (tsum (fun j => (∫ u, tp12_partition_probe false t j u ∂seed j) +
            tsum (fun n : ℕ => tp12_partition_probe false t j (barycenter (A.p f j) (A.local_rec f j) n))))
          (tsum (fun j => (∫ u, tp12_partition_probe true t j u ∂seed j) +
            tsum (fun n : ℕ => tp12_partition_probe true t j (barycenter (A.p f j) (A.local_rec f j) n))))
        Z (act g t) = Z t) := by
  exact proposition_2_1_complex_components P K hw hs hb hq ht seed schauder
    act (fun t => 2 * Real.pi * t.val.2) tp12_partition_probe
    (fun t => mul_pos (mul_pos (by norm_num) Real.pi_pos) t.property)
    tp12_partition_probe_measurable
    (fun e t j u _ => tp12_partition_probe_bound e t j u)
    hseed hbackground hrestore

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03
set_option maxHeartbeats 4000000 in
theorem proposition_2_1_cellwise_restoration
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hq : ∀ b : ℝ, 0 < b → ∀ j : ℤ, IntegrableOn
      (fun u => (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2))) (Ici 0) volume)
    (ht : ∀ b : ℝ, 0 < b → Summable (fun j : ℤ =>
      ∫ u in Ioi (0 : ℝ), (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2)) ∂volume))
    (seed : ℤ → Measure ℝ)
    (schauder : let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) → ∃ f, T f = f)

    {G : Type*} (act : G → {t : ℝ × ℝ // 0 < t.2} → {t : ℝ × ℝ // 0 < t.2})
    (hseed : ∀ e t, Summable (fun j => ∫ u, tp12_partition_probe e t j u ∂seed j))
    (hbackground : ∀ e g t,
      tsum (fun j => (∫ u, tp12_partition_probe e (act g t) j u ∂seed j) + (∫ u, P.p0 j u * tp12_partition_probe e (act g t) j u ∂μh)) =
      tsum (fun j => (∫ u, tp12_partition_probe e t j u ∂seed j) + (∫ u, P.p0 j u * tp12_partition_probe e t j u ∂μh)))
    (hrestore :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
      ∀ (f : region μ) e g t (z : ℤ × ℕ),
        let Q := fun t => tp10_balanced_contribution
          (fun z : ℤ × ℕ => tp12_partition_probe e t z.1 (barycenter (A.p f z.1) (A.local_rec f z.1) z.2))
          (fun z : ℤ × ℕ => ∫ u, tp12_partition_probe e t z.1 u ∂(quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure)
          (fun z : ℤ × (ℤ × ℕ) => ∫ u, P.W z.1 u * tp12_partition_probe e t z.1 u *
            term A (positiveWrapper K) f z.1 u z.2 ∂μh) z
        Q (act g t) = Q t) :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
    ∃ (T : region μ → region μ) (f : region μ),
      (∀ v : region μ, (fun z => (T v).val z) =ᵐ[μ] responseFunction μ D K v) ∧
      T f = f ∧
      (∀ j, ∀ᵐ u ∂μh, P.p0 j u - (A.p f j).p u +
        P.W j u * responseFunction μ D K f (j,u) = 0) ∧
      (∀ j, ∀ᵐ u ∂μh, |(A.p f j).p u - P.p0 j u| ≤
        (K.C/8)*(∑' i, budget A i)*P.W j u) ∧
      (∀ z : ℤ × ℕ, 0 < barycenter (A.p f z.1) (A.local_rec f z.1) z.2) ∧
      Function.Injective (fun z : ℤ × ℕ =>
        (z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)) ∧
      (∀ R : ℝ, {z : ℤ × ℕ | rowEnergy (A.p f z.1) (A.local_rec f z.1)
        (z.1 : ℝ) z.2 ≤ R}.Finite) ∧
      (∀ b : ℝ, 0 < b → Summable (fun z : ℤ × ℕ =>
        atomWeight A f (fun j => (j : ℝ)) b z.1 z.2)) ∧
      (∀ g t,
        let Z := fun t => Complex.mk
          (tsum (fun j => (∫ u, tp12_partition_probe false t j u ∂seed j) +
            tsum (fun n : ℕ => tp12_partition_probe false t j (barycenter (A.p f j) (A.local_rec f j) n))))
          (tsum (fun j => (∫ u, tp12_partition_probe true t j u ∂seed j) +
            tsum (fun n : ℕ => tp12_partition_probe true t j (barycenter (A.p f j) (A.local_rec f j) n))))
        Z (act g t) = Z t) := by
  apply proposition_2_1_physical_partition P K hw hs hb hq ht seed schauder act hseed hbackground
  try dsimp only
  intro f e g t
  try dsimp only
  apply tsum_congr
  intro z
  exact hrestore f e g t z

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03
set_option maxHeartbeats 4000000 in
theorem proposition_2_1_physical_normalized
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hq : ∀ b : ℝ, 0 < b → ∀ j : ℤ, IntegrableOn
      (fun u => (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2))) (Ici 0) volume)
    (ht : ∀ b : ℝ, 0 < b → Summable (fun j : ℤ =>
      ∫ u in Ioi (0 : ℝ), (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2)) ∂volume))
    (seed : ℤ → Measure ℝ)
    (schauder : let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) → ∃ f, T f = f)

    {G : Type*} (act : G → {t : ℝ × ℝ // 0 < t.2} → {t : ℝ × ℝ // 0 < t.2})
    (hseed : ∀ e t, Summable (fun j => ∫ u, tp12_partition_probe e t j u ∂seed j))
    (hbackground : ∀ e g t,
      Real.sqrt (act g t).val.2 * tsum (fun j => (∫ u, tp12_partition_probe e (act g t) j u ∂seed j) + (∫ u, P.p0 j u * tp12_partition_probe e (act g t) j u ∂μh)) =
      Real.sqrt t.val.2 * tsum (fun j => (∫ u, tp12_partition_probe e t j u ∂seed j) + (∫ u, P.p0 j u * tp12_partition_probe e t j u ∂μh)))
    (hrestore :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
      ∀ (f : region μ) e g t,
        let Q := fun t => tsum (tp10_balanced_contribution
          (fun z : ℤ × ℕ => tp12_partition_probe e t z.1 (barycenter (A.p f z.1) (A.local_rec f z.1) z.2))
          (fun z : ℤ × ℕ => ∫ u, tp12_partition_probe e t z.1 u ∂(quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure)
          (fun z : ℤ × (ℤ × ℕ) => ∫ u, P.W z.1 u * tp12_partition_probe e t z.1 u *
            term A (positiveWrapper K) f z.1 u z.2 ∂μh))
        Real.sqrt (act g t).val.2 * Q (act g t) = Real.sqrt t.val.2 * Q t) :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
    ∃ (T : region μ → region μ) (f : region μ),
      (∀ v : region μ, (fun z => (T v).val z) =ᵐ[μ] responseFunction μ D K v) ∧
      T f = f ∧
      (∀ j, ∀ᵐ u ∂μh, P.p0 j u - (A.p f j).p u +
        P.W j u * responseFunction μ D K f (j,u) = 0) ∧
      (∀ j, ∀ᵐ u ∂μh, |(A.p f j).p u - P.p0 j u| ≤
        (K.C/8)*(∑' i, budget A i)*P.W j u) ∧
      (∀ z : ℤ × ℕ, 0 < barycenter (A.p f z.1) (A.local_rec f z.1) z.2) ∧
      Function.Injective (fun z : ℤ × ℕ =>
        (z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)) ∧
      (∀ R : ℝ, {z : ℤ × ℕ | rowEnergy (A.p f z.1) (A.local_rec f z.1)
        (z.1 : ℝ) z.2 ≤ R}.Finite) ∧
      (∀ b : ℝ, 0 < b → Summable (fun z : ℤ × ℕ =>
        atomWeight A f (fun j => (j : ℝ)) b z.1 z.2)) ∧
      (∀ g t,
        let Z := fun t => Complex.mk
          (Real.sqrt t.val.2 * tsum (fun j => (∫ u, tp12_partition_probe false t j u ∂seed j) +
            tsum (fun n : ℕ => tp12_partition_probe false t j (barycenter (A.p f j) (A.local_rec f j) n))))
          (Real.sqrt t.val.2 * tsum (fun j => (∫ u, tp12_partition_probe true t j u ∂seed j) +
            tsum (fun n : ℕ => tp12_partition_probe true t j (barycenter (A.p f j) (A.local_rec f j) n))))
        Z (act g t) = Z t) := by
  dsimp only
  let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
  let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
    tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
  let D := normalizedInputs μ ha P
  let A := band D
  obtain ⟨T,f,hT,hf,hc,hbound,hpos,hinj,hfin,hthermal,hexp⟩ :=
    proposition_2_1_signed P K hw hs hb hq ht seed schauder
  refine ⟨T,f,hT,hf,hc,hbound,hpos,hinj,hfin,hthermal,?_⟩
  have hExp (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) :
      (tsum (fun j => (∫ u, tp12_partition_probe e t j u ∂seed j) +
        tsum (fun n : ℕ => tp12_partition_probe e t j
          (barycenter (A.p f j) (A.local_rec f j) n)))) =
        tsum (fun j => (∫ u, tp12_partition_probe e t j u ∂seed j) +
          (∫ u, P.p0 j u * tp12_partition_probe e t j u ∂μh)) +
        tsum (tp10_balanced_contribution
          (fun z : ℤ × ℕ => tp12_partition_probe e t z.1
            (barycenter (A.p f z.1) (A.local_rec f z.1) z.2))
          (fun z : ℤ × ℕ => ∫ u, tp12_partition_probe e t z.1 u ∂
            (quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure)
          (fun z : ℤ × (ℤ × ℕ) => ∫ u, P.W z.1 u *
            tp12_partition_probe e t z.1 u *
            term A (positiveWrapper K) f z.1 u z.2 ∂μh)) := by
    exact hexp (2 * Real.pi * t.val.2)
      (mul_pos (mul_pos (by norm_num) Real.pi_pos) t.property)
      (tp12_partition_probe e t)
      (tp12_partition_probe_measurable e t)
      (fun j u _ => tp12_partition_probe_bound e t j u)
      (hseed e t)
  have hcomponent (e : Bool) (g : G) (t : {t : ℝ × ℝ // 0 < t.2}) :
      Real.sqrt (act g t).val.2 *
        tsum (fun j => (∫ u, tp12_partition_probe e (act g t) j u ∂seed j) +
          tsum (fun n : ℕ => tp12_partition_probe e (act g t) j
            (barycenter (A.p f j) (A.local_rec f j) n))) =
      Real.sqrt t.val.2 *
        tsum (fun j => (∫ u, tp12_partition_probe e t j u ∂seed j) +
          tsum (fun n : ℕ => tp12_partition_probe e t j
            (barycenter (A.p f j) (A.local_rec f j) n))) := by
    rw [hExp e (act g t), hExp e t]
    rw [mul_add, mul_add, hbackground e g t]
    have hr := hrestore f e g t
    dsimp only at hr
    rw [hr]
  intro g t
  exact congrArg₂ Complex.mk (hcomponent false g t) (hcomponent true g t)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03
theorem tp11_row_spectral_expansion_generic
    {J : Type*} [MeasurableSpace J] [Countable J]
    (μ : Measure (J × ℝ)) (ha : RowAE μ)
    (P : NormalizedInputs J) (K : Kernels J)
    (T : region μ → region μ)
    (hT : ∀ f : region μ, (fun z => (T f).val z) =ᵐ[μ]
      responseFunction μ (normalizedInputs μ ha P) K f)
    (f : region μ) (hf : T f = f) (j : J)
    (F : ℝ) (k e : ℝ → ℝ)
    (hk : Measurable k)
    (he : Integrable e μh) (he0 : ∀ᵐ u ∂μh, 0 ≤ e u)
    (hdom : ∀ᵐ u ∂μh, |P.W j u * k u| ≤ e u)
    (hb : (K.C / 8) * (∑' i, budget (band (normalizedInputs μ ha P)) i) ≤ 1)
    (hp : Integrable (fun u => ((band (normalizedInputs μ ha P)).p f j).p u * k u) μh)
    (hp0 : Integrable (fun u => P.p0 j u * k u) μh) :
    let A := band (normalizedInputs μ ha P)
    let S := ∑' n : ℕ, k (Wariorge.QuantilePopulation.barycenter (A.p f j) (A.local_rec f j) n)
    F + S =
      F + (∫ u, P.p0 j u * k u ∂μh) + S -
      (∑' n : ℕ, ∫ u, k u ∂(quantileCell (A.p f j) (A.local_rec f j) n).measure) +
      (∑' z : J × ℕ, ∫ u, P.W j u * k u *
        term A (positiveWrapper K) f j u z ∂μh) := by
  dsimp only
  rw [tp10_removed_test_sum
    ((band (normalizedInputs μ ha P)).p f j)
    ((band (normalizedInputs μ ha P)).local_rec f j) k hp]
  rw [tp10_signed_compensation_test μ ha P K T hT f hf j k e hk he he0 hdom hb]
  have hsub :
      (∫ u, k u * (((band (normalizedInputs μ ha P)).p f j).p u -
        P.p0 j u) ∂μh) =
      (∫ u, ((band (normalizedInputs μ ha P)).p f j).p u * k u ∂μh) -
      (∫ u, P.p0 j u * k u ∂μh) := by
    calc
      _ = ∫ u, (((band (normalizedInputs μ ha P)).p f j).p u * k u -
        P.p0 j u * k u) ∂μh := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun u => by ring)
      _ = _ := integral_sub hp hp0
  rw [hsub]
  ring
theorem tp11_dominated_global_spectral_expansion_generic
    {J : Type*} [MeasurableSpace J] [Countable J]
    (μ : Measure (J × ℝ)) (ha : RowAE μ)
    (P : NormalizedInputs J) (K : Kernels J)
    (T : region μ → region μ)
    (hT : ∀ f : region μ, (fun z => (T f).val z) =ᵐ[μ]
      responseFunction μ (normalizedInputs μ ha P) K f)
    (f : region μ) (hf : T f = f)
    (F : J → ℝ) (spin : J → ℝ) (β : ℝ)
    (hβ : 0 ≤ β)
    (hq : ∀ j, IntegrableOn (fun u => (P.p0 j u + P.W j u) *
      Real.exp (-β*(|spin j|+u^2))) (Ici 0) volume)
    (hs : Summable (thermalEnvelope (band (normalizedInputs μ ha P)) spin β))
    (hqhalf : ∀ j, IntegrableOn (fun u => (P.p0 j u + P.W j u) *
      Real.exp (-(β/2)*(|spin j|+u^2))) (Ici 0) volume)
    (hshalf : Summable (thermalEnvelope (band (normalizedInputs μ ha P)) spin (β/2)))
    (k : J → ℝ → ℝ) (hk : ∀ j, Measurable (k j))
    (hkdom : ∀ j u, 0 ≤ u → |k j u| ≤ Real.exp (-β*(|spin j|+u^2)))
    (hseed : Summable F)
    (hb : (K.C / 8) * (tsum (fun i => budget (band (normalizedInputs μ ha P)) i)) ≤ 1) :
    let A := band (normalizedInputs μ ha P)
    let B : J → ℝ := fun j => ∫ u, P.p0 j u * k j u ∂μh
    let a : J × ℕ → ℝ := fun z => k z.1 (Wariorge.QuantilePopulation.barycenter
      (A.p f z.1) (A.local_rec f z.1) z.2)
    let d : J × ℕ → ℝ := fun z => ∫ u, k z.1 u ∂(quantileCell
      (A.p f z.1) (A.local_rec f z.1) z.2).measure
    let C : J × (J × ℕ) → ℝ := fun z => ∫ u, P.W z.1 u * k z.1 u *
      term A (positiveWrapper K) f z.1 u z.2 ∂μh
    (tsum (fun j => F j + tsum (fun n : ℕ => a (j,n)))) =
      tsum (fun j => F j + B j) + tsum (tp10_balanced_contribution a d C) := by
  dsimp only
  let D := normalizedInputs μ ha P
  let A := band D
  let e : J → ℝ → ℝ := fun j u => (P.p0 j u + P.W j u) * Real.exp (-β*(|spin j|+u^2))
  have he (j : J) : Integrable (e j) μh := hq j
  have he0 (j : J) : ∀ᵐ u ∂μh, 0 ≤ e j u := by
    filter_upwards [P.positive j] with u hu
    exact mul_nonneg (by linarith [hu.1,hu.2]) (Real.exp_pos _).le
  have hu0 (j : J) : ∀ᵐ u ∂μh, 0 ≤ u := ae_restrict_mem measurableSet_Ici
  have hdom (j : J) : ∀ᵐ u ∂μh, |P.W j u * k j u| ≤ e j u := by
    filter_upwards [P.positive j, hu0 j] with u hu h0
    rw [abs_mul, abs_of_nonneg hu.1.le]
    exact (mul_le_mul_of_nonneg_left (hkdom j u h0) hu.1.le).trans
      (mul_le_mul_of_nonneg_right (by linarith [hu.1,hu.2]) (Real.exp_pos _).le)
  have heq (j : J) : (∫ u, e j u ∂μh) = thermalEnvelope A spin β j := by
    unfold thermalEnvelope
    exact integral_Ici_eq_integral_Ioi
  have hes : Summable (fun j => ∫ u, e j u ∂μh) := by
    simpa only [heq] using hs
  have hp0 (j : J) : Integrable (fun u => P.p0 j u * k j u) μh := by
    apply (he j).mono' ((P.p0meas j).mul (hk j)).aestronglyMeasurable
    filter_upwards [P.positive j, hu0 j] with u hu h0
    have hp : 0 ≤ P.p0 j u := by linarith [hu.1,hu.2]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_left (hkdom j u h0) hp).trans
      (mul_le_mul_of_nonneg_right (by linarith [hu.1]) (Real.exp_pos _).le)
  have hBsabs : Summable (fun j => |∫ u, P.p0 j u * k j u ∂μh|) := by
    apply Summable.of_nonneg_of_le (fun j => abs_nonneg _) _ hes
    intro j
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono_ae (hp0 j).norm (he j)
    filter_upwards [P.positive j, hu0 j] with u hu h0
    have hp : 0 ≤ P.p0 j u := by linarith [hu.1,hu.2]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_left (hkdom j u h0) hp).trans
      (mul_le_mul_of_nonneg_right (by linarith [hu.1]) (Real.exp_pos _).le)
  have hBs : Summable (fun j => ∫ u, P.p0 j u * k j u ∂μh) := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs] using hBsabs
  have hat := tp10_spinful_atomic_test_summability D f spin β hβ hqhalf hshalf k hkdom
  have hdt := tp10_spinful_removed_test_summability D f spin β hq hs k hk hkdom
  have hp (j : J) : Integrable (fun u => (A.p f j).p u * k j u) μh := by
    apply (thermal_density_integrable A f spin β j (hq j)).mono'
      ((A.measurable_p f j).mul (hk j)).aestronglyMeasurable
    filter_upwards [A.upper_envelope f j, hu0 j] with u hu h0
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hu.1]
    exact mul_le_mul_of_nonneg_left (hkdom j u h0) hu.1
  apply tp10_global_spectral_expansion
    F
    (fun j : J => ∫ u, P.p0 j u * k j u ∂μh)
    (fun z : J × ℕ => k z.1 (Wariorge.QuantilePopulation.barycenter
      (A.p f z.1) (A.local_rec f z.1) z.2))
    (fun z : J × ℕ => ∫ u, k z.1 u ∂(quantileCell
      (A.p f z.1) (A.local_rec f z.1) z.2).measure)
    (fun z : J × (J × ℕ) => ∫ u, P.W z.1 u * k z.1 u *
      term A (positiveWrapper K) f z.1 u z.2 ∂μh)
  · exact hseed.add hBs
  · exact hat
  · exact hdt
  · exact tp10_signed_global_compensation_summable D K f P.W k e P.Wmeas hk he he0 hdom hes hb
  · intro j
    exact tp11_row_spectral_expansion_generic μ ha P K T hT f hf j (F j) (k j) (e j)
      (hk j) (he j) (he0 j) (hdom j) hb
      (hp j) (hp0 j)

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

structure TP11SignedDiscrete where
  energy : ℤ × ℕ → ℝ
  mass : ℤ × ℕ → ℝ
  thermal : ∀ b : ℝ, 0 < b →
    Summable (fun z : ℤ × ℕ => |mass z| * Real.exp (-b * energy z))

def tp11_fixed_probe (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2})
    (j : ℤ) (energy : ℝ) : ℝ :=
  Real.exp (-(2 * Real.pi * t.val.2) * energy) *
    (if e then Real.sin (2 * Real.pi * (j : ℝ) * t.val.1)
     else Real.cos (2 * Real.pi * (j : ℝ) * t.val.1))

noncomputable def tp11_fixed_signed_row (S : TP11SignedDiscrete)
    (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) (j : ℤ) : ℝ :=
  ∑' n : ℕ, S.mass (j,n) * tp11_fixed_probe e t j (S.energy (j,n))

theorem tp11_fixed_probe_bound (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2})
    (j : ℤ) (E : ℝ) :
    |tp11_fixed_probe e t j E| ≤ Real.exp (-(2 * Real.pi * t.val.2) * E) := by
  unfold tp11_fixed_probe
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hh : |(if e then Real.sin (2 * Real.pi * (j : ℝ) * t.val.1)
     else Real.cos (2 * Real.pi * (j : ℝ) * t.val.1))| ≤ 1 := by
    cases e <;> simp [Real.abs_sin_le_one, Real.abs_cos_le_one]
  nlinarith [Real.exp_pos (-(2 * Real.pi * t.val.2) * E)]

theorem tp11_fixed_signed_summable (S : TP11SignedDiscrete)
    (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) :
    Summable (fun j : ℤ => tp11_fixed_signed_row S e t j) := by
  have hb : 0 < 2 * Real.pi * t.val.2 :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) t.property
  have habs := S.thermal (2 * Real.pi * t.val.2) hb
  have hfull : Summable (fun z : ℤ × ℕ =>
      S.mass z * tp11_fixed_probe e t z.1 (S.energy z)) := by
    apply Summable.of_norm_bounded _ habs
    intro z
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (tp11_fixed_probe_bound e t z.1 (S.energy z)) (abs_nonneg _)
  simpa only [tp11_fixed_signed_row] using hfull.prod

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03
set_option maxHeartbeats 4000000 in
theorem proposition_2_1_signed_discrete_normalized
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hq : ∀ b : ℝ, 0 < b → ∀ j : ℤ, IntegrableOn
      (fun u => (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2))) (Ici 0) volume)
    (ht : ∀ b : ℝ, 0 < b → Summable (fun j : ℤ =>
      ∫ u in Ioi (0 : ℝ), (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2)) ∂volume))
    (S : TP11SignedDiscrete)
    (schauder : let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) → ∃ f, T f = f)

    {G : Type*} (act : G → {t : ℝ × ℝ // 0 < t.2} → {t : ℝ × ℝ // 0 < t.2})
    (hbackground : ∀ e g t,
      Real.sqrt (act g t).val.2 * tsum (fun j => (tp11_fixed_signed_row S e (act g t) j) + (∫ u, P.p0 j u * tp12_partition_probe e (act g t) j u ∂μh)) =
      Real.sqrt t.val.2 * tsum (fun j => (tp11_fixed_signed_row S e t j) + (∫ u, P.p0 j u * tp12_partition_probe e t j u ∂μh)))
    (hrestore :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
      ∀ (f : region μ) e g t,
        let Q := fun t => tsum (tp10_balanced_contribution
          (fun z : ℤ × ℕ => tp12_partition_probe e t z.1 (barycenter (A.p f z.1) (A.local_rec f z.1) z.2))
          (fun z : ℤ × ℕ => ∫ u, tp12_partition_probe e t z.1 u ∂(quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure)
          (fun z : ℤ × (ℤ × ℕ) => ∫ u, P.W z.1 u * tp12_partition_probe e t z.1 u *
            term A (positiveWrapper K) f z.1 u z.2 ∂μh))
        Real.sqrt (act g t).val.2 * Q (act g t) = Real.sqrt t.val.2 * Q t) :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
    ∃ (T : region μ → region μ) (f : region μ),
      (∀ v : region μ, (fun z => (T v).val z) =ᵐ[μ] responseFunction μ D K v) ∧
      T f = f ∧
      (∀ j, ∀ᵐ u ∂μh, P.p0 j u - (A.p f j).p u +
        P.W j u * responseFunction μ D K f (j,u) = 0) ∧
      (∀ j, ∀ᵐ u ∂μh, |(A.p f j).p u - P.p0 j u| ≤
        (K.C/8)*(∑' i, budget A i)*P.W j u) ∧
      (∀ z : ℤ × ℕ, 0 < barycenter (A.p f z.1) (A.local_rec f z.1) z.2) ∧
      Function.Injective (fun z : ℤ × ℕ =>
        (z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)) ∧
      (∀ R : ℝ, {z : ℤ × ℕ | rowEnergy (A.p f z.1) (A.local_rec f z.1)
        (z.1 : ℝ) z.2 ≤ R}.Finite) ∧
      (∀ b : ℝ, 0 < b → Summable (fun z : ℤ × ℕ =>
        atomWeight A f (fun j => (j : ℝ)) b z.1 z.2)) ∧
      (∀ g t,
        let Z := fun t => Complex.mk
          (Real.sqrt t.val.2 * tsum (fun j => (tp11_fixed_signed_row S false t j) +
            tsum (fun n : ℕ => tp12_partition_probe false t j (barycenter (A.p f j) (A.local_rec f j) n))))
          (Real.sqrt t.val.2 * tsum (fun j => (tp11_fixed_signed_row S true t j) +
            tsum (fun n : ℕ => tp12_partition_probe true t j (barycenter (A.p f j) (A.local_rec f j) n))))
        Z (act g t) = Z t) := by
  dsimp only
  let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
  let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
    tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
  let D := normalizedInputs μ ha P
  let A := band D
  obtain ⟨T,f,hT,hf,hc,hbound,hpos,hinj,hfin,hthermal⟩ :=
    proposition_2_1_thermal P K hw hs hb hq ht schauder
  refine ⟨T,f,hT,hf,hc,hbound,hpos,hinj,hfin,hthermal,?_⟩
  have hExp (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) :
      (tsum (fun j => (tp11_fixed_signed_row S e t j) +
        tsum (fun n : ℕ => tp12_partition_probe e t j
          (barycenter (A.p f j) (A.local_rec f j) n)))) =
        tsum (fun j => (tp11_fixed_signed_row S e t j) +
          (∫ u, P.p0 j u * tp12_partition_probe e t j u ∂μh)) +
        tsum (tp10_balanced_contribution
          (fun z : ℤ × ℕ => tp12_partition_probe e t z.1
            (barycenter (A.p f z.1) (A.local_rec f z.1) z.2))
          (fun z : ℤ × ℕ => ∫ u, tp12_partition_probe e t z.1 u ∂
            (quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure)
          (fun z : ℤ × (ℤ × ℕ) => ∫ u, P.W z.1 u *
            tp12_partition_probe e t z.1 u *
            term A (positiveWrapper K) f z.1 u z.2 ∂μh)) := by
    exact tp11_dominated_global_spectral_expansion_generic μ ha P K T hT f hf
      (tp11_fixed_signed_row S e t) (fun j : ℤ => (j : ℝ))
      (2 * Real.pi * t.val.2)
      (mul_pos (mul_pos (by norm_num) Real.pi_pos) t.property).le
      (hq (2 * Real.pi * t.val.2)
        (mul_pos (mul_pos (by norm_num) Real.pi_pos) t.property))
      (ht (2 * Real.pi * t.val.2)
        (mul_pos (mul_pos (by norm_num) Real.pi_pos) t.property))
      (hq ((2 * Real.pi * t.val.2)/2)
        (half_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) t.property)))
      (ht ((2 * Real.pi * t.val.2)/2)
        (half_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) t.property)))
      (tp12_partition_probe e t)
      (tp12_partition_probe_measurable e t)
      (fun j u _ => tp12_partition_probe_bound e t j u)
      (tp11_fixed_signed_summable S e t)
      (show (K.C/8)*(∑' i, budget A i) ≤ 1 from hb)
  have hcomponent (e : Bool) (g : G) (t : {t : ℝ × ℝ // 0 < t.2}) :
      Real.sqrt (act g t).val.2 *
        tsum (fun j => (tp11_fixed_signed_row S e (act g t) j) +
          tsum (fun n : ℕ => tp12_partition_probe e (act g t) j
            (barycenter (A.p f j) (A.local_rec f j) n))) =
      Real.sqrt t.val.2 *
        tsum (fun j => (tp11_fixed_signed_row S e t j) +
          tsum (fun n : ℕ => tp12_partition_probe e t j
            (barycenter (A.p f j) (A.local_rec f j) n))) := by
    rw [hExp e (act g t), hExp e t]
    rw [mul_add, mul_add, hbackground e g t]
    have hr := hrestore f e g t
    dsimp only at hr
    rw [hr]
  intro g t
  exact congrArg₂ Complex.mk (hcomponent false g t) (hcomponent true g t)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03
set_option maxHeartbeats 4000000 in
theorem proposition_2_1_signed_discrete_cellwise_normalized
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hq : ∀ b : ℝ, 0 < b → ∀ j : ℤ, IntegrableOn
      (fun u => (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2))) (Ici 0) volume)
    (ht : ∀ b : ℝ, 0 < b → Summable (fun j : ℤ =>
      ∫ u in Ioi (0 : ℝ), (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2)) ∂volume))
    (S : TP11SignedDiscrete)
    (schauder : let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) → ∃ f, T f = f)

    {G : Type*} (act : G → {t : ℝ × ℝ // 0 < t.2} → {t : ℝ × ℝ // 0 < t.2})
    (hbackground : ∀ e g t,
      Real.sqrt (act g t).val.2 * tsum (fun j => (tp11_fixed_signed_row S e (act g t) j) + (∫ u, P.p0 j u * tp12_partition_probe e (act g t) j u ∂μh)) =
      Real.sqrt t.val.2 * tsum (fun j => (tp11_fixed_signed_row S e t j) + (∫ u, P.p0 j u * tp12_partition_probe e t j u ∂μh)))
    (hrestore :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
      ∀ (f : region μ) e g t (z : ℤ × ℕ),
        let Q := fun t => tp10_balanced_contribution
          (fun z : ℤ × ℕ => tp12_partition_probe e t z.1 (barycenter (A.p f z.1) (A.local_rec f z.1) z.2))
          (fun z : ℤ × ℕ => ∫ u, tp12_partition_probe e t z.1 u ∂(quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure)
          (fun z : ℤ × (ℤ × ℕ) => ∫ u, P.W z.1 u * tp12_partition_probe e t z.1 u *
            term A (positiveWrapper K) f z.1 u z.2 ∂μh) z
        Real.sqrt (act g t).val.2 * Q (act g t) = Real.sqrt t.val.2 * Q t) :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
    ∃ (T : region μ → region μ) (f : region μ),
      (∀ v : region μ, (fun z => (T v).val z) =ᵐ[μ] responseFunction μ D K v) ∧
      T f = f ∧
      (∀ j, ∀ᵐ u ∂μh, P.p0 j u - (A.p f j).p u +
        P.W j u * responseFunction μ D K f (j,u) = 0) ∧
      (∀ j, ∀ᵐ u ∂μh, |(A.p f j).p u - P.p0 j u| ≤
        (K.C/8)*(∑' i, budget A i)*P.W j u) ∧
      (∀ z : ℤ × ℕ, 0 < barycenter (A.p f z.1) (A.local_rec f z.1) z.2) ∧
      Function.Injective (fun z : ℤ × ℕ =>
        (z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)) ∧
      (∀ R : ℝ, {z : ℤ × ℕ | rowEnergy (A.p f z.1) (A.local_rec f z.1)
        (z.1 : ℝ) z.2 ≤ R}.Finite) ∧
      (∀ b : ℝ, 0 < b → Summable (fun z : ℤ × ℕ =>
        atomWeight A f (fun j => (j : ℝ)) b z.1 z.2)) ∧
      (∀ g t,
        let Z := fun t => Complex.mk
          (Real.sqrt t.val.2 * tsum (fun j => (tp11_fixed_signed_row S false t j) +
            tsum (fun n : ℕ => tp12_partition_probe false t j (barycenter (A.p f j) (A.local_rec f j) n))))
          (Real.sqrt t.val.2 * tsum (fun j => (tp11_fixed_signed_row S true t j) +
            tsum (fun n : ℕ => tp12_partition_probe true t j (barycenter (A.p f j) (A.local_rec f j) n))))
        Z (act g t) = Z t) := by
  apply proposition_2_1_signed_discrete_normalized
    P K hw hs hb hq ht S schauder act hbackground
  dsimp only
  intro f e g t
  try dsimp only
  rw [← tsum_mul_left, ← tsum_mul_left]
  apply tsum_congr
  intro z
  exact hrestore f e g t z

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

/-!
Proposition 3.1, Step E: strict threshold exclusion for every positive
barycenter. This uses the positive barycenter conclusion of the certified
Proposition 2.1, and introduces no modular-invariance or positivity interface.
The concrete Steps A-D are not asserted here.
-/

theorem tp11_emb02_generated_twist_strict
    (a u : ℝ) (hu : 0 < u) : a < a + u ^ 2 := by
  have hs : 0 < u ^ 2 := sq_pos_of_pos hu
  linarith

theorem tp11_emb02_generated_not_subthreshold
    (a u E : ℝ) (hu : 0 < u) (hE : E < a) :
    E ≠ a + u ^ 2 := by
  have ht := tp11_emb02_generated_twist_strict a u hu
  intro heq
  linarith

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

/-! Cumulative Gate A development. Preserve R51 and Step E of R01.
    Recover the certified Gaussian scalar identity and prove the concrete
    modular T-generator law for the actual physical probes. -/

theorem tp11_emb02_scalar_constant_gaussian
    (y : ℝ) (hy : 0 < y) :
    2 * Real.sqrt (2 * y) *
      (∫ u in Ioi (0 : ℝ), Real.exp (-(2 * Real.pi * y) * u ^ 2) ∂volume) = 1 := by
  rw [integral_gaussian_Ioi]
  have hden : 0 < 2 * y := by positivity
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hr : Real.pi / (2 * Real.pi * y) = (2 * y)⁻¹ := by
    field_simp
    <;> ring
  rw [hr]
  calc
    2 * Real.sqrt (2 * y) * (Real.sqrt ((2 * y)⁻¹) / 2)
        = Real.sqrt (2 * y) * Real.sqrt ((2 * y)⁻¹) := by ring
    _ = Real.sqrt ((2 * y) * ((2 * y)⁻¹)) := by
      rw [Real.sqrt_mul (le_of_lt hden)]
    _ = 1 := by rw [mul_inv_cancel₀ (ne_of_gt hden)]; norm_num


def tp11_translation (t : {t : ℝ × ℝ // 0 < t.2}) :
    {t : ℝ × ℝ // 0 < t.2} := ⟨(t.val.1 + 1, t.val.2), t.property⟩

theorem tp11_translation_partition_probe (e : Bool)
    (t : {t : ℝ × ℝ // 0 < t.2}) (j : ℤ) (u : ℝ) :
    tp12_partition_probe e (tp11_translation t) j u =
      tp12_partition_probe e t j u := by
  unfold tp12_partition_probe tp11_translation
  change Real.exp (-(2 * Real.pi * t.val.2) * (|(j : ℝ)| + u^2)) *
    (if e then Real.sin (2 * Real.pi * (j : ℝ) * (t.val.1 + 1))
     else Real.cos (2 * Real.pi * (j : ℝ) * (t.val.1 + 1))) =
    Real.exp (-(2 * Real.pi * t.val.2) * (|(j : ℝ)| + u^2)) *
    (if e then Real.sin (2 * Real.pi * (j : ℝ) * t.val.1)
     else Real.cos (2 * Real.pi * (j : ℝ) * t.val.1))
  have hp : 2 * Real.pi * (j : ℝ) * (t.val.1 + 1) =
      2 * Real.pi * (j : ℝ) * t.val.1 + (j : ℝ) * (2 * Real.pi) := by ring
  rw [hp, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

theorem tp11_translation_fixed_probe (e : Bool)
    (t : {t : ℝ × ℝ // 0 < t.2}) (j : ℤ) (E : ℝ) :
    tp11_fixed_probe e (tp11_translation t) j E =
      tp11_fixed_probe e t j E := by
  unfold tp11_fixed_probe tp11_translation
  change Real.exp (-(2 * Real.pi * t.val.2) * E) *
    (if e then Real.sin (2 * Real.pi * (j : ℝ) * (t.val.1 + 1))
     else Real.cos (2 * Real.pi * (j : ℝ) * (t.val.1 + 1))) =
    Real.exp (-(2 * Real.pi * t.val.2) * E) *
    (if e then Real.sin (2 * Real.pi * (j : ℝ) * t.val.1)
     else Real.cos (2 * Real.pi * (j : ℝ) * t.val.1))
  have hp : 2 * Real.pi * (j : ℝ) * (t.val.1 + 1) =
      2 * Real.pi * (j : ℝ) * t.val.1 + (j : ℝ) * (2 * Real.pi) := by ring
  rw [hp, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

theorem tp11_translation_fixed_signed_row (S : TP11SignedDiscrete)
    (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) (j : ℤ) :
    tp11_fixed_signed_row S e (tp11_translation t) j =
      tp11_fixed_signed_row S e t j := by
  unfold tp11_fixed_signed_row
  apply tsum_congr
  intro n
  rw [tp11_translation_fixed_probe]

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

/-! R05: discharging the exact background and individual cellwise hypotheses
of R51 for the concrete translation generator. Keep R51 unchanged; never
re-expand its long fixed-point conclusion in the new theorem statement. -/

theorem tp11_T_background_invariant
    (P : NormalizedInputs ℤ) (S : TP11SignedDiscrete)
    (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) :
    Real.sqrt (tp11_translation t).val.2 *
      tsum (fun j : ℤ => tp11_fixed_signed_row S e (tp11_translation t) j +
        (∫ u, P.p0 j u * tp12_partition_probe e (tp11_translation t) j u ∂μh)) =
    Real.sqrt t.val.2 *
      tsum (fun j : ℤ => tp11_fixed_signed_row S e t j +
        (∫ u, P.p0 j u * tp12_partition_probe e t j u ∂μh)) := by
  simp_rw [tp11_translation_fixed_signed_row, tp11_translation_partition_probe]
  rfl

theorem tp11_T_cellwise_invariant
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1)) :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
    ∀ (f : region μ) e t (z : ℤ × ℕ),
      let Q := fun t => tp10_balanced_contribution
        (fun z : ℤ × ℕ => tp12_partition_probe e t z.1
          (barycenter (A.p f z.1) (A.local_rec f z.1) z.2))
        (fun z : ℤ × ℕ => ∫ u, tp12_partition_probe e t z.1 u
          ∂(quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure)
        (fun z : ℤ × (ℤ × ℕ) => ∫ u, P.W z.1 u *
          tp12_partition_probe e t z.1 u *
          term A (positiveWrapper K) f z.1 u z.2 ∂μh) z
      Real.sqrt (tp11_translation t).val.2 * Q (tp11_translation t) =
        Real.sqrt t.val.2 * Q t := by
  dsimp only
  intro f e t z
  try dsimp only
  unfold tp10_balanced_contribution
  simp_rw [tp11_translation_partition_probe]
  rfl

/-! The exact R51 invariance obligations have now been discharged for T.
This theorem extracts a deliberately *small* conclusion of the unchanged
R51 full theorem, preventing gigantic dependent definitional equality
elaboration. The full R51 conclusions remain certified and available. -/
set_option maxHeartbeats 1000000 in
theorem tp11_T_partition_exists
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ),
      (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hq : ∀ b : ℝ, 0 < b → ∀ j : ℤ, IntegrableOn
      (fun u => (P.p0 j u + P.W j u) *
        Real.exp (-b*(|(j : ℝ)|+u^2))) (Ici 0) volume)
    (ht : ∀ b : ℝ, 0 < b → Summable (fun j : ℤ =>
      ∫ u in Ioi (0 : ℝ), (P.p0 j u + P.W j u) *
        Real.exp (-b*(|(j : ℝ)|+u^2)) ∂volume))
    (S : TP11SignedDiscrete)
    (schauder : let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) → ∃ f, T f = f) :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let A := band (normalizedInputs μ ha P)
    ∃ f : region μ,
      ∀ t : {t : ℝ × ℝ // 0 < t.2},
        let Z := fun t => Complex.mk
          (Real.sqrt t.val.2 * tsum (fun j => tp11_fixed_signed_row S false t j +
            tsum (fun n : ℕ => tp12_partition_probe false t j
              (barycenter (A.p f j) (A.local_rec f j) n))))
          (Real.sqrt t.val.2 * tsum (fun j => tp11_fixed_signed_row S true t j +
            tsum (fun n : ℕ => tp12_partition_probe true t j
              (barycenter (A.p f j) (A.local_rec f j) n))))
        Z (tp11_translation t) = Z t := by
  have h := proposition_2_1_signed_discrete_cellwise_normalized
    P K hw hs hb hq ht S schauder
    (fun (_ : Unit) => tp11_translation)
    (by intro e g t
        exact tp11_T_background_invariant P S e t)
    (by
      dsimp only
      intro f e g t z
      exact tp11_T_cellwise_invariant P K hw f e t z)
  dsimp only at h ⊢
  obtain ⟨T, f, hresp, hfix, hcancel, hbound, hpos, hinj,
    hfin, hthermal, hmod⟩ := h
  exact ⟨f, fun t => hmod () t⟩

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open Wariorge.BalancedPoincare Wariorge.SpinfulSpectralTests
open scoped BigOperators

/-! Gate A, concrete S transformation on modular lower rows.
The denominator identity is the geometric input for reindexing the actual
nonidentity modular images. No modular-invariance hypothesis is added. -/

def tp11_S_lower_row : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun r := (r.2, -r.1)
  invFun r := (-r.2, r.1)
  left_inv := by
    intro r
    cases r
    simp
  right_inv := by
    intro r
    cases r
    simp

theorem tp11_S_lower_row_denominator (t : Torus) (r : ℤ × ℤ) :
    denominator (Smove t) (tp11_S_lower_row r) *
      (t.x ^ 2 + t.y ^ 2) = denominator t r := by
  have hq : t.x ^ 2 + t.y ^ 2 ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg t.x) (sq_pos_of_pos t.hy))
  dsimp [denominator, tp11_S_lower_row, Smove]
  field_simp
  ring

theorem tp11_S_lower_row_tsum (f : (ℤ × ℤ) → ℂ)
    (hf : Summable f) :
    (∑' r, f (tp11_S_lower_row r)) = ∑' r, f r := by
  exact (tp10_classical_coset_rules (ℤ × ℤ)).permutation_sum
    tp11_S_lower_row f hf

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open Matrix Matrix.SpecialLinearGroup ModularGroup
open Wariorge.BalancedPoincare
open scoped MatrixGroups

/-! Gate A, the actual SL(2,Z) primitive-row parametrization.
    This is a direct specialization of certified Mathlib theorems;
    neither primality nor existence of modular lifts is assumed. -/

def tp11_modular_lower_row (g : SL(2, ℤ)) : ℤ × ℤ :=
  ((↑g : Matrix (Fin 2) (Fin 2) ℤ) 1 0,
   (↑g : Matrix (Fin 2) (Fin 2) ℤ) 1 1)

theorem tp11_modular_lower_row_coprime (g : SL(2, ℤ)) :
    IsCoprime (tp11_modular_lower_row g).1
      (tp11_modular_lower_row g).2 := by
  exact ModularGroup.bottom_row_coprime g

theorem tp11_primitive_lower_row_lift
    (p : Fin 2 → ℤ) (hp : IsCoprime (p 0) (p 1)) :
    ∃ g : SL(2, ℤ),
      ((↑g : Matrix (Fin 2) (Fin 2) ℤ) 1) = p := by
  obtain ⟨g, _, hg⟩ := (ModularGroup.bottom_row_surj (R := ℤ)) hp
  exact ⟨g, hg⟩

theorem tp11_modular_lower_row_range :
    Set.range tp11_modular_lower_row =
      {p : ℤ × ℤ | IsCoprime p.1 p.2} := by
  ext p
  constructor
  · rintro ⟨g, rfl⟩
    exact tp11_modular_lower_row_coprime g
  · intro hp
    obtain ⟨g, hg⟩ :=
      tp11_primitive_lower_row_lift (![p.1, p.2]) (by simpa using hp)
    refine ⟨g, ?_⟩
    apply Prod.ext
    · exact congrFun hg 0
    · exact congrFun hg 1

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open Matrix Matrix.SpecialLinearGroup ModularGroup
open scoped MatrixGroups

/-! A concrete modular S-generator computation on primitive lower rows.
    This identifies the action of genuine SL(2,Z) right multiplication
    rather than introducing an abstract coset-action hypothesis. -/

theorem tp11_S_lower_row_right_mul (g : SL(2, ℤ)) :
    tp11_modular_lower_row (g * ModularGroup.S) =
      tp11_S_lower_row (tp11_modular_lower_row g) := by
  simp [tp11_modular_lower_row, tp11_S_lower_row,
    Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S,
    Matrix.mul_apply, Fin.sum_univ_two]
    
theorem tp11_primitive_S_row_coprime (p : ℤ × ℤ)
    (hp : IsCoprime p.1 p.2) :
    IsCoprime (tp11_S_lower_row p).1 (tp11_S_lower_row p).2 := by
  obtain ⟨g, hg⟩ := (tp11_modular_lower_row_range).symm ▸
    (show p ∈ {q : ℤ × ℤ | IsCoprime q.1 q.2} from hp)
  rw [← hg, ← tp11_S_lower_row_right_mul]
  exact tp11_modular_lower_row_coprime (g * ModularGroup.S)

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open scoped MatrixGroups

theorem tp11_same_row_relative_c_zero (g h : SL(2, ℤ))
    (hr : tp11_modular_lower_row g = tp11_modular_lower_row h) :
    (↑(g * h⁻¹) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by
  have hc := congrArg Prod.fst hr
  have hd := congrArg Prod.snd hr
  change (↑g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 =
    (↑h : Matrix (Fin 2) (Fin 2) ℤ) 1 0 at hc
  change (↑g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 =
    (↑h : Matrix (Fin 2) (Fin 2) ℤ) 1 1 at hd
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hc, hd]
  <;> ring

theorem tp11_same_row_translation (g h : SL(2, ℤ))
    (hr : tp11_modular_lower_row g = tp11_modular_lower_row h) :
    ∃ n : ℤ, ∀ z : ℍ, g • z = ModularGroup.T ^ n • (h • z) := by
  obtain ⟨n, hn⟩ := ModularGroup.exists_eq_T_zpow_of_c_eq_zero
    (tp11_same_row_relative_c_zero g h hr)
  refine ⟨n, fun z => ?_⟩
  have hh := hn (h • z)
  calc
    g • z = (g * h⁻¹ * h) • z := by rw [mul_assoc, inv_mul_cancel, mul_one]
    _ = (g * h⁻¹) • (h • z) := by
      exact MulAction.mul_smul (g * h⁻¹) h z
    _ = ModularGroup.T ^ n • (h • z) := hh

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open Wariorge.BalancedPoincare Wariorge.SpinfulSpectralTests
open scoped MatrixGroups

theorem tp11_signed_row_translation (g h : SL(2, ℤ))
    (hr : tp11_modular_lower_row g = tp11_modular_lower_row h ∨
      tp11_modular_lower_row g = tp11_modular_lower_row (-h)) :
    ∃ n : ℤ, ∀ z : ℍ, g • z = ModularGroup.T ^ n • (h • z) := by
  rcases hr with hr | hr
  · exact tp11_same_row_translation g h hr
  · obtain ⟨n, hn⟩ := tp11_same_row_translation g (-h) hr
    exact ⟨n, fun z => by simpa only [SL_neg_smul] using hn z⟩

def tp11_upper_torus (z : ℍ) : Torus := ⟨z.re, z.im, z.im_pos⟩

theorem tp11_integer_translation_phase (z : ℍ) (n j : ℤ) :
    rowPhase (tp11_upper_torus (ModularGroup.T ^ n • z)) j =
      rowPhase (tp11_upper_torus z) j := by
  unfold rowPhase energyReading phase beta tp11_upper_torus
  simp only [ModularGroup.re_T_zpow_smul, ModularGroup.im_T_zpow_smul]
  have hp : 2 * Real.pi * (z.re + (n : ℝ)) * (j : ℝ) =
      2 * Real.pi * z.re * (j : ℝ) + ((j * n : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [hp, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem tp11_S_phase_reindex (g h : SL(2, ℤ)) (z : ℍ) (j : ℤ)
    (hr : tp11_modular_lower_row (g * ModularGroup.S) = tp11_modular_lower_row h ∨
      tp11_modular_lower_row (g * ModularGroup.S) = tp11_modular_lower_row (-h)) :
    rowPhase (tp11_upper_torus (g • (ModularGroup.S • z))) j =
      rowPhase (tp11_upper_torus (h • z)) j := by
  obtain ⟨n, hn⟩ := tp11_signed_row_translation (g * ModularGroup.S) h hr
  calc
    _ = rowPhase (tp11_upper_torus ((g * ModularGroup.S) • z)) j := by
      rw [MulAction.mul_smul]
    _ = rowPhase (tp11_upper_torus (ModularGroup.T ^ n • (h • z))) j := by rw [hn z]
    _ = _ := tp11_integer_translation_phase (h • z) n j

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open Wariorge.BalancedPoincare Wariorge.SpinfulSpectralTests
open scoped MatrixGroups

def tp11_rowSign (p : ℤ × ℤ) : ℤ × ℤ := (-p.1, -p.2)

def tp11_signedRowSetoid : Setoid (ℤ × ℤ) where
  r p q := p = q ∨ p = tp11_rowSign q
  iseqv := {
    refl := fun p => Or.inl rfl
    symm := by
      intro p q h
      rcases h with h | h
      · exact Or.inl h.symm
      · right
        rw [h]
        cases q
        simp [tp11_rowSign]
    trans := by
      intro p q r hp hq
      rcases hp with hp | hp <;> rcases hq with hq | hq
      · exact Or.inl (hp.trans hq)
      · exact Or.inr (hp.trans hq)
      · exact Or.inr (hp.trans (congrArg tp11_rowSign hq))
      · left
        rw [hp, hq]
        cases r
        simp [tp11_rowSign] }

theorem tp11_S_sign_compatible (p q : ℤ × ℤ)
    (h : tp11_signedRowSetoid.r p q) :
    tp11_signedRowSetoid.r (tp11_S_lower_row p) (tp11_S_lower_row q) := by
  change p = q ∨ p = tp11_rowSign q at h
  change tp11_S_lower_row p = tp11_S_lower_row q ∨
    tp11_S_lower_row p = tp11_rowSign (tp11_S_lower_row q)
  rcases h with h | h
  · exact Or.inl (congrArg tp11_S_lower_row h)
  · right
    rw [h]
    cases q
    simp [tp11_S_lower_row, tp11_rowSign]

def tp11_signedRowS : Quotient tp11_signedRowSetoid → Quotient tp11_signedRowSetoid :=
  Quotient.map tp11_S_lower_row tp11_S_sign_compatible

theorem tp11_signedRowS_involution :
    Function.Involutive tp11_signedRowS := by
  intro q
  induction q using Quotient.inductionOn with
  | _ p =>
    apply Quotient.sound
    change tp11_S_lower_row (tp11_S_lower_row p) = p ∨
      tp11_S_lower_row (tp11_S_lower_row p) = tp11_rowSign p
    right
    cases p
    simp [tp11_S_lower_row, tp11_rowSign]

def tp11_signedRowSEquiv : Quotient tp11_signedRowSetoid ≃ Quotient tp11_signedRowSetoid :=
  ⟨tp11_signedRowS, tp11_signedRowS, tp11_signedRowS_involution,
    tp11_signedRowS_involution⟩

def tp11_primitiveClass : Set (Quotient tp11_signedRowSetoid) :=
  Set.range (fun g : SL(2, ℤ) => Quotient.mk tp11_signedRowSetoid (tp11_modular_lower_row g))

theorem tp11_primitiveClass_S (q : Quotient tp11_signedRowSetoid)
    (hq : q ∈ tp11_primitiveClass) :
    tp11_signedRowS q ∈ tp11_primitiveClass := by
  obtain ⟨g, rfl⟩ := hq
  refine ⟨g * ModularGroup.S, ?_⟩
  change Quotient.mk tp11_signedRowSetoid (tp11_modular_lower_row (g * ModularGroup.S)) =
    Quotient.mk tp11_signedRowSetoid (tp11_S_lower_row (tp11_modular_lower_row g))
  rw [tp11_S_lower_row_right_mul]

def tp11_primitiveClassSEquiv : tp11_primitiveClass ≃ tp11_primitiveClass where
  toFun q := ⟨tp11_signedRowS q.val, tp11_primitiveClass_S q.val q.property⟩
  invFun q := ⟨tp11_signedRowS q.val, tp11_primitiveClass_S q.val q.property⟩
  left_inv q := Subtype.ext (tp11_signedRowS_involution q.val)
  right_inv q := Subtype.ext (tp11_signedRowS_involution q.val)

theorem tp11_primitiveClass_global_reindex (F : tp11_primitiveClass → ℂ)
    (hF : Summable F) :
    (∑' q, F (tp11_primitiveClassSEquiv q)) = ∑' q, F q :=
  (tp10_classical_coset_rules tp11_primitiveClass).permutation_sum
    tp11_primitiveClassSEquiv F hF

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open Wariorge.BalancedPoincare Wariorge.SpinfulSpectralTests
open scoped MatrixGroups

def tp11_cosetRep (q : tp11_primitiveClass) : SL(2, ℤ) :=
  Classical.choose q.property

theorem tp11_cosetRep_spec (q : tp11_primitiveClass) :
    Quotient.mk tp11_signedRowSetoid (tp11_modular_lower_row (tp11_cosetRep q)) =
      q.val := Classical.choose_spec q.property

theorem tp11_cosetRep_row_injective :
    Function.Injective (fun q : tp11_primitiveClass =>
      tp11_modular_lower_row (tp11_cosetRep q)) := by
  intro q r h
  apply Subtype.ext
  calc
    q.val = Quotient.mk tp11_signedRowSetoid
        (tp11_modular_lower_row (tp11_cosetRep q)) :=
      (tp11_cosetRep_spec q).symm
    _ = Quotient.mk tp11_signedRowSetoid
        (tp11_modular_lower_row (tp11_cosetRep r)) := congrArg _ h
    _ = r.val := tp11_cosetRep_spec r

theorem tp11_cosetRep_row_nonzero (q : tp11_primitiveClass) :
    tp11_modular_lower_row (tp11_cosetRep q) ≠ (0,0) := by
  intro h
  have hc := tp11_modular_lower_row_coprime (tp11_cosetRep q)
  rw [h] at hc
  norm_num [IsCoprime] at hc

def tp11_torus_upper (t : Torus) : ℍ :=
  ⟨Complex.mk t.x t.y, t.hy⟩

theorem tp11_actual_image_height (g : SL(2, ℤ)) (t : Torus) :
    (tp11_upper_torus (g • tp11_torus_upper t)).y =
      t.y / denominator t (tp11_modular_lower_row g) := by
  change (g • tp11_torus_upper t).im = _
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply]
  congr 1
  simp [tp11_torus_upper, tp11_modular_lower_row, denominator,
    Complex.normSq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  <;> ring

def tp11_actualCosetGeometry : CosetGeometry tp11_primitiveClass where
  row q := tp11_modular_lower_row (tp11_cosetRep q)
  row_injective := tp11_cosetRep_row_injective
  row_nonzero := tp11_cosetRep_row_nonzero
  image q t := tp11_upper_torus (tp11_cosetRep q • tp11_torus_upper t)
  image_height q t := tp11_actual_image_height (tp11_cosetRep q) t

theorem tp11_cosetRep_S_relation (q : tp11_primitiveClass) :
    tp11_modular_lower_row (tp11_cosetRep q * ModularGroup.S) =
      tp11_modular_lower_row (tp11_cosetRep (tp11_primitiveClassSEquiv q)) ∨
    tp11_modular_lower_row (tp11_cosetRep q * ModularGroup.S) =
      tp11_modular_lower_row (-tp11_cosetRep (tp11_primitiveClassSEquiv q)) := by
  have h : Quotient.mk tp11_signedRowSetoid
      (tp11_modular_lower_row (tp11_cosetRep q * ModularGroup.S)) =
      Quotient.mk tp11_signedRowSetoid
        (tp11_modular_lower_row (tp11_cosetRep (tp11_primitiveClassSEquiv q))) := by
    rw [tp11_cosetRep_spec, tp11_S_lower_row_right_mul]
    change tp11_signedRowS (Quotient.mk tp11_signedRowSetoid
      (tp11_modular_lower_row (tp11_cosetRep q))) = tp11_signedRowS q.val
    rw [tp11_cosetRep_spec]
  have hh := Quotient.exact h
  change _ = _ ∨ _ = tp11_rowSign _ at hh
  simpa [tp11_rowSign, tp11_modular_lower_row] using hh

theorem tp11_actual_poincare_S (σ : CompactIntegral) (j : ℤ) (z : ℍ) :
    poincare tp11_actualCosetGeometry σ j (tp11_upper_torus (ModularGroup.S • z)) =
      poincare tp11_actualCosetGeometry σ j (tp11_upper_torus z) := by
  apply poincare_invariant tp10_exp_remainder_proved tp11_actualCosetGeometry
    (tp10_classical_coset_rules tp11_primitiveClass) σ j
    (tp11_upper_torus z) (tp11_upper_torus (ModularGroup.S • z))
    tp11_primitiveClassSEquiv
  · intro q
    obtain ⟨n, hn⟩ := tp11_signed_row_translation
      (tp11_cosetRep q * ModularGroup.S)
      (tp11_cosetRep (tp11_primitiveClassSEquiv q)) (tp11_cosetRep_S_relation q)
    change (tp11_cosetRep q • (ModularGroup.S • z)).im =
      (tp11_cosetRep (tp11_primitiveClassSEquiv q) • z).im
    rw [← MulAction.mul_smul, hn z, ModularGroup.im_T_zpow_smul]
  · intro q
    exact tp11_S_phase_reindex (tp11_cosetRep q)
      (tp11_cosetRep (tp11_primitiveClassSEquiv q)) z j (tp11_cosetRep_S_relation q)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory

-- Appendix D.7: both chiral Gaussian factors, with complex frequency.
theorem tp12_chiral_gaussian (y x : ℝ) (hy : 0 < y) (t : ℂ) :
    (∫ u : ℝ, Complex.exp (Complex.I * t * u) *
      Complex.exp (-(Real.pi : ℂ) * Complex.mk y x * (u : ℂ)^2)) =
    ((Real.pi : ℂ) / ((Real.pi : ℂ) * Complex.mk y x)) ^ (1 / 2 : ℂ) *
      Complex.exp (-t^2 / (4 * ((Real.pi : ℂ) * Complex.mk y x))) := by
  have hb : 0 < ((Real.pi : ℂ) * Complex.mk y x).re := by
    simpa [Complex.mul_re] using mul_pos Real.pi_pos hy
  simpa only [neg_mul] using (fourierIntegral_gaussian hb t)

theorem tp12_chiral_gaussian_integrable (y x : ℝ) (hy : 0 < y) (t : ℂ) :
    Integrable (fun u : ℝ => Complex.exp (Complex.I * t * u) *
      Complex.exp (-(Real.pi : ℂ) * Complex.mk y x * (u : ℂ)^2)) := by
  have hb : 0 < ((Real.pi : ℂ) * Complex.mk y x).re := by
    simpa [Complex.mul_re] using mul_pos Real.pi_pos hy
  have h := integrable_cexp_quadratic hb (Complex.I * t) 0
  convert h using 1
  ext u
  rw [← Complex.exp_add]
  congr 1
  ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory

def tp12_gaussFactor (y x : ℝ) (t : ℂ) (u : ℝ) : ℂ :=
  Complex.exp (Complex.I * t * u) *
    Complex.exp (-(Real.pi : ℂ) * Complex.mk y x * (u : ℂ)^2)

def tp12_gaussValue (y x : ℝ) (t : ℂ) : ℂ :=
  ((Real.pi : ℂ) / ((Real.pi : ℂ) * Complex.mk y x)) ^ (1 / 2 : ℂ) *
    Complex.exp (-t^2 / (4 * ((Real.pi : ℂ) * Complex.mk y x)))

theorem tp12_gaussFactor_integrable (y x : ℝ) (hy : 0 < y) (t : ℂ) :
    Integrable (tp12_gaussFactor y x t) :=
  tp12_chiral_gaussian_integrable y x hy t

theorem tp12_gaussFactor_integral (y x : ℝ) (hy : 0 < y) (t : ℂ) :
    (∫ u : ℝ, tp12_gaussFactor y x t u) = tp12_gaussValue y x t :=
  tp12_chiral_gaussian y x hy t

-- Balanced two-chiral integral, before simplifying the Gaussian prefactors.
theorem tp12_balanced_gaussian_iterated (y x : ℝ) (hy : 0 < y) (a b : ℂ) :
    (∫ u : ℝ, ∫ v : ℝ,
      (tp12_gaussFactor y (-x) a u * tp12_gaussFactor y x b v -
       tp12_gaussFactor y (-x) 0 u * tp12_gaussFactor y x 0 v)) =
    tp12_gaussValue y (-x) a * tp12_gaussValue y x b -
      tp12_gaussValue y (-x) 0 * tp12_gaussValue y x 0 := by
  have h (u : ℝ) :
      (∫ v : ℝ,
        (tp12_gaussFactor y (-x) a u * tp12_gaussFactor y x b v -
         tp12_gaussFactor y (-x) 0 u * tp12_gaussFactor y x 0 v)) =
      tp12_gaussFactor y (-x) a u * tp12_gaussValue y x b -
        tp12_gaussFactor y (-x) 0 u * tp12_gaussValue y x 0 := by
    rw [integral_sub ((tp12_gaussFactor_integrable y x hy b).const_mul _)
      ((tp12_gaussFactor_integrable y x hy 0).const_mul _)]
    rw [integral_const_mul, integral_const_mul,
      tp12_gaussFactor_integral y x hy b, tp12_gaussFactor_integral y x hy 0]
  simp_rw [h]
  rw [integral_sub ((tp12_gaussFactor_integrable y (-x) hy a).mul_const _)
    ((tp12_gaussFactor_integrable y (-x) hy 0).mul_const _)]
  rw [integral_mul_const, integral_mul_const,
    tp12_gaussFactor_integral y (-x) hy a, tp12_gaussFactor_integral y (-x) hy 0]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory

def tp12_chiralFrequency (m : ℝ) (w : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ) / (m : ℂ)) * (w : ℂ) ^ (1 / 2 : ℂ)

theorem tp12_complex_half_power_sq (w : ℂ) :
    (w ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = w := by
  rw [← Complex.cpow_nat_mul]
  norm_num

theorem tp12_chiralFrequency_sq (m w : ℝ) :
    tp12_chiralFrequency m w ^ (2 : ℕ) =
      (2 * (Real.pi : ℂ) / (m : ℂ)) ^ (2 : ℕ) * (w : ℂ) := by
  rw [tp12_chiralFrequency, mul_pow, tp12_complex_half_power_sq]

theorem tp12_chiral_denominator_ne (y x : ℝ) (hy : 0 < y) :
    Complex.mk y x ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  change y = 0 at h'
  exact hy.ne' h'

theorem tp12_chiral_exponent (m y x w : ℝ) (hm : m ≠ 0) (hy : 0 < y) :
    -(tp12_chiralFrequency m w)^2 /
      (4 * ((Real.pi : ℂ) * Complex.mk y x)) =
    -(Real.pi : ℂ) * (w : ℂ) / ((m : ℂ)^2 * Complex.mk y x) := by
  rw [tp12_chiralFrequency_sq]
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hd := tp12_chiral_denominator_ne y x hy
  field_simp [hm', hp, hd] <;> ring

theorem tp12_gaussian_prefactor_sq (y x : ℝ) (hy : 0 < y) :
    (((Real.pi : ℂ) / ((Real.pi : ℂ) * Complex.mk y x)) ^
      (1 / 2 : ℂ)) ^ (2 : ℕ) = (Complex.mk y x)⁻¹ := by
  rw [tp12_complex_half_power_sq]
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hd := tp12_chiral_denominator_ne y x hy
  field_simp [hp, hd]

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

/-!
Gate C (Tower P. XII-B), revision R01.
The scalar part of the physical modular-invariant filler is exactly
K times the constant reduced partition function.  This is a direct
specialization of the already compiler-certified Gaussian identity,
not a new analytic assumption.  The full radius-average and seed
domination remain separate obligations.
-/

theorem tp12b_scalar_filler_gaussian_K (K : ℕ) (y : ℝ) (hy : 0 < y) :
    (K : ℝ) * (2 * Real.sqrt (2 * y) *
      (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(2 * Real.pi * y) * u ^ 2)
        ∂MeasureTheory.volume)) = (K : ℝ) := by
  rw [tp11_emb02_scalar_constant_gaussian y hy]
  ring

theorem tp12b_scalar_filler_density_pos (K : ℕ) (hK : 0 < K) :
    0 < (K : ℝ) * (2 * Real.sqrt 2) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  exact mul_pos hKr (by positivity)

end
end WP14.Terminal



namespace WP14.Terminal
noncomputable section

/-!
Gate C (Tower P. XII-B), revision R02.
Quantitative preliminary components of the manuscript's exterior positivity
argument (3.22)--(3.26). The first theorem proves that the chosen
light-seed growth lies strictly between the leading half-vacuum rate and
the full vacuum rate. The second gives an explicit finite cutoff beyond
which a slower exponential cannot cancel more than half the leading
positive exponential. Neither statement assumes physical positivity of
the full balanced relative density; the remaining strip/vacuum-image
and uniform tail estimates are separate Gate C obligations.
-/

theorem tp12b_growth_rate_hierarchy (a bmin bmax : ℝ)
    (ha : 0 < a) (hmin : a / 4 < bmin)
    (horder : bmin ≤ bmax) (hmax : bmax < a) :
    (2 * Real.pi * Real.sqrt a) / 2 <
        2 * Real.pi * Real.sqrt bmin ∧
      2 * Real.pi * Real.sqrt bmin ≤
        2 * Real.pi * Real.sqrt bmax ∧
      2 * Real.pi * Real.sqrt bmax <
        2 * Real.pi * Real.sqrt a := by
  have hbmin : 0 < bmin := by linarith
  have hbmax : 0 < bmax := lt_of_lt_of_le hbmin horder
  have hra : 0 ≤ Real.sqrt a := Real.sqrt_nonneg _
  have hrmin : 0 ≤ Real.sqrt bmin := Real.sqrt_nonneg _
  have hrmax : 0 ≤ Real.sqrt bmax := Real.sqrt_nonneg _
  have hsa : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha.le
  have hsmin : (Real.sqrt bmin) ^ 2 = bmin := Real.sq_sqrt hbmin.le
  have hsmax : (Real.sqrt bmax) ^ 2 = bmax := Real.sq_sqrt hbmax.le
  have hhalf : Real.sqrt a / 2 < Real.sqrt bmin := by nlinarith
  have hupper : Real.sqrt bmax < Real.sqrt a := by nlinarith
  have hpi : 0 < 2 * Real.pi := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have h := mul_lt_mul_of_pos_left hhalf hpi
    nlinarith
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt horder) hpi.le
  · exact mul_lt_mul_of_pos_left hupper hpi

theorem tp12b_eventual_exponential_margin
    (C D α β L : ℝ) (hC : 0 < C) (hD : 0 < D)
    (hgap : β < α)
    (hL : max 0 (Real.log (2 * D / C) / (α - β)) ≤ L) :
    C / 2 * Real.exp (α * L) ≤
      C * Real.exp (α * L) - D * Real.exp (β * L) := by
  have hrate : 0 < α - β := sub_pos.mpr hgap
  have hratio : 0 < 2 * D / C := by positivity
  have hcut : Real.log (2 * D / C) / (α - β) ≤ L :=
    le_trans (le_max_right _ _) hL
  have hlog : Real.log (2 * D / C) ≤ (α - β) * L := by
    have h := (div_le_iff₀ hrate).mp hcut
    nlinarith
  have hbound : 2 * D / C ≤ Real.exp ((α - β) * L) := by
    calc
      2 * D / C = Real.exp (Real.log (2 * D / C)) :=
        (Real.exp_log hratio).symm
      _ ≤ Real.exp ((α - β) * L) := (Real.exp_le_exp).mpr hlog
  have hscaled : 2 * D ≤ C * Real.exp ((α - β) * L) := by
    have h := (div_le_iff₀ hC).mp hbound
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right hscaled
    (le_of_lt (Real.exp_pos (β * L)))
  have hexp : Real.exp (α * L) =
      Real.exp ((α - β) * L) * Real.exp (β * L) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  nlinarith

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

-- Appendix G (G.4): exact factorization of the vacuum chiral difference.
theorem tp12b_vacuum_chiral_factor (A B x : ℝ) :
    (Real.exp (A*x) + Real.exp (-A*x))/2 -
      (Real.exp (B*x) + Real.exp (-B*x))/2 =
    (1-Real.exp (-(A-B)*x)) *
      (1-Real.exp (-(A+B)*x)) * Real.exp (A*x)/2 := by
  have h1 : Real.exp (-(A-B)*x) * Real.exp (A*x) =
      Real.exp (B*x) := by rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-(A+B)*x) * Real.exp (A*x) =
      Real.exp (-B*x) := by rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (-(A-B)*x) * Real.exp (-(A+B)*x) *
      Real.exp (A*x) = Real.exp (-A*x) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc
    _ = (Real.exp (A*x) + Real.exp (-A*x) -
        Real.exp (B*x) - Real.exp (-B*x)) / 2 := by ring
    _ = (Real.exp (A*x) + Real.exp (-(A-B)*x) *
          Real.exp (-(A+B)*x) * Real.exp (A*x) -
        Real.exp (-(A-B)*x) * Real.exp (A*x) -
        Real.exp (-(A+B)*x) * Real.exp (A*x)) / 2 := by
          rw [h1, h2, h3]
    _ = (1-Real.exp (-(A-B)*x)) *
        (1-Real.exp (-(A+B)*x)) * Real.exp (A*x)/2 := by ring

def tp12b_vacuumCoefficient (A B δ : ℝ) : ℝ :=
  (1-Real.exp (-(A-B)*δ)) * (1-Real.exp (-(A+B)*δ))/2

theorem tp12b_vacuumCoefficient_pos (A B δ : ℝ)
    (hB : 0 ≤ B) (hAB : B < A) (hδ : 0 < δ) :
    0 < tp12b_vacuumCoefficient A B δ := by
  have h1 : Real.exp (-(A-B)*δ) < 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_lt_exp.mpr
    exact mul_neg_of_neg_of_pos (by linarith) hδ
  have h2 : Real.exp (-(A+B)*δ) < 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_lt_exp.mpr
    exact mul_neg_of_neg_of_pos (by linarith) hδ
  unfold tp12b_vacuumCoefficient
  exact div_pos (mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)) (by norm_num)

theorem tp12b_vacuum_chiral_lower (A B δ x : ℝ)
    (hB : 0 ≤ B) (hAB : B < A) (hδ : 0 < δ) (hx : δ ≤ x) :
    tp12b_vacuumCoefficient A B δ * Real.exp (A*x) ≤
    (Real.exp (A*x) + Real.exp (-A*x))/2 -
      (Real.exp (B*x) + Real.exp (-B*x))/2 := by
  have h1 : Real.exp (-(A-B)*x) ≤ Real.exp (-(A-B)*δ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx (by linarith))
  have h2 : Real.exp (-(A+B)*x) ≤ Real.exp (-(A+B)*δ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx (by linarith))
  have h3 : 0 ≤ 1-Real.exp (-(A-B)*δ) := by
    have h : Real.exp (-(A-B)*δ) ≤ Real.exp 0 :=
      Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
    rw [Real.exp_zero] at h
    linarith
  have h4 : 0 ≤ 1-Real.exp (-(A+B)*x) := by
    have h : Real.exp (-(A+B)*x) ≤ Real.exp 0 :=
      Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hδ.le.trans hx))
    rw [Real.exp_zero] at h
    linarith
  have hleft : 1-Real.exp (-(A-B)*δ) ≤
      1-Real.exp (-(A-B)*x) := sub_le_sub_left h1 1
  have hright : 1-Real.exp (-(A+B)*δ) ≤
      1-Real.exp (-(A+B)*x) := sub_le_sub_left h2 1
  have hright_nonneg : 0 ≤ 1-Real.exp (-(A+B)*δ) := by
    have hp := tp12b_vacuumCoefficient_pos A B δ hB hAB hδ
    have hexp : Real.exp (-(A+B)*δ) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (mul_neg_of_neg_of_pos (by linarith) hδ)
    linarith
  have hprod :
      (1-Real.exp (-(A-B)*δ)) * (1-Real.exp (-(A+B)*δ)) ≤
      (1-Real.exp (-(A-B)*x)) * (1-Real.exp (-(A+B)*x)) := by
    calc
      _ ≤ (1-Real.exp (-(A-B)*x)) * (1-Real.exp (-(A+B)*δ)) :=
        mul_le_mul_of_nonneg_right hleft hright_nonneg
      _ ≤ (1-Real.exp (-(A-B)*x)) * (1-Real.exp (-(A+B)*x)) := by
        apply mul_le_mul_of_nonneg_left hright
        have hh : Real.exp (-(A-B)*x) ≤ 1 := by
          rw [← Real.exp_zero]
          apply Real.exp_le_exp.mpr
          have hx0 : 0 ≤ x := le_trans hδ.le hx
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hx0
        linarith
  have hh := mul_le_mul_of_nonneg_right hprod (Real.exp_pos (A*x)).le
  rw [tp12b_vacuum_chiral_factor]
  unfold tp12b_vacuumCoefficient
  linarith

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

-- Appendix G: first light-primary image, with the opposite chiral factor
-- bounded below by one half in the threshold strip.
theorem tp12b_light_first_image_lower (r X q : ℝ) (hq : 1/2 ≤ q) :
    Real.exp (r*X)/2 - 2 ≤
      2 * ((Real.exp (r*X) + Real.exp (-(r*X)))/2 * q - 1) := by
  have hp : 0 ≤ (Real.exp (r*X) + Real.exp (-(r*X)))/2 := by positivity
  have h := mul_le_mul_of_nonneg_left hq hp
  have he := Real.exp_pos (-(r*X))
  linarith

theorem tp12b_strip_cos_lower (θ : ℝ) (hθ : |θ| ≤ Real.pi/3) :
    1/2 ≤ Real.cos θ := by
  have hp := Real.pi_pos
  have h := Real.strictAntiOn_cos.antitoneOn
    (show |θ| ∈ Set.Icc (0 : ℝ) Real.pi from ⟨abs_nonneg _, by linarith⟩)
    (show Real.pi/3 ∈ Set.Icc (0 : ℝ) Real.pi from ⟨by linarith, by linarith⟩) hθ
  rw [Real.cos_pi_div_three, Real.cos_abs] at h
  exact h

theorem tp12b_strip_light_uniform (r r0 X v δ q : ℝ)
    (hr0 : 0 ≤ r0) (hr : r0 ≤ r) (hX : 0 ≤ X)
    (hv : v ≤ δ) (hq : 1/2 ≤ q) :
    Real.exp (-r0*δ)/2 * Real.exp (r0*(X+v)) - 2 ≤
      2 * ((Real.exp (r*X) + Real.exp (-(r*X)))/2 * q - 1) := by
  have harg : -r0*δ + r0*(X+v) ≤ r*X := by
    have h1 := mul_le_mul_of_nonneg_left hv hr0
    have h2 := mul_le_mul_of_nonneg_right hr hX
    linarith
  have he := Real.exp_le_exp.mpr harg
  rw [Real.exp_add] at he
  have h := tp12b_light_first_image_lower r X q hq
  calc
    _ ≤ Real.exp (r*X)/2 - 2 := by linarith
    _ ≤ _ := h

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

-- Appendix G (G.5), the full first vacuum image outside the strip.
theorem tp12b_vacuum_first_image_lower (A B δ X v : ℝ)
    (hB : 0 ≤ B) (hAB : B < A) (hδ : 0 < δ)
    (hX : δ ≤ X) (hv : δ ≤ v) :
    2 * (tp12b_vacuumCoefficient A B δ)^2 * Real.exp (A*(X+v)) ≤
    2 * (((Real.exp (A*X)+Real.exp (-A*X))/2) -
         ((Real.exp (B*X)+Real.exp (-B*X))/2)) *
        (((Real.exp (A*v)+Real.exp (-A*v))/2) -
         ((Real.exp (B*v)+Real.exp (-B*v))/2)) := by
  have hc := tp12b_vacuumCoefficient_pos A B δ hB hAB hδ
  have hx := tp12b_vacuum_chiral_lower A B δ X hB hAB hδ hX
  have hy := tp12b_vacuum_chiral_lower A B δ v hB hAB hδ hv
  have hp : 0 ≤ tp12b_vacuumCoefficient A B δ * Real.exp (A*X) :=
    mul_nonneg hc.le (Real.exp_pos _).le
  have hq : 0 ≤ tp12b_vacuumCoefficient A B δ * Real.exp (A*v) :=
    mul_nonneg hc.le (Real.exp_pos _).le
  have hh := mul_le_mul hx hy hq (hp.trans hx)
  have he : Real.exp (A*(X+v)) = Real.exp (A*X)*Real.exp (A*v) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  nlinarith only [hh]

-- Common coefficient in (G.8), with both region estimates retained.
theorem tp12b_exterior_common_bound (C δ r L v ρ : ℝ)
    (hC : 0 < C)
    (hout : δ ≤ v → C^2 * Real.exp (r*L) ≤ ρ)
    (hin : v ≤ δ → Real.exp (-r*δ)/4 * Real.exp (r*L) ≤ ρ) :
    0 < min (C^2) (Real.exp (-r*δ)/4) ∧
    min (C^2) (Real.exp (-r*δ)/4) * Real.exp (r*L) ≤ ρ := by
  constructor
  · exact lt_min (by positivity) (by positivity)
  · rcases le_total δ v with h | h
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le).trans (hout h)
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le).trans (hin h)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

-- The real cosine branch of the balanced chiral kernel.
theorem tp12b_cos_sub_one_bound (x : ℝ) :
    |Real.cos x - 1| ≤ x^2/2 := by
  have hc := Real.cos_le_one x
  have hs : |Real.sin (x/2)| ≤ |x/2| := Real.abs_sin_le_abs
  have hs2 : (Real.sin (x/2))^2 ≤ (x/2)^2 := by
    calc
      _ = |Real.sin (x/2)|^2 := (sq_abs _).symm
      _ ≤ |x/2|^2 := by gcongr
      _ = _ := sq_abs _
  have hd := Real.cos_two_mul (x/2)
  rw [show 2*(x/2)=x by ring] at hd
  have hpy := Real.sin_sq_add_cos_sq (x/2)
  rw [abs_of_nonpos (sub_nonpos.mpr hc)]
  linarith

-- Exact product subtraction used for the two chiral factors in (3.6).
theorem tp12b_balanced_product_bound (p q A B U : ℝ)
    (hp : |p-1| ≤ A) (hq : |q-1| ≤ B) (hu : |q| ≤ U) :
    |p*q-1| ≤ A*U+B := by
  have ha : 0 ≤ A := (abs_nonneg _).trans hp
  calc
    |p*q-1| = |(p-1)*q+(q-1)| := by congr 1; ring
    _ ≤ |(p-1)*q|+|q-1| := abs_add_le _ _
    _ = |p-1| * |q| + |q-1| := by rw [abs_mul]
    _ ≤ A*U+B := add_le_add (mul_le_mul hp hu (abs_nonneg _) ha) hq

-- Both above-threshold chiral inputs: no exponential loss.
theorem tp12b_balanced_cosine_bound (x y : ℝ) :
    |Real.cos x * Real.cos y - 1| ≤ (x^2+y^2)/2 := by
  have h := tp12b_balanced_product_bound (Real.cos x) (Real.cos y)
    (x^2/2) (y^2/2) 1 (tp12b_cos_sub_one_bound x)
    (tp12b_cos_sub_one_bound y) (abs_le.mpr ⟨Real.neg_one_le_cos y, Real.cos_le_one y⟩)
  linarith

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

-- Hyperbolic chiral factor, written in its exact exponential form.
theorem tp12b_hyperbolic_sub_one_bound (x : ℝ) (hx : 0 ≤ x) :
    |(Real.exp x + Real.exp (-x))/2 - 1| ≤ x^2/2 * Real.exp x := by
  have h₁ : 1 ≤ Real.exp x := by
    simpa using Real.exp_le_exp.mpr hx
  have h₂ : 1 - Real.exp (-x) ≤ x := by
    linarith [Real.add_one_le_exp (-x)]
  have h₃ : 0 ≤ 1 - Real.exp (-x) := by
    have h : Real.exp (-x) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    simpa using sub_nonneg.mpr h
  have h₄ : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h₅ : (1 - Real.exp (-x))^2 ≤ x^2 := by
    nlinarith [mul_nonneg h₃ (sub_nonneg.mpr h₂), mul_nonneg hx (sub_nonneg.mpr h₂)]
  have he : (Real.exp x + Real.exp (-x))/2 - 1 =
      (1 - Real.exp (-x))^2 / 2 * Real.exp x := by
    nlinarith [h₄, congrArg (fun z : ℝ => z * Real.exp (-x)) h₄]
  rw [he, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos x).le

theorem tp12b_hyperbolic_abs_bound (x : ℝ) (hx : 0 ≤ x) :
    |(Real.exp x + Real.exp (-x))/2| ≤ Real.exp x := by
  rw [abs_of_nonneg (by positivity)]
  have h := Real.exp_le_exp.mpr (show -x ≤ x by linarith)
  linarith

theorem tp12b_balanced_hyperbolic_bound (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |((Real.exp x + Real.exp (-x))/2) *
      ((Real.exp y + Real.exp (-y))/2) - 1| ≤
      (x^2+y^2)/2 * Real.exp (x+y) := by
  have h := tp12b_balanced_product_bound _ _ _ _ _
    (tp12b_hyperbolic_sub_one_bound x hx)
    (tp12b_hyperbolic_sub_one_bound y hy)
    (tp12b_hyperbolic_abs_bound y hy)
  have he : 1 ≤ Real.exp x := by simpa using Real.exp_le_exp.mpr hx
  have hh := mul_le_mul_of_nonneg_right he (show 0 ≤ y^2/2 * Real.exp y by positivity)
  rw [Real.exp_add]
  nlinarith only [h, hh]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12b_balanced_mixed_bound (x y : ℝ) (hy : 0 ≤ y) :
    |Real.cos x * ((Real.exp y + Real.exp (-y))/2) - 1| ≤
      (x^2+y^2)/2 * Real.exp y := by
  have h := tp12b_balanced_product_bound _ _ _ _ _
    (tp12b_cos_sub_one_bound x)
    (tp12b_hyperbolic_sub_one_bound y hy)
    (tp12b_hyperbolic_abs_bound y hy)
  linarith only [h, show x^2/2 * Real.exp y + y^2/2 * Real.exp y =
    (x^2+y^2)/2 * Real.exp y by ring]

-- The two branches of the entire cosine in (3.6).
def tp12b_chiralFactor (b : Bool) (x : ℝ) : ℝ :=
  if b then (Real.exp x + Real.exp (-x))/2 else Real.cos x

theorem tp12b_balanced_all_branches (b c : Bool) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |tp12b_chiralFactor b x * tp12b_chiralFactor c y - 1| ≤
      (x^2+y^2)/2 * Real.exp ((if b then x else 0)+(if c then y else 0)) := by
  cases b <;> cases c
  · simpa [tp12b_chiralFactor] using tp12b_balanced_cosine_bound x y
  · simpa [tp12b_chiralFactor] using tp12b_balanced_mixed_bound x y hy
  · simpa [tp12b_chiralFactor, mul_comm, add_comm] using tp12b_balanced_mixed_bound y x hx
  · simpa [tp12b_chiralFactor] using tp12b_balanced_hyperbolic_bound x y hx hy

-- Physical squared frequencies: z±j and E±J in (3.6).
theorem tp12b_physical_frequency_budget (z j E J m C : ℝ)
    (hm : 0 < m) (hp : 0 ≤ E+J) (hn : 0 ≤ E-J)
    (h₁ : |z+j| ≤ C) (h₂ : |z-j| ≤ C) :
    ((2*Real.pi/m * Real.sqrt (|z+j| * (E+J)))^2 +
     (2*Real.pi/m * Real.sqrt (|z-j| * (E-J)))^2)/2 ≤
      4*Real.pi^2*C*E/m^2 := by
  have ha := Real.sq_sqrt (mul_nonneg (abs_nonneg (z+j)) hp)
  have hb := Real.sq_sqrt (mul_nonneg (abs_nonneg (z-j)) hn)
  have h := add_le_add (mul_le_mul_of_nonneg_right h₁ hp)
    (mul_le_mul_of_nonneg_right h₂ hn)
  rw [mul_pow, mul_pow, ha, hb]
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ (2*Real.pi/m)^2 by positivity)
  calc
    _ ≤ (2*Real.pi/m)^2 * (C*(E+J)+C*(E-J))/2 := by linarith only [hh]
    _ = _ := by field_simp; ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

def tp12b_physicalChiral (z e m : ℝ) : ℝ :=
  tp12b_chiralFactor (decide (z < 0))
    (2*Real.pi/m * Real.sqrt (|z| * e))

def tp12b_physicalBalanced (z j E J m : ℝ) : ℝ :=
  tp12b_physicalChiral (z+j) (E+J) m *
  tp12b_physicalChiral (z-j) (E-J) m - 1

theorem tp12b_chiral_growth_budget (z e m B : ℝ)
    (hm : 0 < m) (he : 0 ≤ e) (hB : 0 ≤ B) (hz : -z ≤ B) :
    (if decide (z < 0) then 2*Real.pi/m * Real.sqrt (|z| * e) else 0) ≤
      2*Real.pi/m * Real.sqrt B * Real.sqrt e := by
  by_cases h : z < 0
  · simp only [h, decide_true, Bool.true_eq, if_true]
    rw [abs_of_neg h, Real.sqrt_mul (by linarith : 0 ≤ -z)]
    have hh := Real.sqrt_le_sqrt hz
    calc
      _ = (2*Real.pi/m * Real.sqrt (-z)) * Real.sqrt e := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hh (by positivity)) (Real.sqrt_nonneg _)
  · simp [h]
    positivity

-- Appendix D (D.10), with the actual signed chiral inputs.
theorem tp12b_physical_balanced_bound (z j E J m C B : ℝ)
    (hm : 0 < m) (hp : 0 ≤ E+J) (hn : 0 ≤ E-J)
    (hc₁ : |z+j| ≤ C) (hc₂ : |z-j| ≤ C)
    (hB : 0 ≤ B) (hb₁ : -(z+j) ≤ B) (hb₂ : -(z-j) ≤ B) :
    |tp12b_physicalBalanced z j E J m| ≤
      (4*Real.pi^2*C*E/m^2) *
        Real.exp (2*Real.pi/m * Real.sqrt B *
          (Real.sqrt (E+J)+Real.sqrt (E-J))) := by
  let x := 2*Real.pi/m * Real.sqrt (|z+j| * (E+J))
  let y := 2*Real.pi/m * Real.sqrt (|z-j| * (E-J))
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have h := tp12b_balanced_all_branches (decide (z+j < 0))
    (decide (z-j < 0)) x y hx hy
  have hq : (x^2+y^2)/2 ≤ 4*Real.pi^2*C*E/m^2 :=
    tp12b_physical_frequency_budget z j E J m C hm hp hn hc₁ hc₂
  have h₁ := tp12b_chiral_growth_budget (z+j) (E+J) m B hm hp hB hb₁
  have h₂ := tp12b_chiral_growth_budget (z-j) (E-J) m B hm hn hB hb₂
  have hg : (if decide (z+j < 0) then x else 0) +
      (if decide (z-j < 0) then y else 0) ≤
      2*Real.pi/m * Real.sqrt B * (Real.sqrt (E+J)+Real.sqrt (E-J)) := by
    dsimp [x,y]
    linarith only [h₁,h₂, show 2*Real.pi/m * Real.sqrt B * (Real.sqrt (E+J)+Real.sqrt (E-J)) =
      2*Real.pi/m * Real.sqrt B * Real.sqrt (E+J) +
      2*Real.pi/m * Real.sqrt B * Real.sqrt (E-J) by ring]
  exact h.trans (mul_le_mul hq (Real.exp_le_exp.mpr hg) (Real.exp_pos _).le
    ((show 0 ≤ (x^2+y^2)/2 by positivity).trans hq))

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12b_inverse_square_summable :
    Summable (fun n : ℕ => 1 / ((n : ℝ)+1)^2) := by
  have h := (Real.summable_one_div_nat_add_rpow 1 2).2 (by norm_num)
  simpa [Real.rpow_natCast] using h

theorem tp12b_weighted_image_bound (z j E J m m0 C B S : ℝ)
    (hm0 : 0 < m0) (hm : m0 ≤ m)
    (hp : 0 ≤ E+J) (hn : 0 ≤ E-J)
    (hc₁ : |z+j| ≤ C) (hc₂ : |z-j| ≤ C)
    (hB : 0 ≤ B) (hb₁ : -(z+j) ≤ B) (hb₂ : -(z-j) ≤ B)
    (hS : |S| ≤ m) :
    |2*S/m * tp12b_physicalBalanced z j E J m| ≤
      (8*Real.pi^2*C*E *
        Real.exp (2*Real.pi/m0 * Real.sqrt B *
          (Real.sqrt (E+J)+Real.sqrt (E-J)))) / m^2 := by
  have hm' : 0 < m := lt_of_lt_of_le hm0 hm
  have hC : 0 ≤ C := (abs_nonneg _).trans hc₁
  have hE : 0 ≤ E := by linarith
  have h := tp12b_physical_balanced_bound z j E J m C B hm' hp hn hc₁ hc₂ hB hb₁ hb₂
  have hd : 2*Real.pi/m ≤ 2*Real.pi/m0 :=
    div_le_div_of_nonneg_left (by positivity) hm0 hm
  have hg := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg B))
    (add_nonneg (Real.sqrt_nonneg (E+J)) (Real.sqrt_nonneg (E-J)))
  have hw : |2*S/m| ≤ 2 := by
    rw [abs_div, abs_mul, abs_of_pos hm', abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    apply (div_le_iff₀ hm').2
    linarith
  rw [abs_mul]
  calc
    _ ≤ 2 * |tp12b_physicalBalanced z j E J m| :=
      mul_le_mul_of_nonneg_right hw (abs_nonneg _)
    _ ≤ 2 * ((4*Real.pi^2*C*E/m^2) *
      Real.exp (2*Real.pi/m * Real.sqrt B *
        (Real.sqrt (E+J)+Real.sqrt (E-J)))) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ ≤ 2 * ((4*Real.pi^2*C*E/m^2) *
      Real.exp (2*Real.pi/m0 * Real.sqrt B *
        (Real.sqrt (E+J)+Real.sqrt (E-J)))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hg) (by positivity)) (by norm_num)
    _ = _ := by ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12b_tail_inverse_square_summable (k : ℕ) :
    Summable (fun n : ℕ => 1 / ((n : ℝ)+ (k : ℝ)+1)^2) := by
  apply Summable.of_nonneg_of_le (fun n => by positivity)
    (fun n => ?_) tp12b_inverse_square_summable
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  have hk : 0 ≤ (k : ℝ) := by positivity
  have hn : 0 ≤ (n : ℝ) := by positivity
  nlinarith

theorem tp12b_physical_tail_bound (z j E J C B : ℝ) (k : ℕ)
    (S : ℕ → ℝ)
    (hp : 0 ≤ E+J) (hn : 0 ≤ E-J)
    (hc₁ : |z+j| ≤ C) (hc₂ : |z-j| ≤ C)
    (hB : 0 ≤ B) (hb₁ : -(z+j) ≤ B) (hb₂ : -(z-j) ≤ B)
    (hS : ∀ n : ℕ, |S n| ≤ (n : ℝ)+(k : ℝ)+1) :
    let m0 := (k : ℝ)+1
    let A := 8*Real.pi^2*C*E *
      Real.exp (2*Real.pi/m0 * Real.sqrt B *
        (Real.sqrt (E+J)+Real.sqrt (E-J)))
    let f := fun n : ℕ => 2*S n/((n : ℝ)+(k : ℝ)+1) *
      tp12b_physicalBalanced z j E J ((n : ℝ)+(k : ℝ)+1)
    Summable (fun n => |f n|) ∧ Summable f ∧
      |∑' n, f n| ≤ A * ∑' n : ℕ, 1 / ((n : ℝ)+(k : ℝ)+1)^2 := by
  dsimp only
  let A := 8*Real.pi^2*C*E *
      Real.exp (2*Real.pi/((k : ℝ)+1) * Real.sqrt B *
        (Real.sqrt (E+J)+Real.sqrt (E-J)))
  let f := fun n : ℕ => 2*S n/((n : ℝ)+(k : ℝ)+1) *
      tp12b_physicalBalanced z j E J ((n : ℝ)+(k : ℝ)+1)
  have hC : 0 ≤ C := (abs_nonneg _).trans hc₁
  have hE : 0 ≤ E := by linarith
  have hmaj : ∀ n : ℕ, |f n| ≤ A * (1 / ((n : ℝ)+(k : ℝ)+1)^2) := by
    intro n
    have h := tp12b_weighted_image_bound z j E J
      ((n : ℝ)+(k : ℝ)+1) ((k : ℝ)+1) C B (S n)
      (by positivity) (by
        have hh : 0 ≤ (n : ℝ) := by positivity
        linarith)
      hp hn hc₁ hc₂ hB hb₁ hb₂ (hS n)
    simpa only [f,A,div_eq_mul_inv,one_mul] using h
  have hs := (tp12b_tail_inverse_square_summable k).mul_left A
  have ha : Summable (fun n => |f n|) :=
    Summable.of_nonneg_of_le (fun n => abs_nonneg _) hmaj hs
  have hf : Summable f :=
    Summable.of_norm_bounded _ ha (fun n => by rw [Real.norm_eq_abs])
  refine ⟨ha,hf,?_⟩
  change |∑' n, f n| ≤ A * ∑' n : ℕ, 1 / ((n : ℝ)+(k : ℝ)+1)^2
  calc
    _ ≤ ∑' n, |f n| := by
      simpa only [Real.norm_eq_abs] using
        (norm_tsum_le_tsum_norm (f := f) (by simpa only [Real.norm_eq_abs] using ha))
    _ ≤ ∑' n : ℕ, A * (1 / ((n : ℝ)+(k : ℝ)+1)^2) :=
      ha.tsum_le_tsum hmaj hs
    _ = _ := tsum_mul_left

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

-- Real part of the Kloosterman sum, indexed by invertible residues.
def tp12b_kloosterman (J j : ℤ) (m : ℕ) : ℝ :=
  ∑ d ∈ (Finset.range m).filter (fun d => Nat.Coprime d m),
    Real.cos (2*Real.pi *
      ((J : ℝ)*(d : ℝ)+(j : ℝ)*((Nat.findGreatest
        (fun r => (d*r)%m = 1%m) m : ℕ) : ℝ))/(m : ℝ))

theorem tp12b_kloosterman_bound (J j : ℤ) (m : ℕ) :
    |tp12b_kloosterman J j m| ≤ (m : ℝ) := by
  unfold tp12b_kloosterman
  calc
    _ ≤ ∑ d ∈ (Finset.range m).filter (fun d => Nat.Coprime d m),
      |Real.cos (2*Real.pi *
      ((J : ℝ)*(d : ℝ)+(j : ℝ)*((Nat.findGreatest
        (fun r => (d*r)%m = 1%m) m : ℕ) : ℝ))/(m : ℝ))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ (Finset.range m).filter (fun d => Nat.Coprime d m), (1:ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      exact abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (Finset.card_filter_le (Finset.range m) (fun d => Nat.Coprime d m)).trans_eq (Finset.card_range m)

theorem tp12b_kloosterman_one (J j : ℤ) :
    tp12b_kloosterman J j 1 = 1 := by
  simp [tp12b_kloosterman, Nat.findGreatest, Real.cos_int_mul_two_pi, mul_comm]
  <;> rw [show (j : ℝ) * (Real.pi * 2) = (j : ℝ) * (2 * Real.pi) by ring]
  <;> simp [Real.cos_int_mul_two_pi]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12b_concrete_tail_bound (z E C B : ℝ) (j J : ℤ) (k : ℕ)
    (hp : 0 ≤ E+(J : ℝ)) (hn : 0 ≤ E-(J : ℝ))
    (hc₁ : |z+(j : ℝ)| ≤ C) (hc₂ : |z-(j : ℝ)| ≤ C)
    (hB : 0 ≤ B) (hb₁ : -(z+(j : ℝ)) ≤ B) (hb₂ : -(z-(j : ℝ)) ≤ B) :
    let f := fun n : ℕ =>
      2*tp12b_kloosterman J j (n+k+1)/((n : ℝ)+(k : ℝ)+1) *
      tp12b_physicalBalanced z (j : ℝ) E (J : ℝ) ((n : ℝ)+(k : ℝ)+1)
    Summable (fun n => |f n|) ∧ Summable f ∧
      |∑' n, f n| ≤
        (8*Real.pi^2*C*E *
          Real.exp (2*Real.pi/((k : ℝ)+1) * Real.sqrt B *
            (Real.sqrt (E+(J : ℝ))+Real.sqrt (E-(J : ℝ))))) *
        ∑' n : ℕ, 1 / ((n : ℝ)+(k : ℝ)+1)^2 := by
  exact tp12b_physical_tail_bound z (j : ℝ) E (J : ℝ) C B k
    (fun n => tp12b_kloosterman J j (n+k+1))
    hp hn hc₁ hc₂ hB hb₁ hb₂ (fun n => by
      simpa only [Nat.cast_add, Nat.cast_one] using
        tp12b_kloosterman_bound J j (n+k+1))

theorem tp12b_concrete_first_image (z E : ℝ) (j J : ℤ) :
    2*tp12b_kloosterman J j 1 / 1 *
      tp12b_physicalBalanced z (j : ℝ) E (J : ℝ) 1 =
    2*tp12b_physicalBalanced z (j : ℝ) E (J : ℝ) 1 := by
  rw [tp12b_kloosterman_one]
  ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

def tp12b_higherImage (z E : ℝ) (j J : ℤ) : ℝ :=
  ∑' n : ℕ, 2*tp12b_kloosterman J j (n+1+1)/((n : ℝ)+1+1) *
    tp12b_physicalBalanced z (j : ℝ) E (J : ℝ) ((n : ℝ)+1+1)

theorem tp12b_higherImage_bound (z E C a : ℝ) (j J : ℤ)
    (hp : 0 ≤ E+(J : ℝ)) (hn : 0 ≤ E-(J : ℝ))
    (hc₁ : |z+(j : ℝ)| ≤ C) (hc₂ : |z-(j : ℝ)| ≤ C)
    (ha : 0 ≤ a) (hb₁ : -(z+(j : ℝ)) ≤ a) (hb₂ : -(z-(j : ℝ)) ≤ a) :
    |tp12b_higherImage z E j J| ≤
      (8*Real.pi^2*C*E *
        Real.exp (Real.pi * Real.sqrt a *
          (Real.sqrt (E+(J : ℝ))+Real.sqrt (E-(J : ℝ))))) *
      ∑' n : ℕ, 1 / ((n : ℝ)+1+1)^2 := by
  have h := (tp12b_concrete_tail_bound z E C a j J 1 hp hn hc₁ hc₂ ha hb₁ hb₂).2.2
  simpa [tp12b_higherImage, show 2*Real.pi/((1:ℝ)+1) = Real.pi by ring] using h

-- Finite signed prescribed inputs, including the four vacuum terms.
theorem tp12b_signed_higherImage_bound {ι : Type*} (I : Finset ι)
    (z w : ι → ℝ) (j : ι → ℤ) (J : ℤ) (E C a : ℝ)
    (hp : 0 ≤ E+(J : ℝ)) (hn : 0 ≤ E-(J : ℝ))
    (ha : 0 ≤ a)
    (hc₁ : ∀ i ∈ I, |z i+(j i : ℝ)| ≤ C)
    (hc₂ : ∀ i ∈ I, |z i-(j i : ℝ)| ≤ C)
    (hb₁ : ∀ i ∈ I, -(z i+(j i : ℝ)) ≤ a)
    (hb₂ : ∀ i ∈ I, -(z i-(j i : ℝ)) ≤ a) :
    |∑ i ∈ I, w i * tp12b_higherImage (z i) E (j i) J| ≤
      (∑ i ∈ I, |w i|) *
      ((8*Real.pi^2*C*E *
        Real.exp (Real.pi * Real.sqrt a *
          (Real.sqrt (E+(J : ℝ))+Real.sqrt (E-(J : ℝ))))) *
      ∑' n : ℕ, 1 / ((n : ℝ)+1+1)^2) := by
  let M := (8*Real.pi^2*C*E *
        Real.exp (Real.pi * Real.sqrt a *
          (Real.sqrt (E+(J : ℝ))+Real.sqrt (E-(J : ℝ))))) *
      ∑' n : ℕ, 1 / ((n : ℝ)+1+1)^2
  change |∑ i ∈ I, w i * tp12b_higherImage (z i) E (j i) J| ≤
    (∑ i ∈ I, |w i|) * M
  calc
    _ ≤ ∑ i ∈ I, |w i * tp12b_higherImage (z i) E (j i) J| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ I, |w i| * M := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (tp12b_higherImage_bound (z i) E C a (j i) J hp hn
          (hc₁ i hi) (hc₂ i hi) ha (hb₁ i hi) (hb₂ i hi)) (abs_nonneg _)
    _ = _ := (Finset.sum_mul I (fun i => |w i|) M).symm

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

def tp12b_allImages (z E : ℝ) (j J : ℤ) : ℝ :=
  ∑' n : ℕ, 2*tp12b_kloosterman J j (n+0+1)/((n : ℝ)+0+1) *
    tp12b_physicalBalanced z (j : ℝ) E (J : ℝ) ((n : ℝ)+0+1)

theorem tp12b_balancing_input_budget (j : ℤ) (u : ℝ)
    (hu : 1 ≤ u) (hu' : u ≤ 2) :
    let z := |(j : ℝ)| + u^2
    0 ≤ z+(j : ℝ) ∧ 0 ≤ z-(j : ℝ) ∧
    |z+(j : ℝ)| ≤ 2*|(j : ℝ)|+4 ∧
    |z-(j : ℝ)| ≤ 2*|(j : ℝ)|+4 := by
  dsimp
  have h₁ := le_abs_self (j : ℝ)
  have h₂ := neg_abs_le (j : ℝ)
  have h₃ : 0 ≤ u^2 := sq_nonneg _
  have h₄ : u^2 ≤ 4 := by nlinarith
  have hp : 0 ≤ |(j : ℝ)|+u^2+(j : ℝ) := by linarith
  have hn : 0 ≤ |(j : ℝ)|+u^2-(j : ℝ) := by linarith
  refine ⟨hp, hn, ?_, ?_⟩
  · rw [abs_of_nonneg hp]
    linarith
  · rw [abs_of_nonneg hn]
    linarith

theorem tp12b_balancing_allImages_bound (u E : ℝ) (j J : ℤ)
    (hu : 1 ≤ u) (hu' : u ≤ 2)
    (hp : 0 ≤ E+(J : ℝ)) (hn : 0 ≤ E-(J : ℝ)) :
    |tp12b_allImages (|(j : ℝ)|+u^2) E j J| ≤
      (8*Real.pi^2*(2*|(j : ℝ)|+4)*E) *
      ∑' n : ℕ, 1 / ((n : ℝ)+1)^2 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := tp12b_balancing_input_budget j u hu hu'
  have h := (tp12b_concrete_tail_bound (|(j : ℝ)|+u^2) E
    (2*|(j : ℝ)|+4) 0 j J 0 hp hn h₃ h₄ (le_refl 0)
    (by linarith) (by linarith)).2.2
  simpa [tp12b_allImages] using h

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

def tp12b_balancingDensity (u : ℝ) : ℝ := 6*(u-1)*(2-u)

theorem tp12b_balancingDensity_nonneg (u : ℝ) (hu : u ∈ Icc (1:ℝ) 2) :
    0 ≤ tp12b_balancingDensity u := by
  unfold tp12b_balancingDensity
  exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hu.1))
    (sub_nonneg.mpr hu.2)

theorem tp12b_balancingDensity_integral :
    (∫ u in (1:ℝ)..2, tp12b_balancingDensity u) = 1 := by
  have hd : ∀ u : ℝ, HasDerivAt (fun x : ℝ => -2*x^3+9*x^2-12*x) (tp12b_balancingDensity u) u := by
    intro u
    unfold tp12b_balancingDensity
    convert (((hasDerivAt_id u).pow 3).const_mul (-2:ℝ)).add
      (((hasDerivAt_id u).pow 2).const_mul (9:ℝ)) |>.sub
      ((hasDerivAt_id u).const_mul (12:ℝ)) using 1 <;> simp only [id_eq] <;> ring
  have hc : Continuous tp12b_balancingDensity := by
    unfold tp12b_balancingDensity
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hd x) (hc.intervalIntegrable 1 2)]
  norm_num

theorem tp12b_balancing_integrated_bound (E : ℝ) (j J : ℤ)
    (hp : 0 ≤ E+(J : ℝ)) (hn : 0 ≤ E-(J : ℝ))
    (hi : IntervalIntegrable (fun u : ℝ =>
      tp12b_balancingDensity u * tp12b_allImages (|(j : ℝ)|+u^2) E j J)
      volume 1 2) :
    |∫ u in (1:ℝ)..2,
      tp12b_balancingDensity u * tp12b_allImages (|(j : ℝ)|+u^2) E j J| ≤
      (8*Real.pi^2*(2*|(j : ℝ)|+4)*E) *
      ∑' n : ℕ, 1 / ((n : ℝ)+1)^2 := by
  let M := (8*Real.pi^2*(2*|(j : ℝ)|+4)*E) *
      ∑' n : ℕ, 1 / ((n : ℝ)+1)^2
  let f := fun u : ℝ =>
    tp12b_balancingDensity u * tp12b_allImages (|(j : ℝ)|+u^2) E j J
  have hc : Continuous tp12b_balancingDensity := by
    unfold tp12b_balancingDensity
    fun_prop
  have hg : IntervalIntegrable (fun u => M * tp12b_balancingDensity u) volume 1 2 :=
    (continuous_const.mul hc).intervalIntegrable _ _
  have hb : ∀ u ∈ Icc (1:ℝ) 2, |f u| ≤ M * tp12b_balancingDensity u := by
    intro u hu
    dsimp [f]
    rw [abs_mul, abs_of_nonneg (tp12b_balancingDensity_nonneg u hu), mul_comm M]
    exact mul_le_mul_of_nonneg_left
      (tp12b_balancing_allImages_bound u E j J hu.1 hu.2 hp hn)
      (tp12b_balancingDensity_nonneg u hu)
  have hle : (∫ u in (1:ℝ)..2, |f u|) ≤
      ∫ u in (1:ℝ)..2, M * tp12b_balancingDensity u :=
    intervalIntegral.integral_mono_on (by norm_num) hi.abs hg hb
  have hnorm := intervalIntegral.norm_integral_le_integral_norm
    (f := f) (μ := volume) (a := (1:ℝ)) (b := 2) (by norm_num)
  simp only [Real.norm_eq_abs] at hnorm
  rw [intervalIntegral.integral_const_mul, tp12b_balancingDensity_integral, mul_one] at hle
  exact hnorm.trans hle

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12b_allImages_measurable (E : ℝ) (j J : ℤ)
    (hp : 0 ≤ E+(J : ℝ)) (hn : 0 ≤ E-(J : ℝ)) :
    Measurable (fun u : ℝ => tp12b_allImages (|(j : ℝ)|+u^2) E j J) := by
  let f := fun (n : ℕ) (u : ℝ) =>
    2*tp12b_kloosterman J j (n+0+1)/((n : ℝ)+0+1) *
    tp12b_physicalBalanced (|(j : ℝ)|+u^2) (j : ℝ) E (J : ℝ) ((n : ℝ)+0+1)
  have hf : ∀ n, Measurable (f n) := by
    intro n
    dsimp [f]
    have hplus : ∀ u : ℝ, ¬ (|(j : ℝ)|+u^2+(j : ℝ) < 0) := by
      intro u
      linarith [sq_nonneg u, neg_abs_le (j : ℝ)]
    have hminus : ∀ u : ℝ, ¬ (|(j : ℝ)|+u^2-(j : ℝ) < 0) := by
      intro u
      linarith [sq_nonneg u, le_abs_self (j : ℝ)]
    unfold tp12b_physicalBalanced tp12b_physicalChiral tp12b_chiralFactor
    simp only [hplus, hminus, decide_false, Bool.false_eq_true, if_false]
    fun_prop
  apply measurable_of_tendsto_metrizable
    (f := fun n u => ∑ k ∈ Finset.range n, f k u)
  · intro n
    exact Finset.measurable_sum _ (fun k _ => hf k)
  · rw [tendsto_pi_nhds]
    intro u
    have h := (tp12b_concrete_tail_bound (|(j : ℝ)|+u^2) E
      (2*|(j : ℝ)|+u^2) 0 j J 0 hp hn
      (by rw [abs_of_nonneg (by linarith [sq_nonneg u, neg_abs_le (j : ℝ)])]; linarith [le_abs_self (j : ℝ)])
      (by rw [abs_of_nonneg (by linarith [sq_nonneg u, le_abs_self (j : ℝ)])]; linarith [neg_abs_le (j : ℝ)])
      (le_refl 0)
      (by linarith [sq_nonneg u, neg_abs_le (j : ℝ)])
      (by linarith [sq_nonneg u, le_abs_self (j : ℝ)])).2.1
    simpa only [f, tp12b_allImages, Nat.cast_zero] using h.hasSum.tendsto_sum_nat

theorem tp12b_balancing_integrable (E : ℝ) (j J : ℤ)
    (hp : 0 ≤ E+(J : ℝ)) (hn : 0 ≤ E-(J : ℝ)) :
    IntervalIntegrable (fun u : ℝ =>
      tp12b_balancingDensity u * tp12b_allImages (|(j : ℝ)|+u^2) E j J)
      volume 1 2 := by
  let M := (8*Real.pi^2*(2*|(j : ℝ)|+4)*E) *
      ∑' n : ℕ, 1 / ((n : ℝ)+1)^2
  have hc : Continuous tp12b_balancingDensity := by
    unfold tp12b_balancingDensity
    fun_prop
  have hg : IntervalIntegrable (fun u => M * tp12b_balancingDensity u) volume 1 2 :=
    (continuous_const.mul hc).intervalIntegrable _ _
  have hab : (1:ℝ) ≤ 2 := by norm_num
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
  have hg' := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hg
  apply hg'.mono' (hc.measurable.mul (tp12b_allImages_measurable E j J hp hn)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (1:ℝ)) (b := 2))] with u hu
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tp12b_balancingDensity_nonneg u hu), mul_comm M]
  exact mul_le_mul_of_nonneg_left
    (tp12b_balancing_allImages_bound u E j J hu.1 hu.2 hp hn)
    (tp12b_balancingDensity_nonneg u hu)

theorem tp12b_balancing_integrated_physical (E : ℝ) (j J : ℤ)
    (hp : 0 ≤ E+(J : ℝ)) (hn : 0 ≤ E-(J : ℝ)) :
    |∫ u in (1:ℝ)..2,
      tp12b_balancingDensity u * tp12b_allImages (|(j : ℝ)|+u^2) E j J| ≤
      (8*Real.pi^2*(2*|(j : ℝ)|+4)*E) *
      ∑' n : ℕ, 1 / ((n : ℝ)+1)^2 :=
  tp12b_balancing_integrated_bound E j J hp hn
    (tp12b_balancing_integrable E j J hp hn)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

def tp12b_balancingImage (E : ℝ) (j J : ℤ) : ℝ :=
  ∫ u in (1:ℝ)..2,
    tp12b_balancingDensity u * tp12b_allImages (|(j : ℝ)|+u^2) E j J

theorem tp12b_signed_balancing_bound {ι : Type*} (I : Finset ι)
    (w : ι → ℝ) (j : ι → ℤ) (E : ℝ) (J : ℤ)
    (hp : 0 ≤ E+(J : ℝ)) (hn : 0 ≤ E-(J : ℝ)) :
    |∑ i ∈ I, w i * tp12b_balancingImage E (j i) J| ≤
      8*Real.pi^2*E * (∑' n : ℕ, 1 / ((n : ℝ)+1)^2) *
      (∑ i ∈ I, |w i| * (2*|(j i : ℝ)|+4)) := by
  let M := 8*Real.pi^2*E * (∑' n : ℕ, 1 / ((n : ℝ)+1)^2)
  change |∑ i ∈ I, w i * tp12b_balancingImage E (j i) J| ≤
    M * (∑ i ∈ I, |w i| * (2*|(j i : ℝ)|+4))
  calc
    _ ≤ ∑ i ∈ I, |w i * tp12b_balancingImage E (j i) J| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ I, M * (|w i| * (2*|(j i : ℝ)|+4)) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      have h := tp12b_balancing_integrated_physical E (j i) J hp hn
      change |tp12b_balancingImage E (j i) J| ≤ _ at h
      calc
        _ ≤ |w i| * ((8*Real.pi^2*(2*|(j i : ℝ)|+4)*E) *
            ∑' n : ℕ, 1 / ((n : ℝ)+1)^2) :=
          mul_le_mul_of_nonneg_left h (abs_nonneg _)
        _ = _ := by dsimp [M]; ring
    _ = _ := (Finset.mul_sum I (fun i => |w i| * (2*|(j i : ℝ)|+4)) M).symm

theorem tp12b_signed_balancing_subtraction_lower {ι : Type*} (I : Finset ι)
    (w : ι → ℝ) (j : ι → ℤ) (E : ℝ) (J : ℤ)
    (hp : 0 ≤ E+(J : ℝ)) (hn : 0 ≤ E-(J : ℝ)) :
    -(8*Real.pi^2*E * (∑' n : ℕ, 1 / ((n : ℝ)+1)^2) *
      (∑ i ∈ I, |w i| * (2*|(j i : ℝ)|+4))) ≤
      -(∑ i ∈ I, w i * tp12b_balancingImage E (j i) J) := by
  have h := tp12b_signed_balancing_bound I w j E J hp hn
  linarith [le_abs_self (∑ i ∈ I, w i * tp12b_balancingImage E (j i) J)]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12b_physical_chiral_abs (z e m a : ℝ)
    (hm : 0 < m) (he : 0 ≤ e) (ha : 0 ≤ a) (hz : -z ≤ a) :
    |tp12b_physicalChiral z e m| ≤
      Real.exp (2*Real.pi/m * Real.sqrt a * Real.sqrt e) := by
  have hx : 0 ≤ 2*Real.pi/m * Real.sqrt (|z| * e) := by positivity
  have hy : 0 ≤ 2*Real.pi/m * Real.sqrt a * Real.sqrt e := by positivity
  have hbudget := tp12b_chiral_growth_budget z e m a hm he ha hz
  by_cases h : z < 0
  · have hd : decide (z < 0) = true := by simp [h]
    simp only [hd, if_true] at hbudget
    unfold tp12b_physicalChiral tp12b_chiralFactor
    simp only [hd, if_true]
    exact (tp12b_hyperbolic_abs_bound _ hx).trans (Real.exp_le_exp.mpr hbudget)
  · have hd : decide (z < 0) = false := by simp [h]
    unfold tp12b_physicalChiral tp12b_chiralFactor
    simp only [hd, Bool.false_eq_true, if_false]
    exact (Real.abs_cos_le_one _).trans (by simpa using Real.exp_le_exp.mpr hy)

theorem tp12b_physical_first_abs (z E a : ℝ) (j J : ℤ)
    (hp : 0 ≤ E+(J : ℝ)) (hn : 0 ≤ E-(J : ℝ))
    (ha : 0 ≤ a) (h₁ : -(z+(j : ℝ)) ≤ a) (h₂ : -(z-(j : ℝ)) ≤ a) :
    |2*tp12b_physicalBalanced z (j : ℝ) E (J : ℝ) 1| ≤
      4*Real.exp (2*Real.pi*Real.sqrt a *
        (Real.sqrt (E+(J : ℝ))+Real.sqrt (E-(J : ℝ)))) := by
  let A := 2*Real.pi*Real.sqrt a*Real.sqrt (E+(J : ℝ))
  let B := 2*Real.pi*Real.sqrt a*Real.sqrt (E-(J : ℝ))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hL := tp12b_physical_chiral_abs (z+(j : ℝ)) (E+(J : ℝ)) 1 a
    (by norm_num) hp ha h₁
  have hR := tp12b_physical_chiral_abs (z-(j : ℝ)) (E-(J : ℝ)) 1 a
    (by norm_num) hn ha h₂
  simp only [div_one] at hL hR
  have hprod : |tp12b_physicalChiral (z+(j : ℝ)) (E+(J : ℝ)) 1 *
      tp12b_physicalChiral (z-(j : ℝ)) (E-(J : ℝ)) 1| ≤ Real.exp (A+B) := by
    rw [abs_mul, Real.exp_add]
    exact mul_le_mul hL hR (abs_nonneg _) (Real.exp_nonneg _)
  have hone : 1 ≤ Real.exp (A+B) := by
    simpa using Real.exp_le_exp.mpr (add_nonneg hA hB)
  have hsub := abs_sub
    (tp12b_physicalChiral (z+(j : ℝ)) (E+(J : ℝ)) 1 *
      tp12b_physicalChiral (z-(j : ℝ)) (E-(J : ℝ)) 1) (1:ℝ)
  rw [abs_one] at hsub
  unfold tp12b_physicalBalanced
  rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have heq : A+B = 2*Real.pi*Real.sqrt a *
      (Real.sqrt (E+(J : ℝ))+Real.sqrt (E-(J : ℝ))) := by dsimp [A,B]; ring
  rw [← heq]
  linarith

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12b_physical_chiral_negative (b x : ℝ)
    (hb : 0 < b) (hx : 0 ≤ x) :
    tp12b_physicalChiral (-b) (x^2) 1 =
      (Real.exp (2*Real.pi*Real.sqrt b*x) +
        Real.exp (-(2*Real.pi*Real.sqrt b*x)))/2 := by
  have h : -b < 0 := by linarith
  have hd : decide (-b < 0) = true := by simp [h]
  unfold tp12b_physicalChiral tp12b_chiralFactor
  simp only [hd, if_true, div_one, abs_neg, abs_of_pos hb]
  rw [Real.sqrt_mul (le_of_lt hb), Real.sqrt_sq hx]
  simp only [mul_assoc]

theorem tp12b_physical_chiral_positive (b x : ℝ)
    (hb : 0 ≤ b) (hx : 0 ≤ x) :
    tp12b_physicalChiral b (x^2) 1 =
      Real.cos (2*Real.pi*Real.sqrt b*x) := by
  have hd : decide (b < 0) = false := by simp [not_lt.mpr hb]
  unfold tp12b_physicalChiral tp12b_chiralFactor
  simp only [hd, Bool.false_eq_true, if_false, div_one, abs_of_nonneg hb]
  rw [Real.sqrt_mul hb, Real.sqrt_sq hx]
  simp only [mul_assoc]

theorem tp12b_physical_light_strip (b c X v : ℝ)
    (hb : 0 < b) (hc : 0 ≤ c) (hX : 0 ≤ X) (hv : 0 ≤ v)
    (hstrip : |2*Real.pi*Real.sqrt c*v| ≤ Real.pi/3) :
    Real.exp (2*Real.pi*Real.sqrt b*X)/2 - 2 ≤
      2*(tp12b_physicalChiral (-b) (X^2) 1 *
        tp12b_physicalChiral c (v^2) 1 - 1) := by
  rw [tp12b_physical_chiral_negative b X hb hX,
    tp12b_physical_chiral_positive c v hc hv]
  exact tp12b_light_first_image_lower (2*Real.pi*Real.sqrt b) X _
    (tp12b_strip_cos_lower _ hstrip)

theorem tp12b_physical_vacuum_product_lower (a b δ X v : ℝ)
    (hb : 0 < b) (hab : b < a) (hδ : 0 < δ)
    (hX : δ ≤ X) (hv : δ ≤ v) :
    2*(tp12b_vacuumCoefficient (2*Real.pi*Real.sqrt a)
      (2*Real.pi*Real.sqrt b) δ)^2 *
      Real.exp (2*Real.pi*Real.sqrt a*(X+v)) ≤
    2*(tp12b_physicalChiral (-a) (X^2) 1 -
       tp12b_physicalChiral (-b) (X^2) 1) *
      (tp12b_physicalChiral (-a) (v^2) 1 -
       tp12b_physicalChiral (-b) (v^2) 1) := by
  have ha : 0 < a := lt_trans hb hab
  have hx : 0 ≤ X := by linarith
  have hy : 0 ≤ v := by linarith
  rw [tp12b_physical_chiral_negative a X ha hx,
    tp12b_physical_chiral_negative b X hb hx,
    tp12b_physical_chiral_negative a v ha hy,
    tp12b_physical_chiral_negative b v hb hy]
  simpa only [neg_mul] using (tp12b_vacuum_first_image_lower
    (2*Real.pi*Real.sqrt a) (2*Real.pi*Real.sqrt b) δ X v
    (by positivity)
    (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (le_of_lt hb) hab)
      (by positivity : 0 < 2*Real.pi)) hδ hX hv)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

def tp12b_vacuumFirst (a b X v : ℝ) : ℝ :=
  2 * ((tp12b_physicalChiral (-a) (X^2) 1 *
        tp12b_physicalChiral (-a) (v^2) 1 - 1) -
       (tp12b_physicalChiral (-b) (X^2) 1 *
        tp12b_physicalChiral (-a) (v^2) 1 - 1) -
       (tp12b_physicalChiral (-a) (X^2) 1 *
        tp12b_physicalChiral (-b) (v^2) 1 - 1) +
       (tp12b_physicalChiral (-b) (X^2) 1 *
        tp12b_physicalChiral (-b) (v^2) 1 - 1))

theorem tp12b_vacuumFirst_factor (a b X v : ℝ) :
    tp12b_vacuumFirst a b X v =
    2*(tp12b_physicalChiral (-a) (X^2) 1 -
       tp12b_physicalChiral (-b) (X^2) 1) *
      (tp12b_physicalChiral (-a) (v^2) 1 -
       tp12b_physicalChiral (-b) (v^2) 1) := by
  unfold tp12b_vacuumFirst
  ring

theorem tp12b_vacuumFirst_exterior (a b δ X v : ℝ)
    (hb : 0 < b) (hab : b < a) (hδ : 0 < δ)
    (hX : δ ≤ X) (hv : δ ≤ v) :
    2*(tp12b_vacuumCoefficient (2*Real.pi*Real.sqrt a)
      (2*Real.pi*Real.sqrt b) δ)^2 *
      Real.exp (2*Real.pi*Real.sqrt a*(X+v)) ≤
    tp12b_vacuumFirst a b X v := by
  rw [tp12b_vacuumFirst_factor]
  exact tp12b_physical_vacuum_product_lower a b δ X v hb hab hδ hX hv

theorem tp12b_physical_chiral_global_lower (z e : ℝ) :
    -1 ≤ tp12b_physicalChiral z e 1 := by
  unfold tp12b_physicalChiral tp12b_chiralFactor
  split
  · have h : 0 ≤ (Real.exp (2*Real.pi/1 * Real.sqrt (|z| * e)) + Real.exp (-(2*Real.pi/1 * Real.sqrt (|z| * e))))/2 := by positivity
    linarith
  · exact Real.neg_one_le_cos _

theorem tp12b_physical_chiral_strip_bounds (z v C : ℝ)
    (hv : 0 ≤ v) (hC : 0 ≤ C) (hz : |z| ≤ C)
    (hs : 2*Real.pi*Real.sqrt C*v ≤ Real.pi/3) :
    1/2 ≤ tp12b_physicalChiral z (v^2) 1 ∧
    tp12b_physicalChiral z (v^2) 1 ≤
      Real.exp (2*Real.pi*Real.sqrt C*v) := by
  have hfreq : 2*Real.pi*Real.sqrt |z| * v ≤ 2*Real.pi*Real.sqrt C*v :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hz) (by positivity)) hv
  have hnon : 0 ≤ 2*Real.pi*Real.sqrt |z| * v := by positivity
  constructor
  · by_cases h : z < 0
    · have heq : tp12b_physicalChiral z (v^2) 1 =
          (Real.exp (2*Real.pi*Real.sqrt (-z)*v) +
            Real.exp (-(2*Real.pi*Real.sqrt (-z)*v)))/2 := by
        simpa only [neg_neg] using (tp12b_physical_chiral_negative (-z) v (by linarith) hv)
      rw [heq]
      have hh : 0 ≤ 2*Real.pi*Real.sqrt (-z)*v := by positivity
      have he : 1 ≤ Real.exp (2*Real.pi*Real.sqrt (-z)*v) := by
        simpa using Real.exp_le_exp.mpr hh
      linarith [Real.exp_pos (-(2*Real.pi*Real.sqrt (-z)*v))]
    · have hz0 : 0 ≤ z := le_of_not_gt h
      rw [tp12b_physical_chiral_positive z v hz0 hv]
      rw [abs_of_nonneg hz0] at hfreq hnon
      exact tp12b_strip_cos_lower _ (by rw [abs_of_nonneg hnon]; exact hfreq.trans hs)
  · have hh := tp12b_physical_chiral_abs z (v^2) 1 C (by norm_num)
      (sq_nonneg _) hC ((neg_le_abs z).trans hz)
    simp only [div_one, Real.sqrt_sq hv] at hh
    exact (le_abs_self _).trans hh

theorem tp12b_physical_first_strip_lower (z w X v C : ℝ)
    (hv : 0 ≤ v) (hC : 0 ≤ C) (hw : |w| ≤ C)
    (hs : 2*Real.pi*Real.sqrt C*v ≤ Real.pi/3) :
    -(2*(Real.exp (2*Real.pi*Real.sqrt C*v)+1)) ≤
      2*(tp12b_physicalChiral z (X^2) 1 *
        tp12b_physicalChiral w (v^2) 1 - 1) := by
  obtain ⟨hl, hu⟩ := tp12b_physical_chiral_strip_bounds w v C hv hC hw hs
  have hq : 0 ≤ tp12b_physicalChiral w (v^2) 1 := by linarith
  have hp := mul_le_mul_of_nonneg_right
    (tp12b_physical_chiral_global_lower z (X^2)) hq
  rw [neg_one_mul] at hp
  linarith

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12b_vacuumFirst_nonneg (a b X v : ℝ)
    (hb : 0 < b) (hab : b < a) (hX : 0 ≤ X) (hv : 0 ≤ v) :
    0 ≤ tp12b_vacuumFirst a b X v := by
  have ha : 0 < a := lt_trans hb hab
  have hrate : 2*Real.pi*Real.sqrt b ≤ 2*Real.pi*Real.sqrt a :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_of_lt hab)) (by positivity)
  have hdiff (x : ℝ) (hx : 0 ≤ x) :
      0 ≤ tp12b_physicalChiral (-a) (x^2) 1 -
        tp12b_physicalChiral (-b) (x^2) 1 := by
    rw [tp12b_physical_chiral_negative a x ha hx,
      tp12b_physical_chiral_negative b x hb hx]
    have h₁ : 0 ≤ (2*Real.pi*Real.sqrt a-2*Real.pi*Real.sqrt b)*x :=
      mul_nonneg (sub_nonneg.mpr hrate) hx
    have h₂ : 0 ≤ (2*Real.pi*Real.sqrt a+2*Real.pi*Real.sqrt b)*x := by positivity
    have h₃ : Real.exp (-((2*Real.pi*Real.sqrt a-2*Real.pi*Real.sqrt b)*x)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      linarith
    have h₄ : Real.exp (-((2*Real.pi*Real.sqrt a+2*Real.pi*Real.sqrt b)*x)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      linarith
    have h := tp12b_vacuum_chiral_factor (2*Real.pi*Real.sqrt a)
      (2*Real.pi*Real.sqrt b) x
    simp only [neg_mul] at h
    rw [h]
    exact div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr h₃)
      (sub_nonneg.mpr h₄)) (Real.exp_nonneg _)) (by norm_num)
  rw [tp12b_vacuumFirst_factor]
  exact mul_nonneg (mul_nonneg (by norm_num) (hdiff X hX)) (hdiff v hv)

def tp12b_primaryFirst (z w X v : ℝ) : ℝ :=
  2*(tp12b_physicalChiral z (X^2) 1 *
     tp12b_physicalChiral w (v^2) 1 - 1)

theorem tp12b_primary_sum_strip {ι : Type*} (I : Finset ι)
    (i₀ : ι) (hi : i₀ ∈ I) (z w n : ι → ℝ) (b X v C : ℝ)
    (hn : ∀ i ∈ I, 0 ≤ n i) (hn₀ : 1 ≤ n i₀)
    (hb : 0 < b) (hX : 0 ≤ X) (hv : 0 ≤ v) (hC : 0 ≤ C)
    (hw : ∀ i ∈ I, |w i| ≤ C)
    (hs : 2*Real.pi*Real.sqrt C*v ≤ Real.pi/3)
    (hz₀ : z i₀ = -b) (hw₀ : 0 ≤ w i₀) :
    Real.exp (2*Real.pi*Real.sqrt b*X)/2 -
      (2*(Real.exp (2*Real.pi*Real.sqrt C*v)+1)) * (∑ i ∈ I, n i) ≤
      ∑ i ∈ I, n i * tp12b_primaryFirst (z i) (w i) X v := by
  classical
  let D := 2*(Real.exp (2*Real.pi*Real.sqrt C*v)+1)
  let F := Real.exp (2*Real.pi*Real.sqrt b*X)/2
  have hD : 2 ≤ D := by dsimp [D]; linarith [Real.exp_pos (2*Real.pi*Real.sqrt C*v)]
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hsel : F-2 ≤ tp12b_primaryFirst (z i₀) (w i₀) X v := by
    unfold tp12b_primaryFirst
    rw [hz₀]
    exact tp12b_physical_light_strip b (w i₀) X v hb hw₀ hX hv
      (by
        have hf : 0 ≤ 2*Real.pi*Real.sqrt (w i₀)*v := by positivity
        rw [abs_of_nonneg hf]
        apply le_trans _ hs
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
            (by simpa [abs_of_nonneg hw₀] using hw i₀ hi)) (by positivity)) hv)
  have hall (i : ι) (h : i ∈ I) :
      0 ≤ n i * (tp12b_primaryFirst (z i) (w i) X v+D) := by
    apply mul_nonneg (hn i h)
    have hh := tp12b_physical_first_strip_lower (z i) (w i) X v C hv hC (hw i h) hs
    change -D ≤ tp12b_primaryFirst (z i) (w i) X v at hh
    linarith
  have hsel' : F ≤ n i₀ * (tp12b_primaryFirst (z i₀) (w i₀) X v+D) := by
    calc
      F ≤ n i₀ * F := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (hn i₀ hi)
  have hsum := Finset.single_le_sum (f := fun i => n i *
      (tp12b_primaryFirst (z i) (w i) X v+D)) hall hi
  have hfinal := hsel'.trans hsum
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at hfinal
  change F - D * (∑ i ∈ I, n i) ≤ _
  rw [mul_comm D]
  exact sub_le_iff_le_add.mpr hfinal

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12b_primary_sum_exterior {ι : Type*} (I : Finset ι)
    (z w n : ι → ℝ) (X v B : ℝ)
    (hX : 0 ≤ X) (hv : 0 ≤ v) (hB : 0 ≤ B)
    (hn : ∀ i ∈ I, 0 ≤ n i)
    (hz : ∀ i ∈ I, -z i ≤ B) (hw : ∀ i ∈ I, -w i ≤ B) :
    -(4*Real.exp (2*Real.pi*Real.sqrt B*(X+v)) * ∑ i ∈ I, n i) ≤
      ∑ i ∈ I, n i * tp12b_primaryFirst (z i) (w i) X v := by
  let M := 4*Real.exp (2*Real.pi*Real.sqrt B*(X+v))
  have h (i : ι) (hi : i ∈ I) :
      n i * (-M) ≤ n i * tp12b_primaryFirst (z i) (w i) X v := by
    apply mul_le_mul_of_nonneg_left _ (hn i hi)
    have hL := tp12b_physical_chiral_abs (z i) (X^2) 1 B
      (by norm_num) (sq_nonneg _) hB (hz i hi)
    have hR := tp12b_physical_chiral_abs (w i) (v^2) 1 B
      (by norm_num) (sq_nonneg _) hB (hw i hi)
    simp only [div_one, Real.sqrt_sq hX, Real.sqrt_sq hv] at hL hR
    have hp : |tp12b_physicalChiral (z i) (X^2) 1 *
        tp12b_physicalChiral (w i) (v^2) 1| ≤
        Real.exp (2*Real.pi*Real.sqrt B*(X+v)) := by
      rw [abs_mul, mul_add, Real.exp_add]
      exact mul_le_mul hL hR (abs_nonneg _) (Real.exp_nonneg _)
    have he : 1 ≤ Real.exp (2*Real.pi*Real.sqrt B*(X+v)) := by
      have hh : 0 ≤ 2*Real.pi*Real.sqrt B*(X+v) := by positivity
      simpa using Real.exp_le_exp.mpr hh
    have hl := neg_abs_le (tp12b_physicalChiral (z i) (X^2) 1 *
        tp12b_physicalChiral (w i) (v^2) 1)
    unfold tp12b_primaryFirst
    dsimp [M]
    linarith
  have hh := Finset.sum_le_sum h
  rw [← Finset.sum_mul] at hh
  change -(M * ∑ i ∈ I, n i) ≤ _
  convert hh using 1 <;> ring

theorem tp12b_polynomial_exp_absorption (A C α β L : ℝ)
    (hA : 0 ≤ A) (hC : 0 < C) (hgap : β < α)
    (hL : 1 ≤ L)
    (hlarge : 12*A ≤ C*(α-β)^3*L) :
    A*(1+L^2)*Real.exp (β*L) ≤ C*Real.exp (α*L) := by
  have hg : 0 ≤ (α-β)*L := mul_nonneg (sub_nonneg.mpr (le_of_lt hgap)) (by linarith)
  have hseries : ((α-β)*L)^3 / 6 ≤ Real.exp ((α-β)*L) := by
    have hh := Real.pow_div_factorial_le_exp ((α-β)*L) hg 3
    norm_num at hh
    exact hh
  have hL2 : 0 ≤ L^2 := sq_nonneg _
  have hpoly : A*(1+L^2) ≤ 2*A*L^2 := by
    have hh : 1 ≤ L^2 := by nlinarith
    nlinarith [mul_nonneg hA (sub_nonneg.mpr hh)]
  have hm := mul_le_mul_of_nonneg_right hlarge hL2
  have hc := mul_le_mul_of_nonneg_left hseries (le_of_lt hC)
  have hbound : A*(1+L^2) ≤ C*Real.exp ((α-β)*L) := by
    nlinarith
  have hh := mul_le_mul_of_nonneg_right hbound (Real.exp_nonneg (β*L))
  rw [mul_assoc C, ← Real.exp_add] at hh
  have he : (α-β)*L+β*L = α*L := by ring
  rwa [he] at hh

theorem tp12b_two_region_exterior (ρ V P H Q X v δ α lam μ C D A : ℝ)
    (hX : 0 ≤ X) (hv : 0 ≤ v) (hδ : 0 < δ)
    (hC : 0 < C) (hD : 0 < D) (hA : 0 ≤ A)
    (hαlam : lam ≤ α) (hμ : μ < lam)
    (hL : 1 ≤ X+v)
    (hlarge : 12*A ≤ min C D*(lam-μ)^3*(X+v))
    (hρ : ρ = V+P+H+Q)
    (hout : δ ≤ v → 2*C*Real.exp (α*(X+v)) ≤ V)
    (houterror : δ ≤ v → -(A*(1+(X+v)^2)*Real.exp (μ*(X+v))) ≤ P+H+Q)
    (hin : v < δ → 2*D*Real.exp (lam*(X+v)) ≤ V+P)
    (hinerror : v < δ → -(A*(1+(X+v)^2)*Real.exp (μ*(X+v))) ≤ H+Q) :
    min C D * Real.exp (lam*(X+v)) ≤ ρ := by
  have hm : 0 < min C D := lt_min hC hD
  have hab := tp12b_polynomial_exp_absorption A (min C D) lam μ (X+v)
    hA hm hμ hL hlarge
  have he : Real.exp (lam*(X+v)) ≤ Real.exp (α*(X+v)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hαlam (add_nonneg hX hv))
  by_cases h : δ ≤ v
  · have hh := mul_le_mul_of_nonneg_left he (le_of_lt hC)
    have hc := mul_le_mul_of_nonneg_right (min_le_left C D)
      (Real.exp_nonneg (lam*(X+v)))
    linarith [hout h, houterror h]
  · have hc := mul_le_mul_of_nonneg_right (min_le_right C D)
      (Real.exp_nonneg (lam*(X+v)))
    linarith [hin (lt_of_not_ge h), hinerror (lt_of_not_ge h)]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12b_allImages_split (z E C B : ℝ) (j J : ℤ)
    (hp : 0 ≤ E+(J : ℝ)) (hn : 0 ≤ E-(J : ℝ))
    (hc₁ : |z+(j : ℝ)| ≤ C) (hc₂ : |z-(j : ℝ)| ≤ C)
    (hB : 0 ≤ B) (hb₁ : -(z+(j : ℝ)) ≤ B) (hb₂ : -(z-(j : ℝ)) ≤ B) :
    tp12b_allImages z E j J =
      2*tp12b_physicalBalanced z (j : ℝ) E (J : ℝ) 1 +
      tp12b_higherImage z E j J := by
  have hs := (tp12b_concrete_tail_bound z E C B j J 0 hp hn hc₁ hc₂ hB hb₁ hb₂).2.1
  unfold tp12b_allImages tp12b_higherImage
  simp only [Nat.cast_zero] at hs
  rw [hs.tsum_eq_zero_add]
  congr 1
  · simpa using tp12b_concrete_first_image z E j J
  · apply tsum_congr
    intro n
    simp only [Nat.add_zero, Nat.cast_add, Nat.cast_one, add_zero]

theorem tp12b_physical_vacuum_shift_lower (a δ x : ℝ)
    (ha : 0 < a) (hδ : 0 < δ) (hx : δ ≤ x) :
    tp12b_vacuumCoefficient (2*Real.pi*Real.sqrt a)
      (2*Real.pi*Real.sqrt (max (a-2) 0)) δ *
      Real.exp (2*Real.pi*Real.sqrt a*x) ≤
    tp12b_physicalChiral (-a) (x^2) 1 -
      tp12b_physicalChiral (2-a) (x^2) 1 := by
  have hx0 : 0 ≤ x := by linarith
  have hmax : 0 ≤ max (a-2) 0 := le_max_right _ _
  have hlt : max (a-2) 0 < a := max_lt (by linarith) ha
  have hr : 2*Real.pi*Real.sqrt (max (a-2) 0) <
      2*Real.pi*Real.sqrt a :=
    mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hmax hlt) (by positivity)
  have hh := tp12b_vacuum_chiral_lower (2*Real.pi*Real.sqrt a)
    (2*Real.pi*Real.sqrt (max (a-2) 0)) δ x (by positivity) hr hδ hx
  rw [tp12b_physical_chiral_negative a x ha hx0]
  by_cases h : 2 < a
  · have hb : 0 < a-2 := by linarith
    rw [max_eq_left (le_of_lt hb)] at hh ⊢
    have he : 2-a = -(a-2) := by ring
    rw [he, tp12b_physical_chiral_negative (a-2) x hb hx0]
    simpa only [neg_mul] using hh
  · have hb : 0 ≤ 2-a := by linarith
    rw [max_eq_right (by linarith : a-2 ≤ 0)] at hh ⊢
    rw [tp12b_physical_chiral_positive (2-a) x hb hx0]
    simp only [Real.sqrt_zero, mul_zero, zero_mul, neg_zero, Real.exp_zero] at hh
    simp only [Real.sqrt_zero, mul_zero, neg_mul] at hh ⊢
    linarith [Real.cos_le_one (2*Real.pi*Real.sqrt (2-a)*x)]

theorem tp12b_physical_vacuum_shift_nonneg (a x : ℝ)
    (ha : 0 < a) (hx : 0 ≤ x) :
    0 ≤ tp12b_physicalChiral (-a) (x^2) 1 -
      tp12b_physicalChiral (2-a) (x^2) 1 := by
  by_cases h : x = 0
  · subst x
    simp [tp12b_physicalChiral, tp12b_chiralFactor]
  · have hx' : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
    have hh := tp12b_physical_vacuum_shift_lower a x x ha hx' le_rfl
    have hr : 2*Real.pi*Real.sqrt (max (a-2) 0) <
        2*Real.pi*Real.sqrt a :=
      mul_lt_mul_of_pos_left
        (Real.sqrt_lt_sqrt (le_max_right _ _) (max_lt (by linarith) ha))
        (by positivity)
    have hc := tp12b_vacuumCoefficient_pos (2*Real.pi*Real.sqrt a)
      (2*Real.pi*Real.sqrt (max (a-2) 0)) x (by positivity) hr hx'
    exact (mul_nonneg (le_of_lt hc) (Real.exp_nonneg _)).trans hh

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

def tp12b_physicalVacuumFirst (a X v : ℝ) : ℝ :=
  2*(tp12b_physicalChiral (-a) (X^2) 1 -
     tp12b_physicalChiral (2-a) (X^2) 1) *
    (tp12b_physicalChiral (-a) (v^2) 1 -
     tp12b_physicalChiral (2-a) (v^2) 1)

theorem tp12b_physicalVacuumFirst_nonneg (a X v : ℝ)
    (ha : 0 < a) (hX : 0 ≤ X) (hv : 0 ≤ v) :
    0 ≤ tp12b_physicalVacuumFirst a X v := by
  unfold tp12b_physicalVacuumFirst
  exact mul_nonneg (mul_nonneg (by norm_num)
    (tp12b_physical_vacuum_shift_nonneg a X ha hX))
    (tp12b_physical_vacuum_shift_nonneg a v ha hv)

theorem tp12b_physicalVacuumFirst_lower (a δ X v : ℝ)
    (ha : 0 < a) (hδ : 0 < δ) (hX : δ ≤ X) (hv : δ ≤ v) :
    2*(tp12b_vacuumCoefficient (2*Real.pi*Real.sqrt a)
      (2*Real.pi*Real.sqrt (max (a-2) 0)) δ)^2 *
      Real.exp (2*Real.pi*Real.sqrt a*(X+v)) ≤
      tp12b_physicalVacuumFirst a X v := by
  let A := 2*Real.pi*Real.sqrt a
  let B := 2*Real.pi*Real.sqrt (max (a-2) 0)
  let C := tp12b_vacuumCoefficient A B δ
  have hr : B < A := mul_lt_mul_of_pos_left
    (Real.sqrt_lt_sqrt (le_max_right _ _) (max_lt (by linarith) ha))
    (by positivity)
  have hc : 0 < C := tp12b_vacuumCoefficient_pos A B δ (by dsimp [B]; positivity) hr hδ
  have h1 := tp12b_physical_vacuum_shift_lower a δ X ha hδ hX
  have h2 := tp12b_physical_vacuum_shift_lower a δ v ha hδ hv
  change C*Real.exp (A*X) ≤ _ at h1
  change C*Real.exp (A*v) ≤ _ at h2
  have hh := mul_le_mul h1 h2
    (mul_nonneg (le_of_lt hc) (Real.exp_nonneg _))
    ((mul_nonneg (le_of_lt hc) (Real.exp_nonneg _)).trans h1)
  have ht := mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ 2 by norm_num)
  change 2*C^2*Real.exp (A*(X+v)) ≤ _
  rw [mul_add, Real.exp_add]
  unfold tp12b_physicalVacuumFirst
  convert ht using 1 <;> ring

theorem tp12b_strip_uniform_primary {ι : Type*} (I : Finset ι)
    (i₀ : ι) (hi : i₀ ∈ I) (z w n : ι → ℝ)
    (a b X v C δ r : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hX : 0 ≤ X) (hv : 0 ≤ v)
    (hC : 0 ≤ C) (hδ : v ≤ δ)
    (hr : 0 ≤ r) (hrb : r ≤ 2*Real.pi*Real.sqrt b)
    (hn : ∀ i ∈ I, 0 ≤ n i) (hn₀ : 1 ≤ n i₀)
    (hw : ∀ i ∈ I, |w i| ≤ C)
    (hs : 2*Real.pi*Real.sqrt C*δ ≤ Real.pi/3)
    (hz₀ : z i₀ = -b) (hw₀ : 0 ≤ w i₀) :
    Real.exp (-r*δ)/2 * Real.exp (r*(X+v)) -
      (2*(Real.exp (2*Real.pi*Real.sqrt C*δ)+1))*(∑ i ∈ I, n i) ≤
    tp12b_physicalVacuumFirst a X v +
      ∑ i ∈ I, n i * tp12b_primaryFirst (z i) (w i) X v := by
  have hfreq : 2*Real.pi*Real.sqrt C*v ≤ 2*Real.pi*Real.sqrt C*δ :=
    mul_le_mul_of_nonneg_left hδ (by positivity)
  have hp := tp12b_primary_sum_strip I i₀ hi z w n b X v C hn hn₀ hb hX hv hC hw
    (hfreq.trans hs) hz₀ hw₀
  have hV := tp12b_physicalVacuumFirst_nonneg a X v ha hX hv
  have he : Real.exp (-r*δ)/2 * Real.exp (r*(X+v)) ≤
      Real.exp (2*Real.pi*Real.sqrt b*X)/2 := by
    rw [div_mul_eq_mul_div, ← Real.exp_add]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_right hrb hX
    have h2 := mul_le_mul_of_nonneg_left hδ hr
    linarith [show -r*δ+r*(X+v) = r*X+r*v-r*δ by ring]
  have hnS : 0 ≤ ∑ i ∈ I, n i := Finset.sum_nonneg hn
  have hD := mul_le_mul_of_nonneg_right
    (show 2*(Real.exp (2*Real.pi*Real.sqrt C*v)+1) ≤
      2*(Real.exp (2*Real.pi*Real.sqrt C*δ)+1) by
        linarith [Real.exp_le_exp.mpr hfreq]) hnS
  linarith

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12b_exterior_remainder_absorb (A C α β L : ℝ)
    (hA : 0 ≤ A) (hC : 0 < C) (hgap : β < α)
    (hL : 1 ≤ L) (hlarge : 12*A ≤ C*(α-β)^3*L)
    (V R : ℝ) (hV : 2*C*Real.exp (α*L) ≤ V)
    (hR : -(A*(1+L^2)*Real.exp (β*L)) ≤ R) :
    C*Real.exp (α*L) ≤ V+R := by
  have hh := tp12b_polynomial_exp_absorption A C α β L hA hC hgap hL hlarge
  linarith

theorem tp12b_remainder_budget (L E A B D r q : ℝ)
    (hL : 0 ≤ L) (hE : 0 ≤ E) (hEL : E ≤ L^2)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hr : 0 ≤ r) (hrq : r ≤ q) :
    A*Real.exp (r*L)+B*E*Real.exp (q*L)+D*E ≤
      (A+B+D)*(1+L^2)*Real.exp (q*L) := by
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hrq hL)
  have hq : 0 ≤ q := hr.trans hrq
  have h1 : 1 ≤ Real.exp (q*L) := by
    simpa using Real.exp_le_exp.mpr (mul_nonneg hq hL)
  have h2 := mul_le_mul_of_nonneg_left he hA
  have h3 := mul_le_mul_of_nonneg_left hEL hB
  have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg (q*L))
  have h5 := mul_le_mul_of_nonneg_left hEL hD
  have h6 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hD (sq_nonneg L))
  have h7 : 0 ≤ A*L^2*Real.exp (q*L) := by positivity
  have h8 : 0 ≤ B*Real.exp (q*L) := by positivity
  have h9 : 0 ≤ D*Real.exp (q*L) := by positivity
  nlinarith

theorem tp12b_physical_exterior_assembled {ι : Type*} (I : Finset ι)
    (i₀ : ι) (hi : i₀ ∈ I) (z w n : ι → ℝ)
    (a b X v C δ r B E H Q K M : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hX : 0 ≤ X) (hv : 0 ≤ v)
    (hvX : v ≤ X) (hδ : 0 < δ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hr : 0 ≤ r) (hrb : r ≤ 2*Real.pi*Real.sqrt b)
    (hra : r ≤ 2*Real.pi*Real.sqrt a)
    (hgap : max (2*Real.pi*Real.sqrt B) (Real.pi*Real.sqrt a) <
      2*Real.pi*Real.sqrt a)
    (hstripgap : Real.pi*Real.sqrt a < r)
    (hn : ∀ i ∈ I, 0 ≤ n i) (hn₀ : 1 ≤ n i₀)
    (hw : ∀ i ∈ I, |w i| ≤ C)
    (hzB : ∀ i ∈ I, -z i ≤ B) (hwB : ∀ i ∈ I, -w i ≤ B)
    (hs : 2*Real.pi*Real.sqrt C*δ ≤ Real.pi/3)
    (hz₀ : z i₀ = -b) (hw₀ : 0 ≤ w i₀)
    (hE : 0 ≤ E) (hEL : E ≤ (X+v)^2)
    (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hH : -(K*E*Real.exp (Real.pi*Real.sqrt a*(X+v))) ≤ H)
    (hQ : -(M*E) ≤ Q)
    (hL : 1 ≤ X+v)
    (houtlarge : 12*(4*(∑ i ∈ I, n i)+K+M) ≤
      (tp12b_vacuumCoefficient (2*Real.pi*Real.sqrt a)
        (2*Real.pi*Real.sqrt (max (a-2) 0)) δ)^2 *
      (2*Real.pi*Real.sqrt a-max (2*Real.pi*Real.sqrt B)
        (Real.pi*Real.sqrt a))^3*(X+v))
    (hinlarge : 12*(2*(Real.exp (2*Real.pi*Real.sqrt C*δ)+1)*
        (∑ i ∈ I, n i)+K+M) ≤
      (Real.exp (-r*δ)/4)*(r-Real.pi*Real.sqrt a)^3*(X+v)) :
    min ((tp12b_vacuumCoefficient (2*Real.pi*Real.sqrt a)
        (2*Real.pi*Real.sqrt (max (a-2) 0)) δ)^2)
      (Real.exp (-r*δ)/4)*Real.exp (r*(X+v)) ≤
      tp12b_physicalVacuumFirst a X v +
        (∑ i ∈ I, n i*tp12b_primaryFirst (z i) (w i) X v)+H+Q := by
  let L := X+v
  let α := 2*Real.pi*Real.sqrt a
  let β := Real.pi*Real.sqrt a
  let γ := max (2*Real.pi*Real.sqrt B) β
  let U := (tp12b_vacuumCoefficient α
      (2*Real.pi*Real.sqrt (max (a-2) 0)) δ)^2
  let W := Real.exp (-r*δ)/4
  let N := ∑ i ∈ I, n i
  let V := tp12b_physicalVacuumFirst a X v
  let P := ∑ i ∈ I, n i*tp12b_primaryFirst (z i) (w i) X v
  have hL0 : 0 ≤ L := by dsimp [L]; positivity
  have hN : 0 ≤ N := Finset.sum_nonneg hn
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hU : 0 < U := by
    dsimp [U, α]
    apply sq_pos_of_pos
    apply tp12b_vacuumCoefficient_pos
    · positivity
    · exact mul_lt_mul_of_pos_left
        (Real.sqrt_lt_sqrt (le_max_right _ _) (max_lt (by linarith) ha))
        (by positivity)
    · exact hδ
  have hW : 0 < W := by dsimp [W]; positivity
  change min U W * Real.exp (r*L) ≤ V+P+H+Q
  by_cases hvδ : δ ≤ v
  · have hV : 2*U*Real.exp (α*L) ≤ V :=
      tp12b_physicalVacuumFirst_lower a δ X v ha hδ (hvδ.trans hvX) hvδ
    have hP := tp12b_primary_sum_exterior I z w n X v B hX hv hB hn hzB hwB
    change -(4*Real.exp (2*Real.pi*Real.sqrt B*L)*N) ≤ P at hP
    have hbudget := tp12b_remainder_budget L E (4*N) K M
      (2*Real.pi*Real.sqrt B) γ hL0 hE hEL (by positivity) hK hM
      (by positivity) (le_max_left _ _)
    have hγ := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_right (2*Real.pi*Real.sqrt B) β) hL0)
    have hH' := mul_le_mul_of_nonneg_left hγ (mul_nonneg hK hE)
    change -(K*E*Real.exp (β*L)) ≤ H at hH
    have hR : -((4*N+K+M)*(1+L^2)*Real.exp (γ*L)) ≤ P+H+Q := by
      nlinarith
    have hh := tp12b_exterior_remainder_absorb (4*N+K+M) U α γ L
      (by positivity) hU hgap hL houtlarge V (P+H+Q) hV hR
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hra hL0)
    have hm := mul_le_mul_of_nonneg_left he (le_of_lt hU)
    have hm' := mul_le_mul_of_nonneg_right (min_le_left U W) (Real.exp_nonneg (r*L))
    linarith
  · have hp := tp12b_strip_uniform_primary I i₀ hi z w n a b X v C δ r
      ha hb hX hv hC (le_of_lt (lt_of_not_ge hvδ)) hr hrb hn hn₀ hw hs hz₀ hw₀
    let D := 2*(Real.exp (2*Real.pi*Real.sqrt C*δ)+1)*N
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hbudget := tp12b_remainder_budget L E D K M 0 β hL0 hE hEL
      hD hK hM le_rfl hβ
    simp only [zero_mul, Real.exp_zero, mul_one] at hbudget
    change -(K*E*Real.exp (β*L)) ≤ H at hH
    change Real.exp (-r*δ)/2*Real.exp (r*L)-D ≤ V+P at hp
    have hab := tp12b_polynomial_exp_absorption (D+K+M) W r β L
      (by positivity) hW hstripgap hL hinlarge
    have hcoef : Real.exp (-r*δ)/2*Real.exp (r*L) =
        2*W*Real.exp (r*L) := by dsimp [W]; ring
    rw [hcoef] at hp
    have hm := mul_le_mul_of_nonneg_right (min_le_right U W) (Real.exp_nonneg (r*L))
    linarith

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12b_output_coordinates (E : ℝ) (J : ℤ)
    (hp : 0 ≤ E+(J : ℝ)) (hn : 0 ≤ E-(J : ℝ)) :
    let X := Real.sqrt (E+|(J : ℝ)|)
    let v := Real.sqrt (E-|(J : ℝ)|)
    0 ≤ v ∧ v ≤ X ∧ 0 ≤ E ∧ E ≤ (X+v)^2 ∧
      Real.sqrt (E+(J : ℝ))+Real.sqrt (E-(J : ℝ)) = X+v := by
  dsimp
  have he : |(J : ℝ)| ≤ E := abs_le.mpr ⟨by linarith, by linarith⟩
  have hE : 0 ≤ E := (abs_nonneg _).trans he
  have hX : 0 ≤ E+|(J : ℝ)| := add_nonneg hE (abs_nonneg _)
  have hv : 0 ≤ E-|(J : ℝ)| := sub_nonneg.mpr he
  have hXv : Real.sqrt (E-|(J : ℝ)|) ≤ Real.sqrt (E+|(J : ℝ)|) :=
    Real.sqrt_le_sqrt (by linarith [abs_nonneg (J : ℝ)])
  refine ⟨Real.sqrt_nonneg _, hXv, hE, ?_, ?_⟩
  · have h := Real.sq_sqrt hX
    have hprod := mul_nonneg (Real.sqrt_nonneg (E+|(J : ℝ)|))
      (Real.sqrt_nonneg (E-|(J : ℝ)|))
    nlinarith [sq_nonneg (Real.sqrt (E-|(J : ℝ)|)), abs_nonneg (J : ℝ)]
  · by_cases h : 0 ≤ (J : ℝ)
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]
      ring_nf

theorem tp12b_physical_remainder_instantiation {ι : Type*} (I : Finset ι)
    (z w : ι → ℝ) (j : ι → ℤ) (J : ℤ) (E C a : ℝ)
    (hp : 0 ≤ E+(J : ℝ)) (hn : 0 ≤ E-(J : ℝ))
    (ha : 0 ≤ a)
    (hc₁ : ∀ i ∈ I, |z i+(j i : ℝ)| ≤ C)
    (hc₂ : ∀ i ∈ I, |z i-(j i : ℝ)| ≤ C)
    (hb₁ : ∀ i ∈ I, -(z i+(j i : ℝ)) ≤ a)
    (hb₂ : ∀ i ∈ I, -(z i-(j i : ℝ)) ≤ a) :
    let L := Real.sqrt (E+|(J : ℝ)|)+Real.sqrt (E-|(J : ℝ)|)
    let K := (∑ i ∈ I, |w i|)*(8*Real.pi^2*C)*
      (∑' n : ℕ, 1/((n : ℝ)+1+1)^2)
    let M := 8*Real.pi^2*(∑' n : ℕ, 1/((n : ℝ)+1)^2)*
      (∑ i ∈ I, |w i| * (2*|(j i : ℝ)|+4))
    (-(K*E*Real.exp (Real.pi*Real.sqrt a*L)) ≤
      (∑ i ∈ I, w i*tp12b_higherImage (z i) E (j i) J)) ∧
    (-(M*E) ≤ -(∑ i ∈ I, w i*tp12b_balancingImage E (j i) J)) := by
  dsimp
  have hcoord := (tp12b_output_coordinates E J hp hn).2.2.2.2
  have hH := tp12b_signed_higherImage_bound I z w j J E C a hp hn ha hc₁ hc₂ hb₁ hb₂
  rw [hcoord] at hH
  have hQ := tp12b_signed_balancing_subtraction_lower I w j E J hp hn
  constructor
  · have hh := (neg_le_neg hH).trans (neg_abs_le _)
    convert hh using 1 <;> ring
  · convert hQ using 1 <;> ring

theorem tp12b_signed_image_split {ι : Type*} (I : Finset ι)
    (z w : ι → ℝ) (j : ι → ℤ) (J : ℤ) (E C a : ℝ)
    (hp : 0 ≤ E+(J : ℝ)) (hn : 0 ≤ E-(J : ℝ))
    (ha : 0 ≤ a)
    (hc₁ : ∀ i ∈ I, |z i+(j i : ℝ)| ≤ C)
    (hc₂ : ∀ i ∈ I, |z i-(j i : ℝ)| ≤ C)
    (hb₁ : ∀ i ∈ I, -(z i+(j i : ℝ)) ≤ a)
    (hb₂ : ∀ i ∈ I, -(z i-(j i : ℝ)) ≤ a) :
    (∑ i ∈ I, w i*tp12b_allImages (z i) E (j i) J) =
      (∑ i ∈ I, w i*(2*tp12b_physicalBalanced (z i) (j i : ℝ) E (J : ℝ) 1)) +
      (∑ i ∈ I, w i*tp12b_higherImage (z i) E (j i) J) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [tp12b_allImages_split (z i) E C a (j i) J hp hn
    (hc₁ i hi) (hc₂ i hi) ha (hb₁ i hi) (hb₂ i hi), mul_add]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12b_first_image_oriented (z E : ℝ) (j J : ℤ)
    (hp : 0 ≤ E+(J : ℝ)) (hn : 0 ≤ E-(J : ℝ)) :
    let X := Real.sqrt (E+|(J : ℝ)|)
    let v := Real.sqrt (E-|(J : ℝ)|)
    2*tp12b_physicalBalanced z (j : ℝ) E (J : ℝ) 1 =
      if 0 ≤ J then tp12b_primaryFirst (z+(j : ℝ)) (z-(j : ℝ)) X v
      else tp12b_primaryFirst (z-(j : ℝ)) (z+(j : ℝ)) X v := by
  dsimp
  by_cases h : 0 ≤ J
  · have h' : 0 ≤ (J : ℝ) := by exact_mod_cast h
    rw [if_pos h, abs_of_nonneg h']
    unfold tp12b_primaryFirst tp12b_physicalBalanced
    rw [Real.sq_sqrt hp, Real.sq_sqrt hn]
  · have h' : (J : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge h)
    rw [if_neg h, abs_of_neg h']
    have h₁ : E + -(J : ℝ) = E-(J : ℝ) := by ring
    have h₂ : E - -(J : ℝ) = E+(J : ℝ) := by ring
    rw [h₁, h₂]
    unfold tp12b_primaryFirst tp12b_physicalBalanced
    rw [Real.sq_sqrt hn, Real.sq_sqrt hp]
    ring

theorem tp12b_vacuum_first_four (a X v : ℝ) :
    tp12b_primaryFirst (-a) (-a) X v -
      tp12b_primaryFirst (2-a) (-a) X v -
      tp12b_primaryFirst (-a) (2-a) X v +
      tp12b_primaryFirst (2-a) (2-a) X v =
      tp12b_physicalVacuumFirst a X v := by
  unfold tp12b_primaryFirst tp12b_physicalVacuumFirst
  ring

theorem tp12b_vacuum_first_oriented (a E : ℝ) (J : ℤ)
    (hp : 0 ≤ E+(J : ℝ)) (hn : 0 ≤ E-(J : ℝ)) :
    let X := Real.sqrt (E+|(J : ℝ)|)
    let v := Real.sqrt (E-|(J : ℝ)|)
    2*tp12b_physicalBalanced (-a) 0 E (J : ℝ) 1 -
      2*tp12b_physicalBalanced (1-a) 1 E (J : ℝ) 1 -
      2*tp12b_physicalBalanced (1-a) (-1) E (J : ℝ) 1 +
      2*tp12b_physicalBalanced (2-a) 0 E (J : ℝ) 1 =
      tp12b_physicalVacuumFirst a X v := by
  dsimp
  have h₀ := tp12b_first_image_oriented (-a) E 0 J hp hn
  have h₁ := tp12b_first_image_oriented (1-a) E 1 J hp hn
  have h₂ := tp12b_first_image_oriented (1-a) E (-1) J hp hn
  have h₃ := tp12b_first_image_oriented (2-a) E 0 J hp hn
  dsimp at h₀ h₁ h₂ h₃
  push_cast at h₀ h₁ h₂ h₃
  rw [h₀, h₁, h₂, h₃]
  have e₁ : 1-a+1 = 2-a := by ring
  have e₂ : 1-a-1 = -a := by ring
  have e₃ : 1-a+(-1) = -a := by ring
  have e₄ : 1-a-(-1) = 2-a := by ring
  by_cases h : 0 ≤ J
  · simp only [if_pos h, add_zero, sub_zero, e₁, e₂, e₃, e₄]
    exact tp12b_vacuum_first_four a _ _
  · simp only [if_neg h, add_zero, sub_zero, e₁, e₂, e₃, e₄]
    have hh := tp12b_vacuum_first_four a
      (Real.sqrt (E+|(J : ℝ)|)) (Real.sqrt (E-|(J : ℝ)|))
    linarith

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

def tp12b_orientedLarge (z : ℝ) (j J : ℤ) : ℝ :=
  if 0 ≤ J then z+(j : ℝ) else z-(j : ℝ)

def tp12b_orientedSmall (z : ℝ) (j J : ℤ) : ℝ :=
  if 0 ≤ J then z-(j : ℝ) else z+(j : ℝ)

theorem tp12b_primary_first_sum_oriented {ι : Type*} (I : Finset ι)
    (z n : ι → ℝ) (j : ι → ℤ) (E : ℝ) (J : ℤ)
    (hp : 0 ≤ E+(J : ℝ)) (hn : 0 ≤ E-(J : ℝ)) :
    (∑ i ∈ I, n i*(2*tp12b_physicalBalanced (z i) (j i : ℝ) E (J : ℝ) 1)) =
      ∑ i ∈ I, n i*tp12b_primaryFirst
        (tp12b_orientedLarge (z i) (j i) J)
        (tp12b_orientedSmall (z i) (j i) J)
        (Real.sqrt (E+|(J : ℝ)|)) (Real.sqrt (E-|(J : ℝ)|)) := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [tp12b_first_image_oriented (z i) E (j i) J hp hn]
  unfold tp12b_orientedLarge tp12b_orientedSmall
  split_ifs <;> rfl

theorem tp12b_oriented_bounds (z : ℝ) (j J : ℤ) (B C : ℝ)
    (h₁ : -(z+(j : ℝ)) ≤ B) (h₂ : -(z-(j : ℝ)) ≤ B)
    (h₃ : |z+(j : ℝ)| ≤ C) (h₄ : |z-(j : ℝ)| ≤ C) :
    -(tp12b_orientedLarge z j J) ≤ B ∧
    -(tp12b_orientedSmall z j J) ≤ B ∧
    |tp12b_orientedSmall z j J| ≤ C := by
  unfold tp12b_orientedLarge tp12b_orientedSmall
  split_ifs <;> exact ⟨by assumption, by assumption, by assumption⟩

theorem tp12b_select_light_oriented {ι : Type*} (I : Finset ι)
    (z n : ι → ℝ) (j : ι → ℤ) (J : ℤ) (bL bR : ℝ)
    (hL : ∃ i ∈ I, 1 ≤ n i ∧ z i+(j i : ℝ) = -bL ∧ 0 ≤ z i-(j i : ℝ))
    (hR : ∃ i ∈ I, 1 ≤ n i ∧ z i-(j i : ℝ) = -bR ∧ 0 ≤ z i+(j i : ℝ)) :
    ∃ i ∈ I, 1 ≤ n i ∧
      tp12b_orientedLarge (z i) (j i) J = -(if 0 ≤ J then bL else bR) ∧
      0 ≤ tp12b_orientedSmall (z i) (j i) J := by
  by_cases h : 0 ≤ J
  · obtain ⟨i, hi, hn, hz, hw⟩ := hL
    exact ⟨i, hi, hn, by simpa [tp12b_orientedLarge, h] using hz,
      by simpa [tp12b_orientedSmall, h] using hw⟩
  · obtain ⟨i, hi, hn, hz, hw⟩ := hR
    exact ⟨i, hi, hn, by simpa [tp12b_orientedLarge, h] using hz,
      by simpa [tp12b_orientedSmall, h] using hw⟩

theorem tp12b_exterior_coefficient_pos (a δ r : ℝ)
    (ha : 0 < a) (hδ : 0 < δ) :
    0 < min ((tp12b_vacuumCoefficient (2*Real.pi*Real.sqrt a)
        (2*Real.pi*Real.sqrt (max (a-2) 0)) δ)^2)
      (Real.exp (-r*δ)/4) := by
  have hlt : max (a-2) 0 < a := max_lt (by linarith) ha
  have hs : Real.sqrt (max (a-2) 0) < Real.sqrt a :=
    Real.sqrt_lt_sqrt (le_max_right _ _) hlt
  have hB : 0 ≤ 2*Real.pi*Real.sqrt (max (a-2) 0) := by positivity
  have hAB : 2*Real.pi*Real.sqrt (max (a-2) 0) < 2*Real.pi*Real.sqrt a :=
    mul_lt_mul_of_pos_left hs (by positivity)
  have hc := tp12b_vacuumCoefficient_pos _ _ _ hB hAB hδ
  exact lt_min (by positivity) (by positivity)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12b_common_exterior_cutoff (A B C D γ η : ℝ)
    (hC : 0 < C) (hD : 0 < D) (hγ : 0 < γ) (hη : 0 < η) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ L : ℝ, R ≤ L →
      1 ≤ L ∧ 12*A ≤ C*γ^3*L ∧ 12*B ≤ D*η^3*L := by
  have hc : 0 < C*γ^3 := by positivity
  have hd : 0 < D*η^3 := by positivity
  refine ⟨max 1 (max (12*A/(C*γ^3)) (12*B/(D*η^3))),
    le_max_left _ _, ?_⟩
  intro L hL
  refine ⟨(le_max_left _ _).trans hL, ?_, ?_⟩
  · have h := (le_max_left (12*A/(C*γ^3)) (12*B/(D*η^3))).trans
        ((le_max_right (1:ℝ) _).trans hL)
    have hh := (div_le_iff₀ hc).mp h
    simpa [mul_comm] using hh
  · have h := (le_max_right (12*A/(C*γ^3)) (12*B/(D*η^3))).trans
        ((le_max_right (1:ℝ) _).trans hL)
    have hh := (div_le_iff₀ hd).mp h
    simpa [mul_comm] using hh

theorem tp12b_energy_implies_cutoff (E R : ℝ) (J : ℤ)
    (hp : 0 ≤ E+(J : ℝ)) (hn : 0 ≤ E-(J : ℝ))
    (hR : 0 ≤ R) (hE : R^2 ≤ E) :
    R ≤ Real.sqrt (E+|(J : ℝ)|)+Real.sqrt (E-|(J : ℝ)|) := by
  have h := tp12b_output_coordinates E J hp hn
  dsimp at h
  have hL : 0 ≤ Real.sqrt (E+|(J : ℝ)|)+Real.sqrt (E-|(J : ℝ)|) := by positivity
  have hsq := h.2.2.2.1
  nlinarith

theorem tp12b_signed_physical_density_split {ι : Type*} (I : Finset ι)
    (z w : ι → ℝ) (j : ι → ℤ) (J : ℤ) (E C a : ℝ)
    (hp : 0 ≤ E+(J : ℝ)) (hn : 0 ≤ E-(J : ℝ))
    (ha : 0 ≤ a)
    (hc₁ : ∀ i ∈ I, |z i+(j i : ℝ)| ≤ C)
    (hc₂ : ∀ i ∈ I, |z i-(j i : ℝ)| ≤ C)
    (hb₁ : ∀ i ∈ I, -(z i+(j i : ℝ)) ≤ a)
    (hb₂ : ∀ i ∈ I, -(z i-(j i : ℝ)) ≤ a) :
    (∑ i ∈ I, w i*(tp12b_allImages (z i) E (j i) J -
      tp12b_balancingImage E (j i) J)) =
      (∑ i ∈ I, w i*tp12b_primaryFirst
        (tp12b_orientedLarge (z i) (j i) J)
        (tp12b_orientedSmall (z i) (j i) J)
        (Real.sqrt (E+|(J : ℝ)|)) (Real.sqrt (E-|(J : ℝ)|))) +
      (∑ i ∈ I, w i*tp12b_higherImage (z i) E (j i) J) -
      (∑ i ∈ I, w i*tp12b_balancingImage E (j i) J) := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [tp12b_signed_image_split I z w j J E C a hp hn ha hc₁ hc₂ hb₁ hb₂]
  rw [tp12b_primary_first_sum_oriented I z w j E J hp hn]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12b_uniform_exterior_oriented {ι : Type*} (I : Finset ι)
    (z n : ι → ℝ) (j : ι → ℤ) (a bL bR C δ r B K M : ℝ)
    (ha : 0 < a) (hbL : 0 < bL) (hbR : 0 < bR)
    (hδ : 0 < δ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hr : 0 ≤ r) (hrL : r ≤ 2*Real.pi*Real.sqrt bL)
    (hrR : r ≤ 2*Real.pi*Real.sqrt bR)
    (hra : r ≤ 2*Real.pi*Real.sqrt a)
    (hgap : max (2*Real.pi*Real.sqrt B) (Real.pi*Real.sqrt a) <
      2*Real.pi*Real.sqrt a)
    (hstripgap : Real.pi*Real.sqrt a < r)
    (hn : ∀ i ∈ I, 0 ≤ n i)
    (hc₁ : ∀ i ∈ I, |z i+(j i : ℝ)| ≤ C)
    (hc₂ : ∀ i ∈ I, |z i-(j i : ℝ)| ≤ C)
    (hb₁ : ∀ i ∈ I, -(z i+(j i : ℝ)) ≤ B)
    (hb₂ : ∀ i ∈ I, -(z i-(j i : ℝ)) ≤ B)
    (hs : 2*Real.pi*Real.sqrt C*δ ≤ Real.pi/3)
    (hl : ∃ i ∈ I, 1 ≤ n i ∧ z i+(j i : ℝ) = -bL ∧ 0 ≤ z i-(j i : ℝ))
    (hh : ∃ i ∈ I, 1 ≤ n i ∧ z i-(j i : ℝ) = -bR ∧ 0 ≤ z i+(j i : ℝ))
    (hK : 0 ≤ K) (hM : 0 ≤ M) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (E : ℝ) (J : ℤ) (H Q : ℝ),
      0 ≤ E+(J : ℝ) → 0 ≤ E-(J : ℝ) → R^2 ≤ E →
      (-(K*E*Real.exp (Real.pi*Real.sqrt a*
        (Real.sqrt (E+|(J : ℝ)|)+Real.sqrt (E-|(J : ℝ)|)))) ≤ H) →
      (-(M*E) ≤ Q) →
      min ((tp12b_vacuumCoefficient (2*Real.pi*Real.sqrt a)
        (2*Real.pi*Real.sqrt (max (a-2) 0)) δ)^2)
        (Real.exp (-r*δ)/4) *
        Real.exp (r*(Real.sqrt (E+|(J : ℝ)|)+Real.sqrt (E-|(J : ℝ)|))) ≤
      tp12b_physicalVacuumFirst a (Real.sqrt (E+|(J : ℝ)|))
        (Real.sqrt (E-|(J : ℝ)|)) +
      (∑ i ∈ I, n i*tp12b_primaryFirst
        (tp12b_orientedLarge (z i) (j i) J)
        (tp12b_orientedSmall (z i) (j i) J)
        (Real.sqrt (E+|(J : ℝ)|)) (Real.sqrt (E-|(J : ℝ)|)))+H+Q := by
  have hpos := tp12b_exterior_coefficient_pos a δ r ha hδ
  obtain ⟨R,hR,hcut⟩ := tp12b_common_exterior_cutoff
    (4*(∑ i ∈ I, n i)+K+M)
    (2*(Real.exp (2*Real.pi*Real.sqrt C*δ)+1)*(∑ i ∈ I, n i)+K+M)
    ((tp12b_vacuumCoefficient (2*Real.pi*Real.sqrt a)
      (2*Real.pi*Real.sqrt (max (a-2) 0)) δ)^2)
    (Real.exp (-r*δ)/4)
    (2*Real.pi*Real.sqrt a-max (2*Real.pi*Real.sqrt B) (Real.pi*Real.sqrt a))
    (r-Real.pi*Real.sqrt a)
    ((lt_min_iff.mp hpos).1) ((lt_min_iff.mp hpos).2)
    (sub_pos.mpr hgap) (sub_pos.mpr hstripgap)
  refine ⟨R,hR,?_⟩
  intro E J H Q hp hneg hE hH hQ
  have hcoord := tp12b_output_coordinates E J hp hneg
  dsimp at hcoord
  have hcut' := hcut _ (tp12b_energy_implies_cutoff E R J hp hneg (by linarith) hE)
  obtain ⟨i,hi,hiN,hiz,hiw⟩ := tp12b_select_light_oriented I z n j J bL bR hl hh
  have hb : 0 < (if 0 ≤ J then bL else bR) := by split_ifs <;> assumption
  have hrb : r ≤ 2*Real.pi*Real.sqrt (if 0 ≤ J then bL else bR) := by
    split_ifs <;> assumption
  exact tp12b_physical_exterior_assembled I i hi
    (fun k => tp12b_orientedLarge (z k) (j k) J)
    (fun k => tp12b_orientedSmall (z k) (j k) J) n
    a (if 0 ≤ J then bL else bR) _ _ C δ r B E H Q K M
    ha hb (Real.sqrt_nonneg _) hcoord.1 hcoord.2.1 hδ hC hB hr hrb hra
    hgap hstripgap hn hiN
    (fun k hk => (tp12b_oriented_bounds (z k) (j k) J B C
      (hb₁ k hk) (hb₂ k hk) (hc₁ k hk) (hc₂ k hk)).2.2)
    (fun k hk => (tp12b_oriented_bounds (z k) (j k) J B C
      (hb₁ k hk) (hb₂ k hk) (hc₁ k hk) (hc₂ k hk)).1)
    (fun k hk => (tp12b_oriented_bounds (z k) (j k) J B C
      (hb₁ k hk) (hb₂ k hk) (hc₁ k hk) (hc₂ k hk)).2.1)
    hs hiz hiw hcoord.2.2.1 hcoord.2.2.2.1 hK hM hH hQ
    hcut'.1 hcut'.2.1 hcut'.2.2

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12b_physical_exterior_density {ι : Type*} (I : Finset ι)
    (z n : ι → ℝ) (j : ι → ℤ) (a bL bR C δ r B : ℝ)
    (ha : 0 < a) (hbL : 0 < bL) (hbR : 0 < bR)
    (hδ : 0 < δ) (hC : 0 ≤ C) (hB : 0 ≤ B) (hBa : B ≤ a)
    (hr : 0 ≤ r) (hrL : r ≤ 2*Real.pi*Real.sqrt bL)
    (hrR : r ≤ 2*Real.pi*Real.sqrt bR)
    (hra : r ≤ 2*Real.pi*Real.sqrt a)
    (hgap : max (2*Real.pi*Real.sqrt B) (Real.pi*Real.sqrt a) <
      2*Real.pi*Real.sqrt a)
    (hstripgap : Real.pi*Real.sqrt a < r)
    (hn : ∀ i ∈ I, 0 ≤ n i)
    (hc₁ : ∀ i ∈ I, |z i+(j i : ℝ)| ≤ C)
    (hc₂ : ∀ i ∈ I, |z i-(j i : ℝ)| ≤ C)
    (hb₁ : ∀ i ∈ I, -(z i+(j i : ℝ)) ≤ B)
    (hb₂ : ∀ i ∈ I, -(z i-(j i : ℝ)) ≤ B)
    (hs : 2*Real.pi*Real.sqrt C*δ ≤ Real.pi/3)
    (hl : ∃ i ∈ I, 1 ≤ n i ∧ z i+(j i : ℝ) = -bL ∧ 0 ≤ z i-(j i : ℝ))
    (hh : ∃ i ∈ I, 1 ≤ n i ∧ z i-(j i : ℝ) = -bR ∧ 0 ≤ z i+(j i : ℝ)) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (E : ℝ) (J : ℤ),
      0 ≤ E+(J : ℝ) → 0 ≤ E-(J : ℝ) → R^2 ≤ E →
      min ((tp12b_vacuumCoefficient (2*Real.pi*Real.sqrt a)
        (2*Real.pi*Real.sqrt (max (a-2) 0)) δ)^2)
        (Real.exp (-r*δ)/4) *
        Real.exp (r*(Real.sqrt (E+|(J : ℝ)|)+Real.sqrt (E-|(J : ℝ)|))) ≤
      tp12b_allImages (-a) E 0 J -
      tp12b_allImages (1-a) E 1 J -
      tp12b_allImages (1-a) E (-1) J +
      tp12b_allImages (2-a) E 0 J +
      (∑ i ∈ I, n i*(tp12b_allImages (z i) E (j i) J -
        tp12b_balancingImage E (j i) J)) := by
  let Cv := a+2
  let Kv := 8*Real.pi^2*Cv*(∑' k : ℕ, 1/((k : ℝ)+1+1)^2)
  let Kp := (∑ i ∈ I, |n i|)*(8*Real.pi^2*C)*
    (∑' k : ℕ, 1/((k : ℝ)+1+1)^2)
  let M := 8*Real.pi^2*(∑' k : ℕ, 1/((k : ℝ)+1)^2)*
    (∑ i ∈ I, |n i| * (2*|(j i : ℝ)|+4))
  have hKv : 0 ≤ Kv := by
    dsimp [Kv, Cv]
    positivity
  have hKp : 0 ≤ Kp := by
    dsimp [Kp]
    positivity
  have hM : 0 ≤ M := by
    dsimp [M]
    positivity
  obtain ⟨R,hR,hmain⟩ := tp12b_uniform_exterior_oriented I z n j
    a bL bR C δ r B (4*Kv+Kp) M ha hbL hbR hδ hC hB hr hrL hrR hra
    hgap hstripgap hn hc₁ hc₂ hb₁ hb₂ hs hl hh (by positivity) hM
  refine ⟨R,hR,?_⟩
  intro E J hp hneg hE
  let L := Real.sqrt (E+|(J : ℝ)|)+Real.sqrt (E-|(J : ℝ)|)
  let F := E*Real.exp (Real.pi*Real.sqrt a*L)
  have hcoord := (tp12b_output_coordinates E J hp hneg).2.2.2.2
  have h0 : |(-a:ℝ)| ≤ Cv := by dsimp [Cv]; rw [abs_of_nonpos (by linarith)]; linarith
  have h2 : |2-a| ≤ Cv := by dsimp [Cv]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hvbound (x : ℝ) (k : ℤ)
      (hx : |x+(k : ℝ)| ≤ Cv) (hy : |x-(k : ℝ)| ≤ Cv)
      (hx' : -(x+(k : ℝ)) ≤ a) (hy' : -(x-(k : ℝ)) ≤ a) :
      |tp12b_higherImage x E k J| ≤ Kv*F := by
    have h := tp12b_higherImage_bound x E Cv a k J hp hneg hx hy ha.le hx' hy'
    rw [hcoord] at h
    dsimp [Kv,F,L]
    convert h using 1 <;> ring
  have v0 := hvbound (-a) 0 (by simpa using h0) (by simpa using h0)
    (by simp) (by simp)
  have v1 := hvbound (1-a) 1 (by push_cast; convert h2 using 1 <;> ring)
    (by push_cast; convert h0 using 1 <;> ring) (by push_cast; linarith) (by push_cast; linarith)
  have v2 := hvbound (1-a) (-1) (by push_cast; convert h0 using 1 <;> ring)
    (by push_cast; convert h2 using 1 <;> ring) (by push_cast; linarith) (by push_cast; linarith)
  have v3 := hvbound (2-a) 0 (by simpa using h2) (by simpa using h2)
    (by push_cast; linarith) (by push_cast; linarith)
  have hprem := tp12b_physical_remainder_instantiation I z n j J E C a hp hneg ha.le
    hc₁ hc₂ (fun i hi => (hb₁ i hi).trans hBa) (fun i hi => (hb₂ i hi).trans hBa)
  dsimp at hprem
  let H := tp12b_higherImage (-a) E 0 J -
    tp12b_higherImage (1-a) E 1 J - tp12b_higherImage (1-a) E (-1) J +
    tp12b_higherImage (2-a) E 0 J + ∑ i ∈ I, n i*tp12b_higherImage (z i) E (j i) J
  have hH : -((4*Kv+Kp)*E*Real.exp (Real.pi*Real.sqrt a*L)) ≤ H := by
    have hP : -(Kp*F) ≤ ∑ i ∈ I, n i*tp12b_higherImage (z i) E (j i) J := by
      convert hprem.1 using 1 <;> simp [Kp,F,L] <;> ring
    dsimp [H]
    have l0 := (abs_le.mp v0).1
    have l1 := (abs_le.mp v1).2
    have l2 := (abs_le.mp v2).2
    have l3 := (abs_le.mp v3).1
    dsimp [F] at *
    nlinarith
  have h := hmain E J H (-(∑ i ∈ I, n i*tp12b_balancingImage E (j i) J))
    hp hneg hE hH hprem.2
  have splitV (x : ℝ) (k : ℤ)
      (hx : |x+(k : ℝ)| ≤ Cv) (hy : |x-(k : ℝ)| ≤ Cv)
      (hx' : -(x+(k : ℝ)) ≤ a) (hy' : -(x-(k : ℝ)) ≤ a) :=
    tp12b_allImages_split x E Cv a k J hp hneg hx hy ha.le hx' hy'
  rw [splitV (-a) 0 (by simpa using h0) (by simpa using h0) (by simp) (by simp),
    splitV (1-a) 1 (by push_cast; convert h2 using 1 <;> ring)
      (by push_cast; convert h0 using 1 <;> ring) (by push_cast; linarith) (by push_cast; linarith),
    splitV (1-a) (-1) (by push_cast; convert h0 using 1 <;> ring)
      (by push_cast; convert h2 using 1 <;> ring) (by push_cast; linarith) (by push_cast; linarith),
    splitV (2-a) 0 (by simpa using h2) (by simpa using h2) (by push_cast; linarith) (by push_cast; linarith)]
  rw [tp12b_signed_physical_density_split I z n j J E C a hp hneg ha.le hc₁ hc₂
    (fun i hi => (hb₁ i hi).trans hBa) (fun i hi => (hb₂ i hi).trans hBa)]
  have hv := tp12b_vacuum_first_oriented a E J hp hneg
  dsimp at hv
  dsimp [H] at h
  linarith

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12b_ordinary_exterior_margin (A r : ℝ) (hA : 0 < A) (hr : 0 < r) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ (E X v ρ W : ℝ),
      T^2 ≤ E → 0 ≤ v → 0 < X → X^2+v^2 = 2*E →
      A*Real.exp (r*(X+v)) ≤ ρ → W ≤ 2*E/X →
      A*Real.exp ((Real.sqrt 2*r)*Real.sqrt E)/Real.sqrt (2*E) ≤ 2*ρ/X-W := by
  let T := max 1 (12/(A*r^3))
  refine ⟨T, le_max_left _ _, ?_⟩
  intro E X v ρ W hE hv hX hsum hρ hW
  have hT : 1 ≤ T := le_max_left _ _
  have he : 0 ≤ E := by nlinarith
  have hs : 0 ≤ Real.sqrt E := Real.sqrt_nonneg _
  have hs2 := Real.sq_sqrt he
  have ht : T ≤ Real.sqrt E := by nlinarith
  have hbig : 12 ≤ A*r^3*Real.sqrt E := by
    have h := le_trans (le_max_right (1:ℝ) (12/(A*r^3))) ht
    exact (div_le_iff₀ (by positivity : 0 < A*r^3)).mp h |>.trans_eq (by ring)
  have hL : Real.sqrt (2*E) ≤ X+v := by
    have h := Real.sq_sqrt (show 0 ≤ 2*E by positivity)
    nlinarith [mul_nonneg hX.le hv, Real.sqrt_nonneg (2*E)]
  have hX' : X ≤ Real.sqrt (2*E) := by
    have h := Real.sq_sqrt (show 0 ≤ 2*E by positivity)
    nlinarith [Real.sqrt_nonneg (2*E)]
  have hroot : Real.sqrt E ≤ X+v := by
    apply le_trans _ hL
    exact Real.sqrt_le_sqrt (by linarith)
  have hex : 2*E ≤ A*Real.exp (r*(X+v)) := by
    have hc := Real.pow_div_factorial_le_exp (r*(X+v)) (by positivity) 3
    norm_num at hc
    have hpow : (Real.sqrt E)^3 ≤ (X+v)^3 := by gcongr
    have h1 := mul_le_mul_of_nonneg_left hbig (Real.sqrt_nonneg E)
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg E)
    have h3 := mul_le_mul_of_nonneg_left hpow (show 0 ≤ A*r^3 by positivity)
    have h4 := mul_le_mul_of_nonneg_left hc hA.le
    nlinarith
  have hrate : (Real.sqrt 2*r)*Real.sqrt E ≤ r*(X+v) := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at hL
    nlinarith [mul_le_mul_of_nonneg_left hL hr.le]
  have hnum : A*Real.exp ((Real.sqrt 2*r)*Real.sqrt E) ≤ 2*ρ-2*E := by
    have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrate) hA.le
    linarith
  have hd : 0 < Real.sqrt (2*E) := lt_of_lt_of_le hX hX'
  calc
    _ ≤ (A*Real.exp ((Real.sqrt 2*r)*Real.sqrt E))/X := by
      exact div_le_div_of_nonneg_left (by positivity) hX hX'
    _ ≤ (2*ρ-2*E)/X := div_le_div_of_nonneg_right hnum hX.le
    _ = 2*ρ/X-2*E/X := by ring
    _ ≤ 2*ρ/X-W := by linarith

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

/-!
Gate C, Tower P. XII-B', R34.
The direct balancing subtraction in the ordinary ray-coordinate density has
support contained in [1,2].  This is distinct from the modular images of that
subtraction, which were already included in R32c's signed physical density.
The exterior estimate here uses the precise Gate B polynomial envelope
2*E/X, without a new envelope hypothesis.
-/

def tp12b_directBalancingDensity (u : ℝ) : ℝ :=
  if u ∈ Set.Icc (1 : ℝ) 2 then tp12b_balancingDensity u else 0

theorem tp12b_directBalancingDensity_vanishes_exterior (u : ℝ)
    (hu : 2 < u) : tp12b_directBalancingDensity u = 0 := by
  simp [tp12b_directBalancingDensity, Set.mem_Icc, not_le.mpr hu]

def tp12b_ordinarySeedWithDirectSubtraction (u X ρ M : ℝ) : ℝ :=
  -M * tp12b_directBalancingDensity u + 2*ρ/X

theorem tp12b_exterior_physical_envelope (A r : ℝ)
    (hA : 0 < A) (hr : 0 < r) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ (E X u ρ M : ℝ),
      T^2 ≤ E → 2 < u → 0 < X → X^2+u^2 = 2*E →
      A*Real.exp (r*(X+u)) ≤ ρ →
      A*Real.exp ((Real.sqrt 2*r)*Real.sqrt E)/Real.sqrt (2*E) ≤
        tp12b_ordinarySeedWithDirectSubtraction u X ρ M - 2*E/X := by
  obtain ⟨T, hT, hmain⟩ := tp12b_ordinary_exterior_margin A r hA hr
  refine ⟨T, hT, ?_⟩
  intro E X u ρ M hE hu hX hcoord hρ
  have hzero := tp12b_directBalancingDensity_vanishes_exterior u hu
  have h := hmain E X u ρ (2*E/X)
    hE (by linarith) hX hcoord hρ (le_refl _)
  simpa [tp12b_ordinarySeedWithDirectSubtraction, hzero] using h

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

/-!
Gate C, Tower P. XII-B', R35.
The full finite signed direct balancing subtraction has compact support.
In the exterior region the certified scalar filler contributes a strictly
positive density, while the ordinary physical vacuum-and-seed contribution
retains the R34 quantitative exponential lower bound.
-/

theorem tp12b_signed_directBalancing_vanishes {ι : Type*}
    (I : Finset ι) (w : ι → ℝ) (u : ℝ) (hu : 2 < u) :
    (∑ i ∈ I, w i * tp12b_directBalancingDensity u) = 0 := by
  rw [tp12b_directBalancingDensity_vanishes_exterior u hu]
  simp

def tp12b_ordinaryScalarBackground (K : ℕ) (u X ρ M : ℝ) : ℝ :=
  tp12b_ordinarySeedWithDirectSubtraction u X ρ M +
    (K : ℝ) * (2 * Real.sqrt 2)

theorem tp12b_scalar_background_exterior_lower (K : ℕ)
    (A r : ℝ) (hA : 0 < A) (hr : 0 < r) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ (E X u ρ M : ℝ),
      T^2 ≤ E → 2 < u → 0 < X → X^2+u^2 = 2*E →
      A*Real.exp (r*(X+u)) ≤ ρ →
      A*Real.exp ((Real.sqrt 2*r)*Real.sqrt E)/Real.sqrt (2*E) ≤
        tp12b_ordinaryScalarBackground K u X ρ M - 2*E/X := by
  obtain ⟨T, hT, hmain⟩ :=
    tp12b_exterior_physical_envelope A r hA hr
  refine ⟨T, hT, ?_⟩
  intro E X u ρ M hE hu hX hcoord hρ
  have hmain' := hmain E X u ρ M hE hu hX hcoord hρ
  have hscalar : 0 ≤ (K : ℝ) * (2 * Real.sqrt 2) := by positivity
  dsimp [tp12b_ordinaryScalarBackground]
  linarith

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

/-!
Gate C, Tower P. XII-B', R36.
The bounded-support direct subtraction is controlled by the exact
quadratic balancing profile.  This gives a quantitative finite-core
positivity criterion for the physical scalar-augmented ordinary density,
complementing the unconditional exterior estimate in R35.
-/

theorem tp12b_directBalancingDensity_nonneg (u : ℝ) :
    0 ≤ tp12b_directBalancingDensity u := by
  unfold tp12b_directBalancingDensity
  split_ifs with h
  · exact tp12b_balancingDensity_nonneg u h
  · exact le_refl 0

theorem tp12b_directBalancingDensity_le (u : ℝ) :
    tp12b_directBalancingDensity u ≤ 3 / 2 := by
  unfold tp12b_directBalancingDensity
  split_ifs with h
  · have hsq : 0 ≤ (u - 3 / 2)^2 := sq_nonneg _
    unfold tp12b_balancingDensity
    nlinarith
  · norm_num

theorem tp12b_scalar_background_core_nonneg (K : ℕ) (u X ρ M : ℝ)
    (hX : 0 < X) (hρ : 0 ≤ ρ) (hM : 0 ≤ M)
    (hK : 3*M/2 ≤ (K : ℝ) * (2 * Real.sqrt 2)) :
    0 ≤ tp12b_ordinaryScalarBackground K u X ρ M := by
  have hb := tp12b_directBalancingDensity_le u
  have hprod := mul_le_mul_of_nonneg_left hb hM
  have hρX : 0 ≤ 2*ρ/X := div_nonneg (by positivity) (le_of_lt hX)
  dsimp [tp12b_ordinaryScalarBackground,
    tp12b_ordinarySeedWithDirectSubtraction]
  linarith

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

/-!
Gate C, Tower P. XII-B', R37.
The manuscript's Gaussian radius-averaging weight and the positive
two-branch density of a nonzero-spin compact-boson lattice vector,
equation (3.31) / the displayed radius-density equation.  The branch
displacement d is kept explicit; its physical value is arsinh of the
ray coordinate divided by sqrt(2*|J|).
-/

def tp12b_radiusGaussianWeight (r : ℝ) : ℝ :=
  Real.exp (-(r^2)) / Real.sqrt Real.pi

theorem tp12b_radiusGaussianWeight_pos (r : ℝ) :
    0 < tp12b_radiusGaussianWeight r := by
  unfold tp12b_radiusGaussianWeight
  exact div_pos (Real.exp_pos _) (Real.sqrt_pos.2 Real.pi_pos)

def tp12b_radiusBranchDensity (J : ℤ) (r d u : ℝ) : ℝ :=
  (tp12b_radiusGaussianWeight (r+d) +
    tp12b_radiusGaussianWeight (r-d)) /
      Real.sqrt (2*|(J : ℝ)|+u^2)

theorem tp12b_radiusBranchDensity_pos (J : ℤ) (r d u : ℝ)
    (hJ : 0 < |(J : ℝ)|) :
    0 < tp12b_radiusBranchDensity J r d u := by
  unfold tp12b_radiusBranchDensity
  apply div_pos
  · exact add_pos (tp12b_radiusGaussianWeight_pos _)
      (tp12b_radiusGaussianWeight_pos _)
  · apply Real.sqrt_pos.2
    nlinarith [sq_nonneg u]

theorem tp12b_radiusBranchDensity_threshold_pos (J : ℤ) (r : ℝ)
    (hJ : 0 < |(J : ℝ)|) :
    0 < tp12b_radiusBranchDensity J r 0 0 := by
  exact tp12b_radiusBranchDensity_pos J r 0 0 hJ

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

/-!
Tower P. XII-B', Gate C R38.
Physical specialization of the radius-averaged nonzero-spin lattice vector.
Here J = m*n and the logarithmic center is (log |n/m|)/2.
The real inverse hyperbolic sine is expressed by its elementary log formula.
This is the displacement in manuscript (3.31), not an independent parameter.
-/

def tp12b_physicalRadiusDisplacement (J : ℤ) (u : ℝ) : ℝ :=
  let x := u / Real.sqrt (2 * |(J : ℝ)|)
  Real.log (x + Real.sqrt (1 + x^2))

def tp12b_physicalRadiusCenter (m n : ℤ) : ℝ :=
  Real.log (|(n : ℝ) / (m : ℝ)|) / 2

def tp12b_physicalRadiusVectorDensity (m n : ℤ) (u : ℝ) : ℝ :=
  tp12b_radiusBranchDensity (m*n)
    (tp12b_physicalRadiusCenter m n)
    (tp12b_physicalRadiusDisplacement (m*n) u) u

theorem tp12b_physicalRadiusVectorDensity_pos (m n : ℤ) (u : ℝ)
    (hm : m ≠ 0) (hn : n ≠ 0) :
    0 < tp12b_physicalRadiusVectorDensity m n u := by
  have hJ : m*n ≠ 0 := mul_ne_zero hm hn
  have hJr : ((m*n : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hJ
  have habs : 0 < |((m*n : ℤ) : ℝ)| := abs_pos.mpr hJr
  exact tp12b_radiusBranchDensity_pos (m*n)
    (tp12b_physicalRadiusCenter m n)
    (tp12b_physicalRadiusDisplacement (m*n) u) u habs

theorem tp12b_physicalRadiusVectorDensity_threshold_pos
    (m n : ℤ) (hm : m ≠ 0) (hn : n ≠ 0) :
    0 < tp12b_physicalRadiusVectorDensity m n 0 :=
  tp12b_physicalRadiusVectorDensity_pos m n 0 hm hn

theorem tp12b_physicalRadiusVectorDensity_scaled_pos
    (K : ℕ) (hK : 0 < K) (m n : ℤ) (u : ℝ)
    (hm : m ≠ 0) (hn : n ≠ 0) :
    0 < (K : ℝ) * tp12b_physicalRadiusVectorDensity m n u := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  exact mul_pos hKr (tp12b_physicalRadiusVectorDensity_pos m n u hm hn)

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

/-!
Gate C R39: finite lattice-vector assembly of the physical
Gaussian radius-averaged density.  The finite set contains only
nonzero-coordinate vectors, so every summand is strictly positive.
This controls finite lattice truncations; the infinite lattice sum
and its required convergence estimates are subsequent obligations.
-/

def tp12b_finiteRadiusDensity (S : Finset (ℤ × ℤ)) (u : ℝ) : ℝ :=
  ∑ p ∈ S, tp12b_physicalRadiusVectorDensity p.1 p.2 u

theorem tp12b_finiteRadiusDensity_nonneg (S : Finset (ℤ × ℤ)) (u : ℝ)
    (hS : ∀ p ∈ S, p.1 ≠ 0 ∧ p.2 ≠ 0) :
    0 ≤ tp12b_finiteRadiusDensity S u := by
  unfold tp12b_finiteRadiusDensity
  apply Finset.sum_nonneg
  intro p hp
  exact (tp12b_physicalRadiusVectorDensity_pos p.1 p.2 u
    (hS p hp).1 (hS p hp).2).le

theorem tp12b_finiteRadiusDensity_pos (S : Finset (ℤ × ℤ)) (u : ℝ)
    (hS : ∀ p ∈ S, p.1 ≠ 0 ∧ p.2 ≠ 0)
    (hne : S.Nonempty) :
    0 < tp12b_finiteRadiusDensity S u := by
  unfold tp12b_finiteRadiusDensity
  apply Finset.sum_pos
  · intro p hp
    exact tp12b_physicalRadiusVectorDensity_pos p.1 p.2 u
      (hS p hp).1 (hS p hp).2
  · exact hne

theorem tp12b_finiteRadiusDensity_scaled_pos (K : ℕ)
    (hK : 0 < K) (S : Finset (ℤ × ℤ)) (u : ℝ)
    (hS : ∀ p ∈ S, p.1 ≠ 0 ∧ p.2 ≠ 0)
    (hne : S.Nonempty) :
    0 < (K : ℝ) * tp12b_finiteRadiusDensity S u := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  exact mul_pos hKr (tp12b_finiteRadiusDensity_pos S u hS hne)

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

/-!
Gate C R40: compatibility of finite physical lattice truncations.
The radius-averaged density is a sum of individually positive
nonzero-spin vector densities. Hence enlarging an admissible finite
set cannot decrease the resulting density, and an individual vector
supplies a strictly positive lower bound to any truncation containing it.
The existence of a finite infinite-lattice sum still requires a separate
summable majorant; no convergence assumption is smuggled into these facts.
-/

theorem tp12b_finiteRadiusDensity_mono
    (S T : Finset (ℤ × ℤ)) (u : ℝ)
    (hST : S ⊆ T)
    (hT : ∀ p ∈ T, p.1 ≠ 0 ∧ p.2 ≠ 0) :
    tp12b_finiteRadiusDensity S u ≤ tp12b_finiteRadiusDensity T u := by
  unfold tp12b_finiteRadiusDensity
  apply Finset.sum_le_sum_of_subset_of_nonneg hST
  intro p hpT hpS
  exact (tp12b_physicalRadiusVectorDensity_pos p.1 p.2 u
    (hT p hpT).1 (hT p hpT).2).le

theorem tp12b_finiteRadiusDensity_singleton_lower
    (T : Finset (ℤ × ℤ)) (p : ℤ × ℤ) (u : ℝ)
    (hp : p ∈ T)
    (hT : ∀ q ∈ T, q.1 ≠ 0 ∧ q.2 ≠ 0) :
    tp12b_physicalRadiusVectorDensity p.1 p.2 u ≤
      tp12b_finiteRadiusDensity T u := by
  have hsubset : ({p} : Finset (ℤ × ℤ)) ⊆ T := by
    intro q hq
    have hqp : q = p := Finset.mem_singleton.mp hq
    simpa [hqp] using hp
  have h := tp12b_finiteRadiusDensity_mono {p} T u hsubset hT
  simpa [tp12b_finiteRadiusDensity] using h

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

/-!
Gate C R41: explicit physical nonzero-spin lattice contributions.
Every nonzero integer spin J is realized by the two actual lattice
vectors (1,J) and (-1,-J), each having product mn=J.
Their positive Gaussian radius density provides a concrete spinwise
lower bound for finite truncations containing either vector.
No summability or infinite-series convergence hypothesis is introduced.
-/

def tp12b_canonicalSpinRayDensity (J : ℤ) (u : ℝ) : ℝ :=
  tp12b_physicalRadiusVectorDensity 1 J u +
    tp12b_physicalRadiusVectorDensity (-1) (-J) u

theorem tp12b_canonicalSpinRayDensity_pos (J : ℤ) (u : ℝ)
    (hJ : J ≠ 0) :
    0 < tp12b_canonicalSpinRayDensity J u := by
  unfold tp12b_canonicalSpinRayDensity
  have hfirst : 0 < tp12b_physicalRadiusVectorDensity 1 J u :=
    tp12b_physicalRadiusVectorDensity_pos 1 J u (by norm_num) hJ
  have hsecond : 0 < tp12b_physicalRadiusVectorDensity (-1) (-J) u :=
    tp12b_physicalRadiusVectorDensity_pos (-1) (-J) u
      (by norm_num) (neg_ne_zero.mpr hJ)
  exact add_pos hfirst hsecond

theorem tp12b_canonicalSpinRayDensity_scaled_pos (K : ℕ)
    (hK : 0 < K) (J : ℤ) (u : ℝ) (hJ : J ≠ 0) :
    0 < (K : ℝ) * tp12b_canonicalSpinRayDensity J u := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  exact mul_pos hKr (tp12b_canonicalSpinRayDensity_pos J u hJ)

theorem tp12b_canonicalSpinRayDensity_singleton_lower
    (S : Finset (ℤ × ℤ)) (J : ℤ) (u : ℝ)
    (hJ : J ≠ 0) (hm : (1,J) ∈ S)
    (hS : ∀ p ∈ S, p.1 ≠ 0 ∧ p.2 ≠ 0) :
    0 < tp12b_physicalRadiusVectorDensity 1 J u ∧
    tp12b_physicalRadiusVectorDensity 1 J u ≤
      tp12b_finiteRadiusDensity S u := by
  constructor
  · exact tp12b_physicalRadiusVectorDensity_pos 1 J u (by norm_num) hJ
  · exact tp12b_finiteRadiusDensity_singleton_lower S (1,J) u hm hS

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

/-!
Gate C R42: actual fixed-spin finite lattice slices.
A slice selects those integer lattice vectors whose coordinate product
is exactly the prescribed nonzero spin.  Every selected vector therefore
has nonzero coordinates, so the R39-R41 radius-density positivity results
apply without a separately stipulated admissibility assumption.
The remaining infinite-sum convergence obligation is not assumed here.
-/

def tp12b_fixedSpinSlice (S : Finset (ℤ × ℤ)) (J : ℤ) :
    Finset (ℤ × ℤ) :=
  S.filter (fun p => p.1 * p.2 = J)

theorem tp12b_fixedSpinSlice_admissible
    (S : Finset (ℤ × ℤ)) (J : ℤ) (hJ : J ≠ 0) :
    ∀ p ∈ tp12b_fixedSpinSlice S J, p.1 ≠ 0 ∧ p.2 ≠ 0 := by
  intro p hp
  have hprod : p.1 * p.2 = J :=
    (Finset.mem_filter.mp hp).2
  constructor
  · intro hp0
    apply hJ
    simpa [hp0] using hprod.symm
  · intro hp0
    apply hJ
    simpa [hp0] using hprod.symm

theorem tp12b_fixedSpinSlice_density_nonneg
    (S : Finset (ℤ × ℤ)) (J : ℤ) (u : ℝ) (hJ : J ≠ 0) :
    0 ≤ tp12b_finiteRadiusDensity (tp12b_fixedSpinSlice S J) u := by
  exact tp12b_finiteRadiusDensity_nonneg _ u
    (tp12b_fixedSpinSlice_admissible S J hJ)

theorem tp12b_fixedSpinSlice_density_pos
    (S : Finset (ℤ × ℤ)) (J : ℤ) (u : ℝ)
    (hJ : J ≠ 0) (hmem : (1,J) ∈ S) :
    0 < tp12b_finiteRadiusDensity (tp12b_fixedSpinSlice S J) u := by
  have hcanonical : (1,J) ∈ tp12b_fixedSpinSlice S J := by
    apply Finset.mem_filter.mpr
    refine ⟨hmem, ?_⟩
    simp
  exact tp12b_finiteRadiusDensity_pos _ u
    (tp12b_fixedSpinSlice_admissible S J hJ)
    ⟨(1,J), hcanonical⟩

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

/-!
Gate C R43: compatibility and uniform positive lower bounds for
finite fixed-spin lattice slices.  Enlargement of a lattice truncation
preserves both fixed-spin membership and the positive radius-averaged
density on each nonzero-spin ray.  This prepares the finite-divisor
description of a complete fixed-spin lattice sector; no infinite-series
convergence theorem is claimed here.
-/

theorem tp12b_fixedSpinSlice_mono
    (S T : Finset (ℤ × ℤ)) (J : ℤ)
    (hST : S ⊆ T) :
    tp12b_fixedSpinSlice S J ⊆ tp12b_fixedSpinSlice T J := by
  intro p hp
  have h := Finset.mem_filter.mp hp
  apply Finset.mem_filter.mpr
  exact ⟨hST h.1, h.2⟩

theorem tp12b_fixedSpinSlice_density_mono
    (S T : Finset (ℤ × ℤ)) (J : ℤ) (u : ℝ)
    (hST : S ⊆ T) (hJ : J ≠ 0) :
    tp12b_finiteRadiusDensity (tp12b_fixedSpinSlice S J) u ≤
      tp12b_finiteRadiusDensity (tp12b_fixedSpinSlice T J) u := by
  exact tp12b_finiteRadiusDensity_mono _ _ u
    (tp12b_fixedSpinSlice_mono S T J hST)
    (tp12b_fixedSpinSlice_admissible T J hJ)

theorem tp12b_fixedSpinSlice_canonical_lower
    (S : Finset (ℤ × ℤ)) (J : ℤ) (u : ℝ)
    (hJ : J ≠ 0) (hp : (1,J) ∈ S) :
    0 < tp12b_physicalRadiusVectorDensity 1 J u ∧
    tp12b_physicalRadiusVectorDensity 1 J u ≤
      tp12b_finiteRadiusDensity (tp12b_fixedSpinSlice S J) u := by
  have hmem : (1,J) ∈ tp12b_fixedSpinSlice S J := by
    apply Finset.mem_filter.mpr
    refine ⟨hp, ?_⟩
    simp
  exact tp12b_canonicalSpinRayDensity_singleton_lower
    (tp12b_fixedSpinSlice S J) J u hJ hmem
    (tp12b_fixedSpinSlice_admissible S J hJ)

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

/-!
Gate C R44: the explicit pair of canonical lattice representatives at
every prescribed nonzero integer spin.  Unlike an unspecified truncation,
this finite physical sector contains both (1,J) and (-1,-J).
Both vectors have nonzero coordinates, so its density is strictly positive.
Its contribution is inherited as a lower bound by every larger admissible
finite lattice truncation.  The complete divisor-indexed sector remains a
separate finiteness and normalization obligation.
-/

def tp12b_canonicalSpinPair (J : ℤ) : Finset (ℤ × ℤ) :=
  {(1,J),(-1,-J)}

theorem tp12b_canonicalSpinPair_admissible (J : ℤ) (hJ : J ≠ 0) :
    ∀ p ∈ tp12b_canonicalSpinPair J, p.1 ≠ 0 ∧ p.2 ≠ 0 := by
  intro p hp
  have hp' : p = (1,J) ∨ p = (-1,-J) := by
    simpa [tp12b_canonicalSpinPair] using hp
  rcases hp' with rfl | rfl
  · exact ⟨by norm_num, hJ⟩
  · exact ⟨by norm_num, neg_ne_zero.mpr hJ⟩

theorem tp12b_canonicalSpinPair_density_pos (J : ℤ) (u : ℝ)
    (hJ : J ≠ 0) :
    0 < tp12b_finiteRadiusDensity (tp12b_canonicalSpinPair J) u := by
  apply tp12b_finiteRadiusDensity_pos
  · exact tp12b_canonicalSpinPair_admissible J hJ
  · refine ⟨(1,J), ?_⟩
    simp [tp12b_canonicalSpinPair]

theorem tp12b_canonicalSpinPair_density_lower (S : Finset (ℤ × ℤ))
    (J : ℤ) (u : ℝ) (hJ : J ≠ 0)
    (hpos : (1,J) ∈ S) (hneg : (-1,-J) ∈ S)
    (hS : ∀ p ∈ S, p.1 ≠ 0 ∧ p.2 ≠ 0) :
    0 < tp12b_finiteRadiusDensity (tp12b_canonicalSpinPair J) u ∧
    tp12b_finiteRadiusDensity (tp12b_canonicalSpinPair J) u ≤
      tp12b_finiteRadiusDensity S u := by
  constructor
  · exact tp12b_canonicalSpinPair_density_pos J u hJ
  · apply tp12b_finiteRadiusDensity_mono
    · intro p hp
      have hp' : p = (1,J) ∨ p = (-1,-J) := by
        simpa [tp12b_canonicalSpinPair] using hp
      rcases hp' with rfl | rfl
      · exact hpos
      · exact hneg
    · exact hS

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

/-!
Gate C R45: exact spin support of the canonical physical lattice sector.
Both signed representatives have product mn = J, so the canonical pair
is fixed by the spin-filter operation and its positive density is exactly
the canonical two-branch sum.  The divisor-complete sector and its
normalization remain separate obligations.
-/

theorem tp12b_canonicalSpinPair_spin (J : ℤ) :
    ∀ p ∈ tp12b_canonicalSpinPair J, p.1 * p.2 = J := by
  intro p hp
  have hp' : p = (1,J) ∨ p = (-1,-J) := by
    simpa [tp12b_canonicalSpinPair] using hp
  rcases hp' with rfl | rfl
  · simp
  · simp

theorem tp12b_canonicalSpinPair_fixedSpin (J : ℤ) :
    tp12b_fixedSpinSlice (tp12b_canonicalSpinPair J) J =
      tp12b_canonicalSpinPair J := by
  apply Finset.filter_true_of_mem
  intro p hp
  exact tp12b_canonicalSpinPair_spin J p hp

theorem tp12b_canonicalSpinPair_density_eq (J : ℤ) (u : ℝ) :
    tp12b_finiteRadiusDensity (tp12b_canonicalSpinPair J) u =
      tp12b_canonicalSpinRayDensity J u := by
  have hneq : (1,J) ≠ ((-1 : ℤ),-J) := by
    intro heq
    have hfirst : (1 : ℤ) = -1 := congrArg Prod.fst heq
    norm_num at hfirst
  simp [tp12b_finiteRadiusDensity, tp12b_canonicalSpinPair,
    tp12b_canonicalSpinRayDensity, hneq]

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

/-!
Gate C R46: exact canonical spin-sector lower bounds.
The certified R45 identity identifies the physical sum over the two
canonical integer lattice vectors with the positive two-branch density.
Every larger admissible truncation inherits this precise, not merely
single-vector, bound.  Scalar multiplication by K retains the estimate
without changing the physical seed or inserting any convergence grant.
The complete finite divisor-indexed sector remains to be constructed.
-/

theorem tp12b_fixedSpinCanonicalDensity_eq (J : ℤ) (u : ℝ) :
    tp12b_finiteRadiusDensity
      (tp12b_fixedSpinSlice (tp12b_canonicalSpinPair J) J) u =
      tp12b_canonicalSpinRayDensity J u := by
  rw [tp12b_canonicalSpinPair_fixedSpin]
  exact tp12b_canonicalSpinPair_density_eq J u

theorem tp12b_canonicalSpinRayDensity_lower
    (S : Finset (ℤ × ℤ)) (J : ℤ) (u : ℝ)
    (hJ : J ≠ 0) (hpos : (1,J) ∈ S)
    (hneg : (-1,-J) ∈ S)
    (hS : ∀ p ∈ S, p.1 ≠ 0 ∧ p.2 ≠ 0) :
    0 < tp12b_canonicalSpinRayDensity J u ∧
      tp12b_canonicalSpinRayDensity J u ≤
        tp12b_finiteRadiusDensity S u := by
  have h := tp12b_canonicalSpinPair_density_lower S J u
    hJ hpos hneg hS
  simpa [tp12b_canonicalSpinPair_density_eq] using h

theorem tp12b_canonicalSpinRayDensity_scaled_lower (K : ℕ)
    (S : Finset (ℤ × ℤ)) (J : ℤ) (u : ℝ)
    (hJ : J ≠ 0) (hpos : (1,J) ∈ S)
    (hneg : (-1,-J) ∈ S)
    (hS : ∀ p ∈ S, p.1 ≠ 0 ∧ p.2 ≠ 0) :
    (K : ℝ) * tp12b_canonicalSpinRayDensity J u ≤
      (K : ℝ) * tp12b_finiteRadiusDensity S u := by
  have h := (tp12b_canonicalSpinRayDensity_lower S J u
    hJ hpos hneg hS).2
  exact mul_le_mul_of_nonneg_left h (by positivity)

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

/-!
Gate C R47: explicitly finite integer-box realization of a fixed-spin
lattice sector.  For J != 0, all of the canonical physical representatives
lie inside the integer box [-|J|-1, |J|+1]^2; selecting those vectors with
product mn=J yields a finite, admissible and strictly positive sector.
The box is concrete, without any summability or convergence grant.
-/

def tp12b_spinBoundingBox (J : ℤ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(|J| + 1)) (|J| + 1)).product
    (Finset.Icc (-(|J| + 1)) (|J| + 1))

def tp12b_boundedSpinSector (J : ℤ) : Finset (ℤ × ℤ) :=
  tp12b_fixedSpinSlice (tp12b_spinBoundingBox J) J

theorem tp12b_boundedSpinSector_admissible (J : ℤ) (hJ : J ≠ 0) :
    ∀ p ∈ tp12b_boundedSpinSector J, p.1 ≠ 0 ∧ p.2 ≠ 0 := by
  exact tp12b_fixedSpinSlice_admissible (tp12b_spinBoundingBox J) J hJ

theorem tp12b_boundedSpinSector_canonical_mem (J : ℤ) :
    (1,J) ∈ tp12b_boundedSpinSector J := by
  unfold tp12b_boundedSpinSector tp12b_fixedSpinSlice
  apply Finset.mem_filter.mpr
  constructor
  · change (1, J) ∈
      (Finset.Icc (-(|J| + 1)) (|J| + 1)).product
        (Finset.Icc (-(|J| + 1)) (|J| + 1))
    apply Finset.mem_product.mpr
    have h1 : 0 ≤ |J| := abs_nonneg J
    have h2 : -|J| ≤ J := neg_abs_le J
    have h3 : J ≤ |J| := le_abs_self J
    constructor
    · apply Finset.mem_Icc.mpr
      constructor <;> omega
    · apply Finset.mem_Icc.mpr
      constructor <;> omega
  · simp

theorem tp12b_boundedSpinSector_density_pos
    (J : ℤ) (u : ℝ) (hJ : J ≠ 0) :
    0 < tp12b_finiteRadiusDensity (tp12b_boundedSpinSector J) u := by
  apply tp12b_finiteRadiusDensity_pos
  · exact tp12b_boundedSpinSector_admissible J hJ
  · exact ⟨(1,J), tp12b_boundedSpinSector_canonical_mem J⟩

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

/-!
Gate C R48: both canonical sign-related lattice vectors lie in the
concrete bounded fixed-spin sector.  Hence its finite physical density
dominates the exact positive canonical two-vector density, and the
comparison persists under nonnegative scalar multiplicity K.  This is
a strict, explicit physical spinwise filler lower bound; completion
of all divisor representatives and normalization remain separate.
-/

theorem tp12b_boundedSpinSector_negative_mem (J : ℤ) :
    (-1,-J) ∈ tp12b_boundedSpinSector J := by
  unfold tp12b_boundedSpinSector tp12b_fixedSpinSlice
  apply Finset.mem_filter.mpr
  constructor
  · change (-1, -J) ∈
      (Finset.Icc (-(|J| + 1)) (|J| + 1)).product
        (Finset.Icc (-(|J| + 1)) (|J| + 1))
    apply Finset.mem_product.mpr
    have h1 : 0 ≤ |J| := abs_nonneg J
    have h2 : -|J| ≤ J := neg_abs_le J
    have h3 : J ≤ |J| := le_abs_self J
    constructor
    · apply Finset.mem_Icc.mpr
      constructor <;> omega
    · apply Finset.mem_Icc.mpr
      constructor <;> omega
  · simp

theorem tp12b_boundedSpinSector_canonical_lower (J : ℤ)
    (u : ℝ) (hJ : J ≠ 0) :
    0 < tp12b_canonicalSpinRayDensity J u ∧
      tp12b_canonicalSpinRayDensity J u ≤
        tp12b_finiteRadiusDensity (tp12b_boundedSpinSector J) u := by
  exact tp12b_canonicalSpinRayDensity_lower
    (tp12b_boundedSpinSector J) J u hJ
    (tp12b_boundedSpinSector_canonical_mem J)
    (tp12b_boundedSpinSector_negative_mem J)
    (tp12b_boundedSpinSector_admissible J hJ)

theorem tp12b_boundedSpinSector_scaled_lower (K : ℕ) (J : ℤ)
    (u : ℝ) (hJ : J ≠ 0) :
    (K : ℝ) * tp12b_canonicalSpinRayDensity J u ≤
      (K : ℝ) * tp12b_finiteRadiusDensity
        (tp12b_boundedSpinSector J) u := by
  exact tp12b_canonicalSpinRayDensity_scaled_lower
    K (tp12b_boundedSpinSector J) J u hJ
    (tp12b_boundedSpinSector_canonical_mem J)
    (tp12b_boundedSpinSector_negative_mem J)
    (tp12b_boundedSpinSector_admissible J hJ)

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

/-!
Gate C R49: COMPLETE nonzero-spin physical lattice sector.
Mathlib v4.19.0 supplies Int.divisorsAntidiag J, the finite set of
ALL integer pairs (m,n) satisfying mn = J, J != 0.
This eliminates the artificial integer-box approximation as a
mathematical dependency: at each nonzero spin, the full physical
radius-averaged lattice density is a finite sum, not an infinite series.
The J=0 sector, physical normalization, and the terminal combined
background remain independent analytical obligations.
-/

def tp12b_completeSpinSector (J : ℤ) : Finset (ℤ × ℤ) :=
  J.divisorsAntidiag

def tp12b_completeSpinDensity (J : ℤ) (u : ℝ) : ℝ :=
  tp12b_finiteRadiusDensity (tp12b_completeSpinSector J) u

theorem tp12b_completeSpinSector_exact (J : ℤ) (hJ : J ≠ 0)
    (p : ℤ × ℤ) :
    p ∈ tp12b_completeSpinSector J ↔ p.1 * p.2 = J := by
  simp [tp12b_completeSpinSector, Int.mem_divisorsAntidiag, hJ]

theorem tp12b_completeSpinSector_admissible (J : ℤ) (hJ : J ≠ 0) :
    ∀ p ∈ tp12b_completeSpinSector J, p.1 ≠ 0 ∧ p.2 ≠ 0 := by
  intro p hp
  have hprod := (tp12b_completeSpinSector_exact J hJ p).mp hp
  have hmul : p.1 * p.2 ≠ 0 := by rw [hprod]; exact hJ
  exact mul_ne_zero_iff.mp hmul

theorem tp12b_completeSpinDensity_pos (J : ℤ) (u : ℝ)
    (hJ : J ≠ 0) :
    0 < tp12b_completeSpinDensity J u := by
  unfold tp12b_completeSpinDensity
  apply tp12b_finiteRadiusDensity_pos
  · exact tp12b_completeSpinSector_admissible J hJ
  · refine ⟨(1,J), ?_⟩
    apply (tp12b_completeSpinSector_exact J hJ (1,J)).mpr
    simp

theorem tp12b_completeSpinDensity_canonical_lower (J : ℤ) (u : ℝ)
    (hJ : J ≠ 0) :
    0 < tp12b_canonicalSpinRayDensity J u ∧
      tp12b_canonicalSpinRayDensity J u ≤
        tp12b_completeSpinDensity J u := by
  unfold tp12b_completeSpinDensity
  apply tp12b_canonicalSpinRayDensity_lower
  · exact hJ
  · apply (tp12b_completeSpinSector_exact J hJ (1,J)).mpr
    simp
  · apply (tp12b_completeSpinSector_exact J hJ (-1,-J)).mpr
    simp
  · exact tp12b_completeSpinSector_admissible J hJ

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

/-!
Gate C R50: assemble the COMPLETE nonzero-spin physical divisor-sector
density with the previously certified ordinary seed, compactly supported
direct balancing subtraction, and positive scalar filler.  This is
a true sum over all mn=J at fixed nonzero J, not a canonical truncation.
The scalar-core and exponential-exterior estimates are inherited without
inventing an additional background positivity grant.
The J=0 lattice sector and full spectral normalization are not asserted.
-/

def tp12b_nonzeroSpinPhysicalBackground (K : ℕ) (J : ℤ)
    (u X ρ M : ℝ) : ℝ :=
  tp12b_ordinaryScalarBackground K u X ρ M +
    (K : ℝ) * tp12b_completeSpinDensity J u

theorem tp12b_nonzeroSpinBackground_core_pos (K : ℕ) (J : ℤ)
    (u X ρ M : ℝ) (hJ : J ≠ 0) (hK : 0 < K)
    (hX : 0 < X) (hρ : 0 ≤ ρ) (hM : 0 ≤ M)
    (hcapacity : 3*M/2 ≤ (K : ℝ) * (2 * Real.sqrt 2)) :
    0 < tp12b_nonzeroSpinPhysicalBackground K J u X ρ M := by
  have hcore := tp12b_scalar_background_core_nonneg K u X ρ M
    hX hρ hM hcapacity
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hfiller : 0 < (K : ℝ) * tp12b_completeSpinDensity J u :=
    mul_pos hKr (tp12b_completeSpinDensity_pos J u hJ)
  dsimp [tp12b_nonzeroSpinPhysicalBackground]
  linarith

theorem tp12b_nonzeroSpinBackground_exterior_lower (K : ℕ)
    (J : ℤ) (A r : ℝ) (hA : 0 < A) (hr : 0 < r)
    (hJ : J ≠ 0) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ (E X u ρ M : ℝ),
      T^2 ≤ E → 2 < u → 0 < X → X^2+u^2 = 2*E →
      A*Real.exp (r*(X+u)) ≤ ρ →
      A*Real.exp ((Real.sqrt 2*r)*Real.sqrt E)/Real.sqrt (2*E) ≤
        tp12b_nonzeroSpinPhysicalBackground K J u X ρ M - 2*E/X := by
  obtain ⟨T,hT,hbound⟩ :=
    tp12b_scalar_background_exterior_lower K A r hA hr
  refine ⟨T,hT,?_⟩
  intro E X u ρ M hE hu hX hcoord hρ
  have hmain := hbound E X u ρ M hE hu hX hcoord hρ
  have hfill : 0 ≤ (K : ℝ) * tp12b_completeSpinDensity J u := by
    apply mul_nonneg
    · positivity
    · exact le_of_lt (tp12b_completeSpinDensity_pos J u hJ)
  dsimp [tp12b_nonzeroSpinPhysicalBackground]
  linarith

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

/-!
Gate C R51: discharge the scalar-capacity parameter selection for ALL
nonzero integer-spin rays simultaneously.  Choose one concrete integer K
large enough to absorb the bounded direct balancing subtraction in the
core.  The same K, together with a single exterior cutoff independent of
spin, gives both the strict core positivity and the certified
exponential exterior lower bound for every J != 0.
No hypothesis of the form 'there exists a sufficiently large K' or an
assumed scalar-capacity inequality enters the statement.
The zero-spin and exact spectral-normalization obligations remain open.
-/

theorem tp12b_nonzeroSpinBackground_uniform_choice
    (A r M : ℝ) (hA : 0 < A) (hr : 0 < r) (hM : 0 ≤ M) :
    ∃ K : ℕ, 0 < K ∧
      (∀ (J : ℤ) (u X ρ : ℝ),
        J ≠ 0 → 0 < X → 0 ≤ ρ →
          0 < tp12b_nonzeroSpinPhysicalBackground K J u X ρ M) ∧
      (∃ T : ℝ, 1 ≤ T ∧
        ∀ (J : ℤ) (E X u ρ : ℝ),
          J ≠ 0 → T^2 ≤ E → 2 < u → 0 < X →
          X^2+u^2 = 2*E → A*Real.exp (r*(X+u)) ≤ ρ →
          A*Real.exp ((Real.sqrt 2*r)*Real.sqrt E)/Real.sqrt (2*E) ≤
            tp12b_nonzeroSpinPhysicalBackground K J u X ρ M - 2*E/X) := by
  obtain ⟨K, hKbig⟩ :=
    exists_nat_gt (max (1 : ℝ) (3*M/2))
  have hKreal : (1 : ℝ) < (K : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) hKbig
  have hK : 0 < K := by
    exact_mod_cast (show (0 : ℝ) < K by linarith)
  have hsqrt : 1 ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_nonneg 2]
  have hMbound : 3*M/2 ≤ (K : ℝ) :=
    (le_max_right _ _).trans hKbig.le
  have hscale : (K : ℝ) ≤ (K : ℝ) * (2*Real.sqrt 2) := by
    have hk0 : (0 : ℝ) ≤ K := by positivity
    have hs : 0 ≤ 2*Real.sqrt 2 - 1 := by linarith
    nlinarith [mul_nonneg hk0 hs]
  have hcapacity : 3*M/2 ≤ (K : ℝ) * (2*Real.sqrt 2) :=
    hMbound.trans hscale
  obtain ⟨T, hT, hbound⟩ :=
    tp12b_scalar_background_exterior_lower K A r hA hr
  refine ⟨K, hK, ?_, T, hT, ?_⟩
  · intro J u X ρ hJ hX hρ
    exact tp12b_nonzeroSpinBackground_core_pos K J u X ρ M
      hJ hK hX hρ hM hcapacity
  · intro J E X u ρ hJ hE hu hX hcoord hρ
    have hmain := hbound E X u ρ M hE hu hX hcoord hρ
    have hfill : 0 ≤ (K : ℝ) * tp12b_completeSpinDensity J u := by
      exact mul_nonneg (by positivity)
        (le_of_lt (tp12b_completeSpinDensity_pos J u hJ))
    dsimp [tp12b_nonzeroSpinPhysicalBackground]
    linarith

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

/-!
Gate C R52: decisive necessity check for the terminal positivity theorem.
The physical balancing subtraction has a strictly positive coefficient
at the midpoint of its prescribed support.  Consequently, with a
fixed scalar multiplicity K and fixed nonzero J, the assembled
R50 background cannot be nonnegative for ALL nonnegative prescribed
subtraction amplitudes M.  This is a theorem about the exact formula,
not an added assumption, a bypass, or a claimed Gate C completion.
It shows that the terminal physical theorem must enforce the actual
relation of M to the seed or make its K choice depend on M as in R51b.
-/

theorem tp12b_scalarBackground_midpoint_exact (K : ℕ) (M : ℝ) :
    tp12b_ordinaryScalarBackground K (3/2) 1 0 M =
      (K : ℝ) * (2 * Real.sqrt 2) - 3*M/2 := by
  have hmid : (3 / 2 : ℝ) ∈ Set.Icc (1 : ℝ) 2 := by
    constructor <;> norm_num
  simp only [tp12b_ordinaryScalarBackground,
    tp12b_ordinarySeedWithDirectSubtraction,
    tp12b_directBalancingDensity, if_pos hmid,
    tp12b_balancingDensity]
  ring

theorem tp12b_nonzeroSpinBackground_fixedK_obstruction
    (K : ℕ) (J : ℤ) (hJ : J ≠ 0) :
    ∃ M : ℝ, 0 ≤ M ∧
      tp12b_nonzeroSpinPhysicalBackground K J (3/2) 1 0 M < 0 := by
  let C : ℝ := (K : ℝ) * (2 * Real.sqrt 2) +
    (K : ℝ) * tp12b_completeSpinDensity J (3/2)
  have hC : 0 ≤ C := by
    dsimp [C]
    apply add_nonneg
    · positivity
    · exact mul_nonneg (by positivity)
        (le_of_lt (tp12b_completeSpinDensity_pos J (3/2) hJ))
  refine ⟨C + 1, by linarith, ?_⟩
  dsimp [tp12b_nonzeroSpinPhysicalBackground]
  rw [tp12b_scalarBackground_midpoint_exact]
  dsimp [C] at hC
  dsimp [C]
  linarith

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

/-!
Gate C R53: sharp midpoint criterion for the actual assembled formula.
Unlike the older sufficient scalar-capacity condition, this is an exact
iff statement incorporating the complete nonzero-spin physical density.
It exposes the necessary physical relation between prescribed
balancing amplitude and the combined scalar plus lattice filler,
without importing or postulating that relation.
-/

theorem tp12b_nonzeroSpinBackground_midpoint_exact (K : ℕ)
    (J : ℤ) (M : ℝ) :
    tp12b_nonzeroSpinPhysicalBackground K J (3/2) 1 0 M =
      (K : ℝ) * (2 * Real.sqrt 2) +
        (K : ℝ) * tp12b_completeSpinDensity J (3/2) - 3*M/2 := by
  unfold tp12b_nonzeroSpinPhysicalBackground
  rw [tp12b_scalarBackground_midpoint_exact]
  ring

theorem tp12b_nonzeroSpinBackground_midpoint_criterion (K : ℕ)
    (J : ℤ) (M : ℝ) :
    0 ≤ tp12b_nonzeroSpinPhysicalBackground K J (3/2) 1 0 M ↔
      3*M/2 ≤ (K : ℝ) * (2 * Real.sqrt 2) +
        (K : ℝ) * tp12b_completeSpinDensity J (3/2) := by
  rw [tp12b_nonzeroSpinBackground_midpoint_exact]
  constructor <;> intro h <;> linarith

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

/-!
Gate C R54: exact physical lattice spin decomposition, including the
zero-spin axes and the unique zero vector.  The nonzero sectors are the
complete finite divisor sets certified at R49, while the zero-spin
sector is an infinite union of the two coordinate axes, not the empty
Finset returned by Int.divisorsAntidiag 0.  In particular the vacuum
is separated from the nonvacuum axis vectors.  No artificial
zero-spin regularization, divergent series value, or spectral atom is
introduced.  This is the exact lattice partition needed before any
analytic zero-spin sum can be certified.
-/

def tp12b_zeroSpinLattice : Set (ℤ × ℤ) :=
  {p | p.1 * p.2 = 0}

def tp12b_zeroSpinNonvacuum : Set (ℤ × ℤ) :=
  {p | p.1 * p.2 = 0 ∧ p ≠ (0,0)}

theorem tp12b_zeroSpinLattice_axes (p : ℤ × ℤ) :
    p ∈ tp12b_zeroSpinLattice ↔ p.1 = 0 ∨ p.2 = 0 := by
  simp [tp12b_zeroSpinLattice, mul_eq_zero]

theorem tp12b_zeroSpinNonvacuum_axes (p : ℤ × ℤ) :
    p ∈ tp12b_zeroSpinNonvacuum ↔
      (p.1 = 0 ∧ p.2 ≠ 0) ∨ (p.2 = 0 ∧ p.1 ≠ 0) := by
  rcases p with ⟨m,n⟩
  change (m * n = 0 ∧ (m,n) ≠ (0,0)) ↔
    (m = 0 ∧ n ≠ 0) ∨ (n = 0 ∧ m ≠ 0)
  constructor
  · rintro ⟨hmul, hneq⟩
    rcases mul_eq_zero.mp hmul with hm | hn
    · left
      refine ⟨hm, ?_⟩
      intro hn
      exact hneq (Prod.ext hm hn)
    · right
      refine ⟨hn, ?_⟩
      intro hm
      exact hneq (Prod.ext hm hn)
  · rintro (⟨hm, hn⟩ | ⟨hn, hm⟩)
    · refine ⟨mul_eq_zero.mpr (Or.inl hm), ?_⟩
      intro heq
      exact hn (congrArg Prod.snd heq)
    · refine ⟨mul_eq_zero.mpr (Or.inr hn), ?_⟩
      intro heq
      exact hm (congrArg Prod.fst heq)

theorem tp12b_zeroSpinLattice_vacuum_split (p : ℤ × ℤ) :
    p ∈ tp12b_zeroSpinLattice ↔
      p = (0,0) ∨ p ∈ tp12b_zeroSpinNonvacuum := by
  constructor
  · intro hp
    by_cases hv : p = (0,0)
    · exact Or.inl hv
    · exact Or.inr ⟨hp,hv⟩
  · rintro (rfl | hp)
    · simp [tp12b_zeroSpinLattice]
    · exact hp.1

theorem tp12b_allSpinLattice_partition (p : ℤ × ℤ) :
    (p ∈ tp12b_zeroSpinLattice) ∨
      (p.1 * p.2 ≠ 0 ∧
        p ∈ tp12b_completeSpinSector (p.1 * p.2)) := by
  by_cases hz : p.1 * p.2 = 0
  · exact Or.inl hz
  · refine Or.inr ⟨hz, ?_⟩
    exact (tp12b_completeSpinSector_exact (p.1 * p.2) hz p).mpr rfl

theorem tp12b_spinSectors_disjoint (J : ℤ) (hJ : J ≠ 0) :
    Disjoint tp12b_zeroSpinLattice
      (↑(tp12b_completeSpinSector J) : Set (ℤ × ℤ)) := by
  apply Set.disjoint_left.mpr
  intro p hz hp
  have h0 : p.1 * p.2 = 0 := hz
  have hprod : p.1 * p.2 = J :=
    (tp12b_completeSpinSector_exact J hJ p).mp hp
  exact hJ (hprod.symm.trans h0)

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

/-!
Gate C R55: eliminate a spectral bookkeeping ambiguity before the
zero-spin analytic construction. Mathlib's complete divisor sector is
empty at J=0 BY DEFINITION; this cannot be used as the physical
zero-spin sector. For nonzero J the existing fixed-spin finite
truncations are exactly the intersections with the complete
physical divisor sector. At J=0 the finite truncations instead
select the two lattice axes. These equalities identify the correct
index sets for an eventual zero-spin spectral sum without inventing
a convergence or normalization assumption.
-/

theorem tp12b_completeSpinSector_zero_empty :
    tp12b_completeSpinSector 0 = ∅ := by
  simp [tp12b_completeSpinSector]

theorem tp12b_fixedSpinSlice_complete_inter (S : Finset (ℤ × ℤ))
    (J : ℤ) (hJ : J ≠ 0) :
    tp12b_fixedSpinSlice S J =
      S ∩ tp12b_completeSpinSector J := by
  ext p
  simp only [tp12b_fixedSpinSlice, Finset.mem_filter, Finset.mem_inter]
  rw [tp12b_completeSpinSector_exact J hJ p]

theorem tp12b_zeroSpinSlice_exact (S : Finset (ℤ × ℤ))
    (p : ℤ × ℤ) :
    p ∈ tp12b_fixedSpinSlice S 0 ↔
      p ∈ S ∧ p ∈ tp12b_zeroSpinLattice := by
  simp only [tp12b_fixedSpinSlice, Finset.mem_filter,
    tp12b_zeroSpinLattice, Set.mem_setOf_eq]

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

/-!
Gate C R56: exact normalization and integrability of the ACTUAL
Gaussian radius-averaging weight used in the physical nonzero-spin
branch construction. This is the full-line radius integral, not the
previous scalar-half-line partition probe. No integrability or
normalization axiom is admitted. This does not yet prove summability
of the infinitely many zero-spin axis states or the physical
spectral normalization of their energy pushforward.
-/

theorem tp12b_radiusGaussianWeight_integrable :
    MeasureTheory.Integrable tp12b_radiusGaussianWeight
      MeasureTheory.volume := by
  unfold tp12b_radiusGaussianWeight
  have h := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1))
  have h' : MeasureTheory.Integrable
      (fun r : ℝ => Real.exp (-(1 : ℝ) * r ^ 2))
      MeasureTheory.volume := h
  convert h'.div_const (Real.sqrt Real.pi) using 1
  funext r
  ring

theorem tp12b_radiusGaussianWeight_normalized :
    (∫ r : ℝ, tp12b_radiusGaussianWeight r
      ∂MeasureTheory.volume) = 1 := by
  unfold tp12b_radiusGaussianWeight
  rw [MeasureTheory.integral_div]
  have heq : (fun r : ℝ => Real.exp (-(r^2))) =
      (fun r : ℝ => Real.exp (-(1 : ℝ) * r^2)) := by
    funext r
    ring
  rw [heq, integral_gaussian]
  simp only [div_one]
  exact div_self (ne_of_gt (Real.sqrt_pos.2 Real.pi_pos))

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

/-!
Gate C R57: ACTUAL infinite zero-spin coordinate-axis Gaussian sums.
For every positive modular height y and every finite real radius r,
the nonvacuum momentum and winding axes each have a convergent
thermal Gaussian series. We use Mathlib's genuine domination theorem
Real.summable_exp_nat_mul_of_ge, rather than postulating convergence.
The n=0 term is excluded so that the vacuum is not double-counted.
The two positive/nonnegative charge signs each contribute multiplicity 2.
This establishes pointwise thermal convergence of the zero-spin
partition sector. Its inverse Laplace spectral density and interchange
with the radius integral remain further analytic obligations.
-/

def tp12b_zeroAxisGaussianTerm (a : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-a * ((n + 1 : ℕ) : ℝ)^2)

theorem tp12b_zeroAxisGaussian_summable (a : ℝ) (ha : 0 < a) :
    Summable (tp12b_zeroAxisGaussianTerm a) := by
  have hc : -a < 0 := neg_lt_zero.mpr ha
  have hbound : ∀ n : ℕ, (n : ℝ) ≤ (((n + 1 : ℕ) : ℝ)^2) := by
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hsucc : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hsucc]
    nlinarith [sq_nonneg (n : ℝ)]
  have hbase : Summable
      (fun n : ℕ => Real.exp ((n : ℝ) * (-a))) :=
    Real.summable_exp_nat_mul_iff.mpr hc
  have hgauss : Summable
      (fun n : ℕ => Real.exp
        (-a * (((n + 1 : ℕ) : ℝ)^2))) :=
    hbase.of_nonneg_of_le
      (fun n => (Real.exp_pos _).le)
      (fun n => Real.exp_monotone (by
        calc
          -a * (((n + 1 : ℕ) : ℝ)^2) ≤
              -a * (n : ℝ) :=
            mul_le_mul_of_nonpos_left (hbound n) (neg_nonpos.mpr ha.le)
          _ = (n : ℝ) * (-a) := by ring))
  exact hgauss

def tp12b_zeroSpinThermalAxisTerm (y r : ℝ) (n : ℕ) : ℝ :=
  2 * tp12b_zeroAxisGaussianTerm
      (2 * Real.pi * y * Real.exp (2*r)) n +
    2 * tp12b_zeroAxisGaussianTerm
      (2 * Real.pi * y * Real.exp (-(2*r))) n

theorem tp12b_zeroSpinThermalAxis_summable (y r : ℝ) (hy : 0 < y) :
    Summable (tp12b_zeroSpinThermalAxisTerm y r) := by
  have ha : 0 < 2 * Real.pi * y * Real.exp (2*r) := by positivity
  have hb : 0 < 2 * Real.pi * y * Real.exp (-(2*r)) := by positivity
  have h1 := tp12b_zeroAxisGaussian_summable
    (2 * Real.pi * y * Real.exp (2*r)) ha
  have h2 := tp12b_zeroAxisGaussian_summable
    (2 * Real.pi * y * Real.exp (-(2*r))) hb
  unfold tp12b_zeroSpinThermalAxisTerm
  exact (h1.mul_left 2).add (h2.mul_left 2)

def tp12b_zeroSpinThermalPartition (y r : ℝ) : ℝ :=
  ∑' n : ℕ, tp12b_zeroSpinThermalAxisTerm y r n

theorem tp12b_zeroSpinThermalPartition_wellDefined (y r : ℝ)
    (hy : 0 < y) :
    Summable (tp12b_zeroSpinThermalAxisTerm y r) :=
  tp12b_zeroSpinThermalAxis_summable y r hy

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12b_zeroAxisGaussian_inverse_bound (a : ℝ) (ha : 0 < a)
    (n : ℕ) :
    tp12b_zeroAxisGaussianTerm a n ≤
      (1 / a) * (1 / ((n : ℝ)+1)^2) := by
  have hn : 0 < (n : ℝ)+1 := by positivity
  let z : ℝ := a * ((n : ℝ)+1)^2
  have hz : 0 < z := by dsimp [z]; positivity
  have he : z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
  have h := (div_le_div_iff₀ (Real.exp_pos z) hz).2
    (show (1 : ℝ) * z ≤ 1 * Real.exp z by simpa using he)
  have hcast : ((n+1 : ℕ) : ℝ) = (n : ℝ)+1 := by push_cast; ring
  unfold tp12b_zeroAxisGaussianTerm
  rw [hcast]
  rw [show -a * ((n : ℝ)+1)^2 = -z by dsimp [z]; ring]
  rw [Real.exp_neg, ← one_div]
  calc
    1 / Real.exp z ≤ 1 / z := h
    _ = _ := by dsimp [z]; field_simp

theorem tp12b_zeroAxisGaussian_tsum_bound (a : ℝ) (ha : 0 < a) :
    (∑' n : ℕ, tp12b_zeroAxisGaussianTerm a n) ≤
      (1/a) * (∑' n : ℕ, 1 / ((n : ℝ)+1)^2) := by
  have hs := tp12b_inverse_square_summable.mul_left (1/a)
  have h := (tp12b_zeroAxisGaussian_summable a ha).tsum_le_tsum
    (tp12b_zeroAxisGaussian_inverse_bound a ha) hs
  simpa only [tsum_mul_left] using h

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory

def tp12b_zeroRadiusTerm (y : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  tp12b_radiusGaussianWeight r * tp12b_zeroSpinThermalAxisTerm y r n

def tp12b_zeroRadiusMajor (y r : ℝ) : ℝ :=
  (4 * Real.exp 2 / (2 * Real.pi * y * Real.sqrt Real.pi)) *
    Real.exp (-(1/2 : ℝ) * r^2)

theorem tp12b_zeroRadiusMajor_integrable (y : ℝ) :
    Integrable (tp12b_zeroRadiusMajor y) volume := by
  unfold tp12b_zeroRadiusMajor
  exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1/2)).const_mul _

theorem tp12b_zeroRadiusTerm_nonneg (y : ℝ) (n : ℕ) (r : ℝ) :
    0 ≤ tp12b_zeroRadiusTerm y n r := by
  unfold tp12b_zeroRadiusTerm tp12b_radiusGaussianWeight
    tp12b_zeroSpinThermalAxisTerm tp12b_zeroAxisGaussianTerm
  positivity

theorem tp12b_zeroRadiusTerm_bound (y : ℝ) (hy : 0 < y) (n : ℕ) (r : ℝ) :
    tp12b_zeroRadiusTerm y n r ≤
      tp12b_zeroRadiusMajor y r * (1 / ((n : ℝ)+1)^2) := by
  let c : ℝ := 2 * Real.pi * y
  let d : ℝ := 1 / ((n : ℝ)+1)^2
  have hc : 0 < c := by dsimp [c]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hp := tp12b_zeroAxisGaussian_inverse_bound (c * Real.exp (2*r))
    (mul_pos hc (Real.exp_pos _)) n
  have hm := tp12b_zeroAxisGaussian_inverse_bound (c * Real.exp (-(2*r)))
    (mul_pos hc (Real.exp_pos _)) n
  have hs : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hw : 0 ≤ tp12b_radiusGaussianWeight r := by
    unfold tp12b_radiusGaussianWeight; positivity
  have h1 : Real.exp (-(r^2) - 2*r) ≤ Real.exp (2 - (1/2 : ℝ)*r^2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (r+2)])
  have h2 : Real.exp (-(r^2) + 2*r) ≤ Real.exp (2 - (1/2 : ℝ)*r^2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (r-2)])
  calc
    tp12b_zeroRadiusTerm y n r ≤ tp12b_radiusGaussianWeight r *
        (2 * ((1/(c * Real.exp (2*r))) * d) +
         2 * ((1/(c * Real.exp (-(2*r)))) * d)) := by
      unfold tp12b_zeroRadiusTerm tp12b_zeroSpinThermalAxisTerm
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hp (by norm_num))
          (mul_le_mul_of_nonneg_left hm (by norm_num))) hw
    _ = (2/(c * Real.sqrt Real.pi)) *
        (Real.exp (-(r^2)-2*r) + Real.exp (-(r^2)+2*r)) * d := by
      unfold tp12b_radiusGaussianWeight
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_neg]
      field_simp [ne_of_gt hc, ne_of_gt hs, Real.exp_ne_zero]
      <;> ring
    _ ≤ (2/(c * Real.sqrt Real.pi)) *
        (Real.exp (2-(1/2 : ℝ)*r^2) + Real.exp (2-(1/2 : ℝ)*r^2)) * d :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)) hd
    _ = _ := by
      unfold tp12b_zeroRadiusMajor
      rw [sub_eq_add_neg, Real.exp_add]
      dsimp [c,d]
      ring

theorem tp12b_zeroRadiusTerm_integrable (y : ℝ) (hy : 0 < y) (n : ℕ) :
    Integrable (tp12b_zeroRadiusTerm y n) volume := by
  have hcont : Continuous (tp12b_zeroRadiusTerm y n) := by
    unfold tp12b_zeroRadiusTerm tp12b_radiusGaussianWeight
      tp12b_zeroSpinThermalAxisTerm tp12b_zeroAxisGaussianTerm
    fun_prop
  apply ((tp12b_zeroRadiusMajor_integrable y).mul_const
    (1 / ((n : ℝ)+1)^2)).mono' hcont.aestronglyMeasurable
  filter_upwards [] with r
  rw [Real.norm_eq_abs, abs_of_nonneg (tp12b_zeroRadiusTerm_nonneg y n r)]
  exact tp12b_zeroRadiusTerm_bound y hy n r

theorem tp12b_zeroRadius_integral_norm_summable (y : ℝ) (hy : 0 < y) :
    Summable (fun n : ℕ => ∫ r : ℝ, ‖tp12b_zeroRadiusTerm y n r‖ ∂volume) := by
  apply Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _)) _
    (tp12b_inverse_square_summable.mul_left (∫ r : ℝ, tp12b_zeroRadiusMajor y r ∂volume))
  intro n
  rw [← integral_mul_const]
  apply integral_mono_ae (tp12b_zeroRadiusTerm_integrable y hy n).norm
    ((tp12b_zeroRadiusMajor_integrable y).mul_const _)
  filter_upwards [] with r
  rw [Real.norm_eq_abs, abs_of_nonneg (tp12b_zeroRadiusTerm_nonneg y n r)]
  exact tp12b_zeroRadiusTerm_bound y hy n r

theorem tp12b_zeroRadius_partition_integrable (y : ℝ) (hy : 0 < y) :
    Integrable (fun r : ℝ => tp12b_radiusGaussianWeight r *
      tp12b_zeroSpinThermalPartition y r) volume := by
  have hm (n : ℕ) : Measurable (tp12b_zeroRadiusTerm y n) := by
    unfold tp12b_zeroRadiusTerm tp12b_radiusGaussianWeight
      tp12b_zeroSpinThermalAxisTerm tp12b_zeroAxisGaussianTerm
    fun_prop
  have hmeas : Measurable (fun r : ℝ => ∑' n, tp12b_zeroRadiusTerm y n r) :=
    by
      apply measurable_of_tendsto_metrizable
        (f := fun n r => ∑ k ∈ Finset.range n, tp12b_zeroRadiusTerm y k r)
      · intro n
        exact Finset.measurable_sum _ (fun k _ => hm k)
      · rw [tendsto_pi_nhds]
        intro r
        exact ((tp12b_zeroSpinThermalAxis_summable y r hy).mul_left
          (tp12b_radiusGaussianWeight r)).hasSum.tendsto_sum_nat
  have heq (r : ℝ) : (∑' n, tp12b_zeroRadiusTerm y n r) =
      tp12b_radiusGaussianWeight r * tp12b_zeroSpinThermalPartition y r := by
    unfold tp12b_zeroRadiusTerm tp12b_zeroSpinThermalPartition
    exact tsum_mul_left
  have hs (r : ℝ) : Summable (fun n => tp12b_zeroRadiusTerm y n r) :=
    (tp12b_zeroSpinThermalAxis_summable y r hy).mul_left _
  have hdom (r : ℝ) := (hs r).tsum_le_tsum
    (fun n => tp12b_zeroRadiusTerm_bound y hy n r)
    (tp12b_inverse_square_summable.mul_left (tp12b_zeroRadiusMajor y r))
  have h := (tp12b_zeroRadiusMajor_integrable y).mul_const
    (∑' n : ℕ, 1 / ((n : ℝ)+1)^2)
  apply h.mono' (by simpa only [heq] using hmeas.aestronglyMeasurable)
  filter_upwards [] with r
  rw [← heq r, Real.norm_eq_abs, abs_of_nonneg
    (tsum_nonneg (fun n => tp12b_zeroRadiusTerm_nonneg y n r))]
  simpa only [tsum_mul_left] using hdom r

theorem tp12b_zeroRadius_integral_interchange (y : ℝ) (hy : 0 < y) :
    (∑' n : ℕ, ∫ r : ℝ, tp12b_zeroRadiusTerm y n r ∂volume) =
      ∫ r : ℝ, tp12b_radiusGaussianWeight r *
        tp12b_zeroSpinThermalPartition y r ∂volume := by
  rw [integral_tsum_of_summable_integral_norm
    (tp12b_zeroRadiusTerm_integrable y hy)
    (tp12b_zeroRadius_integral_norm_summable y hy)]
  apply integral_congr_ae
  filter_upwards [] with r
  unfold tp12b_zeroRadiusTerm tp12b_zeroSpinThermalPartition
  exact tsum_mul_left

end
end WP14.Terminal

#check MeasureTheory.integral_image_eq_integral_abs_deriv_smul

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

def tp12b_axisMap (a r : ℝ) : ℝ := a * Real.exp r

def tp12b_axisDensity (a u : ℝ) : ℝ :=
  tp12b_radiusGaussianWeight (Real.log (u / a)) / u

theorem tp12b_axisMap_image (a : ℝ) (ha : 0 < a) :
    tp12b_axisMap a '' (Set.univ : Set ℝ) = Set.Ioi 0 := by
  ext u
  constructor
  · rintro ⟨r, _, rfl⟩
    exact mul_pos ha (Real.exp_pos _)
  · intro hu
    have hu' : 0 < u := hu
    refine ⟨Real.log (u/a), Set.mem_univ _, ?_⟩
    unfold tp12b_axisMap
    rw [Real.exp_log (div_pos hu' ha)]
    field_simp

theorem tp12b_axisMap_deriv (a r : ℝ) :
    HasDerivAt (tp12b_axisMap a) (tp12b_axisMap a r) r := by
  exact (Real.hasDerivAt_exp r).const_mul a

theorem tp12b_axisMap_injective (a : ℝ) (ha : 0 < a) :
    Function.Injective (tp12b_axisMap a) := by
  intro x y h
  apply Real.exp_injective
  exact mul_left_cancel₀ (ne_of_gt ha) h

theorem tp12b_axisDensity_change (a : ℝ) (ha : 0 < a) (g : ℝ → ℝ) :
    (∫ u in Set.Ioi (0 : ℝ), tp12b_axisDensity a u * g u) =
      ∫ r : ℝ, tp12b_radiusGaussianWeight r * g (tp12b_axisMap a r) := by
  have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := (Set.univ : Set ℝ)) (f := tp12b_axisMap a)
    (f' := tp12b_axisMap a) MeasurableSet.univ
    (fun x _ => (tp12b_axisMap_deriv a x).hasDerivWithinAt)
    (tp12b_axisMap_injective a ha).injOn
    (fun u => tp12b_axisDensity a u * g u)
  rw [tp12b_axisMap_image a ha, MeasureTheory.setIntegral_univ] at h
  rw [h]
  apply integral_congr_ae
  filter_upwards [] with x
  have hp : 0 < tp12b_axisMap a x := mul_pos ha (Real.exp_pos _)
  have hl : Real.log (tp12b_axisMap a x / a) = x := by
    unfold tp12b_axisMap
    rw [show a * Real.exp x / a = Real.exp x by field_simp]
    exact Real.log_exp x
  rw [smul_eq_mul, abs_of_pos hp]
  unfold tp12b_axisDensity
  rw [hl]
  field_simp
  <;> ring

theorem tp12b_axisDensity_normalized (a : ℝ) (ha : 0 < a) :
    (∫ u in Set.Ioi (0 : ℝ), tp12b_axisDensity a u) = 1 := by
  simpa only [mul_one, tp12b_radiusGaussianWeight_normalized] using
    tp12b_axisDensity_change a ha (fun _ => 1)

theorem tp12b_axisDensity_thermal (a : ℝ) (ha : 0 < a) (y : ℝ) :
    (∫ u in Set.Ioi (0 : ℝ), tp12b_axisDensity a u *
      Real.exp (-2 * Real.pi * y * u^2)) =
    ∫ r : ℝ, tp12b_radiusGaussianWeight r *
      Real.exp (-2 * Real.pi * y * (a * Real.exp r)^2) :=
  tp12b_axisDensity_change a ha _

theorem tp12b_axisDensity_four_normalized (a : ℝ) (ha : 0 < a) :
    (∫ u in Set.Ioi (0 : ℝ), 4 * tp12b_axisDensity a u) = 4 := by
  rw [integral_const_mul, tp12b_axisDensity_normalized a ha]
  ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

theorem tp12b_radiusGaussianWeight_even (r : ℝ) :
    tp12b_radiusGaussianWeight (-r) = tp12b_radiusGaussianWeight r := by
  unfold tp12b_radiusGaussianWeight
  rw [neg_sq]

theorem tp12b_axisThermal_integrable (a y : ℝ) (hy : 0 < y) :
    Integrable (fun r : ℝ => tp12b_radiusGaussianWeight r *
      Real.exp (-2 * Real.pi * y * (a * Real.exp r)^2)) volume := by
  apply tp12b_radiusGaussianWeight_integrable.mono'
  · apply Continuous.aestronglyMeasurable
    unfold tp12b_radiusGaussianWeight
    fun_prop
  · filter_upwards [] with r
    have hw : 0 ≤ tp12b_radiusGaussianWeight r := by
      unfold tp12b_radiusGaussianWeight
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right hw (Real.exp_le_one_iff.mpr (by
      have hp : 0 ≤ 2 * Real.pi * y := by positivity
      nlinarith [mul_nonneg hp (sq_nonneg (a * Real.exp r))]))

theorem tp12b_axisThermal_reflection (a y : ℝ) :
    (∫ r : ℝ, tp12b_radiusGaussianWeight r *
      Real.exp (-2 * Real.pi * y * (a * Real.exp (-r))^2)) =
    ∫ r : ℝ, tp12b_radiusGaussianWeight r *
      Real.exp (-2 * Real.pi * y * (a * Real.exp r)^2) := by
  let f : ℝ → ℝ := fun r => tp12b_radiusGaussianWeight r *
    Real.exp (-2 * Real.pi * y * (a * Real.exp r)^2)
  calc
    _ = ∫ r : ℝ, f (-r) := by
      apply integral_congr_ae
      filter_upwards [] with r
      simp only [f, tp12b_radiusGaussianWeight_even]
    _ = ∫ r : ℝ, f r := by
      first
      | exact integral_comp_neg f
      | exact (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding f
      | exact (MeasureTheory.measurePreserving_neg (volume : Measure ℝ)).integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding f

theorem tp12b_zeroRadius_fourfold_thermal (y : ℝ) (hy : 0 < y) (n : ℕ) :
    (∫ r : ℝ, tp12b_zeroRadiusTerm y n r) =
      ∫ u in Set.Ioi (0 : ℝ), (4 * tp12b_axisDensity ((n : ℝ)+1) u) *
        Real.exp (-2 * Real.pi * y * u^2) := by
  let a : ℝ := (n : ℝ)+1
  have ha : 0 < a := by dsimp [a]; positivity
  let f : ℝ → ℝ := fun r => tp12b_radiusGaussianWeight r *
    Real.exp (-2 * Real.pi * y * (a * Real.exp r)^2)
  have hf : Integrable f volume := tp12b_axisThermal_integrable a y hy
  have hg : Integrable (fun r : ℝ => f (-r)) volume := by
    first
    | exact hf.comp_neg
    | exact hf.comp_measurePreserving (Measure.measurePreserving_neg (volume : Measure ℝ))
    | exact hf.comp_measurePreserving (MeasureTheory.measurePreserving_neg (volume : Measure ℝ))
  have heq (r : ℝ) : tp12b_zeroRadiusTerm y n r = 2 * f r + 2 * f (-r) := by
    unfold tp12b_zeroRadiusTerm tp12b_zeroSpinThermalAxisTerm tp12b_zeroAxisGaussianTerm
    simp only [f, tp12b_radiusGaussianWeight_even]
    push_cast
    have h1 : Real.exp (2*r) = (Real.exp r)^2 := by
      rw [show 2*r = r+r by ring, Real.exp_add]; ring
    have h2 : Real.exp (-(2*r)) = (Real.exp (-r))^2 := by
      rw [show -(2*r) = -r + -r by ring, Real.exp_add]; ring
    rw [h1,h2]
    dsimp [a]
    congr 1 <;> ring_nf
  have hr : (∫ r : ℝ, f (-r)) = ∫ r : ℝ, f r := by
    simpa only [f, tp12b_radiusGaussianWeight_even] using tp12b_axisThermal_reflection a y
  calc
    _ = ∫ r : ℝ, (2 * f r + 2 * f (-r)) := integral_congr_ae (Filter.Eventually.of_forall heq)
    _ = 4 * (∫ r : ℝ, f r) := by
      rw [integral_add (hf.const_mul 2) (hg.const_mul 2), integral_const_mul, integral_const_mul, hr]
      ring
    _ = _ := by
      rw [← tp12b_axisDensity_thermal a ha y]
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with u
      ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

def tp12b_scalarAxisDensity (n : ℕ) (u : ℝ) : ℝ :=
  4 * tp12b_axisDensity ((n : ℝ)+1) u

def tp12b_scalarAxisThermal (y : ℝ) (n : ℕ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), tp12b_scalarAxisDensity n u *
    Real.exp (-2 * Real.pi * y * u^2)

theorem tp12b_scalarAxisDensity_normalized (n : ℕ) :
    (∫ u in Set.Ioi (0 : ℝ), tp12b_scalarAxisDensity n u) = 4 := by
  exact tp12b_axisDensity_four_normalized _ (by positivity)

theorem tp12b_scalarAxisDensity_nonneg (n : ℕ) (u : ℝ) (hu : 0 < u) :
    0 ≤ tp12b_scalarAxisDensity n u := by
  unfold tp12b_scalarAxisDensity tp12b_axisDensity tp12b_radiusGaussianWeight
  positivity

theorem tp12b_scalarAxisThermal_summable (y : ℝ) (hy : 0 < y) :
    Summable (tp12b_scalarAxisThermal y) := by
  have h := tp12b_zeroRadius_integral_norm_summable y hy
  have heq (n : ℕ) : (∫ r : ℝ, ‖tp12b_zeroRadiusTerm y n r‖) =
      tp12b_scalarAxisThermal y n := by
    calc
      _ = ∫ r : ℝ, tp12b_zeroRadiusTerm y n r := by
        apply integral_congr_ae
        filter_upwards [] with r
        exact Real.norm_of_nonneg (tp12b_zeroRadiusTerm_nonneg y n r)
      _ = _ := tp12b_zeroRadius_fourfold_thermal y hy n
  simpa only [heq] using h

theorem tp12b_scalarAxisThermal_nonneg (y : ℝ) (n : ℕ) :
    0 ≤ tp12b_scalarAxisThermal y n := by
  unfold tp12b_scalarAxisThermal
  apply setIntegral_nonneg measurableSet_Ioi
  intro u hu
  exact mul_nonneg (tp12b_scalarAxisDensity_nonneg n u hu) (Real.exp_pos _).le

theorem tp12b_zeroSpin_spectral_representation (y : ℝ) (hy : 0 < y) :
    (∫ r : ℝ, tp12b_radiusGaussianWeight r *
      tp12b_zeroSpinThermalPartition y r) =
      ∑' n : ℕ, tp12b_scalarAxisThermal y n := by
  rw [← tp12b_zeroRadius_integral_interchange y hy]
  apply tsum_congr
  intro n
  exact tp12b_zeroRadius_fourfold_thermal y hy n

theorem tp12b_zeroSpin_spectral_certificate (y : ℝ) (hy : 0 < y) :
    Summable (tp12b_scalarAxisThermal y) ∧
    (∀ n, (∫ u in Set.Ioi (0 : ℝ), tp12b_scalarAxisDensity n u) = 4) ∧
    (∀ n u, 0 < u → 0 ≤ tp12b_scalarAxisDensity n u) ∧
    (∫ r : ℝ, tp12b_radiusGaussianWeight r *
      tp12b_zeroSpinThermalPartition y r) =
      ∑' n : ℕ, tp12b_scalarAxisThermal y n :=
  ⟨tp12b_scalarAxisThermal_summable y hy,
    tp12b_scalarAxisDensity_normalized,
    tp12b_scalarAxisDensity_nonneg,
    tp12b_zeroSpin_spectral_representation y hy⟩

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

def tp12b_scalarCompletionScale (n : ℕ) : ℝ :=
  ((n : ℝ)+1) / Real.sqrt 2

def tp12b_scalarCompletionDensity (n : ℕ) (v : ℝ) : ℝ :=
  if 0 < v then 4 * tp12b_axisDensity (tp12b_scalarCompletionScale n) v else 0

theorem tp12b_scalarCompletionScale_pos (n : ℕ) :
    0 < tp12b_scalarCompletionScale n := by
  unfold tp12b_scalarCompletionScale
  positivity

theorem tp12b_scalarCompletionDensity_formula (n : ℕ) (v : ℝ) (hv : 0 < v) :
    tp12b_scalarCompletionDensity n v =
      4 * tp12b_radiusGaussianWeight (Real.log (Real.sqrt 2 * v / ((n : ℝ)+1))) / v := by
  unfold tp12b_scalarCompletionDensity tp12b_axisDensity tp12b_scalarCompletionScale
  rw [if_pos hv]
  rw [show v / (((n : ℝ)+1) / Real.sqrt 2) =
      Real.sqrt 2 * v / ((n : ℝ)+1) by
        have hn : (n : ℝ)+1 ≠ 0 := by positivity
        have hs : Real.sqrt 2 ≠ 0 := by positivity
        field_simp [hn, hs] <;> ring]
  ring

theorem tp12b_scalarCompletionDensity_pos (n : ℕ) (v : ℝ) (hv : 0 < v) :
    0 < tp12b_scalarCompletionDensity n v := by
  rw [tp12b_scalarCompletionDensity_formula n v hv]
  exact div_pos (mul_pos (by norm_num) (tp12b_radiusGaussianWeight_pos _)) hv

theorem tp12b_scalarCompletionDensity_threshold (n : ℕ) :
    tp12b_scalarCompletionDensity n 0 = 0 := by
  simp [tp12b_scalarCompletionDensity]

theorem tp12b_scalarCompletionDensity_normalized (n : ℕ) :
    (∫ v in Set.Ioi (0 : ℝ), tp12b_scalarCompletionDensity n v) = 4 := by
  rw [← tp12b_axisDensity_four_normalized _ (tp12b_scalarCompletionScale_pos n)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  exact if_pos hv

theorem tp12b_scalarCompletionDensity_no_atom (n : ℕ) (v : ℝ) :
    (∫ x in ({v} : Set ℝ), tp12b_scalarCompletionDensity n x) = 0 := by
  simp

theorem tp12b_scalarCompletion_thermal (y : ℝ) (n : ℕ) :
    (∫ v in Set.Ioi (0 : ℝ), tp12b_scalarCompletionDensity n v *
      Real.exp (-2 * Real.pi * y * v^2)) =
      tp12b_scalarAxisThermal (y/2) n := by
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hs2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  calc
    _ = ∫ v in Set.Ioi (0 : ℝ), 4 * (tp12b_axisDensity
        (tp12b_scalarCompletionScale n) v * Real.exp (-2 * Real.pi * y * v^2)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro v hv
      have hv' : 0 < v := hv
      change tp12b_scalarCompletionDensity n v * Real.exp (-2 * Real.pi * y * v^2) = _
      simp only [tp12b_scalarCompletionDensity, if_pos hv']
      ring
    _ = 4 * (∫ r : ℝ, tp12b_radiusGaussianWeight r *
        Real.exp (-2 * Real.pi * y * (tp12b_scalarCompletionScale n * Real.exp r)^2)) := by
      rw [integral_const_mul, tp12b_axisDensity_thermal _ (tp12b_scalarCompletionScale_pos n)]
    _ = _ := by
      unfold tp12b_scalarAxisThermal tp12b_scalarAxisDensity
      rw [show (fun u : ℝ => 4 * tp12b_axisDensity ((n : ℝ)+1) u *
          Real.exp (-2 * Real.pi * (y/2) * u^2)) =
          (fun u : ℝ => 4 * (tp12b_axisDensity ((n : ℝ)+1) u *
          Real.exp (-2 * Real.pi * (y/2) * u^2))) by funext u; ring]
      rw [integral_const_mul, tp12b_axisDensity_thermal _ (by positivity)]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with r
      congr 2
      unfold tp12b_scalarCompletionScale
      field_simp <;> rw [hs2] <;> ring

theorem tp12b_scalarCompletion_spectral (y : ℝ) (hy : 0 < y) :
    Summable (fun n : ℕ => ∫ v in Set.Ioi (0 : ℝ),
      tp12b_scalarCompletionDensity n v * Real.exp (-2 * Real.pi * y * v^2)) ∧
    (∫ r : ℝ, tp12b_radiusGaussianWeight r *
      tp12b_zeroSpinThermalPartition (y/2) r) =
      ∑' n : ℕ, ∫ v in Set.Ioi (0 : ℝ),
        tp12b_scalarCompletionDensity n v * Real.exp (-2 * Real.pi * y * v^2) := by
  simp only [tp12b_scalarCompletion_thermal]
  exact ⟨tp12b_scalarAxisThermal_summable _ (by positivity),
    tp12b_zeroSpin_spectral_representation _ (by positivity)⟩

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology

def tp12b_scalarDensityTotal (v : ℝ) : ℝ :=
  ∑' n : ℕ, tp12b_scalarCompletionDensity n v

def tp12b_scalarDensityBound : ℝ :=
  8 * Real.exp 1 / Real.sqrt Real.pi

theorem tp12b_scalarCompletionDensity_bound (n : ℕ) (v : ℝ) :
    0 ≤ tp12b_scalarCompletionDensity n v ∧
    tp12b_scalarCompletionDensity n v ≤
      tp12b_scalarDensityBound * max v 0 * (1 / ((n : ℝ)+1)^2) := by
  by_cases hv : 0 < v
  · have hn : 0 < (n : ℝ)+1 := by positivity
    have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
    let x : ℝ := Real.sqrt 2 * v / ((n : ℝ)+1)
    have hx : 0 < x := by dsimp [x]; positivity
    have he : Real.exp (-(Real.log x)^2) ≤ Real.exp 1 * x^2 := by
      calc
        _ ≤ Real.exp (1 + 2 * Real.log x) :=
          Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (Real.log x + 1)])
        _ = _ := by
          rw [Real.exp_add, show 2 * Real.log x = Real.log x + Real.log x by ring,
            Real.exp_add, Real.exp_log hx]
          ring
    constructor
    · exact (tp12b_scalarCompletionDensity_pos n v hv).le
    · rw [tp12b_scalarCompletionDensity_formula n v hv, max_eq_left hv.le]
      unfold tp12b_radiusGaussianWeight tp12b_scalarDensityBound
      change 4 * (Real.exp (-(Real.log x)^2) / Real.sqrt Real.pi) / v ≤ _
      calc
        _ ≤ 4 * (Real.exp 1 * x^2 / Real.sqrt Real.pi) / v := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he hp.le) (by norm_num)) hv.le
        _ = _ := by
          dsimp [x]
          have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
          field_simp [ne_of_gt hv, ne_of_gt hn, ne_of_gt hp]
          <;> rw [mul_pow, hs] <;> ring
  · simp [tp12b_scalarCompletionDensity, hv, max_eq_right (le_of_not_gt hv)]

theorem tp12b_scalarDensityTotal_summable (v : ℝ) :
    Summable (fun n : ℕ => tp12b_scalarCompletionDensity n v) :=
  Summable.of_nonneg_of_le
    (fun n => (tp12b_scalarCompletionDensity_bound n v).1)
    (fun n => (tp12b_scalarCompletionDensity_bound n v).2)
    (tp12b_inverse_square_summable.mul_left (tp12b_scalarDensityBound * max v 0))

theorem tp12b_scalarDensityTotal_bound (v : ℝ) :
    0 ≤ tp12b_scalarDensityTotal v ∧
    tp12b_scalarDensityTotal v ≤
      tp12b_scalarDensityBound * max v 0 * (∑' n : ℕ, 1 / ((n : ℝ)+1)^2) := by
  unfold tp12b_scalarDensityTotal
  constructor
  · exact tsum_nonneg (fun n => (tp12b_scalarCompletionDensity_bound n v).1)
  · have h := (tp12b_scalarDensityTotal_summable v).tsum_le_tsum
      (fun n => (tp12b_scalarCompletionDensity_bound n v).2)
      (tp12b_inverse_square_summable.mul_left (tp12b_scalarDensityBound * max v 0))
    simpa only [tsum_mul_left] using h

theorem tp12b_scalarDensityTotal_threshold_limit :
    Tendsto tp12b_scalarDensityTotal (𝓝 0) (𝓝 0) := by
  have hc : Continuous (fun v : ℝ => tp12b_scalarDensityBound * max v 0 *
      (∑' n : ℕ, 1 / ((n : ℝ)+1)^2)) := by fun_prop
  have ht := hc.continuousAt (x := (0 : ℝ))
  have ht' : Tendsto (fun v : ℝ => tp12b_scalarDensityBound * max v 0 *
      (∑' n : ℕ, 1 / ((n : ℝ)+1)^2)) (𝓝 0) (𝓝 0) := by
    simpa [ContinuousAt] using ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
    (fun v => (tp12b_scalarDensityTotal_bound v).1)
    (fun v => (tp12b_scalarDensityTotal_bound v).2)

def tp12b_fullLatticeContinuousDensity (J : ℤ) (v : ℝ) : ℝ :=
  if J = 0 then tp12b_scalarDensityTotal v else tp12b_completeSpinDensity J v

theorem tp12b_fullLatticeContinuousDensity_scalar (v : ℝ) :
    tp12b_fullLatticeContinuousDensity 0 v = tp12b_scalarDensityTotal v := by
  simp [tp12b_fullLatticeContinuousDensity]

theorem tp12b_fullLatticeContinuousDensity_nonzero (J : ℤ) (hJ : J ≠ 0) (v : ℝ) :
    tp12b_fullLatticeContinuousDensity J v = tp12b_completeSpinDensity J v := by
  simp [tp12b_fullLatticeContinuousDensity, hJ]

theorem tp12b_fullLatticeContinuousDensity_no_atom (J : ℤ) (v : ℝ) :
    (∫ x in ({v} : Set ℝ), tp12b_fullLatticeContinuousDensity J x) = 0 := by
  simp

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology

theorem tp12b_scalarCompletionDensity_continuous (n : ℕ) :
    Continuous (tp12b_scalarCompletionDensity n) := by
  rw [continuous_iff_continuousAt]
  intro v
  rcases lt_trichotomy v 0 with hv | hv | hv
  · have he : tp12b_scalarCompletionDensity n =ᶠ[𝓝 v] (fun _ : ℝ => 0) := by
      filter_upwards [gt_mem_nhds hv] with x hx
      simp [tp12b_scalarCompletionDensity, not_lt_of_ge hx.le]
    exact continuousAt_const.congr_of_eventuallyEq he
  · subst v
    rw [ContinuousAt, tp12b_scalarCompletionDensity_threshold]
    have hc : Continuous (fun v : ℝ => tp12b_scalarDensityBound * max v 0 *
        (1 / ((n : ℝ)+1)^2)) := by fun_prop
    have ht : Tendsto (fun v : ℝ => tp12b_scalarDensityBound * max v 0 *
        (1 / ((n : ℝ)+1)^2)) (𝓝 0) (𝓝 0) := by
      simpa [ContinuousAt] using hc.continuousAt (x := (0 : ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun v => (tp12b_scalarCompletionDensity_bound n v).1)
      (fun v => (tp12b_scalarCompletionDensity_bound n v).2)
  · have he : tp12b_scalarCompletionDensity n =ᶠ[𝓝 v]
        (fun x => 4 * tp12b_radiusGaussianWeight
          (Real.log (Real.sqrt 2 * x / ((n : ℝ)+1))) / x) := by
      filter_upwards [lt_mem_nhds hv] with x hx
      exact tp12b_scalarCompletionDensity_formula n x hx
    have hn : (n : ℝ)+1 ≠ 0 := by positivity
    have hx : Real.sqrt 2 * v / ((n : ℝ)+1) ≠ 0 := by positivity
    have hc : ContinuousAt (fun x : ℝ => 4 * tp12b_radiusGaussianWeight
        (Real.log (Real.sqrt 2 * x / ((n : ℝ)+1))) / x) v := by
      unfold tp12b_radiusGaussianWeight
      have hv0 : v ≠ 0 := ne_of_gt hv
      have hpi : Real.sqrt Real.pi ≠ 0 := by positivity
      fun_prop (disch := assumption)
    exact hc.congr_of_eventuallyEq he

theorem tp12b_scalarDensityTotal_continuous :
    Continuous tp12b_scalarDensityTotal := by
  let f : ℕ → ℝ → ℝ := fun n v => tp12b_scalarCompletionDensity n v / (1 + max v 0)
  have hp (v : ℝ) : 0 < 1 + max v 0 := by
    linarith [le_max_right v 0]
  have hc (n : ℕ) : Continuous (f n) := by
    exact (tp12b_scalarCompletionDensity_continuous n).div
      (continuous_const.add (continuous_id.max continuous_const))
      (fun v => ne_of_gt (hp v))
  have hb (n : ℕ) (v : ℝ) : ‖f n v‖ ≤
      tp12b_scalarDensityBound * (1 / ((n : ℝ)+1)^2) := by
    dsimp [f]
    rw [abs_of_nonneg (div_nonneg (tp12b_scalarCompletionDensity_bound n v).1 (hp v).le)]
    apply (div_le_iff₀ (hp v)).2
    have h := (tp12b_scalarCompletionDensity_bound n v).2
    have hnon : 0 ≤ tp12b_scalarDensityBound * (1 / ((n : ℝ)+1)^2) := by
      unfold tp12b_scalarDensityBound
      positivity
    calc
      _ ≤ tp12b_scalarDensityBound * max v 0 * (1 / ((n : ℝ)+1)^2) := h
      _ = (tp12b_scalarDensityBound * (1 / ((n : ℝ)+1)^2)) * max v 0 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hnon
  have hs := tp12b_inverse_square_summable.mul_left tp12b_scalarDensityBound
  have ht : Continuous (fun v : ℝ => ∑' n, f n v) :=
    continuous_tsum hc hs hb
  have he : tp12b_scalarDensityTotal =
      fun v => (∑' n, f n v) * (1 + max v 0) := by
    funext v
    unfold tp12b_scalarDensityTotal
    rw [← tsum_mul_right]
    apply tsum_congr
    intro n
    dsimp [f]
    field_simp [ne_of_gt (hp v)]
  rw [he]
  exact ht.mul (continuous_const.add (continuous_id.max continuous_const))

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter

theorem tp12b_scalarCompletion_integrable (n : ℕ) :
    Integrable (tp12b_scalarCompletionDensity n) (volume.restrict (Ioi 0)) := by
  by_contra h
  have hz := integral_undef h
  rw [tp12b_scalarCompletionDensity_normalized] at hz
  norm_num at hz

theorem tp12b_scalarCompletionThermal_integrable (y : ℝ) (hy : 0 < y) (n : ℕ) :
    Integrable (fun v => tp12b_scalarCompletionDensity n v *
      Real.exp (-2 * Real.pi * y * v^2)) (volume.restrict (Ioi 0)) := by
  apply (tp12b_scalarCompletion_integrable n).mono'
  · exact ((tp12b_scalarCompletionDensity_continuous n).mul
      (by fun_prop)).aestronglyMeasurable
  · filter_upwards [] with v
    have hn := (tp12b_scalarCompletionDensity_bound n v).1
    rw [Real.norm_of_nonneg (mul_nonneg hn (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right hn (Real.exp_le_one_iff.mpr (by
      have hp : 0 ≤ 2 * Real.pi * y := by positivity
      nlinarith [mul_nonneg hp (sq_nonneg v)]))

theorem tp12b_scalarCompletion_integral_norm_summable (y : ℝ) (hy : 0 < y) :
    Summable (fun n : ℕ => ∫ v in Ioi (0 : ℝ),
      ‖tp12b_scalarCompletionDensity n v * Real.exp (-2 * Real.pi * y * v^2)‖) := by
  have he (n : ℕ) : (∫ v in Ioi (0 : ℝ),
      ‖tp12b_scalarCompletionDensity n v * Real.exp (-2 * Real.pi * y * v^2)‖) =
      ∫ v in Ioi (0 : ℝ), tp12b_scalarCompletionDensity n v *
        Real.exp (-2 * Real.pi * y * v^2) := by
    apply integral_congr_ae
    filter_upwards [] with v
    exact Real.norm_of_nonneg (mul_nonneg
      (tp12b_scalarCompletionDensity_bound n v).1 (Real.exp_pos _).le)
  simpa only [he] using (tp12b_scalarCompletion_spectral y hy).1

theorem tp12b_scalarDensityTotal_thermal_spectral (y : ℝ) (hy : 0 < y) :
    (∫ r : ℝ, tp12b_radiusGaussianWeight r *
      tp12b_zeroSpinThermalPartition (y/2) r) =
      ∫ v in Ioi (0 : ℝ), tp12b_scalarDensityTotal v *
        Real.exp (-2 * Real.pi * y * v^2) := by
  rw [(tp12b_scalarCompletion_spectral y hy).2]
  rw [integral_tsum_of_summable_integral_norm
    (tp12b_scalarCompletionThermal_integrable y hy)
    (tp12b_scalarCompletion_integral_norm_summable y hy)]
  apply integral_congr_ae
  filter_upwards [] with v
  unfold tp12b_scalarDensityTotal
  exact tsum_mul_right

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

/-- The radius inverse in the existing physical density, expressed at scale a. -/
def tp12b_radiusInverse (a u : ℝ) : ℝ :=
  Real.log (u / a + Real.sqrt (1 + (u / a)^2))

theorem tp12b_radiusInverse_sinh (a u : ℝ) (ha : 0 < a) (hu : 0 < u) :
    a * Real.sinh (tp12b_radiusInverse a u) = u := by
  let x := u / a
  let q := Real.sqrt (1 + x^2)
  have hx : 0 < x := div_pos hu ha
  have hq : 0 < q := Real.sqrt_pos.2 (by positivity)
  have hq2 : q^2 = 1 + x^2 := Real.sq_sqrt (by positivity)
  have hp : 0 < x + q := add_pos hx hq
  have hi : (x+q)⁻¹ = q-x := by
    field_simp [ne_of_gt hp] <;> nlinarith
  change a * Real.sinh (Real.log (x+q)) = u
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hp, hi]
  dsimp [x]
  field_simp [ne_of_gt ha] <;> ring

theorem tp12b_radiusInverse_pos (a u : ℝ) (ha : 0 < a) (hu : 0 < u) :
    0 < tp12b_radiusInverse a u := by
  apply Real.sinh_pos_iff.mp
  have h := tp12b_radiusInverse_sinh a u ha hu
  have hh : 0 < a * Real.sinh (tp12b_radiusInverse a u) := by rw [h]; exact hu
  by_contra! hneg
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ha.le hneg)) hh

theorem tp12b_radiusInverse_left (a t : ℝ) (ha : 0 < a) (ht : 0 < t) :
    tp12b_radiusInverse a (a * Real.sinh t) = t := by
  have hu := mul_pos ha (Real.sinh_pos_iff.mpr ht)
  apply Real.sinh_injective
  exact mul_left_cancel₀ (ne_of_gt ha) (tp12b_radiusInverse_sinh a _ ha hu)

theorem tp12b_radiusInverse_deriv (a u : ℝ) (ha : 0 < a) (hu : 0 < u) :
    HasDerivAt (tp12b_radiusInverse a) (1 / Real.sqrt (a^2+u^2)) u := by
  let x := u/a
  let q := Real.sqrt (1+x^2)
  have ha0 := ne_of_gt ha
  have hx : 0 < x := div_pos hu ha
  have hq : 0 < q := Real.sqrt_pos.2 (by positivity)
  have hp : 0 < x+q := add_pos hx hq
  have hs : Real.sqrt (a^2+u^2) = a*q := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (mul_nonneg ha.le hq.le)).2
    rw [mul_pow]
    change a^2+u^2 = a^2 * (Real.sqrt (1+(u/a)^2))^2
    rw [Real.sq_sqrt (by positivity : 0 ≤ 1+(u/a)^2)]
    field_simp [ha0] <;> ring
  have hd : HasDerivAt (fun v : ℝ => v/a) (1/a) u := by
    simpa only [id] using (hasDerivAt_id u).div_const a
  have hsq : HasDerivAt (fun v : ℝ => 1+(v/a)^2)
      (2*x*(1/a)) u := by
    convert (hd.pow 2).const_add 1 using 1 <;> simp [x] <;> ring
  have hroot := hsq.sqrt (by positivity : 1+(u/a)^2 ≠ 0)
  have hlog := (hd.add hroot).log (show x+q ≠ 0 from ne_of_gt hp)
  unfold tp12b_radiusInverse
  convert hlog using 1
  rw [hs]
  change 1/(a*q) = (1/a + (2*x*(1/a))/(2*q))/(x+q)
  field_simp [ha0, ne_of_gt hq, ne_of_gt hp] <;> ring

def tp12b_radiusPlus (a c u : ℝ) : ℝ := c + tp12b_radiusInverse a u
def tp12b_radiusMinus (a c u : ℝ) : ℝ := c - tp12b_radiusInverse a u

theorem tp12b_radiusPlus_image (a c : ℝ) (ha : 0 < a) :
    tp12b_radiusPlus a c '' Ioi 0 = Ioi c := by
  ext r
  constructor
  · rintro ⟨u, hu, rfl⟩
    change c < c + tp12b_radiusInverse a u
    linarith [tp12b_radiusInverse_pos a u ha hu]
  · intro hr
    have ht : 0 < r-c := sub_pos.mpr hr
    refine ⟨a*Real.sinh (r-c), mul_pos ha (Real.sinh_pos_iff.mpr ht), ?_⟩
    unfold tp12b_radiusPlus
    rw [tp12b_radiusInverse_left a (r-c) ha ht]
    ring

theorem tp12b_radiusMinus_image (a c : ℝ) (ha : 0 < a) :
    tp12b_radiusMinus a c '' Ioi 0 = Iio c := by
  ext r
  constructor
  · rintro ⟨u, hu, rfl⟩
    change c - tp12b_radiusInverse a u < c
    linarith [tp12b_radiusInverse_pos a u ha hu]
  · intro hr
    have ht : 0 < c-r := sub_pos.mpr hr
    refine ⟨a*Real.sinh (c-r), mul_pos ha (Real.sinh_pos_iff.mpr ht), ?_⟩
    unfold tp12b_radiusMinus
    rw [tp12b_radiusInverse_left a (c-r) ha ht]
    ring

theorem tp12b_radiusPlus_injOn (a c : ℝ) (ha : 0 < a) :
    InjOn (tp12b_radiusPlus a c) (Ioi 0) := by
  intro u hu v hv h
  have he : tp12b_radiusInverse a u = tp12b_radiusInverse a v := by
    unfold tp12b_radiusPlus at h
    linarith
  rw [← tp12b_radiusInverse_sinh a u ha hu, ← tp12b_radiusInverse_sinh a v ha hv, he]

theorem tp12b_radiusMinus_injOn (a c : ℝ) (ha : 0 < a) :
    InjOn (tp12b_radiusMinus a c) (Ioi 0) := by
  intro u hu v hv h
  have he : tp12b_radiusInverse a u = tp12b_radiusInverse a v := by
    unfold tp12b_radiusMinus at h
    linarith
  rw [← tp12b_radiusInverse_sinh a u ha hu, ← tp12b_radiusInverse_sinh a v ha hv, he]

theorem tp12b_radiusPlus_deriv (a c u : ℝ) (ha : 0 < a) (hu : 0 < u) :
    HasDerivAt (tp12b_radiusPlus a c) (1/Real.sqrt (a^2+u^2)) u :=
  (tp12b_radiusInverse_deriv a u ha hu).const_add c

theorem tp12b_radiusMinus_deriv (a c u : ℝ) (ha : 0 < a) (hu : 0 < u) :
    HasDerivAt (tp12b_radiusMinus a c) (-(1/Real.sqrt (a^2+u^2))) u := by
  change HasDerivAt (fun v => c - tp12b_radiusInverse a v) (-(1/Real.sqrt (a^2+u^2))) u
  exact (tp12b_radiusInverse_deriv a u ha hu).const_sub c

theorem tp12b_radius_branches_coordinate (a c u : ℝ) (ha : 0 < a) (hu : 0 < u) :
    a * |Real.sinh (tp12b_radiusPlus a c u-c)| = u ∧
    a * |Real.sinh (tp12b_radiusMinus a c u-c)| = u := by
  have h := tp12b_radiusInverse_sinh a u ha hu
  have hp := Real.sinh_pos_iff.mpr (tp12b_radiusInverse_pos a u ha hu)
  constructor
  · rw [show tp12b_radiusPlus a c u-c = tp12b_radiusInverse a u by unfold tp12b_radiusPlus; ring,
      abs_of_pos hp, h]
  · rw [show tp12b_radiusMinus a c u-c = -tp12b_radiusInverse a u by unfold tp12b_radiusMinus; ring,
      Real.sinh_neg, abs_neg, abs_of_pos hp, h]

/-- The two absolute-Jacobian substitutions, with the turning point a null set. -/
theorem tp12b_radius_twoBranch_change (a c : ℝ) (ha : 0 < a) (f : ℝ → ℝ)
    (hf : Integrable f volume) :
    (∫ r : ℝ, f r) =
      (∫ u in Ioi (0 : ℝ), (1/Real.sqrt (a^2+u^2)) * f (tp12b_radiusPlus a c u)) +
      (∫ u in Ioi (0 : ℝ), (1/Real.sqrt (a^2+u^2)) * f (tp12b_radiusMinus a c u)) := by
  have hplus := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Ioi (0 : ℝ)) (f := tp12b_radiusPlus a c)
    (f' := fun u => 1/Real.sqrt (a^2+u^2)) measurableSet_Ioi
    (fun u hu => (tp12b_radiusPlus_deriv a c u ha hu).hasDerivWithinAt)
    (tp12b_radiusPlus_injOn a c ha) f
  have hminus := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Ioi (0 : ℝ)) (f := tp12b_radiusMinus a c)
    (f' := fun u => -(1/Real.sqrt (a^2+u^2))) measurableSet_Ioi
    (fun u hu => (tp12b_radiusMinus_deriv a c u ha hu).hasDerivWithinAt)
    (tp12b_radiusMinus_injOn a c ha) f
  rw [tp12b_radiusPlus_image a c ha] at hplus
  rw [tp12b_radiusMinus_image a c ha] at hminus
  have hsplit := integral_add_compl (s := Ioi c) measurableSet_Ioi hf
  rw [compl_Ioi, integral_Iic_eq_integral_Iio] at hsplit
  have hp : (∫ r in Ioi c, f r) =
      ∫ u in Ioi (0 : ℝ), (1/Real.sqrt (a^2+u^2))*f (tp12b_radiusPlus a c u) := by
    rw [hplus]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    simp only [smul_eq_mul, abs_of_nonneg (by positivity : 0 ≤ 1/Real.sqrt (a^2+u^2))]
  have hm : (∫ r in Iio c, f r) =
      ∫ u in Ioi (0 : ℝ), (1/Real.sqrt (a^2+u^2))*f (tp12b_radiusMinus a c u) := by
    rw [hminus]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    simp only [smul_eq_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 1/Real.sqrt (a^2+u^2))]
  rw [← hsplit, hp, hm]

/-- Exact physical radius pushforward at nonzero spin. -/
theorem tp12b_physicalRadiusVector_change (m n : ℤ) (hm : m ≠ 0) (hn : n ≠ 0)
    (g : ℝ → ℝ)
    (hg : Integrable (fun r => tp12b_radiusGaussianWeight r *
      g (Real.sqrt (2*|((m*n : ℤ) : ℝ)|) *
        |Real.sinh (r-tp12b_physicalRadiusCenter m n)|)) volume) :
    (∫ r : ℝ, tp12b_radiusGaussianWeight r *
      g (Real.sqrt (2*|((m*n : ℤ) : ℝ)|) *
        |Real.sinh (r-tp12b_physicalRadiusCenter m n)|)) =
    ∫ u in Ioi (0 : ℝ), tp12b_physicalRadiusVectorDensity m n u * g u := by
  let a := Real.sqrt (2*|((m*n : ℤ) : ℝ)|)
  let c := tp12b_physicalRadiusCenter m n
  have hJz : m*n ≠ 0 := mul_ne_zero hm hn
  have hJ : ((m*n : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hJz
  have ha : 0 < a := Real.sqrt_pos.2 (mul_pos (by norm_num) (abs_pos.mpr hJ))
  have ha2 : a^2 = 2*|((m*n : ℤ) : ℝ)| := Real.sq_sqrt (by positivity)
  let f := fun r : ℝ => tp12b_radiusGaussianWeight r * g (a * |Real.sinh (r-c)|)
  have hf : Integrable f volume := hg
  have h := tp12b_radius_twoBranch_change a c ha f hf
  let P := fun u : ℝ => (1/Real.sqrt (a^2+u^2)) * f (tp12b_radiusPlus a c u)
  let M := fun u : ℝ => (1/Real.sqrt (a^2+u^2)) * f (tp12b_radiusMinus a c u)
  have hiP : Integrable P (volume.restrict (Ioi 0)) := by
    have h := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      (s := Ioi (0 : ℝ)) (f := tp12b_radiusPlus a c)
      (f' := fun u => 1/Real.sqrt (a^2+u^2)) measurableSet_Ioi
      (fun u hu => (tp12b_radiusPlus_deriv a c u ha hu).hasDerivWithinAt)
      (tp12b_radiusPlus_injOn a c ha) f
    rw [tp12b_radiusPlus_image a c ha] at h
    apply (h.mp hf.integrableOn).congr
    filter_upwards [] with u
    simp [P, smul_eq_mul, abs_of_nonneg (by positivity : 0 ≤ 1/Real.sqrt (a^2+u^2))]
  have hiM : Integrable M (volume.restrict (Ioi 0)) := by
    have h := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      (s := Ioi (0 : ℝ)) (f := tp12b_radiusMinus a c)
      (f' := fun u => -(1/Real.sqrt (a^2+u^2))) measurableSet_Ioi
      (fun u hu => (tp12b_radiusMinus_deriv a c u ha hu).hasDerivWithinAt)
      (tp12b_radiusMinus_injOn a c ha) f
    rw [tp12b_radiusMinus_image a c ha] at h
    apply (h.mp hf.integrableOn).congr
    filter_upwards [] with u
    simp [M, smul_eq_mul, abs_of_nonneg (by positivity : 0 ≤ 1/Real.sqrt (a^2+u^2))]
  change (∫ r, f r) = _
  rw [h, ← integral_add hiP hiM]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hb := tp12b_radius_branches_coordinate a c u ha hu
  change P u + M u = _
  dsimp [P, M, f]
  rw [hb.1, hb.2, ha2]
  unfold tp12b_physicalRadiusVectorDensity tp12b_radiusBranchDensity
  change (1 / Real.sqrt (2*|((m*n : ℤ) : ℝ)|+u^2)) *
      (tp12b_radiusGaussianWeight (tp12b_radiusPlus a c u) * g u) +
      (1 / Real.sqrt (2*|((m*n : ℤ) : ℝ)|+u^2)) *
      (tp12b_radiusGaussianWeight (tp12b_radiusMinus a c u) * g u) = _
  unfold tp12b_radiusPlus tp12b_radiusMinus tp12b_radiusInverse
    tp12b_physicalRadiusDisplacement
  dsimp [a, c]
  ring

theorem tp12b_physicalRadiusVector_normalized (m n : ℤ) (hm : m ≠ 0) (hn : n ≠ 0) :
    (∫ u in Ioi (0 : ℝ), tp12b_physicalRadiusVectorDensity m n u) = 1 := by
  have h := tp12b_physicalRadiusVector_change m n hm hn (fun _ => 1)
    (by simpa only [mul_one] using tp12b_radiusGaussianWeight_integrable)
  simpa only [mul_one, tp12b_radiusGaussianWeight_normalized] using h.symm

theorem tp12b_physicalRadiusVector_integrable (m n : ℤ) (hm : m ≠ 0) (hn : n ≠ 0) :
    Integrable (tp12b_physicalRadiusVectorDensity m n) (volume.restrict (Ioi 0)) := by
  by_contra h
  have hz := integral_undef h
  rw [tp12b_physicalRadiusVector_normalized m n hm hn] at hz
  norm_num at hz

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

/-- Physical energy of the momentum-winding vector in logarithmic radius. -/
def tp12b_latticeVectorEnergy (m n : ℤ) (r : ℝ) : ℝ :=
  ((m : ℝ)^2 * Real.exp (2*r) + (n : ℝ)^2 * Real.exp (-2*r))/2

theorem tp12b_latticeVectorEnergy_coordinate (m n : ℤ) (hm : m ≠ 0) (hn : n ≠ 0)
    (r : ℝ) :
    tp12b_latticeVectorEnergy m n r =
      |((m*n : ℤ) : ℝ)| +
        (Real.sqrt (2*|((m*n : ℤ) : ℝ)|) *
          |Real.sinh (r-tp12b_physicalRadiusCenter m n)|)^2 := by
  let c := tp12b_physicalRadiusCenter m n
  let t := r-c
  let A := |(m : ℝ)|
  let B := |(n : ℝ)|
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hA : 0 < A := abs_pos.mpr hm0
  have hB : 0 < B := abs_pos.mpr hn0
  have hJ : |((m*n : ℤ) : ℝ)| = A*B := by
    push_cast
    exact abs_mul _ _
  have hc : Real.exp (2*c) = B/A := by
    dsimp [c, tp12b_physicalRadiusCenter]
    rw [show (2 * (Real.log (|(n : ℝ)/(m : ℝ)|)/2)) =
        Real.log (|(n : ℝ)/(m : ℝ)|) by ring, abs_div]
    exact Real.exp_log (div_pos hB hA)
  have hc' : Real.exp (- (2*c)) = A/B := by
    rw [Real.exp_neg, hc]
    field_simp [ne_of_gt hA, ne_of_gt hB]
  have h1 : Real.exp (2*r) = (B/A) * (Real.exp t)^2 := by
    rw [show 2*r = 2*c + (t+t) by dsimp [t]; ring,
      Real.exp_add, hc, Real.exp_add]
    ring
  have h2 : Real.exp (-2*r) = (A/B) * (Real.exp (-t))^2 := by
    rw [show -2*r = -(2*c) + (-t + -t) by dsimp [t]; ring,
      Real.exp_add, hc', Real.exp_add]
    ring
  have hAB : (m : ℝ)^2 = A^2 := by simp [A, sq_abs]
  have hBA : (n : ℝ)^2 = B^2 := by simp [B, sq_abs]
  have hprod : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  unfold tp12b_latticeVectorEnergy
  rw [h1,h2,hJ,mul_pow,Real.sq_sqrt (by positivity),sq_abs (Real.sinh (r-tp12b_physicalRadiusCenter m n)),hAB,hBA]
  change (A^2*(B/A*(Real.exp t)^2) + B^2*(A/B*(Real.exp (-t))^2))/2 =
    A*B + 2*(A*B)*(Real.sinh t)^2
  rw [Real.sinh_eq]
  calc
    _ = A*B*((Real.exp t)^2+(Real.exp (-t))^2)/2 := by
      field_simp [ne_of_gt hA, ne_of_gt hB] <;> ring
    _ = _ := by
      nlinarith only [congrArg (fun x : ℝ => A*B*x) hprod]

theorem tp12b_radiusVectorThermal_integrable (m n : ℤ) (y : ℝ) (hy : 0 < y) :
    Integrable (fun r => tp12b_radiusGaussianWeight r *
      Real.exp (-2*Real.pi*y*tp12b_latticeVectorEnergy m n r)) volume := by
  apply tp12b_radiusGaussianWeight_integrable.mono'
  · apply Continuous.aestronglyMeasurable
    unfold tp12b_radiusGaussianWeight tp12b_latticeVectorEnergy
    fun_prop
  · filter_upwards [] with r
    have hw := (tp12b_radiusGaussianWeight_pos r).le
    rw [Real.norm_of_nonneg (mul_nonneg hw (Real.exp_pos _).le)]
    apply mul_le_of_le_one_right hw
    apply Real.exp_le_one_iff.mpr
    have hE : 0 ≤ tp12b_latticeVectorEnergy m n r := by
      unfold tp12b_latticeVectorEnergy
      positivity
    have hy' : 0 ≤ 2*Real.pi*y := by positivity
    nlinarith only [mul_nonneg hy' hE]

theorem tp12b_physicalRadiusVector_thermal (m n : ℤ) (hm : m ≠ 0) (hn : n ≠ 0)
    (y : ℝ) (hy : 0 < y) :
    (∫ r : ℝ, tp12b_radiusGaussianWeight r *
      Real.exp (-2*Real.pi*y*tp12b_latticeVectorEnergy m n r)) =
    ∫ u in Ioi (0 : ℝ), tp12b_physicalRadiusVectorDensity m n u *
      Real.exp (-2*Real.pi*y*(|((m*n : ℤ) : ℝ)|+u^2)) := by
  let g := fun u : ℝ => Real.exp (-2*Real.pi*y*(|((m*n : ℤ) : ℝ)|+u^2))
  have h := tp12b_physicalRadiusVector_change m n hm hn g (by
    simpa only [g, ← tp12b_latticeVectorEnergy_coordinate m n hm hn] using
      tp12b_radiusVectorThermal_integrable m n y hy)
  simpa only [g, ← tp12b_latticeVectorEnergy_coordinate m n hm hn] using h

theorem tp12b_physicalVectorDensity_continuous (m n : ℤ) (hm : m ≠ 0) (hn : n ≠ 0) :
    Continuous (tp12b_physicalRadiusVectorDensity m n) := by
  have hJz : m*n ≠ 0 := mul_ne_zero hm hn
  have hJ : ((m*n : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hJz
  have ha : 0 < Real.sqrt (2*|((m*n : ℤ) : ℝ)|) :=
    Real.sqrt_pos.2 (mul_pos (by norm_num) (abs_pos.mpr hJ))
  have hs (u : ℝ) : 0 < Real.sqrt (1+(u/Real.sqrt (2*|((m*n : ℤ) : ℝ)|))^2) :=
    Real.sqrt_pos.2 (by positivity)
  have hlog (u : ℝ) : u/Real.sqrt (2*|((m*n : ℤ) : ℝ)|) +
      Real.sqrt (1+(u/Real.sqrt (2*|((m*n : ℤ) : ℝ)|))^2) ≠ 0 := by
    intro h
    have hsq := Real.sq_sqrt (show 0 ≤ 1+(u/Real.sqrt (2*|((m*n : ℤ) : ℝ)|))^2 by positivity)
    nlinarith only [hsq, congrArg (fun x : ℝ => x * (Real.sqrt
      (1+(u/Real.sqrt (2*|((m*n : ℤ) : ℝ)|))^2) -
      u/Real.sqrt (2*|((m*n : ℤ) : ℝ)|))) h]
  have hden (u : ℝ) : Real.sqrt (2*|((m*n : ℤ) : ℝ)|+u^2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg
      (mul_pos (by norm_num) (abs_pos.mpr hJ)) (sq_nonneg u)))
  have hx : Continuous (fun u : ℝ => u / Real.sqrt (2*|((m*n : ℤ) : ℝ)|)) :=
    continuous_id.div_const _
  have hroot : Continuous (fun u : ℝ =>
      Real.sqrt (1+(u/Real.sqrt (2*|((m*n : ℤ) : ℝ)|))^2)) :=
    (continuous_const.add (hx.pow 2)).sqrt
  have hd : Continuous (tp12b_physicalRadiusDisplacement (m*n)) :=
    (hx.add hroot).log hlog
  have hw : Continuous tp12b_radiusGaussianWeight := by
    unfold tp12b_radiusGaussianWeight
    exact (Real.continuous_exp.comp (continuous_id.pow 2).neg).div_const _
  have hp := hw.comp (continuous_const.add hd :
    Continuous (fun u => tp12b_physicalRadiusCenter m n +
      tp12b_physicalRadiusDisplacement (m*n) u))
  have hm' := hw.comp (continuous_const.sub hd :
    Continuous (fun u => tp12b_physicalRadiusCenter m n -
      tp12b_physicalRadiusDisplacement (m*n) u))
  have he : Continuous (fun u : ℝ => Real.sqrt (2*|((m*n : ℤ) : ℝ)|+u^2)) :=
    (continuous_const.add (continuous_id.pow 2)).sqrt
  exact (hp.add hm').div he hden

theorem tp12b_physicalVectorThermal_integrable (m n : ℤ) (hm : m ≠ 0) (hn : n ≠ 0)
    (y : ℝ) (hy : 0 < y) (J : ℤ) :
    Integrable (fun u => tp12b_physicalRadiusVectorDensity m n u *
      Real.exp (-2*Real.pi*y*(|(J : ℝ)|+u^2))) (volume.restrict (Ioi 0)) := by
  apply (tp12b_physicalRadiusVector_integrable m n hm hn).mono'
  · exact ((tp12b_physicalVectorDensity_continuous m n hm hn).mul (by fun_prop)).aestronglyMeasurable
  · filter_upwards [] with u
    have hw := (tp12b_physicalRadiusVectorDensity_pos m n u hm hn).le
    rw [Real.norm_of_nonneg (mul_nonneg hw (Real.exp_pos _).le)]
    apply mul_le_of_le_one_right hw
    apply Real.exp_le_one_iff.mpr
    have h1 : 0 ≤ 2*Real.pi*y := by positivity
    have h2 : 0 ≤ |(J : ℝ)|+u^2 := by positivity
    nlinarith only [mul_nonneg h1 h2]

def tp12b_nonzeroSpinThermalPartition (J : ℤ) (y r : ℝ) : ℝ :=
  ∑ p ∈ tp12b_completeSpinSector J, Real.exp (-2*Real.pi*y*
    tp12b_latticeVectorEnergy p.1 p.2 r)

theorem tp12b_nonzeroSpin_thermal_spectral (J : ℤ) (hJ : J ≠ 0) (y : ℝ) (hy : 0 < y) :
    (∫ r : ℝ, tp12b_radiusGaussianWeight r * tp12b_nonzeroSpinThermalPartition J y r) =
    ∫ u in Ioi (0 : ℝ), tp12b_completeSpinDensity J u *
      Real.exp (-2*Real.pi*y*(|(J : ℝ)|+u^2)) := by
  classical
  let S := tp12b_completeSpinSector J
  have hadm := tp12b_completeSpinSector_admissible J hJ
  have hL : (fun r => tp12b_radiusGaussianWeight r *
      tp12b_nonzeroSpinThermalPartition J y r) =
      fun r => ∑ p ∈ S, tp12b_radiusGaussianWeight r *
        Real.exp (-2*Real.pi*y*tp12b_latticeVectorEnergy p.1 p.2 r) := by
    funext r
    simp only [tp12b_nonzeroSpinThermalPartition, S, Finset.mul_sum]
  have hR : (fun u => tp12b_completeSpinDensity J u *
      Real.exp (-2*Real.pi*y*(|(J : ℝ)|+u^2))) =
      fun u => ∑ p ∈ S, tp12b_physicalRadiusVectorDensity p.1 p.2 u *
        Real.exp (-2*Real.pi*y*(|(J : ℝ)|+u^2)) := by
    funext u
    simp only [tp12b_completeSpinDensity, tp12b_finiteRadiusDensity, S, Finset.sum_mul]
  rw [hL, hR, integral_finset_sum S (fun p _ => tp12b_radiusVectorThermal_integrable p.1 p.2 y hy),
    integral_finset_sum S (fun p hp =>
      tp12b_physicalVectorThermal_integrable p.1 p.2 (hadm p hp).1 (hadm p hp).2 y hy J)]
  apply Finset.sum_congr rfl
  intro p hp
  have he := tp12b_physicalRadiusVector_thermal p.1 p.2 (hadm p hp).1 (hadm p hp).2 y hy
  rw [(tp12b_completeSpinSector_exact J hJ p).mp hp] at he
  exact he

theorem tp12b_nonzeroSpin_density_normalized (J : ℤ) (hJ : J ≠ 0) :
    (∫ u in Ioi (0 : ℝ), tp12b_completeSpinDensity J u) =
      (tp12b_completeSpinSector J).card := by
  classical
  unfold tp12b_completeSpinDensity tp12b_finiteRadiusDensity
  rw [integral_finset_sum _ (fun p hp => tp12b_physicalRadiusVector_integrable p.1 p.2
    (tp12b_completeSpinSector_admissible J hJ p hp).1
    (tp12b_completeSpinSector_admissible J hJ p hp).2)]
  calc
    _ = ∑ _p ∈ tp12b_completeSpinSector J, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro p hp
      exact tp12b_physicalRadiusVector_normalized p.1 p.2
        (tp12b_completeSpinSector_admissible J hJ p hp).1
        (tp12b_completeSpinSector_admissible J hJ p hp).2
    _ = _ := by simp

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

-- Step 5.1
def tp12b_allSpinNonzeroVectorPartition (J : ℤ) (y r : ℝ) : ℝ :=
  if J = 0 then tp12b_zeroSpinThermalPartition (y / 2) r else tp12b_nonzeroSpinThermalPartition J y r
theorem tp12b_allSpinLattice_thermal (J : ℤ) (y : ℝ) (hy : 0 < y) :
    (∫ r : ℝ, tp12b_radiusGaussianWeight r * tp12b_allSpinNonzeroVectorPartition J y r) =
    ∫ u in Ioi (0 : ℝ), tp12b_fullLatticeContinuousDensity J u * Real.exp (-2 * Real.pi * y * (|(J : ℝ)| + u^2)) := by
  by_cases hJ : J = 0
  · subst J
    simpa [tp12b_allSpinNonzeroVectorPartition, tp12b_fullLatticeContinuousDensity] using tp12b_scalarDensityTotal_thermal_spectral y hy
  · simpa [tp12b_allSpinNonzeroVectorPartition, tp12b_fullLatticeContinuousDensity, hJ] using tp12b_nonzeroSpin_thermal_spectral J hJ y hy
def tp12b_fillerContinuousDensity (J : ℤ) (u : ℝ) : ℝ :=
  tp12b_fullLatticeContinuousDensity J u + (if J = 0 then 2 * Real.sqrt 2 else 0)
theorem tp12b_fillerContinuousDensity_no_atom (J : ℤ) (u : ℝ) :
    (∫ v in ({u} : Set ℝ), tp12b_fillerContinuousDensity J v) = 0 := by simp
theorem tp12b_constantFiller_thermal (y : ℝ) (hy : 0 < y) :
    Real.sqrt y * (2 * Real.sqrt 2 * (∫ u in Ioi (0 : ℝ), Real.exp (-2 * Real.pi * y * u^2))) = 1 := by
  have h := tp11_emb02_scalar_constant_gaussian y hy
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
  convert h using 1 <;> ring
theorem tp12b_filler_zeroVector_thermal (y : ℝ) :
    (∫ r : ℝ, tp12b_radiusGaussianWeight r * Real.exp (-2 * Real.pi * y * tp12b_latticeVectorEnergy 0 0 r)) = 1 := by
  simpa [tp12b_latticeVectorEnergy] using tp12b_radiusGaussianWeight_normalized

def tp12b_completionEnergy (J : ℤ) (v : ℝ) : ℝ := |(J : ℝ)| + v^2
theorem tp12b_completionEnergy_above_threshold (J : ℤ) (v : ℝ) (hv : 0 < v) : |(J : ℝ)| < tp12b_completionEnergy J v := by
  unfold tp12b_completionEnergy
  nlinarith

def tp12b_thermalKernel (J : ℤ) (y v : ℝ) : ℝ := Real.exp (-2 * Real.pi * y * tp12b_completionEnergy J v)
theorem tp12b_thermalKernel_pos (J : ℤ) (y v : ℝ) : 0 < tp12b_thermalKernel J y v := by
  exact Real.exp_pos _

theorem tp12b_thermalKernel_le_one (J : ℤ) (y v : ℝ) (hy : 0 ≤ y) : tp12b_thermalKernel J y v ≤ 1 := by
  unfold tp12b_thermalKernel tp12b_completionEnergy
  apply Real.exp_le_one_iff.mpr
  have h₁ : 0 ≤ 2 * Real.pi * y := by positivity
  have h₂ : 0 ≤ |(J : ℝ)| + v^2 := by positivity
  nlinarith only [mul_nonneg h₁ h₂]

def tp12b_fillerContinuousThermal (J : ℤ) (y : ℝ) : ℝ :=
  ∫ v in Ioi (0 : ℝ), tp12b_fillerContinuousDensity J v * tp12b_thermalKernel J y v
def tp12b_completeFillerThermal (J : ℤ) (y : ℝ) : ℝ :=
  (if J = 0 then 1 else 0) + tp12b_fillerContinuousThermal J y
theorem tp12b_fillerThermal_nonzero (J : ℤ) (hJ : J ≠ 0) (y : ℝ) (hy : 0 < y) :
    tp12b_completeFillerThermal J y = ∫ r : ℝ, tp12b_radiusGaussianWeight r * tp12b_allSpinNonzeroVectorPartition J y r := by
  rw [tp12b_allSpinLattice_thermal J y hy]
  simp [tp12b_completeFillerThermal, tp12b_fillerContinuousThermal, tp12b_fillerContinuousDensity, tp12b_thermalKernel, tp12b_completionEnergy, hJ]

theorem tp12b_fillerThermal_scalar (y : ℝ) (hy : 0 < y)
    (hl : Integrable (fun v => tp12b_fullLatticeContinuousDensity 0 v * tp12b_thermalKernel 0 y v) (volume.restrict (Ioi (0 : ℝ))))
    (hc : Integrable (fun v => tp12b_thermalKernel 0 y v) (volume.restrict (Ioi (0 : ℝ)))) :
    Real.sqrt y * tp12b_completeFillerThermal 0 y = Real.sqrt y * (1 + ∫ r : ℝ, tp12b_radiusGaussianWeight r * tp12b_allSpinNonzeroVectorPartition 0 y r) + 1 := by
  have he : (fun v => tp12b_fillerContinuousDensity 0 v * tp12b_thermalKernel 0 y v) = fun v => tp12b_fullLatticeContinuousDensity 0 v * tp12b_thermalKernel 0 y v + (2 * Real.sqrt 2) * tp12b_thermalKernel 0 y v := by
    funext v
    simp only [tp12b_fillerContinuousDensity, if_pos rfl, if_true]
    ring
  have hk : Real.sqrt y * ((2 * Real.sqrt 2) * (∫ v in Ioi (0 : ℝ), tp12b_thermalKernel 0 y v)) = 1 := by
    simpa [tp12b_thermalKernel, tp12b_completionEnergy] using tp12b_constantFiller_thermal y hy
  have hlat : (∫ v in Ioi (0 : ℝ), tp12b_fullLatticeContinuousDensity 0 v * tp12b_thermalKernel 0 y v) = ∫ r : ℝ, tp12b_radiusGaussianWeight r * tp12b_allSpinNonzeroVectorPartition 0 y r := by
    exact (tp12b_allSpinLattice_thermal 0 y hy).symm
  unfold tp12b_completeFillerThermal tp12b_fillerContinuousThermal
  simp only [if_pos rfl, if_true]
  rw [he, integral_add hl (hc.const_mul _), integral_const_mul, hlat]
  calc
    _ = Real.sqrt y * (1 + ∫ r : ℝ, tp12b_radiusGaussianWeight r * tp12b_allSpinNonzeroVectorPartition 0 y r) + Real.sqrt y * ((2 * Real.sqrt 2) * (∫ v in Ioi (0 : ℝ), tp12b_thermalKernel 0 y v)) := by ring
    _ = _ := by rw [hk]

-- Step 5.2
structure TP12BPhysicalPrimary where
  h : ℝ
  hbar : ℝ
  J : ℤ
  multiplicity : ℕ
  h_pos : 0 < h
  hbar_pos : 0 < hbar
  spin_exact : h - hbar = (J : ℝ)
  multiplicity_pos : 0 < multiplicity
structure TP12BDiscreteAtom where
  J : ℤ
  energy : ℝ
  coefficient : ℤ
def tp12b_physicalSeedAtom (a : ℝ) (p : TP12BPhysicalPrimary) : TP12BDiscreteAtom := ⟨p.J, p.h + p.hbar - a, (p.multiplicity : ℤ)⟩
def tp12b_signedVacuumAtoms (a : ℝ) : List TP12BDiscreteAtom := [⟨0,-a,1⟩,⟨1,1-a,-1⟩,⟨-1,1-a,-1⟩,⟨0,2-a,1⟩]
def tp12b_prescribedDiscreteAtoms (a : ℝ) (seed : List TP12BPhysicalPrimary) := tp12b_signedVacuumAtoms a ++ seed.map (tp12b_physicalSeedAtom a)
def tp12b_discreteAtomThermal (J : ℤ) (y : ℝ) (p : TP12BDiscreteAtom) : ℝ := if p.J = J then (p.coefficient : ℝ) * Real.exp (-2 * Real.pi * y * p.energy) else 0
def tp12b_discreteThermal (J : ℤ) (y : ℝ) (atoms : List TP12BDiscreteAtom) : ℝ := (atoms.map (tp12b_discreteAtomThermal J y)).sum
theorem tp12b_discreteThermal_append (J : ℤ) (y : ℝ) (A B : List TP12BDiscreteAtom) : tp12b_discreteThermal J y (A ++ B) = tp12b_discreteThermal J y A + tp12b_discreteThermal J y B := by simp [tp12b_discreteThermal]
theorem tp12b_signedVacuum_scalar (a y : ℝ) : tp12b_discreteThermal 0 y (tp12b_signedVacuumAtoms a) = Real.exp (-2 * Real.pi * y * (-a)) + Real.exp (-2 * Real.pi * y * (2-a)) := by
  simp [tp12b_discreteThermal, tp12b_discreteAtomThermal, tp12b_signedVacuumAtoms]

theorem tp12b_signedVacuum_spin_one (a y : ℝ) : tp12b_discreteThermal 1 y (tp12b_signedVacuumAtoms a) = -Real.exp (-2 * Real.pi * y * (1-a)) := by
  simp [tp12b_discreteThermal, tp12b_discreteAtomThermal, tp12b_signedVacuumAtoms]

theorem tp12b_signedVacuum_spin_neg_one (a y : ℝ) : tp12b_discreteThermal (-1) y (tp12b_signedVacuumAtoms a) = -Real.exp (-2 * Real.pi * y * (1-a)) := by
  simp [tp12b_discreteThermal, tp12b_discreteAtomThermal, tp12b_signedVacuumAtoms]

theorem tp12b_signedVacuum_other_spin (a y : ℝ) (J : ℤ) (h0 : J ≠ 0) (hp : J ≠ 1) (hm : J ≠ -1) : tp12b_discreteThermal J y (tp12b_signedVacuumAtoms a) = 0 := by
  simp [tp12b_discreteThermal, tp12b_discreteAtomThermal, tp12b_signedVacuumAtoms, Ne.symm h0, Ne.symm hp, Ne.symm hm]

theorem tp12b_prescribedDiscrete_thermal (a y : ℝ) (J : ℤ) (seed : List TP12BPhysicalPrimary) : tp12b_discreteThermal J y (tp12b_prescribedDiscreteAtoms a seed) = tp12b_discreteThermal J y (tp12b_signedVacuumAtoms a) + tp12b_discreteThermal J y (seed.map (tp12b_physicalSeedAtom a)) := by
  exact tp12b_discreteThermal_append J y _ _

theorem tp12b_physicalSeedAtom_thermal (a y : ℝ) (J : ℤ) (p : TP12BPhysicalPrimary) : tp12b_discreteAtomThermal J y (tp12b_physicalSeedAtom a p) = if p.J = J then (p.multiplicity : ℝ) * Real.exp (-2 * Real.pi * y * (p.h + p.hbar - a)) else 0 := by
  simp [tp12b_discreteAtomThermal, tp12b_physicalSeedAtom]

def tp12b_thresholdAtom (K : ℕ) : TP12BDiscreteAtom := ⟨0,0,(K : ℤ)⟩
def tp12b_thresholdMultiplicity (K : ℕ) (J : ℤ) : ℕ := if J = 0 then K else 0
def tp12b_backgroundDiscreteAtoms (K : ℕ) (atoms : List TP12BDiscreteAtom) := atoms ++ [tp12b_thresholdAtom K]
theorem tp12b_thresholdMultiplicity_exact (K : ℕ) : tp12b_thresholdMultiplicity K 0 = K ∧ (∀ J : ℤ, J ≠ 0 → tp12b_thresholdMultiplicity K J = 0) := by
  constructor
  · simp [tp12b_thresholdMultiplicity]
  · intro J hJ; simp [tp12b_thresholdMultiplicity,hJ]
theorem tp12b_thresholdAtom_thermal (K : ℕ) (J : ℤ) (y : ℝ) : tp12b_discreteAtomThermal J y (tp12b_thresholdAtom K) = (K : ℝ) * (if J = 0 then 1 else 0) := by
  by_cases hJ : J = 0
  · subst J; simp [tp12b_discreteAtomThermal,tp12b_thresholdAtom]
  · simp [tp12b_discreteAtomThermal,tp12b_thresholdAtom,hJ,Ne.symm hJ]
theorem tp12b_backgroundDiscrete_thermal (K : ℕ) (atoms : List TP12BDiscreteAtom) (J : ℤ) (y : ℝ) : tp12b_discreteThermal J y (tp12b_backgroundDiscreteAtoms K atoms) = tp12b_discreteThermal J y atoms + (K : ℝ) * (if J = 0 then 1 else 0) := by
  rw [tp12b_backgroundDiscreteAtoms,tp12b_discreteThermal_append]
  simpa [tp12b_discreteThermal] using congrArg (fun x : ℝ => tp12b_discreteThermal J y atoms + x) (tp12b_thresholdAtom_thermal K J y)
-- Step 5.3
def tp12b_balanceRayDensity := tp12b_directBalancingDensity
theorem tp12b_balanceRay_nonneg (u : ℝ) : 0 ≤ tp12b_balanceRayDensity u := tp12b_directBalancingDensity_nonneg u

theorem tp12b_balanceRay_outside (u : ℝ) (h : u ∉ Icc (1 : ℝ) 2) : tp12b_balanceRayDensity u = 0 := by
  simp [tp12b_balanceRayDensity, tp12b_directBalancingDensity, h]

theorem tp12b_balanceRay_threshold : tp12b_balanceRayDensity 0 = 0 := by
  apply tp12b_balanceRay_outside
  norm_num

theorem tp12b_balanceRay_indicator : tp12b_balanceRayDensity = (Icc (1 : ℝ) 2).indicator tp12b_balancingDensity := by
  classical
  funext u
  by_cases h : u ∈ Icc (1 : ℝ) 2 <;> simp [tp12b_balanceRayDensity,tp12b_directBalancingDensity,h]
theorem tp12b_balanceRay_integrable : Integrable tp12b_balanceRayDensity volume := by
  rw [tp12b_balanceRay_indicator]
  apply IntegrableOn.integrable_indicator
  · exact Continuous.integrableOn_Icc (by unfold tp12b_balancingDensity; fun_prop)
  · exact measurableSet_Icc
theorem tp12b_balanceRay_normalized : (∫ u : ℝ, tp12b_balanceRayDensity u) = 1 := by
  rw [tp12b_balanceRay_indicator, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  exact tp12b_balancingDensity_integral
def tp12b_balanceEnergyDensity (J : ℤ) (z : ℝ) : ℝ := if |(J : ℝ)| < z then tp12b_balanceRayDensity (Real.sqrt (z - |(J : ℝ)|)) / (2 * Real.sqrt (z - |(J : ℝ)|)) else 0

theorem tp12b_balanceEnergy_nonneg (J : ℤ) (z : ℝ) : 0 ≤ tp12b_balanceEnergyDensity J z := by
  unfold tp12b_balanceEnergyDensity
  split_ifs
  · exact div_nonneg (tp12b_balanceRay_nonneg _) (by positivity)
  · exact le_rfl

theorem tp12b_balanceEnergy_below_threshold (J : ℤ) (z : ℝ) (hz : z ≤ |(J : ℝ)|) : tp12b_balanceEnergyDensity J z = 0 := by
  simp [tp12b_balanceEnergyDensity, not_lt_of_ge hz]

theorem tp12b_balanceEnergy_jacobian (J : ℤ) (u : ℝ) (hu : 0 < u) : (2 * u) * tp12b_balanceEnergyDensity J (|(J : ℝ)| + u^2) = tp12b_balanceRayDensity u := by
  have hz : |(J : ℝ)| < |(J : ℝ)| + u^2 := by nlinarith
  unfold tp12b_balanceEnergyDensity
  rw [if_pos hz, show |(J : ℝ)| + u^2 - |(J : ℝ)| = u^2 by ring, Real.sqrt_sq_eq_abs, abs_of_pos hu]
  field_simp [ne_of_gt hu]

theorem tp12b_balanceEnergy_no_atom (J : ℤ) (z : ℝ) : (∫ x in ({z} : Set ℝ), tp12b_balanceEnergyDensity J x) = 0 := by simp

theorem tp12b_balanceEnergy_compact_support (J : ℤ) (z : ℝ) (hz : z ∉ Icc (|(J : ℝ)| + 1) (|(J : ℝ)| + 4)) : tp12b_balanceEnergyDensity J z = 0 := by
  by_cases h : |(J : ℝ)| < z
  · unfold tp12b_balanceEnergyDensity
    rw [if_pos h]
    have hout : Real.sqrt (z - |(J : ℝ)|) ∉ Icc (1 : ℝ) 2 := by
      intro hm
      have hs := Real.sq_sqrt (sub_nonneg.mpr (le_of_lt h))
      have hs0 := Real.sqrt_nonneg (z - |(J : ℝ)|)
      have hlo : 1 ≤ (Real.sqrt (z - |(J : ℝ)|))^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hm.1) (add_nonneg hs0 (by norm_num : (0 : ℝ) ≤ 1))]
      have hhi : (Real.sqrt (z - |(J : ℝ)|))^2 ≤ 4 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hm.2) (add_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs0)]
      apply hz
      constructor <;> linarith
    rw [tp12b_balanceRay_outside _ hout, zero_div]
  · exact tp12b_balanceEnergy_below_threshold J z (le_of_not_gt h)

def tp12b_signedSpinMass (J : ℤ) (atoms : List TP12BDiscreteAtom) : ℝ := (atoms.map (fun p => if p.J = J then (p.coefficient : ℝ) else 0)).sum
theorem tp12b_signedSpinMass_thermal_zero (J : ℤ) (atoms : List TP12BDiscreteAtom) : tp12b_discreteThermal J 0 atoms = tp12b_signedSpinMass J atoms := by
  unfold tp12b_discreteThermal tp12b_signedSpinMass
  induction atoms with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih]
    by_cases h : p.J = J <;> simp [tp12b_discreteAtomThermal,h]
def tp12b_signedBalanceRay (J : ℤ) (atoms : List TP12BDiscreteAtom) (u : ℝ) : ℝ := -(tp12b_signedSpinMass J atoms) * tp12b_balanceRayDensity u
theorem tp12b_signedBalanceRay_integrable (J : ℤ) (atoms : List TP12BDiscreteAtom) : Integrable (tp12b_signedBalanceRay J atoms) volume := by exact tp12b_balanceRay_integrable.const_mul _
theorem tp12b_signedBalanceRay_mass (J : ℤ) (atoms : List TP12BDiscreteAtom) : (∫ u : ℝ, tp12b_signedBalanceRay J atoms u) = -(tp12b_signedSpinMass J atoms) := by
  unfold tp12b_signedBalanceRay
  rw [integral_const_mul,tp12b_balanceRay_normalized,mul_one]
theorem tp12b_prescribedSpectrum_balanced (J : ℤ) (atoms : List TP12BDiscreteAtom) : tp12b_signedSpinMass J atoms + (∫ u : ℝ, tp12b_signedBalanceRay J atoms u) = 0 := by
  rw [tp12b_signedBalanceRay_mass]
  ring

def tp12b_balanceThermal (J : ℤ) (y : ℝ) (atoms : List TP12BDiscreteAtom) : ℝ := ∫ u : ℝ, tp12b_signedBalanceRay J atoms u * Real.exp (-2 * Real.pi * y * (|(J : ℝ)| + u^2))

theorem tp12b_balanceThermal_integrable (J : ℤ) (y : ℝ) (hy : 0 < y) (atoms : List TP12BDiscreteAtom) : Integrable (fun u => tp12b_signedBalanceRay J atoms u * Real.exp (-2 * Real.pi * y * (|(J : ℝ)| + u^2))) volume := by
  apply (tp12b_signedBalanceRay_integrable J atoms).norm.mono'
  · exact (tp12b_signedBalanceRay_integrable J atoms).aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))
  · filter_upwards [] with u
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have he : Real.exp (-2 * Real.pi * y * (|(J : ℝ)| + u^2)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have h₁ : 0 ≤ 2 * Real.pi * y := by positivity
      have h₂ : 0 ≤ |(J : ℝ)| + u^2 := by positivity
      nlinarith only [mul_nonneg h₁ h₂]
    exact mul_le_of_le_one_right (norm_nonneg _) he

def tp12b_balancedInputThermal (J : ℤ) (y : ℝ) (atoms : List TP12BDiscreteAtom) : ℝ := tp12b_discreteThermal J y atoms + tp12b_balanceThermal J y atoms

theorem tp12b_balancedInput_zero_mass (J : ℤ) (atoms : List TP12BDiscreteAtom) : tp12b_balancedInputThermal J 0 atoms = 0 := by
  unfold tp12b_balancedInputThermal tp12b_balanceThermal
  simp only [mul_zero, zero_mul, Real.exp_zero, mul_one]
  rw [tp12b_signedSpinMass_thermal_zero]
  exact tp12b_prescribedSpectrum_balanced J atoms

def tp12b_discreteEval (atoms : List TP12BDiscreteAtom) (j : ℤ) (f : ℝ → ℝ) : ℝ := (atoms.map (fun p => if p.J = j then (p.coefficient : ℝ) * f p.energy else 0)).sum
theorem tp12b_discreteEval_one (atoms : List TP12BDiscreteAtom) (j : ℤ) : tp12b_discreteEval atoms j (fun _ => 1) = tp12b_signedSpinMass j atoms := by
  unfold tp12b_discreteEval tp12b_signedSpinMass
  induction atoms with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih]
    by_cases h : p.J = j <;> simp [h]
def tp12b_subtractionEval (atoms : List TP12BDiscreteAtom) (j : ℤ) (f : ℝ → ℝ) : ℝ := ∫ u : ℝ, tp12b_signedBalanceRay j atoms u * f (tp12b_completionEnergy j u)
def tp12b_balancedSeedEval (atoms : List TP12BDiscreteAtom) (j : ℤ) (f : ℝ → ℝ) : ℝ := tp12b_discreteEval atoms j f + tp12b_subtractionEval atoms j f
theorem tp12b_balancedSeedEval_one (atoms : List TP12BDiscreteAtom) (j : ℤ) : tp12b_balancedSeedEval atoms j (fun _ => 1) = 0 := by
  unfold tp12b_balancedSeedEval tp12b_subtractionEval
  simp only [mul_one]
  rw [tp12b_discreteEval_one,tp12b_signedBalanceRay_mass]
  ring
theorem tp12b_subtractionEval_one (atoms : List TP12BDiscreteAtom) (j : ℤ) : tp12b_subtractionEval atoms j (fun _ => 1) = -(tp12b_signedSpinMass j atoms) := by
  simpa [tp12b_subtractionEval] using tp12b_signedBalanceRay_mass j atoms

theorem tp12b_discreteEval_thermal (atoms : List TP12BDiscreteAtom) (j : ℤ) (y : ℝ) : tp12b_discreteEval atoms j (fun z => Real.exp (-2 * Real.pi * y * z)) = tp12b_discreteThermal j y atoms := by rfl

theorem tp12b_balancedSeedEval_thermal (atoms : List TP12BDiscreteAtom) (j : ℤ) (y : ℝ) : tp12b_balancedSeedEval atoms j (fun z => Real.exp (-2 * Real.pi * y * z)) = tp12b_balancedInputThermal j y atoms := by
  unfold tp12b_balancedSeedEval tp12b_balancedInputThermal
  rw [tp12b_discreteEval_thermal]
  rfl

-- Step 5.4
def tp12b_seedInputSpins (atoms : List TP12BDiscreteAtom) : Finset ℤ := (atoms.map (fun p => p.J)).toFinset

def tp12b_seedKernelEval (atoms : List TP12BDiscreteAtom) (j J : ℤ) (E m : ℝ) : ℝ := tp12b_balancedSeedEval atoms j (fun z => tp12b_physicalBalanced z (j : ℝ) E (J : ℝ) m)

def tp12b_relativeToOrdinary (J : ℤ) (v rho : ℝ) : ℝ := 2 * rho / Real.sqrt (2 * |(J : ℝ)| + v^2)
theorem tp12b_relativeToOrdinary_den_pos (J : ℤ) (v : ℝ) (hv : 0 < v) : 0 < Real.sqrt (2 * |(J : ℝ)| + v^2) := by
  apply Real.sqrt_pos.2
  have h : 0 ≤ 2 * |(J : ℝ)| := by positivity
  nlinarith

def tp12b_ordinarySeedDensity (atoms : List TP12BDiscreteAtom) (rho : ℤ → ℝ → ℝ) (J : ℤ) (v : ℝ) : ℝ := tp12b_relativeToOrdinary J v (rho J (tp12b_completionEnergy J v)) + tp12b_signedBalanceRay J atoms v
theorem tp12b_ordinarySeedDensity_exact (atoms : List TP12BDiscreteAtom) (rho : ℤ → ℝ → ℝ) (J : ℤ) (v : ℝ) : tp12b_ordinarySeedDensity atoms rho J v = 2 * rho J (|(J : ℝ)| + v^2) / Real.sqrt (2 * |(J : ℝ)| + v^2) - tp12b_signedSpinMass J atoms * tp12b_balanceRayDensity v := by
  unfold tp12b_ordinarySeedDensity tp12b_relativeToOrdinary tp12b_completionEnergy tp12b_signedBalanceRay
  ring

theorem tp12b_ordinarySeedDensity_exterior (atoms : List TP12BDiscreteAtom) (rho : ℤ → ℝ → ℝ) (J : ℤ) (v : ℝ) (hv : 2 < v) : tp12b_ordinarySeedDensity atoms rho J v = tp12b_relativeToOrdinary J v (rho J (tp12b_completionEnergy J v)) := by
  have hout : v ∉ Icc (1 : ℝ) 2 := by
    intro h
    exact (not_le_of_gt hv) h.2
  simp [tp12b_ordinarySeedDensity, tp12b_signedBalanceRay, tp12b_balanceRay_outside v hout]

theorem tp12b_ordinarySeedDensity_no_atom (atoms : List TP12BDiscreteAtom) (rho : ℤ → ℝ → ℝ) (J : ℤ) (v : ℝ) : (∫ u in ({v} : Set ℝ), tp12b_ordinarySeedDensity atoms rho J u) = 0 := by simp

def tp12b_ordinarySeedThermal (atoms : List TP12BDiscreteAtom) (rho : ℤ → ℝ → ℝ) (J : ℤ) (y : ℝ) : ℝ := ∫ v in Ioi (0 : ℝ), tp12b_ordinarySeedDensity atoms rho J v * tp12b_thermalKernel J y v

def tp12b_completeSeedThermal (atoms : List TP12BDiscreteAtom) (rho : ℤ → ℝ → ℝ) (J : ℤ) (y : ℝ) : ℝ := tp12b_discreteThermal J y atoms + tp12b_ordinarySeedThermal atoms rho J y

-- Step 5.5
def tp12b_physicalBackgroundDensity (K : ℕ) (atoms : List TP12BDiscreteAtom) (rho : ℤ → ℝ → ℝ) (J : ℤ) (v : ℝ) : ℝ := tp12b_ordinarySeedDensity atoms rho J v + (K : ℝ) * tp12b_fillerContinuousDensity J v
theorem tp12b_physicalBackground_no_atom (K : ℕ) (atoms : List TP12BDiscreteAtom) (rho : ℤ → ℝ → ℝ) (J : ℤ) (v : ℝ) : (∫ u in ({v} : Set ℝ), tp12b_physicalBackgroundDensity K atoms rho J u) = 0 := by simp
theorem tp12b_physicalBackgroundDensity_exact (K : ℕ) (atoms : List TP12BDiscreteAtom) (rho : ℤ → ℝ → ℝ) (J : ℤ) (v : ℝ) : tp12b_physicalBackgroundDensity K atoms rho J v = 2 * rho J (|(J : ℝ)| + v^2) / Real.sqrt (2 * |(J : ℝ)| + v^2) - tp12b_signedSpinMass J atoms * tp12b_balanceRayDensity v + (K : ℝ) * (tp12b_fullLatticeContinuousDensity J v + (if J = 0 then 2 * Real.sqrt 2 else 0)) := by
  unfold tp12b_physicalBackgroundDensity tp12b_fillerContinuousDensity
  rw [tp12b_ordinarySeedDensity_exact]

theorem tp12b_physicalBackground_increment (K L : ℕ) (atoms : List TP12BDiscreteAtom) (rho : ℤ → ℝ → ℝ) (J : ℤ) (v : ℝ) : tp12b_physicalBackgroundDensity (K + L) atoms rho J v = tp12b_physicalBackgroundDensity K atoms rho J v + (L : ℝ) * tp12b_fillerContinuousDensity J v := by
  unfold tp12b_physicalBackgroundDensity
  push_cast
  ring

theorem tp12b_physicalBackground_monotone (K L : ℕ) (hKL : K ≤ L) (atoms : List TP12BDiscreteAtom) (rho : ℤ → ℝ → ℝ) (J : ℤ) (v : ℝ) (hg : 0 ≤ tp12b_fillerContinuousDensity J v) : tp12b_physicalBackgroundDensity K atoms rho J v ≤ tp12b_physicalBackgroundDensity L atoms rho J v := by
  unfold tp12b_physicalBackgroundDensity
  have hcast : (K : ℝ) ≤ (L : ℝ) := by exact_mod_cast hKL
  exact add_le_add_left (mul_le_mul_of_nonneg_right hcast hg) _

theorem tp12b_physicalBackground_exterior (K : ℕ) (atoms : List TP12BDiscreteAtom) (rho : ℤ → ℝ → ℝ) (J : ℤ) (v : ℝ) (hv : 2 < v) : tp12b_physicalBackgroundDensity K atoms rho J v = tp12b_relativeToOrdinary J v (rho J (tp12b_completionEnergy J v)) + (K : ℝ) * tp12b_fillerContinuousDensity J v := by
  unfold tp12b_physicalBackgroundDensity
  rw [tp12b_ordinarySeedDensity_exterior atoms rho J v hv]

def tp12b_backgroundContinuousThermal (K : ℕ) (atoms : List TP12BDiscreteAtom) (rho : ℤ → ℝ → ℝ) (J : ℤ) (y : ℝ) : ℝ := ∫ v in Ioi (0 : ℝ), tp12b_physicalBackgroundDensity K atoms rho J v * tp12b_thermalKernel J y v

def tp12b_completeBackgroundThermal (K : ℕ) (atoms : List TP12BDiscreteAtom) (rho : ℤ → ℝ → ℝ) (J : ℤ) (y : ℝ) : ℝ := tp12b_discreteThermal J y (tp12b_backgroundDiscreteAtoms K atoms) + tp12b_backgroundContinuousThermal K atoms rho J y

theorem tp12b_backgroundContinuous_integrable (K : ℕ) (atoms : List TP12BDiscreteAtom) (rho : ℤ → ℝ → ℝ) (J : ℤ) (y : ℝ)
    (hs : Integrable (fun v => tp12b_ordinarySeedDensity atoms rho J v * tp12b_thermalKernel J y v) (volume.restrict (Ioi (0 : ℝ))))
    (hg : Integrable (fun v => tp12b_fillerContinuousDensity J v * tp12b_thermalKernel J y v) (volume.restrict (Ioi (0 : ℝ)))) :
    Integrable (fun v => tp12b_physicalBackgroundDensity K atoms rho J v * tp12b_thermalKernel J y v) (volume.restrict (Ioi (0 : ℝ))) := by
  have he : (fun v => tp12b_physicalBackgroundDensity K atoms rho J v * tp12b_thermalKernel J y v) = fun v => tp12b_ordinarySeedDensity atoms rho J v * tp12b_thermalKernel J y v + (K : ℝ) * (tp12b_fillerContinuousDensity J v * tp12b_thermalKernel J y v) := by
    funext v
    unfold tp12b_physicalBackgroundDensity
    ring
  rw [he]
  exact hs.add (hg.const_mul _)

theorem tp12b_backgroundContinuous_decomposition (K : ℕ) (atoms : List TP12BDiscreteAtom) (rho : ℤ → ℝ → ℝ) (J : ℤ) (y : ℝ)
    (hs : Integrable (fun v => tp12b_ordinarySeedDensity atoms rho J v * tp12b_thermalKernel J y v) (volume.restrict (Ioi (0 : ℝ))))
    (hg : Integrable (fun v => tp12b_fillerContinuousDensity J v * tp12b_thermalKernel J y v) (volume.restrict (Ioi (0 : ℝ)))) :
    tp12b_backgroundContinuousThermal K atoms rho J y = tp12b_ordinarySeedThermal atoms rho J y + (K : ℝ) * tp12b_fillerContinuousThermal J y := by
  unfold tp12b_backgroundContinuousThermal tp12b_ordinarySeedThermal tp12b_fillerContinuousThermal
  have he : (fun v => tp12b_physicalBackgroundDensity K atoms rho J v * tp12b_thermalKernel J y v) = fun v => tp12b_ordinarySeedDensity atoms rho J v * tp12b_thermalKernel J y v + (K : ℝ) * (tp12b_fillerContinuousDensity J v * tp12b_thermalKernel J y v) := by
    funext v
    unfold tp12b_physicalBackgroundDensity
    ring
  rw [he, integral_add hs (hg.const_mul _), integral_const_mul]

theorem tp12b_completeBackground_decomposition (K : ℕ) (atoms : List TP12BDiscreteAtom) (rho : ℤ → ℝ → ℝ) (J : ℤ) (y : ℝ)
    (hs : Integrable (fun v => tp12b_ordinarySeedDensity atoms rho J v * tp12b_thermalKernel J y v) (volume.restrict (Ioi (0 : ℝ))))
    (hg : Integrable (fun v => tp12b_fillerContinuousDensity J v * tp12b_thermalKernel J y v) (volume.restrict (Ioi (0 : ℝ)))) :
    tp12b_completeBackgroundThermal K atoms rho J y = tp12b_completeSeedThermal atoms rho J y + (K : ℝ) * tp12b_completeFillerThermal J y := by
  unfold tp12b_completeBackgroundThermal tp12b_completeSeedThermal tp12b_completeFillerThermal
  rw [tp12b_backgroundDiscrete_thermal, tp12b_backgroundContinuous_decomposition K atoms rho J y hs hg]
  ring

-- Step 5.6: Consolidated assembly theorems.
theorem tp12b_step5_background_formula (a : ℝ) (K : ℕ) (seed : List TP12BPhysicalPrimary) (rho : ℤ → ℝ → ℝ) (J : ℤ) (v : ℝ) : tp12b_physicalBackgroundDensity K (tp12b_prescribedDiscreteAtoms a seed) rho J v = 2 * rho J (|(J : ℝ)| + v^2) / Real.sqrt (2 * |(J : ℝ)| + v^2) - tp12b_signedSpinMass J (tp12b_prescribedDiscreteAtoms a seed) * tp12b_balanceRayDensity v + (K : ℝ) * (tp12b_fullLatticeContinuousDensity J v + (if J = 0 then 2 * Real.sqrt 2 else 0)) := by
  exact tp12b_physicalBackgroundDensity_exact K _ rho J v

theorem tp12b_step5_input_balance (a : ℝ) (seed : List TP12BPhysicalPrimary) (J : ℤ) : tp12b_balancedSeedEval (tp12b_prescribedDiscreteAtoms a seed) J (fun _ => 1) = 0 := by
  exact tp12b_balancedSeedEval_one _ J

theorem tp12b_step5_discrete_preservation (a : ℝ) (K : ℕ) (seed : List TP12BPhysicalPrimary) (J : ℤ) (y : ℝ) : tp12b_discreteThermal J y (tp12b_backgroundDiscreteAtoms K (tp12b_prescribedDiscreteAtoms a seed)) = tp12b_discreteThermal J y (tp12b_signedVacuumAtoms a) + tp12b_discreteThermal J y (seed.map (tp12b_physicalSeedAtom a)) + (K : ℝ) * (if J = 0 then 1 else 0) := by
  rw [tp12b_backgroundDiscrete_thermal, tp12b_prescribedDiscrete_thermal]

theorem tp12b_step5_threshold_exact (K : ℕ) : tp12b_thresholdMultiplicity K 0 = K ∧ (∀ J : ℤ, J ≠ 0 → tp12b_thresholdMultiplicity K J = 0) := tp12b_thresholdMultiplicity_exact K

theorem tp12b_step5_continuous_no_atoms (a : ℝ) (K : ℕ) (seed : List TP12BPhysicalPrimary) (rho : ℤ → ℝ → ℝ) (J : ℤ) (v : ℝ) : (∫ u in ({v} : Set ℝ), tp12b_physicalBackgroundDensity K (tp12b_prescribedDiscreteAtoms a seed) rho J u) = 0 := by
  exact tp12b_physicalBackground_no_atom K _ rho J v

theorem tp12b_step5_exterior_formula (a : ℝ) (K : ℕ) (seed : List TP12BPhysicalPrimary) (rho : ℤ → ℝ → ℝ) (J : ℤ) (v : ℝ) (hv : 2 < v) : tp12b_physicalBackgroundDensity K (tp12b_prescribedDiscreteAtoms a seed) rho J v = tp12b_relativeToOrdinary J v (rho J (tp12b_completionEnergy J v)) + (K : ℝ) * tp12b_fillerContinuousDensity J v := by
  exact tp12b_physicalBackground_exterior K _ rho J v hv

theorem tp12b_step5_filler_increment (a : ℝ) (K L : ℕ) (seed : List TP12BPhysicalPrimary) (rho : ℤ → ℝ → ℝ) (J : ℤ) (v : ℝ) : tp12b_physicalBackgroundDensity (K + L) (tp12b_prescribedDiscreteAtoms a seed) rho J v = tp12b_physicalBackgroundDensity K (tp12b_prescribedDiscreteAtoms a seed) rho J v + (L : ℝ) * tp12b_fillerContinuousDensity J v := by
  exact tp12b_physicalBackground_increment K L _ rho J v

theorem tp12b_step5_assembly (a : ℝ) (K : ℕ) (seed : List TP12BPhysicalPrimary) (rho : ℤ → ℝ → ℝ) :
    let atoms := tp12b_prescribedDiscreteAtoms a seed
    (∀ J : ℤ, tp12b_balancedSeedEval atoms J (fun _ => 1) = 0) ∧
    (tp12b_thresholdMultiplicity K 0 = K) ∧
    (∀ J : ℤ, J ≠ 0 → tp12b_thresholdMultiplicity K J = 0) ∧
    (∀ (J : ℤ) (v : ℝ), (∫ u in ({v} : Set ℝ), tp12b_physicalBackgroundDensity K atoms rho J u) = 0) ∧
    (∀ (J : ℤ) (y : ℝ), tp12b_discreteThermal J y (tp12b_backgroundDiscreteAtoms K atoms) = tp12b_discreteThermal J y atoms + (K : ℝ) * (if J = 0 then 1 else 0)) := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro J; exact tp12b_balancedSeedEval_one _ J
  · exact (tp12b_thresholdMultiplicity_exact K).1
  · exact (tp12b_thresholdMultiplicity_exact K).2
  · intro J v; exact tp12b_physicalBackground_no_atom K _ rho J v
  · intro J y; exact tp12b_backgroundDiscrete_thermal K _ J y
end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

theorem tp12b_actualImage_absolute (z E : ℝ) (j J : ℤ)
    (hp : 0 ≤ E+(J : ℝ)) (hn : 0 ≤ E-(J : ℝ)) :
    Summable (fun n : ℕ => |2*tp12b_kloosterman J j (n+0+1)/((n : ℝ)+0+1) *
      tp12b_physicalBalanced z (j : ℝ) E (J : ℝ) ((n : ℝ)+0+1)|) := by
  let C := |z+(j : ℝ)| + |z-(j : ℝ)|
  have h1 : |z+(j : ℝ)| ≤ C := by dsimp [C]; linarith [abs_nonneg (z-(j : ℝ))]
  have h2 : |z-(j : ℝ)| ≤ C := by dsimp [C]; linarith [abs_nonneg (z+(j : ℝ))]
  have h0 : 0 ≤ C := by dsimp [C]; positivity
  simpa only [Nat.cast_zero] using (tp12b_concrete_tail_bound z E C C j J 0 hp hn h1 h2 h0
    (le_trans (neg_le_abs _) h1) (le_trans (neg_le_abs _) h2)).1

def tp12b_actualSeedRho (atoms : List TP12BDiscreteAtom) (J : ℤ) (E : ℝ) : ℝ :=
  (atoms.map (fun p => (p.coefficient : ℝ) *
    (tp12b_allImages p.energy E p.J J - tp12b_balancingImage E p.J J))).sum

def tp12b_actualOrdinarySeed (atoms : List TP12BDiscreteAtom) (J : ℤ) (v : ℝ) : ℝ :=
  tp12b_ordinarySeedDensity atoms (tp12b_actualSeedRho atoms) J v

def tp12b_actualBackground (a : ℝ) (K : ℕ) (seed : List TP12BPhysicalPrimary)
    (J : ℤ) (v : ℝ) : ℝ :=
  tp12b_physicalBackgroundDensity K (tp12b_prescribedDiscreteAtoms a seed)
    (tp12b_actualSeedRho (tp12b_prescribedDiscreteAtoms a seed)) J v

theorem tp12b_actualSeedRho_cons (p : TP12BDiscreteAtom) (ps : List TP12BDiscreteAtom)
    (J : ℤ) (E : ℝ) :
    tp12b_actualSeedRho (p :: ps) J E =
      (p.coefficient : ℝ) * (tp12b_allImages p.energy E p.J J -
        tp12b_balancingImage E p.J J) + tp12b_actualSeedRho ps J E := by
  simp [tp12b_actualSeedRho]

theorem tp12b_actualBackground_formula (a : ℝ) (K : ℕ)
    (seed : List TP12BPhysicalPrimary) (J : ℤ) (v : ℝ) :
    tp12b_actualBackground a K seed J v =
      tp12b_actualOrdinarySeed (tp12b_prescribedDiscreteAtoms a seed) J v +
        (K : ℝ) * tp12b_fillerContinuousDensity J v := by rfl

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

theorem tp12b_thermalKernel_integrable (J : ℤ) (y : ℝ) (hy : 0 < y) :
    Integrable (fun v => tp12b_thermalKernel J y v) (volume.restrict (Ioi (0 : ℝ))) := by
  have h : 0 < 2 * Real.pi * y := by positivity
  have he : (fun v => tp12b_thermalKernel J y v) =
      fun v => Real.exp (-2 * Real.pi * y * |(J : ℝ)|) *
        Real.exp (-(2 * Real.pi * y) * v^2) := by
    funext v
    unfold tp12b_thermalKernel tp12b_completionEnergy
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  exact ((integrable_exp_neg_mul_sq h).const_mul _).restrict

theorem tp12b_nonzeroLatticeThermal_integrable (J : ℤ) (hJ : J ≠ 0)
    (y : ℝ) (hy : 0 < y) :
    Integrable (fun v => tp12b_fullLatticeContinuousDensity J v *
      tp12b_thermalKernel J y v) (volume.restrict (Ioi (0 : ℝ))) := by
  classical
  have he : (fun v => tp12b_fullLatticeContinuousDensity J v *
      tp12b_thermalKernel J y v) =
      fun v => ∑ p ∈ tp12b_completeSpinSector J,
        tp12b_physicalRadiusVectorDensity p.1 p.2 v *
          Real.exp (-2 * Real.pi * y * (|(J : ℝ)| + v^2)) := by
    funext v
    simp only [tp12b_fullLatticeContinuousDensity, if_neg hJ,
      tp12b_completeSpinDensity, tp12b_finiteRadiusDensity,
      tp12b_thermalKernel, tp12b_completionEnergy, Finset.sum_mul]
  rw [he]
  exact integrable_finset_sum _ (fun p hp =>
    tp12b_physicalVectorThermal_integrable p.1 p.2
      (tp12b_completeSpinSector_admissible J hJ p hp).1
      (tp12b_completeSpinSector_admissible J hJ p hp).2 y hy J)

theorem tp12b_nonzeroFillerThermal_integrable (J : ℤ) (hJ : J ≠ 0)
    (y : ℝ) (hy : 0 < y) :
    Integrable (fun v => tp12b_fillerContinuousDensity J v *
      tp12b_thermalKernel J y v) (volume.restrict (Ioi (0 : ℝ))) := by
  simpa only [tp12b_fillerContinuousDensity, if_neg hJ, add_zero] using
    tp12b_nonzeroLatticeThermal_integrable J hJ y hy

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory

def tp12_prefactor (y x : ℝ) : ℂ :=
  ((Real.pi : ℂ) / ((Real.pi : ℂ) * Complex.mk y x)) ^ (1 / 2 : ℂ)

theorem tp12_prefactor_base (y x : ℝ) (hy : 0 < y) :
    (Real.pi : ℂ) / ((Real.pi : ℂ) * Complex.mk y x) =
      (Complex.mk y x)⁻¹ := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hd := tp12_chiral_denominator_ne y x hy
  field_simp [hp, hd]

theorem tp12_prefactor_conj (y x : ℝ) (hy : 0 < y) :
    tp12_prefactor y (-x) = star (tp12_prefactor y x) := by
  unfold tp12_prefactor
  rw [tp12_prefactor_base y (-x) hy, tp12_prefactor_base y x hy]
  have hc : Complex.mk y (-x) = star (Complex.mk y x) := by
    apply Complex.ext <;> simp
  rw [hc, ← star_inv₀]
  have hr : 0 < ((Complex.mk y x)⁻¹).re := by
    rw [Complex.inv_re]
    exact div_pos hy (Complex.normSq_pos.mpr (tp12_chiral_denominator_ne y x hy))
  have ha : ((Complex.mk y x)⁻¹).arg ≠ Real.pi := by
    intro h
    have hh := Complex.arg_eq_pi_iff.mp h
    linarith [hh.1]
  change (starRingEnd ℂ ((Complex.mk y x)⁻¹)) ^ (1 / 2 : ℂ) =
    starRingEnd ℂ (((Complex.mk y x)⁻¹) ^ (1 / 2 : ℂ))
  have hh := Complex.conj_cpow ((Complex.mk y x)⁻¹) (1 / 2 : ℂ) ha
  have he : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    exact map_div₀ (starRingEnd ℂ) 1 2 |>.trans (by rw [map_one, map_ofNat])
  rw [he] at hh
  exact hh

theorem tp12_prefactor_product (y x : ℝ) (hy : 0 < y) :
    tp12_prefactor y (-x) * tp12_prefactor y x =
      ((Real.sqrt (y^2 + x^2) : ℝ) : ℂ)⁻¹ := by
  rw [tp12_prefactor_conj y x hy]
  have hs : tp12_prefactor y x ^ (2 : ℕ) = (Complex.mk y x)⁻¹ :=
    tp12_gaussian_prefactor_sq y x hy
  have hn := congrArg norm hs
  rw [norm_pow, norm_inv] at hn
  have hnorm : ‖Complex.mk y x‖ = Real.sqrt (y^2 + x^2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1 <;> ring
  rw [hnorm] at hn
  have hprod : star (tp12_prefactor y x) * tp12_prefactor y x =
      (‖tp12_prefactor y x‖ ^ 2 : ℝ) := by
    rw [mul_comm]
    exact Complex.mul_conj _
      |>.trans (by rw [Complex.normSq_eq_norm_sq])
  rw [hprod, hn]
  push_cast
  rfl

theorem tp12_physical_gaussian_iterated (m y x z j : ℝ)
    (hm : m ≠ 0) (hy : 0 < y) :
    (∫ u : ℝ, ∫ v : ℝ,
      (tp12_gaussFactor y (-x) (tp12_chiralFrequency m (z+j)) u *
       tp12_gaussFactor y x (tp12_chiralFrequency m (z-j)) v -
       tp12_gaussFactor y (-x) 0 u * tp12_gaussFactor y x 0 v)) =
    ((Real.sqrt (y^2+x^2) : ℝ) : ℂ)⁻¹ *
      (Complex.exp (-(Real.pi : ℂ) * ((z+j : ℝ) : ℂ) /
          ((m : ℂ)^2 * Complex.mk y (-x)) +
        -(Real.pi : ℂ) * ((z-j : ℝ) : ℂ) /
          ((m : ℂ)^2 * Complex.mk y x)) - 1) := by
  rw [tp12_balanced_gaussian_iterated y x hy]
  unfold tp12_gaussValue
  rw [tp12_chiral_exponent m y (-x) (z+j) hm hy,
    tp12_chiral_exponent m y x (z-j) hm hy]
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero, zero_div,
    Complex.exp_zero, mul_one]
  change tp12_prefactor y (-x) * _ * (tp12_prefactor y x * _) -
    tp12_prefactor y (-x) * tp12_prefactor y x = _
  rw [← tp12_prefactor_product y x hy, Complex.exp_add]
  ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory

theorem tp12_chiral_phase_identity (m y x z j : ℝ)
    (hm : m ≠ 0) (hy : 0 < y) :
    -(Real.pi : ℂ) * ((z+j : ℝ) : ℂ) /
          ((m : ℂ)^2 * Complex.mk y (-x)) +
        -(Real.pi : ℂ) * ((z-j : ℝ) : ℂ) /
          ((m : ℂ)^2 * Complex.mk y x) =
    -(2 * (Real.pi : ℂ)) * Complex.mk (z*y) (j*x) /
      ((m : ℂ)^2 * ((y^2+x^2 : ℝ) : ℂ)) := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hp := tp12_chiral_denominator_ne y x hy
  have hn := tp12_chiral_denominator_ne y (-x) hy
  have hr : 0 < y^2+x^2 := by positivity
  have hr' : ((y^2+x^2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hprod : Complex.mk y (-x) * Complex.mk y x =
      ((y^2+x^2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im] <;> ring
  have hsum : ((z+j : ℝ) : ℂ) * Complex.mk y x +
      ((z-j : ℝ) : ℂ) * Complex.mk y (-x) =
      2 * Complex.mk (z*y) (j*x) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  calc
    _ = -(Real.pi : ℂ) *
      (((z+j : ℝ) : ℂ) * Complex.mk y x +
       ((z-j : ℝ) : ℂ) * Complex.mk y (-x)) /
      ((m : ℂ)^2 * (Complex.mk y (-x) * Complex.mk y x)) := by
        field_simp [hm', hp, hn] <;> ring
    _ = _ := by rw [hsum, hprod]; ring

-- The actual balanced row profile (D.4), with no restriction on signed inputs.
def tp12_balancedRowProfile (m y x z j : ℝ) : ℂ :=
  ((Real.sqrt y : ℝ) : ℂ) / (m : ℂ) *
    ((Real.sqrt (y^2+x^2) : ℝ) : ℂ)⁻¹ *
    (Complex.exp (-(2 * (Real.pi : ℂ)) * Complex.mk (z*y) (j*x) /
      ((m : ℂ)^2 * ((y^2+x^2 : ℝ) : ℂ))) - 1)

theorem tp12_balancedRow_gaussian (m y x z j : ℝ)
    (hm : m ≠ 0) (hy : 0 < y) :
    ((Real.sqrt y : ℝ) : ℂ) / (m : ℂ) *
    (∫ u : ℝ, ∫ v : ℝ,
      (tp12_gaussFactor y (-x) (tp12_chiralFrequency m (z+j)) u *
       tp12_gaussFactor y x (tp12_chiralFrequency m (z-j)) v -
       tp12_gaussFactor y (-x) 0 u * tp12_gaussFactor y x 0 v)) =
    tp12_balancedRowProfile m y x z j := by
  rw [tp12_physical_gaussian_iterated m y x z j hm hy,
    tp12_chiral_phase_identity m y x z j hm hy]
  unfold tp12_balancedRowProfile
  ring

-- The continuous energy and spin variables of (D.8).
def tp12_contEnergy (u v : ℝ) : ℝ := (u^2+v^2)/2
def tp12_contSpin (u v : ℝ) : ℝ := (u^2-v^2)/2

theorem tp12_contEnergy_spin (u v : ℝ) :
    tp12_contEnergy u v + tp12_contSpin u v = u^2 ∧
    tp12_contEnergy u v - tp12_contSpin u v = v^2 := by
  unfold tp12_contEnergy tp12_contSpin
  constructor <;> ring

theorem tp12_contEnergy_support (u v : ℝ) :
    |tp12_contSpin u v| ≤ tp12_contEnergy u v := by
  obtain ⟨h₁,h₂⟩ := tp12_contEnergy_spin u v
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg u, sq_nonneg v]

theorem tp12_contEnergy_threshold (u v : ℝ) :
    tp12_contEnergy u v = |tp12_contSpin u v| ↔ u = 0 ∨ v = 0 := by
  obtain ⟨h₁,h₂⟩ := tp12_contEnergy_spin u v
  constructor
  · intro h
    by_cases hs : 0 ≤ tp12_contSpin u v
    · rw [abs_of_nonneg hs] at h
      right
      nlinarith
    · rw [abs_of_neg (lt_of_not_ge hs)] at h
      left
      nlinarith
  · intro h
    rcases h with h | h
    · subst u
      unfold tp12_contEnergy tp12_contSpin
      rw [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, zero_sub, neg_div,
        abs_neg, abs_of_nonneg (by positivity : 0 ≤ v^2/2)]
    · subst v
      unfold tp12_contEnergy tp12_contSpin
      rw [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, sub_zero,
        abs_of_nonneg (by positivity : 0 ≤ u^2/2)]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory

theorem tp12_threshold_section_null (u : ℝ) (hu : u ≠ 0) :
    (volume : Measure ℝ) {v | tp12_contEnergy u v = |tp12_contSpin u v|} = 0 := by
  have h : {v | tp12_contEnergy u v = |tp12_contSpin u v|} = ({0} : Set ℝ) := by
    ext v
    simp [tp12_contEnergy_threshold, hu]
  rw [h, measure_singleton]

theorem tp12_threshold_ae :
    ∀ᵐ u : ℝ ∂volume, ∀ᵐ v : ℝ ∂volume,
      |tp12_contSpin u v| < tp12_contEnergy u v := by
  have h : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by
    rw [ae_iff]
    simpa using (measure_singleton (0 : ℝ) : (volume : Measure ℝ) {0} = 0)
  filter_upwards [h] with u hu
  filter_upwards [h] with v hv
  exact lt_of_le_of_ne (tp12_contEnergy_support u v)
    (fun he => (tp12_contEnergy_threshold u v).mp he.symm |>.elim hu hv)

theorem tp12_cosine_symmetrization (a b : ℂ) :
    (Complex.exp (Complex.I*a) * Complex.exp (Complex.I*b) +
     Complex.exp (Complex.I*(-a)) * Complex.exp (Complex.I*b) +
     Complex.exp (Complex.I*a) * Complex.exp (Complex.I*(-b)) +
     Complex.exp (Complex.I*(-a)) * Complex.exp (Complex.I*(-b))) / 4 - 1 =
      Complex.cos a * Complex.cos b - 1 := by
  rw [Complex.cos, Complex.cos]
  simp only [mul_neg, neg_mul]
  ring

theorem tp12_energy_spin_jacobian (u v : ℝ) :
    (u * (-v) - v*u) = -2*u*v := by ring

theorem tp12_energy_spin_radical (u v : ℝ) :
    Real.sqrt (tp12_contEnergy u v ^ 2 - tp12_contSpin u v ^ 2) =
      |u*v| := by
  have h : tp12_contEnergy u v ^ 2 - tp12_contSpin u v ^ 2 = (u*v)^2 := by
    unfold tp12_contEnergy tp12_contSpin
    ring
  rw [h, Real.sqrt_sq_eq_abs]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

-- Exact positive-half-line square substitution, including its inverse density.
theorem tp12_square_substitution (g : ℝ → ℂ) :
    (∫ u in Ioi (0 : ℝ), g u) =
      ∫ q in Ioi (0 : ℝ), (1 / (2 * Real.sqrt q)) • g (Real.sqrt q) := by
  let h : ℝ → ℂ := fun q => (1 / (2 * Real.sqrt q)) • g (Real.sqrt q)
  have H := integral_comp_rpow_Ioi_of_pos (g := h) (p := (2 : ℝ)) (by norm_num)
  rw [← H]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hu' : 0 < u := hu
  have hs : Real.sqrt (u ^ (2 : ℝ)) = u := by
    rw [Real.rpow_two, Real.sqrt_sq_eq_abs, abs_of_pos hu']
  have hp : (2 : ℝ) - 1 = 1 := by norm_num
  change g u = (2 * u ^ ((2 : ℝ) - 1)) • h (u ^ (2 : ℝ))
  rw [hp, Real.rpow_one]
  dsimp [h]
  rw [hs, ← mul_assoc, ← Complex.ofReal_mul]
  have hc : 2 * u * (1 / (2 * u)) = 1 := by
    field_simp [hu'.ne']
  rw [hc, Complex.ofReal_one, one_mul]

-- Apply the actual substitution to both chiral coordinates.
theorem tp12_quadrant_square_substitution (g : ℝ → ℝ → ℂ) :
    (∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), g u v) =
      ∫ p in Ioi (0 : ℝ), (1 / (2 * Real.sqrt p)) •
        (∫ q in Ioi (0 : ℝ), (1 / (2 * Real.sqrt q)) •
          g (Real.sqrt p) (Real.sqrt q)) := by
  rw [tp12_square_substitution (fun u => ∫ v in Ioi (0 : ℝ), g u v)]
  congr 1
  funext p
  rw [tp12_square_substitution (g (Real.sqrt p))]

theorem tp12_chiral_square_density (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    (1 / (2 * Real.sqrt p)) * (1 / (2 * Real.sqrt q)) =
      1 / (4 * Real.sqrt (p*q)) := by
  rw [Real.sqrt_mul hp.le]
  have hp' := (Real.sqrt_pos.2 hp).ne'
  have hq' := (Real.sqrt_pos.2 hq).ne'
  field_simp [hp', hq'] <;> ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

-- Physical cosine numerator, expressed using the certified signed frequencies.
def tp12_physicalCosine (m z j E J : ℝ) : ℂ :=
  Complex.cos (tp12_chiralFrequency m (z+j) * (Real.sqrt (E+J) : ℂ)) *
  Complex.cos (tp12_chiralFrequency m (z-j) * (Real.sqrt (E-J) : ℂ)) - 1

theorem tp12_physicalCosine_chiral (m z j u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    tp12_physicalCosine m z j (tp12_contEnergy u v) (tp12_contSpin u v) =
      Complex.cos (tp12_chiralFrequency m (z+j) * (u : ℂ)) *
      Complex.cos (tp12_chiralFrequency m (z-j) * (v : ℂ)) - 1 := by
  obtain ⟨h₁,h₂⟩ := tp12_contEnergy_spin u v
  unfold tp12_physicalCosine
  rw [h₁,h₂, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs,
    abs_of_nonneg hu, abs_of_nonneg hv]

-- The actual integrated quadrant density with the physical numerator.
theorem tp12_physical_quadrant_density (m z j : ℝ) (f : ℝ → ℝ → ℂ) :
    (∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ),
      f (tp12_contEnergy u v) (tp12_contSpin u v) *
        tp12_physicalCosine m z j (tp12_contEnergy u v) (tp12_contSpin u v)) =
    ∫ p in Ioi (0 : ℝ), ∫ q in Ioi (0 : ℝ),
      (1 / (4 * Real.sqrt (p*q))) •
        (f ((p+q)/2) ((p-q)/2) *
          tp12_physicalCosine m z j ((p+q)/2) ((p-q)/2)) := by
  rw [tp12_quadrant_square_substitution]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro p hp
  have hp' : 0 < p := hp
  change (1 / (2 * Real.sqrt p)) • (∫ q in Ioi (0 : ℝ),
    (1 / (2 * Real.sqrt q)) • (f (tp12_contEnergy (Real.sqrt p) (Real.sqrt q))
      (tp12_contSpin (Real.sqrt p) (Real.sqrt q)) *
      tp12_physicalCosine m z j (tp12_contEnergy (Real.sqrt p) (Real.sqrt q))
        (tp12_contSpin (Real.sqrt p) (Real.sqrt q)))) = _
  rw [← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro q hq
  have hq' : 0 < q := hq
  change (1 / (2 * Real.sqrt p)) • ((1 / (2 * Real.sqrt q)) •
    (f (tp12_contEnergy (Real.sqrt p) (Real.sqrt q))
      (tp12_contSpin (Real.sqrt p) (Real.sqrt q)) *
      tp12_physicalCosine m z j (tp12_contEnergy (Real.sqrt p) (Real.sqrt q))
        (tp12_contSpin (Real.sqrt p) (Real.sqrt q)))) = _
  rw [smul_smul, tp12_chiral_square_density p q hp' hq']
  unfold tp12_contEnergy tp12_contSpin
  rw [Real.sq_sqrt hp'.le, Real.sq_sqrt hq'.le]

theorem tp12_energy_spin_density (E J : ℝ) (h : |J| < E) :
    (2 : ℝ) * (1 / (4 * Real.sqrt ((E+J)*(E-J)))) =
      1 / (2 * Real.sqrt (E^2-J^2)) := by
  have he : (E+J)*(E-J) = E^2-J^2 := by ring
  rw [he]
  have hh := abs_lt.mp h
  have hs : 0 < Real.sqrt (E^2-J^2) := by
    apply Real.sqrt_pos.2
    rw [← he]
    exact mul_pos (by linarith) (by linarith)
  field_simp [hs.ne'] <;> ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

def tp12_balancedGaussian (y x : ℝ) (a b : ℂ) (w : ℝ × ℝ) : ℂ :=
  tp12_gaussFactor y (-x) a w.1 * tp12_gaussFactor y x b w.2 -
  tp12_gaussFactor y (-x) 0 w.1 * tp12_gaussFactor y x 0 w.2

theorem tp12_balancedGaussian_integrable (y x : ℝ) (hy : 0 < y) (a b : ℂ) :
    Integrable (tp12_balancedGaussian y x a b)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  unfold tp12_balancedGaussian
  exact ((tp12_gaussFactor_integrable y (-x) hy a).mul_prod
    (tp12_gaussFactor_integrable y x hy b)).sub
    ((tp12_gaussFactor_integrable y (-x) hy 0).mul_prod
    (tp12_gaussFactor_integrable y x hy 0))

theorem tp12_physicalGaussian_product (m y x z j : ℝ)
    (hm : m ≠ 0) (hy : 0 < y) :
    ((Real.sqrt y : ℝ) : ℂ) / (m : ℂ) *
      (∫ w, tp12_balancedGaussian y x (tp12_chiralFrequency m (z+j))
        (tp12_chiralFrequency m (z-j)) w
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) =
      tp12_balancedRowProfile m y x z j := by
  rw [integral_prod _ (tp12_balancedGaussian_integrable y x hy _ _)]
  exact tp12_balancedRow_gaussian m y x z j hm hy

theorem tp12_threshold_product_ae :
    ∀ᵐ w : ℝ × ℝ ∂((volume : Measure ℝ).prod (volume : Measure ℝ)),
      |tp12_contSpin w.1 w.2| < tp12_contEnergy w.1 w.2 := by
  have hs : MeasurableSet {w : ℝ × ℝ |
      |tp12_contSpin w.1 w.2| < tp12_contEnergy w.1 w.2} := by
    apply measurableSet_lt
    · unfold tp12_contSpin
      fun_prop
    · unfold tp12_contEnergy
      fun_prop
  exact (Measure.ae_prod_iff_ae_ae hs).2 tp12_threshold_ae

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

-- Translation of the positive half-line, without an integrability assumption.
theorem tp12_translate_Ioi (g : ℝ → ℂ) (a : ℝ) :
    (∫ x in Ioi (0 : ℝ), g (x+a)) = ∫ x in Ioi a, g x := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) a).integral_comp
    (Homeomorph.addRight a).measurableEmbedding ((Ioi a).indicator g)
  rw [← integral_indicator measurableSet_Ioi]
  rw [← integral_indicator measurableSet_Ioi]
  rw [← h]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : 0 < x
  · rw [Set.indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx),
      Set.indicator_of_mem (show x+a ∈ Ioi a from by
        change a < x+a
        linarith)]
  · rw [Set.indicator_of_not_mem (show x ∉ Ioi (0 : ℝ) from hx),
      Set.indicator_of_not_mem (show x+a ∉ Ioi a from by
        change ¬ a < x+a
        linarith)]

-- For fixed positive p, change the second chiral coordinate q to E.
theorem tp12_energy_slice_substitution (g : ℝ → ℂ) (p : ℝ) :
    (∫ q in Ioi (0 : ℝ), g ((p+q)/2)) =
      (2 : ℝ) • ∫ E in Ioi (p/2), g E := by
  have h := integral_comp_mul_left_Ioi
    (fun x : ℝ => g (x+p/2)) (0 : ℝ) (b := (1/2 : ℝ)) (by norm_num)
  have he : (∫ q in Ioi (0 : ℝ), g ((p+q)/2)) =
      ∫ q in Ioi (0 : ℝ), g ((1/2 : ℝ)*q+p/2) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro q hq
    congr 1
    ring
  rw [he, h]
  norm_num
  rw [tp12_translate_Ioi]

theorem tp12_energy_slice_physical (f : ℝ → ℝ → ℂ) (p : ℝ) :
    (∫ q in Ioi (0 : ℝ), f ((p+q)/2) ((p-q)/2)) =
      (2 : ℝ) • ∫ E in Ioi (p/2), f E (p-E) := by
  rw [← tp12_energy_slice_substitution (fun E => f E (p-E)) p]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro q hq
  change f ((p+q)/2) ((p-q)/2) = f ((p+q)/2) (p-(p+q)/2)
  congr 1
  ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

def tp12_cosGaussian (y x : ℝ) (a : ℂ) (u : ℝ) : ℂ :=
  Complex.cos (a * (u : ℂ)) *
    Complex.exp (-(Real.pi : ℂ) * Complex.mk y x * (u : ℂ)^2)

theorem tp12_cosGaussian_average (y x : ℝ) (a : ℂ) (u : ℝ) :
    tp12_cosGaussian y x a u =
      (tp12_gaussFactor y x a u + tp12_gaussFactor y x (-a) u) / 2 := by
  unfold tp12_cosGaussian tp12_gaussFactor
  rw [Complex.cos]
  simp only [mul_neg, neg_mul]
  ring_nf

theorem tp12_cosGaussian_integrable (y x : ℝ) (hy : 0 < y) (a : ℂ) :
    Integrable (tp12_cosGaussian y x a) := by
  have he : tp12_cosGaussian y x a = fun u =>
      (tp12_gaussFactor y x a u + tp12_gaussFactor y x (-a) u) * (2 : ℂ)⁻¹ := by
    funext u
    rw [tp12_cosGaussian_average, div_eq_mul_inv]
  rw [he]
  exact ((tp12_gaussFactor_integrable y x hy a).add
    (tp12_gaussFactor_integrable y x hy (-a))).mul_const _

theorem tp12_cosGaussian_integral (y x : ℝ) (hy : 0 < y) (a : ℂ) :
    (∫ u : ℝ, tp12_cosGaussian y x a u) = tp12_gaussValue y x a := by
  have he : tp12_cosGaussian y x a = fun u =>
      (tp12_gaussFactor y x a u + tp12_gaussFactor y x (-a) u) * (2 : ℂ)⁻¹ := by
    funext u
    rw [tp12_cosGaussian_average, div_eq_mul_inv]
  have hn : tp12_gaussValue y x (-a) = tp12_gaussValue y x a := by
    unfold tp12_gaussValue
    rw [neg_sq]
  rw [he, integral_mul_const, integral_add
    (tp12_gaussFactor_integrable y x hy a)
    (tp12_gaussFactor_integrable y x hy (-a)),
    tp12_gaussFactor_integral y x hy a,
    tp12_gaussFactor_integral y x hy (-a), hn]
  ring

theorem tp12_balanced_cosine_product (y x : ℝ) (hy : 0 < y) (a b : ℂ) :
    (∫ w : ℝ × ℝ,
      (tp12_cosGaussian y (-x) a w.1 * tp12_cosGaussian y x b w.2 -
       tp12_cosGaussian y (-x) 0 w.1 * tp12_cosGaussian y x 0 w.2)
      ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) =
    tp12_gaussValue y (-x) a * tp12_gaussValue y x b -
      tp12_gaussValue y (-x) 0 * tp12_gaussValue y x 0 := by
  rw [integral_sub ((tp12_cosGaussian_integrable y (-x) hy a).mul_prod
    (tp12_cosGaussian_integrable y x hy b))
    ((tp12_cosGaussian_integrable y (-x) hy 0).mul_prod
    (tp12_cosGaussian_integrable y x hy 0))]
  rw [integral_prod_mul, integral_prod_mul]
  simp only [tp12_cosGaussian_integral _ _ hy]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

theorem tp12_even_half_integral (g : ℝ → ℂ) (hg : Integrable g)
    (he : ∀ x, g (-x) = g x) :
    (∫ x : ℝ, g x) = 2 * ∫ x in Ioi (0 : ℝ), g x := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (Homeomorph.neg ℝ).measurableEmbedding ((Ioi (0 : ℝ)).indicator g)
  have hn : (∫ x in Iio (0 : ℝ), g x) = ∫ x in Ioi (0 : ℝ), g x := by
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi, ← h]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x < 0
    · rw [Set.indicator_of_mem (show x ∈ Iio (0 : ℝ) from hx),
        Set.indicator_of_mem (show -x ∈ Ioi (0 : ℝ) from neg_pos.mpr hx), he]
    · rw [Set.indicator_of_not_mem (show x ∉ Iio (0 : ℝ) from hx),
        Set.indicator_of_not_mem (show -x ∉ Ioi (0 : ℝ) from by
          change ¬ 0 < -x
          linarith)]
  have hz : (∫ x in Ici (0 : ℝ), g x) = ∫ x in Ioi (0 : ℝ), g x :=
    integral_Ici_eq_integral_Ioi
  have hc := integral_add_compl (s := Iio (0 : ℝ)) measurableSet_Iio hg
  rw [compl_Iio, hz, hn] at hc
  rw [← hc]
  ring

theorem tp12_cosGaussian_even (y x : ℝ) (a : ℂ) (u : ℝ) :
    tp12_cosGaussian y x a (-u) = tp12_cosGaussian y x a u := by
  unfold tp12_cosGaussian
  rw [Complex.ofReal_neg, mul_neg, Complex.cos_neg, neg_sq]

theorem tp12_cosGaussian_half (y x : ℝ) (hy : 0 < y) (a : ℂ) :
    tp12_gaussValue y x a =
      2 * ∫ u in Ioi (0 : ℝ), tp12_cosGaussian y x a u := by
  rw [← tp12_cosGaussian_integral y x hy a]
  exact tp12_even_half_integral _ (tp12_cosGaussian_integrable y x hy a)
    (tp12_cosGaussian_even y x a)

theorem tp12_balanced_cosine_quadrant (y x : ℝ) (hy : 0 < y) (a b : ℂ) :
    (∫ w : ℝ × ℝ,
      (tp12_cosGaussian y (-x) a w.1 * tp12_cosGaussian y x b w.2 -
       tp12_cosGaussian y (-x) 0 w.1 * tp12_cosGaussian y x 0 w.2)
      ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) =
    4 * (∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ),
      (tp12_cosGaussian y (-x) a u * tp12_cosGaussian y x b v -
       tp12_cosGaussian y (-x) 0 u * tp12_cosGaussian y x 0 v)) := by
  rw [tp12_balanced_cosine_product y x hy a b]
  simp only [tp12_cosGaussian_half _ _ hy]
  have h (u : ℝ) :
      (∫ v in Ioi (0 : ℝ),
        (tp12_cosGaussian y (-x) a u * tp12_cosGaussian y x b v -
         tp12_cosGaussian y (-x) 0 u * tp12_cosGaussian y x 0 v)) =
      tp12_cosGaussian y (-x) a u * (∫ v in Ioi (0 : ℝ), tp12_cosGaussian y x b v) -
      tp12_cosGaussian y (-x) 0 u * (∫ v in Ioi (0 : ℝ), tp12_cosGaussian y x 0 v) := by
    rw [integral_sub ((tp12_cosGaussian_integrable y x hy b).integrableOn.const_mul _)
      ((tp12_cosGaussian_integrable y x hy 0).integrableOn.const_mul _),
      integral_const_mul, integral_const_mul]
  simp_rw [h]
  rw [integral_sub ((tp12_cosGaussian_integrable y (-x) hy a).integrableOn.mul_const _)
    ((tp12_cosGaussian_integrable y (-x) hy 0).integrableOn.mul_const _),
    integral_mul_const, integral_mul_const]
  ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

def tp12_energyPhase (y x E J : ℝ) : ℂ :=
  Complex.exp (-(2 * (Real.pi : ℂ)) * Complex.mk (y*E) (-x*J))

theorem tp12_energyPhase_chiral (y x u v : ℝ) :
    tp12_energyPhase y x (tp12_contEnergy u v) (tp12_contSpin u v) =
      Complex.exp (-(Real.pi : ℂ) * Complex.mk y (-x) * (u : ℂ)^2) *
      Complex.exp (-(Real.pi : ℂ) * Complex.mk y x * (v : ℂ)^2) := by
  rw [← Complex.exp_add]
  unfold tp12_energyPhase tp12_contEnergy tp12_contSpin
  congr 1
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring

theorem tp12_physical_cosine_integrand (m y x z j u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    tp12_energyPhase y x (tp12_contEnergy u v) (tp12_contSpin u v) *
      tp12_physicalCosine m z j (tp12_contEnergy u v) (tp12_contSpin u v) =
    tp12_cosGaussian y (-x) (tp12_chiralFrequency m (z+j)) u *
      tp12_cosGaussian y x (tp12_chiralFrequency m (z-j)) v -
    tp12_cosGaussian y (-x) 0 u * tp12_cosGaussian y x 0 v := by
  rw [tp12_energyPhase_chiral, tp12_physicalCosine_chiral m z j u v hu hv]
  unfold tp12_cosGaussian
  simp only [zero_mul, Complex.cos_zero, one_mul]
  ring

theorem tp12_physical_chiral_integral (m y x z j : ℝ)
    (hm : m ≠ 0) (hy : 0 < y) :
    tp12_balancedRowProfile m y x z j =
      ((Real.sqrt y : ℝ) : ℂ) / (m : ℂ) *
      (4 * (∫ p in Ioi (0 : ℝ), ∫ q in Ioi (0 : ℝ),
        (1 / (4 * Real.sqrt (p*q))) •
          (tp12_energyPhase y x ((p+q)/2) ((p-q)/2) *
            tp12_physicalCosine m z j ((p+q)/2) ((p-q)/2)))) := by
  rw [← tp12_physicalGaussian_product m y x z j hm hy]
  have h := tp12_balanced_cosine_product y x hy
    (tp12_chiralFrequency m (z+j)) (tp12_chiralFrequency m (z-j))
  have hg : (∫ w, tp12_balancedGaussian y x (tp12_chiralFrequency m (z+j))
        (tp12_chiralFrequency m (z-j)) w
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) =
      tp12_gaussValue y (-x) (tp12_chiralFrequency m (z+j)) *
        tp12_gaussValue y x (tp12_chiralFrequency m (z-j)) -
      tp12_gaussValue y (-x) 0 * tp12_gaussValue y x 0 := by
    rw [integral_prod _ (tp12_balancedGaussian_integrable y x hy _ _)]
    exact tp12_balanced_gaussian_iterated y x hy _ _
  rw [hg, ← h, tp12_balanced_cosine_quadrant y x hy,
    ← tp12_physical_quadrant_density m z j (tp12_energyPhase y x)]
  congr 2
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  exact (tp12_physical_cosine_integrand m y x z j u v
    (le_of_lt hu) (le_of_lt hv)).symm

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

def tp12_energyDensity (m y x z j E J : ℝ) : ℂ :=
  (1 / (2 * Real.sqrt (E^2-J^2))) •
    (tp12_energyPhase y x E J * tp12_physicalCosine m z j E J)

theorem tp12_chiral_to_energy_slice (m y x z j p : ℝ) :
    (∫ q in Ioi (0 : ℝ), (1 / (4 * Real.sqrt (p*q))) •
      (tp12_energyPhase y x ((p+q)/2) ((p-q)/2) *
        tp12_physicalCosine m z j ((p+q)/2) ((p-q)/2))) =
    ∫ E in Ioi (p/2), tp12_energyDensity m y x z j E (p-E) := by
  let f : ℝ → ℝ → ℂ := fun E J =>
    (1 / (4 * Real.sqrt ((E+J)*(E-J)))) •
      (tp12_energyPhase y x E J * tp12_physicalCosine m z j E J)
  have h := tp12_energy_slice_physical f p
  have he : (∫ q in Ioi (0 : ℝ), (1 / (4 * Real.sqrt (p*q))) •
      (tp12_energyPhase y x ((p+q)/2) ((p-q)/2) *
        tp12_physicalCosine m z j ((p+q)/2) ((p-q)/2))) =
      ∫ q in Ioi (0 : ℝ), f ((p+q)/2) ((p-q)/2) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro q hq
    have h1 : (p+q)/2 + (p-q)/2 = p := by ring
    have h2 : (p+q)/2 - (p-q)/2 = q := by ring
    simp only [f, h1, h2]
  rw [he, h, ← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro E hE
  change (2 : ℝ) • ((1 / (4 * Real.sqrt ((E+(p-E))*(E-(p-E))))) •
    (tp12_energyPhase y x E (p-E) * tp12_physicalCosine m z j E (p-E))) = _
  rw [smul_smul]
  unfold tp12_energyDensity
  have heq : (E+(p-E))*(E-(p-E)) = E^2-(p-E)^2 := by ring
  rw [heq]
  congr 1
  ring

theorem tp12_physical_energy_slice_integral (m y x z j : ℝ)
    (hm : m ≠ 0) (hy : 0 < y) :
    tp12_balancedRowProfile m y x z j =
      ((Real.sqrt y : ℝ) : ℂ) / (m : ℂ) *
      (4 * (∫ p in Ioi (0 : ℝ), ∫ E in Ioi (p/2),
        tp12_energyDensity m y x z j E (p-E))) := by
  rw [tp12_physical_chiral_integral m y x z j hm hy]
  simp_rw [tp12_chiral_to_energy_slice]

theorem tp12_energy_wedge_swap (g : ℝ → ℝ → ℂ)
    (hg : Integrable (fun w : ℝ × ℝ =>
      (Ioi (w.1/2)).indicator (g w.1) w.2)
      (((volume : Measure ℝ).restrict (Ioi 0)).prod (volume : Measure ℝ))) :
    (∫ p in Ioi (0 : ℝ), ∫ E in Ioi (p/2), g p E) =
      ∫ E : ℝ, ∫ p in Ioi (0 : ℝ),
        (Ioi (p/2)).indicator (g p) E := by
  calc
    _ = ∫ p in Ioi (0 : ℝ), ∫ E : ℝ,
        (Ioi (p/2)).indicator (g p) E := by
      simp_rw [integral_indicator measurableSet_Ioi]
    _ = _ := integral_integral_swap hg

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

theorem tp12_square_density_integrable (g : ℝ → ℂ)
    (hg : IntegrableOn g (Ioi 0)) :
    IntegrableOn (fun q : ℝ => (1 / (2 * Real.sqrt q)) • g (Real.sqrt q))
      (Ioi 0) := by
  let f : ℝ → ℂ := fun q => (1 / (2 * Real.sqrt q)) • g (Real.sqrt q)
  apply (integrableOn_Ioi_comp_rpow_iff f (p := (2 : ℝ)) (by norm_num)).mp
  apply hg.congr_fun
  · intro u hu
    have hu' : 0 < u := hu
    have hs : Real.sqrt (u ^ (2 : ℝ)) = u := by
      rw [Real.rpow_two, Real.sqrt_sq_eq_abs, abs_of_pos hu']
    change g u = (|(2 : ℝ)| * u ^ ((2 : ℝ)-1)) • f (u ^ (2 : ℝ))
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), show (2 : ℝ)-1 = 1 by norm_num,
      Real.rpow_one]
    dsimp [f]
    rw [hs, ← mul_assoc, ← Complex.ofReal_mul]
    have hc : 2*u*(1/(2*u)) = 1 := by field_simp [hu'.ne']
    rw [hc, Complex.ofReal_one, one_mul]
  · exact measurableSet_Ioi

def tp12_squareCosGaussian (y x : ℝ) (a : ℂ) (p : ℝ) : ℂ :=
  (1 / (2 * Real.sqrt p)) • tp12_cosGaussian y x a (Real.sqrt p)

theorem tp12_squareCosGaussian_integrable (y x : ℝ) (hy : 0 < y) (a : ℂ) :
    IntegrableOn (tp12_squareCosGaussian y x a) (Ioi 0) :=
  tp12_square_density_integrable _ (tp12_cosGaussian_integrable y x hy a).integrableOn

theorem tp12_balanced_square_product_integrable (y x : ℝ) (hy : 0 < y) (a b : ℂ) :
    Integrable (fun w : ℝ × ℝ =>
      tp12_squareCosGaussian y (-x) a w.1 * tp12_squareCosGaussian y x b w.2 -
      tp12_squareCosGaussian y (-x) 0 w.1 * tp12_squareCosGaussian y x 0 w.2)
      (((volume : Measure ℝ).restrict (Ioi 0)).prod
        ((volume : Measure ℝ).restrict (Ioi 0))) := by
  exact ((tp12_squareCosGaussian_integrable y (-x) hy a).mul_prod
    (tp12_squareCosGaussian_integrable y x hy b)).sub
    ((tp12_squareCosGaussian_integrable y (-x) hy 0).mul_prod
    (tp12_squareCosGaussian_integrable y x hy 0))

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

theorem tp12_translate_integrable_Ioi (g : ℝ → ℂ) (a : ℝ) :
    IntegrableOn (fun x => g (x+a)) (Ioi 0) ↔ IntegrableOn g (Ioi a) := by
  have h := (MeasurePreserving.integrableOn_comp_preimage
    (measurePreserving_add_right (volume : Measure ℝ) a)
    (Homeomorph.addRight a).measurableEmbedding (f := g) (s := Ioi a))
  have hs : (fun x : ℝ => x+a) ⁻¹' Ioi a = Ioi 0 := by
    ext x
    change a < x+a ↔ 0 < x
    constructor <;> intro hx <;> linarith
  simpa only [hs, Function.comp_def] using h

theorem tp12_energy_slice_integrable (g : ℝ → ℂ) (p : ℝ)
    (hg : IntegrableOn (fun q => g ((p+q)/2)) (Ioi 0)) :
    IntegrableOn g (Ioi (p/2)) := by
  have h : IntegrableOn (fun q : ℝ => g ((1/2 : ℝ)*q+p/2)) (Ioi 0) := by
    apply hg.congr_fun
    · intro q hq
      congr 1
      ring
    · exact measurableSet_Ioi
  have h' := (integrableOn_Ioi_comp_mul_left_iff
    (fun x : ℝ => g (x+p/2)) 0 (a := (1/2 : ℝ)) (by norm_num)).mp h
  rw [mul_zero] at h'
  exact (tp12_translate_integrable_Ioi g (p/2)).mp h'

theorem tp12_physical_chiral_density_integrable (m y x z j : ℝ) (hy : 0 < y) :
    Integrable (fun w : ℝ × ℝ =>
      (1 / (4 * Real.sqrt (w.1*w.2))) •
        (tp12_energyPhase y x ((w.1+w.2)/2) ((w.1-w.2)/2) *
          tp12_physicalCosine m z j ((w.1+w.2)/2) ((w.1-w.2)/2)))
      (((volume : Measure ℝ).restrict (Ioi 0)).prod
        ((volume : Measure ℝ).restrict (Ioi 0))) := by
  have h := tp12_balanced_square_product_integrable y x hy
    (tp12_chiralFrequency m (z+j)) (tp12_chiralFrequency m (z-j))
  apply h.congr
  apply (Measure.ae_prod_iff_ae_ae _).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    have hp' : 0 < p := hp
    have hq' : 0 < q := hq
    have hE : tp12_contEnergy (Real.sqrt p) (Real.sqrt q) = (p+q)/2 := by
      unfold tp12_contEnergy
      rw [Real.sq_sqrt hp'.le, Real.sq_sqrt hq'.le]
    have hJ : tp12_contSpin (Real.sqrt p) (Real.sqrt q) = (p-q)/2 := by
      unfold tp12_contSpin
      rw [Real.sq_sqrt hp'.le, Real.sq_sqrt hq'.le]
    have he := tp12_physical_cosine_integrand m y x z j (Real.sqrt p) (Real.sqrt q)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [hE, hJ] at he
    change tp12_squareCosGaussian y (-x) (tp12_chiralFrequency m (z+j)) p *
      tp12_squareCosGaussian y x (tp12_chiralFrequency m (z-j)) q -
      tp12_squareCosGaussian y (-x) 0 p * tp12_squareCosGaussian y x 0 q = _
    rw [he]
    unfold tp12_squareCosGaussian
    simp only [Algebra.smul_def, Complex.ofReal_mul]
    have hd := congrArg (fun r : ℝ => (r : ℂ)) (tp12_chiral_square_density p q hp' hq')
    change (algebraMap ℝ ℂ) (1 / (2 * Real.sqrt p) * (1 / (2 * Real.sqrt q))) =
      (algebraMap ℝ ℂ) (1 / (4 * Real.sqrt (p*q))) at hd
    rw [map_mul] at hd
    rw [← hd]
    ring
  · exact measurableSet_eq_fun
      (by unfold tp12_squareCosGaussian tp12_cosGaussian; fun_prop)
      (by
        have hmk (a b : ℝ) : Complex.mk a b = (a : ℂ) + (b : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
        unfold tp12_energyPhase tp12_physicalCosine
        simp only [hmk]
        fun_prop)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

def tp12_chiralDensity (m y x z j p q : ℝ) : ℂ :=
  (1 / (4 * Real.sqrt (p*q))) •
    (tp12_energyPhase y x ((p+q)/2) ((p-q)/2) *
      tp12_physicalCosine m z j ((p+q)/2) ((p-q)/2))

theorem tp12_energyDensity_affine (m y x z j p q : ℝ) :
    tp12_energyDensity m y x z j ((p+q)/2) (p-(p+q)/2) =
      (2 : ℝ) • tp12_chiralDensity m y x z j p q := by
  have hJ : p-(p+q)/2 = (p-q)/2 := by ring
  have hD : ((p+q)/2)^2-((p-q)/2)^2 = p*q := by ring
  rw [hJ]
  unfold tp12_energyDensity tp12_chiralDensity
  rw [hD, smul_smul]
  congr 1
  ring

theorem tp12_energyDensity_measurable (m y x z j : ℝ) :
    Measurable (fun w : ℝ × ℝ => tp12_energyDensity m y x z j w.2 (w.1-w.2)) := by
  have hmk (a b : ℝ) : Complex.mk a b = (a : ℂ) + (b : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  unfold tp12_energyDensity tp12_energyPhase tp12_physicalCosine
  simp only [hmk]
  fun_prop

theorem tp12_physical_energy_wedge_integrable (m y x z j : ℝ) (hy : 0 < y) :
    Integrable (fun w : ℝ × ℝ =>
      (Ioi (w.1/2)).indicator (fun E => tp12_energyDensity m y x z j E (w.1-E)) w.2)
      (((volume : Measure ℝ).restrict (Ioi 0)).prod (volume : Measure ℝ)) := by
  have h : Integrable (fun w : ℝ × ℝ => tp12_chiralDensity m y x z j w.1 w.2)
      (((volume : Measure ℝ).restrict (Ioi 0)).prod
        ((volume : Measure ℝ).restrict (Ioi 0))) :=
    tp12_physical_chiral_density_integrable m y x z j hy
  have hs : MeasurableSet {w : ℝ × ℝ | w.1/2 < w.2} := by
    apply measurableSet_lt <;> fun_prop
  have hm := (tp12_energyDensity_measurable m y x z j).indicator hs
  have hm' : Measurable (fun w : ℝ × ℝ =>
      (Ioi (w.1/2)).indicator (fun E => tp12_energyDensity m y x z j E (w.1-E)) w.2) := by
    convert hm using 1
  apply (integrable_prod_iff hm'.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [h.prod_right_ae] with p hp
    apply (integrable_indicator_iff measurableSet_Ioi).mpr
    apply tp12_energy_slice_integrable _ p
    simpa only [tp12_energyDensity_affine] using (Integrable.smul (2 : ℝ) hp)
  · have hn := ((integrable_prod_iff h.aestronglyMeasurable).mp h).2
    apply hn.congr
    filter_upwards [] with p
    rw [show (∫ E : ℝ, ‖(Ioi (p/2)).indicator
        (fun E => tp12_energyDensity m y x z j E (p-E)) E‖) =
        ∫ E in Ioi (p/2), ‖tp12_energyDensity m y x z j E (p-E)‖ by
      rw [← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      filter_upwards [] with E
      by_cases hE : E ∈ Ioi (p/2) <;> simp [hE]]
    have ht := tp12_energy_slice_substitution
      (fun E => (‖tp12_energyDensity m y x z j E (p-E)‖ : ℂ)) p
    have hc : (∫ q in Ioi (0 : ℝ),
        (‖tp12_energyDensity m y x z j ((p+q)/2) (p-(p+q)/2)‖ : ℂ)) =
        (2 : ℂ) * (∫ q in Ioi (0 : ℝ), (‖tp12_chiralDensity m y x z j p q‖ : ℂ)) := by
      simp_rw [tp12_energyDensity_affine, norm_smul]
      norm_num
      push_cast
      rw [integral_const_mul]
    rw [hc] at ht
    have hcast (f : ℝ → ℝ) (μ : Measure ℝ) :
        (∫ q, (f q : ℂ) ∂μ).re = ∫ q, f q ∂μ := by
      by_cases hf : Integrable f μ
      · have hg : Integrable (fun q => (f q : ℂ)) μ :=
          Complex.ofRealCLM.integrable_comp hf
        change Complex.reCLM (∫ q, (f q : ℂ) ∂μ) = _
        rw [← Complex.reCLM.integral_comp_comm hg]
        rfl
      · have hg : ¬ Integrable (fun q => (f q : ℂ)) μ := by
          intro h
          apply hf
          exact Complex.reCLM.integrable_comp h
        rw [integral_undef hg, integral_undef hf]
        rfl
    have ht' : (∫ q in Ioi (0 : ℝ), (‖tp12_chiralDensity m y x z j p q‖ : ℂ)) =
        ∫ E in Ioi (p/2), (‖tp12_energyDensity m y x z j E (p-E)‖ : ℂ) := by
      change (2 : ℂ) * _ = (2 : ℂ) * _ at ht
      exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) ht
    have hr := congrArg Complex.re ht'
    rw [hcast, hcast] at hr
    exact hr

theorem tp12_physical_energy_wedge_exchange (m y x z j : ℝ)
    (hm : m ≠ 0) (hy : 0 < y) :
    tp12_balancedRowProfile m y x z j =
      ((Real.sqrt y : ℝ) : ℂ) / (m : ℂ) *
      (4 * (∫ E : ℝ, ∫ p in Ioi (0 : ℝ),
        (Ioi (p/2)).indicator (fun E => tp12_energyDensity m y x z j E (p-E)) E)) := by
  rw [tp12_physical_energy_slice_integral m y x z j hm hy]
  rw [tp12_energy_wedge_swap _ (tp12_physical_energy_wedge_integrable m y x z j hy)]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

theorem tp12_spin_slice (g : ℝ → ℂ) (E : ℝ) :
    (∫ p in Ioi (0 : ℝ), (Ioi (p/2)).indicator (fun _ => g (p-E)) E) =
      ∫ J in Ioo (-E) E, g J := by
  let f : ℝ → ℂ := (Ioo (-E) E).indicator g
  have h := (measurePreserving_add_right (volume : Measure ℝ) (-E)).integral_comp
    (Homeomorph.addRight (-E)).measurableEmbedding f
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
  change _ = ∫ J : ℝ, f J
  rw [← h]
  apply integral_congr_ae
  filter_upwards [] with p
  by_cases hp : 0 < p
  · rw [Set.indicator_of_mem (show p ∈ Ioi (0 : ℝ) from hp)]
    by_cases hE : p/2 < E
    · rw [Set.indicator_of_mem (show E ∈ Ioi (p/2) from hE)]
      have hj : p + -E ∈ Ioo (-E) E := ⟨by linarith, by linarith⟩
      rw [show f (p + -E) = g (p + -E) from Set.indicator_of_mem hj _]
      rw [sub_eq_add_neg]
    · rw [Set.indicator_of_not_mem (show E ∉ Ioi (p/2) from hE)]
      have hj : p + -E ∉ Ioo (-E) E := by
        intro hj
        exact hE (by have := hj.2; linarith)
      exact (Set.indicator_of_not_mem hj g).symm
  · rw [Set.indicator_of_not_mem (show p ∉ Ioi (0 : ℝ) from hp)]
    have hj : p + -E ∉ Ioo (-E) E := by
      intro hj
      exact hp (by have := hj.1; linarith)
    exact (Set.indicator_of_not_mem hj g).symm

theorem tp12_physical_spin_slice (m y x z j E : ℝ) :
    (∫ p in Ioi (0 : ℝ),
      (Ioi (p/2)).indicator (fun E => tp12_energyDensity m y x z j E (p-E)) E) =
      ∫ J in Ioo (-E) E, tp12_energyDensity m y x z j E J := by
  have h := tp12_spin_slice (fun J => tp12_energyDensity m y x z j E J) E
  rw [← h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro p hp
  by_cases hE : E ∈ Ioi (p/2) <;> simp [hE]

theorem tp12_physical_energy_spin_integral (m y x z j : ℝ)
    (hm : m ≠ 0) (hy : 0 < y) :
    tp12_balancedRowProfile m y x z j =
      ((Real.sqrt y : ℝ) : ℂ) / (m : ℂ) *
      (4 * (∫ E : ℝ, ∫ J in Ioo (-E) E,
        tp12_energyDensity m y x z j E J)) := by
  rw [tp12_physical_energy_wedge_exchange m y x z j hm hy]
  simp_rw [tp12_physical_spin_slice]

theorem tp12_spin_wedge_support (E J : ℝ) :
    J ∈ Ioo (-E) E ↔ E ∈ Ioi |J| := by
  change (-E < J ∧ J < E) ↔ |J| < E
  rw [abs_lt]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

def tp12_wedgeDensity (m y x z j : ℝ) (w : ℝ × ℝ) : ℂ :=
  (Ioo (-w.1) w.1).indicator (tp12_energyDensity m y x z j w.1) w.2

theorem tp12_wedgeDensity_measurable (m y x z j : ℝ) :
    Measurable (tp12_wedgeDensity m y x z j) := by
  have hmk (a b : ℝ) : Complex.mk a b = (a : ℂ) + (b : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have hd : Measurable (fun w : ℝ × ℝ => tp12_energyDensity m y x z j w.1 w.2) := by
    unfold tp12_energyDensity tp12_energyPhase tp12_physicalCosine
    simp only [hmk]
    fun_prop
  have hs : MeasurableSet {w : ℝ × ℝ | -w.1 < w.2 ∧ w.2 < w.1} := by
    exact (measurableSet_lt (f := fun w : ℝ × ℝ => -w.1) (g := fun w => w.2)
      (by fun_prop) (by fun_prop)).inter
      (measurableSet_lt (f := fun w : ℝ × ℝ => w.2) (g := fun w => w.1)
        (by fun_prop) (by fun_prop))
  convert hd.indicator hs using 1

theorem tp12_wedgeDensity_integrable (m y x z j : ℝ) (hy : 0 < y) :
    Integrable (tp12_wedgeDensity m y x z j)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  let F : ℝ × ℝ → ℂ := fun w =>
    (Ioi (w.1/2)).indicator (fun E => tp12_energyDensity m y x z j E (w.1-E)) w.2
  have h : Integrable F (((volume : Measure ℝ).restrict (Ioi 0)).prod (volume : Measure ℝ)) :=
    tp12_physical_energy_wedge_integrable m y x z j hy
  have hs := ((integrable_prod_iff' h.aestronglyMeasurable).mp h)
  have he (E p : ℝ) :
      (Ioi (0 : ℝ)).indicator (fun p => F (p,E)) p =
        tp12_wedgeDensity m y x z j (E,p + -E) := by
    unfold F tp12_wedgeDensity
    by_cases hp : 0 < p <;> by_cases hE : p/2 < E
    · have hj : p + -E ∈ Ioo (-E) E := ⟨by linarith, by linarith⟩
      simp [Set.indicator_of_mem, show p ∈ Ioi (0 : ℝ) from hp,
        show E ∈ Ioi (p/2) from hE, hj, sub_eq_add_neg]
    · have hj : p + -E ∉ Ioo (-E) E := by
        intro hj
        exact hE (by have := hj.2; linarith)
      simp [show p ∈ Ioi (0 : ℝ) from hp, show E ∉ Ioi (p/2) from hE, hj]
    · have hj : p + -E ∉ Ioo (-E) E := by
        intro hj
        exact hp (by have := hj.1; linarith)
      simp [show p ∉ Ioi (0 : ℝ) from hp, hj]
    · have hj : p + -E ∉ Ioo (-E) E := by
        intro hj
        exact hp (by have := hj.1; linarith)
      simp [show p ∉ Ioi (0 : ℝ) from hp, hj]
  apply (integrable_prod_iff (tp12_wedgeDensity_measurable m y x z j).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [hs.1] with E hE
    have hi := (integrable_indicator_iff measurableSet_Ioi).mpr hE
    have hi' : Integrable (fun p : ℝ => tp12_wedgeDensity m y x z j (E,p + -E)) := by
      apply hi.congr
      filter_upwards [] with p
      exact he E p
    exact ((measurePreserving_add_right (volume : Measure ℝ) (-E)).integrable_comp_emb
      (Homeomorph.addRight (-E)).measurableEmbedding).mp hi'
  · apply hs.2.congr
    filter_upwards [] with E
    have ht := (measurePreserving_add_right (volume : Measure ℝ) (-E)).integral_comp
      (Homeomorph.addRight (-E)).measurableEmbedding
      (fun J => ‖tp12_wedgeDensity m y x z j (E,J)‖)
    rw [← ht, ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [] with p
    rw [← he E p]
    by_cases hp : p ∈ Ioi (0 : ℝ) <;> simp [hp]

theorem tp12_physical_spin_outer_integral (m y x z j : ℝ)
    (hm : m ≠ 0) (hy : 0 < y) :
    tp12_balancedRowProfile m y x z j =
      ((Real.sqrt y : ℝ) : ℂ) / (m : ℂ) *
      (4 * (∫ J : ℝ, ∫ E in Ioi |J|,
        tp12_energyDensity m y x z j E J)) := by
  rw [tp12_physical_energy_spin_integral m y x z j hm hy]
  simp_rw [← integral_indicator measurableSet_Ioo]
  change _ * (4 * (∫ E : ℝ, ∫ J : ℝ, tp12_wedgeDensity m y x z j (E,J))) = _
  rw [integral_integral_swap (f := fun E J : ℝ => tp12_wedgeDensity m y x z j (E,J))
    (tp12_wedgeDensity_integrable m y x z j hy)]
  congr 2
  apply integral_congr_ae
  filter_upwards [] with J
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [] with E
  unfold tp12_wedgeDensity
  by_cases h : J ∈ Ioo (-E) E
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((tp12_spin_wedge_support E J).mp h)]
  · rw [Set.indicator_of_not_mem h, Set.indicator_of_not_mem
      (fun h' => h ((tp12_spin_wedge_support E J).mpr h'))]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

def tp12_spinAmplitude (m y z j J : ℝ) : ℂ :=
  ∫ E in Ioi |J|, tp12_energyDensity m y 0 z j E J

def tp12_spinPhase (x J : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (J : ℂ))

theorem tp12_energyPhase_split (y x E J : ℝ) :
    tp12_energyPhase y x E J =
      tp12_spinPhase x J * tp12_energyPhase y 0 E J := by
  unfold tp12_energyPhase tp12_spinPhase
  rw [← Complex.exp_add]
  congr 1
  have hmk (a b : ℝ) : Complex.mk a b = (a : ℂ) + (b : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  simp only [hmk]
  push_cast
  ring

theorem tp12_energyDensity_split (m y x z j E J : ℝ) :
    tp12_energyDensity m y x z j E J =
      tp12_spinPhase x J * tp12_energyDensity m y 0 z j E J := by
  unfold tp12_energyDensity
  rw [tp12_energyPhase_split]
  simp only [Algebra.smul_def]
  ring

theorem tp12_spinAmplitude_integrable (m y z j : ℝ) (hy : 0 < y) :
    Integrable (tp12_spinAmplitude m y z j) := by
  have h := tp12_wedgeDensity_integrable m y 0 z j hy
  have hi := h.integral_prod_right
  apply hi.congr
  filter_upwards [] with J
  unfold tp12_spinAmplitude
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [] with E
  unfold tp12_wedgeDensity
  by_cases hJ : J ∈ Ioo (-E) E
  · rw [Set.indicator_of_mem hJ, Set.indicator_of_mem ((tp12_spin_wedge_support E J).mp hJ)]
  · rw [Set.indicator_of_not_mem hJ, Set.indicator_of_not_mem
      (fun h' => hJ ((tp12_spin_wedge_support E J).mpr h'))]

theorem tp12_physical_inverse_fourier (m y x z j : ℝ)
    (hm : m ≠ 0) (hy : 0 < y) :
    tp12_balancedRowProfile m y x z j =
      ((Real.sqrt y : ℝ) : ℂ) / (m : ℂ) *
      (4 * (∫ J : ℝ, tp12_spinPhase x J * tp12_spinAmplitude m y z j J)) := by
  rw [tp12_physical_spin_outer_integral m y x z j hm hy]
  congr 2
  apply integral_congr_ae
  filter_upwards [] with J
  calc
    (∫ E in Ioi |J|, tp12_energyDensity m y x z j E J) =
        ∫ E in Ioi |J|, tp12_spinPhase x J * tp12_energyDensity m y 0 z j E J := by
          apply integral_congr_ae
          filter_upwards [] with E
          exact tp12_energyDensity_split m y x z j E J
    _ = tp12_spinPhase x J * tp12_spinAmplitude m y z j J := by
      unfold tp12_spinAmplitude
      rw [integral_const_mul]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

def tp12_rowExponent (m y x z j : ℝ) : ℂ :=
  -(2 * (Real.pi : ℂ)) * Complex.mk (z*y) (j*x) /
      ((m : ℂ)^2 * ((y^2+x^2 : ℝ) : ℂ))

theorem tp12_rowExponent_norm (m y x z j : ℝ)
    (hm : m ≠ 0) (hy : 0 < y) :
    ‖tp12_rowExponent m y x z j‖ ≤
      (2 * Real.pi / m^2) * (|z| + |j|) / Real.sqrt (y^2+x^2) := by
  have hd : 0 < y^2+x^2 := by positivity
  have hr : 0 < Real.sqrt (y^2+x^2) := Real.sqrt_pos.2 hd
  have hy' : |y| ≤ Real.sqrt (y^2+x^2) := by
    nlinarith [Real.sq_sqrt hd.le, sq_abs y, abs_nonneg y]
  have hx' : |x| ≤ Real.sqrt (y^2+x^2) := by
    nlinarith [Real.sq_sqrt hd.le, sq_abs x, abs_nonneg x]
  have hmk : Complex.mk (z*y) (j*x) =
      ((z*y : ℝ) : ℂ) + ((j*x : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have hn : ‖Complex.mk (z*y) (j*x)‖ ≤
      (|z|+|j|)*Real.sqrt (y^2+x^2) := by
    rw [hmk]
    calc
      _ ≤ ‖((z*y : ℝ) : ℂ)‖ + ‖((j*x : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |z| * |y| + |j| * |x| := by simp [norm_mul, abs_mul]
      _ ≤ _ := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hy' (abs_nonneg z))
          (mul_le_mul_of_nonneg_left hx' (abs_nonneg j))
  have htwo : ‖(2 : ℂ)‖ = (2 : ℝ) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
    norm_num
  unfold tp12_rowExponent
  simp only [norm_div, norm_mul, norm_neg, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, abs_of_pos hd, htwo, abs_of_pos Real.pi_pos]
  calc
    _ ≤ (2*Real.pi*((|z|+|j|)*Real.sqrt (y^2+x^2))) / (m^2*(y^2+x^2)) := by
      gcongr
    _ = _ := by
      have hs := Real.sq_sqrt hd.le
      field_simp [hm, hd.ne', hr.ne']
      nlinarith [congrArg (fun a : ℝ => 2*Real.pi*(|z|+|j|)*a) hs]

theorem tp12_balancedRow_continuous (m y z j : ℝ)
    (hm : m ≠ 0) (hy : 0 < y) :
    Continuous (fun x : ℝ => tp12_balancedRowProfile m y x z j) := by
  have hmk (a b : ℝ) : Complex.mk a b = (a : ℂ) + (b : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  unfold tp12_balancedRowProfile
  simp only [hmk]
  apply Continuous.mul
  · apply Continuous.mul
    · exact continuous_const
    · apply Continuous.inv₀ (by fun_prop)
      intro x
      exact_mod_cast (Real.sqrt_pos.2 (show 0 < y^2+x^2 by positivity)).ne'
  · apply Continuous.sub
    · apply Complex.continuous_exp.comp
      apply Continuous.div (by fun_prop) (by fun_prop)
      intro x
      apply mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hm))
      exact_mod_cast (show 0 < y^2+x^2 by positivity).ne'
    · exact continuous_const

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

theorem tp12_exp_sub_one_small (w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖Complex.exp w - 1‖ ≤ 2 * ‖w‖ := by
  have h := Complex.norm_exp_sub_one_sub_id_le hw
  calc
    ‖Complex.exp w - 1‖ =
        ‖(Complex.exp w - 1 - w) + w‖ := by congr 1 <;> ring
    _ ≤ ‖Complex.exp w - 1 - w‖ + ‖w‖ := norm_add_le _ _
    _ ≤ ‖w‖ ^ 2 + ‖w‖ := add_le_add_right h _
    _ ≤ 2 * ‖w‖ := by nlinarith [mul_nonneg (norm_nonneg w) (sub_nonneg.mpr hw)]

theorem tp12_balancedRow_tail_bound (m y x z j : ℝ)
    (hm : m ≠ 0) (hy : 0 < y)
    (hx : (2 * Real.pi / m^2) * (|z| + |j|) ≤ |x|) :
    ‖tp12_balancedRowProfile m y x z j‖ ≤
      (Real.sqrt y / |m| * (2 * ((2 * Real.pi / m^2) * (|z| + |j|)))) /
        (y^2+x^2) := by
  let C : ℝ := (2 * Real.pi / m^2) * (|z| + |j|)
  let r : ℝ := Real.sqrt (y^2+x^2)
  have hd : 0 < y^2+x^2 := by positivity
  have hr : 0 < r := Real.sqrt_pos.2 hd
  have hs : r^2 = y^2+x^2 := Real.sq_sqrt hd.le
  have hxr : |x| ≤ r := by
    nlinarith [sq_abs x, abs_nonneg x]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hw : ‖tp12_rowExponent m y x z j‖ ≤ C/r :=
    tp12_rowExponent_norm m y x z j hm hy
  have hw1 : ‖tp12_rowExponent m y x z j‖ ≤ 1 :=
    hw.trans ((div_le_iff₀ hr).2 (by simpa using hx.trans hxr))
  have he := tp12_exp_sub_one_small _ hw1
  have he' : ‖Complex.exp (tp12_rowExponent m y x z j) - 1‖ ≤ 2*(C/r) :=
    he.trans (mul_le_mul_of_nonneg_left hw (by norm_num))
  change ‖((Real.sqrt y : ℝ) : ℂ) / (m : ℂ) *
    ((r : ℝ) : ℂ)⁻¹ * (Complex.exp (tp12_rowExponent m y x z j) - 1)‖ ≤ _
  simp only [norm_mul, norm_div, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg y), abs_of_pos hr]
  calc
    _ ≤ Real.sqrt y / |m| * r⁻¹ * (2*(C/r)) := by
      exact mul_le_mul_of_nonneg_left he' (by positivity)
    _ = _ := by
      change Real.sqrt y / |m| * r⁻¹ * (2*(C/r)) =
        (Real.sqrt y / |m| * (2*C)) / (y^2+x^2)
      rw [← hs]
      ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

theorem tp12_balancedRow_integrable (m y z j : ℝ)
    (hm : m ≠ 0) (hy : 0 < y) :
    Integrable (fun x : ℝ => tp12_balancedRowProfile m y x z j) := by
  let C : ℝ := (2 * Real.pi / m^2) * (|z| + |j|)
  let A : ℝ := Real.sqrt y / |m| * (2*C)
  let B : ℝ := A / min (y^2) 1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hd : 0 < min (y^2) 1 := lt_min (by positivity) zero_lt_one
  have hc := tp12_balancedRow_continuous m y z j hm hy
  have hi : IntegrableOn (fun x : ℝ => tp12_balancedRowProfile m y x z j)
      (Icc (-C) C) := hc.continuousOn.integrableOn_compact isCompact_Icc
  have ht : IntegrableOn (fun x : ℝ => tp12_balancedRowProfile m y x z j)
      (Icc (-C) C)ᶜ := by
    have hb : Integrable (fun x : ℝ => B * (1+x^2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul B
    apply hb.integrableOn.mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_Icc.compl :
      MeasurableSet ((Icc (-C) C)ᶜ))] with x hx
    have hx' : C ≤ |x| := by
      by_contra hn
      have hlt : |x| < C := lt_of_not_ge hn
      exact hx ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2.le⟩
    have htail := tp12_balancedRow_tail_bound m y x z j hm hy hx'
    change ‖tp12_balancedRowProfile m y x z j‖ ≤ B * (1+x^2)⁻¹
    apply htail.trans
    change A / (y^2+x^2) ≤ B * (1+x^2)⁻¹
    have hden : 0 < y^2+x^2 := by positivity
    have hden' : 0 < 1+x^2 := by positivity
    have hle : min (y^2) 1 * (1+x^2) ≤ y^2+x^2 := by
      have h1 := min_le_left (y^2) (1 : ℝ)
      have h2 := mul_le_mul_of_nonneg_right (min_le_right (y^2) (1 : ℝ)) (sq_nonneg x)
      nlinarith
    calc
      _ ≤ A / (min (y^2) 1 * (1+x^2)) :=
        div_le_div_of_nonneg_left hA (mul_pos hd hden') hle
      _ = _ := by
        dsimp [B]
        rw [div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv]
        ring
  have hu := hi.union ht
  simpa only [union_compl_self, integrableOn_univ] using hu

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

def tp12_shiftedSpinDensity (m y z j J t : ℝ) : ℂ :=
  tp12_energyDensity m y 0 z j (|J|+t) J

theorem tp12_spinAmplitude_shifted (m y z j J : ℝ) :
    tp12_spinAmplitude m y z j J =
      MeasureTheory.integral ((volume : Measure ℝ).restrict (Ioi (0 : ℝ)))
        (fun t : ℝ => tp12_shiftedSpinDensity m y z j J t) := by
  unfold tp12_spinAmplitude tp12_shiftedSpinDensity
  simpa only [add_comm] using
    (tp12_translate_Ioi (fun E => tp12_energyDensity m y 0 z j E J) |J|).symm

theorem tp12_shifted_radical_sq (J t : ℝ) :
    (|J|+t)^2-J^2 = t*(2*|J|+t) := by
  nlinarith [sq_abs J]

theorem tp12_shifted_radical_pos (J t : ℝ) (ht : 0 < t) :
    0 < (|J|+t)^2-J^2 := by
  rw [tp12_shifted_radical_sq]
  positivity

theorem tp12_shiftedSpinDensity_continuous (m y z j t : ℝ) (ht : 0 < t) :
    Continuous (fun J : ℝ => tp12_shiftedSpinDensity m y z j J t) := by
  have hmk (a b : ℝ) : Complex.mk a b = (a : ℂ) + (b : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  unfold tp12_shiftedSpinDensity tp12_energyDensity tp12_energyPhase tp12_physicalCosine
  simp only [hmk]
  apply Continuous.smul
  · apply Continuous.div continuous_const (by fun_prop)
    intro J
    exact mul_ne_zero (by norm_num)
      (Real.sqrt_pos.2 (tp12_shifted_radical_pos J t ht)).ne'
  · fun_prop

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

theorem tp12_shifted_radical_lower (J t : ℝ)
    (ht : 0 < t) :
    t ≤ Real.sqrt ((|J| + t)^2 - J^2) := by
  rw [tp12_shifted_radical_sq]
  calc
    t = Real.sqrt (t^2) := by
      rw [Real.sqrt_sq_eq_abs, abs_of_pos ht]
    _ ≤ Real.sqrt (t * (2 * |J| + t)) := by
      apply Real.sqrt_le_sqrt
      nlinarith [mul_nonneg ht.le (abs_nonneg J)]

theorem tp12_shifted_radical_lower_mixed (J t : ℝ)
    (ht : 0 < t) :
    Real.sqrt (2 * |J| * t) ≤
      Real.sqrt ((|J| + t)^2 - J^2) := by
  rw [tp12_shifted_radical_sq]
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg t]

theorem tp12_shifted_ratio_bound (J t : ℝ)
    (ht : 0 < t) :
    (|J| + t) / Real.sqrt ((|J| + t)^2 - J^2)
      ≤ 1 + Real.sqrt (|J| / (2 * t)) := by
  let r := Real.sqrt ((|J| + t)^2 - J^2)
  let s := Real.sqrt (|J| / (2 * t))
  have hr : 0 < r :=
    Real.sqrt_pos.2 (tp12_shifted_radical_pos J t ht)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hrs : r^2 = t * (2 * |J| + t) := by
    dsimp [r]
    rw [Real.sq_sqrt (tp12_shifted_radical_pos J t ht).le,
      tp12_shifted_radical_sq]
  have hss : s^2 = |J| / (2 * t) := by
    dsimp [s]
    exact Real.sq_sqrt (by positivity)
  have hrt : t ≤ r := tp12_shifted_radical_lower J t ht
  have hsq : (r * s)^2 ≥ |J|^2 := by
    rw [mul_pow, hrs, hss]
    have h2t : 0 < 2 * t := by positivity
    have hbase : |J|^2 * (2 * t) ≤
        t * (2 * |J| + t) * |J| := by
      calc
        |J|^2 * (2*t) ≤ |J|^2 * (2*t) + t^2 * |J| :=
          le_add_of_nonneg_right (mul_nonneg (sq_nonneg t) (abs_nonneg J))
        _ = t * (2 * |J| + t) * |J| := by ring
    rw [← mul_div_assoc]
    exact (le_div_iff₀ h2t).2 hbase
  have hjs : |J| ≤ r * s := by
    nlinarith [mul_nonneg hr.le hs, abs_nonneg J]
  change (|J| + t) / r ≤ 1 + s
  apply (div_le_iff₀ hr).2
  nlinarith

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp13_exp_norm_bound (w : ℂ) :
    ‖Complex.exp w‖ ≤ Real.exp ‖w‖ := by
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.mpr ((le_abs_self w.re).trans (Complex.abs_re_le_norm w))

theorem tp13_cos_norm_bound (w : ℂ) :
    ‖Complex.cos w‖ ≤ Real.exp ‖w‖ := by
  have hp := tp13_exp_norm_bound (w * Complex.I)
  have hn := tp13_exp_norm_bound (-w * Complex.I)
  simp only [norm_mul, Complex.norm_I, mul_one, norm_neg] at hp hn
  rw [Complex.cos, norm_div]
  have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [htwo]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  exact (norm_add_le _ _).trans (by linarith)

theorem tp13_cos_sub_one_bound (w : ℂ) :
    ‖Complex.cos w - 1‖ ≤ 2 * ‖w‖^2 * Real.exp ‖w‖ := by
  by_cases hw : ‖w‖ ≤ 1
  · have hp := Complex.norm_exp_sub_one_sub_id_le
        (show ‖w * Complex.I‖ ≤ 1 by simpa [norm_mul] using hw)
    have hn := Complex.norm_exp_sub_one_sub_id_le
        (show ‖-w * Complex.I‖ ≤ 1 by simpa [norm_mul] using hw)
    simp only [norm_mul, Complex.norm_I, mul_one, norm_neg] at hp hn
    have he : Complex.cos w - 1 =
        ((Complex.exp (w * Complex.I) - 1 - w * Complex.I) +
         (Complex.exp (-w * Complex.I) - 1 - (-w * Complex.I))) / 2 := by
      rw [Complex.cos]
      simp only [neg_mul, mul_neg]
      ring
    rw [he, norm_div]
    have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [htwo]
    have hb := norm_add_le (Complex.exp (w * Complex.I) - 1 - w * Complex.I)
      (Complex.exp (-w * Complex.I) - 1 - (-w * Complex.I))
    have hc : 1 ≤ Real.exp ‖w‖ := by
      simpa using Real.exp_le_exp.mpr (norm_nonneg w)
    have hd := mul_le_mul_of_nonneg_left hc (sq_nonneg ‖w‖)
    rw [mul_one] at hd
    have hnonneg : 0 ≤ ‖w‖^2 * Real.exp ‖w‖ := by positivity
    linarith only [hp, hn, hb, hd, hnonneg]
  · have hw' : 1 ≤ ‖w‖ := le_of_lt (lt_of_not_ge hw)
    have hc : 1 ≤ Real.exp ‖w‖ := by
      simpa using Real.exp_le_exp.mpr (norm_nonneg w)
    have hs : 1 ≤ ‖w‖^2 := by nlinarith
    have hd := mul_le_mul_of_nonneg_right hs (Real.exp_nonneg ‖w‖)
    have hb := norm_sub_le (Complex.cos w) (1 : ℂ)
    rw [norm_one] at hb
    linarith [tp13_cos_norm_bound w]

theorem tp13_balanced_cosine_bound (a b : ℂ) :
    ‖Complex.cos a * Complex.cos b - 1‖ ≤
      2 * (‖a‖^2 + ‖b‖^2) * Real.exp (‖a‖ + ‖b‖) := by
  have he : Complex.cos a * Complex.cos b - 1 =
      (Complex.cos a - 1) * Complex.cos b + (Complex.cos b - 1) := by ring
  rw [he]
  calc
    _ ≤ ‖(Complex.cos a - 1) * Complex.cos b‖ + ‖Complex.cos b - 1‖ :=
      norm_add_le _ _
    _ ≤ (2 * ‖a‖^2 * Real.exp ‖a‖) * Real.exp ‖b‖ +
        2 * ‖b‖^2 * Real.exp ‖b‖ := by
      rw [norm_mul]
      exact add_le_add (mul_le_mul (tp13_cos_sub_one_bound a)
        (tp13_cos_norm_bound b) (norm_nonneg _) (by positivity))
        (tp13_cos_sub_one_bound b)
    _ ≤ _ := by
      rw [Real.exp_add]
      have ha : 1 ≤ Real.exp ‖a‖ := by
        simpa using Real.exp_le_exp.mpr (norm_nonneg a)
      have hb := mul_le_mul_of_nonneg_right ha
        (show 0 ≤ 2 * ‖b‖^2 * Real.exp ‖b‖ by positivity)
      linarith only [hb]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

def tp13_frequencySize (m z j : ℝ) : ℝ :=
  ‖tp12_chiralFrequency m (z+j)‖ + ‖tp12_chiralFrequency m (z-j)‖

theorem tp13_physical_cosine_bound (m z j E J : ℝ) (h : |J| < E) :
    ‖tp12_physicalCosine m z j E J‖ ≤
      4 * (tp13_frequencySize m z j)^2 * E *
        Real.exp (tp13_frequencySize m z j * Real.sqrt (2*E)) := by
  let A := ‖tp12_chiralFrequency m (z+j)‖
  let B := ‖tp12_chiralFrequency m (z-j)‖
  let a := tp12_chiralFrequency m (z+j) * (Real.sqrt (E+J) : ℂ)
  let b := tp12_chiralFrequency m (z-j) * (Real.sqrt (E-J) : ℂ)
  have hA : 0 ≤ A := norm_nonneg _
  have hB : 0 ≤ B := norm_nonneg _
  have hE : 0 < E := (abs_nonneg J).trans_lt h
  have hj := abs_lt.mp h
  have hp : 0 ≤ E+J := by linarith
  have hq : 0 ≤ E-J := by linarith
  have ha : ‖a‖ = A * Real.sqrt (E+J) := by
    simp [a, A, norm_mul, Complex.norm_real, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hb : ‖b‖ = B * Real.sqrt (E-J) := by
    simp [b, B, norm_mul, Complex.norm_real, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hap : Real.sqrt (E+J) ≤ Real.sqrt (2*E) :=
    Real.sqrt_le_sqrt (by linarith)
  have hbp : Real.sqrt (E-J) ≤ Real.sqrt (2*E) :=
    Real.sqrt_le_sqrt (by linarith)
  have hs : ‖a‖ + ‖b‖ ≤ (A+B)*Real.sqrt (2*E) := by
    rw [ha, hb, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hap hA)
      (mul_le_mul_of_nonneg_left hbp hB)
  have hsq : ‖a‖^2 + ‖b‖^2 ≤ 2*(A+B)^2*E := by
    rw [ha, hb, mul_pow, mul_pow, Real.sq_sqrt hp, Real.sq_sqrt hq]
    have h1 := mul_le_mul_of_nonneg_left (show E+J ≤ 2*E by linarith) (sq_nonneg A)
    have h2 := mul_le_mul_of_nonneg_left (show E-J ≤ 2*E by linarith) (sq_nonneg B)
    have h3 : 0 ≤ A*B*E := by positivity
    nlinarith only [h1,h2,h3]
  change ‖Complex.cos a * Complex.cos b - 1‖ ≤
    4*(A+B)^2*E*Real.exp ((A+B)*Real.sqrt (2*E))
  calc
    _ ≤ 2*(‖a‖^2+‖b‖^2)*Real.exp (‖a‖+‖b‖) :=
      tp13_balanced_cosine_bound a b
    _ ≤ (2*(2*(A+B)^2*E))*Real.exp ((A+B)*Real.sqrt (2*E)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num))
        (Real.exp_le_exp.mpr hs) (Real.exp_nonneg _) (by positivity)
    _ = _ := by ring

theorem tp13_energyPhase_norm (y x E J : ℝ) :
    ‖tp12_energyPhase y x E J‖ = Real.exp (-(2*Real.pi)*y*E) := by
  unfold tp12_energyPhase
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re] <;> ring

theorem tp13_shifted_density_bound (m y z j J t : ℝ) (ht : 0 < t) :
    ‖tp12_shiftedSpinDensity m y z j J t‖ ≤
      2*(tp13_frequencySize m z j)^2 *
      (1 + Real.sqrt (|J|/(2*t))) *
      Real.exp (-(2*Real.pi)*y*(|J|+t) +
        tp13_frequencySize m z j * Real.sqrt (2*(|J|+t))) := by
  let E := |J|+t
  let C := tp13_frequencySize m z j
  let r := Real.sqrt (E^2-J^2)
  have hr : 0 < r := Real.sqrt_pos.2 (tp12_shifted_radical_pos J t ht)
  have hE : |J| < E := by dsimp [E]; linarith
  have hc := tp13_physical_cosine_bound m z j E J hE
  have hratio := tp12_shifted_ratio_bound J t ht
  change E/r ≤ 1+Real.sqrt (|J|/(2*t)) at hratio
  change ‖(1/(2*r)) • (tp12_energyPhase y 0 E J *
    tp12_physicalCosine m z j E J)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1/(2*r)),
    norm_mul, tp13_energyPhase_norm]
  calc
    _ ≤ (1/(2*r)) * (Real.exp (-(2*Real.pi)*y*E) *
      (4*C^2*E*Real.exp (C*Real.sqrt (2*E)))) := by
        gcongr
    _ = (2*C^2*(E/r))*Real.exp (-(2*Real.pi)*y*E+C*Real.sqrt (2*E)) := by
      rw [Real.exp_add]
      ring
    _ ≤ _ := by
      change _ ≤ 2*C^2*(1+Real.sqrt (|J|/(2*t))) *
        Real.exp (-(2*Real.pi)*y*E+C*Real.sqrt (2*E))
      gcongr

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

theorem tp13_thermal_absorption (C k E : ℝ) (hk : 0 < k) (hE : 0 ≤ E) :
    -2*k*E + C*Real.sqrt (2*E) ≤ -k*E + C^2/(2*k) := by
  have hs := Real.sq_sqrt (show 0 ≤ 2*E by positivity)
  have h := sq_nonneg (k*Real.sqrt (2*E)-C)
  have hb : -k*E + C*Real.sqrt (2*E) ≤ C^2/(2*k) := by
    apply (le_div_iff₀ (show 0 < 2*k by positivity)).2
    calc
      (-k*E + C*Real.sqrt (2*E)) * (2*k) =
          C^2 - (k*Real.sqrt (2*E)-C)^2 := by
        ring_nf
        rw [show Real.sqrt (E * 2)^2 = E * 2 by
          exact Real.sq_sqrt (by positivity)]
        ring
      _ ≤ C^2 := sub_le_self _ h
  linarith

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

def tp13_spinMajorant (m y z j R t : ℝ) : ℝ :=
  2*(tp13_frequencySize m z j)^2 *
    Real.exp ((tp13_frequencySize m z j)^2/(2*(Real.pi*y))) *
    (1 + Real.sqrt (R/(2*t))) * Real.exp (-(Real.pi*y)*t)

theorem tp13_spinMajorant_bound (m y z j R J t : ℝ)
    (hy : 0 < y) (ht : 0 < t) (hJ : |J| ≤ R) :
    ‖tp12_shiftedSpinDensity m y z j J t‖ ≤ tp13_spinMajorant m y z j R t := by
  let C := tp13_frequencySize m z j
  let k := Real.pi*y
  have hk : 0 < k := mul_pos Real.pi_pos hy
  have hE : 0 ≤ |J|+t := by positivity
  have ha := tp13_thermal_absorption C k (|J|+t) hk hE
  have hb : -k*(|J|+t)+C^2/(2*k) ≤ -k*t+C^2/(2*k) := by
    nlinarith [mul_nonneg hk.le (abs_nonneg J)]
  have he : -(2*Real.pi)*y*(|J|+t)+C*Real.sqrt (2*(|J|+t)) ≤
      -k*t+C^2/(2*k) := by
    calc
      _ = -2*k*(|J|+t)+C*Real.sqrt (2*(|J|+t)) := by dsimp [k]; ring
      _ ≤ _ := ha.trans hb
  have hr : Real.sqrt (|J|/(2*t)) ≤ Real.sqrt (R/(2*t)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hJ (by positivity))
  calc
    _ ≤ 2*C^2*(1+Real.sqrt (|J|/(2*t))) *
      Real.exp (-(2*Real.pi)*y*(|J|+t)+C*Real.sqrt (2*(|J|+t))) :=
        tp13_shifted_density_bound m y z j J t ht
    _ ≤ 2*C^2*(1+Real.sqrt (R/(2*t))) *
      Real.exp (-k*t+C^2/(2*k)) := by
        gcongr
    _ = _ := by
      unfold tp13_spinMajorant
      rw [Real.exp_add]
      change 2*C^2*(1+Real.sqrt (R/(2*t))) *
        (Real.exp (-k*t)*Real.exp (C^2/(2*k))) =
        2*C^2*Real.exp (C^2/(2*k))*(1+Real.sqrt (R/(2*t)))*Real.exp (-k*t)
      ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

theorem tp13_majorant_integrable (m y z j R : ℝ)
    (hy : 0 < y) (hR : 0 ≤ R) :
    IntegrableOn (tp13_spinMajorant m y z j R) (Ioi 0) := by
  let k := Real.pi*y
  let C := tp13_frequencySize m z j
  have hk : 0 < k := mul_pos Real.pi_pos hy
  have h0 : IntegrableOn (fun t : ℝ => Real.exp (-k*t)) (Ioi 0) := by
    exact integrableOn_exp_mul_Ioi (by linarith : -k < 0) 0
  have hg : Integrable (fun u : ℝ => Real.exp (-k*u^2)) :=
    integrable_exp_neg_mul_sq hk
  have h1 : IntegrableOn (fun t : ℝ => (1 / Real.sqrt t) * Real.exp (-k*t)) (Ioi 0) := by
    apply (integrableOn_Ioi_comp_rpow_iff _ (p := (2 : ℝ)) (by norm_num)).mp
    have hg' : IntegrableOn (fun u : ℝ => 2 * Real.exp (-k*u^2)) (Ioi 0) :=
      hg.integrableOn.const_mul 2
    apply hg'.congr
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with u hu
    have hu' : 0 < u := hu
    rw [Real.rpow_two, Real.sqrt_sq_eq_abs, abs_of_pos hu',
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      show (2 : ℝ)-1 = 1 by norm_num, Real.rpow_one]
    simp only [smul_eq_mul]
    field_simp [hu'.ne']
    ring
  have h2 : IntegrableOn (fun t : ℝ => Real.sqrt (R/(2*t))*Real.exp (-k*t)) (Ioi 0) := by
    apply (h1.const_mul (Real.sqrt (R/2))).congr
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with t ht
    change Real.sqrt (R/2)*(1/Real.sqrt t*Real.exp (-k*t)) = _
    rw [show R/(2*t) = (R/2)/t by ring,
      Real.sqrt_div (by positivity : 0 ≤ R/2)]
    ring
  have h3 := (h0.add h2).const_mul (2*C^2*Real.exp (C^2/(2*k)))
  apply h3.congr
  filter_upwards [] with t
  unfold tp13_spinMajorant
  change 2*C^2*Real.exp (C^2/(2*k)) *
    (Real.exp (-k*t)+Real.sqrt (R/(2*t))*Real.exp (-k*t)) =
    2*C^2*Real.exp (C^2/(2*k))*(1+Real.sqrt (R/(2*t)))*Real.exp (-k*t)
  ring

theorem tp13_spinAmplitude_continuous (m y z j : ℝ) (hy : 0 < y) :
    Continuous (tp12_spinAmplitude m y z j) := by
  rw [continuous_iff_continuousAt]
  intro J
  let R := |J|+1
  let μ := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hpos : ∀ᵐ t ∂μ, 0 < t := ae_restrict_mem measurableSet_Ioi
  have hmeas : ∀ J' : ℝ, AEStronglyMeasurable
      (fun t => tp12_shiftedSpinDensity m y z j J' t) μ := by
    intro J'
    apply Measurable.aestronglyMeasurable
    have hmk (a b : ℝ) : Complex.mk a b = (a : ℂ) + (b : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    unfold tp12_shiftedSpinDensity tp12_energyDensity tp12_energyPhase tp12_physicalCosine
    simp only [hmk]
    fun_prop
  have hnear : ∀ᶠ J' in nhds J, |J'| ≤ R := by
    have h := (continuous_abs.continuousAt (x := J)).eventually
      (gt_mem_nhds (show |J| < R by dsimp [R]; linarith))
    exact h.mono fun x hx => le_of_lt hx
  have hbound : ∀ᶠ J' in nhds J, ∀ᵐ t ∂μ,
      ‖tp12_shiftedSpinDensity m y z j J' t‖ ≤ tp13_spinMajorant m y z j R t := by
    filter_upwards [hnear] with J' hJ'
    filter_upwards [hpos] with t ht
    exact tp13_spinMajorant_bound m y z j R J' t hy ht hJ'
  have hlim : ∀ᵐ t ∂μ, Filter.Tendsto
      (fun J' => tp12_shiftedSpinDensity m y z j J' t) (nhds J)
      (nhds (tp12_shiftedSpinDensity m y z j J t)) := by
    filter_upwards [hpos] with t ht
    exact (tp12_shiftedSpinDensity_continuous m y z j t ht).continuousAt
  have hh := tendsto_integral_filter_of_dominated_convergence
    (tp13_spinMajorant m y z j R) (Filter.Eventually.of_forall hmeas)
    hbound (tp13_majorant_integrable m y z j R hy hR) hlim
  change Filter.Tendsto (tp12_spinAmplitude m y z j) (nhds J)
    (nhds (tp12_spinAmplitude m y z j J))
  have he : tp12_spinAmplitude m y z j = fun J' =>
      ∫ t, tp12_shiftedSpinDensity m y z j J' t ∂μ := by
    funext J'
    exact tp12_spinAmplitude_shifted m y z j J'
  rw [he]
  exact hh

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open scoped FourierTransform

theorem tp13_inverse_fourier_real (f : ℝ → ℂ) (x : ℝ) :
    𝓕⁻ f x = ∫ J : ℝ, tp12_spinPhase x J * f J := by
  rw [Real.fourierIntegralInv_eq_fourierIntegral_neg,
    Real.fourierIntegral_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards [] with J
  simp only [smul_eq_mul]
  unfold tp12_spinPhase
  congr 1
  push_cast
  ring

theorem tp13_row_inverse_transform (m y z j : ℝ)
    (hm : m ≠ 0) (hy : 0 < y) :
    (fun x : ℝ => tp12_balancedRowProfile m y x z j) =
      fun x => (((Real.sqrt y : ℝ) : ℂ) / (m : ℂ) * 4) *
        (𝓕⁻ (tp12_spinAmplitude m y z j)) x := by
  funext x
  rw [tp13_inverse_fourier_real, tp12_physical_inverse_fourier m y x z j hm hy]
  ring

set_option maxHeartbeats 2000000 in
theorem tp13_physical_forward_fourier (m y z j J : ℝ)
    (hm : m ≠ 0) (hy : 0 < y) :
    (𝓕 (fun x : ℝ => tp12_balancedRowProfile m y x z j)) J =
      (((Real.sqrt y : ℝ) : ℂ) / (m : ℂ) * 4) *
        tp12_spinAmplitude m y z j J := by
  let c : ℂ := ((Real.sqrt y : ℝ) : ℂ) / (m : ℂ) * 4
  let f := tp12_spinAmplitude m y z j
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (div_ne_zero (by exact_mod_cast (Real.sqrt_pos.2 hy).ne')
      (by exact_mod_cast hm)) (by norm_num)
  have he : (fun x : ℝ => tp12_balancedRowProfile m y x z j) =
      fun x => c * (𝓕⁻ f) x := tp13_row_inverse_transform m y z j hm hy
  have hi : Integrable (𝓕⁻ f) := by
    have h := (tp12_balancedRow_integrable m y z j hm hy).const_mul c⁻¹
    apply h.congr
    filter_upwards [] with x
    change c⁻¹ * tp12_balancedRowProfile m y x z j = _
    rw [show tp12_balancedRowProfile m y x z j = c * (𝓕⁻ f) x from congrFun he x,
      ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  have hfwd : Integrable (𝓕 f) := by
    have hn := hi.comp_neg
    apply hn.congr
    filter_upwards [] with x
    change (𝓕⁻ f) (-x) = (𝓕 f) x
    rw [Real.fourierIntegralInv_eq_fourierIntegral_neg, neg_neg]
  have hinv : (𝓕 (𝓕⁻ f)) J = f J :=
    (tp12_spinAmplitude_integrable m y z j hy).fourier_inversion_inv hfwd
      (tp13_spinAmplitude_continuous m y z j hy).continuousAt
  change _ = c * f J
  rw [he, Real.fourierIntegral_real_eq_integral_exp_smul]
  calc
    _ = ∫ x : ℝ, c * (Complex.exp (↑(-2 * Real.pi * x * J) * Complex.I) • (𝓕⁻ f) x) := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [smul_eq_mul]
      ring
    _ = c * (𝓕 (𝓕⁻ f)) J := by
      rw [integral_const_mul, Real.fourierIntegral_real_eq_integral_exp_smul]
    _ = _ := by rw [hinv]

theorem tp13_physical_integer_spin (m y z j : ℝ) (J : ℤ)
    (hm : m ≠ 0) (hy : 0 < y) :
    (∫ x : ℝ, tp12_spinPhase (-x) (J : ℝ) *
      tp12_balancedRowProfile m y x z j) =
      (((Real.sqrt y : ℝ) : ℂ) / (m : ℂ) * 4) *
        (∫ E in Ioi |(J : ℝ)|, tp12_energyDensity m y 0 z j E (J : ℝ)) := by
  change (∫ x : ℝ, tp12_spinPhase (-x) (J : ℝ) *
    tp12_balancedRowProfile m y x z j) =
    (((Real.sqrt y : ℝ) : ℂ) / (m : ℂ) * 4) *
      tp12_spinAmplitude m y z j (J : ℝ)
  rw [← tp13_physical_forward_fourier m y z j (J : ℝ) hm hy]
  rw [Real.fourierIntegral_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [smul_eq_mul]
  unfold tp12_spinPhase
  congr 1
  push_cast
  ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

def tp13_rowRelativeKernel (m z j E J : ℝ) : ℂ :=
  (2 / (m : ℂ)) * tp12_physicalCosine m z j E J

def tp13_rowSpectralDensity (m z j J E : ℝ) : ℂ :=
  (Ioi |J|).indicator
    (fun E => tp13_rowRelativeKernel m z j E J /
      (Real.sqrt (E^2-J^2) : ℂ)) E

theorem tp13_rowSpectralDensity_off_support (m z j J E : ℝ)
    (h : E ≤ |J|) :
    tp13_rowSpectralDensity m z j J E = 0 := by
  unfold tp13_rowSpectralDensity
  exact Set.indicator_of_not_mem (fun he => (not_lt_of_ge h) he) _

theorem tp13_row_thermal_density (m y z j E J : ℝ) (h : |J| < E) :
    (((Real.sqrt y : ℝ) : ℂ) / (m : ℂ) * 4) *
      tp12_energyDensity m y 0 z j E J =
    (Real.sqrt y : ℂ) * Complex.exp (-(2 * (Real.pi : ℂ)) * (y : ℂ) * (E : ℂ)) *
      tp13_rowSpectralDensity m z j J E := by
  have hp : tp12_energyPhase y 0 E J =
      Complex.exp (-(2 * (Real.pi : ℂ)) * (y : ℂ) * (E : ℂ)) := by
    unfold tp12_energyPhase
    congr 1
    have he : Complex.mk (y*E) (-0*J) = ((y*E : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [he]
    push_cast
    ring
  unfold tp13_rowSpectralDensity
  rw [Set.indicator_of_mem (show E ∈ Ioi |J| from h)]
  unfold tp13_rowRelativeKernel tp12_energyDensity
  rw [hp]
  simp only [Algebra.smul_def]
  push_cast
  ring_nf <;> ac_rfl

theorem tp13_row_D9 (m y z j : ℝ) (J : ℤ)
    (hm : m ≠ 0) (hy : 0 < y) :
    (∫ x : ℝ, tp12_spinPhase (-x) (J : ℝ) *
      tp12_balancedRowProfile m y x z j) =
    (Real.sqrt y : ℂ) * ∫ E : ℝ,
      Complex.exp (-(2 * (Real.pi : ℂ)) * (y : ℂ) * (E : ℂ)) *
        tp13_rowSpectralDensity m z j (J : ℝ) E := by
  rw [tp13_physical_integer_spin m y z j J hm hy, ← integral_const_mul,
    ← integral_const_mul, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [] with E
  by_cases h : |(J : ℝ)| < E
  · rw [Set.indicator_of_mem (show E ∈ Ioi |(J : ℝ)| from h)]
    simpa only [mul_assoc] using tp13_row_thermal_density m y z j E (J : ℝ) h
  · rw [Set.indicator_of_not_mem (show E ∉ Ioi |(J : ℝ)| from h),
      tp13_rowSpectralDensity_off_support m z j (J : ℝ) E (le_of_not_gt h), mul_zero]
    simp

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

theorem tp13_spinPhase_add (a b J : ℝ) :
    tp12_spinPhase (a+b) J = tp12_spinPhase a J * tp12_spinPhase b J := by
  unfold tp12_spinPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem tp13_shifted_row_fourier (m y z j a : ℝ) (J : ℤ)
    (hm : m ≠ 0) (hy : 0 < y) :
    (∫ x : ℝ, tp12_spinPhase (-x) (J : ℝ) *
      tp12_balancedRowProfile m y (x+a) z j) =
    tp12_spinPhase a (J : ℝ) *
      ((Real.sqrt y : ℂ) * ∫ E : ℝ,
        Complex.exp (-(2 * (Real.pi : ℂ)) * (y : ℂ) * (E : ℂ)) *
          tp13_rowSpectralDensity m z j (J : ℝ) E) := by
  rw [← tp13_row_D9 m y z j J hm hy, ← integral_const_mul]
  let g : ℝ → ℂ := fun x => tp12_spinPhase a (J : ℝ) *
    (tp12_spinPhase (-x) (J : ℝ) * tp12_balancedRowProfile m y x z j)
  have ht := (measurePreserving_add_right (volume : Measure ℝ) a).integral_comp
    (Homeomorph.addRight a).measurableEmbedding g
  change _ = ∫ x, g x
  rw [← ht]
  apply integral_congr_ae
  filter_upwards [] with x
  change tp12_spinPhase (-x) (J : ℝ) * tp12_balancedRowProfile m y (x+a) z j =
    tp12_spinPhase a (J : ℝ) *
      (tp12_spinPhase (-(x+a)) (J : ℝ) * tp12_balancedRowProfile m y (x+a) z j)
  rw [← mul_assoc, ← tp13_spinPhase_add,
    show a + -(x+a) = -x by ring]

theorem tp13_shifted_row_fourier_weighted (m y z j a : ℝ) (J : ℤ) (w : ℂ)
    (hm : m ≠ 0) (hy : 0 < y) :
    (∫ x : ℝ, tp12_spinPhase (-x) (J : ℝ) *
      (w * tp12_balancedRowProfile m y (x+a) z j)) =
    (w * tp12_spinPhase a (J : ℝ)) *
      ((Real.sqrt y : ℂ) * ∫ E : ℝ,
        Complex.exp (-(2 * (Real.pi : ℂ)) * (y : ℂ) * (E : ℂ)) *
          tp13_rowSpectralDensity m z j (J : ℝ) E) := by
  calc
    _ = ∫ x : ℝ, w * (tp12_spinPhase (-x) (J : ℝ) *
        tp12_balancedRowProfile m y (x+a) z j) := by
      apply integral_congr_ae
      filter_upwards [] with x
      ring
    _ = _ := by
      rw [integral_const_mul, tp13_shifted_row_fourier m y z j a J hm hy, mul_assoc]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

theorem tp13_spinPhase_integer_shift (x : ℝ) (n J : ℤ) :
    tp12_spinPhase (x + (n : ℝ)) (J : ℝ) =
      tp12_spinPhase x (J : ℝ) := by
  rw [tp13_spinPhase_add]
  have h : tp12_spinPhase (n : ℝ) (J : ℝ) = 1 := by
    unfold tp12_spinPhase
    have he : 2 * (Real.pi : ℂ) * Complex.I * (↑(n : ℝ) : ℂ) *
        (↑(J : ℝ) : ℂ) = (↑(n * J) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [he]
    exact Complex.exp_int_mul_two_pi_mul_I (n * J)
  rw [h, mul_one]

theorem tp13_unfold_cell (B : ℝ → ℂ) (n J : ℤ) :
    (∫ x in Ico (0 : ℝ) 1, tp12_spinPhase (-x) (J : ℝ) * B (x + n)) =
    ∫ x in Ico (n : ℝ) ((n : ℝ)+1), tp12_spinPhase (-x) (J : ℝ) * B x := by
  let g : ℝ → ℂ := fun x => tp12_spinPhase (-x) (J : ℝ) * B x
  have ht := (measurePreserving_add_right (volume : Measure ℝ) (n : ℝ)).integral_comp
    (Homeomorph.addRight (n : ℝ)).measurableEmbedding
    ((Ico (n : ℝ) ((n : ℝ)+1)).indicator g)
  rw [← integral_indicator measurableSet_Ico, ← integral_indicator measurableSet_Ico, ← ht]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : x ∈ Ico (0 : ℝ) 1
  · have hn : x + (n : ℝ) ∈ Ico (n : ℝ) ((n : ℝ)+1) := by
      constructor <;> have := hx.1 <;> have := hx.2 <;> linarith
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hn]
    change tp12_spinPhase (-x) (J : ℝ) * B (x+n) =
      tp12_spinPhase (-(x+n)) (J : ℝ) * B (x+n)
    rw [show -(x+(n : ℝ)) = -x + ((-n : ℤ) : ℝ) by push_cast; ring,
      tp13_spinPhase_integer_shift]
  · have hn : x + (n : ℝ) ∉ Ico (n : ℝ) ((n : ℝ)+1) := by
      intro h
      apply hx
      constructor <;> have := h.1 <;> have := h.2 <;> linarith
    rw [Set.indicator_of_not_mem hx, Set.indicator_of_not_mem hn]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open scoped BigOperators

-- Finite residue assembly, retaining the signed input spin.
def tp13_residueWeight (m a d j J : ℤ) : ℂ :=
  tp12_spinPhase ((a : ℝ)/(m : ℝ)) (j : ℝ) *
    tp12_spinPhase ((d : ℝ)/(m : ℝ)) (J : ℝ)

def tp13_residueSum (m j J : ℤ) (R : Finset (ℤ × ℤ)) : ℂ :=
  ∑ p ∈ R, tp13_residueWeight m p.1 p.2 j J

theorem tp13_residueWeight_exp (m a d j J : ℤ) :
    tp13_residueWeight m a d j J =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((↑a * ↑j + ↑d * ↑J : ℂ) / ↑m)) := by
  unfold tp13_residueWeight tp12_spinPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem tp13_residue_fourier_assembly (m j J : ℤ) (y z : ℝ)
    (R : Finset (ℤ × ℤ)) (hm : (m : ℝ) ≠ 0) (hy : 0 < y) :
    (∑ p ∈ R, ∫ x : ℝ, tp12_spinPhase (-x) (J : ℝ) *
      (tp12_spinPhase ((p.1 : ℝ)/(m : ℝ)) (j : ℝ) *
        tp12_balancedRowProfile (m : ℝ) y (x+(p.2 : ℝ)/(m : ℝ)) z (j : ℝ))) =
    tp13_residueSum m j J R *
      ((Real.sqrt y : ℂ) * ∫ E : ℝ,
        Complex.exp (-(2 * (Real.pi : ℂ)) * (y : ℂ) * (E : ℂ)) *
          tp13_rowSpectralDensity (m : ℝ) z (j : ℝ) (J : ℝ) E) := by
  unfold tp13_residueSum
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [tp13_shifted_row_fourier_weighted (m : ℝ) y z (j : ℝ)
    ((p.2 : ℝ)/(m : ℝ)) J
    (tp12_spinPhase ((p.1 : ℝ)/(m : ℝ)) (j : ℝ)) hm hy]
  rfl

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open scoped BigOperators

theorem tp13_spinPhase_norm (x J : ℝ) :
    ‖tp12_spinPhase x J‖ = 1 := by
  unfold tp12_spinPhase
  rw [Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

theorem tp13_residueSum_bound (m j J : ℤ) (R : Finset (ℤ × ℤ)) :
    ‖tp13_residueSum m j J R‖ ≤ (R.card : ℝ) := by
  unfold tp13_residueSum
  calc
    _ ≤ ∑ p ∈ R, ‖tp13_residueWeight m p.1 p.2 j J‖ := norm_sum_le _ _
    _ = _ := by simp [tp13_residueWeight, norm_mul, tp13_spinPhase_norm]

theorem tp13_frequency_scale (m w : ℝ) (hm : 0 < m) :
    ‖tp12_chiralFrequency m w‖ = ‖tp12_chiralFrequency 1 w‖ / m := by
  have he : tp12_chiralFrequency m w = tp12_chiralFrequency 1 w / (m : ℂ) := by
    unfold tp12_chiralFrequency
    push_cast
    ring
  rw [he, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm]

theorem tp13_frequencySize_scale (m z j : ℝ) (hm : 0 < m) :
    tp13_frequencySize m z j = tp13_frequencySize 1 z j / m := by
  unfold tp13_frequencySize
  rw [tp13_frequency_scale m (z+j) hm, tp13_frequency_scale m (z-j) hm, add_div]

theorem tp13_rowKernel_cubic_bound (m z j E J : ℝ) (hm : 1 ≤ m)
    (h : |J| < E) :
    ‖tp13_rowRelativeKernel m z j E J‖ ≤
      (8 * (tp13_frequencySize 1 z j)^2 * E *
        Real.exp (tp13_frequencySize 1 z j * Real.sqrt (2*E))) / m^3 := by
  have hm0 : 0 < m := by linarith
  have hC : 0 ≤ tp13_frequencySize 1 z j := by
    unfold tp13_frequencySize
    positivity
  have hE : 0 ≤ E := (abs_nonneg J).trans (le_of_lt h)
  have hCdiv : tp13_frequencySize 1 z j / m ≤ tp13_frequencySize 1 z j := by
    apply (div_le_iff₀ hm0).2
    nlinarith
  have hb := tp13_physical_cosine_bound m z j E J h
  rw [tp13_frequencySize_scale m z j hm0] at hb
  unfold tp13_rowRelativeKernel
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm0]
  have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [htwo]
  calc
    _ ≤ (2/m) * (4*(tp13_frequencySize 1 z j/m)^2*E*
        Real.exp (tp13_frequencySize 1 z j/m*Real.sqrt (2*E))) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ (2/m) * (4*(tp13_frequencySize 1 z j/m)^2*E*
        Real.exp (tp13_frequencySize 1 z j*Real.sqrt (2*E))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCdiv (Real.sqrt_nonneg _))
    _ = _ := by ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open scoped BigOperators

-- Canonical residues using the integer Bezout coefficient.
def tp13_modularResidues (m : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.range m).filter (fun d => Nat.Coprime d m)).image
    (fun d => (Nat.gcdA d m % (m : ℤ), (d : ℤ)))

theorem tp13_modularResidues_card (m : ℕ) :
    (tp13_modularResidues m).card ≤ m := by
  unfold tp13_modularResidues
  calc
    _ ≤ ((Finset.range m).filter (fun d => Nat.Coprime d m)).card :=
      Finset.card_image_le
    _ ≤ (Finset.range m).card := Finset.card_filter_le _ _
    _ = m := Finset.card_range m

theorem tp13_modularResidueSum_bound (m : ℕ) (j J : ℤ) :
    ‖tp13_residueSum (m : ℤ) j J (tp13_modularResidues m)‖ ≤ (m : ℝ) := by
  exact (tp13_residueSum_bound _ _ _ _).trans
    (by exact_mod_cast tp13_modularResidues_card m)

theorem tp13_weightedKernel_quadratic_bound (m : ℕ) (j J : ℤ) (z E : ℝ)
    (hm : 1 ≤ m) (h : |(J : ℝ)| < E) :
    ‖tp13_residueSum (m : ℤ) j J (tp13_modularResidues m) *
      tp13_rowRelativeKernel (m : ℝ) z (j : ℝ) E (J : ℝ)‖ ≤
      (8 * (tp13_frequencySize 1 z (j : ℝ))^2 * E *
        Real.exp (tp13_frequencySize 1 z (j : ℝ) * Real.sqrt (2*E))) / (m : ℝ)^2 := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  rw [norm_mul]
  calc
    _ ≤ (m : ℝ) * ((8 * (tp13_frequencySize 1 z (j : ℝ))^2 * E *
        Real.exp (tp13_frequencySize 1 z (j : ℝ) * Real.sqrt (2*E))) / (m : ℝ)^3) :=
      mul_le_mul (tp13_modularResidueSum_bound m j J)
        (tp13_rowKernel_cubic_bound (m : ℝ) z (j : ℝ) E (J : ℝ) hm1 h)
        (norm_nonneg _) (by positivity)
    _ = _ := by field_simp [hm0] <;> ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open scoped BigOperators

def tp13_weightedKernel (n : ℕ) (j J : ℤ) (z E : ℝ) : ℂ :=
  tp13_residueSum ((n+1 : ℕ) : ℤ) j J (tp13_modularResidues (n+1)) *
    tp13_rowRelativeKernel ((n+1 : ℕ) : ℝ) z (j : ℝ) E (J : ℝ)

theorem tp13_inverseSquare_summable :
    Summable (fun n : ℕ => 1 / ((n : ℝ)+1)^2) := by
  have h := (Real.summable_one_div_nat_add_rpow 1 (2 : ℝ)).2 (by norm_num)
  apply h.congr
  intro n
  rw [abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)+1), Real.rpow_two]

theorem tp13_weightedKernel_norm_summable (j J : ℤ) (z E : ℝ)
    (h : |(J : ℝ)| < E) :
    Summable (fun n : ℕ => ‖tp13_weightedKernel n j J z E‖) := by
  let C := 8 * (tp13_frequencySize 1 z (j : ℝ))^2 * E *
        Real.exp (tp13_frequencySize 1 z (j : ℝ) * Real.sqrt (2*E))
  have hs := tp13_inverseSquare_summable.mul_left C
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _ hs
  intro n
  have hb := tp13_weightedKernel_quadratic_bound (n+1) j J z E (by omega) h
  unfold tp13_weightedKernel
  simpa only [Nat.cast_add, Nat.cast_one, C, mul_one_div] using hb

theorem tp13_weightedKernel_summable (j J : ℤ) (z E : ℝ)
    (h : |(J : ℝ)| < E) :
    Summable (fun n : ℕ => tp13_weightedKernel n j J z E) :=
  Summable.of_norm_bounded _ (tp13_weightedKernel_norm_summable j J z E h)
    (fun n => le_rfl)

def tp13_fullSpectralDensity (j J : ℤ) (z E : ℝ) : ℂ :=
  (Ioi |(J : ℝ)|).indicator
    (fun E => (∑' n : ℕ, tp13_weightedKernel n j J z E) /
      (Real.sqrt (E^2-(J : ℝ)^2) : ℂ)) E

theorem tp13_fullSpectralDensity_off_support (j J : ℤ) (z E : ℝ)
    (h : E ≤ |(J : ℝ)|) :
    tp13_fullSpectralDensity j J z E = 0 := by
  unfold tp13_fullSpectralDensity
  exact Set.indicator_of_not_mem (fun he => (not_lt_of_ge h) he) _

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open scoped BigOperators

def tp13_thermalWeightedShift (n : ℕ) (j J : ℤ) (y z t : ℝ) : ℂ :=
  Complex.exp (-(2 * (Real.pi : ℂ)) * (y : ℂ) * ((|(J : ℝ)|+t : ℝ) : ℂ)) *
    (tp13_weightedKernel n j J z (|(J : ℝ)|+t) /
      (Real.sqrt ((|(J : ℝ)|+t)^2-(J : ℝ)^2) : ℂ))

theorem tp13_thermalWeightedShift_bound (n : ℕ) (j J : ℤ) (y z t : ℝ)
    (hy : 0 < y) (ht : 0 < t) :
    ‖tp13_thermalWeightedShift n j J y z t‖ ≤
      4 * tp13_spinMajorant 1 y z (j : ℝ) |(J : ℝ)| t / ((n : ℝ)+1)^2 := by
  let E := |(J : ℝ)|+t
  let C := tp13_frequencySize 1 z (j : ℝ)
  let k := Real.pi*y
  let r := Real.sqrt (E^2-(J : ℝ)^2)
  let d := ((n : ℝ)+1)^2
  have hd : 0 < d := by dsimp [d]; positivity
  have hr : 0 < r := Real.sqrt_pos.2 (tp12_shifted_radical_pos (J : ℝ) t ht)
  have hk : 0 < k := mul_pos Real.pi_pos hy
  have hE : |(J : ℝ)| < E := by dsimp [E]; linarith
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hE.le
  have hb := tp13_weightedKernel_quadratic_bound (n+1) j J z E (by omega) hE
  have hb' : ‖tp13_weightedKernel n j J z E‖ ≤
      8*C^2*E*Real.exp (C*Real.sqrt (2*E))/d := by
    simpa only [tp13_weightedKernel, Nat.cast_add, Nat.cast_one, C, d] using hb
  have hp : ‖Complex.exp (-(2 * (Real.pi : ℂ)) * (y : ℂ) * (E : ℂ))‖ =
      Real.exp (-2*k*E) := by
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.mul_im, k]
    <;> ring <;> simp
  have hratio := tp12_shifted_ratio_bound (J : ℝ) t ht
  change E/r ≤ 1+Real.sqrt (|(J : ℝ)|/(2*t)) at hratio
  have ha := tp13_thermal_absorption C k E hk hE0
  have he : -2*k*E+C*Real.sqrt (2*E) ≤ -k*t+C^2/(2*k) := by
    apply ha.trans
    dsimp [E]
    nlinarith [mul_nonneg hk.le (abs_nonneg (J : ℝ))]
  change ‖Complex.exp (-(2 * (Real.pi : ℂ)) * (y : ℂ) * (E : ℂ)) *
    (tp13_weightedKernel n j J z E / (r : ℂ))‖ ≤ _
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, hp]
  calc
    _ ≤ Real.exp (-2*k*E) * ((8*C^2*E*Real.exp (C*Real.sqrt (2*E))/d)/r) := by
      gcongr
    _ = (8*C^2*(E/r)*Real.exp (-2*k*E+C*Real.sqrt (2*E)))/d := by
      rw [Real.exp_add]
      ring
    _ ≤ (8*C^2*(1+Real.sqrt (|(J : ℝ)|/(2*t)))*
        Real.exp (-k*t+C^2/(2*k)))/d := by
      gcongr
    _ = _ := by
      unfold tp13_spinMajorant
      rw [Real.exp_add]
      dsimp [C, k, d]
      ring

theorem tp13_thermalWeightedMajorant_integrable (n : ℕ) (j J : ℤ) (y z : ℝ)
    (hy : 0 < y) :
    IntegrableOn (fun t : ℝ =>
      4 * tp13_spinMajorant 1 y z (j : ℝ) |(J : ℝ)| t / ((n : ℝ)+1)^2) (Ioi 0) := by
  have h := (tp13_majorant_integrable 1 y z (j : ℝ) |(J : ℝ)| hy
    (abs_nonneg _)).const_mul (4 / ((n : ℝ)+1)^2)
  apply h.congr
  filter_upwards [] with t
  ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open scoped BigOperators

theorem tp13_thermalWeightedShift_measurable (n : ℕ) (j J : ℤ) (y z : ℝ) :
    Measurable (tp13_thermalWeightedShift n j J y z) := by
  unfold tp13_thermalWeightedShift tp13_weightedKernel tp13_rowRelativeKernel
    tp12_physicalCosine
  fun_prop

theorem tp13_thermalWeightedShift_integrable (n : ℕ) (j J : ℤ) (y z : ℝ)
    (hy : 0 < y) :
    IntegrableOn (tp13_thermalWeightedShift n j J y z) (Ioi 0) := by
  apply (tp13_thermalWeightedMajorant_integrable n j J y z hy).mono'
    (tp13_thermalWeightedShift_measurable n j J y z).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ))
    measurableSet_Ioi] with t ht
  exact tp13_thermalWeightedShift_bound n j J y z t hy ht

theorem tp13_thermalWeightedShift_integral_norm_summable (j J : ℤ) (y z : ℝ)
    (hy : 0 < y) :
    Summable (fun n : ℕ => ∫ t in Ioi (0 : ℝ),
      ‖tp13_thermalWeightedShift n j J y z t‖) := by
  let M := tp13_spinMajorant 1 y z (j : ℝ) |(J : ℝ)|
  let A := ∫ t in Ioi (0 : ℝ), M t
  have hs := tp13_inverseSquare_summable.mul_left (4*A)
  apply Summable.of_nonneg_of_le
    (fun n => integral_nonneg (fun _ => norm_nonneg _)) _ hs
  intro n
  calc
    _ ≤ ∫ t in Ioi (0 : ℝ), 4*M t / ((n : ℝ)+1)^2 := by
      apply integral_mono_ae (tp13_thermalWeightedShift_integrable n j J y z hy).norm
        (tp13_thermalWeightedMajorant_integrable n j J y z hy)
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ))
        measurableSet_Ioi] with t ht
      exact tp13_thermalWeightedShift_bound n j J y z t hy ht
    _ = _ := by
      change (∫ t in Ioi (0 : ℝ), 4*M t / ((n : ℝ)+1)^2) =
        (4*A)*(1/((n : ℝ)+1)^2)
      calc
        _ = ∫ t in Ioi (0 : ℝ), (4/((n : ℝ)+1)^2)*M t := by
          apply integral_congr_ae
          filter_upwards [] with t
          ring
        _ = _ := by rw [integral_const_mul]; change _ * A = _; ring

theorem tp13_thermalWeightedShift_interchange (j J : ℤ) (y z : ℝ)
    (hy : 0 < y) :
    (∫ t in Ioi (0 : ℝ), ∑' n : ℕ, tp13_thermalWeightedShift n j J y z t) =
      ∑' n : ℕ, ∫ t in Ioi (0 : ℝ), tp13_thermalWeightedShift n j J y z t := by
  exact (integral_tsum_of_summable_integral_norm
    (fun n => tp13_thermalWeightedShift_integrable n j J y z hy)
    (tp13_thermalWeightedShift_integral_norm_summable j J y z hy)).symm

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open scoped BigOperators

theorem tp13_integer_cells_cover :
    (⋃ n : ℤ, Ico (n : ℝ) ((n : ℝ)+1)) = (univ : Set ℝ) := by
  apply Set.eq_univ_of_forall
  intro x
  apply Set.mem_iUnion.mpr
  exact ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩

theorem tp13_integer_cells_disjoint :
    Pairwise (fun n m : ℤ => Disjoint
      (Ico (n : ℝ) ((n : ℝ)+1)) (Ico (m : ℝ) ((m : ℝ)+1))) := by
  intro n m hnm
  apply Set.disjoint_left.mpr
  intro x hn hm
  rcases lt_or_gt_of_ne hnm with h | h
  · have h' : n+1 ≤ m := by omega
    have hc : (n : ℝ)+1 ≤ (m : ℝ) := by exact_mod_cast h'
    exact (not_lt_of_ge (hc.trans hm.1)) hn.2
  · have h' : m+1 ≤ n := by omega
    have hc : (m : ℝ)+1 ≤ (n : ℝ) := by exact_mod_cast h'
    exact (not_lt_of_ge (hc.trans hn.1)) hm.2

theorem tp13_unfold_integer_cells (B : ℝ → ℂ) (J : ℤ)
    (hB : Integrable B) :
    (∑' n : ℤ, ∫ x in Ico (0 : ℝ) 1,
      tp12_spinPhase (-x) (J : ℝ) * B (x+n)) =
      ∫ x : ℝ, tp12_spinPhase (-x) (J : ℝ) * B x := by
  let g : ℝ → ℂ := fun x => tp12_spinPhase (-x) (J : ℝ) * B x
  have hp : Continuous (fun x : ℝ => tp12_spinPhase (-x) (J : ℝ)) := by
    unfold tp12_spinPhase
    fun_prop
  have hg : Integrable g := by
    apply hB.norm.mono' (hp.aestronglyMeasurable.mul hB.aestronglyMeasurable)
    filter_upwards [] with x
    change ‖tp12_spinPhase (-x) (J : ℝ) * B x‖ ≤ ‖B x‖
    rw [norm_mul, tp13_spinPhase_norm, one_mul]
  have hu : IntegrableOn g (⋃ n : ℤ, Ico (n : ℝ) ((n : ℝ)+1)) := by
    rw [tp13_integer_cells_cover, integrableOn_univ]
    exact hg
  have he : (∫ x in ⋃ n : ℤ, Ico (n : ℝ) ((n : ℝ)+1), g x) =
      ∑' n : ℤ, ∫ x in Ico (n : ℝ) ((n : ℝ)+1), g x := by
    exact integral_iUnion (fun _ => measurableSet_Ico) tp13_integer_cells_disjoint hu
  rw [tp13_integer_cells_cover, setIntegral_univ] at he
  calc
    _ = ∑' n : ℤ, ∫ x in Ico (n : ℝ) ((n : ℝ)+1), g x := by
      apply tsum_congr
      intro n
      exact tp13_unfold_cell B n J
    _ = _ := he.symm

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open scoped BigOperators

set_option maxHeartbeats 4000000 in
theorem tp13_cell_norm_integral_summable (B : ℝ → ℂ) (J : ℤ)
    (hB : Integrable B) :
    Summable (fun n : ℤ => ∫ x in Ico (0 : ℝ) 1,
      ‖tp12_spinPhase (-x) (J : ℝ) * B (x+n)‖) := by
  have hcell (n : ℤ) :
      (∫ x in Ico (0 : ℝ) 1, ‖tp12_spinPhase (-x) (J : ℝ) * B (x+n)‖) =
        ∫ x in Ico (n : ℝ) ((n : ℝ)+1), ‖B x‖ := by
    have ht := (measurePreserving_add_right (volume : Measure ℝ) (n : ℝ)).integral_comp
      (Homeomorph.addRight (n : ℝ)).measurableEmbedding
      ((Ico (n : ℝ) ((n : ℝ)+1)).indicator (fun x => ‖B x‖))
    rw [← integral_indicator measurableSet_Ico, ← integral_indicator measurableSet_Ico, ← ht]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ Ico (0 : ℝ) 1
    · have hn : x + (n : ℝ) ∈ Ico (n : ℝ) ((n : ℝ)+1) := by
        constructor <;> have := hx.1 <;> have := hx.2 <;> linarith
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hn, norm_mul,
        tp13_spinPhase_norm, one_mul]
    · have hn : x + (n : ℝ) ∉ Ico (n : ℝ) ((n : ℝ)+1) := by
        intro h
        apply hx
        constructor <;> have := h.1 <;> have := h.2 <;> linarith
      rw [Set.indicator_of_not_mem hx, Set.indicator_of_not_mem hn]
  have hs : Summable (fun n : ℤ => ∫ x in Ico (n : ℝ) ((n : ℝ)+1), ‖B x‖) := by
    apply Wariorge.InfiniteCellAssembly.summable_from_finite_bound _ (∫ x : ℝ, ‖B x‖)
    · intro n
      exact integral_nonneg (fun _ => norm_nonneg _)
    · intro s
      have he : (∫ x in ⋃ n ∈ s, Ico (n : ℝ) ((n : ℝ)+1), ‖B x‖) =
          ∑ n ∈ s, ∫ x in Ico (n : ℝ) ((n : ℝ)+1), ‖B x‖ := by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          have hu : (⋃ n ∈ insert a s, Ico (n : ℝ) ((n : ℝ)+1)) =
              Ico (a : ℝ) ((a : ℝ)+1) ∪ (⋃ n ∈ s, Ico (n : ℝ) ((n : ℝ)+1)) := by
            ext x
            simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_insert]
            constructor
            · rintro ⟨n, hn, hx⟩
              rcases hn with rfl | hn
              · exact Or.inl hx
              · exact Or.inr ⟨n, hn, hx⟩
            · rintro (hx | ⟨n, hn, hx⟩)
              · exact ⟨a, Or.inl rfl, hx⟩
              · exact ⟨n, Or.inr hn, hx⟩
          rw [hu, ← ih]
          have hd : Disjoint (Ico (a : ℝ) ((a : ℝ)+1))
              (⋃ n ∈ s, Ico (n : ℝ) ((n : ℝ)+1)) := by
            apply Set.disjoint_left.mpr
            intro x hx hy
            obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
            obtain ⟨hns, hxn⟩ := Set.mem_iUnion.mp hn
            exact Set.disjoint_left.mp (tp13_integer_cells_disjoint
              (show a ≠ n from fun h => ha (h ▸ hns))) hx hxn
          exact setIntegral_union hd (MeasurableSet.iUnion (fun n =>
            MeasurableSet.iUnion (fun _ : n ∈ s => measurableSet_Ico)))
            hB.norm.integrableOn hB.norm.integrableOn
      rw [← he]
      exact setIntegral_le_integral hB.norm (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
  exact hs.congr (fun n => (hcell n).symm)

theorem tp13_periodized_fourier (B : ℝ → ℂ) (J : ℤ)
    (hB : Integrable B) :
    (∫ x in Ico (0 : ℝ) 1,
      ∑' n : ℤ, tp12_spinPhase (-x) (J : ℝ) * B (x+n)) =
      ∫ x : ℝ, tp12_spinPhase (-x) (J : ℝ) * B x := by
  have hi (n : ℤ) : IntegrableOn
      (fun x : ℝ => tp12_spinPhase (-x) (J : ℝ) * B (x+n)) (Ico 0 1) := by
    have hb : Integrable (fun x : ℝ => B (x+n)) := by
      exact ((measurePreserving_add_right (volume : Measure ℝ) (n : ℝ)).integrable_comp_emb
        (Homeomorph.addRight (n : ℝ)).measurableEmbedding).mpr hB
    have hp : Continuous (fun x : ℝ => tp12_spinPhase (-x) (J : ℝ)) := by
      unfold tp12_spinPhase
      fun_prop
    have hg : Integrable (fun x : ℝ => tp12_spinPhase (-x) (J : ℝ) * B (x+n)) := by
      apply hb.norm.mono' (hp.aestronglyMeasurable.mul hb.aestronglyMeasurable)
      filter_upwards [] with x
      change ‖tp12_spinPhase (-x) (J : ℝ) * B (x+n)‖ ≤ ‖B (x+n)‖
      rw [norm_mul, tp13_spinPhase_norm, one_mul]
    exact hg.integrableOn
  calc
    _ = ∑' n : ℤ, ∫ x in Ico (0 : ℝ) 1,
        tp12_spinPhase (-x) (J : ℝ) * B (x+n) :=
      (integral_tsum_of_summable_integral_norm hi
        (tp13_cell_norm_integral_summable B J hB)).symm
    _ = _ := tp13_unfold_integer_cells B J hB

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open scoped BigOperators

theorem tp13_periodized_residue_D9 (m j J : ℤ) (y z : ℝ)
    (R : Finset (ℤ × ℤ)) (hm : (m : ℝ) ≠ 0) (hy : 0 < y) :
    (∑ p ∈ R, ∫ x in Ico (0 : ℝ) 1, ∑' n : ℤ,
      tp12_spinPhase (-x) (J : ℝ) *
      (tp12_spinPhase ((p.1 : ℝ)/(m : ℝ)) (j : ℝ) *
        tp12_balancedRowProfile (m : ℝ) y (x+n+(p.2 : ℝ)/(m : ℝ)) z (j : ℝ))) =
    tp13_residueSum m j J R *
      ((Real.sqrt y : ℂ) * ∫ E : ℝ,
        Complex.exp (-(2 * (Real.pi : ℂ)) * (y : ℂ) * (E : ℂ)) *
          tp13_rowSpectralDensity (m : ℝ) z (j : ℝ) (J : ℝ) E) := by
  rw [← tp13_residue_fourier_assembly m j J y z R hm hy]
  apply Finset.sum_congr rfl
  intro p hp
  let B : ℝ → ℂ := fun x =>
    tp12_spinPhase ((p.1 : ℝ)/(m : ℝ)) (j : ℝ) *
      tp12_balancedRowProfile (m : ℝ) y (x+(p.2 : ℝ)/(m : ℝ)) z (j : ℝ)
  have hb : Integrable (fun x : ℝ =>
      tp12_balancedRowProfile (m : ℝ) y (x+(p.2 : ℝ)/(m : ℝ)) z (j : ℝ)) := by
    exact ((measurePreserving_add_right (volume : Measure ℝ)
      ((p.2 : ℝ)/(m : ℝ))).integrable_comp_emb
      (Homeomorph.addRight ((p.2 : ℝ)/(m : ℝ))).measurableEmbedding).mpr
      (tp12_balancedRow_integrable (m : ℝ) y z (j : ℝ) hm hy)
  have hB : Integrable B := by
    exact hb.const_mul _
  exact tp13_periodized_fourier B J hB

theorem tp13_thermal_full_shift (j J : ℤ) (y z t : ℝ) (ht : 0 < t) :
    (∑' n : ℕ, tp13_thermalWeightedShift n j J y z t) =
      Complex.exp (-(2 * (Real.pi : ℂ)) * (y : ℂ) *
        ((|(J : ℝ)|+t : ℝ) : ℂ)) *
      tp13_fullSpectralDensity j J z (|(J : ℝ)|+t) := by
  unfold tp13_fullSpectralDensity
  rw [Set.indicator_of_mem (show |(J : ℝ)|+t ∈ Ioi |(J : ℝ)| from by
    change |(J : ℝ)| < |(J : ℝ)|+t
    linarith)]
  unfold tp13_thermalWeightedShift
  simp only [div_eq_mul_inv, tsum_mul_left, tsum_mul_right]

theorem tp13_full_thermal_interchange (j J : ℤ) (y z : ℝ) (hy : 0 < y) :
    (∫ E in Ioi |(J : ℝ)|,
      Complex.exp (-(2 * (Real.pi : ℂ)) * (y : ℂ) * (E : ℂ)) *
        tp13_fullSpectralDensity j J z E) =
      ∑' n : ℕ, ∫ t in Ioi (0 : ℝ), tp13_thermalWeightedShift n j J y z t := by
  rw [← tp13_thermalWeightedShift_interchange j J y z hy]
  rw [← tp12_translate_Ioi (fun E =>
    Complex.exp (-(2 * (Real.pi : ℂ)) * (y : ℂ) * (E : ℂ)) *
      tp13_fullSpectralDensity j J z E) |(J : ℝ)|]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simpa only [add_comm t |(J : ℝ)|] using
    (tp13_thermal_full_shift j J y z t ht).symm

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open scoped BigOperators

def tp13_periodizedCoefficient (n : ℕ) (j J : ℤ) (y z : ℝ) : ℂ :=
  ∑ p ∈ tp13_modularResidues (n+1), ∫ x in Ico (0 : ℝ) 1, ∑' k : ℤ,
    tp12_spinPhase (-x) (J : ℝ) *
    (tp12_spinPhase ((p.1 : ℝ)/((n+1 : ℕ) : ℝ)) (j : ℝ) *
      tp12_balancedRowProfile ((n+1 : ℕ) : ℝ) y
        (x+k+(p.2 : ℝ)/((n+1 : ℕ) : ℝ)) z (j : ℝ))

theorem tp13_periodizedCoefficient_thermal (n : ℕ) (j J : ℤ) (y z : ℝ)
    (hy : 0 < y) :
    tp13_periodizedCoefficient n j J y z =
      (Real.sqrt y : ℂ) * ∫ t in Ioi (0 : ℝ), tp13_thermalWeightedShift n j J y z t := by
  unfold tp13_periodizedCoefficient
  have h := tp13_periodized_residue_D9 ((n+1 : ℕ) : ℤ) j J y z
    (tp13_modularResidues (n+1)) (by push_cast; positivity) hy
  push_cast at h
  push_cast
  rw [h]
  let M : ℝ := (n : ℝ) + 1
  let W := tp13_residueSum ((n : ℤ) + 1) j J (tp13_modularResidues (n+1))
  change W * ((Real.sqrt y : ℂ) * ∫ E : ℝ,
    Complex.exp (-(2 * (Real.pi : ℂ)) * (y : ℂ) * (E : ℂ)) *
      tp13_rowSpectralDensity M z (j : ℝ) (J : ℝ) E) = _
  rw [mul_left_comm W, ← integral_const_mul]
  unfold tp13_rowSpectralDensity
  have he : (∫ E : ℝ, W * (Complex.exp (-(2 * (Real.pi : ℂ)) * (y : ℂ) * (E : ℂ)) *
      (Ioi |(J : ℝ)|).indicator (fun E =>
        tp13_rowRelativeKernel M z (j : ℝ) E (J : ℝ) /
          (Real.sqrt (E^2-(J : ℝ)^2) : ℂ)) E)) =
      ∫ E in Ioi |(J : ℝ)|, W * (Complex.exp (-(2 * (Real.pi : ℂ)) * (y : ℂ) * (E : ℂ)) *
        (tp13_rowRelativeKernel M z (j : ℝ) E (J : ℝ) /
          (Real.sqrt (E^2-(J : ℝ)^2) : ℂ))) := by
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [] with E
    by_cases hE : E ∈ Ioi |(J : ℝ)|
    · simp [Set.indicator_of_mem hE]
    · simp [Set.indicator_of_not_mem hE]
  rw [he, ← tp12_translate_Ioi]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  unfold tp13_thermalWeightedShift tp13_weightedKernel
  dsimp [W, M]
  push_cast
  rw [add_comm t |(J : ℝ)|]
  ring

theorem tp13_full_periodized_D9 (j J : ℤ) (y z : ℝ) (hy : 0 < y) :
    (∑' n : ℕ, tp13_periodizedCoefficient n j J y z) =
      (Real.sqrt y : ℂ) * ∫ E in Ioi |(J : ℝ)|,
        Complex.exp (-(2 * (Real.pi : ℂ)) * (y : ℂ) * (E : ℂ)) *
          tp13_fullSpectralDensity j J z E := by
  simp only [tp13_periodizedCoefficient_thermal _ j J y z hy]
  rw [tsum_mul_left, tp13_full_thermal_interchange j J y z hy]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Matrix Matrix.SpecialLinearGroup ModularGroup
open scoped BigOperators MatrixGroups

theorem tp13_residue_membership (m : ℕ) (p : ℤ × ℤ) :
    p ∈ tp13_modularResidues m ↔
      ∃ d : ℕ, d < m ∧ Nat.Coprime d m ∧
        p = (Nat.gcdA d m % (m : ℤ), (d : ℤ)) := by
  unfold tp13_modularResidues
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨d, ⟨hd, hc⟩, he⟩
    exact ⟨d, hd, hc, he.symm⟩
  · rintro ⟨d, hd, hc, he⟩
    exact ⟨d, ⟨hd, hc⟩, he.symm⟩

theorem tp13_residue_bezout (m d : ℕ) (hc : Nat.Coprime d m) :
    (d : ℤ) * Nat.gcdA d m + (m : ℤ) * Nat.gcdB d m = 1 := by
  have h := Nat.gcd_eq_gcd_ab d m
  rw [hc.gcd_eq_one] at h
  exact h.symm

theorem tp13_residue_inverse (m d : ℕ) (hc : Nat.Coprime d m) :
    ((d : ℤ) * (Nat.gcdA d m % (m : ℤ))) % (m : ℤ) = 1 % (m : ℤ) := by
  have h := tp13_residue_bezout m d hc
  have hh := congrArg (fun x : ℤ => x % (m : ℤ)) h
  simpa [Int.add_emod, Int.mul_emod] using hh

theorem tp13_primitive_residue_lift (m d : ℕ) (hc : Nat.Coprime d m) :
    ∃ g : SL(2, ℤ), tp11_modular_lower_row g = ((m : ℤ), (d : ℤ)) := by
  apply (Set.mem_range.mp (show ((m : ℤ), (d : ℤ)) ∈ Set.range tp11_modular_lower_row from by
    rw [tp11_modular_lower_row_range]
    change IsCoprime (m : ℤ) (d : ℤ)
    refine ⟨Nat.gcdB d m, Nat.gcdA d m, ?_⟩
    have h := tp13_residue_bezout m d hc
    linarith))

theorem tp13_periodizedCoefficient_norm_summable (j J : ℤ) (y z : ℝ)
    (hy : 0 < y) :
    Summable (fun n : ℕ => ‖tp13_periodizedCoefficient n j J y z‖) := by
  have hs := (tp13_thermalWeightedShift_integral_norm_summable j J y z hy).mul_left (Real.sqrt y)
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _ hs
  intro n
  rw [tp13_periodizedCoefficient_thermal n j J y z hy, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg y)]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (Real.sqrt_nonneg y)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Matrix Matrix.SpecialLinearGroup ModularGroup
open scoped BigOperators MatrixGroups

theorem tp13_translated_primitive_lift (m d : ℕ) (hc : Nat.Coprime d m)
    (k : ℤ) :
    ∃ g : SL(2, ℤ), tp11_modular_lower_row g =
      ((m : ℤ), (d : ℤ) + (m : ℤ)*k) := by
  apply (Set.mem_range.mp (show ((m : ℤ), (d : ℤ)+(m : ℤ)*k) ∈
    Set.range tp11_modular_lower_row from by
    rw [tp11_modular_lower_row_range]
    change IsCoprime (m : ℤ) ((d : ℤ)+(m : ℤ)*k)
    refine ⟨Nat.gcdB d m - Nat.gcdA d m*k, Nat.gcdA d m, ?_⟩
    have h := tp13_residue_bezout m d hc
    linear_combination h))

theorem tp13_positive_row_decomposition (c d : ℤ) (hc : 0 < c) :
    ∃ r k : ℤ, 0 ≤ r ∧ r < c ∧ d = r+c*k := by
  refine ⟨d % c, d / c, Int.emod_nonneg _ (ne_of_gt hc),
    Int.emod_lt_of_pos _ hc, ?_⟩
  have h := Int.emod_add_ediv d c
  omega

theorem tp13_positive_row_decomposition_unique (c r s k l : ℤ)
    (hc : 0 < c) (hr : 0 ≤ r) (hr' : r < c)
    (hs : 0 ≤ s) (hs' : s < c) (h : r+c*k = s+c*l) :
    r = s ∧ k = l := by
  have he : r = s := by
    have hh := congrArg (fun x : ℤ => x % c) h
    simpa [Int.add_emod, Int.mul_emod, Int.emod_eq_of_lt hr hr',
      Int.emod_eq_of_lt hs hs'] using hh
  subst s
  exact ⟨rfl, by
    have hh : c*k = c*l := by linarith
    exact mul_left_cancel₀ (ne_of_gt hc) hh⟩

theorem tp13_positive_signed_row_injective (c d e f : ℤ)
    (hc : 0 < c) (he : 0 < e)
    (h : Quotient.mk tp11_signedRowSetoid (c,d) =
      Quotient.mk tp11_signedRowSetoid (e,f)) :
    c = e ∧ d = f := by
  have hh := Quotient.exact h
  change (c,d) = (e,f) ∨ (c,d) = tp11_rowSign (e,f) at hh
  rcases hh with hh | hh
  · exact ⟨congrArg Prod.fst hh, congrArg Prod.snd hh⟩
  · have hce := congrArg Prod.fst hh
    change c = -e at hce
    omega

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open Matrix Matrix.SpecialLinearGroup ModularGroup
open scoped MatrixGroups

theorem tp13_positive_primitive_coordinates (c d : ℤ) (hc : 0 < c)
    (hp : IsCoprime c d) :
    ∃ r k : ℤ, 0 ≤ r ∧ r < c ∧ d = r+c*k ∧ IsCoprime c r := by
  obtain ⟨r,k,hr,hr',hd⟩ := tp13_positive_row_decomposition c d hc
  obtain ⟨a,b,hab⟩ := hp
  refine ⟨r,k,hr,hr',hd, a+b*k,b,?_⟩
  rw [hd] at hab
  linear_combination hab

theorem tp13_signed_nonvertical_coordinates (c d : ℤ) (hc : c ≠ 0)
    (hp : IsCoprime c d) :
    ∃ m r k : ℤ, 0 < m ∧ 0 ≤ r ∧ r < m ∧ IsCoprime m r ∧
      Quotient.mk tp11_signedRowSetoid (c,d) =
        Quotient.mk tp11_signedRowSetoid (m,r+m*k) := by
  rcases lt_or_gt_of_ne hc with hn | hp'
  · obtain ⟨a,b,hab⟩ := hp
    have hneg : IsCoprime (-c) (-d) := by
      refine ⟨-a,-b,?_⟩
      linear_combination hab
    obtain ⟨r,k,hr,hr',hd,hcop⟩ :=
      tp13_positive_primitive_coordinates (-c) (-d) (by omega) hneg
    refine ⟨-c,r,k,by omega,hr,hr',hcop,?_⟩
    apply Quotient.sound
    change (c,d) = (-c,r+(-c)*k) ∨
      (c,d) = tp11_rowSign (-c,r+(-c)*k)
    right
    rw [← hd]
    simp [tp11_rowSign]
  · obtain ⟨r,k,hr,hr',hd,hcop⟩ :=
      tp13_positive_primitive_coordinates c d hp' hp
    exact ⟨c,r,k,hp',hr,hr',hcop,by rw [← hd]⟩

theorem tp13_signed_coordinates_unique (m n r s k l : ℤ)
    (hm : 0 < m) (hn : 0 < n)
    (hr : 0 ≤ r) (hr' : r < m) (hs : 0 ≤ s) (hs' : s < n)
    (h : Quotient.mk tp11_signedRowSetoid (m,r+m*k) =
      Quotient.mk tp11_signedRowSetoid (n,s+n*l)) :
    m = n ∧ r = s ∧ k = l := by
  obtain ⟨he,hd⟩ := tp13_positive_signed_row_injective _ _ _ _ hm hn h
  subst n
  exact ⟨rfl,tp13_positive_row_decomposition_unique m r s k l hm hr hr' hs hs' hd⟩

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

theorem tp13_zero_denominator_identity (d : ℤ) (hp : IsCoprime (0 : ℤ) d) :
    Quotient.mk tp11_signedRowSetoid ((0 : ℤ),d) =
      Quotient.mk tp11_signedRowSetoid ((0 : ℤ),1) := by
  obtain ⟨a,b,hab⟩ := hp
  simp only [mul_zero, zero_add] at hab
  have hd : d = 1 ∨ d = -1 := by
    by_contra h
    push_neg at h
    rcases h with ⟨h1,h2⟩
    rcases lt_trichotomy d 0 with hn | hz | hp
    · have hd2 : d ≤ -2 := by omega
      have hb : b ≤ -1 := by
        by_contra hh
        have hb0 : 0 ≤ b := by omega
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hb0 (le_of_lt hn)]
      nlinarith [mul_nonneg (show 0 ≤ -b-1 by omega) (show 0 ≤ -d-2 by omega)]
    · subst d
      simp at hab
    · have hd2 : 2 ≤ d := by omega
      have hb : 1 ≤ b := by
        by_contra hh
        have hb0 : b ≤ 0 := by omega
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hb0 (le_of_lt hp)]
      nlinarith [mul_nonneg (show 0 ≤ b-1 by omega) (show 0 ≤ d-2 by omega)]
  apply Quotient.sound
  change ((0 : ℤ),d) = (0,1) ∨ ((0 : ℤ),d) = tp11_rowSign (0,1)
  rcases hd with h | h
  · left
    simp [h]
  · right
    simp [h, tp11_rowSign]

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open Matrix Matrix.SpecialLinearGroup ModularGroup
open scoped MatrixGroups

structure tp13_PositiveCoordinates where
  m : ℤ
  r : ℤ
  k : ℤ
  positive : 0 < m
  residue_nonneg : 0 ≤ r
  residue_lt : r < m
  primitive : IsCoprime m r

theorem tp13_coordinate_row_primitive (p : tp13_PositiveCoordinates) :
    IsCoprime p.m (p.r+p.m*p.k) := by
  obtain ⟨a,b,h⟩ := p.primitive
  refine ⟨a-b*p.k,b,?_⟩
  linear_combination h

theorem tp13_coordinate_class_mem (p : tp13_PositiveCoordinates) :
    Quotient.mk tp11_signedRowSetoid (p.m,p.r+p.m*p.k) ∈ tp11_primitiveClass := by
  have h : (p.m,p.r+p.m*p.k) ∈ Set.range tp11_modular_lower_row := by
    rw [tp11_modular_lower_row_range]
    exact tp13_coordinate_row_primitive p
  obtain ⟨g,hg⟩ := h
  exact ⟨g,congrArg (Quotient.mk tp11_signedRowSetoid) hg⟩

def tp13_coordinate_class (p : tp13_PositiveCoordinates) : tp11_primitiveClass :=
  ⟨Quotient.mk tp11_signedRowSetoid (p.m,p.r+p.m*p.k),tp13_coordinate_class_mem p⟩

theorem tp13_coordinate_class_value (p : tp13_PositiveCoordinates) :
    (tp13_coordinate_class p).val =
      Quotient.mk tp11_signedRowSetoid (p.m,p.r+p.m*p.k) := rfl

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open Matrix Matrix.SpecialLinearGroup ModularGroup
open scoped MatrixGroups

def tp13_identity_class : tp11_primitiveClass := by
  refine ⟨Quotient.mk tp11_signedRowSetoid ((0 : ℤ),1),?_⟩
  have h : ((0 : ℤ), (1 : ℤ)) ∈ Set.range tp11_modular_lower_row := by
    rw [tp11_modular_lower_row_range]
    exact ⟨0,1,by norm_num⟩
  obtain ⟨g,hg⟩ := h
  exact ⟨g,congrArg (Quotient.mk tp11_signedRowSetoid) hg⟩

def tp13_full_coordinate_map : Option tp13_PositiveCoordinates → tp11_primitiveClass
  | none => tp13_identity_class
  | some p => tp13_coordinate_class p

theorem tp13_coordinate_class_ne_identity (p : tp13_PositiveCoordinates) :
    tp13_coordinate_class p ≠ tp13_identity_class := by
  intro h
  have hv := congrArg Subtype.val h
  change Quotient.mk tp11_signedRowSetoid (p.m,p.r+p.m*p.k) =
    Quotient.mk tp11_signedRowSetoid ((0 : ℤ),1) at hv
  have hh := Quotient.exact hv
  change (p.m,p.r+p.m*p.k) = (0,1) ∨
    (p.m,p.r+p.m*p.k) = tp11_rowSign (0,1) at hh
  have hm := p.positive
  rcases hh with hh | hh
  · have hz := congrArg Prod.fst hh
    simp at hz
    omega
  · have hz := congrArg Prod.fst hh
    simp [tp11_rowSign] at hz
    omega

theorem tp13_coordinate_class_injective : Function.Injective tp13_coordinate_class := by
  intro p q h
  have hv := congrArg Subtype.val h
  change Quotient.mk tp11_signedRowSetoid (p.m,p.r+p.m*p.k) =
    Quotient.mk tp11_signedRowSetoid (q.m,q.r+q.m*q.k) at hv
  obtain ⟨hm,hr,hk⟩ := tp13_signed_coordinates_unique p.m q.m p.r q.r p.k q.k
    p.positive q.positive p.residue_nonneg p.residue_lt q.residue_nonneg q.residue_lt hv
  cases p
  cases q
  simp_all

theorem tp13_full_coordinate_bijective : Function.Bijective tp13_full_coordinate_map := by
  constructor
  · intro p q h
    cases p with
    | none =>
      cases q with
      | none => rfl
      | some q => exact False.elim (tp13_coordinate_class_ne_identity q h.symm)
    | some p =>
      cases q with
      | none => exact False.elim (tp13_coordinate_class_ne_identity p h)
      | some q => exact congrArg some (tp13_coordinate_class_injective h)
  · intro q
    let g := tp11_cosetRep q
    cases hr : tp11_modular_lower_row g with
    | mk c d =>
      have hp := tp11_modular_lower_row_coprime g
      rw [hr] at hp
      have hq := tp11_cosetRep_spec q
      change Quotient.mk tp11_signedRowSetoid (tp11_modular_lower_row g) = q.val at hq
      rw [hr] at hq
      by_cases hc : c = 0
      · subst c
        refine ⟨none,Subtype.ext ?_⟩
        change Quotient.mk tp11_signedRowSetoid ((0 : ℤ),1) = q.val
        exact (tp13_zero_denominator_identity d hp).symm.trans hq
      · obtain ⟨m,r,k,hm,hr0,hrm,hcop,he⟩ :=
          tp13_signed_nonvertical_coordinates c d hc hp
        refine ⟨some ⟨m,r,k,hm,hr0,hrm,hcop⟩,Subtype.ext ?_⟩
        exact he.symm.trans hq

def tp13_full_coordinate_equiv : Option tp13_PositiveCoordinates ≃ tp11_primitiveClass :=
  Equiv.ofBijective tp13_full_coordinate_map tp13_full_coordinate_bijective

theorem tp13_full_coordinate_equiv_apply (p : Option tp13_PositiveCoordinates) :
    tp13_full_coordinate_equiv p = tp13_full_coordinate_map p := rfl

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open scoped MatrixGroups

theorem tp13_complex_fraction_identity (a b c d z : ℂ)
    (hdet : a*d-b*c = 1) (hc : c ≠ 0) (hz : c*z+d ≠ 0) :
    (a*z+b)/(c*z+d) = a/c - 1/(c^2*(z+d/c)) := by
  have hshift : z+d/c ≠ 0 := by
    intro h
    apply hz
    field_simp [hc] at h
    linear_combination h
  have hden : c^2*(z+d/c) = c*(c*z+d) := by
    field_simp [hc] <;> ring
  rw [hden]
  apply (div_eq_iff hz).2
  rw [sub_mul]
  have hh : 1 / (c * (c*z+d)) * (c*z+d) = 1/c := by
    field_simp [hc,hz] <;> ring
  rw [hh]
  have ha : a / c * (c*z+d) = a*z + a*d/c := by
    field_simp [hc] <;> ring
  rw [ha]
  have hb : a*d/c - 1/c = b := by
    rw [← sub_div]
    apply (div_eq_iff hc).2
    linear_combination hdet
  linear_combination -hb

theorem tp13_actual_complex_modular_image (g : SL(2, ℤ)) (z : ℍ)
    (hc : (↑g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 ≠ 0) :
    ((g • z : ℍ) : ℂ) =
      ((↑g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℂ) /
      ((↑g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) -
      1 / (((↑g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ)^2 *
        ((z : ℂ) + ((↑g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ) /
          ((↑g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ))) := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := ↑g
  have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    have h : A.det = 1 := g.property
    simpa [Matrix.det_fin_two] using h
  have hdC : (A 0 0 : ℂ)*(A 1 1 : ℂ)-(A 0 1 : ℂ)*(A 1 0 : ℂ) = 1 := by
    exact_mod_cast hd
  have hcC : (A 1 0 : ℂ) ≠ 0 := by exact_mod_cast hc
  have hz : (A 1 0 : ℂ)*(z : ℂ)+(A 1 1 : ℂ) ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp [Complex.add_im, Complex.mul_im] at hi
    have hcR : (A 1 0 : ℝ) ≠ 0 := by exact_mod_cast hc
    exact hi.elim hc (ne_of_gt z.im_pos)
  have hact : ((g • z : ℍ) : ℂ) =
      ((A 0 0 : ℂ)*(z : ℂ)+(A 0 1 : ℂ)) /
        ((A 1 0 : ℂ)*(z : ℂ)+(A 1 1 : ℂ)) := by
    first
    | rfl
    | simp [ModularGroup.smul_def, ModularGroup.num_apply, ModularGroup.denom_apply, A]
    | simp [UpperHalfPlane.coe_smul, ModularGroup.num_apply, ModularGroup.denom_apply, A]
  rw [hact]
  exact tp13_complex_fraction_identity _ _ _ _ _ hdC hcC hz

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open scoped MatrixGroups

theorem tp13_fraction_coordinates (a c u y : ℝ) (hc : c ≠ 0) (hy : 0 < y) :
    let w := (a : ℂ)/(c : ℂ) - 1/((c : ℂ)^2 * Complex.mk u y)
    w.re = a/c-u/(c^2*(u^2+y^2)) ∧
    w.im = y/(c^2*(u^2+y^2)) := by
  dsimp only
  have h : u^2+y^2 ≠ 0 := by positivity
  have hc' : c^2 ≠ 0 := pow_ne_zero _ hc
  constructor <;>
    simp [Complex.div_re, Complex.div_im, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im, pow_two] <;>
    field_simp [hc, hc', h] <;> ring

theorem tp13_coordinate_inverse_residue (a b m r k : ℤ)
    (h : a*(r+m*k)-b*m = 1) :
    (a*r) % m = 1 % m := by
  have he : a*r + m*(a*k-b) = 1 := by linear_combination h
  have hh := congrArg (fun v : ℤ => v % m) he
  simpa [Int.add_emod, Int.mul_emod] using hh

theorem tp13_row_sqrt_normalization (m u y : ℝ) (hm : 0 < m) (hy : 0 < y) :
    Real.sqrt (y/(m^2*(u^2+y^2))) =
      Real.sqrt y / m / Real.sqrt (y^2+u^2) := by
  rw [Real.sqrt_div hy.le, Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm.le]
  rw [add_comm (u^2) (y^2), div_div]

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open Matrix Matrix.SpecialLinearGroup ModularGroup
open scoped MatrixGroups

def tp13_DependentIndex :=
  Σ m : {m : ℤ // 0 < m}, ({r : ℤ // 0 ≤ r ∧ r < m.val ∧ IsCoprime m.val r} × ℤ)

def tp13_dependent_equiv : tp13_PositiveCoordinates ≃ tp13_DependentIndex where
  toFun p := ⟨⟨p.m,p.positive⟩,⟨⟨p.r,p.residue_nonneg,p.residue_lt,p.primitive⟩,p.k⟩⟩
  invFun p := ⟨p.1.val,p.2.1.val,p.2.2,p.1.property,
    p.2.1.property.1,p.2.1.property.2.1,p.2.1.property.2.2⟩
  left_inv := by intro p; cases p; rfl
  right_inv := by rintro ⟨⟨m,hm⟩,⟨⟨r,hr⟩,k⟩⟩; rfl

def tp13_dependent_coset_equiv : Option tp13_DependentIndex ≃ tp11_primitiveClass :=
  (Equiv.optionCongr tp13_dependent_equiv.symm).trans tp13_full_coordinate_equiv

def tp13_bezout_matrix (m d : ℕ) (hc : Nat.Coprime d m) (k : ℤ) : SL(2, ℤ) :=
  ⟨!![Nat.gcdA d m, Nat.gcdA d m*k-Nat.gcdB d m;
      (m : ℤ), (d : ℤ)+(m : ℤ)*k], by
    rw [Matrix.det_fin_two]
    change Nat.gcdA d m * ((d : ℤ)+(m : ℤ)*k) - (Nat.gcdA d m*k-Nat.gcdB d m)*(m : ℤ) = 1
    have h := tp13_residue_bezout m d hc
    linear_combination h⟩

theorem tp13_bezout_matrix_row (m d : ℕ) (hc : Nat.Coprime d m) (k : ℤ) :
    tp11_modular_lower_row (tp13_bezout_matrix m d hc k) =
      ((m : ℤ),(d : ℤ)+(m : ℤ)*k) := by
  rfl

theorem tp13_dependent_equiv_coordinates (p : tp13_PositiveCoordinates) :
    (tp13_dependent_equiv p).1.val = p.m ∧
    (tp13_dependent_equiv p).2.1.val = p.r ∧
    (tp13_dependent_equiv p).2.2 = p.k := by
  exact ⟨rfl,rfl,rfl⟩

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open Wariorge.BalancedPoincare Wariorge.SpinfulSpectralTests
open scoped MatrixGroups

theorem tp13_row_representative_independent (σ : CompactIntegral) (j : ℤ)
    (g h : SL(2, ℤ)) (z : ℍ)
    (hr : tp11_modular_lower_row g = tp11_modular_lower_row h ∨
      tp11_modular_lower_row g = tp11_modular_lower_row (-h)) :
    rowTerm σ j (tp11_upper_torus (g • z)) =
      rowTerm σ j (tp11_upper_torus (h • z)) := by
  obtain ⟨n, hn⟩ := tp11_signed_row_translation g h hr
  rw [hn z]
  unfold rowTerm
  rw [tp11_integer_translation_phase]
  simp only [tp11_upper_torus, ModularGroup.im_T_zpow_smul]

theorem tp13_identity_row_term (σ : CompactIntegral) (j : ℤ)
    (g : SL(2, ℤ)) (z : ℍ)
    (hr : tp11_modular_lower_row g = tp11_modular_lower_row (1 : SL(2, ℤ)) ∨
      tp11_modular_lower_row g = tp11_modular_lower_row (-(1 : SL(2, ℤ)))) :
    rowTerm σ j (tp11_upper_torus (g • z)) =
      rowTerm σ j (tp11_upper_torus z) := by
  simpa only [one_smul] using tp13_row_representative_independent σ j g 1 z hr

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open Wariorge.BalancedPoincare Wariorge.SpinfulSpectralTests
open scoped MatrixGroups

theorem tp13_actual_identity_contribution (σ : CompactIntegral) (j : ℤ) (z : ℍ) :
    cosetTerm tp11_actualCosetGeometry σ j (tp11_upper_torus z) tp13_identity_class =
      rowTerm σ j (tp11_upper_torus z) := by
  change rowTerm σ j (tp11_upper_torus (tp11_cosetRep tp13_identity_class • z)) = _
  apply tp13_identity_row_term
  have h := Quotient.exact (tp11_cosetRep_spec tp13_identity_class)
  change tp11_modular_lower_row (tp11_cosetRep tp13_identity_class) = (0,1) ∨
    tp11_modular_lower_row (tp11_cosetRep tp13_identity_class) = tp11_rowSign (0,1) at h
  exact h

theorem tp13_arithmetic_abs_summable (σ : CompactIntegral) (j : ℤ) (z : ℍ) :
    Summable (fun i : Option tp13_DependentIndex =>
      ‖cosetTerm tp11_actualCosetGeometry σ j (tp11_upper_torus z)
        (tp13_dependent_coset_equiv i)‖) := by
  exact (tp13_dependent_coset_equiv.summable_iff).2
    (coset_abs_summable tp10_exp_remainder_proved tp11_actualCosetGeometry
      (tp10_classical_coset_rules tp11_primitiveClass) σ j (tp11_upper_torus z))

theorem tp13_actual_arithmetic_reindex (σ : CompactIntegral) (j : ℤ) (z : ℍ) :
    poincare tp11_actualCosetGeometry σ j (tp11_upper_torus z) =
      ∑' i : Option tp13_DependentIndex,
        cosetTerm tp11_actualCosetGeometry σ j (tp11_upper_torus z)
          (tp13_dependent_coset_equiv i) := by
  unfold poincare
  exact (tp13_dependent_coset_equiv.tsum_eq _).symm

set_option maxHeartbeats 2000000 in
theorem tp13_arithmetic_identity_split (σ : CompactIntegral) (j : ℤ) (z : ℍ) :
    poincare tp11_actualCosetGeometry σ j (tp11_upper_torus z) =
      rowTerm σ j (tp11_upper_torus z) +
        ∑' i : tp13_DependentIndex, cosetTerm tp11_actualCosetGeometry σ j
          (tp11_upper_torus z) (tp13_dependent_coset_equiv (some i)) := by
  rw [tp13_actual_arithmetic_reindex]
  have hs : Summable (fun i : Option tp13_DependentIndex =>
      cosetTerm tp11_actualCosetGeometry σ j (tp11_upper_torus z)
        (tp13_dependent_coset_equiv i)) :=
    Summable.of_norm_bounded _ (tp13_arithmetic_abs_summable σ j z) (fun _ => le_rfl)
  let e : Unit ⊕ tp13_DependentIndex ≃ Option tp13_DependentIndex :=
    { toFun := Sum.elim (fun _ => none) some
      invFun := fun i => match i with | none => Sum.inl () | some a => Sum.inr a
      left_inv := by intro i; cases i with | inl u => cases u; rfl | inr a => rfl
      right_inv := by intro i; cases i <;> rfl }
  let F : Option tp13_DependentIndex → ℂ := fun i =>
    cosetTerm tp11_actualCosetGeometry σ j (tp11_upper_torus z)
      (tp13_dependent_coset_equiv i)
  have h₁ : Summable (fun u : Unit => F (e (Sum.inl u))) :=
    Summable.of_finite
  have h₂ : Summable (fun i : tp13_DependentIndex => F (e (Sum.inr i))) := by
    exact hs.comp_injective (fun a b h => Option.some.inj h)
  change (∑' i, F i) = _
  rw [← e.tsum_eq F]
  rw [Summable.tsum_sum h₁ h₂]
  simp only [tsum_fintype, Fintype.sum_unique]
  change cosetTerm tp11_actualCosetGeometry σ j (tp11_upper_torus z) tp13_identity_class + _ = _
  rw [tp13_actual_identity_contribution]
  rfl

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open Wariorge.BalancedPoincare Wariorge.SpinfulSpectralTests

def tp13_fourierTorus (y : ℝ) (hy : 0 < y) (x : ℝ) : Torus :=
  ⟨x,y,hy⟩

def tp13_actualFourierTerm (σ : CompactIntegral) (j J : ℤ) (y : ℝ)
    (hy : 0 < y) (i : tp11_primitiveClass) (x : ℝ) : ℂ :=
  tp12_spinPhase (-x) (J : ℝ) *
    cosetTerm tp11_actualCosetGeometry σ j (tp13_fourierTorus y hy x) i

theorem tp13_fourier_uniform_majorant (σ : CompactIntegral) (j J : ℤ)
    (y : ℝ) (hy : 0 < y) :
    ∃ b : tp11_primitiveClass → ℝ, Summable b ∧
      ∀ x ∈ Ico (0 : ℝ) 1, ∀ i, ‖tp13_actualFourierTerm σ j J y hy i x‖ ≤ b i := by
  obtain ⟨b,hb,hm⟩ := uniform_absolute_majorant tp10_exp_remainder_proved
    tp11_actualCosetGeometry (tp10_classical_coset_rules tp11_primitiveClass)
    σ j 1 y y hy
  refine ⟨b,hb,?_⟩
  intro x hx i
  unfold tp13_actualFourierTerm
  rw [norm_mul,tp13_spinPhase_norm,one_mul]
  apply hm (tp13_fourierTorus y hy x) _ le_rfl le_rfl i
  change |x| ≤ 1
  rw [abs_of_nonneg hx.1]
  exact hx.2.le

theorem tp13_fourier_integral_interchange_of_integrable (σ : CompactIntegral)
    (j J : ℤ) (y : ℝ) (hy : 0 < y)
    (hi : ∀ i, IntegrableOn (tp13_actualFourierTerm σ j J y hy i) (Ico 0 1)) :
    (∫ x in Ico (0 : ℝ) 1, ∑' i, tp13_actualFourierTerm σ j J y hy i x) =
      ∑' i, ∫ x in Ico (0 : ℝ) 1, tp13_actualFourierTerm σ j J y hy i x := by
  obtain ⟨b,hb,hm⟩ := tp13_fourier_uniform_majorant σ j J y hy
  apply (integral_tsum_of_summable_integral_norm hi _).symm
  apply Summable.of_nonneg_of_le (fun i => integral_nonneg fun x => norm_nonneg _) _ hb
  intro i
  have h := integral_mono_ae (hi i).norm
    (integrable_const (b i) : Integrable (fun _ : ℝ => b i) (volume.restrict (Ico 0 1)))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
      exact hm x hx i)
  simpa [integral_const, Measure.real, Real.volume_Ico] using h

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open Wariorge.BalancedPoincare Wariorge.SpinfulSpectralTests
open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open scoped MatrixGroups

theorem tp13_rowPhase_eq_spinPhase (t : Torus) (j : ℤ) :
    rowPhase t j = tp12_spinPhase t.x (j : ℝ) := by
  unfold rowPhase
  rw [energy_reading_exp]
  unfold tp12_spinPhase phase
  congr 1
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

theorem tp13_profile_exp_factor (m y u a E j : ℝ)
    (hm : 0 < m) (hy : 0 < y) :
    tp12_spinPhase (a/m) j *
      Complex.exp (-(2 * (Real.pi : ℂ)) * Complex.mk (E*y) (j*u) /
        ((m : ℂ)^2 * ((y^2+u^2 : ℝ) : ℂ))) =
    (Real.exp (-2*Real.pi*(y/(m^2*(u^2+y^2)))*E) : ℂ) *
      tp12_spinPhase (a/m-u/(m^2*(u^2+y^2))) j := by
  rw [Complex.ofReal_exp]
  unfold tp12_spinPhase
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hd : m^2*(u^2+y^2) ≠ 0 := by positivity
  have hd' : m^2*(y^2+u^2) ≠ 0 := by positivity
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
      Complex.normSq_apply, pow_two] <;>
    field_simp [ne_of_gt hm, ne_of_gt hy, hd, hd'] <;> ring

theorem tp13_two_energy_profile_identity (σ : CompactIntegral) (j : ℤ)
    (m y u a E F : ℝ) (hm : 0 < m) (hy : 0 < y)
    (t : Torus)
    (hx : t.x = a/m-u/(m^2*(u^2+y^2)))
    (ht : t.y = y/(m^2*(u^2+y^2)))
    (he : σ.eval (expDifference t.y) =
      expDifference t.y E - expDifference t.y F) :
    rowTerm σ j t = tp12_spinPhase (a/m) (j : ℝ) *
      (tp12_balancedRowProfile m y u E (j : ℝ) -
        tp12_balancedRowProfile m y u F (j : ℝ)) := by
  unfold rowTerm
  rw [tp13_rowPhase_eq_spinPhase, he, hx, ht]
  unfold expDifference expReading tp12_balancedRowProfile
  rw [tp13_row_sqrt_normalization m u y hm hy]
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_div]
  have hE := tp13_profile_exp_factor m y u a E (j : ℝ) hm hy
  have hF := tp13_profile_exp_factor m y u a F (j : ℝ) hm hy
  let P := tp12_spinPhase (a/m) (j : ℝ)
  let Q := tp12_spinPhase (a/m-u/(m^2*(u^2+y^2))) (j : ℝ)
  let A := (Real.exp (-2*Real.pi*(y/(m^2*(u^2+y^2)))*E) : ℂ)
  let B := (Real.exp (-2*Real.pi*(y/(m^2*(u^2+y^2)))*F) : ℂ)
  let C := Complex.exp (-(2 * (Real.pi : ℂ)) * Complex.mk (E*y) ((j : ℝ)*u) /
        ((m : ℂ)^2 * ((y^2+u^2 : ℝ) : ℂ)))
  let D := Complex.exp (-(2 * (Real.pi : ℂ)) * Complex.mk (F*y) ((j : ℝ)*u) /
        ((m : ℂ)^2 * ((y^2+u^2 : ℝ) : ℂ)))
  change P * C = A * Q at hE
  change P * D = B * Q at hF
  change (Real.sqrt y : ℂ) / (m : ℂ) / (Real.sqrt (y^2+u^2) : ℂ) *
    ((A-1)-(B-1)) * Q =
    P * ((Real.sqrt y : ℂ) / (m : ℂ) * (Real.sqrt (y^2+u^2) : ℂ)⁻¹ * (C-1) -
      (Real.sqrt y : ℂ) / (m : ℂ) * (Real.sqrt (y^2+u^2) : ℂ)⁻¹ * (D-1))
  calc
    _ = (Real.sqrt y : ℂ) / (m : ℂ) * (Real.sqrt (y^2+u^2) : ℂ)⁻¹ *
      (A*Q-B*Q) := by ring
    _ = _ := by rw [← hE, ← hF]; ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open Wariorge.BalancedPoincare
open scoped Topology

theorem tp13_expDifference_integral_continuous (p : Measure ℝ)
    [IsFiniteMeasure p] (Z : ℝ) (hZ : 0 ≤ Z)
    (hp : ∀ᵐ z ∂p, |z| ≤ Z) :
    Continuous (fun y : ℝ => ∫ z, expDifference y z ∂p) := by
  rw [continuous_iff_continuousAt]
  intro y
  let R := |y| + 1
  have hnear : ∀ᶠ t : ℝ in 𝓝 y, |t| < R := by
    apply (isOpen_lt continuous_abs continuous_const).mem_nhds
    change |y| < |y| + 1
    linarith
  show Tendsto (fun t : ℝ => ∫ z, expDifference t z ∂p) (𝓝 y)
    (𝓝 (∫ z, expDifference y z ∂p))
  apply tendsto_integral_filter_of_dominated_convergence
    (fun _ : ℝ => Real.exp (2*Real.pi*R*Z) + 1)
  · exact Eventually.of_forall (fun t => (exp_difference_cont t).aestronglyMeasurable)
  · filter_upwards [hnear] with t ht
    filter_upwards [hp] with z hz
    rw [Real.norm_eq_abs]
    unfold expDifference expReading
    have ha : |-2*Real.pi*t*z| ≤ 2*Real.pi*R*Z := by
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
        abs_of_nonneg Real.pi_pos.le]
      exact mul_le_mul (mul_le_mul_of_nonneg_left ht.le (by positivity))
        hz (abs_nonneg _) (by positivity)
    calc
      _ ≤ |Real.exp (-2*Real.pi*t*z)| + |(1:ℝ)| := abs_sub _ _
      _ = Real.exp (-2*Real.pi*t*z) + 1 := by
        rw [abs_of_pos (Real.exp_pos _), abs_one]
      _ ≤ Real.exp (2*Real.pi*R*Z) + 1 :=
        add_le_add_right (Real.exp_le_exp.mpr ((le_abs_self _).trans ha)) _
  · exact integrable_const _
  · filter_upwards [] with z
    have hc : Continuous (fun t : ℝ => expDifference t z) := by
      unfold expDifference expReading
      fun_prop
    exact hc.continuousAt.tendsto

theorem tp13_signedEval_expDifference_continuous (p n : Measure ℝ)
    [IsFiniteMeasure p] [IsFiniteMeasure n] (Z : ℝ) (hZ : 0 ≤ Z)
    (hp : ∀ᵐ z ∂p, |z| ≤ Z) (hn : ∀ᵐ z ∂n, |z| ≤ Z) :
    Continuous (fun y : ℝ => signedEval p n (expDifference y)) := by
  unfold signedEval
  exact (tp13_expDifference_integral_continuous p Z hZ hp).sub
    (tp13_expDifference_integral_continuous n Z hZ hn)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open Wariorge.BalancedPoincare Wariorge.SpinfulSpectralTests
open scoped MatrixGroups

theorem tp13_horizontal_modular_continuous (g : SL(2, ℤ)) (y : ℝ) (hy : 0 < y) :
    Continuous (fun x : ℝ => ((g • tp11_torus_upper (tp13_fourierTorus y hy x) : ℍ) : ℂ)) := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := ↑g
  have he : (fun x : ℝ => ((g • tp11_torus_upper (tp13_fourierTorus y hy x) : ℍ) : ℂ)) =
      fun x => ((A 0 0 : ℂ)*Complex.mk x y+(A 0 1 : ℂ)) /
        ((A 1 0 : ℂ)*Complex.mk x y+(A 1 1 : ℂ)) := by
    funext x
    first
    | rfl
    | simp [ModularGroup.smul_def, ModularGroup.num_apply, ModularGroup.denom_apply,
        A, tp11_torus_upper, tp13_fourierTorus]
    | simp [UpperHalfPlane.coe_smul, ModularGroup.num_apply, ModularGroup.denom_apply,
        A, tp11_torus_upper, tp13_fourierTorus]
  rw [he]
  have hc : Continuous (fun x : ℝ => Complex.mk x y) := by
    have he' : (fun x : ℝ => Complex.mk x y) = fun x : ℝ => (x : ℂ) + (y : ℂ)*Complex.I := by
      funext x
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    rw [he']
    fun_prop
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro x h
  have hi := congrArg Complex.im h
  simp [Complex.add_im, Complex.mul_im] at hi
  have hc0 : A 1 0 = 0 := hi.resolve_right (ne_of_gt hy)
  have hr := congrArg Complex.re h
  simp [Complex.add_re, Complex.mul_re, hc0] at hr
  have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    have hh : A.det = 1 := g.property
    simpa [Matrix.det_fin_two] using hh
  simp [hc0, hr] at hd

theorem tp13_signed_fourierTerm_continuous (p n : Measure ℝ)
    [IsFiniteMeasure p] [IsFiniteMeasure n] (Z : ℝ) (hZ : 0 ≤ Z)
    (hp : ∀ᵐ z ∂p, |z| ≤ Z) (hn : ∀ᵐ z ∂n, |z| ≤ Z)
    (hi : ∀ f : ℝ → ℝ, Continuous f → Integrable f p ∧ Integrable f n)
    (j J : ℤ) (y : ℝ) (hy : 0 < y) (i : tp11_primitiveClass) :
    Continuous (tp13_actualFourierTerm (fromMeasures p n Z hZ hp hn hi) j J y hy i) := by
  let w := fun x : ℝ => ((tp11_cosetRep i • tp11_torus_upper
    (tp13_fourierTorus y hy x) : ℍ) : ℂ)
  have hw : Continuous w := tp13_horizontal_modular_continuous _ y hy
  have hr : Continuous (fun x => (w x).re) := Complex.continuous_re.comp hw
  have hm : Continuous (fun x => (w x).im) := Complex.continuous_im.comp hw
  have he := (tp13_signedEval_expDifference_continuous p n Z hZ hp hn).comp hm
  have hs : Continuous (fun x : ℝ => tp12_spinPhase (-x) (J : ℝ)) := by
    unfold tp12_spinPhase
    fun_prop
  have ht : Continuous (fun x : ℝ => tp12_spinPhase (w x).re (j : ℝ)) := by
    unfold tp12_spinPhase
    fun_prop
  have hq : Continuous (fun x : ℝ => Real.sqrt (w x).im *
      signedEval p n (expDifference (w x).im)) := hm.sqrt.mul he
  have hqC := Complex.continuous_ofReal.comp hq
  have hh := hs.mul (hqC.mul ht)
  convert hh using 1
  funext x
  unfold tp13_actualFourierTerm cosetTerm rowTerm
  rw [tp13_rowPhase_eq_spinPhase]
  rfl

theorem tp13_signed_fourierTerm_integrable (p n : Measure ℝ)
    [IsFiniteMeasure p] [IsFiniteMeasure n] (Z : ℝ) (hZ : 0 ≤ Z)
    (hp : ∀ᵐ z ∂p, |z| ≤ Z) (hn : ∀ᵐ z ∂n, |z| ≤ Z)
    (hi : ∀ f : ℝ → ℝ, Continuous f → Integrable f p ∧ Integrable f n)
    (j J : ℤ) (y : ℝ) (hy : 0 < y) (i : tp11_primitiveClass) :
    IntegrableOn (tp13_actualFourierTerm (fromMeasures p n Z hZ hp hn hi) j J y hy i)
      (Ico 0 1) := by
  have hc : IntegrableOn
      (tp13_actualFourierTerm (fromMeasures p n Z hZ hp hn hi) j J y hy i)
      (Icc (0 : ℝ) 1) volume :=
    (tp13_signed_fourierTerm_continuous p n Z hZ hp hn hi j J y hy i).continuousOn.integrableOn_compact isCompact_Icc
  exact hc.mono_set Ico_subset_Icc_self

theorem tp13_signed_fourier_interchange (p n : Measure ℝ)
    [IsFiniteMeasure p] [IsFiniteMeasure n] (Z : ℝ) (hZ : 0 ≤ Z)
    (hp : ∀ᵐ z ∂p, |z| ≤ Z) (hn : ∀ᵐ z ∂n, |z| ≤ Z)
    (hi : ∀ f : ℝ → ℝ, Continuous f → Integrable f p ∧ Integrable f n)
    (j J : ℤ) (y : ℝ) (hy : 0 < y) :
    (∫ x in Ico (0 : ℝ) 1, ∑' i,
      tp13_actualFourierTerm (fromMeasures p n Z hZ hp hn hi) j J y hy i x) =
      ∑' i, ∫ x in Ico (0 : ℝ) 1,
        tp13_actualFourierTerm (fromMeasures p n Z hZ hp hn hi) j J y hy i x := by
  exact tp13_fourier_integral_interchange_of_integrable _ j J y hy
    (tp13_signed_fourierTerm_integrable p n Z hZ hp hn hi j J y hy)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
theorem tp12b_scalarLatticeThermal_integrable
    (y : ℝ) (hy : 0 < y) :
    Integrable
      (fun v => tp12b_fullLatticeContinuousDensity 0 v *
        tp12b_thermalKernel 0 y v)
      (volume.restrict (Ioi (0 : ℝ))) := by
  have hi := integrable_tsum
    (tp12b_scalarCompletionThermal_integrable y hy)
    (tp12b_scalarCompletion_integral_norm_summable y hy)
  have he :
      (fun v : ℝ =>
        ∑' n : ℕ, tp12b_scalarCompletionDensity n v *
          Real.exp (-2 * Real.pi * y * v^2)) =
      (fun v => tp12b_fullLatticeContinuousDensity 0 v *
        tp12b_thermalKernel 0 y v) := by
    funext v
    rw [tsum_mul_right]
    simp [tp12b_scalarDensityTotal,
      tp12b_fullLatticeContinuousDensity,
      tp12b_thermalKernel, tp12b_completionEnergy]
  rw [he] at hi
  exact hi
theorem tp12b_scalarFillerThermal_integrable
    (y : ℝ) (hy : 0 < y) :
    Integrable
      (fun v => tp12b_fillerContinuousDensity 0 v *
        tp12b_thermalKernel 0 y v)
      (volume.restrict (Ioi (0 : ℝ))) := by
  have hl := tp12b_scalarLatticeThermal_integrable y hy
  have hc := tp12b_thermalKernel_integrable 0 y hy
  have he :
      (fun v => tp12b_fillerContinuousDensity 0 v *
        tp12b_thermalKernel 0 y v) =
      (fun v => tp12b_fullLatticeContinuousDensity 0 v *
        tp12b_thermalKernel 0 y v +
        (2 * Real.sqrt 2) *
          tp12b_thermalKernel 0 y v) := by
    funext v
    simp only [tp12b_fillerContinuousDensity,
      if_pos rfl, if_true]
    ring
  rw [he]
  exact hl.add (hc.const_mul _)
theorem tp12b_fillerThermal_integrable
    (J : ℤ) (y : ℝ) (hy : 0 < y) :
    Integrable
      (fun v => tp12b_fillerContinuousDensity J v *
        tp12b_thermalKernel J y v)
      (volume.restrict (Ioi (0 : ℝ))) := by
  by_cases hJ : J = 0
  · subst J
    exact tp12b_scalarFillerThermal_integrable y hy
  · exact tp12b_nonzeroFillerThermal_integrable J hJ y hy
theorem tp12b_fillerThermal_scalar_unconditional
    (y : ℝ) (hy : 0 < y) :
    Real.sqrt y * tp12b_completeFillerThermal 0 y =
      Real.sqrt y *
        (1 + ∫ r : ℝ,
          tp12b_radiusGaussianWeight r *
            tp12b_allSpinNonzeroVectorPartition 0 y r)
        + 1 := by
  exact tp12b_fillerThermal_scalar y hy
    (tp12b_scalarLatticeThermal_integrable y hy)
    (tp12b_thermalKernel_integrable 0 y hy)
end
end WP14.Terminal
 namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
theorem tp12b_seed_gaussian_bound
    (B t v : ℝ) (ht : 0 < t) :
    B*v ≤ (t/2)*v^2 + B^2/(2*t) := by
  have h : B*v - (t/2)*v^2 ≤ B^2/(2*t) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*t)).2
    nlinarith only [sq_nonneg (t*v-B)]
  linarith
theorem tp12b_seed_exp_domination
    (B t q v : ℝ)
    (ht : 0 < t) (hq : 0 ≤ q) :
    Real.exp (B*(Real.sqrt q+v)) *
      Real.exp (-t*(q+v^2)) ≤
    Real.exp (B*Real.sqrt q+B^2/(2*t)) *
      Real.exp (-(t/2)*v^2) := by
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := tp12b_seed_gaussian_bound B t v ht
  have hq' := mul_nonneg ht.le hq
  nlinarith only [h, hq']
theorem tp12b_seed_linear_gaussian_domination
    (A B t q v : ℝ)
    (hA : 0 ≤ A)
    (ht : 0 < t)
    (hq : 0 ≤ q)
    (hv : 0 ≤ v) :
    A*(Real.sqrt q+v) *
      Real.exp (B*(Real.sqrt q+v)) *
      Real.exp (-t*(q+v^2)) ≤
    (A*Real.exp (B*Real.sqrt q+B^2/(2*t))) *
      ((Real.sqrt q+v)*Real.exp (-(t/2)*v^2)) := by
  have hc : 0 ≤ A*(Real.sqrt q+v) :=
    mul_nonneg hA
      (add_nonneg (Real.sqrt_nonneg q) hv)
  calc
    _ = (A*(Real.sqrt q+v)) *
        (Real.exp (B*(Real.sqrt q+v)) *
          Real.exp (-t*(q+v^2))) := by ring
    _ ≤ (A*(Real.sqrt q+v)) *
        (Real.exp (B*Real.sqrt q+B^2/(2*t)) *
          Real.exp (-(t/2)*v^2)) :=
      mul_le_mul_of_nonneg_left
        (tp12b_seed_exp_domination B t q v ht hq) hc
    _ = _ := by ring
end
end WP14.Terminal
 namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

theorem tp12b_physicalChiral_output_measurable (z m : ℝ) :
    Measurable (fun E : ℝ => tp12b_physicalChiral z E m) := by
  unfold tp12b_physicalChiral tp12b_chiralFactor
  split <;> fun_prop

theorem tp12b_physicalBalanced_output_measurable (z j J m : ℝ) :
    Measurable (fun E : ℝ => tp12b_physicalBalanced z j E J m) := by
  unfold tp12b_physicalBalanced
  exact (((tp12b_physicalChiral_output_measurable (z+j) m).comp
    (measurable_id.add measurable_const)).mul
    ((tp12b_physicalChiral_output_measurable (z-j) m).comp
    (measurable_id.sub measurable_const))).sub measurable_const

theorem tp12b_allImages_output_measurable (z : ℝ) (j J : ℤ) :
    Measurable (fun E : ℝ => tp12b_allImages z E j J) := by
  unfold tp12b_allImages
  apply measurable_tsum
  intro n
  exact measurable_const.mul (tp12b_physicalBalanced_output_measurable z j J _)

theorem tp12b_balancingImage_output_measurable (j J : ℤ) :
    Measurable (fun E : ℝ => tp12b_balancingImage E j J) := by
  have hm : Measurable (fun p : ℝ × ℝ => tp12b_balancingDensity p.2 *
      tp12b_allImages (|(j : ℝ)|+p.2^2) p.1 j J) := by
    apply Measurable.mul
    · unfold tp12b_balancingDensity
      fun_prop
    · unfold tp12b_allImages
      apply measurable_tsum
      intro n
      apply measurable_const.mul
      unfold tp12b_physicalBalanced tp12b_physicalChiral tp12b_chiralFactor
      have hp (p : ℝ × ℝ) : ¬ (|(j : ℝ)|+p.2^2+(j : ℝ) < 0) := by
        linarith [neg_le_abs (j : ℝ), sq_nonneg p.2]
      have hn (p : ℝ × ℝ) : ¬ (|(j : ℝ)|+p.2^2-(j : ℝ) < 0) := by
        linarith [le_abs_self (j : ℝ), sq_nonneg p.2]
      simp only [hp, hn, decide_false, Bool.false_eq_true, if_false]
      fun_prop
  unfold tp12b_balancingImage
  simp only [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  exact hm.integral_prod_right

theorem tp12b_actualSeedRho_output_measurable (atoms : List TP12BDiscreteAtom) (J : ℤ) :
    Measurable (fun E : ℝ => tp12b_actualSeedRho atoms J E) := by
  induction atoms with
  | nil => simpa [tp12b_actualSeedRho] using (measurable_const : Measurable (fun _ : ℝ => (0 : ℝ)))
  | cons p ps ih =>
    simpa only [tp12b_actualSeedRho_cons] using
      (measurable_const.mul ((tp12b_allImages_output_measurable p.energy p.J J).sub
        (tp12b_balancingImage_output_measurable p.J J))).add ih

theorem tp12b_actualSeedRho_ordinary_measurable (atoms : List TP12BDiscreteAtom) (J : ℤ) :
    Measurable (fun v : ℝ => tp12b_relativeToOrdinary J v
      (tp12b_actualSeedRho atoms J (tp12b_completionEnergy J v))) := by
  have he : Measurable (tp12b_completionEnergy J) := by
    unfold tp12b_completionEnergy
    fun_prop
  have hm := (tp12b_actualSeedRho_output_measurable atoms J).comp he
  unfold tp12b_relativeToOrdinary
  exact (measurable_const.mul hm).div (by fun_prop)

theorem tp12b_completionEnergy_bounds (J : ℤ) (v : ℝ) (hv : 0 < v) :
    let E := tp12b_completionEnergy J v
    let D := Real.sqrt (2*|(J : ℝ)|+v^2)
    0 < D ∧ 0 ≤ E+(J : ℝ) ∧ 0 ≤ E-(J : ℝ) ∧ E ≤ D^2 ∧
    Real.sqrt (E+(J : ℝ)) ≤ D ∧ Real.sqrt (E-(J : ℝ)) ≤ D ∧
    D ≤ Real.sqrt (2*|(J : ℝ)|)+v := by
  dsimp [tp12b_completionEnergy]
  have hq := abs_nonneg (J : ℝ)
  have hp := neg_le_abs (J : ℝ)
  have hn := le_abs_self (J : ℝ)
  have hd := Real.sq_sqrt (show 0 ≤ 2*|(J : ℝ)|+v^2 by positivity)
  have hs := Real.sq_sqrt (show 0 ≤ 2*|(J : ℝ)| by positivity)
  refine ⟨by positivity, by linarith [sq_nonneg v], by linarith [sq_nonneg v], ?_, ?_, ?_, ?_⟩
  · linarith
  · apply Real.sqrt_le_sqrt; linarith
  · apply Real.sqrt_le_sqrt; linarith
  · nlinarith [Real.sqrt_nonneg (2*|(J : ℝ)|+v^2), Real.sqrt_nonneg (2*|(J : ℝ)|), mul_nonneg (Real.sqrt_nonneg (2*|(J : ℝ)|)) hv.le]

theorem tp12b_singleBalancedImage_ordinary_growth (z : ℝ) (j J : ℤ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ v : ℝ, 0 < v →
      |tp12b_relativeToOrdinary J v (tp12b_allImages z (tp12b_completionEnergy J v) j J -
        tp12b_balancingImage (tp12b_completionEnergy J v) j J)| ≤
      A*(Real.sqrt (2*|(J : ℝ)|)+v)*Real.exp (B*v) := by
  let C := |z+(j : ℝ)|+|z-(j : ℝ)|
  let S := ∑' n : ℕ, 1/((n : ℝ)+1)^2
  let B := 4*Real.pi*Real.sqrt C
  let Q := Real.sqrt (2*|(J : ℝ)|)
  let L := 8*Real.pi^2*C*S
  let R := 8*Real.pi^2*(2*|(j : ℝ)|+4)*S
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hS : 0 ≤ S := tsum_nonneg (fun n => by positivity)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hc₁ : |z+(j : ℝ)| ≤ C := by dsimp [C]; linarith [abs_nonneg (z-(j : ℝ))]
  have hc₂ : |z-(j : ℝ)| ≤ C := by dsimp [C]; linarith [abs_nonneg (z+(j : ℝ))]
  refine ⟨2*(L*Real.exp (B*Q)+R), B, by positivity, hB, ?_⟩
  intro v hv
  let E := tp12b_completionEnergy J v
  let D := Real.sqrt (2*|(J : ℝ)|+v^2)
  obtain ⟨hD,hp,hn,hED,hsp,hsn,hDQ⟩ := tp12b_completionEnergy_bounds J v hv
  have hE : 0 ≤ E := by dsimp [E,tp12b_completionEnergy]; positivity
  have hi := (tp12b_concrete_tail_bound z E C C j J 0 hp hn hc₁ hc₂ hC
    (le_trans (neg_le_abs _) hc₁) (le_trans (neg_le_abs _) hc₂)).2.2
  have hi' : |tp12b_allImages z E j J| ≤ L*E*Real.exp (2*Real.pi*Real.sqrt C*(Real.sqrt (E+(J : ℝ))+Real.sqrt (E-(J : ℝ)))) := by
    simpa [tp12b_allImages,L,S,mul_assoc,mul_left_comm,mul_comm] using hi
  have hb' : |tp12b_balancingImage E j J| ≤ R*E := by
    simpa [R,S,mul_assoc,mul_left_comm,mul_comm] using tp12b_balancing_integrated_physical E j J hp hn
  have hx : 2*Real.pi*Real.sqrt C*(Real.sqrt (E+(J : ℝ))+Real.sqrt (E-(J : ℝ))) ≤ B*(Q+v) := by
    have hh : Real.sqrt (E+(J : ℝ))+Real.sqrt (E-(J : ℝ)) ≤ 2*(Q+v) := by linarith
    dsimp [B]
    nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*Real.pi*Real.sqrt C by positivity)]
  have hi'' := hi'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) (mul_nonneg hL hE))
  have he : 1 ≤ Real.exp (B*v) := by simpa using Real.exp_le_exp.mpr (mul_nonneg hB hv.le)
  have hdiv : E/D ≤ Q+v := by
    apply le_trans _ hDQ
    apply (div_le_iff₀ hD).2
    simpa [pow_two] using hED
  change |2*(tp12b_allImages z E j J-tp12b_balancingImage E j J)/D| ≤ _
  rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos hD]
  have hs := (abs_sub _ _).trans (add_le_add hi'' hb')
  calc
    _ ≤ 2*(L*E*Real.exp (B*(Q+v))+R*E)/D := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) hD.le
    _ = 2*(L*Real.exp (B*Q)*Real.exp (B*v)+R)*(E/D) := by rw [mul_add,Real.exp_add]; ring
    _ ≤ 2*(L*Real.exp (B*Q)*Real.exp (B*v)+R)*(Q+v) := mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ ≤ 2*(L*Real.exp (B*Q)+R)*(Q+v)*Real.exp (B*v) := by
      have hh := mul_le_mul_of_nonneg_left he hR
      have hh' := mul_le_mul_of_nonneg_right hh (show 0 ≤ 2*(Q+v) by dsimp [Q]; positivity)
      nlinarith

theorem tp12b_actualSeedRho_ordinary_growth (atoms : List TP12BDiscreteAtom) (J : ℤ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ v : ℝ, 0 < v →
      |tp12b_relativeToOrdinary J v (tp12b_actualSeedRho atoms J (tp12b_completionEnergy J v))| ≤
      A*(Real.sqrt (2*|(J : ℝ)|)+v)*Real.exp (B*v) := by
  induction atoms with
  | nil => exact ⟨0,0,le_rfl,le_rfl,fun v hv => by simp [tp12b_actualSeedRho,tp12b_relativeToOrdinary]⟩
  | cons p ps ih =>
    obtain ⟨A,B,hA,hB,h₁⟩ := tp12b_singleBalancedImage_ordinary_growth p.energy p.J J
    obtain ⟨C,D,hC,hD,h₂⟩ := ih
    refine ⟨|(p.coefficient : ℝ)|*A+C,max B D,by positivity,le_trans hB (le_max_left _ _),?_⟩
    intro v hv
    let Q := Real.sqrt (2*|(J : ℝ)|)+v
    have hQ : 0 ≤ Q := by dsimp [Q]; positivity
    have he₁ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left B D) hv.le)
    have he₂ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right B D) hv.le)
    rw [tp12b_actualSeedRho_cons]
    have he : ∀ x y c : ℝ, tp12b_relativeToOrdinary J v (c*x+y) = c*tp12b_relativeToOrdinary J v x+tp12b_relativeToOrdinary J v y := by
      intros; unfold tp12b_relativeToOrdinary; ring
    rw [he]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul]
    calc
      _ ≤ |(p.coefficient : ℝ)|*(A*Q*Real.exp (B*v))+C*Q*Real.exp (D*v) := add_le_add (mul_le_mul_of_nonneg_left (h₁ v hv) (abs_nonneg _)) (h₂ v hv)
      _ ≤ |(p.coefficient : ℝ)|*(A*Q*Real.exp (max B D*v))+C*Q*Real.exp (max B D*v) := add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he₁ (mul_nonneg hA hQ)) (abs_nonneg _)) (mul_le_mul_of_nonneg_left he₂ (mul_nonneg hC hQ))
      _ = _ := by dsimp [Q]; ring

theorem tp12b_actualOrdinarySeed_integrable (atoms : List TP12BDiscreteAtom) (J : ℤ) (y : ℝ) (hy : 0 < y) :
    Integrable (fun v => tp12b_actualOrdinarySeed atoms J v * tp12b_thermalKernel J y v) (volume.restrict (Ioi (0 : ℝ))) := by
  obtain ⟨A,B,hA,hB,hgrowth⟩ := tp12b_actualSeedRho_ordinary_growth atoms J
  let t := 2*Real.pi*y
  let Q := Real.sqrt (2*|(J : ℝ)|)
  let M := A*Real.exp (B^2/(2*t))*(Q+1+4/t)
  have ht : 0 < t := by dsimp [t]; positivity
  have hQ : 0 ≤ Q := Real.sqrt_nonneg _
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hm := tp12b_actualSeedRho_ordinary_measurable atoms J
  have hk : Measurable (tp12b_thermalKernel J y) := by unfold tp12b_thermalKernel tp12b_completionEnergy; fun_prop
  have hmajor : Integrable (fun v : ℝ => M*Real.exp (-(t/4)*v^2)) (volume.restrict (Ioi (0 : ℝ))) :=
    ((integrable_exp_neg_mul_sq (show 0 < t/4 by positivity)).const_mul M).restrict
  have hi : Integrable (fun v => tp12b_relativeToOrdinary J v (tp12b_actualSeedRho atoms J (tp12b_completionEnergy J v))*tp12b_thermalKernel J y v) (volume.restrict (Ioi (0 : ℝ))) := by
    apply hmajor.mono' (hm.mul hk).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with v hv
    have hv' : 0 < v := hv
    have hker : 0 ≤ tp12b_thermalKernel J y v := by unfold tp12b_thermalKernel; positivity
    have hku : tp12b_thermalKernel J y v ≤ Real.exp (-t*v^2) := by
      unfold tp12b_thermalKernel tp12b_completionEnergy
      apply Real.exp_le_exp.mpr
      dsimp [t]
      nlinarith [mul_nonneg (show 0 ≤ 2*Real.pi*y by positivity) (abs_nonneg (J : ℝ))]
    have hyoung := tp12b_seed_gaussian_bound B t v ht
    have hex : Real.exp (B*v)*Real.exp (-t*v^2) ≤ Real.exp (B^2/(2*t))*Real.exp (-(t/2)*v^2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith
    let x := (t/4)*v^2
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have hxe : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have he : 1 ≤ Real.exp x := by simpa using Real.exp_le_exp.mpr hx
    have hs : (4/t)*x = v^2 := by dsimp [x]; field_simp; <;> ring
    have hv2 : v ≤ 1+v^2 := by nlinarith [sq_nonneg (v-1)]
    have hlin : Q+v ≤ (Q+1+4/t)*Real.exp x := by
      have h₁ := mul_le_mul_of_nonneg_left he (show 0 ≤ Q+1 by positivity)
      have h₂ := mul_le_mul_of_nonneg_left hxe (show 0 ≤ 4/t by positivity)
      rw [hs] at h₂
      nlinarith
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hker]
    calc
      _ ≤ A*(Q+v)*Real.exp (B*v)*tp12b_thermalKernel J y v := mul_le_mul_of_nonneg_right (hgrowth v hv') hker
      _ ≤ A*(Q+v)*Real.exp (B*v)*Real.exp (-t*v^2) := mul_le_mul_of_nonneg_left hku (by positivity)
      _ = A*(Q+v)*(Real.exp (B*v)*Real.exp (-t*v^2)) := by ring
      _ ≤ A*(Q+v)*(Real.exp (B^2/(2*t))*Real.exp (-(t/2)*v^2)) := mul_le_mul_of_nonneg_left hex (by positivity)
      _ = (A*Real.exp (B^2/(2*t)))*(Q+v)*Real.exp (-(t/2)*v^2) := by ring
      _ ≤ (A*Real.exp (B^2/(2*t)))*((Q+1+4/t)*Real.exp x)*Real.exp (-(t/2)*v^2) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlin (by positivity)) (Real.exp_nonneg _)
      _ = M*Real.exp (-(t/4)*v^2) := by
        dsimp [M]
        rw [show x + -(t/2)*v^2 = -(t/4)*v^2 by dsimp [x]; ring, Real.exp_add]
        ring
  have hb : Integrable (fun v => tp12b_signedBalanceRay J atoms v*tp12b_thermalKernel J y v) (volume.restrict (Ioi (0 : ℝ))) := by
    simpa only [tp12b_thermalKernel,tp12b_completionEnergy] using (tp12b_balanceThermal_integrable J y hy atoms).restrict
  unfold tp12b_actualOrdinarySeed tp12b_ordinarySeedDensity
  simpa only [add_mul] using hi.add hb
end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
theorem tp12b_actualSeedRho_explicit
    (atoms : List TP12BDiscreteAtom)
    (J : ℤ) (E : ℝ) :
    tp12b_actualSeedRho atoms J E =
      (atoms.map (fun p =>
        (p.coefficient : ℝ) *
          tp12b_allImages p.energy E p.J J)).sum -
      (atoms.map (fun p =>
        (p.coefficient : ℝ) *
          tp12b_balancingImage E p.J J)).sum := by
  induction atoms with
  | nil =>
      simp [tp12b_actualSeedRho]
  | cons p ps ih =>
      rw [tp12b_actualSeedRho_cons, ih]
      simp only [List.map_cons, List.sum_cons]
      ring
theorem tp12b_actualOrdinarySeed_explicit
    (atoms : List TP12BDiscreteAtom)
    (J : ℤ) (v : ℝ) :
    tp12b_actualOrdinarySeed atoms J v =
      2 * tp12b_actualSeedRho atoms J
        (|(J : ℝ)| + v^2) /
          Real.sqrt (2 * |(J : ℝ)| + v^2) -
      tp12b_signedSpinMass J atoms *
        tp12b_balanceRayDensity v := by
  unfold tp12b_actualOrdinarySeed
    tp12b_ordinarySeedDensity
    tp12b_relativeToOrdinary
    tp12b_completionEnergy
    tp12b_signedBalanceRay
  ring
theorem tp12b_actualBackground_explicit
    (a : ℝ) (K : ℕ)
    (seed : List TP12BPhysicalPrimary)
    (J : ℤ) (v : ℝ) :
    tp12b_actualBackground a K seed J v =
      2 * tp12b_actualSeedRho
        (tp12b_prescribedDiscreteAtoms a seed) J
        (|(J : ℝ)| + v^2) /
          Real.sqrt (2 * |(J : ℝ)| + v^2) -
      tp12b_signedSpinMass J
        (tp12b_prescribedDiscreteAtoms a seed) *
          tp12b_balanceRayDensity v +
      (K : ℝ) *
        (tp12b_fullLatticeContinuousDensity J v +
          (if J = 0 then 2 * Real.sqrt 2 else 0)) := by
  rw [tp12b_actualBackground_formula,
      tp12b_actualOrdinarySeed_explicit]
  rfl
end
end WP14.Terminal
 namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
theorem tp12b_actualBackground_integrable
    (a : ℝ) (K : ℕ)
    (seed : List TP12BPhysicalPrimary)
    (J : ℤ) (y : ℝ) (hy : 0 < y) :
    Integrable
      (fun v => tp12b_actualBackground a K seed J v *
        tp12b_thermalKernel J y v)
      (volume.restrict (Ioi (0 : ℝ))) := by
  unfold tp12b_actualBackground
  exact tp12b_backgroundContinuous_integrable
    K
    (tp12b_prescribedDiscreteAtoms a seed)
    (tp12b_actualSeedRho
      (tp12b_prescribedDiscreteAtoms a seed))
    J y
    (tp12b_actualOrdinarySeed_integrable
      (tp12b_prescribedDiscreteAtoms a seed) J y hy)
    (tp12b_fillerThermal_integrable J y hy)
def tp12b_actualSeedThermal
    (a : ℝ)
    (seed : List TP12BPhysicalPrimary)
    (J : ℤ) (y : ℝ) : ℝ :=
  tp12b_completeSeedThermal
    (tp12b_prescribedDiscreteAtoms a seed)
    (tp12b_actualSeedRho
      (tp12b_prescribedDiscreteAtoms a seed))
    J y
def tp12b_actualBackgroundThermal
    (a : ℝ) (K : ℕ)
    (seed : List TP12BPhysicalPrimary)
    (J : ℤ) (y : ℝ) : ℝ :=
  tp12b_completeBackgroundThermal
    K
    (tp12b_prescribedDiscreteAtoms a seed)
    (tp12b_actualSeedRho
      (tp12b_prescribedDiscreteAtoms a seed))
    J y
theorem tp12b_actualBackgroundThermal_decomposition
    (a : ℝ) (K : ℕ)
    (seed : List TP12BPhysicalPrimary)
    (J : ℤ) (y : ℝ) (hy : 0 < y) :
    tp12b_actualBackgroundThermal a K seed J y =
      tp12b_actualSeedThermal a seed J y +
        (K : ℝ) * tp12b_completeFillerThermal J y := by
  unfold tp12b_actualBackgroundThermal
    tp12b_actualSeedThermal
  exact tp12b_completeBackground_decomposition
    K
    (tp12b_prescribedDiscreteAtoms a seed)
    (tp12b_actualSeedRho
      (tp12b_prescribedDiscreteAtoms a seed))
    J y
    (tp12b_actualOrdinarySeed_integrable
      (tp12b_prescribedDiscreteAtoms a seed) J y hy)
    (tp12b_fillerThermal_integrable J y hy)
theorem tp12b_actualBackground_discrete_exact
    (a : ℝ) (K : ℕ)
    (seed : List TP12BPhysicalPrimary)
    (J : ℤ) (y : ℝ) :
    tp12b_discreteThermal J y
      (tp12b_backgroundDiscreteAtoms K
        (tp12b_prescribedDiscreteAtoms a seed)) =
      tp12b_discreteThermal J y
        (tp12b_signedVacuumAtoms a) +
      tp12b_discreteThermal J y
        (seed.map (tp12b_physicalSeedAtom a)) +
      (K : ℝ) * (if J = 0 then 1 else 0) := by
  exact tp12b_step5_discrete_preservation
    a K seed J y
theorem tp12b_actualBackground_no_atom
    (a : ℝ) (K : ℕ)
    (seed : List TP12BPhysicalPrimary)
    (J : ℤ) (v : ℝ) :
    (∫ u in ({v} : Set ℝ),
      tp12b_actualBackground a K seed J u) = 0 := by
  unfold tp12b_actualBackground
  exact tp12b_step5_continuous_no_atoms
    a K seed
    (tp12b_actualSeedRho
      (tp12b_prescribedDiscreteAtoms a seed))
    J v
/-- Terminal physical background assembly for Step 5.
    All thermal integrability obligations are discharged
    by previously established theorems. -/
theorem tp12b_step5_background_certificate
    (a : ℝ) (K : ℕ)
    (seed : List TP12BPhysicalPrimary) :
    (∀ J : ℤ, ∀ v : ℝ,
      tp12b_actualBackground a K seed J v =
        tp12b_actualOrdinarySeed
          (tp12b_prescribedDiscreteAtoms a seed) J v +
        (K : ℝ) * tp12b_fillerContinuousDensity J v)
    ∧
    (∀ J : ℤ, ∀ y : ℝ, 0 < y →
      Integrable
        (fun v => tp12b_actualBackground a K seed J v *
          tp12b_thermalKernel J y v)
        (volume.restrict (Ioi (0 : ℝ))))
    ∧
    (∀ J : ℤ, ∀ y : ℝ, 0 < y →
      tp12b_actualBackgroundThermal a K seed J y =
        tp12b_actualSeedThermal a seed J y +
        (K : ℝ) * tp12b_completeFillerThermal J y)
    ∧
    (∀ J : ℤ, ∀ y : ℝ,
      tp12b_discreteThermal J y
        (tp12b_backgroundDiscreteAtoms K
          (tp12b_prescribedDiscreteAtoms a seed)) =
        tp12b_discreteThermal J y
          (tp12b_signedVacuumAtoms a) +
        tp12b_discreteThermal J y
          (seed.map (tp12b_physicalSeedAtom a)) +
        (K : ℝ) * (if J = 0 then 1 else 0))
    ∧
    (tp12b_thresholdMultiplicity K 0 = K)
    ∧
    (∀ J : ℤ, J ≠ 0 →
      tp12b_thresholdMultiplicity K J = 0)
    ∧
    (∀ J : ℤ, ∀ v : ℝ,
      (∫ u in ({v} : Set ℝ),
        tp12b_actualBackground a K seed J u) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro J v
    exact tp12b_actualBackground_formula a K seed J v
  · intro J y hy
    exact tp12b_actualBackground_integrable
      a K seed J y hy
  · intro J y hy
    exact tp12b_actualBackgroundThermal_decomposition
      a K seed J y hy
  · intro J y
    exact tp12b_actualBackground_discrete_exact
      a K seed J y
  · exact (tp12b_step5_threshold_exact K).1
  · exact (tp12b_step5_threshold_exact K).2
  · intro J v
    exact tp12b_actualBackground_no_atom
      a K seed J v
end
end WP14.Terminal


namespace WP14.Terminal

noncomputable section

open MeasureTheory Set

def tp12b_imageTerm
    (z E : ℝ) (j J : ℤ) (n : ℕ) : ℝ :=
  2 * tp12b_kloosterman J j (n+1) /
    ((n : ℝ)+1) *
  tp12b_physicalBalanced z (j : ℝ)
    E (J : ℝ) ((n : ℝ)+1)

theorem tp12b_allImages_eq_tsum_imageTerm
    (z E : ℝ) (j J : ℤ) :
    tp12b_allImages z E j J =
      ∑' n : ℕ, tp12b_imageTerm z E j J n := by
  simp [tp12b_allImages, tp12b_imageTerm]

def tp12b_balancingImageTerm
    (E : ℝ) (j J : ℤ) (n : ℕ) : ℝ :=
  ∫ u in (1 : ℝ)..2,
    tp12b_balancingDensity u *
      tp12b_imageTerm
        (|(j : ℝ)|+u^2) E j J n

theorem tp12b_balancingImageTerm_pointwise_bound
    (E : ℝ) (j J : ℤ) (n : ℕ)
    (u : ℝ)
    (hu : u ∈ Icc (1 : ℝ) 2)
    (hp : 0 ≤ E+(J : ℝ))
    (hn : 0 ≤ E-(J : ℝ)) :
    |tp12b_imageTerm
        (|(j : ℝ)|+u^2) E j J n| ≤
      (8*Real.pi^2*(2*|(j : ℝ)|+4)*E) *
        (1/((n : ℝ)+1)^2) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ :=
    tp12b_balancing_input_budget j u hu.1 hu.2
  have hS :
      |tp12b_kloosterman J j (n+1)| ≤
        (n : ℝ)+1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      tp12b_kloosterman_bound J j (n+1)
  have h :=
    tp12b_weighted_image_bound
      (|(j : ℝ)|+u^2) (j : ℝ) E (J : ℝ)
      ((n : ℝ)+1) 1
      (2*|(j : ℝ)|+4) 0
      (tp12b_kloosterman J j (n+1))
      (by norm_num)
      (by
        have hn₀ : 0 ≤ (n : ℝ) := by positivity
        linarith)
      hp hn h₃ h₄ (le_refl 0)
      (by linarith) (by linarith) hS
  simpa [tp12b_imageTerm, div_eq_mul_inv,
    mul_assoc] using h

theorem tp12b_balancingImageTerm_continuous
    (E : ℝ) (j J : ℤ) (n : ℕ) :
    Continuous (fun u : ℝ =>
      tp12b_balancingDensity u *
        tp12b_imageTerm
          (|(j : ℝ)|+u^2) E j J n) := by
  have hp : ∀ u : ℝ,
      ¬ (|(j : ℝ)|+u^2+(j : ℝ) < 0) := by
    intro u
    linarith [sq_nonneg u, neg_abs_le (j : ℝ)]
  have hn : ∀ u : ℝ,
      ¬ (|(j : ℝ)|+u^2-(j : ℝ) < 0) := by
    intro u
    linarith [sq_nonneg u, le_abs_self (j : ℝ)]
  unfold tp12b_balancingDensity
    tp12b_imageTerm tp12b_physicalBalanced
    tp12b_physicalChiral tp12b_chiralFactor
  simp only [hp, hn, decide_false,
    Bool.false_eq_true, if_false]
  fun_prop

theorem tp12b_balancingImageTerm_integrable
    (E : ℝ) (j J : ℤ) (n : ℕ) :
    Integrable
      (fun u : ℝ =>
        tp12b_balancingDensity u *
          tp12b_imageTerm
            (|(j : ℝ)|+u^2) E j J n)
      (volume.restrict (Ioc (1 : ℝ) 2)) := by
  have h :=
    (tp12b_balancingImageTerm_continuous
      E j J n).intervalIntegrable
        (μ := volume) 1 2
  exact h.1

theorem tp12b_balancingImageTerm_integral_norm_bound
    (E : ℝ) (j J : ℤ) (n : ℕ)
    (hp : 0 ≤ E+(J : ℝ))
    (hn : 0 ≤ E-(J : ℝ)) :
    (∫ u in Ioc (1 : ℝ) 2,
      ‖tp12b_balancingDensity u *
        tp12b_imageTerm
          (|(j : ℝ)|+u^2) E j J n‖) ≤
      (8*Real.pi^2*(2*|(j : ℝ)|+4)*E) *
        (1/((n : ℝ)+1)^2) := by
  let M :=
    (8*Real.pi^2*(2*|(j : ℝ)|+4)*E) *
      (1/((n : ℝ)+1)^2)
  let f := fun u : ℝ =>
    tp12b_balancingDensity u *
      tp12b_imageTerm
        (|(j : ℝ)|+u^2) E j J n
  have hf : IntervalIntegrable f volume 1 2 :=
    (tp12b_balancingImageTerm_continuous
      E j J n).intervalIntegrable _ _
  have hc : Continuous tp12b_balancingDensity := by
    unfold tp12b_balancingDensity
    fun_prop
  have hg : IntervalIntegrable
      (fun u => M*tp12b_balancingDensity u)
      volume 1 2 :=
    (continuous_const.mul hc).intervalIntegrable _ _
  have hb : ∀ u ∈ Icc (1 : ℝ) 2,
      |f u| ≤ M*tp12b_balancingDensity u := by
    intro u hu
    dsimp [f]
    rw [abs_mul, abs_of_nonneg
      (tp12b_balancingDensity_nonneg u hu)]
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left
      (tp12b_balancingImageTerm_pointwise_bound
        E j J n u hu hp hn)
      (tp12b_balancingDensity_nonneg u hu)
  have hle :=
    intervalIntegral.integral_mono_on
      (by norm_num : (1 : ℝ) ≤ 2)
      hf.abs hg hb
  rw [intervalIntegral.integral_const_mul,
      tp12b_balancingDensity_integral,
      mul_one] at hle
  rw [intervalIntegral.integral_of_le
    (by norm_num : (1 : ℝ) ≤ 2)] at hle
  simpa only [Real.norm_eq_abs, f, M] using hle

theorem tp12b_balancingImageTerm_integral_norm_summable
    (E : ℝ) (j J : ℤ)
    (hp : 0 ≤ E+(J : ℝ))
    (hn : 0 ≤ E-(J : ℝ)) :
    Summable (fun n : ℕ =>
      ∫ u in Ioc (1 : ℝ) 2,
        ‖tp12b_balancingDensity u *
          tp12b_imageTerm
            (|(j : ℝ)|+u^2) E j J n‖) := by
  let M := 8*Real.pi^2*(2*|(j : ℝ)|+4)*E
  have hs :
      Summable (fun n : ℕ =>
        M*(1/((n : ℝ)+1)^2)) := by
    simpa only [Nat.cast_zero, add_zero] using
      (tp12b_tail_inverse_square_summable 0).mul_left M
  apply Summable.of_nonneg_of_le
    (fun n => integral_nonneg
      (fun u => norm_nonneg _))
    _ hs
  intro n
  exact tp12b_balancingImageTerm_integral_norm_bound
    E j J n hp hn

/-- Absolute integral-series interchange for the actual
    compact balancing subtraction. -/
theorem tp12b_balancingImage_tsum
    (E : ℝ) (j J : ℤ)
    (hp : 0 ≤ E+(J : ℝ))
    (hn : 0 ≤ E-(J : ℝ)) :
    tp12b_balancingImage E j J =
      ∑' n : ℕ, tp12b_balancingImageTerm E j J n := by
  let f := fun (n : ℕ) (u : ℝ) =>
    tp12b_balancingDensity u *
      tp12b_imageTerm
        (|(j : ℝ)|+u^2) E j J n
  have hi : ∀ n,
      Integrable (f n)
        (volume.restrict (Ioc (1 : ℝ) 2)) :=
    tp12b_balancingImageTerm_integrable E j J
  have hs :
      Summable (fun n : ℕ =>
        ∫ u in Ioc (1 : ℝ) 2, ‖f n u‖) :=
    tp12b_balancingImageTerm_integral_norm_summable
      E j J hp hn
  have hinterchange :=
    integral_tsum_of_summable_integral_norm hi hs
  have he : ∀ u : ℝ,
      (∑' n : ℕ, f n u) =
        tp12b_balancingDensity u *
          tp12b_allImages
            (|(j : ℝ)|+u^2) E j J := by
    intro u
    dsimp [f]
    rw [tsum_mul_left,
        tp12b_allImages_eq_tsum_imageTerm]
  unfold tp12b_balancingImage
  rw [intervalIntegral.integral_of_le
    (by norm_num : (1 : ℝ) ≤ 2)]
  calc
    _ = ∫ u in Ioc (1 : ℝ) 2,
          ∑' n : ℕ, f n u := by
      apply integral_congr_ae
      filter_upwards [] with u
      exact (he u).symm
    _ = ∑' n : ℕ,
          ∫ u in Ioc (1 : ℝ) 2, f n u :=
      hinterchange
    _ = _ := by
      apply tsum_congr
      intro n
      unfold tp12b_balancingImageTerm
      rw [intervalIntegral.integral_of_le
        (by norm_num : (1 : ℝ) ≤ 2)]
      rfl

theorem tp12b_imageTerm_summable
    (z E : ℝ) (j J : ℤ)
    (hp : 0 ≤ E+(J : ℝ))
    (hn : 0 ≤ E-(J : ℝ)) :
    Summable (fun n : ℕ =>
      tp12b_imageTerm z E j J n) := by
  have h :=
    tp12b_actualImage_absolute z E j J hp hn
  apply Summable.of_norm_bounded
    (fun n : ℕ => |tp12b_imageTerm z E j J n|)
  · simpa [tp12b_imageTerm] using h
  · intro n
    rw [Real.norm_eq_abs]

theorem tp12b_balancingImageTerm_summable
    (E : ℝ) (j J : ℤ)
    (hp : 0 ≤ E+(J : ℝ))
    (hn : 0 ≤ E-(J : ℝ)) :
    Summable (tp12b_balancingImageTerm E j J) := by
  have hs :=
    tp12b_balancingImageTerm_integral_norm_summable
      E j J hp hn
  apply Summable.of_norm_bounded _ hs
  intro n
  unfold tp12b_balancingImageTerm
  rw [intervalIntegral.integral_of_le
    (by norm_num : (1 : ℝ) ≤ 2)]
  exact norm_integral_le_integral_norm _

/-- One prescribed atom together with its exact
    normalized balancing subtraction. -/
theorem tp12b_singleBalancedImage_tsum
    (z E : ℝ) (j J : ℤ)
    (hp : 0 ≤ E+(J : ℝ))
    (hn : 0 ≤ E-(J : ℝ)) :
    tp12b_allImages z E j J -
      tp12b_balancingImage E j J =
      ∑' n : ℕ,
        (tp12b_imageTerm z E j J n -
          tp12b_balancingImageTerm E j J n) := by
  rw [tp12b_allImages_eq_tsum_imageTerm,
      tp12b_balancingImage_tsum E j J hp hn]
  exact ((tp12b_imageTerm_summable
      z E j J hp hn).tsum_sub
        (tp12b_balancingImageTerm_summable
          E j J hp hn)).symm

def tp12b_actualBalancedRow
    (atoms : List TP12BDiscreteAtom)
    (J : ℤ) (E : ℝ) (n : ℕ) : ℝ :=
  (atoms.map (fun p =>
    (p.coefficient : ℝ) *
      (tp12b_imageTerm p.energy E p.J J n -
        tp12b_balancingImageTerm E p.J J n))).sum

theorem tp12b_actualBalancedRow_cons
    (p : TP12BDiscreteAtom)
    (ps : List TP12BDiscreteAtom)
    (J : ℤ) (E : ℝ) (n : ℕ) :
    tp12b_actualBalancedRow (p :: ps) J E n =
      (p.coefficient : ℝ) *
        (tp12b_imageTerm p.energy E p.J J n -
          tp12b_balancingImageTerm E p.J J n) +
      tp12b_actualBalancedRow ps J E n := by
  simp [tp12b_actualBalancedRow]

theorem tp12b_actualBalancedRow_summable
    (atoms : List TP12BDiscreteAtom)
    (J : ℤ) (E : ℝ)
    (hp : 0 ≤ E+(J : ℝ))
    (hn : 0 ≤ E-(J : ℝ)) :
    Summable (tp12b_actualBalancedRow atoms J E) := by
  induction atoms with
  | nil =>
      simpa [tp12b_actualBalancedRow] using
        (summable_zero :
          Summable (fun _ : ℕ => (0 : ℝ)))
  | cons p ps ih =>
      have h₁ :=
        tp12b_imageTerm_summable
          p.energy E p.J J hp hn
      have h₂ :=
        tp12b_balancingImageTerm_summable
          E p.J J hp hn
      have h₃ := (h₁.sub h₂).mul_left
        (p.coefficient : ℝ)
      simpa only [tp12b_actualBalancedRow_cons]
        using h₃.add ih

/-- Exact identification of the signed atomwise
    balanced image series with the actual seed rho. -/
theorem tp12b_actualSeedRho_eq_balancedRow_tsum
    (atoms : List TP12BDiscreteAtom)
    (J : ℤ) (E : ℝ)
    (hp : 0 ≤ E+(J : ℝ))
    (hn : 0 ≤ E-(J : ℝ)) :
    tp12b_actualSeedRho atoms J E =
      ∑' n : ℕ,
        tp12b_actualBalancedRow atoms J E n := by
  induction atoms with
  | nil =>
      simp [tp12b_actualSeedRho,
        tp12b_actualBalancedRow]
  | cons p ps ih =>
      rw [tp12b_actualSeedRho_cons, ih,
        tp12b_singleBalancedImage_tsum
          p.energy E p.J J hp hn]
      have h₁ :=
        tp12b_imageTerm_summable
          p.energy E p.J J hp hn
      have h₂ :=
        tp12b_balancingImageTerm_summable
          E p.J J hp hn
      have h₃ := (h₁.sub h₂).mul_left
        (p.coefficient : ℝ)
      have h₄ :=
        tp12b_actualBalancedRow_summable
          ps J E hp hn
      rw [← tsum_mul_left, ← h₃.tsum_add h₄]
      apply tsum_congr
      intro n
      rw [tp12b_actualBalancedRow_cons]

theorem tp12b_actualSeedRho_completion_eq_balancedRow_tsum
    (atoms : List TP12BDiscreteAtom)
    (J : ℤ) (v : ℝ) :
    tp12b_actualSeedRho atoms J
      (tp12b_completionEnergy J v) =
      ∑' n : ℕ,
        tp12b_actualBalancedRow atoms J
          (tp12b_completionEnergy J v) n := by
  apply tp12b_actualSeedRho_eq_balancedRow_tsum
  · unfold tp12b_completionEnergy
    linarith [sq_nonneg v, neg_le_abs (J : ℝ)]
  · unfold tp12b_completionEnergy
    linarith [sq_nonneg v, le_abs_self (J : ℝ)]

theorem tp12b_actualOrdinarySeed_balancedRow_formula
    (atoms : List TP12BDiscreteAtom)
    (J : ℤ) (v : ℝ) :
    tp12b_actualOrdinarySeed atoms J v =
      tp12b_relativeToOrdinary J v
        (∑' n : ℕ,
          tp12b_actualBalancedRow atoms J
            (tp12b_completionEnergy J v) n) +
      tp12b_signedBalanceRay J atoms v := by
  unfold tp12b_actualOrdinarySeed
    tp12b_ordinarySeedDensity
  rw [tp12b_actualSeedRho_completion_eq_balancedRow_tsum]

end

end WP14.Terminal


namespace WP14.Terminal

noncomputable section

open MeasureTheory Set

/-- The compact balancing functional is exactly the
    normalized interval integral with its signed spin mass. -/
theorem tp12b_subtractionEval_interval
    (atoms : List TP12BDiscreteAtom)
    (j : ℤ) (f : ℝ → ℝ) :
    tp12b_subtractionEval atoms j f =
      -(tp12b_signedSpinMass j atoms) *
        (∫ u in (1 : ℝ)..2,
          tp12b_balancingDensity u *
            f (tp12b_completionEnergy j u)) := by
  unfold tp12b_subtractionEval tp12b_signedBalanceRay
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  congr 1
  unfold tp12b_balanceRayDensity
    tp12b_directBalancingDensity
  rw [intervalIntegral.integral_of_le
    (by norm_num : (1 : ℝ) ≤ 2)]
  have he :
      (fun u : ℝ =>
        (if u ∈ Icc (1 : ℝ) 2
          then tp12b_balancingDensity u else 0) *
          f (tp12b_completionEnergy j u)) =
      (Icc (1 : ℝ) 2).indicator
        (fun u =>
          tp12b_balancingDensity u *
            f (tp12b_completionEnergy j u)) := by
    funext u
    by_cases hu : u ∈ Icc (1 : ℝ) 2
    · simp [hu, Set.indicator_of_mem]
    · simp [hu, Set.indicator_of_not_mem]
  rw [he, integral_indicator measurableSet_Icc]
  apply setIntegral_congr_set
  filter_upwards [ae_ne volume (1 : ℝ)] with u hu
  simp only [Set.mem_Icc, Set.mem_Ioc]
  constructor
  · intro h
    exact ⟨lt_of_le_of_ne h.1 (Ne.symm hu), h.2⟩
  · intro h
    exact ⟨h.1.le, h.2⟩

theorem tp12b_signedSpinMass_cons
    (p : TP12BDiscreteAtom)
    (ps : List TP12BDiscreteAtom)
    (j : ℤ) :
    tp12b_signedSpinMass j (p :: ps) =
      (if p.J = j then (p.coefficient : ℝ) else 0) +
        tp12b_signedSpinMass j ps := by
  simp [tp12b_signedSpinMass]

theorem tp12b_discreteEval_cons
    (p : TP12BDiscreteAtom)
    (ps : List TP12BDiscreteAtom)
    (j : ℤ) (f : ℝ → ℝ) :
    tp12b_discreteEval (p :: ps) j f =
      (if p.J = j
        then (p.coefficient : ℝ) * f p.energy
        else 0) +
      tp12b_discreteEval ps j f := by
  simp [tp12b_discreteEval]

/-- Exact signed compact-measure evaluation. -/
theorem tp12b_balancedSeedEval_cons
    (p : TP12BDiscreteAtom)
    (ps : List TP12BDiscreteAtom)
    (j : ℤ) (f : ℝ → ℝ) :
    tp12b_balancedSeedEval (p :: ps) j f =
      (if p.J = j then
        (p.coefficient : ℝ) *
          (f p.energy -
            ∫ u in (1 : ℝ)..2,
              tp12b_balancingDensity u *
                f (tp12b_completionEnergy j u))
       else 0) +
      tp12b_balancedSeedEval ps j f := by
  unfold tp12b_balancedSeedEval
  rw [tp12b_discreteEval_cons,
      tp12b_subtractionEval_interval,
      tp12b_subtractionEval_interval,
      tp12b_signedSpinMass_cons]
  by_cases h : p.J = j <;> simp [h] <;> ring

theorem tp12b_balancedSeedEval_nil
    (j : ℤ) (f : ℝ → ℝ) :
    tp12b_balancedSeedEval [] j f = 0 := by
  unfold tp12b_balancedSeedEval
  rw [tp12b_subtractionEval_interval]
  simp [tp12b_discreteEval, tp12b_signedSpinMass]

/-- Kloosterman coefficient and exact row normalization. -/
def tp12b_rowCoefficient
    (j J : ℤ) (n : ℕ) : ℝ :=
  2 * tp12b_kloosterman J j (n+1) /
    ((n : ℝ)+1)

theorem tp12b_imageTerm_eq_rowCoefficient
    (z E : ℝ) (j J : ℤ) (n : ℕ) :
    tp12b_imageTerm z E j J n =
      tp12b_rowCoefficient j J n *
        tp12b_physicalBalanced z (j : ℝ)
          E (J : ℝ) ((n : ℝ)+1) := by
  rfl

theorem tp12b_balancingImageTerm_eq_rowCoefficient
    (E : ℝ) (j J : ℤ) (n : ℕ) :
    tp12b_balancingImageTerm E j J n =
      tp12b_rowCoefficient j J n *
        (∫ u in (1 : ℝ)..2,
          tp12b_balancingDensity u *
            tp12b_physicalBalanced
              (tp12b_completionEnergy j u)
              (j : ℝ) E (J : ℝ)
              ((n : ℝ)+1)) := by
  unfold tp12b_balancingImageTerm
  simp_rw [tp12b_imageTerm_eq_rowCoefficient]
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u hu
  unfold tp12b_completionEnergy
  ring

/-- Actual balanced modular row in one input-spin sector. -/
def tp12b_spinGroupedRow
    (atoms : List TP12BDiscreteAtom)
    (j J : ℤ) (E : ℝ) (n : ℕ) : ℝ :=
  tp12b_rowCoefficient j J n *
    tp12b_seedKernelEval atoms j J E ((n : ℝ)+1)

theorem tp12b_spinGroupedRow_nil
    (j J : ℤ) (E : ℝ) (n : ℕ) :
    tp12b_spinGroupedRow [] j J E n = 0 := by
  unfold tp12b_spinGroupedRow tp12b_seedKernelEval
  rw [tp12b_balancedSeedEval_nil, mul_zero]

/-- Adding one prescribed atom contributes only to
    its own input-spin sector, including its subtraction. -/
theorem tp12b_spinGroupedRow_cons
    (p : TP12BDiscreteAtom)
    (ps : List TP12BDiscreteAtom)
    (j J : ℤ) (E : ℝ) (n : ℕ) :
    tp12b_spinGroupedRow (p :: ps) j J E n =
      (if p.J = j then
        (p.coefficient : ℝ) *
          (tp12b_imageTerm p.energy E p.J J n -
            tp12b_balancingImageTerm E p.J J n)
       else 0) +
      tp12b_spinGroupedRow ps j J E n := by
  unfold tp12b_spinGroupedRow tp12b_seedKernelEval
  rw [tp12b_balancedSeedEval_cons]
  by_cases h : p.J = j
  · subst j
    simp only [if_true]
    rw [tp12b_imageTerm_eq_rowCoefficient,
        tp12b_balancingImageTerm_eq_rowCoefficient]
    ring
  · simp [h]

theorem tp12b_seedInputSpins_nil :
    tp12b_seedInputSpins [] = ∅ := by
  simp [tp12b_seedInputSpins]

theorem tp12b_seedInputSpins_cons
    (p : TP12BDiscreteAtom)
    (ps : List TP12BDiscreteAtom) :
    tp12b_seedInputSpins (p :: ps) =
      insert p.J (tp12b_seedInputSpins ps) := by
  simp [tp12b_seedInputSpins]

/-- No contribution exists in an absent input-spin sector. -/
theorem tp12b_spinGroupedRow_eq_zero_of_not_mem
    (atoms : List TP12BDiscreteAtom)
    (j J : ℤ) (E : ℝ) (n : ℕ)
    (hj : j ∉ tp12b_seedInputSpins atoms) :
    tp12b_spinGroupedRow atoms j J E n = 0 := by
  induction atoms with
  | nil =>
      exact tp12b_spinGroupedRow_nil j J E n
  | cons p ps ih =>
      rw [tp12b_seedInputSpins_cons] at hj
      have hp : p.J ≠ j := by
        intro h
        apply hj
        rw [h]
        exact Finset.mem_insert_self _ _
      have hs : j ∉ tp12b_seedInputSpins ps := by
        intro h
        exact hj (Finset.mem_insert_of_mem h)
      rw [tp12b_spinGroupedRow_cons,
          if_neg hp, zero_add, ih hs]

/-- The atomwise balanced row equals the sum of
    the actual compact-measure kernel evaluations
    over all occupied input-spin sectors. -/
theorem tp12b_actualBalancedRow_eq_spinGrouped
    (atoms : List TP12BDiscreteAtom)
    (J : ℤ) (E : ℝ) (n : ℕ) :
    tp12b_actualBalancedRow atoms J E n =
      ∑ j ∈ tp12b_seedInputSpins atoms,
        tp12b_spinGroupedRow atoms j J E n := by
  classical
  induction atoms with
  | nil =>
      simp [tp12b_actualBalancedRow,
        tp12b_seedInputSpins]
  | cons p ps ih =>
      let S := tp12b_seedInputSpins ps
      let A :=
        (p.coefficient : ℝ) *
          (tp12b_imageTerm p.energy E p.J J n -
            tp12b_balancingImageTerm E p.J J n)
      rw [tp12b_actualBalancedRow_cons, ih,
          tp12b_seedInputSpins_cons]
      simp_rw [tp12b_spinGroupedRow_cons]
      rw [Finset.sum_add_distrib]
      have hA :
          (∑ j ∈ insert p.J S,
            if p.J = j then A else 0) = A := by
        rw [Finset.sum_eq_single p.J]
        · simp
        · intro j hj hne
          simp [Ne.symm hne]
        · intro h
          exact (h (Finset.mem_insert_self _ _)).elim
      have hS :
          (∑ j ∈ insert p.J S,
            tp12b_spinGroupedRow ps j J E n) =
          ∑ j ∈ S,
            tp12b_spinGroupedRow ps j J E n := by
        by_cases h : p.J ∈ S
        · rw [Finset.insert_eq_of_mem h]
        · rw [Finset.sum_insert h]
          rw [tp12b_spinGroupedRow_eq_zero_of_not_mem
            ps p.J J E n h, zero_add]
      change A +
          (∑ j ∈ S,
            tp12b_spinGroupedRow ps j J E n) =
        (∑ j ∈ insert p.J S,
          if p.J = j then A else 0) +
        (∑ j ∈ insert p.J S,
          tp12b_spinGroupedRow ps j J E n)
      rw [hA, hS]

/-- Expanded identification with the existing certified
    balanced seed kernel functional. -/
theorem tp12b_actualBalancedRow_eq_seedKernelEval
    (atoms : List TP12BDiscreteAtom)
    (J : ℤ) (E : ℝ) (n : ℕ) :
    tp12b_actualBalancedRow atoms J E n =
      ∑ j ∈ tp12b_seedInputSpins atoms,
        (2 * tp12b_kloosterman J j (n+1) /
          ((n : ℝ)+1)) *
        tp12b_seedKernelEval
          atoms j J E ((n : ℝ)+1) := by
  rw [tp12b_actualBalancedRow_eq_spinGrouped]
  rfl

theorem tp12b_spinGroupedSeries_summable
    (atoms : List TP12BDiscreteAtom)
    (J : ℤ) (E : ℝ)
    (hp : 0 ≤ E+(J : ℝ))
    (hn : 0 ≤ E-(J : ℝ)) :
    Summable (fun n : ℕ =>
      ∑ j ∈ tp12b_seedInputSpins atoms,
        tp12b_spinGroupedRow atoms j J E n) := by
  have h :=
    tp12b_actualBalancedRow_summable atoms J E hp hn
  simpa only [tp12b_actualBalancedRow_eq_spinGrouped]
    using h

/-- Exact spin-grouped spectral identification of
    the actual seed density. -/
theorem tp12b_actualSeedRho_eq_seedKernelSeries
    (atoms : List TP12BDiscreteAtom)
    (J : ℤ) (E : ℝ)
    (hp : 0 ≤ E+(J : ℝ))
    (hn : 0 ≤ E-(J : ℝ)) :
    tp12b_actualSeedRho atoms J E =
      ∑' n : ℕ,
        ∑ j ∈ tp12b_seedInputSpins atoms,
          (2 * tp12b_kloosterman J j (n+1) /
            ((n : ℝ)+1)) *
          tp12b_seedKernelEval
            atoms j J E ((n : ℝ)+1) := by
  rw [tp12b_actualSeedRho_eq_balancedRow_tsum
    atoms J E hp hn]
  apply tsum_congr
  intro n
  exact tp12b_actualBalancedRow_eq_seedKernelEval
    atoms J E n

/-- The same identification in the manuscript's
    physical completion coordinate. -/
theorem tp12b_actualSeedRho_completion_eq_seedKernelSeries
    (atoms : List TP12BDiscreteAtom)
    (J : ℤ) (v : ℝ) :
    tp12b_actualSeedRho atoms J
      (tp12b_completionEnergy J v) =
      ∑' n : ℕ,
        ∑ j ∈ tp12b_seedInputSpins atoms,
          (2 * tp12b_kloosterman J j (n+1) /
            ((n : ℝ)+1)) *
          tp12b_seedKernelEval atoms j J
            (tp12b_completionEnergy J v)
            ((n : ℝ)+1) := by
  apply tp12b_actualSeedRho_eq_seedKernelSeries
  · unfold tp12b_completionEnergy
    linarith [sq_nonneg v, neg_le_abs (J : ℝ)]
  · unfold tp12b_completionEnergy
    linarith [sq_nonneg v, le_abs_self (J : ℝ)]

/-- Exact ordinary seed density, including the direct
    balancing subtraction and completion Jacobian. -/
theorem tp12b_actualOrdinarySeed_eq_seedKernelSeries
    (atoms : List TP12BDiscreteAtom)
    (J : ℤ) (v : ℝ) :
    tp12b_actualOrdinarySeed atoms J v =
      tp12b_relativeToOrdinary J v
        (∑' n : ℕ,
          ∑ j ∈ tp12b_seedInputSpins atoms,
            (2 * tp12b_kloosterman J j (n+1) /
              ((n : ℝ)+1)) *
            tp12b_seedKernelEval atoms j J
              (tp12b_completionEnergy J v)
              ((n : ℝ)+1)) +
      tp12b_signedBalanceRay J atoms v := by
  unfold tp12b_actualOrdinarySeed
    tp12b_ordinarySeedDensity
  rw [tp12b_actualSeedRho_completion_eq_seedKernelSeries]

end

end WP14.Terminal


namespace WP14.Terminal

noncomputable section

open MeasureTheory Set
open Wariorge.BalancedPoincare
open Wariorge.SpinfulSpectralTests
open Matrix Matrix.SpecialLinearGroup
open ModularGroup UpperHalfPlane

open scoped MatrixGroups

def tp12b_actualCosetFourier
    (σ : CompactIntegral)
    (j J : ℤ)
    (y : ℝ) (hy : 0 < y) : ℂ :=
  ∫ x in Ico (0 : ℝ) 1,
    tp12_spinPhase (-x) (J : ℝ) *
      poincare tp11_actualCosetGeometry σ j
        (tp13_fourierTorus y hy x)

def tp12b_actualIdentityFourier
    (σ : CompactIntegral)
    (j J : ℤ)
    (y : ℝ) (hy : 0 < y) : ℂ :=
  ∫ x in Ico (0 : ℝ) 1,
    tp12_spinPhase (-x) (J : ℝ) *
      rowTerm σ j (tp13_fourierTorus y hy x)

def tp12b_actualArithmeticFourierTerm
    (σ : CompactIntegral)
    (j J : ℤ)
    (y : ℝ) (hy : 0 < y)
    (i : tp13_DependentIndex) : ℂ :=
  ∫ x in Ico (0 : ℝ) 1,
    tp13_actualFourierTerm σ j J y hy
      (tp13_dependent_coset_equiv (some i)) x

theorem tp12b_actualCosetFourier_integrand
    (σ : CompactIntegral)
    (j J : ℤ)
    (y : ℝ) (hy : 0 < y)
    (x : ℝ) :
    tp12_spinPhase (-x) (J : ℝ) *
      poincare tp11_actualCosetGeometry σ j
        (tp13_fourierTorus y hy x) =
      ∑' i : tp11_primitiveClass,
        tp13_actualFourierTerm σ j J y hy i x := by
  unfold poincare tp13_actualFourierTerm
  rw [tsum_mul_left]

theorem tp12b_actualIdentityFourier_eq
    (σ : CompactIntegral)
    (j J : ℤ)
    (y : ℝ) (hy : 0 < y) :
    (∫ x in Ico (0 : ℝ) 1,
      tp13_actualFourierTerm σ j J y hy
        tp13_identity_class x) =
      tp12b_actualIdentityFourier σ j J y hy := by
  unfold tp12b_actualIdentityFourier
  apply integral_congr_ae
  filter_upwards [] with x
  unfold tp13_actualFourierTerm
  congr 1
  simpa [tp11_upper_torus, tp11_torus_upper,
    tp13_fourierTorus] using
    tp13_actual_identity_contribution σ j
      (tp11_torus_upper
        (tp13_fourierTorus y hy x))

theorem tp12b_actualCosetFourier_signed_interchange
    (p n : Measure ℝ)
    [IsFiniteMeasure p]
    [IsFiniteMeasure n]
    (Z : ℝ) (hZ : 0 ≤ Z)
    (hp : ∀ᵐ z ∂p, |z| ≤ Z)
    (hn : ∀ᵐ z ∂n, |z| ≤ Z)
    (hi : ∀ f : ℝ → ℝ, Continuous f →
      Integrable f p ∧ Integrable f n)
    (j J : ℤ)
    (y : ℝ) (hy : 0 < y) :
    tp12b_actualCosetFourier
      (fromMeasures p n Z hZ hp hn hi)
      j J y hy =
      ∑' i : tp11_primitiveClass,
        ∫ x in Ico (0 : ℝ) 1,
          tp13_actualFourierTerm
            (fromMeasures p n Z hZ hp hn hi)
            j J y hy i x := by
  unfold tp12b_actualCosetFourier
  simp_rw [tp12b_actualCosetFourier_integrand]
  exact tp13_signed_fourier_interchange
    p n Z hZ hp hn hi j J y hy

theorem tp12b_actualCosetFourier_integral_norm_summable
    (p n : Measure ℝ)
    [IsFiniteMeasure p]
    [IsFiniteMeasure n]
    (Z : ℝ) (hZ : 0 ≤ Z)
    (hp : ∀ᵐ z ∂p, |z| ≤ Z)
    (hn : ∀ᵐ z ∂n, |z| ≤ Z)
    (hi : ∀ f : ℝ → ℝ, Continuous f →
      Integrable f p ∧ Integrable f n)
    (j J : ℤ)
    (y : ℝ) (hy : 0 < y) :
    Summable (fun i : tp11_primitiveClass =>
      ∫ x in Ico (0 : ℝ) 1,
        ‖tp13_actualFourierTerm
          (fromMeasures p n Z hZ hp hn hi)
          j J y hy i x‖) := by
  obtain ⟨b, hb, hm⟩ :=
    tp13_fourier_uniform_majorant
      (fromMeasures p n Z hZ hp hn hi)
      j J y hy
  apply Summable.of_nonneg_of_le
    (fun i => integral_nonneg
      (fun x => norm_nonneg _)) _ hb
  intro i
  have h :=
    integral_mono_ae
      (tp13_signed_fourierTerm_integrable
        p n Z hZ hp hn hi j J y hy i).norm
      (integrable_const (b i) :
        Integrable (fun _ : ℝ => b i)
          (volume.restrict (Ico 0 1)))
      (by
        filter_upwards
          [ae_restrict_mem measurableSet_Ico]
          with x hx
        exact hm x hx i)
  simpa [integral_const, Measure.real,
    Real.volume_Ico] using h

theorem tp12b_actualCosetFourier_terms_summable
    (p n : Measure ℝ)
    [IsFiniteMeasure p]
    [IsFiniteMeasure n]
    (Z : ℝ) (hZ : 0 ≤ Z)
    (hp : ∀ᵐ z ∂p, |z| ≤ Z)
    (hn : ∀ᵐ z ∂n, |z| ≤ Z)
    (hi : ∀ f : ℝ → ℝ, Continuous f →
      Integrable f p ∧ Integrable f n)
    (j J : ℤ)
    (y : ℝ) (hy : 0 < y) :
    Summable (fun i : tp11_primitiveClass =>
      ∫ x in Ico (0 : ℝ) 1,
        tp13_actualFourierTerm
          (fromMeasures p n Z hZ hp hn hi)
          j J y hy i x) := by
  apply Summable.of_norm_bounded _
    (tp12b_actualCosetFourier_integral_norm_summable
      p n Z hZ hp hn hi j J y hy)
  intro i
  exact norm_integral_le_integral_norm _

/-- Actual modular-coset Fourier decomposition:
    the identity contribution plus the absolutely
    convergent nonidentity arithmetic contributions. -/
theorem tp12b_actualCosetFourier_arithmetic_split
    (p n : Measure ℝ)
    [IsFiniteMeasure p]
    [IsFiniteMeasure n]
    (Z : ℝ) (hZ : 0 ≤ Z)
    (hp : ∀ᵐ z ∂p, |z| ≤ Z)
    (hn : ∀ᵐ z ∂n, |z| ≤ Z)
    (hi : ∀ f : ℝ → ℝ, Continuous f →
      Integrable f p ∧ Integrable f n)
    (j J : ℤ)
    (y : ℝ) (hy : 0 < y) :
    tp12b_actualCosetFourier
      (fromMeasures p n Z hZ hp hn hi)
      j J y hy =
      tp12b_actualIdentityFourier
        (fromMeasures p n Z hZ hp hn hi)
        j J y hy +
      ∑' i : tp13_DependentIndex,
        tp12b_actualArithmeticFourierTerm
          (fromMeasures p n Z hZ hp hn hi)
          j J y hy i := by
  let σ := fromMeasures p n Z hZ hp hn hi
  let F : tp11_primitiveClass → ℂ := fun i =>
    ∫ x in Ico (0 : ℝ) 1,
      tp13_actualFourierTerm σ j J y hy i x
  have hs : Summable F :=
    tp12b_actualCosetFourier_terms_summable
      p n Z hZ hp hn hi j J y hy
  rw [tp12b_actualCosetFourier_signed_interchange
    p n Z hZ hp hn hi j J y hy]
  change (∑' i, F i) = _
  rw [← tp13_dependent_coset_equiv.tsum_eq F]
  let G : Option tp13_DependentIndex → ℂ :=
    fun i => F (tp13_dependent_coset_equiv i)
  have hG : Summable G :=
    (tp13_dependent_coset_equiv.summable_iff).2 hs
  let e : Unit ⊕ tp13_DependentIndex ≃
      Option tp13_DependentIndex :=
    { toFun := Sum.elim (fun _ => none) some
      invFun := fun i =>
        match i with
        | none => Sum.inl ()
        | some a => Sum.inr a
      left_inv := by
        intro i
        cases i with
        | inl u => cases u; rfl
        | inr a => rfl
      right_inv := by
        intro i
        cases i <;> rfl }
  have h₁ :
      Summable (fun u : Unit => G (e (Sum.inl u))) :=
    Summable.of_finite
  have h₂ :
      Summable (fun i : tp13_DependentIndex =>
        G (e (Sum.inr i))) :=
    hG.comp_injective
      (fun a b h => Option.some.inj h)
  change (∑' i, G i) = _
  rw [← e.tsum_eq G]
  rw [Summable.tsum_sum h₁ h₂]
  simp only [tsum_fintype, Fintype.sum_unique]
  change F tp13_identity_class +
      (∑' i : tp13_DependentIndex,
        F (tp13_dependent_coset_equiv (some i))) = _
  have hId :
      F tp13_identity_class =
        tp12b_actualIdentityFourier σ j J y hy :=
    tp12b_actualIdentityFourier_eq σ j J y hy
  rw [hId]
  rfl

end

end WP14.Terminal


namespace WP14.Terminal

noncomputable section

open MeasureTheory Set

/-- Exact spectral identification of the complete
    physical background in every integer-spin sector. -/
theorem tp12b_actualBackground_eq_seedKernelSeries
    (a : ℝ) (K : ℕ)
    (seed : List TP12BPhysicalPrimary)
    (J : ℤ) (v : ℝ) :
    tp12b_actualBackground a K seed J v =
      tp12b_relativeToOrdinary J v
        (∑' n : ℕ,
          ∑ j ∈ tp12b_seedInputSpins
              (tp12b_prescribedDiscreteAtoms a seed),
            (2 * tp12b_kloosterman J j (n+1) /
              ((n : ℝ)+1)) *
            tp12b_seedKernelEval
              (tp12b_prescribedDiscreteAtoms a seed)
              j J (tp12b_completionEnergy J v)
              ((n : ℝ)+1)) +
      tp12b_signedBalanceRay J
        (tp12b_prescribedDiscreteAtoms a seed) v +
      (K : ℝ) * tp12b_fillerContinuousDensity J v := by
  rw [tp12b_actualBackground_formula,
      tp12b_actualOrdinarySeed_eq_seedKernelSeries]

/-- Cumulative Step 5 certificate.

    Retains all previous background conclusions and
    incorporates the exact balanced kernel series,
    signed subtraction, spin grouping, convergence,
    and physical completion-coordinate identification.
-/
theorem tp12b_step5_terminal
    (a : ℝ) (K : ℕ)
    (seed : List TP12BPhysicalPrimary) :

    -- 1. Actual physical background p₀ = s + Kg.

    (∀ J : ℤ, ∀ v : ℝ,
      tp12b_actualBackground a K seed J v =
        tp12b_actualOrdinarySeed
          (tp12b_prescribedDiscreteAtoms a seed) J v +
        (K : ℝ) * tp12b_fillerContinuousDensity J v)

    ∧

    -- 2. Absolute thermal integrability.

    (∀ J : ℤ, ∀ y : ℝ, 0 < y →
      Integrable
        (fun v =>
          tp12b_actualBackground a K seed J v *
            tp12b_thermalKernel J y v)
        (volume.restrict (Ioi (0 : ℝ))))

    ∧

    -- 3. Exact thermal decomposition.

    (∀ J : ℤ, ∀ y : ℝ, 0 < y →
      tp12b_actualBackgroundThermal a K seed J y =
        tp12b_actualSeedThermal a seed J y +
        (K : ℝ) * tp12b_completeFillerThermal J y)

    ∧

    -- 4. Exact prescribed signed discrete spectrum.

    (∀ J : ℤ, ∀ y : ℝ,
      tp12b_discreteThermal J y
        (tp12b_backgroundDiscreteAtoms K
          (tp12b_prescribedDiscreteAtoms a seed)) =
        tp12b_discreteThermal J y
          (tp12b_signedVacuumAtoms a) +
        tp12b_discreteThermal J y
          (seed.map (tp12b_physicalSeedAtom a)) +
        (K : ℝ) * (if J = 0 then 1 else 0))

    ∧

    -- 5. Exactly K discrete threshold scalars.

    (tp12b_thresholdMultiplicity K 0 = K)

    ∧

    -- 6. No nonzero-spin threshold contribution.

    (∀ J : ℤ, J ≠ 0 →
      tp12b_thresholdMultiplicity K J = 0)

    ∧

    -- 7. No unintended atoms in the continuous part.

    (∀ J : ℤ, ∀ v : ℝ,
      (∫ u in ({v} : Set ℝ),
        tp12b_actualBackground a K seed J u) = 0)

    ∧

    -- 8. Exact normalization and signed balancing
    --    integral-series interchange.

    (∀ E : ℝ, ∀ j J : ℤ,
      0 ≤ E+(J : ℝ) →
      0 ≤ E-(J : ℝ) →
      tp12b_balancingImage E j J =
        ∑' n : ℕ,
          tp12b_balancingImageTerm E j J n)

    ∧

    -- 9. Absolute integral-norm summability of
    --    the compact balancing contribution.

    (∀ E : ℝ, ∀ j J : ℤ,
      0 ≤ E+(J : ℝ) →
      0 ≤ E-(J : ℝ) →
      Summable (fun n : ℕ =>
        ∫ u in Ioc (1 : ℝ) 2,
          ‖tp12b_balancingDensity u *
            tp12b_imageTerm
              (|(j : ℝ)|+u^2) E j J n‖))

    ∧

    -- 10. Exact atomwise-to-spin-grouped
    --     identification of each modular row.

    (∀ J : ℤ, ∀ E : ℝ, ∀ n : ℕ,
      tp12b_actualBalancedRow
        (tp12b_prescribedDiscreteAtoms a seed)
        J E n =
        ∑ j ∈ tp12b_seedInputSpins
            (tp12b_prescribedDiscreteAtoms a seed),
          (2 * tp12b_kloosterman J j (n+1) /
            ((n : ℝ)+1)) *
          tp12b_seedKernelEval
            (tp12b_prescribedDiscreteAtoms a seed)
            j J E ((n : ℝ)+1))

    ∧

    -- 11. Convergence of the spin-grouped series.

    (∀ J : ℤ, ∀ E : ℝ,
      0 ≤ E+(J : ℝ) →
      0 ≤ E-(J : ℝ) →
      Summable (fun n : ℕ =>
        ∑ j ∈ tp12b_seedInputSpins
            (tp12b_prescribedDiscreteAtoms a seed),
          tp12b_spinGroupedRow
            (tp12b_prescribedDiscreteAtoms a seed)
            j J E n))

    ∧

    -- 12. Exact relative spectral density.

    (∀ J : ℤ, ∀ E : ℝ,
      0 ≤ E+(J : ℝ) →
      0 ≤ E-(J : ℝ) →
      tp12b_actualSeedRho
        (tp12b_prescribedDiscreteAtoms a seed)
        J E =
        ∑' n : ℕ,
          ∑ j ∈ tp12b_seedInputSpins
              (tp12b_prescribedDiscreteAtoms a seed),
            (2 * tp12b_kloosterman J j (n+1) /
              ((n : ℝ)+1)) *
            tp12b_seedKernelEval
              (tp12b_prescribedDiscreteAtoms a seed)
              j J E ((n : ℝ)+1))

    ∧

    -- 13. Exact ordinary spectral density,
    --     including the physical Jacobian and
    --     direct signed balancing subtraction.

    (∀ J : ℤ, ∀ v : ℝ,
      tp12b_actualOrdinarySeed
        (tp12b_prescribedDiscreteAtoms a seed)
        J v =
        tp12b_relativeToOrdinary J v
          (∑' n : ℕ,
            ∑ j ∈ tp12b_seedInputSpins
                (tp12b_prescribedDiscreteAtoms a seed),
              (2 * tp12b_kloosterman J j (n+1) /
                ((n : ℝ)+1)) *
              tp12b_seedKernelEval
                (tp12b_prescribedDiscreteAtoms a seed)
                j J (tp12b_completionEnergy J v)
                ((n : ℝ)+1)) +
        tp12b_signedBalanceRay J
          (tp12b_prescribedDiscreteAtoms a seed) v)

    ∧

    -- 14. Exact complete physical background,
    --     in every integer-spin sector.

    (∀ J : ℤ, ∀ v : ℝ,
      tp12b_actualBackground a K seed J v =
        tp12b_relativeToOrdinary J v
          (∑' n : ℕ,
            ∑ j ∈ tp12b_seedInputSpins
                (tp12b_prescribedDiscreteAtoms a seed),
              (2 * tp12b_kloosterman J j (n+1) /
                ((n : ℝ)+1)) *
              tp12b_seedKernelEval
                (tp12b_prescribedDiscreteAtoms a seed)
                j J (tp12b_completionEnergy J v)
                ((n : ℝ)+1)) +
        tp12b_signedBalanceRay J
          (tp12b_prescribedDiscreteAtoms a seed) v +
        (K : ℝ) * tp12b_fillerContinuousDensity J v) := by

  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩

  -- Preserve the seven existing conclusions.

  · intro J v
    exact tp12b_actualBackground_formula
      a K seed J v

  · intro J y hy
    exact tp12b_actualBackground_integrable
      a K seed J y hy

  · intro J y hy
    exact tp12b_actualBackgroundThermal_decomposition
      a K seed J y hy

  · intro J y
    exact tp12b_actualBackground_discrete_exact
      a K seed J y

  · exact (tp12b_step5_threshold_exact K).1

  · exact (tp12b_step5_threshold_exact K).2

  · intro J v
    exact tp12b_actualBackground_no_atom
      a K seed J v

  -- Incorporate all new spectral conclusions.

  · intro E j J hp hn
    exact tp12b_balancingImage_tsum
      E j J hp hn

  · intro E j J hp hn
    exact
      tp12b_balancingImageTerm_integral_norm_summable
        E j J hp hn

  · intro J E n
    exact tp12b_actualBalancedRow_eq_seedKernelEval
      (tp12b_prescribedDiscreteAtoms a seed)
      J E n

  · intro J E hp hn
    exact tp12b_spinGroupedSeries_summable
      (tp12b_prescribedDiscreteAtoms a seed)
      J E hp hn

  · intro J E hp hn
    exact tp12b_actualSeedRho_eq_seedKernelSeries
      (tp12b_prescribedDiscreteAtoms a seed)
      J E hp hn

  · intro J v
    exact tp12b_actualOrdinarySeed_eq_seedKernelSeries
      (tp12b_prescribedDiscreteAtoms a seed)
      J v

  · intro J v
    exact tp12b_actualBackground_eq_seedKernelSeries
      a K seed J v

end

end WP14.Terminal


namespace WP14.Terminal

noncomputable section

open MeasureTheory Set
open Wariorge.BalancedPoincare
open Wariorge.SpinfulSpectralTests

theorem tp12b_step5_actualCoset_certificate
    (p n : Measure ℝ)
    [IsFiniteMeasure p]
    [IsFiniteMeasure n]
    (Z : ℝ)
    (hZ : 0 ≤ Z)
    (hp : ∀ᵐ z ∂p, |z| ≤ Z)
    (hn : ∀ᵐ z ∂n, |z| ≤ Z)
    (hi : ∀ f : ℝ → ℝ, Continuous f →
      Integrable f p ∧ Integrable f n)
    (j J : ℤ)
    (y : ℝ)
    (hy : 0 < y) :

    (Summable (fun i : tp11_primitiveClass =>
      ∫ x in Ico (0 : ℝ) 1,
        ‖tp13_actualFourierTerm
          (fromMeasures p n Z hZ hp hn hi)
          j J y hy i x‖))

    ∧

    (tp12b_actualCosetFourier
      (fromMeasures p n Z hZ hp hn hi)
      j J y hy =
      tp12b_actualIdentityFourier
        (fromMeasures p n Z hZ hp hn hi)
        j J y hy +
      ∑' i : tp13_DependentIndex,
        tp12b_actualArithmeticFourierTerm
          (fromMeasures p n Z hZ hp hn hi)
          j J y hy i) := by

  exact ⟨
    tp12b_actualCosetFourier_integral_norm_summable
      p n Z hZ hp hn hi j J y hy,
    tp12b_actualCosetFourier_arithmetic_split
      p n Z hZ hp hn hi j J y hy
  ⟩

end

end WP14.Terminal
