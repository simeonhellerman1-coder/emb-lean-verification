import Mathlib

/-! Shared foundations, part 1 of 5. -/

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


end Wariorge.CellMeasure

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


end Wariorge.ReciprocalWidth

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


end Wariorge.CellResponse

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


end Wariorge.Quantile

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


end Wariorge.QuantilePopulation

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


end Wariorge.GlobalCellEstimates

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


end Wariorge.InfiniteCellAssembly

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


end Wariorge.UniformGlobalResponse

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


end Wariorge.ContinuityThermalOutput
