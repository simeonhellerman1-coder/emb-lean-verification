import Mathlib
import EMB.Integration.SpectralIdentity
import EMB.GateE.Modular

/-! Modular restoration (Step A): replacing one unit of spectral weight at
energy `E` and spin `j` by a probability distribution on the spin `j` ray,
together with the compensating continuum, is invariant under `τ ↦ -1/τ`.
The interval defects of the discretization are the case where the distribution
is the cell and `E` is the energy of its barycenter. -/

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open Wariorge.BalancedPoincare Wariorge.SpinfulSpectralTests
open Wariorge.CellMeasure Wariorge.CellTaylor Wariorge.CellResponse
open Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.ST.M03
open UpperHalfPlane
open scoped Topology BigOperators ENNReal

/-- Upper half plane as used by the partition function statements. -/
abbrev EmbTau := {t : ℝ × ℝ // 0 < t.2}

def embTorus (t : EmbTau) : Torus := ⟨t.val.1, t.val.2, t.property⟩

theorem emb_spinPhase_re (x : ℝ) (J : ℤ) :
    (tp12_spinPhase x (J : ℝ)).re = Real.cos (2 * Real.pi * (J : ℝ) * x) := by
  have h : tp12_spinPhase x (J : ℝ) =
      Complex.exp (((2 * Real.pi * (J : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
    unfold tp12_spinPhase
    congr 1
    push_cast
    ring
  rw [h, Complex.exp_ofReal_mul_I_re]

theorem emb_spinPhase_im (x : ℝ) (J : ℤ) :
    (tp12_spinPhase x (J : ℝ)).im = Real.sin (2 * Real.pi * (J : ℝ) * x) := by
  have h : tp12_spinPhase x (J : ℝ) =
      Complex.exp (((2 * Real.pi * (J : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
    unfold tp12_spinPhase
    congr 1
    push_cast
    ring
  rw [h, Complex.exp_ofReal_mul_I_im]

/-- Real (`false`) or imaginary (`true`) part. -/
def embPart (e : Bool) : ℂ →L[ℝ] ℝ := if e then Complex.imCLM else Complex.reCLM

theorem embPart_real_mul (e : Bool) (r x : ℝ) (J : ℤ) :
    embPart e ((r : ℂ) * tp12_spinPhase x (J : ℝ)) =
      r * (if e then Real.sin (2 * Real.pi * (J : ℝ) * x)
        else Real.cos (2 * Real.pi * (J : ℝ) * x)) := by
  cases e
  · change ((r : ℂ) * tp12_spinPhase x (J : ℝ)).re = _
    rw [Complex.re_ofReal_mul, emb_spinPhase_re]
    simp
  · change ((r : ℂ) * tp12_spinPhase x (J : ℝ)).im = _
    rw [Complex.im_ofReal_mul, emb_spinPhase_im]
    simp

theorem embPart_energy (e : Bool) (t : EmbTau) (J : ℤ) (E : ℝ) :
    embPart e (energyReading (embTorus t) J E) = tp11_fixed_probe e t J E := by
  rw [emb_energyReading_eq, embPart_real_mul]
  rfl

/-- Contribution to the reduced partition function of moving one unit of weight
at spin `j` from energy `F` to energy `E`, with its compensating continuum. -/
def embPsi (e : Bool) (t : EmbTau) (j : ℤ) (E F : ℝ) : ℝ :=
  Real.sqrt t.val.2 * (tp11_fixed_probe e t j E - tp11_fixed_probe e t j F) +
    ∑' J : ℤ, Real.sqrt t.val.2 * ∫ v in Ioi (0 : ℝ),
      (embImageRay E j J v - embImageRay F j J v) * tp12_partition_probe e t J v

theorem embPsi_eq (e : Bool) (t : EmbTau) (j : ℤ) (E F : ℝ) :
    embPsi e t j E F = embPart e (poincare tp11_actualCosetGeometry
      (tp13_twoEnergyCompactIntegral E F) j (embTorus t)) := by
  have h := (embPart e).hasSum (emb_spectral_identity E F j (embTorus t))
  have h1 (J : ℤ) : embPart e ((embCoeff E F j (embTorus t).y J : ℂ) *
      tp12_spinPhase (embTorus t).x (J : ℝ)) =
      Real.sqrt t.val.2 * ∫ v in Ioi (0 : ℝ),
        (embImageRay E j J v - embImageRay F j J v) * tp12_partition_probe e t J v := by
    rw [embPart_real_mul]
    change Real.sqrt t.val.2 * _ * _ = _
    rw [mul_assoc]
    congr 1
    dsimp only [embTorus]
    rw [← integral_sub (embImageRay_integrable E j J t.val.2 t.property)
      (embImageRay_integrable F j J t.val.2 t.property), ← integral_mul_const]
    congr 1
    funext v
    unfold tp12_partition_probe
    change _ * (if e then Real.sin (2 * Real.pi * (J : ℝ) * t.val.1)
        else Real.cos (2 * Real.pi * (J : ℝ) * t.val.1)) = _
    ring
  have h2 : embPart e (poincare tp11_actualCosetGeometry
        (tp13_twoEnergyCompactIntegral E F) j (embTorus t) -
      (Real.sqrt (embTorus t).y : ℂ) *
        (energyReading (embTorus t) j E - energyReading (embTorus t) j F)) =
      embPart e (poincare tp11_actualCosetGeometry
        (tp13_twoEnergyCompactIntegral E F) j (embTorus t)) -
      Real.sqrt t.val.2 * (tp11_fixed_probe e t j E - tp11_fixed_probe e t j F) := by
    rw [map_sub, ← Complex.real_smul, map_smul, map_sub, embPart_energy, embPart_energy]
    rfl
  have h3 := h.tsum_eq
  rw [h2] at h3
  unfold embPsi
  rw [← tsum_congr h1, h3]
  ring

theorem embPsi_S (e : Bool) (t : EmbTau) (j : ℤ) (E F : ℝ) :
    embPsi e (tp12e_Spoint t) j E F = embPsi e t j E F := by
  rw [embPsi_eq, embPsi_eq]
  let z : ℍ := ⟨Complex.mk t.val.1 t.val.2, t.property⟩
  have hz : tp12e_upperPoint z = t := rfl
  rw [← hz, ← tp12e_upperPoint_S]
  exact congrArg (embPart e) (tp11_actual_poincare_S _ j z)

/-! ### Averaging over a probability distribution on the ray -/

theorem emb_measurable_flip (k : ℝ → ℝ → ℝ)
    (h : Measurable (fun z : ℝ × ℝ => k z.1 z.2)) :
    Measurable (fun p : ℝ × ℝ => k p.2 p.1) :=
  h.comp measurable_swap

theorem embImageRay_joint (j J : ℤ) :
    Measurable (fun p : ℝ × ℝ => embImageRay (|(j : ℝ)| + p.1^2) j J p.2) := by
  have h1 := emb_measurable_flip (embKernels.k J j) (embKernels.joint J j)
  have h2 : Measurable (fun p : ℝ × ℝ => tp12e_W J p.2) :=
    (tp12e_W_measurable J).comp measurable_snd
  have he : (fun p : ℝ × ℝ => embImageRay (|(j : ℝ)| + p.1^2) j J p.2) =
      fun p : ℝ × ℝ => tp12e_W J p.2 * embKernels.k J j p.2 p.1 := by
    funext p
    exact emb_imageRay_eq_kernel J j p.2 p.1
  rw [he]
  exact h2.mul h1

section Average
variable (ν : Measure ℝ) [IsProbabilityMeasure ν] (R : ℝ) (hR : 0 ≤ R)
  (hν : ∀ᵐ w ∂ν, w ∈ Icc 0 R) (j : ℤ) (E : ℝ)
include hR hν

/-- One function dominating all the image densities that occur, uniformly over
the support of the distribution. -/
theorem emb_dominating : ∃ g : ℤ → ℝ → ℝ, EmbGrowth g ∧ (∀ J, Measurable (g J)) ∧
    (∀ J v, 0 ≤ v → |embImageRay E j J v| ≤ g J v) ∧
    (∀ᵐ w ∂ν, ∀ J v, 0 ≤ v → |embImageRay (|(j : ℝ)| + w^2) j J v| ≤ g J v) := by
  let Z := |E| + (|(j : ℝ)| + R^2)
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  obtain ⟨A, c, hA, hc, h⟩ := embImageRay_growth_uniform Z hZ j
  refine ⟨fun J v => A * Real.exp (c * Real.sqrt (|(J : ℝ)| + v^2)),
    ⟨A, c, hA, hc, fun J u _ => ?_⟩, fun J => by fun_prop, fun J v hv => ?_, ?_⟩
  · rw [abs_of_nonneg (by positivity)]
  · exact h E (by dsimp [Z]; linarith [abs_nonneg (j : ℝ), sq_nonneg R]) J v hv
  · filter_upwards [hν] with w hw J v hv
    apply h _ _ J v hv
    rw [abs_of_nonneg (by positivity)]
    dsimp [Z]
    nlinarith [abs_nonneg E, mul_self_le_mul_self hw.1 hw.2]

theorem emb_average_channel (e : Bool) (t : EmbTau) (J : ℤ) (g : ℝ → ℝ)
    (hgi : IntegrableOn (fun v => g v *
      Real.exp (-(2*Real.pi*t.val.2) * (|(J : ℝ)| + v^2))) (Ioi 0) volume)
    (h1 : ∀ v, 0 ≤ v → |embImageRay E j J v| ≤ g v)
    (h2 : ∀ᵐ w ∂ν, ∀ v, 0 ≤ v → |embImageRay (|(j : ℝ)| + w^2) j J v| ≤ g v) :
    Integrable (fun w => ∫ v in Ioi (0 : ℝ),
      (embImageRay E j J v - embImageRay (|(j : ℝ)| + w^2) j J v) *
        tp12_partition_probe e t J v) ν ∧
    (∫ w, (∫ v in Ioi (0 : ℝ),
      (embImageRay E j J v - embImageRay (|(j : ℝ)| + w^2) j J v) *
        tp12_partition_probe e t J v) ∂ν) =
      (∫ v in Ioi (0 : ℝ),
        (embImageRay E j J v - ∫ w, embImageRay (|(j : ℝ)| + w^2) j J v ∂ν) *
          tp12_partition_probe e t J v) ∧
    (∀ᵐ w ∂ν, ‖∫ v in Ioi (0 : ℝ),
      (embImageRay E j J v - embImageRay (|(j : ℝ)| + w^2) j J v) *
        tp12_partition_probe e t J v‖ ≤
      2 * ∫ v in Ioi (0 : ℝ), g v *
        Real.exp (-(2*Real.pi*t.val.2) * (|(J : ℝ)| + v^2))) := by
  let G : ℝ → ℝ := fun v => 2 * (g v *
    Real.exp (-(2*Real.pi*t.val.2) * (|(J : ℝ)| + v^2)))
  have hG : Integrable G (volume.restrict (Ioi 0)) := hgi.const_mul 2
  have hb : ∀ w, (∀ v, 0 ≤ v → |embImageRay (|(j : ℝ)| + w^2) j J v| ≤ g v) →
      ∀ v, 0 ≤ v → ‖(embImageRay E j J v - embImageRay (|(j : ℝ)| + w^2) j J v) *
        tp12_partition_probe e t J v‖ ≤ G v := by
    intro w hw v hv
    rw [Real.norm_eq_abs, abs_mul]
    have h3 := (abs_sub (embImageRay E j J v)
      (embImageRay (|(j : ℝ)| + w^2) j J v)).trans (add_le_add (h1 v hv) (hw v hv))
    have h4 := tp12_partition_probe_bound e t J v
    have h5 : 0 ≤ g v := (abs_nonneg _).trans (h1 v hv)
    calc
      _ ≤ (g v + g v) * Real.exp (-(2*Real.pi*t.val.2) * (|(J : ℝ)| + v^2)) :=
        mul_le_mul h3 h4 (abs_nonneg _) (by linarith)
      _ = _ := by dsimp [G]; ring
  have hm : Measurable (fun p : ℝ × ℝ =>
      (embImageRay E j J p.2 - embImageRay (|(j : ℝ)| + p.1^2) j J p.2) *
        tp12_partition_probe e t J p.2) :=
    (((embImageRay_measurable E j J).comp measurable_snd).sub
      (embImageRay_joint j J)).mul
        ((tp12_partition_probe_measurable e t J).comp measurable_snd)
  have hF : Integrable (Function.uncurry (fun w v =>
      (embImageRay E j J v - embImageRay (|(j : ℝ)| + w^2) j J v) *
        tp12_partition_probe e t J v)) (ν.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hd : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * G p.2)
        (ν.prod (volume.restrict (Ioi (0 : ℝ)))) :=
      (integrable_const (1 : ℝ)).prod_mul hG
    refine hd.mono' hm.aestronglyMeasurable ?_
    have ha1 : ∀ᵐ p ∂(ν.prod (volume.restrict (Ioi (0 : ℝ)))),
        ∀ v, 0 ≤ v → |embImageRay (|(j : ℝ)| + p.1^2) j J v| ≤ g v :=
      Measure.quasiMeasurePreserving_fst.ae h2
    have ha2 : ∀ᵐ p ∂(ν.prod (volume.restrict (Ioi (0 : ℝ)))), p.2 ∈ Ioi (0 : ℝ) :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [ha1, ha2] with p hp1 hp2
    rw [one_mul]
    exact hb p.1 hp1 p.2 (le_of_lt hp2)
  refine ⟨hF.integral_prod_left, ?_, ?_⟩
  · rw [integral_integral_swap hF]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro v hv
    have hv' : (0 : ℝ) < v := hv
    dsimp only
    have hi : Integrable (fun w => embImageRay (|(j : ℝ)| + w^2) j J v) ν := by
      refine (integrable_const (g v)).mono'
        ((embImageRay_joint j J).comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
      filter_upwards [h2] with w hw
      exact hw v hv'.le
    rw [integral_mul_const, integral_sub (integrable_const _) hi]
    simp
  · filter_upwards [h2] with w hw
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le hG
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    exact hb w hw v (le_of_lt hv)

/-- Reduced partition function of the change: one unit at energy `E` replaces
the distribution `ν` on the spin `j` ray, with its compensating continuum. -/
def embTheta (ν : Measure ℝ) (j : ℤ) (E : ℝ) (e : Bool) (t : EmbTau) : ℝ :=
  Real.sqrt t.val.2 * (tp11_fixed_probe e t j E - ∫ w, tp12_partition_probe e t j w ∂ν) +
    ∑' J : ℤ, Real.sqrt t.val.2 * ∫ v in Ioi (0 : ℝ),
      (embImageRay E j J v - ∫ w, embImageRay (|(j : ℝ)| + w^2) j J v ∂ν) *
        tp12_partition_probe e t J v

theorem embTheta_eq_average (e : Bool) (t : EmbTau) :
    embTheta ν j E e t = ∫ w, embPsi e t j E (|(j : ℝ)| + w^2) ∂ν := by
  obtain ⟨g, hg, hgm, h1, h2⟩ := emb_dominating ν R hR hν j E
  have hb : 0 < 2*Real.pi*t.val.2 := mul_pos (by positivity) t.property
  have hc (J : ℤ) := emb_average_channel ν R hR hν j E e t J (g J)
    (hg.row_integrable hgm _ hb J) (h1 J) (h2.mono fun w hw => hw J)
  have hint (J : ℤ) := (hc J).1.const_mul (Real.sqrt t.val.2)
  let B : ℤ → ℝ := fun J => Real.sqrt t.val.2 * (2 * ∫ v in Ioi (0 : ℝ), g J v *
    Real.exp (-(2*Real.pi*t.val.2) * (|(J : ℝ)| + v^2)))
  have hB : Summable B := ((hg.row_summable _ hb).mul_left 2).mul_left _
  have hbd : ∀ᵐ w ∂ν, ∀ J : ℤ, ‖Real.sqrt t.val.2 * ∫ v in Ioi (0 : ℝ),
      (embImageRay E j J v - embImageRay (|(j : ℝ)| + w^2) j J v) *
        tp12_partition_probe e t J v‖ ≤ B J := by
    rw [ae_all_iff]
    intro J
    filter_upwards [(hc J).2.2] with w hw
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left hw (Real.sqrt_nonneg _)
  have hsum : Summable (fun J : ℤ => ∫ w, ‖Real.sqrt t.val.2 * ∫ v in Ioi (0 : ℝ),
      (embImageRay E j J v - embImageRay (|(j : ℝ)| + w^2) j J v) *
        tp12_partition_probe e t J v‖ ∂ν) := by
    refine Summable.of_nonneg_of_le
      (fun J => integral_nonneg fun w => norm_nonneg _) (fun J => ?_) hB
    have h := integral_mono_ae (hint J).norm (integrable_const (B J))
      (hbd.mono fun w hw => hw J)
    simpa using h
  have hswap := integral_tsum_of_summable_integral_norm hint hsum
  have hp : Integrable (fun w => tp12_partition_probe e t j w) ν := by
    refine (integrable_const (1 : ℝ)).mono'
      (tp12_partition_probe_measurable e t j).aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    refine (tp12_partition_probe_bound e t j w).trans (Real.exp_le_one_iff.2 ?_)
    have : 0 ≤ |(j : ℝ)| + w^2 := by positivity
    nlinarith
  have htail : Integrable (fun w => ∑' J : ℤ, Real.sqrt t.val.2 * ∫ v in Ioi (0 : ℝ),
      (embImageRay E j J v - embImageRay (|(j : ℝ)| + w^2) j J v) *
        tp12_partition_probe e t J v) ν := by
    refine (integrable_const (∑' J, B J)).mono' ?_ ?_
    · refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ℤ))
        (f := fun s w => ∑ J ∈ s, Real.sqrt t.val.2 * ∫ v in Ioi (0 : ℝ),
          (embImageRay E j J v - embImageRay (|(j : ℝ)| + w^2) j J v) *
            tp12_partition_probe e t J v)
        (fun s => (integrable_finset_sum s (fun J _ => hint J)).aestronglyMeasurable) ?_
      filter_upwards [hbd] with w hw
      exact (Summable.of_norm_bounded B hB hw).hasSum
    · filter_upwards [hbd] with w hw
      exact tsum_of_norm_bounded hB.hasSum hw
  unfold embPsi
  have hprobe (w : ℝ) : tp11_fixed_probe e t j (|(j : ℝ)| + w^2) =
      tp12_partition_probe e t j w := rfl
  simp only [hprobe]
  have hhead : Integrable (fun w => Real.sqrt t.val.2 *
      (tp11_fixed_probe e t j E - tp12_partition_probe e t j w)) ν :=
    ((integrable_const _).sub hp).const_mul _
  rw [integral_add hhead htail, integral_const_mul,
    integral_sub (integrable_const _) hp, ← hswap]
  unfold embTheta
  congr 1
  · simp
  · apply tsum_congr
    intro J
    rw [integral_const_mul, (hc J).2.1]

/-- Step A: the change and its compensation together are S-invariant. -/
theorem embTheta_S (e : Bool) (t : EmbTau) :
    embTheta ν j E e (tp12e_Spoint t) = embTheta ν j E e t := by
  rw [embTheta_eq_average ν R hR hν, embTheta_eq_average ν R hR hν]
  simp only [embPsi_S]

end Average

/-! ### The interval defects -/

theorem emb_cell_eq_theta {X : Type*} (A : DensityBand ℤ X) (f : X) (e : Bool) (t : EmbTau)
    (z : ℤ × ℕ) :
    Real.sqrt t.val.2 * tp10_balanced_contribution
      (fun z : ℤ × ℕ => tp12_partition_probe e t z.1
        (barycenter (A.p f z.1) (A.local_rec f z.1) z.2))
      (fun z : ℤ × ℕ => ∫ u, tp12_partition_probe e t z.1 u
        ∂(quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure)
      (fun z : ℤ × (ℤ × ℕ) => ∫ u, tp12e_W z.1 u *
        tp12_partition_probe e t z.1 u *
        term A (positiveWrapper embKernels) f z.1 u z.2 ∂μh) z =
    embTheta (quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure z.1
      (|(z.1 : ℝ)| + (barycenter (A.p f z.1) (A.local_rec f z.1) z.2)^2) e t := by
  unfold tp10_balanced_contribution embTheta
  rw [mul_add, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro J
  congr 1
  rw [tp12e_halfline_measure]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v _
  dsimp only
  have h : term A (positiveWrapper embKernels) f J v z =
      embKernels.k J z.1 v (barycenter (A.p f z.1) (A.local_rec f z.1) z.2) -
      ∫ w, embKernels.k J z.1 v w
        ∂(quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure := by
    unfold term response
    rw [signed_integral_eq_defect]
    rfl
  rw [h]
  simp only [emb_imageRay_eq_kernel, integral_const_mul]
  ring

/-- Equation (2.23) of the paper for the actual kernel: each interval defect
plus its compensation is invariant under `τ ↦ -1/τ`. -/
theorem emb_cell_S {X : Type*} (A : DensityBand ℤ X) (f : X) (e : Bool) (t : EmbTau)
    (z : ℤ × ℕ) :
    let Q := fun t : EmbTau => tp10_balanced_contribution
      (fun z : ℤ × ℕ => tp12_partition_probe e t z.1
        (barycenter (A.p f z.1) (A.local_rec f z.1) z.2))
      (fun z : ℤ × ℕ => ∫ u, tp12_partition_probe e t z.1 u
        ∂(quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure)
      (fun z : ℤ × (ℤ × ℕ) => ∫ u, tp12e_W z.1 u *
        tp12_partition_probe e t z.1 u *
        term A (positiveWrapper embKernels) f z.1 u z.2 ∂μh) z
    Real.sqrt (tp12e_Spoint t).val.2 * Q (tp12e_Spoint t) =
      Real.sqrt t.val.2 * Q t := by
  dsimp only
  rw [emb_cell_eq_theta, emb_cell_eq_theta]
  let c := quantileCell (A.p f z.1) (A.local_rec f z.1) z.2
  have hl : 0 ≤ c.l := (boundary_spec (A.p f z.1) z.2).1
  apply embTheta_S c.measure c.r (hl.trans c.ordered)
  filter_upwards [density_measure_support c] with w hw
  exact ⟨hl.trans hw.1, hw.2⟩

end
end WP14.Terminal
