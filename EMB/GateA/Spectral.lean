import Mathlib
import EMB.GateA.Base

/-! Gate A: spectral Fourier identity (Appendix D), from R82b. -/

open MeasureTheory Set
open scoped ENNReal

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
open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open Wariorge.BalancedPoincare Wariorge.SpinfulSpectralTests
open scoped MatrixGroups

-- Canonical inverse residue and the translated lower row of its lift.
def tp13_canonical_matrix (m d : ℕ) (hc : Nat.Coprime d m) (k : ℤ) : SL(2, ℤ) :=
  let a := Nat.gcdA d m % (m : ℤ)
  let q := Nat.gcdA d m / (m : ℤ)
  ⟨!![a, a*k-Nat.gcdB d m-(d : ℤ)*q;
      (m : ℤ), (d : ℤ)+(m : ℤ)*k], by
    rw [Matrix.det_fin_two]
    change a*((d : ℤ)+(m : ℤ)*k) -
      (a*k-Nat.gcdB d m-(d : ℤ)*q)*(m : ℤ) = 1
    have h := tp13_residue_bezout m d hc
    have hq : a+(m : ℤ)*q = Nat.gcdA d m := Int.emod_add_ediv _ _
    linear_combination h + (d : ℤ)*hq⟩

theorem tp13_canonical_matrix_row (m d : ℕ) (hc : Nat.Coprime d m) (k : ℤ) :
    tp11_modular_lower_row (tp13_canonical_matrix m d hc k) =
      ((m : ℤ),(d : ℤ)+(m : ℤ)*k) := rfl

theorem tp13_canonical_inverse_phase (m d : ℕ) (hm : 0 < m)
    (hc : Nat.Coprime d m) (k j : ℤ) :
    let a := Nat.gcdA d m % (m : ℤ)
    0 ≤ a ∧ a < (m : ℤ) ∧ ((d : ℤ)*a) % (m : ℤ) = 1 % (m : ℤ) ∧
      tp12_spinPhase ((↑(Nat.gcdA d m) : ℝ)/(m : ℝ)) (j : ℝ) =
        tp12_spinPhase ((a : ℝ)/(m : ℝ)) (j : ℝ) := by
  dsimp only
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  refine ⟨Int.emod_nonneg _ hmZ.ne', Int.emod_lt_of_pos _ hmZ,
    tp13_residue_inverse m d hc, ?_⟩
  have h := Int.emod_add_ediv (Nat.gcdA d m) (m : ℤ)
  have hR : ((Nat.gcdA d m % (m : ℤ) : ℤ) : ℝ) +
      (m : ℝ)*((Nat.gcdA d m / (m : ℤ) : ℤ) : ℝ) =
      (Nat.gcdA d m : ℝ) := by exact_mod_cast h
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have he : (Nat.gcdA d m : ℝ)/(m : ℝ) =
      ((Nat.gcdA d m % (m : ℤ) : ℤ) : ℝ)/(m : ℝ) +
      ((Nat.gcdA d m / (m : ℤ) : ℤ) : ℝ) := by
    field_simp [hmR] <;> nlinarith [hR]
  rw [he, tp13_spinPhase_integer_shift]

theorem tp13_canonical_coordinates (m d : ℕ) (hm : 0 < m)
    (hc : Nat.Coprime d m) (k : ℤ) (z : ℍ) :
    let a : ℝ := (Nat.gcdA d m % (m : ℤ) : ℤ)
    let u := z.re+(d : ℝ)/(m : ℝ)+(k : ℝ)
    let t := tp11_upper_torus (tp13_canonical_matrix m d hc k • z)
    t.x = a/(m : ℝ)-u/((m : ℝ)^2*(u^2+z.im^2)) ∧
      t.y = z.im/((m : ℝ)^2*(u^2+z.im^2)) := by
  dsimp only
  have hmZ : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hh := tp13_actual_complex_modular_image (tp13_canonical_matrix m d hc k) z
    (by change (m : ℤ) ≠ 0; exact hmZ)
  change ((tp13_canonical_matrix m d hc k • z : ℍ) : ℂ) =
    ((Nat.gcdA d m % (m : ℤ) : ℤ) : ℂ)/(m : ℂ) -
      1/((m : ℂ)^2*((z : ℂ)+(((d : ℤ)+(m : ℤ)*k : ℤ) : ℂ)/(m : ℂ))) at hh
  have hz : (z : ℂ)+(((d : ℤ)+(m : ℤ)*k : ℤ) : ℂ)/(m : ℂ) =
      Complex.mk (z.re+(d : ℝ)/(m : ℝ)+(k : ℝ)) z.im := by
    push_cast
    rw [add_div, mul_div_cancel_left₀ _ hmC]
    have hd : (d : ℂ)/(m : ℂ) = ((d : ℝ)/(m : ℝ) : ℝ) := by
      push_cast <;> rfl
    rw [hd]
    apply Complex.ext
    · change z.re + ((d : ℝ)/(m : ℝ)+(k : ℝ)) = _
      change z.re + ((d : ℝ)/(m : ℝ)+(k : ℝ)) = z.re+(d : ℝ)/(m : ℝ)+(k : ℝ)
      ring
    · change z.im + (0+0) = z.im
      ring
  rw [hz] at hh
  have h := tp13_fraction_coordinates
    (↑(Nat.gcdA d m % (m : ℤ)) : ℝ) (m : ℝ)
    (z.re+(d : ℝ)/(m : ℝ)+(k : ℝ)) z.im hmR z.im_pos
  change ((tp13_canonical_matrix m d hc k • z : ℍ) : ℂ).re = _ ∧
    ((tp13_canonical_matrix m d hc k • z : ℍ) : ℂ).im = _
  rw [hh]
  push_cast at h ⊢
  exact h

def tp13_coordinate_nat_m (p : tp13_PositiveCoordinates) : ℕ := p.m.toNat
def tp13_coordinate_nat_d (p : tp13_PositiveCoordinates) : ℕ := p.r.toNat

theorem tp13_coordinate_nat_data (p : tp13_PositiveCoordinates) :
    let m := tp13_coordinate_nat_m p
    let d := tp13_coordinate_nat_d p
    (m : ℤ) = p.m ∧ (d : ℤ) = p.r ∧ 0 < m ∧ d < m ∧ Nat.Coprime d m := by
  dsimp only [tp13_coordinate_nat_m, tp13_coordinate_nat_d]
  have hm := Int.toNat_of_nonneg p.positive.le
  have hd := Int.toNat_of_nonneg p.residue_nonneg
  refine ⟨hm, hd, ?_, ?_, ?_⟩
  · exact Int.ofNat_lt.mp (by rw [hm]; exact p.positive)
  · exact Int.ofNat_lt.mp (by rw [hd,hm]; exact p.residue_lt)
  · apply Nat.isCoprime_iff_coprime.mp
    rw [hd,hm]
    exact p.primitive.symm

theorem tp13_coordinate_canonical_row (σ : CompactIntegral) (j : ℤ)
    (p : tp13_PositiveCoordinates) (z : ℍ) :
    cosetTerm tp11_actualCosetGeometry σ j (tp11_upper_torus z)
      (tp13_coordinate_class p) =
      rowTerm σ j (tp11_upper_torus
        (tp13_canonical_matrix (tp13_coordinate_nat_m p) (tp13_coordinate_nat_d p)
          (tp13_coordinate_nat_data p).2.2.2.2 p.k • z)) := by
  let g := tp13_canonical_matrix (tp13_coordinate_nat_m p) (tp13_coordinate_nat_d p)
          (tp13_coordinate_nat_data p).2.2.2.2 p.k
  have hg : tp11_modular_lower_row g = (p.m,p.r+p.m*p.k) := by
    dsimp only [g]
    rw [tp13_canonical_matrix_row, (tp13_coordinate_nat_data p).1,
      (tp13_coordinate_nat_data p).2.1]
  have he : tp11_torus_upper (tp11_upper_torus z) = z := by
    apply UpperHalfPlane.ext
    exact Complex.ext rfl rfl
  change rowTerm σ j (tp11_upper_torus
    (tp11_cosetRep (tp13_coordinate_class p) • tp11_torus_upper (tp11_upper_torus z))) = _
  rw [he]
  apply tp13_row_representative_independent
  have h := Quotient.exact (tp11_cosetRep_spec (tp13_coordinate_class p))
  change tp11_modular_lower_row (tp11_cosetRep (tp13_coordinate_class p)) =
     (p.m,p.r+p.m*p.k) ∨
    tp11_modular_lower_row (tp11_cosetRep (tp13_coordinate_class p)) =
      tp11_rowSign (p.m,p.r+p.m*p.k) at h
  rw [← hg] at h
  simpa [tp11_rowSign, tp11_modular_lower_row] using h

-- Pointwise factorization retains the energy-independent subtraction explicitly.
theorem tp13_profile_pointwise_factor (m y u a E : ℝ) (j : ℤ)
    (hm : 0 < m) (hy : 0 < y) :
    tp12_spinPhase (a/m) (j : ℝ) * tp12_balancedRowProfile m y u E (j : ℝ) =
      ((Real.sqrt y : ℂ)/(m : ℂ)*(Real.sqrt (y^2+u^2) : ℂ)⁻¹) *
        ((expReading (y/(m^2*(u^2+y^2))) E : ℂ) *
          tp12_spinPhase (a/m-u/(m^2*(u^2+y^2))) (j : ℝ) -
          tp12_spinPhase (a/m) (j : ℝ)) := by
  unfold tp12_balancedRowProfile expReading
  have h := tp13_profile_exp_factor m y u a E (j : ℝ) hm hy
  rw [← h]
  ring

theorem tp13_signed_profile_integral (p n : Measure ℝ)
    [IsFiniteMeasure p] [IsFiniteMeasure n] (Z : ℝ) (hZ : 0 ≤ Z)
    (hp : ∀ᵐ z ∂p, |z| ≤ Z) (hn : ∀ᵐ z ∂n, |z| ≤ Z)
    (hi : ∀ f : ℝ → ℝ, Continuous f → Integrable f p ∧ Integrable f n)
    (hb : Balanced (fromMeasures p n Z hZ hp hn hi))
    (m y u a : ℝ) (j : ℤ) (hm : 0 < m) (hy : 0 < y)
    (t : Torus) (hx : t.x = a/m-u/(m^2*(u^2+y^2)))
    (ht : t.y = y/(m^2*(u^2+y^2))) :
    Integrable (fun E => tp12_balancedRowProfile m y u E (j : ℝ)) p ∧
    Integrable (fun E => tp12_balancedRowProfile m y u E (j : ℝ)) n ∧
    rowTerm (fromMeasures p n Z hZ hp hn hi) j t =
      tp12_spinPhase (a/m) (j : ℝ) *
        ((∫ E, tp12_balancedRowProfile m y u E (j : ℝ) ∂p) -
          ∫ E, tp12_balancedRowProfile m y u E (j : ℝ) ∂n) := by
  let P := tp12_spinPhase (a/m) (j : ℝ)
  let Q := tp12_spinPhase t.x (j : ℝ)
  let W : ℂ := Real.sqrt t.y
  let f : ℝ → ℝ := expReading t.y
  let F : ℝ → ℂ := fun E => tp12_balancedRowProfile m y u E (j : ℝ)
  have hP : P ≠ 0 := by
    unfold P tp12_spinPhase
    exact Complex.exp_ne_zero _
  have hW : W = (Real.sqrt y : ℂ)/(m : ℂ)*(Real.sqrt (y^2+u^2) : ℂ)⁻¹ := by
    dsimp only [W]
    rw [ht, tp13_row_sqrt_normalization m u y hm hy]
    push_cast
    ring
  have hF (E : ℝ) : P * F E = W*((f E : ℂ)*Q-P) := by
    rw [hW]
    dsimp only [F,P,Q,f]
    rw [hx,ht]
    exact tp13_profile_pointwise_factor m y u a E j hm hy
  have hf : Continuous f := by
    unfold f expReading
    fun_prop
  have hcalc (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : Integrable f μ) :
      Integrable F μ ∧
      P*(∫ E, F E ∂μ) =
        W*((↑(∫ E, f E ∂μ) : ℂ)*Q-(μ.real univ : ℂ)*P) := by
    have hfC : Integrable (fun E => (f E : ℂ)) μ :=
      Complex.ofRealCLM.integrable_comp hμ
    have hR : Integrable (fun E => W*((f E : ℂ)*Q-P)) μ :=
      ((hfC.mul_const Q).sub (integrable_const P)).const_mul W
    have hPF : Integrable (fun E => P*F E) μ :=
      hR.congr (Filter.Eventually.of_forall fun E => (hF E).symm)
    have hFi : Integrable F μ := by
      apply (hPF.const_mul P⁻¹).congr
      filter_upwards [] with E
      change P⁻¹ * (P * F E) = F E
      rw [← mul_assoc, inv_mul_cancel₀ hP, one_mul]
    refine ⟨hFi, ?_⟩
    rw [← integral_const_mul]
    simp_rw [hF]
    rw [integral_const_mul, integral_sub (hfC.mul_const Q) (integrable_const P),
      integral_mul_const, integral_const]
    have hcast : (∫ E, (f E : ℂ) ∂μ) = (↑(∫ E, f E ∂μ) : ℂ) := by
      exact Complex.ofRealCLM.integral_comp_comm hμ
    rw [hcast]
    simp [Complex.real_smul]
  obtain ⟨hip, hip'⟩ := hcalc p (hi f hf).1
  obtain ⟨hin, hin'⟩ := hcalc n (hi f hf).2
  refine ⟨hip,hin,?_⟩
  change signedEval p n (fun _ => 1) = 0 at hb
  rw [signed_mass] at hb
  have hmass : p.real univ = n.real univ := sub_eq_zero.mp hb
  have he : (fromMeasures p n Z hZ hp hn hi).eval (expDifference t.y) =
      (∫ E, f E ∂p)-(∫ E, f E ∂n) := by
    change signedEval p n (fun E => f E-1) = _
    unfold signedEval
    rw [integral_sub (hi f hf).1 (integrable_const 1),
      integral_sub (hi f hf).2 (integrable_const 1)]
    simp only [integral_const, smul_eq_mul, mul_one]
    rw [hmass]
    ring
  unfold rowTerm
  rw [tp13_rowPhase_eq_spinPhase, he]
  change (↑(Real.sqrt t.y*((∫ E, f E ∂p)-(∫ E, f E ∂n))) : ℂ)*Q =
    P*((∫ E, F E ∂p)-(∫ E, F E ∂n))
  calc
    _ = P*(∫ E, F E ∂p)-P*(∫ E, F E ∂n) := by
      rw [hip',hin',hmass]
      push_cast
      change W * (_ - _) * Q = _
      ring
    _ = _ := (mul_sub P _ _).symm

theorem tp13_actual_signed_row_profile (p n : Measure ℝ)
    [IsFiniteMeasure p] [IsFiniteMeasure n] (Z : ℝ) (hZ : 0 ≤ Z)
    (hp : ∀ᵐ z ∂p, |z| ≤ Z) (hn : ∀ᵐ z ∂n, |z| ≤ Z)
    (hi : ∀ f : ℝ → ℝ, Continuous f → Integrable f p ∧ Integrable f n)
    (hb : Balanced (fromMeasures p n Z hZ hp hn hi))
    (j : ℤ) (c : tp13_PositiveCoordinates) (z : ℍ) :
    let m := tp13_coordinate_nat_m c
    let d := tp13_coordinate_nat_d c
    let a := Nat.gcdA d m % (m : ℤ)
    let u := z.re+(d : ℝ)/(m : ℝ)+(c.k : ℝ)
    cosetTerm tp11_actualCosetGeometry (fromMeasures p n Z hZ hp hn hi) j
      (tp11_upper_torus z) (tp13_coordinate_class c) =
      tp12_spinPhase ((a : ℝ)/(m : ℝ)) (j : ℝ) *
        ((∫ E, tp12_balancedRowProfile (m : ℝ) z.im u E (j : ℝ) ∂p) -
          ∫ E, tp12_balancedRowProfile (m : ℝ) z.im u E (j : ℝ) ∂n) := by
  dsimp only
  rw [tp13_coordinate_canonical_row]
  have hd := tp13_coordinate_nat_data c
  have hx := tp13_canonical_coordinates _ _ hd.2.2.1 hd.2.2.2.2 c.k z
  exact (tp13_signed_profile_integral p n Z hZ hp hn hi hb _ _ _ _ j
    (by exact_mod_cast hd.2.2.1) z.im_pos _ hx.1 hx.2).2.2

theorem tp13_nonidentity_signed_row_profile (p n : Measure ℝ)
    [IsFiniteMeasure p] [IsFiniteMeasure n] (Z : ℝ) (hZ : 0 ≤ Z)
    (hp : ∀ᵐ z ∂p, |z| ≤ Z) (hn : ∀ᵐ z ∂n, |z| ≤ Z)
    (hi : ∀ f : ℝ → ℝ, Continuous f → Integrable f p ∧ Integrable f n)
    (hb : Balanced (fromMeasures p n Z hZ hp hn hi))
    (j : ℤ) (q : tp11_primitiveClass) (hq : q ≠ tp13_identity_class) (z : ℍ) :
    ∃ c : tp13_PositiveCoordinates, tp13_coordinate_class c = q ∧
      let m := tp13_coordinate_nat_m c
      let d := tp13_coordinate_nat_d c
      let a := Nat.gcdA d m % (m : ℤ)
      let u := z.re+(d : ℝ)/(m : ℝ)+(c.k : ℝ)
      (a,(d : ℤ)) ∈ tp13_modularResidues m ∧
      cosetTerm tp11_actualCosetGeometry (fromMeasures p n Z hZ hp hn hi) j
        (tp11_upper_torus z) q =
        tp12_spinPhase ((a : ℝ)/(m : ℝ)) (j : ℝ) *
          ((∫ E, tp12_balancedRowProfile (m : ℝ) z.im u E (j : ℝ) ∂p) -
            ∫ E, tp12_balancedRowProfile (m : ℝ) z.im u E (j : ℝ) ∂n) := by
  obtain ⟨i,hi'⟩ := tp13_full_coordinate_equiv.surjective q
  cases i with
  | none =>
    change tp13_identity_class = q at hi'
    exact (hq hi'.symm).elim
  | some c =>
    change tp13_coordinate_class c = q at hi'
    refine ⟨c,hi',?_,?_⟩
    · exact (tp13_residue_membership _ _).2
        ⟨_,(tp13_coordinate_nat_data c).2.2.2.1,
          (tp13_coordinate_nat_data c).2.2.2.2,rfl⟩
    · rw [← hi']
      exact tp13_actual_signed_row_profile p n Z hZ hp hn hi hb j c z

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open Wariorge.BalancedPoincare Wariorge.SpinfulSpectralTests
open UpperHalfPlane

theorem tp13_fourier_integral_norm_summable (σ : CompactIntegral)
    (j J : ℤ) (y : ℝ) (hy : 0 < y)
    (hi : ∀ i, IntegrableOn (tp13_actualFourierTerm σ j J y hy i) (Ico 0 1)) :
    Summable (fun i => ∫ x in Ico (0 : ℝ) 1,
      ‖tp13_actualFourierTerm σ j J y hy i x‖) := by
  obtain ⟨b,hb,hm⟩ := tp13_fourier_uniform_majorant σ j J y hy
  apply Summable.of_nonneg_of_le (fun i => integral_nonneg fun x => norm_nonneg _) _ hb
  intro i
  have h := integral_mono_ae (hi i).norm
    (integrable_const (b i) : Integrable (fun _ : ℝ => b i) (volume.restrict (Ico 0 1)))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
      exact hm x hx i)
  simpa [integral_const, Measure.real, Real.volume_Ico] using h

theorem tp13_fourier_coeff_norm_summable (σ : CompactIntegral)
    (j J : ℤ) (y : ℝ) (hy : 0 < y)
    (hi : ∀ i, IntegrableOn (tp13_actualFourierTerm σ j J y hy i) (Ico 0 1)) :
    Summable (fun i => ‖∫ x in Ico (0 : ℝ) 1,
      tp13_actualFourierTerm σ j J y hy i x‖) := by
  exact Summable.of_nonneg_of_le (fun i => norm_nonneg _) 
    (fun i => norm_integral_le_integral_norm _) 
    (tp13_fourier_integral_norm_summable σ j J y hy hi)

theorem tp13_signed_fourier_coordinate_reindex (p n : Measure ℝ)
    [IsFiniteMeasure p] [IsFiniteMeasure n] (Z : ℝ) (hZ : 0 ≤ Z)
    (hp : ∀ᵐ z ∂p, |z| ≤ Z) (hn : ∀ᵐ z ∂n, |z| ≤ Z)
    (hi : ∀ f : ℝ → ℝ, Continuous f → Integrable f p ∧ Integrable f n)
    (j J : ℤ) (y : ℝ) (hy : 0 < y) :
    (∫ x in Ico (0 : ℝ) 1, ∑' i,
      tp13_actualFourierTerm (fromMeasures p n Z hZ hp hn hi) j J y hy i x) =
      ∑' c : Option tp13_PositiveCoordinates, ∫ x in Ico (0 : ℝ) 1,
        tp13_actualFourierTerm (fromMeasures p n Z hZ hp hn hi) j J y hy
          (tp13_full_coordinate_equiv c) x := by
  rw [tp13_signed_fourier_interchange p n Z hZ hp hn hi j J y hy]
  exact (tp13_full_coordinate_equiv.tsum_eq _).symm

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open Wariorge.BalancedPoincare
open Wariorge.SpinfulSpectralTests
open Matrix Matrix.SpecialLinearGroup
open ModularGroup UpperHalfPlane
open scoped MatrixGroups BigOperators

-- Step 3.1
set_option maxHeartbeats 2000000 in
theorem tp13_fourier_dependent_reindex
    (σ : CompactIntegral) (j J : ℤ) (y : ℝ) (hy : 0 < y)
    (hi : ∀ i, IntegrableOn (tp13_actualFourierTerm σ j J y hy i) (Ico 0 1)) :
    (∫ x in Ico (0 : ℝ) 1, ∑' i, tp13_actualFourierTerm σ j J y hy i x) =
      (∫ x in Ico (0 : ℝ) 1, tp13_actualFourierTerm σ j J y hy tp13_identity_class x) +
      ∑' m : {m : ℤ // 0 < m},
        ∑' r : {r : ℤ // 0 ≤ r ∧ r < m.val ∧ IsCoprime m.val r},
          ∑' k : ℤ, ∫ x in Ico (0 : ℝ) 1,
            tp13_actualFourierTerm σ j J y hy (tp13_dependent_coset_equiv (some ⟨m, r, k⟩)) x := by
  let G : tp11_primitiveClass → ℂ := fun i => ∫ x in Ico (0 : ℝ) 1, tp13_actualFourierTerm σ j J y hy i x
  let F : Option tp13_DependentIndex → ℂ := fun i => G (tp13_dependent_coset_equiv i)
  have hGnorm : Summable (fun i => ‖G i‖) := tp13_fourier_coeff_norm_summable σ j J y hy hi
  have hFnorm : Summable (fun i => ‖F i‖) := hGnorm.comp_injective tp13_dependent_coset_equiv.injective
  have hSomeNorm : Summable (fun q : tp13_DependentIndex => ‖F (some q)‖) :=
    hFnorm.comp_injective (fun a b h => Option.some.inj h)
  have hSome : Summable (fun q : tp13_DependentIndex => F (some q)) := hSomeNorm.of_norm
  have hNone : F none = G tp13_identity_class := by rfl
  let e : Unit ⊕ tp13_DependentIndex ≃ Option tp13_DependentIndex :=
    { toFun := Sum.elim (fun _ => none) some
      invFun := fun i => match i with
        | none => Sum.inl ()
        | some q => Sum.inr q
      left_inv := by
        intro i
        cases i with
        | inl u => cases u; rfl
        | inr q => rfl
      right_inv := by intro i; cases i <;> rfl }
  have hUnit : Summable (fun _ : Unit => F none) := Summable.of_finite
  have hSplit : (∑' i : Option tp13_DependentIndex, F i) = F none + ∑' q : tp13_DependentIndex, F (some q) := by
    calc
      _ = ∑' i : Unit ⊕ tp13_DependentIndex, F (e i) := (e.tsum_eq F).symm
      _ = (∑' _ : Unit, F none) + ∑' q : tp13_DependentIndex, F (some q) := by
        exact Summable.tsum_sum hUnit hSome
      _ = _ := by simp
  have hNested : (∑' q : tp13_DependentIndex, F (some q)) =
      ∑' m : {m : ℤ // 0 < m},
        ∑' r : {r : ℤ // 0 ≤ r ∧ r < m.val ∧ IsCoprime m.val r},
          ∑' k : ℤ, F (some ⟨m, r, k⟩) := by
    calc
      _ = ∑' m : {m : ℤ // 0 < m},
          ∑' q : {r : ℤ // 0 ≤ r ∧ r < m.val ∧ IsCoprime m.val r} × ℤ,
            F (some ⟨m, q⟩) := hSome.tsum_sigma
      _ = _ := by
        apply tsum_congr
        intro m
        have hmNorm : Summable (fun q : {r : ℤ // 0 ≤ r ∧ r < m.val ∧ IsCoprime m.val r} × ℤ => ‖F (some ⟨m, q⟩)‖) :=
          hSomeNorm.comp_injective (fun a b h => by cases h; rfl)
        have hm : Summable (fun q : {r : ℤ // 0 ≤ r ∧ r < m.val ∧ IsCoprime m.val r} × ℤ => F (some ⟨m, q⟩)) := hmNorm.of_norm
        exact hm.tsum_prod
  rw [tp13_fourier_integral_interchange_of_integrable σ j J y hy hi]
  change (∑' i, G i) = _
  calc
    _ = ∑' q : Option tp13_DependentIndex, F q := (tp13_dependent_coset_equiv.tsum_eq G).symm
    _ = F none + ∑' q : tp13_DependentIndex, F (some q) := hSplit
    _ = G tp13_identity_class + ∑' m : {m : ℤ // 0 < m},
      ∑' r : {r : ℤ // 0 ≤ r ∧ r < m.val ∧ IsCoprime m.val r}, ∑' k : ℤ, F (some ⟨m, r, k⟩) := by rw [hNone, hNested]
    _ = _ := rfl

theorem tp13_signed_fourier_dependent_reindex
    (p n : Measure ℝ) [IsFiniteMeasure p] [IsFiniteMeasure n]
    (Z : ℝ) (hZ : 0 ≤ Z) (hp : ∀ᵐ z ∂p, |z| ≤ Z) (hn : ∀ᵐ z ∂n, |z| ≤ Z)
    (hi : ∀ f : ℝ → ℝ, Continuous f → Integrable f p ∧ Integrable f n)
    (j J : ℤ) (y : ℝ) (hy : 0 < y) :
    let σ := fromMeasures p n Z hZ hp hn hi
    (∫ x in Ico (0 : ℝ) 1, ∑' i, tp13_actualFourierTerm σ j J y hy i x) =
      (∫ x in Ico (0 : ℝ) 1, tp13_actualFourierTerm σ j J y hy tp13_identity_class x) +
      ∑' m : {m : ℤ // 0 < m},
        ∑' r : {r : ℤ // 0 ≤ r ∧ r < m.val ∧ IsCoprime m.val r},
          ∑' k : ℤ, ∫ x in Ico (0 : ℝ) 1,
            tp13_actualFourierTerm σ j J y hy (tp13_dependent_coset_equiv (some ⟨m, r, k⟩)) x := by
  dsimp only
  exact tp13_fourier_dependent_reindex (fromMeasures p n Z hZ hp hn hi) j J y hy
    (fun i => tp13_signed_fourierTerm_integrable p n Z hZ hp hn hi j J y hy i)

-- Step 3.2
def tp13_positiveDenominatorEquiv : ℕ ≃ {m : ℤ // 0 < m} where
  toFun n := ⟨(n : ℤ) + 1, by positivity⟩
  invFun m := (m.val - 1).toNat
  left_inv := by intro n; simp
  right_inv := by
    intro m
    apply Subtype.ext
    change ((m.val - 1).toNat : ℤ) + 1 = m.val
    rw [Int.toNat_of_nonneg (by omega)]
    ring

theorem tp13_positiveDenominatorEquiv_val (n : ℕ) :
    (tp13_positiveDenominatorEquiv n).val = (n : ℤ) + 1 := rfl

def tp13_NatPrimitiveResidue (m : ℕ) := {d : ℕ // d < m ∧ Nat.Coprime d m}
def tp13_IntPrimitiveResidue (m : ℕ) := {r : ℤ // 0 ≤ r ∧ r < (m : ℤ) ∧ IsCoprime (m : ℤ) r}

def tp13_primitiveResidueEquiv (m : ℕ) : tp13_IntPrimitiveResidue m ≃ tp13_NatPrimitiveResidue m where
  toFun r := by
    have hr := Int.toNat_of_nonneg r.property.1
    refine ⟨r.val.toNat, ?_, ?_⟩
    · exact Int.ofNat_lt.mp (by rw [hr]; exact r.property.2.1)
    · apply Nat.isCoprime_iff_coprime.mp
      rw [hr]
      exact r.property.2.2.symm
  invFun d := by
    refine ⟨(d.val : ℤ), ?_, ?_, ?_⟩
    · positivity
    · exact_mod_cast d.property.1
    · refine ⟨Nat.gcdB d.val m, Nat.gcdA d.val m, ?_⟩
      have h := tp13_residue_bezout m d.val d.property.2
      linarith
  left_inv := by
    intro r
    apply Subtype.ext
    exact Int.toNat_of_nonneg r.property.1
  right_inv := by intro d; apply Subtype.ext; simp

def tp13_canonicalResiduePair (m : ℕ) (d : tp13_NatPrimitiveResidue m) : ℤ × ℤ :=
  (Nat.gcdA d.val m % (m : ℤ), (d.val : ℤ))

theorem tp13_canonicalResiduePair_mem (m : ℕ) (d : tp13_NatPrimitiveResidue m) :
    tp13_canonicalResiduePair m d ∈ tp13_modularResidues m := by
  apply (tp13_residue_membership m _).2
  exact ⟨d.val, d.property.1, d.property.2, rfl⟩

theorem tp13_canonicalResiduePair_injective (m : ℕ) : Function.Injective (tp13_canonicalResiduePair m) := by
  intro d e h
  apply Subtype.ext
  have h' := congrArg Prod.snd h
  change (d.val : ℤ) = (e.val : ℤ) at h'
  exact_mod_cast h'

theorem tp13_canonicalResiduePair_surjective (m : ℕ) (p : {p : ℤ × ℤ // p ∈ tp13_modularResidues m}) :
    ∃ d : tp13_NatPrimitiveResidue m, tp13_canonicalResiduePair m d = p.val := by
  obtain ⟨d, hd, hc, he⟩ := (tp13_residue_membership m p.val).1 p.property
  exact ⟨⟨d, hd, hc⟩, he.symm⟩

def tp13_canonicalResidueEquiv (m : ℕ) : tp13_NatPrimitiveResidue m ≃ {p : ℤ × ℤ // p ∈ tp13_modularResidues m} :=
  Equiv.ofBijective (fun d => ⟨tp13_canonicalResiduePair m d, tp13_canonicalResiduePair_mem m d⟩) (by
    constructor
    · intro d e h
      apply tp13_canonicalResiduePair_injective m
      exact congrArg Subtype.val h
    · intro p
      obtain ⟨d, hd⟩ := tp13_canonicalResiduePair_surjective m p
      exact ⟨d, Subtype.ext hd⟩)

def tp13_integerCanonicalResidueEquiv (m : ℕ) : tp13_IntPrimitiveResidue m ≃ {p : ℤ × ℤ // p ∈ tp13_modularResidues m} :=
  (tp13_primitiveResidueEquiv m).trans (tp13_canonicalResidueEquiv m)

theorem tp13_integerCanonicalResidueEquiv_snd (m : ℕ) (r : tp13_IntPrimitiveResidue m) :
    (tp13_integerCanonicalResidueEquiv m r).val.2 = r.val := by
  change (r.val.toNat : ℤ) = r.val
  exact Int.toNat_of_nonneg r.property.1

theorem tp13_canonicalResiduePair_inverse (m : ℕ) (hm : 0 < m) (d : tp13_NatPrimitiveResidue m) :
    let p := tp13_canonicalResiduePair m d
    0 ≤ p.1 ∧ p.1 < (m : ℤ) ∧ (p.2 * p.1) % (m : ℤ) = 1 % (m : ℤ) := by
  dsimp only [tp13_canonicalResiduePair]
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  exact ⟨Int.emod_nonneg _ hmZ.ne', Int.emod_lt_of_pos _ hmZ, tp13_residue_inverse m d.val d.property.2⟩

theorem tp13_canonicalResiduePair_unique (m : ℕ) (p : {p : ℤ × ℤ // p ∈ tp13_modularResidues m}) :
    ∃! d : tp13_NatPrimitiveResidue m, tp13_canonicalResiduePair m d = p.val := by
  obtain ⟨d, hd⟩ := tp13_canonicalResiduePair_surjective m p
  refine ⟨d, hd, ?_⟩
  intro e he
  apply tp13_canonicalResiduePair_injective m
  exact he.trans hd.symm

theorem tp13_denominator_tsum_reindex (F : {m : ℤ // 0 < m} → ℂ) :
    (∑' m, F m) = ∑' n : ℕ, F (tp13_positiveDenominatorEquiv n) := (tp13_positiveDenominatorEquiv.tsum_eq F).symm

theorem tp13_residue_tsum_reindex (m : ℕ) (F : tp13_IntPrimitiveResidue m → ℂ) :
    (∑' r, F r) = ∑' p : {p : ℤ × ℤ // p ∈ tp13_modularResidues m}, F ((tp13_integerCanonicalResidueEquiv m).symm p) :=
  ((tp13_integerCanonicalResidueEquiv m).symm.tsum_eq F).symm

theorem tp13_canonicalResidue_tsum_finset (m : ℕ) (F : ℤ × ℤ → ℂ) :
    (∑' p : {p : ℤ × ℤ // p ∈ tp13_modularResidues m}, F p.val) = ∑ p ∈ tp13_modularResidues m, F p := by
  classical
  letI : Fintype {p : ℤ × ℤ // p ∈ tp13_modularResidues m} := Fintype.ofFinset (tp13_modularResidues m) (fun _ => Iff.rfl)
  rw [tsum_fintype]
  exact Finset.sum_attach _ _

-- Step 3.3
def tp13_twoEnergyFourierProfile (m y a d E F : ℝ) (j J k : ℤ) (x : ℝ) : ℂ :=
  tp12_spinPhase (-x) (J : ℝ) * (tp12_spinPhase (a / m) (j : ℝ) *
    (tp12_balancedRowProfile m y (x + d / m + (k : ℝ)) E (j : ℝ) -
     tp12_balancedRowProfile m y (x + d / m + (k : ℝ)) F (j : ℝ)))

theorem tp13_actual_twoEnergy_row_profile (σ : CompactIntegral) (j : ℤ) (E F : ℝ)
    (he : ∀ t : ℝ, σ.eval (expDifference t) = expDifference t E - expDifference t F)
    (c : tp13_PositiveCoordinates) (z : ℍ) :
    let m := tp13_coordinate_nat_m c
    let d := tp13_coordinate_nat_d c
    let a := Nat.gcdA d m % (m : ℤ)
    let u := z.re + (d : ℝ) / (m : ℝ) + (c.k : ℝ)
    cosetTerm tp11_actualCosetGeometry σ j (tp11_upper_torus z) (tp13_coordinate_class c) =
      tp12_spinPhase ((a : ℝ) / (m : ℝ)) (j : ℝ) *
        (tp12_balancedRowProfile (m : ℝ) z.im u E (j : ℝ) - tp12_balancedRowProfile (m : ℝ) z.im u F (j : ℝ)) := by
  dsimp only
  rw [tp13_coordinate_canonical_row]
  have hd := tp13_coordinate_nat_data c
  have hx := tp13_canonical_coordinates (tp13_coordinate_nat_m c) (tp13_coordinate_nat_d c) hd.2.2.1 hd.2.2.2.2 c.k z
  exact tp13_two_energy_profile_identity σ j (tp13_coordinate_nat_m c : ℝ) z.im
    (z.re + (tp13_coordinate_nat_d c : ℝ) / (tp13_coordinate_nat_m c : ℝ) + (c.k : ℝ))
    (↑(Nat.gcdA (tp13_coordinate_nat_d c) (tp13_coordinate_nat_m c) % (tp13_coordinate_nat_m c : ℤ)) : ℝ)
    E F (by exact_mod_cast hd.2.2.1) z.im_pos _ hx.1 hx.2 (he _)

theorem tp13_actual_twoEnergy_fourierTerm (σ : CompactIntegral) (j J : ℤ) (E F : ℝ)
    (he : ∀ t : ℝ, σ.eval (expDifference t) = expDifference t E - expDifference t F)
    (y : ℝ) (hy : 0 < y) (c : tp13_PositiveCoordinates) (x : ℝ) :
    let m := tp13_coordinate_nat_m c
    let d := tp13_coordinate_nat_d c
    let a := Nat.gcdA d m % (m : ℤ)
    tp13_actualFourierTerm σ j J y hy (tp13_coordinate_class c) x =
      tp13_twoEnergyFourierProfile (m : ℝ) y (a : ℝ) (d : ℝ) E F j J c.k x := by
  dsimp only
  let z := tp11_torus_upper (tp13_fourierTorus y hy x)
  have hz : tp11_upper_torus z = tp13_fourierTorus y hy x := by rfl
  have hx : z.re = x := rfl
  have him : z.im = y := rfl
  have h := tp13_actual_twoEnergy_row_profile σ j E F he c z
  have h' : cosetTerm tp11_actualCosetGeometry σ j (tp13_fourierTorus y hy x) (tp13_coordinate_class c) =
      tp12_spinPhase ((↑(Nat.gcdA (tp13_coordinate_nat_d c) (tp13_coordinate_nat_m c) % (tp13_coordinate_nat_m c : ℤ)) : ℝ) / (tp13_coordinate_nat_m c : ℝ)) (j : ℝ) *
        (tp12_balancedRowProfile (tp13_coordinate_nat_m c : ℝ) y
          (x + (tp13_coordinate_nat_d c : ℝ) / (tp13_coordinate_nat_m c : ℝ) + (c.k : ℝ)) E (j : ℝ) -
         tp12_balancedRowProfile (tp13_coordinate_nat_m c : ℝ) y
          (x + (tp13_coordinate_nat_d c : ℝ) / (tp13_coordinate_nat_m c : ℝ) + (c.k : ℝ)) F (j : ℝ)) := by
    simpa only [hz, hx, him] using h
  unfold tp13_actualFourierTerm tp13_twoEnergyFourierProfile
  rw [h']

theorem tp13_actual_twoEnergy_fourierIntegral (σ : CompactIntegral) (j J : ℤ) (E F : ℝ)
    (he : ∀ t : ℝ, σ.eval (expDifference t) = expDifference t E - expDifference t F)
    (y : ℝ) (hy : 0 < y) (c : tp13_PositiveCoordinates) :
    let m := tp13_coordinate_nat_m c
    let d := tp13_coordinate_nat_d c
    let a := Nat.gcdA d m % (m : ℤ)
    (∫ x in Ico (0 : ℝ) 1, tp13_actualFourierTerm σ j J y hy (tp13_coordinate_class c) x) =
    ∫ x in Ico (0 : ℝ) 1, tp13_twoEnergyFourierProfile (m : ℝ) y (a : ℝ) (d : ℝ) E F j J c.k x := by
  dsimp only
  apply setIntegral_congr_fun measurableSet_Ico
  intro x hx
  exact tp13_actual_twoEnergy_fourierTerm σ j J E F he y hy c x

theorem tp13_dependent_coset_coordinate (q : tp13_DependentIndex) :
    tp13_dependent_coset_equiv (some q) = tp13_coordinate_class (tp13_dependent_equiv.symm q) := by rfl

def tp13_dependentTwoEnergyProfile (j J : ℤ) (y E F : ℝ) (q : tp13_DependentIndex) (x : ℝ) : ℂ :=
  let c := tp13_dependent_equiv.symm q
  let m := tp13_coordinate_nat_m c
  let d := tp13_coordinate_nat_d c
  let a := Nat.gcdA d m % (m : ℤ)
  tp13_twoEnergyFourierProfile (m : ℝ) y (a : ℝ) (d : ℝ) E F j J c.k x

theorem tp13_dependent_twoEnergy_fourierTerm (σ : CompactIntegral) (j J : ℤ) (E F : ℝ)
    (he : ∀ t : ℝ, σ.eval (expDifference t) = expDifference t E - expDifference t F)
    (y : ℝ) (hy : 0 < y) (q : tp13_DependentIndex) (x : ℝ) :
    tp13_actualFourierTerm σ j J y hy (tp13_dependent_coset_equiv (some q)) x = tp13_dependentTwoEnergyProfile j J y E F q x := by
  rw [tp13_dependent_coset_coordinate]
  exact tp13_actual_twoEnergy_fourierTerm σ j J E F he y hy (tp13_dependent_equiv.symm q) x

set_option maxHeartbeats 2000000 in
theorem tp13_twoEnergy_nested_fourier_profile (σ : CompactIntegral) (j J : ℤ) (E F : ℝ)
    (he : ∀ t : ℝ, σ.eval (expDifference t) = expDifference t E - expDifference t F)
    (y : ℝ) (hy : 0 < y)
    (hi : ∀ i, IntegrableOn (tp13_actualFourierTerm σ j J y hy i) (Ico 0 1)) :
    (∫ x in Ico (0 : ℝ) 1, ∑' i, tp13_actualFourierTerm σ j J y hy i x) =
      (∫ x in Ico (0 : ℝ) 1, tp13_actualFourierTerm σ j J y hy tp13_identity_class x) +
      ∑' m : {m : ℤ // 0 < m},
        ∑' r : {r : ℤ // 0 ≤ r ∧ r < m.val ∧ IsCoprime m.val r},
          ∑' k : ℤ, ∫ x in Ico (0 : ℝ) 1, tp13_dependentTwoEnergyProfile j J y E F ⟨m, r, k⟩ x := by
  rw [tp13_fourier_dependent_reindex σ j J y hy hi]
  congr 1
  apply tsum_congr
  intro m
  apply tsum_congr
  intro r
  apply tsum_congr
  intro k
  apply setIntegral_congr_fun measurableSet_Ico
  intro x hx
  exact tp13_dependent_twoEnergy_fourierTerm σ j J E F he y hy ⟨m, r, k⟩ x

theorem tp13_twoEnergy_profile_integral_norm_summable (σ : CompactIntegral) (j J : ℤ) (E F : ℝ)
    (he : ∀ t : ℝ, σ.eval (expDifference t) = expDifference t E - expDifference t F)
    (y : ℝ) (hy : 0 < y)
    (hi : ∀ i, IntegrableOn (tp13_actualFourierTerm σ j J y hy i) (Ico 0 1)) :
    Summable (fun q : tp13_DependentIndex => ∫ x in Ico (0 : ℝ) 1, ‖tp13_dependentTwoEnergyProfile j J y E F q x‖) := by
  have hs := tp13_fourier_integral_norm_summable σ j J y hy hi
  have hinj : Function.Injective (fun q : tp13_DependentIndex => tp13_dependent_coset_equiv (some q)) := by
    intro a b hab
    exact Option.some.inj (tp13_dependent_coset_equiv.injective hab)
  have hs' := hs.comp_injective hinj
  have hEq : (fun q : tp13_DependentIndex => ∫ x in Ico (0 : ℝ) 1,
      ‖tp13_actualFourierTerm σ j J y hy (tp13_dependent_coset_equiv (some q)) x‖) =
      (fun q : tp13_DependentIndex => ∫ x in Ico (0 : ℝ) 1, ‖tp13_dependentTwoEnergyProfile j J y E F q x‖) := by
    funext q
    apply setIntegral_congr_fun measurableSet_Ico
    intro x hx
    exact congrArg norm (tp13_dependent_twoEnergy_fourierTerm σ j J E F he y hy q x)
  rw [← hEq]
  exact hs'

end
end WP14.Terminal

namespace WP14.Terminal

noncomputable section

open MeasureTheory Set
open Wariorge.BalancedPoincare
open Wariorge.SpinfulSpectralTests
open scoped BigOperators

/-!
# R82 — Gate A, Steps 3.4–3.6

Corrected consolidated development.

3.4 Absolute summability and translation–integral interchange.
3.5 Exact identification of canonical periodized residue coefficients.
3.6 Concrete balanced two-energy spectral Fourier identity.

Append to the cumulative R81 development.
-/


/-! ## Step 3.4 — Translation–integral interchange -/


def tp13_twoEnergyShiftedRow
    (m y a d E F : ℝ)
    (j : ℤ) (u : ℝ) : ℂ :=
  tp12_spinPhase (a / m) (j : ℝ) *
    (tp12_balancedRowProfile
      m y (u + d / m) E (j : ℝ) -
     tp12_balancedRowProfile
      m y (u + d / m) F (j : ℝ))


theorem tp13_twoEnergyShiftedRow_integrable
    (m y a d E F : ℝ)
    (j : ℤ)
    (hm : m ≠ 0)
    (hy : 0 < y) :
    Integrable
      (tp13_twoEnergyShiftedRow m y a d E F j) := by
  have hE :
      Integrable
        (fun u : ℝ =>
          tp12_balancedRowProfile
            m y (u + d / m) E (j : ℝ)) := by
    exact
      ((measurePreserving_add_right
        (volume : Measure ℝ) (d / m)).integrable_comp_emb
        (Homeomorph.addRight (d / m)).measurableEmbedding).mpr
        (tp12_balancedRow_integrable
          m y E (j : ℝ) hm hy)
  have hF :
      Integrable
        (fun u : ℝ =>
          tp12_balancedRowProfile
            m y (u + d / m) F (j : ℝ)) := by
    exact
      ((measurePreserving_add_right
        (volume : Measure ℝ) (d / m)).integrable_comp_emb
        (Homeomorph.addRight (d / m)).measurableEmbedding).mpr
        (tp12_balancedRow_integrable
          m y F (j : ℝ) hm hy)
  unfold tp13_twoEnergyShiftedRow
  exact (hE.sub hF).const_mul _


theorem tp13_twoEnergyFourierProfile_eq_shiftedRow
    (m y a d E F : ℝ)
    (j J k : ℤ)
    (x : ℝ) :
    tp13_twoEnergyFourierProfile
      m y a d E F j J k x =
    tp12_spinPhase (-x) (J : ℝ) *
      tp13_twoEnergyShiftedRow
        m y a d E F j (x + (k : ℝ)) := by
  unfold tp13_twoEnergyFourierProfile
    tp13_twoEnergyShiftedRow
  rw [add_right_comm x (d / m) (k : ℝ)]


theorem tp13_twoEnergyFourierProfile_integrable
    (m y a d E F : ℝ)
    (j J k : ℤ)
    (hm : m ≠ 0)
    (hy : 0 < y) :
    Integrable
      (tp13_twoEnergyFourierProfile
        m y a d E F j J k) := by
  let B : ℝ → ℂ :=
    tp13_twoEnergyShiftedRow m y a d E F j
  have hB : Integrable B :=
    tp13_twoEnergyShiftedRow_integrable
      m y a d E F j hm hy
  have hb :
      Integrable
        (fun x : ℝ => B (x + (k : ℝ))) := by
    exact
      ((measurePreserving_add_right
        (volume : Measure ℝ) (k : ℝ)).integrable_comp_emb
        (Homeomorph.addRight (k : ℝ)).measurableEmbedding).mpr
        hB
  have hp :
      Continuous
        (fun x : ℝ =>
          tp12_spinPhase (-x) (J : ℝ)) := by
    unfold tp12_spinPhase
    fun_prop
  have hg :
      Integrable
        (fun x : ℝ =>
          tp12_spinPhase (-x) (J : ℝ) *
            B (x + (k : ℝ))) := by
    apply hb.norm.mono'
      (hp.aestronglyMeasurable.mul
        hb.aestronglyMeasurable)
    filter_upwards [] with x
    change
      ‖tp12_spinPhase (-x) (J : ℝ) *
        B (x + (k : ℝ))‖ ≤
      ‖B (x + (k : ℝ))‖
    rw [norm_mul, tp13_spinPhase_norm, one_mul]
  have hEq :
      tp13_twoEnergyFourierProfile
        m y a d E F j J k =
      (fun x : ℝ =>
        tp12_spinPhase (-x) (J : ℝ) *
          B (x + (k : ℝ))) := by
    funext x
    exact
      tp13_twoEnergyFourierProfile_eq_shiftedRow
        m y a d E F j J k x
  rw [hEq]
  exact hg


theorem tp13_twoEnergy_translation_integral_norm_summable
    (m y a d E F : ℝ)
    (j J : ℤ)
    (hm : m ≠ 0)
    (hy : 0 < y) :
    Summable
      (fun k : ℤ =>
        ∫ x in Ico (0 : ℝ) 1,
          ‖tp13_twoEnergyFourierProfile
            m y a d E F j J k x‖) := by
  let B : ℝ → ℂ :=
    tp13_twoEnergyShiftedRow m y a d E F j
  have hB : Integrable B :=
    tp13_twoEnergyShiftedRow_integrable
      m y a d E F j hm hy
  have hs :=
    tp13_cell_norm_integral_summable B J hB
  have hEq :
      (fun k : ℤ =>
        ∫ x in Ico (0 : ℝ) 1,
          ‖tp13_twoEnergyFourierProfile
            m y a d E F j J k x‖) =
      (fun k : ℤ =>
        ∫ x in Ico (0 : ℝ) 1,
          ‖tp12_spinPhase (-x) (J : ℝ) *
            B (x + (k : ℝ))‖) := by
    funext k
    apply setIntegral_congr_fun measurableSet_Ico
    intro x hx
    exact congrArg norm (tp13_twoEnergyFourierProfile_eq_shiftedRow m y a d E F j J k x)
  rw [hEq]
  exact hs


theorem tp13_twoEnergy_translation_coeff_norm_summable
    (m y a d E F : ℝ)
    (j J : ℤ)
    (hm : m ≠ 0)
    (hy : 0 < y) :
    Summable
      (fun k : ℤ =>
        ‖∫ x in Ico (0 : ℝ) 1,
          tp13_twoEnergyFourierProfile
            m y a d E F j J k x‖) := by
  exact Summable.of_nonneg_of_le
    (fun k => norm_nonneg _)
    (fun k => norm_integral_le_integral_norm _)
    (tp13_twoEnergy_translation_integral_norm_summable
      m y a d E F j J hm hy)


-- Corrected orientation of integral–sum interchange.

theorem tp13_twoEnergy_translation_interchange
    (m y a d E F : ℝ)
    (j J : ℤ)
    (hm : m ≠ 0)
    (hy : 0 < y) :
    (∑' k : ℤ,
      ∫ x in Ico (0 : ℝ) 1,
        tp13_twoEnergyFourierProfile
          m y a d E F j J k x) =
    ∫ x in Ico (0 : ℝ) 1,
      ∑' k : ℤ,
        tp13_twoEnergyFourierProfile
          m y a d E F j J k x := by
  have hi (k : ℤ) :
      IntegrableOn
        (tp13_twoEnergyFourierProfile
          m y a d E F j J k)
        (Ico 0 1) :=
    (tp13_twoEnergyFourierProfile_integrable
      m y a d E F j J k hm hy).integrableOn
  exact
    (integral_tsum_of_summable_integral_norm
      hi
      (tp13_twoEnergy_translation_integral_norm_summable
        m y a d E F j J hm hy))


theorem tp13_twoEnergy_translation_unfold
    (m y a d E F : ℝ)
    (j J : ℤ)
    (hm : m ≠ 0)
    (hy : 0 < y) :
    (∑' k : ℤ,
      ∫ x in Ico (0 : ℝ) 1,
        tp13_twoEnergyFourierProfile
          m y a d E F j J k x) =
    ∫ x : ℝ,
      tp12_spinPhase (-x) (J : ℝ) *
        tp13_twoEnergyShiftedRow
          m y a d E F j x := by
  let B : ℝ → ℂ :=
    tp13_twoEnergyShiftedRow m y a d E F j
  have hB : Integrable B :=
    tp13_twoEnergyShiftedRow_integrable
      m y a d E F j hm hy
  calc
    _ = ∑' k : ℤ,
        ∫ x in Ico (0 : ℝ) 1,
          tp12_spinPhase (-x) (J : ℝ) *
            B (x + (k : ℝ)) := by
      apply tsum_congr
      intro k
      apply setIntegral_congr_fun measurableSet_Ico
      intro x hx
      exact
        tp13_twoEnergyFourierProfile_eq_shiftedRow
          m y a d E F j J k x
    _ = _ :=
      tp13_unfold_integer_cells B J hB


theorem tp13_twoEnergy_periodized_fourier
    (m y a d E F : ℝ)
    (j J : ℤ)
    (hm : m ≠ 0)
    (hy : 0 < y) :
    (∫ x in Ico (0 : ℝ) 1,
      ∑' k : ℤ,
        tp13_twoEnergyFourierProfile
          m y a d E F j J k x) =
    ∫ x : ℝ,
      tp12_spinPhase (-x) (J : ℝ) *
        tp13_twoEnergyShiftedRow
          m y a d E F j x := by
  rw [← tp13_twoEnergy_translation_interchange
    m y a d E F j J hm hy]
  exact tp13_twoEnergy_translation_unfold
    m y a d E F j J hm hy


theorem tp13_dependentTwoEnergyProfile_explicit
    (j J : ℤ)
    (y E F : ℝ)
    (m : {m : ℤ // 0 < m})
    (r : {r : ℤ //
      0 ≤ r ∧ r < m.val ∧ IsCoprime m.val r})
    (k : ℤ)
    (x : ℝ) :
    tp13_dependentTwoEnergyProfile
      j J y E F ⟨m, r, k⟩ x =
    tp13_twoEnergyFourierProfile
      (m.val.toNat : ℝ)
      y
      (↑(Nat.gcdA r.val.toNat m.val.toNat %
        (m.val.toNat : ℤ)) : ℝ)
      (r.val.toNat : ℝ)
      E F j J k x := by
  rfl


theorem tp13_dependent_twoEnergy_translation_interchange
    (j J : ℤ)
    (y E F : ℝ)
    (hy : 0 < y)
    (m : {m : ℤ // 0 < m})
    (r : {r : ℤ //
      0 ≤ r ∧ r < m.val ∧ IsCoprime m.val r}) :
    (∑' k : ℤ,
      ∫ x in Ico (0 : ℝ) 1,
        tp13_dependentTwoEnergyProfile
          j J y E F ⟨m, r, k⟩ x) =
    ∫ x in Ico (0 : ℝ) 1,
      ∑' k : ℤ,
        tp13_dependentTwoEnergyProfile
          j J y E F ⟨m, r, k⟩ x := by
  have hmNat : 0 < m.val.toNat := by
    have hm := m.property
    omega
  have hmReal : (m.val.toNat : ℝ) ≠ 0 := by
    exact ne_of_gt (by exact_mod_cast hmNat)
  simpa only [tp13_dependentTwoEnergyProfile_explicit]
    using
      (tp13_twoEnergy_translation_interchange
        (m.val.toNat : ℝ)
        y
        (↑(Nat.gcdA r.val.toNat m.val.toNat %
          (m.val.toNat : ℤ)) : ℝ)
        (r.val.toNat : ℝ)
        E F j J hmReal hy)


-- Terminal Step 3.4.

set_option maxHeartbeats 2000000 in
theorem tp13_twoEnergy_nested_periodized_fourier
    (σ : CompactIntegral)
    (j J : ℤ)
    (E F : ℝ)
    (he : ∀ t : ℝ,
      σ.eval (expDifference t) =
      expDifference t E - expDifference t F)
    (y : ℝ)
    (hy : 0 < y)
    (hi : ∀ i,
      IntegrableOn
        (tp13_actualFourierTerm σ j J y hy i)
        (Ico 0 1)) :
    (∫ x in Ico (0 : ℝ) 1,
      ∑' i,
        tp13_actualFourierTerm σ j J y hy i x) =
      (∫ x in Ico (0 : ℝ) 1,
        tp13_actualFourierTerm σ j J y hy
          tp13_identity_class x) +
      ∑' m : {m : ℤ // 0 < m},
        ∑' r : {r : ℤ //
          0 ≤ r ∧ r < m.val ∧ IsCoprime m.val r},
          ∫ x in Ico (0 : ℝ) 1,
            ∑' k : ℤ,
              tp13_dependentTwoEnergyProfile
                j J y E F ⟨m, r, k⟩ x := by
  rw [tp13_twoEnergy_nested_fourier_profile
    σ j J E F he y hy hi]
  congr 1
  apply tsum_congr
  intro m
  apply tsum_congr
  intro r
  exact tp13_dependent_twoEnergy_translation_interchange
    j J y E F hy m r


/-! ## Step 3.5 — Canonical periodized residue identification -/


def tp13_singleEnergyShiftedRow
    (m y a d E : ℝ)
    (j : ℤ)
    (u : ℝ) : ℂ :=
  tp12_spinPhase (a / m) (j : ℝ) *
    tp12_balancedRowProfile
      m y (u + d / m) E (j : ℝ)


def tp13_singleEnergyFourierProfile
    (m y a d E : ℝ)
    (j J k : ℤ)
    (x : ℝ) : ℂ :=
  tp12_spinPhase (-x) (J : ℝ) *
    tp13_singleEnergyShiftedRow
      m y a d E j (x + (k : ℝ))


theorem tp13_singleEnergyShiftedRow_integrable
    (m y a d E : ℝ)
    (j : ℤ)
    (hm : m ≠ 0)
    (hy : 0 < y) :
    Integrable
      (tp13_singleEnergyShiftedRow
        m y a d E j) := by
  have h :
      Integrable
        (fun u : ℝ =>
          tp12_balancedRowProfile
            m y (u + d / m) E (j : ℝ)) := by
    exact
      ((measurePreserving_add_right
        (volume : Measure ℝ) (d / m)).integrable_comp_emb
        (Homeomorph.addRight (d / m)).measurableEmbedding).mpr
        (tp12_balancedRow_integrable
          m y E (j : ℝ) hm hy)
  unfold tp13_singleEnergyShiftedRow
  exact h.const_mul _


theorem tp13_twoEnergyFourierProfile_sub
    (m y a d E F : ℝ)
    (j J k : ℤ)
    (x : ℝ) :
    tp13_twoEnergyFourierProfile
      m y a d E F j J k x =
    tp13_singleEnergyFourierProfile
      m y a d E j J k x -
    tp13_singleEnergyFourierProfile
      m y a d F j J k x := by
  unfold tp13_twoEnergyFourierProfile
    tp13_singleEnergyFourierProfile
    tp13_singleEnergyShiftedRow
  rw [add_right_comm x (d / m) (k : ℝ)]
  ring


theorem tp13_singleEnergyFourierProfile_integrable
    (m y a d E : ℝ)
    (j J k : ℤ)
    (hm : m ≠ 0)
    (hy : 0 < y) :
    Integrable
      (tp13_singleEnergyFourierProfile
        m y a d E j J k) := by
  let B : ℝ → ℂ :=
    tp13_singleEnergyShiftedRow
      m y a d E j
  have hB : Integrable B :=
    tp13_singleEnergyShiftedRow_integrable
      m y a d E j hm hy
  have hb :
      Integrable
        (fun x : ℝ =>
          B (x + (k : ℝ))) := by
    exact
      ((measurePreserving_add_right
        (volume : Measure ℝ) (k : ℝ)).integrable_comp_emb
        (Homeomorph.addRight (k : ℝ)).measurableEmbedding).mpr
        hB
  have hp :
      Continuous
        (fun x : ℝ =>
          tp12_spinPhase (-x) (J : ℝ)) := by
    unfold tp12_spinPhase
    fun_prop
  change Integrable
    (fun x : ℝ =>
      tp12_spinPhase (-x) (J : ℝ) *
        B (x + (k : ℝ)))
  apply hb.norm.mono'
    (hp.aestronglyMeasurable.mul
      hb.aestronglyMeasurable)
  filter_upwards [] with x
  change ‖tp12_spinPhase (-x) (J : ℝ) * B (x + (k : ℝ))‖ ≤ ‖B (x + (k : ℝ))‖
  rw [norm_mul, tp13_spinPhase_norm, one_mul]


theorem tp13_singleEnergy_translation_norm_summable
    (m y a d E : ℝ)
    (j J : ℤ)
    (hm : m ≠ 0)
    (hy : 0 < y) :
    Summable
      (fun k : ℤ =>
        ∫ x in Ico (0 : ℝ) 1,
          ‖tp13_singleEnergyFourierProfile
            m y a d E j J k x‖) := by
  exact tp13_cell_norm_integral_summable
    (tp13_singleEnergyShiftedRow
      m y a d E j)
    J
    (tp13_singleEnergyShiftedRow_integrable
      m y a d E j hm hy)


theorem tp13_singleEnergy_translation_coeff_summable
    (m y a d E : ℝ)
    (j J : ℤ)
    (hm : m ≠ 0)
    (hy : 0 < y) :
    Summable
      (fun k : ℤ =>
        ∫ x in Ico (0 : ℝ) 1,
          tp13_singleEnergyFourierProfile
            m y a d E j J k x) := by
  have hs :
      Summable
        (fun k : ℤ =>
          ‖∫ x in Ico (0 : ℝ) 1,
            tp13_singleEnergyFourierProfile
              m y a d E j J k x‖) :=
    Summable.of_nonneg_of_le
      (fun k => norm_nonneg _)
      (fun k => norm_integral_le_integral_norm _)
      (tp13_singleEnergy_translation_norm_summable
        m y a d E j J hm hy)
  exact hs.of_norm


-- Corrected orientation of integral–sum interchange.

theorem tp13_singleEnergy_translation_interchange
    (m y a d E : ℝ)
    (j J : ℤ)
    (hm : m ≠ 0)
    (hy : 0 < y) :
    (∑' k : ℤ,
      ∫ x in Ico (0 : ℝ) 1,
        tp13_singleEnergyFourierProfile
          m y a d E j J k x) =
    ∫ x in Ico (0 : ℝ) 1,
      ∑' k : ℤ,
        tp13_singleEnergyFourierProfile
          m y a d E j J k x := by
  have hi (k : ℤ) :
      IntegrableOn
        (tp13_singleEnergyFourierProfile
          m y a d E j J k)
        (Ico 0 1) :=
    (tp13_singleEnergyFourierProfile_integrable
      m y a d E j J k hm hy).integrableOn
  exact
    (integral_tsum_of_summable_integral_norm
      hi
      (tp13_singleEnergy_translation_norm_summable
        m y a d E j J hm hy))


-- Separate the signed contributions at the level
-- of absolutely summable integrated coefficients.

theorem tp13_twoEnergy_periodized_sub
    (m y a d E F : ℝ)
    (j J : ℤ)
    (hm : m ≠ 0)
    (hy : 0 < y) :
    (∫ x in Ico (0 : ℝ) 1,
      ∑' k : ℤ,
        tp13_twoEnergyFourierProfile
          m y a d E F j J k x) =
    (∫ x in Ico (0 : ℝ) 1,
      ∑' k : ℤ,
        tp13_singleEnergyFourierProfile
          m y a d E j J k x) -
    (∫ x in Ico (0 : ℝ) 1,
      ∑' k : ℤ,
        tp13_singleEnergyFourierProfile
          m y a d F j J k x) := by
  rw [← tp13_twoEnergy_translation_interchange
    m y a d E F j J hm hy]
  rw [← tp13_singleEnergy_translation_interchange
    m y a d E j J hm hy]
  rw [← tp13_singleEnergy_translation_interchange
    m y a d F j J hm hy]
  have hE :=
    tp13_singleEnergy_translation_coeff_summable
      m y a d E j J hm hy
  have hF :=
    tp13_singleEnergy_translation_coeff_summable
      m y a d F j J hm hy
  calc
    _ = ∑' k : ℤ,
        ((∫ x in Ico (0 : ℝ) 1,
          tp13_singleEnergyFourierProfile
            m y a d E j J k x) -
         (∫ x in Ico (0 : ℝ) 1,
          tp13_singleEnergyFourierProfile
            m y a d F j J k x)) := by
      apply tsum_congr
      intro k
      have hiE :
          IntegrableOn
            (tp13_singleEnergyFourierProfile
              m y a d E j J k)
            (Ico 0 1) :=
        (tp13_singleEnergyFourierProfile_integrable
          m y a d E j J k hm hy).integrableOn
      have hiF :
          IntegrableOn
            (tp13_singleEnergyFourierProfile
              m y a d F j J k)
            (Ico 0 1) :=
        (tp13_singleEnergyFourierProfile_integrable
          m y a d F j J k hm hy).integrableOn
      calc
        _ = ∫ x in Ico (0 : ℝ) 1,
            (tp13_singleEnergyFourierProfile
              m y a d E j J k x -
             tp13_singleEnergyFourierProfile
              m y a d F j J k x) := by
          apply setIntegral_congr_fun measurableSet_Ico
          intro x hx
          exact tp13_twoEnergyFourierProfile_sub
            m y a d E F j J k x
        _ = _ := integral_sub hiE hiF
    _ = _ := hE.tsum_sub hF


def tp13_singleEnergyResidueCoefficient
    (m : ℕ)
    (j J : ℤ)
    (y E : ℝ)
    (p : ℤ × ℤ) : ℂ :=
  ∫ x in Ico (0 : ℝ) 1,
    ∑' k : ℤ,
      tp13_singleEnergyFourierProfile
        (m : ℝ) y
        (p.1 : ℝ) (p.2 : ℝ)
        E j J k x


def tp13_twoEnergyResidueCoefficient
    (m : ℕ)
    (j J : ℤ)
    (y E F : ℝ)
    (p : ℤ × ℤ) : ℂ :=
  ∫ x in Ico (0 : ℝ) 1,
    ∑' k : ℤ,
      tp13_twoEnergyFourierProfile
        (m : ℝ) y
        (p.1 : ℝ) (p.2 : ℝ)
        E F j J k x


theorem tp13_twoEnergyResidueCoefficient_sub
    (m : ℕ)
    (j J : ℤ)
    (y E F : ℝ)
    (p : ℤ × ℤ)
    (hm : 0 < m)
    (hy : 0 < y) :
    tp13_twoEnergyResidueCoefficient
      m j J y E F p =
    tp13_singleEnergyResidueCoefficient
      m j J y E p -
    tp13_singleEnergyResidueCoefficient
      m j J y F p := by
  have hmR : (m : ℝ) ≠ 0 := by
    exact ne_of_gt (by exact_mod_cast hm)
  exact tp13_twoEnergy_periodized_sub
    (m : ℝ) y
    (p.1 : ℝ) (p.2 : ℝ)
    E F j J hmR hy


-- Explicit finite-sum, integral, and translation-sum
-- congruence against the certified R80 definition.

theorem tp13_singleEnergyResidue_sum_eq_periodizedCoefficient
    (n : ℕ)
    (j J : ℤ)
    (y E : ℝ) :
    (∑ p ∈ tp13_modularResidues (n + 1),
      tp13_singleEnergyResidueCoefficient
        (n + 1) j J y E p) =
    tp13_periodizedCoefficient
      n j J y E := by
  unfold tp13_periodizedCoefficient
    tp13_singleEnergyResidueCoefficient
    tp13_singleEnergyFourierProfile
    tp13_singleEnergyShiftedRow
  apply Finset.sum_congr rfl
  intro p hp
  apply setIntegral_congr_fun measurableSet_Ico
  intro x hx
  apply tsum_congr
  intro k
  rfl


theorem tp13_twoEnergyResidue_sum_eq_periodized_sub
    (n : ℕ)
    (j J : ℤ)
    (y E F : ℝ)
    (hy : 0 < y) :
    (∑ p ∈ tp13_modularResidues (n + 1),
      tp13_twoEnergyResidueCoefficient
        (n + 1) j J y E F p) =
    tp13_periodizedCoefficient n j J y E -
    tp13_periodizedCoefficient n j J y F := by
  calc
    _ = ∑ p ∈ tp13_modularResidues (n + 1),
        (tp13_singleEnergyResidueCoefficient
          (n + 1) j J y E p -
         tp13_singleEnergyResidueCoefficient
          (n + 1) j J y F p) := by
      apply Finset.sum_congr rfl
      intro p hp
      exact tp13_twoEnergyResidueCoefficient_sub
        (n + 1) j J y E F p
        (Nat.succ_pos n) hy
    _ = _ := by
      simp only [
        Finset.sum_sub_distrib,
        tp13_singleEnergyResidue_sum_eq_periodizedCoefficient]


-- Explicit subtype equivalence.
-- No dependent transport is used for the underlying
-- integer residue coordinate.

def tp13_denominatorResidueEquiv
    (n : ℕ) :
    {r : ℤ //
      0 ≤ r ∧
      r < (tp13_positiveDenominatorEquiv n).val ∧
      IsCoprime
        (tp13_positiveDenominatorEquiv n).val r} ≃
    tp13_IntPrimitiveResidue (n + 1) where

  toFun r := by
    refine ⟨r.val, r.property.1, ?_, ?_⟩
    · simpa only [
        tp13_positiveDenominatorEquiv_val,
        Nat.cast_add, Nat.cast_one]
        using r.property.2.1
    · simpa only [
        tp13_positiveDenominatorEquiv_val,
        Nat.cast_add, Nat.cast_one]
        using r.property.2.2

  invFun r := by
    refine ⟨r.val, r.property.1, ?_, ?_⟩
    · simpa only [
        tp13_positiveDenominatorEquiv_val,
        Nat.cast_add, Nat.cast_one]
        using r.property.2.1
    · simpa only [
        tp13_positiveDenominatorEquiv_val,
        Nat.cast_add, Nat.cast_one]
        using r.property.2.2

  left_inv r := Subtype.ext rfl

  right_inv r := Subtype.ext rfl


def tp13_denominatorCanonicalResidueEquiv
    (n : ℕ) :
    {r : ℤ //
      0 ≤ r ∧
      r < (tp13_positiveDenominatorEquiv n).val ∧
      IsCoprime
        (tp13_positiveDenominatorEquiv n).val r} ≃
    {p : ℤ × ℤ //
      p ∈ tp13_modularResidues (n + 1)} :=
  (tp13_denominatorResidueEquiv n).trans
    (tp13_integerCanonicalResidueEquiv (n + 1))


-- Expose the actual arithmetic construction before
-- applying definitional reduction.

theorem tp13_denominatorCanonicalResidueEquiv_val
    (n : ℕ)
    (r : {r : ℤ //
      0 ≤ r ∧
      r < (tp13_positiveDenominatorEquiv n).val ∧
      IsCoprime
        (tp13_positiveDenominatorEquiv n).val r}) :
    (tp13_denominatorCanonicalResidueEquiv
      n r).val =
    (Nat.gcdA r.val.toNat (n + 1) %
      ((n + 1 : ℕ) : ℤ),
      (r.val.toNat : ℤ)) := by
  change
    tp13_canonicalResiduePair (n + 1)
      (tp13_primitiveResidueEquiv (n + 1)
        (tp13_denominatorResidueEquiv n r)) =
    _
  rfl


theorem tp13_positiveDenominatorEquiv_toNat
    (n : ℕ) :
    (tp13_positiveDenominatorEquiv n).val.toNat =
      n + 1 := by
  change ((n : ℤ) + 1).toNat = n + 1
  omega


-- Consolidated canonical profile rewrites.

theorem tp13_dependentTwoEnergyProfile_canonical
    (n : ℕ)
    (j J : ℤ)
    (y E F : ℝ)
    (r : {r : ℤ //
      0 ≤ r ∧
      r < (tp13_positiveDenominatorEquiv n).val ∧
      IsCoprime
        (tp13_positiveDenominatorEquiv n).val r})
    (k : ℤ)
    (x : ℝ) :
    let p :=
      (tp13_denominatorCanonicalResidueEquiv
        n r).val
    tp13_dependentTwoEnergyProfile
      j J y E F
      ⟨tp13_positiveDenominatorEquiv n, r, k⟩ x =
    tp13_twoEnergyFourierProfile
      ((n + 1 : ℕ) : ℝ)
      y (p.1 : ℝ) (p.2 : ℝ)
      E F j J k x := by
  dsimp only
  simp only [
    tp13_dependentTwoEnergyProfile_explicit,
    tp13_positiveDenominatorEquiv_toNat,
    tp13_denominatorCanonicalResidueEquiv_val,
    Int.cast_natCast]


theorem tp13_dependentTwoEnergy_periodized_canonical
    (n : ℕ)
    (j J : ℤ)
    (y E F : ℝ)
    (r : {r : ℤ //
      0 ≤ r ∧
      r < (tp13_positiveDenominatorEquiv n).val ∧
      IsCoprime
        (tp13_positiveDenominatorEquiv n).val r}) :
    (∫ x in Ico (0 : ℝ) 1,
      ∑' k : ℤ,
        tp13_dependentTwoEnergyProfile
          j J y E F
          ⟨tp13_positiveDenominatorEquiv n, r, k⟩ x) =
    tp13_twoEnergyResidueCoefficient
      (n + 1) j J y E F
      (tp13_denominatorCanonicalResidueEquiv
        n r).val := by
  unfold tp13_twoEnergyResidueCoefficient
  apply setIntegral_congr_fun measurableSet_Ico
  intro x hx
  apply tsum_congr
  intro k
  exact tp13_dependentTwoEnergyProfile_canonical
    n j J y E F r k x


theorem tp13_dependentTwoEnergy_residue_sum
    (n : ℕ)
    (j J : ℤ)
    (y E F : ℝ) :
    (∑' r : {r : ℤ //
      0 ≤ r ∧
      r < (tp13_positiveDenominatorEquiv n).val ∧
      IsCoprime
        (tp13_positiveDenominatorEquiv n).val r},
      ∫ x in Ico (0 : ℝ) 1,
        ∑' k : ℤ,
          tp13_dependentTwoEnergyProfile
            j J y E F
            ⟨tp13_positiveDenominatorEquiv n, r, k⟩ x) =
    ∑ p ∈ tp13_modularResidues (n + 1),
      tp13_twoEnergyResidueCoefficient
        (n + 1) j J y E F p := by
  calc
    _ = ∑' r : {r : ℤ //
        0 ≤ r ∧
        r < (tp13_positiveDenominatorEquiv n).val ∧
        IsCoprime
          (tp13_positiveDenominatorEquiv n).val r},
        tp13_twoEnergyResidueCoefficient
          (n + 1) j J y E F
          (tp13_denominatorCanonicalResidueEquiv
            n r).val := by
      apply tsum_congr
      intro r
      exact tp13_dependentTwoEnergy_periodized_canonical
        n j J y E F r
    _ = ∑' p : {p : ℤ × ℤ //
          p ∈ tp13_modularResidues (n + 1)},
        tp13_twoEnergyResidueCoefficient
          (n + 1) j J y E F p.val := by
      exact
        (tp13_denominatorCanonicalResidueEquiv n).tsum_eq
          (fun p : {p : ℤ × ℤ //
            p ∈ tp13_modularResidues (n + 1)} =>
            tp13_twoEnergyResidueCoefficient
              (n + 1) j J y E F p.val)
    _ = _ :=
      tp13_canonicalResidue_tsum_finset
        (n + 1)
        (tp13_twoEnergyResidueCoefficient
          (n + 1) j J y E F)


theorem tp13_dependentTwoEnergy_residue_periodized_sub
    (n : ℕ)
    (j J : ℤ)
    (y E F : ℝ)
    (hy : 0 < y) :
    (∑' r : {r : ℤ //
      0 ≤ r ∧
      r < (tp13_positiveDenominatorEquiv n).val ∧
      IsCoprime
        (tp13_positiveDenominatorEquiv n).val r},
      ∫ x in Ico (0 : ℝ) 1,
        ∑' k : ℤ,
          tp13_dependentTwoEnergyProfile
            j J y E F
            ⟨tp13_positiveDenominatorEquiv n, r, k⟩ x) =
    tp13_periodizedCoefficient n j J y E -
    tp13_periodizedCoefficient n j J y F := by
  rw [tp13_dependentTwoEnergy_residue_sum
    n j J y E F]
  exact tp13_twoEnergyResidue_sum_eq_periodized_sub
    n j J y E F hy


set_option maxHeartbeats 2000000 in
theorem tp13_twoEnergy_nested_periodized_identification
    (j J : ℤ)
    (y E F : ℝ)
    (hy : 0 < y) :
    (∑' m : {m : ℤ // 0 < m},
      ∑' r : {r : ℤ //
        0 ≤ r ∧ r < m.val ∧ IsCoprime m.val r},
        ∫ x in Ico (0 : ℝ) 1,
          ∑' k : ℤ,
            tp13_dependentTwoEnergyProfile
              j J y E F ⟨m, r, k⟩ x) =
    ∑' n : ℕ,
      (tp13_periodizedCoefficient n j J y E -
       tp13_periodizedCoefficient n j J y F) := by
  calc
    _ = ∑' n : ℕ,
        ∑' r : {r : ℤ //
          0 ≤ r ∧
          r < (tp13_positiveDenominatorEquiv n).val ∧
          IsCoprime
            (tp13_positiveDenominatorEquiv n).val r},
          ∫ x in Ico (0 : ℝ) 1,
            ∑' k : ℤ,
              tp13_dependentTwoEnergyProfile
                j J y E F
                ⟨tp13_positiveDenominatorEquiv n, r, k⟩ x := by
      exact tp13_denominator_tsum_reindex
        (fun m : {m : ℤ // 0 < m} =>
          ∑' r : {r : ℤ //
            0 ≤ r ∧ r < m.val ∧ IsCoprime m.val r},
            ∫ x in Ico (0 : ℝ) 1,
              ∑' k : ℤ,
                tp13_dependentTwoEnergyProfile
                  j J y E F ⟨m, r, k⟩ x)
    _ = _ := by
      apply tsum_congr
      intro n
      exact tp13_dependentTwoEnergy_residue_periodized_sub
        n j J y E F hy


theorem tp13_twoEnergy_periodizedCoefficient_norm_summable
    (j J : ℤ)
    (y E F : ℝ)
    (hy : 0 < y) :
    Summable
      (fun n : ℕ =>
        ‖tp13_periodizedCoefficient n j J y E -
         tp13_periodizedCoefficient n j J y F‖) := by
  have hE :=
    tp13_periodizedCoefficient_norm_summable
      j J y E hy
  have hF :=
    tp13_periodizedCoefficient_norm_summable
      j J y F hy
  apply Summable.of_nonneg_of_le
    (fun n => norm_nonneg _)
    _
    (hE.add hF)
  intro n
  exact norm_sub_le _ _


theorem tp13_twoEnergy_periodizedCoefficient_tsum_sub
    (j J : ℤ)
    (y E F : ℝ)
    (hy : 0 < y) :
    (∑' n : ℕ,
      (tp13_periodizedCoefficient n j J y E -
       tp13_periodizedCoefficient n j J y F)) =
    (∑' n : ℕ,
      tp13_periodizedCoefficient n j J y E) -
    (∑' n : ℕ,
      tp13_periodizedCoefficient n j J y F) := by
  have hE :=
    (tp13_periodizedCoefficient_norm_summable
      j J y E hy).of_norm
  have hF :=
    (tp13_periodizedCoefficient_norm_summable
      j J y F hy).of_norm
  exact hE.tsum_sub hF


-- Terminal Step 3.5.
-- Consolidated rewrite sequence.

set_option maxHeartbeats 2000000 in
theorem tp13_actual_twoEnergy_periodizedCoefficient
    (σ : CompactIntegral)
    (j J : ℤ)
    (E F : ℝ)
    (he : ∀ t : ℝ,
      σ.eval (expDifference t) =
        expDifference t E - expDifference t F)
    (y : ℝ)
    (hy : 0 < y)
    (hi : ∀ i,
      IntegrableOn
        (tp13_actualFourierTerm σ j J y hy i)
        (Ico 0 1)) :
    (∫ x in Ico (0 : ℝ) 1,
      ∑' i,
        tp13_actualFourierTerm σ j J y hy i x) =
    (∫ x in Ico (0 : ℝ) 1,
      tp13_actualFourierTerm σ j J y hy
        tp13_identity_class x) +
    ((∑' n : ℕ,
      tp13_periodizedCoefficient n j J y E) -
     (∑' n : ℕ,
      tp13_periodizedCoefficient n j J y F)) := by
  simp only [
    tp13_twoEnergy_nested_periodized_fourier
      σ j J E F he y hy hi,
    tp13_twoEnergy_nested_periodized_identification
      j J y E F hy,
    tp13_twoEnergy_periodizedCoefficient_tsum_sub
      j J y E F hy]


/-! ## Step 3.6 — Concrete spectral Fourier identity -/


def tp13_twoEnergySpectralDensity
    (j J : ℤ)
    (E F lam : ℝ) : ℂ :=
  tp13_fullSpectralDensity j J E lam -
  tp13_fullSpectralDensity j J F lam


theorem tp13_twoEnergy_periodized_D9
    (j J : ℤ)
    (y E F : ℝ)
    (hy : 0 < y) :
    ((∑' n : ℕ,
      tp13_periodizedCoefficient n j J y E) -
     (∑' n : ℕ,
      tp13_periodizedCoefficient n j J y F)) =
    (Real.sqrt y : ℂ) *
      (∫ lam in Ioi |(J : ℝ)|,
        Complex.exp
          (-(2 * (Real.pi : ℂ)) *
            (y : ℂ) * (lam : ℂ)) *
          tp13_fullSpectralDensity j J E lam) -
    (Real.sqrt y : ℂ) *
      (∫ lam in Ioi |(J : ℝ)|,
        Complex.exp
          (-(2 * (Real.pi : ℂ)) *
            (y : ℂ) * (lam : ℂ)) *
          tp13_fullSpectralDensity j J F lam) := by
  rw [tp13_full_periodized_D9 j J y E hy,
      tp13_full_periodized_D9 j J y F hy]


-- Consolidated spectral rewrite sequence.

set_option maxHeartbeats 2000000 in
theorem tp13_actual_twoEnergy_spectral_fourier
    (σ : CompactIntegral)
    (j J : ℤ)
    (E F : ℝ)
    (he : ∀ t : ℝ,
      σ.eval (expDifference t) =
        expDifference t E - expDifference t F)
    (y : ℝ)
    (hy : 0 < y)
    (hi : ∀ i,
      IntegrableOn
        (tp13_actualFourierTerm σ j J y hy i)
        (Ico 0 1)) :
    (∫ x in Ico (0 : ℝ) 1,
      ∑' i,
        tp13_actualFourierTerm σ j J y hy i x) =
    (∫ x in Ico (0 : ℝ) 1,
      tp13_actualFourierTerm σ j J y hy
        tp13_identity_class x) +
    ((Real.sqrt y : ℂ) *
      (∫ lam in Ioi |(J : ℝ)|,
        Complex.exp
          (-(2 * (Real.pi : ℂ)) *
            (y : ℂ) * (lam : ℂ)) *
          tp13_fullSpectralDensity j J E lam) -
     (Real.sqrt y : ℂ) *
      (∫ lam in Ioi |(J : ℝ)|,
        Complex.exp
          (-(2 * (Real.pi : ℂ)) *
            (y : ℂ) * (lam : ℂ)) *
          tp13_fullSpectralDensity j J F lam)) := by
  simp only [
    tp13_actual_twoEnergy_periodizedCoefficient
      σ j J E F he y hy hi,
    tp13_twoEnergy_periodized_D9
      j J y E F hy]


-- Concrete positive and negative Dirac measures.

theorem tp13_twoEnergy_positive_support
    (E F : ℝ) :
    ∀ᵐ z ∂Measure.dirac E,
      |z| ≤ max |E| |F| := by
  simp [le_max_left]


theorem tp13_twoEnergy_negative_support
    (E F : ℝ) :
    ∀ᵐ z ∂Measure.dirac F,
      |z| ≤ max |E| |F| := by
  simp [le_max_right]


-- Explicit continuity and measurability alternatives
-- for the pinned Mathlib Dirac integrability interface.

theorem tp13_twoEnergy_dirac_integrable
    (E F : ℝ)
    (f : ℝ → ℝ)
    (hf : Continuous f) :
    Integrable f (Measure.dirac E) ∧
    Integrable f (Measure.dirac F) := by
  constructor
  · first
    | exact integrable_dirac
    | exact integrable_dirac hf.aestronglyMeasurable
    | exact integrable_dirac hf.measurable
  · first
    | exact integrable_dirac
    | exact integrable_dirac hf.aestronglyMeasurable
    | exact integrable_dirac hf.measurable


-- Actual compact signed measure δ_E − δ_F.

def tp13_twoEnergyCompactIntegral
    (E F : ℝ) : CompactIntegral :=
  fromMeasures
    (Measure.dirac E)
    (Measure.dirac F)
    (max |E| |F|)
    (le_trans (abs_nonneg E) (le_max_left _ _))
    (tp13_twoEnergy_positive_support E F)
    (tp13_twoEnergy_negative_support E F)
    (tp13_twoEnergy_dirac_integrable E F)


-- Explicit signed Dirac evaluation.

theorem tp13_twoEnergyCompactIntegral_eval
    (E F : ℝ)
    (f : ℝ → ℝ)
    (hf : Continuous f) :
    (tp13_twoEnergyCompactIntegral E F).eval f =
      f E - f F := by
  change
    signedEval
      (Measure.dirac E)
      (Measure.dirac F) f =
    f E - f F
  unfold signedEval
  first
  | solve
    | simp only [integral_dirac]
  | solve
    | rw [integral_dirac _ hf.measurable,
          integral_dirac _ hf.measurable]
  | solve
    | rw [integral_dirac _ hf.aestronglyMeasurable,
          integral_dirac _ hf.aestronglyMeasurable]


-- Exact zero-mass balancing.

theorem tp13_twoEnergyCompactIntegral_balanced
    (E F : ℝ) :
    Wariorge.BalancedPoincare.Balanced
      (tp13_twoEnergyCompactIntegral E F) := by
  unfold Wariorge.BalancedPoincare.Balanced
  simp only [
    tp13_twoEnergyCompactIntegral_eval
      E F (fun _ : ℝ => 1) continuous_const,
    sub_self]


-- Discharge the inherited exponential-test
-- identification hypothesis he.

theorem tp13_twoEnergyCompactIntegral_expDifference
    (E F t : ℝ) :
    (tp13_twoEnergyCompactIntegral E F).eval
      (expDifference t) =
    expDifference t E -
    expDifference t F := by
  apply tp13_twoEnergyCompactIntegral_eval
  unfold expDifference expReading
  fun_prop


-- Discharge the inherited integrability hypothesis hi.

theorem tp13_twoEnergyCompactIntegral_fourier_integrable
    (E F : ℝ)
    (j J : ℤ)
    (y : ℝ)
    (hy : 0 < y)
    (i : tp11_primitiveClass) :
    IntegrableOn
      (tp13_actualFourierTerm
        (tp13_twoEnergyCompactIntegral E F)
        j J y hy i)
      (Ico 0 1) := by
  unfold tp13_twoEnergyCompactIntegral
  exact tp13_signed_fourierTerm_integrable
    (Measure.dirac E)
    (Measure.dirac F)
    (max |E| |F|)
    (le_trans (abs_nonneg E) (le_max_left _ _))
    (tp13_twoEnergy_positive_support E F)
    (tp13_twoEnergy_negative_support E F)
    (tp13_twoEnergy_dirac_integrable E F)
    j J y hy i


theorem tp13_twoEnergyCompactIntegral_coeff_norm_summable
    (E F : ℝ)
    (j J : ℤ)
    (y : ℝ)
    (hy : 0 < y) :
    Summable
      (fun i : tp11_primitiveClass =>
        ‖∫ x in Ico (0 : ℝ) 1,
          tp13_actualFourierTerm
            (tp13_twoEnergyCompactIntegral E F)
            j J y hy i x‖) := by
  exact tp13_fourier_coeff_norm_summable
    (tp13_twoEnergyCompactIntegral E F)
    j J y hy
    (tp13_twoEnergyCompactIntegral_fourier_integrable
      E F j J y hy)


theorem tp13_twoEnergyCompactIntegral_integral_norm_summable
    (E F : ℝ)
    (j J : ℤ)
    (y : ℝ)
    (hy : 0 < y) :
    Summable
      (fun i : tp11_primitiveClass =>
        ∫ x in Ico (0 : ℝ) 1,
          ‖tp13_actualFourierTerm
            (tp13_twoEnergyCompactIntegral E F)
            j J y hy i x‖) := by
  exact tp13_fourier_integral_norm_summable
    (tp13_twoEnergyCompactIntegral E F)
    j J y hy
    (tp13_twoEnergyCompactIntegral_fourier_integrable
      E F j J y hy)


-- Concrete spectral Fourier identity.
-- The identity coset remains separate.
-- Both inherited hypotheses are discharged.

set_option maxHeartbeats 2000000 in
theorem tp13_concrete_twoEnergy_spectral_fourier
    (j J : ℤ)
    (E F : ℝ)
    (y : ℝ)
    (hy : 0 < y) :
    let σ := tp13_twoEnergyCompactIntegral E F
    (∫ x in Ico (0 : ℝ) 1,
      ∑' i,
        tp13_actualFourierTerm σ j J y hy i x) =
    (∫ x in Ico (0 : ℝ) 1,
      tp13_actualFourierTerm σ j J y hy
        tp13_identity_class x) +
    ((Real.sqrt y : ℂ) *
      (∫ lam in Ioi |(J : ℝ)|,
        Complex.exp
          (-(2 * (Real.pi : ℂ)) *
            (y : ℂ) * (lam : ℂ)) *
          tp13_fullSpectralDensity j J E lam) -
     (Real.sqrt y : ℂ) *
      (∫ lam in Ioi |(J : ℝ)|,
        Complex.exp
          (-(2 * (Real.pi : ℂ)) *
            (y : ℂ) * (lam : ℂ)) *
          tp13_fullSpectralDensity j J F lam)) := by
  dsimp only
  exact tp13_actual_twoEnergy_spectral_fourier
    (tp13_twoEnergyCompactIntegral E F)
    j J E F
    (tp13_twoEnergyCompactIntegral_expDifference E F)
    y hy
    (tp13_twoEnergyCompactIntegral_fourier_integrable
      E F j J y hy)


theorem tp13_concrete_twoEnergy_nonidentity_spectral
    (j J : ℤ)
    (E F : ℝ)
    (y : ℝ)
    (hy : 0 < y) :
    let σ := tp13_twoEnergyCompactIntegral E F
    (∫ x in Ico (0 : ℝ) 1,
      ∑' i,
        tp13_actualFourierTerm σ j J y hy i x) -
    (∫ x in Ico (0 : ℝ) 1,
      tp13_actualFourierTerm σ j J y hy
        tp13_identity_class x) =
    (Real.sqrt y : ℂ) *
      ((∫ lam in Ioi |(J : ℝ)|,
        Complex.exp
          (-(2 * (Real.pi : ℂ)) *
            (y : ℂ) * (lam : ℂ)) *
          tp13_fullSpectralDensity j J E lam) -
       (∫ lam in Ioi |(J : ℝ)|,
        Complex.exp
          (-(2 * (Real.pi : ℂ)) *
            (y : ℂ) * (lam : ℂ)) *
          tp13_fullSpectralDensity j J F lam)) := by
  dsimp only
  rw [tp13_concrete_twoEnergy_spectral_fourier
    j J E F y hy]
  ring


/-! ## Terminal Step 3 certificate

The concrete signed measure is balanced.

The actual modular Fourier summands satisfy
absolute integrated-norm summability.

The nonidentity spectral Fourier contribution
has the exact signed Appendix D representation.

No auxiliary exponential-test identification
or Fourier integrability hypothesis remains.
-/


set_option maxHeartbeats 2000000 in
theorem tp13_step3_twoEnergy_certificate
    (j J : ℤ)
    (E F : ℝ)
    (y : ℝ)
    (hy : 0 < y) :
    let σ := tp13_twoEnergyCompactIntegral E F
    Wariorge.BalancedPoincare.Balanced σ ∧
    Summable
      (fun i : tp11_primitiveClass =>
        ∫ x in Ico (0 : ℝ) 1,
          ‖tp13_actualFourierTerm
            σ j J y hy i x‖) ∧
    ((∫ x in Ico (0 : ℝ) 1,
      ∑' i,
        tp13_actualFourierTerm σ j J y hy i x) -
     (∫ x in Ico (0 : ℝ) 1,
      tp13_actualFourierTerm σ j J y hy
        tp13_identity_class x) =
     (Real.sqrt y : ℂ) *
       ((∫ lam in Ioi |(J : ℝ)|,
         Complex.exp
           (-(2 * (Real.pi : ℂ)) *
             (y : ℂ) * (lam : ℂ)) *
           tp13_fullSpectralDensity j J E lam) -
        (∫ lam in Ioi |(J : ℝ)|,
         Complex.exp
           (-(2 * (Real.pi : ℂ)) *
             (y : ℂ) * (lam : ℂ)) *
           tp13_fullSpectralDensity j J F lam))) := by
  dsimp only
  exact
    ⟨tp13_twoEnergyCompactIntegral_balanced E F,
     tp13_twoEnergyCompactIntegral_integral_norm_summable
       E F j J y hy,
     tp13_concrete_twoEnergy_nonidentity_spectral
       j J E F y hy⟩


end

end WP14.Terminal
