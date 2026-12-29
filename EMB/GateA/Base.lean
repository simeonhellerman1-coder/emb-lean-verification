import Mathlib
import EMB.Common

/-! Gate A material reused by Gates D and E. -/

open MeasureTheory Set
open scoped ENNReal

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
