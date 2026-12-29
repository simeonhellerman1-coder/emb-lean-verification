import Mathlib
import EMB.Integration.Arithmetic
import EMB.Integration.Thermal

/-! The spectral identity of Appendix D as an identity of functions of `τ`:
the balanced modular sum of a two-energy seed equals the seed plus the
continuum given by the kernel. Gate A supplies each Fourier coefficient; here
the Fourier series is summed. -/

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open Wariorge.BalancedPoincare Wariorge.SpinfulSpectralTests
open scoped MatrixGroups Topology BigOperators

/-! ### Translation invariance of the modular sum -/

def embTRow : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.1, p.1 + p.2)
  invFun p := (p.1, p.2 - p.1)
  left_inv p := Prod.ext rfl (by dsimp; ring)
  right_inv p := Prod.ext rfl (by dsimp; ring)

theorem embTRow_mul (g : SL(2, ℤ)) :
    tp11_modular_lower_row (g * ModularGroup.T) = embTRow (tp11_modular_lower_row g) := by
  simp [tp11_modular_lower_row, embTRow, Matrix.SpecialLinearGroup.coe_mul,
    ModularGroup.coe_T, Matrix.mul_apply, Fin.sum_univ_two]

theorem embTRow_sign (p : ℤ × ℤ) : tp11_rowSign (embTRow p) = embTRow (tp11_rowSign p) :=
  Prod.ext rfl (by dsimp [tp11_rowSign, embTRow]; ring)

def embTQuot : Quotient tp11_signedRowSetoid ≃ Quotient tp11_signedRowSetoid :=
  Quotient.congr embTRow (fun a b => by
    change (a = b ∨ a = tp11_rowSign b) ↔
      (embTRow a = embTRow b ∨ embTRow a = tp11_rowSign (embTRow b))
    rw [embTRow_sign, embTRow.apply_eq_iff_eq, embTRow.apply_eq_iff_eq])

theorem embTQuot_mk (p : ℤ × ℤ) :
    embTQuot (Quotient.mk tp11_signedRowSetoid p) =
      Quotient.mk tp11_signedRowSetoid (embTRow p) := rfl

def embTEquiv : tp11_primitiveClass ≃ tp11_primitiveClass :=
  embTQuot.subtypeEquiv (fun q => by
    constructor
    · rintro ⟨g, rfl⟩
      refine ⟨g * ModularGroup.T, ?_⟩
      dsimp only
      rw [embTRow_mul, embTQuot_mk]
    · rintro ⟨g, hg⟩
      refine ⟨g * ModularGroup.T⁻¹, ?_⟩
      apply embTQuot.injective
      rw [← hg]
      dsimp only
      rw [embTQuot_mk, ← embTRow_mul, inv_mul_cancel_right])

theorem embTEquiv_relation (q : tp11_primitiveClass) :
    tp11_modular_lower_row (tp11_cosetRep q * ModularGroup.T) =
      tp11_modular_lower_row (tp11_cosetRep (embTEquiv q)) ∨
    tp11_modular_lower_row (tp11_cosetRep q * ModularGroup.T) =
      tp11_modular_lower_row (-tp11_cosetRep (embTEquiv q)) := by
  have h : Quotient.mk tp11_signedRowSetoid
      (tp11_modular_lower_row (tp11_cosetRep q * ModularGroup.T)) =
      Quotient.mk tp11_signedRowSetoid
        (tp11_modular_lower_row (tp11_cosetRep (embTEquiv q))) := by
    rw [tp11_cosetRep_spec, embTRow_mul, ← embTQuot_mk, tp11_cosetRep_spec]
    rfl
  have hh := Quotient.exact h
  change _ = _ ∨ _ = tp11_rowSign _ at hh
  simpa [tp11_rowSign, tp11_modular_lower_row] using hh

theorem emb_poincare_T (σ : CompactIntegral) (j : ℤ) (z : ℍ) :
    poincare tp11_actualCosetGeometry σ j (tp11_upper_torus (ModularGroup.T • z)) =
      poincare tp11_actualCosetGeometry σ j (tp11_upper_torus z) := by
  apply poincare_invariant tp10_exp_remainder_proved tp11_actualCosetGeometry
    (tp10_classical_coset_rules tp11_primitiveClass) σ j
    (tp11_upper_torus z) (tp11_upper_torus (ModularGroup.T • z)) embTEquiv
  · intro q
    obtain ⟨n, hn⟩ := tp11_signed_row_translation
      (tp11_cosetRep q * ModularGroup.T)
      (tp11_cosetRep (embTEquiv q)) (embTEquiv_relation q)
    change (tp11_cosetRep q • (ModularGroup.T • z)).im =
      (tp11_cosetRep (embTEquiv q) • z).im
    rw [← MulAction.mul_smul, hn z, ModularGroup.im_T_zpow_smul]
  · intro q
    obtain ⟨n, hn⟩ := tp11_signed_row_translation
      (tp11_cosetRep q * ModularGroup.T)
      (tp11_cosetRep (embTEquiv q)) (embTEquiv_relation q)
    change rowPhase (tp11_upper_torus (tp11_cosetRep q • (ModularGroup.T • z))) j =
      rowPhase (tp11_upper_torus (tp11_cosetRep (embTEquiv q) • z)) j
    rw [← MulAction.mul_smul, hn z]
    exact tp11_integer_translation_phase _ n j

theorem emb_torus_add_one (y : ℝ) (hy : 0 < y) (x : ℝ) :
    tp13_fourierTorus y hy (x + 1) =
      tp11_upper_torus (ModularGroup.T • tp11_torus_upper (tp13_fourierTorus y hy x)) := by
  simp only [tp11_upper_torus, tp13_fourierTorus, Torus.mk.injEq,
    ModularGroup.re_T_smul, ModularGroup.im_T_smul]
  exact ⟨rfl, rfl⟩

/-! ### The identity coset is the seed -/

theorem emb_identity_term (σ : CompactIntegral) (j : ℤ) (t : Torus) :
    cosetTerm tp11_actualCosetGeometry σ j t tp13_identity_class = rowTerm σ j t := by
  have h1 : tp11_modular_lower_row (1 : SL(2, ℤ)) = ((0 : ℤ), (1 : ℤ)) := by
    simp [tp11_modular_lower_row]
  have h := tp11_cosetRep_spec tp13_identity_class
  change Quotient.mk tp11_signedRowSetoid _ =
    Quotient.mk tp11_signedRowSetoid ((0 : ℤ), (1 : ℤ)) at h
  rw [← h1] at h
  have hh := Quotient.exact h
  change _ = _ ∨ _ = tp11_rowSign _ at hh
  have hr : tp11_modular_lower_row (tp11_cosetRep tp13_identity_class) =
      tp11_modular_lower_row (1 : SL(2, ℤ)) ∨
      tp11_modular_lower_row (tp11_cosetRep tp13_identity_class) =
        tp11_modular_lower_row (-(1 : SL(2, ℤ))) := by
    simpa [tp11_rowSign, tp11_modular_lower_row] using hh
  obtain ⟨n, hn⟩ := tp11_signed_row_translation _ _ hr
  change rowTerm σ j (tp11_upper_torus
    (tp11_cosetRep tp13_identity_class • tp11_torus_upper t)) = rowTerm σ j t
  rw [hn, one_smul]
  unfold rowTerm
  rw [tp11_integer_translation_phase]
  have hy : (tp11_upper_torus (ModularGroup.T ^ n • tp11_torus_upper t)).y = t.y := by
    change (ModularGroup.T ^ n • tp11_torus_upper t).im = t.y
    rw [ModularGroup.im_T_zpow_smul]
    rfl
  rw [hy]
  rfl

theorem emb_energyReading_eq (t : Torus) (J : ℤ) (E : ℝ) :
    energyReading t J E =
      ((Real.exp (-(2*Real.pi*t.y) * E) : ℝ) : ℂ) * tp12_spinPhase t.x (J : ℝ) := by
  rw [← tp13_rowPhase_eq_spinPhase]
  unfold rowPhase energyReading beta
  apply Complex.ext
  · rw [Complex.re_ofReal_mul]
    simp only [mul_zero, Real.exp_zero, one_mul]
  · rw [Complex.im_ofReal_mul]
    simp only [mul_zero, Real.exp_zero, one_mul]

theorem emb_twoEnergy_rowTerm (E F : ℝ) (j : ℤ) (t : Torus) :
    rowTerm (tp13_twoEnergyCompactIntegral E F) j t =
      (Real.sqrt t.y : ℂ) * (energyReading t j E - energyReading t j F) := by
  unfold rowTerm
  rw [tp13_twoEnergyCompactIntegral_expDifference, tp13_rowPhase_eq_spinPhase,
    emb_energyReading_eq, emb_energyReading_eq]
  unfold expDifference expReading
  rw [show -2*Real.pi*t.y*E = -(2*Real.pi*t.y)*E by ring,
    show -2*Real.pi*t.y*F = -(2*Real.pi*t.y)*F by ring]
  push_cast
  ring

/-! ### Fourier coefficients in the ray coordinate -/

theorem embImageRay_measurable (z : ℝ) (j J : ℤ) : Measurable (embImageRay z j J) := by
  have hd : Measurable (fun u : ℝ => Real.sqrt (2*|(J : ℝ)| + u^2)) := by fun_prop
  exact (measurable_const.mul (tp12c_physical_atom_ray_measurable z j J)).div hd

theorem embImageRay_integrable (z : ℝ) (j J : ℤ) (y : ℝ) (hy : 0 < y) :
    IntegrableOn (fun v => embImageRay z j J v *
      Real.exp (-(2*Real.pi*y) * (|(J : ℝ)| + v^2))) (Ioi 0) volume :=
  (embImageRay_growth z j).row_integrable (fun J => embImageRay_measurable z j J)
    (2*Real.pi*y) (by positivity) J

theorem emb_density_integral (z : ℝ) (j J : ℤ) (y : ℝ) :
    (∫ lam in Ioi |(J : ℝ)|,
      Complex.exp (-(2 * (Real.pi : ℂ)) * (y : ℂ) * (lam : ℂ)) *
        tp13_fullSpectralDensity j J z lam) =
    ((∫ v in Ioi (0 : ℝ), embImageRay z j J v *
      Real.exp (-(2*Real.pi*y) * (|(J : ℝ)| + v^2)) : ℝ) : ℂ) := by
  have himg : (fun v : ℝ => |(J : ℝ)| + v^2) '' Ioi 0 = Ioi |(J : ℝ)| := by
    ext E
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hv' : (0 : ℝ) < v := hv
      change |(J : ℝ)| < |(J : ℝ)| + v^2
      linarith [pow_pos hv' 2]
    · intro hE
      have hE' : 0 < E - |(J : ℝ)| := sub_pos.2 hE
      refine ⟨Real.sqrt (E - |(J : ℝ)|), Real.sqrt_pos.2 hE', ?_⟩
      dsimp only
      rw [Real.sq_sqrt hE'.le]
      ring
  have hder : ∀ v ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun v : ℝ => |(J : ℝ)| + v^2) (2*v) (Ioi 0) v := by
    intro v _
    have h := ((hasDerivAt_pow 2 v).const_add |(J : ℝ)|).hasDerivWithinAt (s := Ioi 0)
    simpa using h
  have hinj : InjOn (fun v : ℝ => |(J : ℝ)| + v^2) (Ioi 0) := by
    intro a ha b hb hab
    have ha' : (0 : ℝ) < a := ha
    have hb' : (0 : ℝ) < b := hb
    dsimp only at hab
    nlinarith [mul_pos ha' hb']
  conv_lhs => rw [← himg]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hder hinj]
  refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ))
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  have hv' : (0 : ℝ) < v := hv
  dsimp only
  have hlt : |(J : ℝ)| < |(J : ℝ)| + v^2 := by linarith [pow_pos hv' 2]
  have hs : Real.sqrt ((|(J : ℝ)| + v^2)^2 - (J : ℝ)^2) =
      v * Real.sqrt (2*|(J : ℝ)| + v^2) := by
    have h : (|(J : ℝ)| + v^2)^2 - (J : ℝ)^2 = v^2 * (2*|(J : ℝ)| + v^2) := by
      rw [← sq_abs (J : ℝ)]
      ring
    rw [h, Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq hv'.le]
  have hS : 0 < Real.sqrt (2*|(J : ℝ)| + v^2) := Real.sqrt_pos.2 (by positivity)
  have he : Complex.exp (-(2 * (Real.pi : ℂ)) * (y : ℂ) * ((|(J : ℝ)| + v^2 : ℝ) : ℂ)) =
      ((Real.exp (-(2*Real.pi*y) * (|(J : ℝ)| + v^2)) : ℝ) : ℂ) := by
    push_cast
    congr 1
    ring
  rw [emb_fullSpectralDensity_eq j J z _ hlt, he, hs, Complex.real_smul,
    abs_of_pos (by linarith : 0 < 2*v)]
  unfold embImageRay
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  field_simp
  ring

/-- Fourier coefficient at output spin `J` of the continuum of a two-energy seed. -/
def embCoeff (E F : ℝ) (j : ℤ) (y : ℝ) (J : ℤ) : ℝ :=
  Real.sqrt y * ((∫ v in Ioi (0 : ℝ), embImageRay E j J v *
      Real.exp (-(2*Real.pi*y) * (|(J : ℝ)| + v^2))) -
    (∫ v in Ioi (0 : ℝ), embImageRay F j J v *
      Real.exp (-(2*Real.pi*y) * (|(J : ℝ)| + v^2))))

theorem embCoeff_summable (E F : ℝ) (j : ℤ) (y : ℝ) (hy : 0 < y) :
    Summable (embCoeff E F j y) :=
  (((embImageRay_growth E j).row_summable (2*Real.pi*y) (by positivity)).sub
    ((embImageRay_growth F j).row_summable (2*Real.pi*y) (by positivity))).mul_left _

/-! ### Summing the Fourier series -/

/-- The nonidentity part of the modular sum along a horizontal line. -/
def embTail (E F : ℝ) (j : ℤ) (y : ℝ) (hy : 0 < y) (x : ℝ) : ℂ :=
  poincare tp11_actualCosetGeometry (tp13_twoEnergyCompactIntegral E F) j
      (tp13_fourierTorus y hy x) -
    rowTerm (tp13_twoEnergyCompactIntegral E F) j (tp13_fourierTorus y hy x)

theorem emb_term_continuous (E F : ℝ) (j : ℤ) (y : ℝ) (hy : 0 < y)
    (i : tp11_primitiveClass) :
    Continuous (fun x => cosetTerm tp11_actualCosetGeometry
      (tp13_twoEnergyCompactIntegral E F) j (tp13_fourierTorus y hy x) i) := by
  have h : Continuous (tp13_actualFourierTerm
      (tp13_twoEnergyCompactIntegral E F) j 0 y hy i) := by
    unfold tp13_twoEnergyCompactIntegral
    exact tp13_signed_fourierTerm_continuous _ _ _ _ _ _ _ j 0 y hy i
  convert h using 1
  funext x
  simp [tp13_actualFourierTerm, tp12_spinPhase]

theorem emb_poincare_continuous (E F : ℝ) (j : ℤ) (y : ℝ) (hy : 0 < y) :
    Continuous (fun x => poincare tp11_actualCosetGeometry
      (tp13_twoEnergyCompactIntegral E F) j (tp13_fourierTorus y hy x)) := by
  rw [continuous_iff_continuousAt]
  intro x0
  obtain ⟨b, hb, hm⟩ := uniform_absolute_majorant tp10_exp_remainder_proved
    tp11_actualCosetGeometry (tp10_classical_coset_rules tp11_primitiveClass)
    (tp13_twoEnergyCompactIntegral E F) j (|x0| + 1) y y hy
  have h : ContinuousOn (fun x => poincare tp11_actualCosetGeometry
      (tp13_twoEnergyCompactIntegral E F) j (tp13_fourierTorus y hy x))
      (Ioo (x0 - 1) (x0 + 1)) := by
    unfold poincare
    apply continuousOn_tsum (u := b)
      (fun i => (emb_term_continuous E F j y hy i).continuousOn) hb
    intro i x hx
    apply hm (tp13_fourierTorus y hy x) _ le_rfl le_rfl i
    change |x| ≤ |x0| + 1
    have h1 : |x - x0| ≤ 1 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h2 := abs_add_le (x - x0) x0
    rw [sub_add_cancel] at h2
    linarith
  exact h.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))

theorem emb_rowTerm_continuous (E F : ℝ) (j : ℤ) (y : ℝ) (hy : 0 < y) :
    Continuous (fun x => rowTerm (tp13_twoEnergyCompactIntegral E F) j
      (tp13_fourierTorus y hy x)) := by
  have h := emb_term_continuous E F j y hy tp13_identity_class
  simpa only [emb_identity_term] using h

theorem embTail_continuous (E F : ℝ) (j : ℤ) (y : ℝ) (hy : 0 < y) :
    Continuous (embTail E F j y hy) :=
  (emb_poincare_continuous E F j y hy).sub (emb_rowTerm_continuous E F j y hy)

theorem embTail_periodic (E F : ℝ) (j : ℤ) (y : ℝ) (hy : 0 < y) :
    Function.Periodic (embTail E F j y hy) 1 := by
  intro x
  unfold embTail
  have h1 := emb_poincare_T (tp13_twoEnergyCompactIntegral E F) j
    (tp11_torus_upper (tp13_fourierTorus y hy x))
  rw [← emb_torus_add_one] at h1
  have h2 := rowTerm_T (tp13_twoEnergyCompactIntegral E F) j (tp13_fourierTorus y hy x)
  change rowTerm _ j (tp13_fourierTorus y hy (x+1)) = _ at h2
  rw [h1, h2]
  rfl

theorem embTail_coefficient (E F : ℝ) (j J : ℤ) (y : ℝ) (hy : 0 < y) :
    (∫ x in Ico (0 : ℝ) 1, tp12_spinPhase (-x) (J : ℝ) * embTail E F j y hy x) =
      (embCoeff E F j y J : ℂ) := by
  have hph : Continuous (fun x : ℝ => tp12_spinPhase (-x) (J : ℝ)) := by
    unfold tp12_spinPhase
    fun_prop
  have hint {f : ℝ → ℂ} (hf : Continuous f) : IntegrableOn f (Ico 0 1) volume :=
    (hf.integrableOn_Icc (a := 0) (b := 1)).mono_set Ico_subset_Icc_self
  have hA := hint (hph.mul (emb_poincare_continuous E F j y hy))
  have hB := hint (hph.mul (emb_rowTerm_continuous E F j y hy))
  have h := tp13_concrete_twoEnergy_nonidentity_spectral j J E F y hy
  dsimp only at h
  rw [emb_density_integral, emb_density_integral] at h
  have e1 : (∫ x in Ico (0 : ℝ) 1, ∑' i, tp13_actualFourierTerm
      (tp13_twoEnergyCompactIntegral E F) j J y hy i x) =
      ∫ x in Ico (0 : ℝ) 1, tp12_spinPhase (-x) (J : ℝ) *
        poincare tp11_actualCosetGeometry (tp13_twoEnergyCompactIntegral E F) j
          (tp13_fourierTorus y hy x) := by
    congr 1
    funext x
    unfold tp13_actualFourierTerm poincare
    rw [tsum_mul_left]
  have e2 : (∫ x in Ico (0 : ℝ) 1, tp13_actualFourierTerm
      (tp13_twoEnergyCompactIntegral E F) j J y hy tp13_identity_class x) =
      ∫ x in Ico (0 : ℝ) 1, tp12_spinPhase (-x) (J : ℝ) *
        rowTerm (tp13_twoEnergyCompactIntegral E F) j (tp13_fourierTorus y hy x) := by
    congr 1
    funext x
    unfold tp13_actualFourierTerm
    rw [emb_identity_term]
  rw [e1, e2, ← integral_sub hA hB] at h
  unfold embTail embCoeff
  simp only [mul_sub]
  rw [h]
  push_cast
  ring

theorem embTail_hasSum_unit (E F : ℝ) (j : ℤ) (y : ℝ) (hy : 0 < y)
    (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) :
    HasSum (fun J : ℤ => (embCoeff E F j y J : ℂ) * tp12_spinPhase x (J : ℝ))
      (embTail E F j y hy x) := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let g := embTail E F j y hy
  have hg : Continuous g := embTail_continuous E F j y hy
  have hc : Continuous (AddCircle.liftIco (1 : ℝ) 0 g) := by
    apply AddCircle.liftIco_zero_continuous
    · have h := embTail_periodic E F j y hy 0
      rw [zero_add] at h
      exact h.symm
    · exact hg.continuousOn
  let G : C(AddCircle (1 : ℝ), ℂ) := ⟨AddCircle.liftIco (1 : ℝ) 0 g, hc⟩
  have hcoef (J : ℤ) : fourierCoeff (G : AddCircle (1 : ℝ) → ℂ) J =
      (embCoeff E F j y J : ℂ) := by
    rw [fourierCoeff_eq_intervalIntegral _ J 0, zero_add,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← embTail_coefficient E F j J y hy, integral_Ico_eq_integral_Ioo]
    rw [div_one, one_smul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    dsimp only
    change (fourier (-J)) (s : AddCircle (1 : ℝ)) •
      AddCircle.liftIco (1 : ℝ) 0 g (s : AddCircle (1 : ℝ)) = _
    rw [AddCircle.liftIco_zero_coe_apply (Ioo_subset_Ico_self hs), fourier_coe_apply,
      smul_eq_mul]
    congr 1
    unfold tp12_spinPhase
    congr 1
    push_cast
    ring
  have hsum : Summable (fourierCoeff (G : AddCircle (1 : ℝ) → ℂ)) := by
    have h := (Complex.hasSum_ofReal.2 (embCoeff_summable E F j y hy).hasSum).summable
    exact h.congr (fun J => (hcoef J).symm)
  have h := has_pointwise_sum_fourier_series_of_summable hsum (x : AddCircle (1 : ℝ))
  have hv : G (x : AddCircle (1 : ℝ)) = embTail E F j y hy x := by
    change AddCircle.liftIco (1 : ℝ) 0 g (x : AddCircle (1 : ℝ)) = g x
    exact AddCircle.liftIco_zero_coe_apply hx
  rw [hv] at h
  convert h using 1
  funext J
  rw [hcoef, fourier_coe_apply, smul_eq_mul]
  congr 1
  unfold tp12_spinPhase
  congr 1
  push_cast
  ring

theorem embTail_hasSum (E F : ℝ) (j : ℤ) (y : ℝ) (hy : 0 < y) (x : ℝ) :
    HasSum (fun J : ℤ => (embCoeff E F j y J : ℂ) * tp12_spinPhase x (J : ℝ))
      (embTail E F j y hy x) := by
  have h := embTail_hasSum_unit E F j y hy (Int.fract x)
    ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have hx : Int.fract x + (⌊x⌋ : ℝ) = x := Int.fract_add_floor x
  have hp : embTail E F j y hy x = embTail E F j y hy (Int.fract x) := by
    have h1 := (embTail_periodic E F j y hy).int_mul ⌊x⌋ (Int.fract x)
    rw [mul_one, hx] at h1
    exact h1
  have hs (J : ℤ) : tp12_spinPhase x (J : ℝ) = tp12_spinPhase (Int.fract x) (J : ℝ) := by
    have h1 := tp13_spinPhase_integer_shift (Int.fract x) ⌊x⌋ J
    rw [hx] at h1
    exact h1
  rw [hp]
  simpa only [hs] using h

/-- Appendix D, summed: the modular sum of `δ_E - δ_F` at spin `j` is the seed
plus its continuum, at every point of the upper half plane. -/
theorem emb_spectral_identity (E F : ℝ) (j : ℤ) (t : Torus) :
    HasSum (fun J : ℤ => (embCoeff E F j t.y J : ℂ) * tp12_spinPhase t.x (J : ℝ))
      (poincare tp11_actualCosetGeometry (tp13_twoEnergyCompactIntegral E F) j t -
        (Real.sqrt t.y : ℂ) * (energyReading t j E - energyReading t j F)) := by
  have h := embTail_hasSum E F j t.y t.hy t.x
  unfold embTail at h
  rw [emb_twoEnergy_rowTerm] at h
  exact h

end
end WP14.Terminal
