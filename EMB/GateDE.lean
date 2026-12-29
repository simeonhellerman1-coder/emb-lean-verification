import Mathlib
import EMB.GateA.Base
import EMB.GateB.Base
import EMB.GateC.Base

/-! Material shared by Gates D and E. -/

open MeasureTheory Set
open scoped ENNReal

namespace WP14.Terminal
noncomputable section

/-!
Tower P. XII-C, Gate D R02: physical radial comparison and factored
exterior exponential majorant. This is the actual Step D / Appendix E
spin-ray estimate, prior to the remaining global integral/sum bounds.
No assumed physical reciprocal-integrability or abundance budget.
-/

/-- Manuscript ray comparison (Appendix E), with sharp sqrt(2) factor. -/
theorem tp12c_ray_comparison (s u : ℝ) (hs : 0 ≤ s) (hu : 0 ≤ u) :
    (Real.sqrt s + u) / Real.sqrt 2 ≤ Real.sqrt (s + u ^ 2) ∧
      Real.sqrt (s + u ^ 2) ≤ Real.sqrt s + u := by
  have he : 0 ≤ s + u ^ 2 := by positivity
  have htwo : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have htwo_sq : (Real.sqrt (2 : ℝ)) ^ 2 = 2 :=
    Real.sq_sqrt (by norm_num)
  have ha_sq : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt hs
  have hr_sq : (Real.sqrt (s + u ^ 2)) ^ 2 = s + u ^ 2 :=
    Real.sq_sqrt he
  have ha_nonneg : 0 ≤ Real.sqrt s + u :=
    add_nonneg (Real.sqrt_nonneg _) hu
  have hr_nonneg : 0 ≤ Real.sqrt (s + u ^ 2) * Real.sqrt 2 :=
    mul_nonneg (Real.sqrt_nonneg _) htwo.le
  have hquad : (Real.sqrt s + u) ^ 2 ≤
      (Real.sqrt (s + u ^ 2) * Real.sqrt 2) ^ 2 := by
    rw [mul_pow, hr_sq, htwo_sq]
    nlinarith [sq_nonneg (Real.sqrt s - u)]
  have hlin : Real.sqrt s + u ≤
      Real.sqrt (s + u ^ 2) * Real.sqrt 2 := by
    nlinarith
  have hupper_quad : s + u ^ 2 ≤ (Real.sqrt s + u) ^ 2 := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg s) hu]
  have hupper : Real.sqrt (s + u ^ 2) ≤ Real.sqrt s + u := by
    nlinarith [Real.sqrt_nonneg (s + u ^ 2)]
  exact ⟨(div_le_iff₀ htwo).2 hlin, hupper⟩

/-- The exterior reciprocal majorant factors uniformly into the spin
    and radial coordinates, preserving the sharp sqrt(2) in the exponent. -/
theorem tp12c_exterior_ray_majorant (s u rate : ℝ)
    (hs : 0 ≤ s) (hu : 0 ≤ u) (hrate : 0 ≤ rate) :
    Real.sqrt (s + u ^ 2) * Real.exp (-rate * Real.sqrt (s + u ^ 2)) ≤
      (Real.sqrt s + u) *
        Real.exp (-(rate / Real.sqrt 2) * Real.sqrt s) *
        Real.exp (-(rate / Real.sqrt 2) * u) := by
  obtain ⟨hl, hr⟩ := tp12c_ray_comparison s u hs hu
  have hmul := mul_le_mul_of_nonneg_left hl hrate
  have hrew : rate * ((Real.sqrt s + u) / Real.sqrt 2) =
      (rate / Real.sqrt 2) * (Real.sqrt s + u) := by ring
  rw [hrew] at hmul
  have hmono : -rate * Real.sqrt (s + u ^ 2) ≤
      -(rate / Real.sqrt 2) * (Real.sqrt s + u) := by
    linarith
  have hexp := (Real.exp_le_exp).mpr hmono
  have hnonneg : 0 ≤ Real.sqrt s + u :=
    add_nonneg (Real.sqrt_nonneg _) hu
  have hsplit : Real.exp (-(rate / Real.sqrt 2) * (Real.sqrt s + u)) =
      Real.exp (-(rate / Real.sqrt 2) * Real.sqrt s) *
        Real.exp (-(rate / Real.sqrt 2) * u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    Real.sqrt (s + u ^ 2) * Real.exp (-rate * Real.sqrt (s + u ^ 2))
        ≤ (Real.sqrt s + u) * Real.exp (-rate * Real.sqrt (s + u ^ 2)) :=
      mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le
    _ ≤ (Real.sqrt s + u) *
        Real.exp (-(rate / Real.sqrt 2) * (Real.sqrt s + u)) :=
      mul_le_mul_of_nonneg_left hexp hnonneg
    _ = (Real.sqrt s + u) *
        Real.exp (-(rate / Real.sqrt 2) * Real.sqrt s) *
        Real.exp (-(rate / Real.sqrt 2) * u) := by rw [hsplit]; ring

/-- Physical specialization to every integer output spin (including zero). -/
theorem tp12c_integer_spin_exterior_majorant (j : ℤ) (u rate : ℝ)
    (hu : 0 ≤ u) (hrate : 0 ≤ rate) :
    Real.sqrt (|(j : ℝ)| + u ^ 2) *
      Real.exp (-rate * Real.sqrt (|(j : ℝ)| + u ^ 2)) ≤
      (Real.sqrt |(j : ℝ)| + u) *
        Real.exp (-(rate / Real.sqrt 2) * Real.sqrt |(j : ℝ)|) *
        Real.exp (-(rate / Real.sqrt 2) * u) :=
  tp12c_exterior_ray_majorant |(j : ℝ)| u rate (abs_nonneg _) hu hrate

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12c_radial_exp_integrable (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun u : ℝ => Real.exp (-a * u)) (Ioi 0) := by
  exact integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0

theorem tp12c_radial_exp_integral (a : ℝ) (ha : 0 < a) :
    (∫ u : ℝ in Ioi 0, Real.exp (-a * u)) = 1 / a := by
  rw [integral_exp_mul_Ioi (neg_neg_of_pos ha)]
  simp

theorem tp12c_radial_first_moment_integrable (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun u : ℝ => u * Real.exp (-a * u)) (Ioi 0) := by
  have h : IntegrableOn (fun x : ℝ => Real.exp (-x) * x) (Ioi 0) := by
    have hh := Real.GammaIntegral_convergent (s := 2) (by norm_num)
    have he : (2 : ℝ) - 1 = 1 := by norm_num
    simpa only [he, Real.rpow_one] using hh
  have hscaled := (integrableOn_Ioi_comp_mul_left_iff
    (fun x : ℝ => Real.exp (-x) * x) 0 ha).2 (by simpa using h)
  have hc := hscaled.const_mul a⁻¹
  have he : (fun u : ℝ => u * Real.exp (-a * u)) =
      (fun u : ℝ => a⁻¹ * (Real.exp (-(a * u)) * (a * u))) := by
    funext u
    rw [neg_mul]
    field_simp [ha.ne']
    <;> ring
  rw [he]
  exact hc

theorem tp12c_radial_first_moment_integral (a : ℝ) (ha : 0 < a) :
    (∫ u : ℝ in Ioi 0, u * Real.exp (-a * u)) = 1 / a ^ 2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := 2) (r := a) (by norm_num) ha
  have hg : Real.Gamma 2 = 1 := by
    simpa using (Real.Gamma_nat_eq_factorial 1)
  rw [hg] at h
  norm_num [Real.rpow_two, Real.rpow_one, neg_mul] at h
  simpa only [neg_mul, one_div] using h

theorem tp12c_factored_majorant_integrable (s a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun u : ℝ => (Real.sqrt s + u) *
      Real.exp (-a * Real.sqrt s) * Real.exp (-a * u)) (Ioi 0) := by
  have h := ((tp12c_radial_exp_integrable a ha).const_mul (Real.sqrt s)).add
    (tp12c_radial_first_moment_integrable a ha)
  have he : (fun u : ℝ => (Real.sqrt s + u) *
      Real.exp (-a * Real.sqrt s) * Real.exp (-a * u)) =
      (fun u : ℝ => Real.exp (-a * Real.sqrt s) *
        (Real.sqrt s * Real.exp (-a * u) + u * Real.exp (-a * u))) := by
    funext u
    ring
  rw [he]
  exact h.const_mul (Real.exp (-a * Real.sqrt s))

theorem tp12c_factored_majorant_integral (s a : ℝ) (ha : 0 < a) :
    (∫ u : ℝ in Ioi 0, (Real.sqrt s + u) *
      Real.exp (-a * Real.sqrt s) * Real.exp (-a * u)) =
      Real.exp (-a * Real.sqrt s) * (Real.sqrt s / a + 1 / a ^ 2) := by
  have heq : (fun u : ℝ => (Real.sqrt s + u) *
      Real.exp (-a * Real.sqrt s) * Real.exp (-a * u)) =
      (fun u : ℝ => Real.exp (-a * Real.sqrt s) *
        (Real.sqrt s * Real.exp (-a * u) + u * Real.exp (-a * u))) := by
    funext u
    ring
  rw [heq, integral_const_mul, integral_add
    ((tp12c_radial_exp_integrable a ha).const_mul (Real.sqrt s))
    (tp12c_radial_first_moment_integrable a ha), integral_const_mul,
    tp12c_radial_exp_integral a ha, tp12c_radial_first_moment_integral a ha]
  ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12c_exp_neg_fourth_fifth (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-t) * (t ^ 5 + t ^ 4) ≤ 144 := by
  have h4 := Real.pow_div_factorial_le_exp t ht 4
  have h5 := Real.pow_div_factorial_le_exp t ht 5
  norm_num at h4 h5
  have hp : 0 < Real.exp t := Real.exp_pos _
  rw [Real.exp_neg]
  have h4' : t ^ 4 ≤ 24 * Real.exp t := by linarith
  have h5' : t ^ 5 ≤ 120 * Real.exp t := by linarith
  rw [mul_comm, ← div_eq_mul_inv]
  apply (div_le_iff₀ hp).2
  linarith

theorem tp12c_radial_inverse_square (s a : ℝ) (hs : 1 ≤ s) (ha : 0 < a) :
    Real.exp (-a * Real.sqrt s) * (Real.sqrt s / a + 1 / a ^ 2) ≤
      144 / (a ^ 6 * s ^ 2) := by
  have hs0 : 0 ≤ s := by linarith
  have hsq := Real.sq_sqrt hs0
  have h := tp12c_exp_neg_fourth_fifth (a * Real.sqrt s) (by positivity)
  have hd : 0 < a ^ 6 * s ^ 2 := by positivity
  apply (le_div_iff₀ hd).2
  calc
    _ = Real.exp (-(a * Real.sqrt s)) *
        ((a * Real.sqrt s) ^ 5 + (a * Real.sqrt s) ^ 4) := by
      rw [neg_mul]
      have hsa : s ^ 2 = Real.sqrt s ^ 4 := by calc
        s ^ 2 = (Real.sqrt s ^ 2) ^ 2 := congrArg (fun x : ℝ => x ^ 2) hsq.symm
        _ = Real.sqrt s ^ 4 := by ring
      rw [hsa]
      field_simp [ha.ne']
      <;> ring
    _ ≤ 144 := h

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

-- Manuscript (3.16), with the scalar threshold value given by continuity.
def tp12e_W (j : ℤ) (u : ℝ) : ℝ :=
  2 * (abs (j : ℝ) + u^2) / Real.sqrt (2 * abs (j : ℝ) + u^2)

theorem tp12e_W_positive (j : ℤ) (u : ℝ) (hu : 0 < u) :
    0 < tp12e_W j u := by
  exact tp12a_physical_envelope_positive (j : ℝ) u hu

theorem tp12e_W_growth (j : ℤ) (u : ℝ) (hu : 0 < u) :
    tp12e_W j u ≤ 2 * Real.sqrt (abs (j : ℝ) + u^2) := by
  exact tp12a_physical_envelope_growth (j : ℝ) u hu

theorem tp12e_W_scalar (u : ℝ) : tp12e_W 0 u = 2 * abs u := by
  unfold tp12e_W
  simp only [Int.cast_zero, abs_zero, zero_add, mul_zero, Real.sqrt_sq_eq_abs]
  by_cases h : u = 0
  · simp [h]
  · have ha : abs u ≠ 0 := abs_ne_zero.mpr h
    apply (div_eq_iff ha).2
    rw [mul_assoc, ← sq, sq_abs]

theorem tp12e_W_measurable (j : ℤ) : Measurable (tp12e_W j) := by
  unfold tp12e_W
  fun_prop

theorem tp12e_W_joint : Measurable (fun z : ℤ × ℝ => tp12e_W z.1 z.2) := by
  have hj : Measurable (fun z : ℤ × ℝ => (z.1 : ℝ)) :=
    (Measurable.of_discrete : Measurable (fun j : ℤ => (j : ℝ))).comp measurable_fst
  unfold tp12e_W
  fun_prop

theorem tp12e_weight_measurable :
    Measurable (MacM.EMB.C02.Hilbert.weight tp12e_W (fun j u => abs (j : ℝ) + u^2) 1) := by
  have hj : Measurable (fun z : ℤ × ℝ => (z.1 : ℝ)) :=
    (Measurable.of_discrete : Measurable (fun j : ℤ => (j : ℝ))).comp measurable_fst
  have hw := tp12e_W_joint
  unfold MacM.EMB.C02.Hilbert.weight
  fun_prop

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12c_radial_nat_summable (a : ℝ) (ha : 0 < a) :
    Summable (fun n : ℕ =>
      Real.exp (-a * Real.sqrt (n : ℝ)) *
        (Real.sqrt (n : ℝ) / a + 1 / a ^ 2)) := by
  have hp : Summable (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hz : Summable (fun n : ℕ =>
      if n = 0 then 1 / a ^ 2 else 0) :=
    summable_of_ne_finset_zero (s := {0}) (by
      intro n hn
      simp_all)
  have hm := (hp.mul_left (144 / a ^ 6)).add hz
  refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ hm
  intro n
  by_cases hn : n = 0
  · subst n
    simp [Real.rpow_neg]
  · have hn' : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have h := tp12c_radial_inverse_square (n : ℝ) a hn' ha
    simp only [hn, if_false, add_zero]
    rw [Real.rpow_neg (by positivity), Real.rpow_two]
    convert h using 1 <;> ring

theorem tp12c_radial_spin_summable (a : ℝ) (ha : 0 < a) :
    Summable (fun j : ℤ =>
      Real.exp (-a * Real.sqrt |(j : ℝ)|) *
        (Real.sqrt |(j : ℝ)| / a + 1 / a ^ 2)) := by
  have h := tp12c_radial_nat_summable a ha
  let F : ℕ → ℝ := fun n =>
    Real.exp (-a * Real.sqrt (n : ℝ)) *
      (Real.sqrt (n : ℝ) / a + 1 / a ^ 2)
  have hF : Summable F := h
  let e : ℤ → ℕ × Bool := fun j => (j.natAbs, decide (0 ≤ j))
  have he : Function.Injective e := by
    intro i j hij
    have hab := congrArg Prod.fst hij
    have hsign := congrArg Prod.snd hij
    change i.natAbs = j.natAbs at hab
    change decide (0 ≤ i) = decide (0 ≤ j) at hsign
    have hiff : (0 ≤ i) ↔ (0 ≤ j) := by
      simpa only [decide_eq_decide] using hsign
    omega
  have hprod : Summable (fun p : ℕ × Bool => F p.1) := by
    have hn : ∀ p : ℕ × Bool, 0 ≤ F p.1 := by
      intro p
      dsimp [F]
      positivity
    apply (summable_prod_of_nonneg hn).2
    constructor
    · intro n
      apply summable_of_ne_finset_zero (s := Finset.univ)
      simp
    · simpa [tsum_fintype, Fintype.sum_bool, two_mul] using hF.add hF
  have hh := hprod.comp_injective he
  convert hh using 1
  funext j
  simp [e, F, Int.cast_natAbs]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

-- Compare the physical thermal envelope to the already certified radial
-- majorant at rate one. The constant exp(1) absorbs the bounded region.
theorem tp12e_thermal_envelope_bound (j : ℤ) (u : ℝ) (hu : 0 < u) :
    tp12e_W j u * Real.exp (-(abs (j : ℝ) + u^2)) ≤
      (2 * Real.exp 1) * ((Real.sqrt (abs (j : ℝ)) + u) *
        Real.exp (-(1 / Real.sqrt 2) * Real.sqrt (abs (j : ℝ))) *
        Real.exp (-(1 / Real.sqrt 2) * u)) := by
  let E := abs (j : ℝ) + u^2
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hs := Real.sq_sqrt hE
  have he : -E ≤ 1 - Real.sqrt E := by nlinarith [sq_nonneg (Real.sqrt E - 1)]
  have hex := Real.exp_le_exp.mpr he
  rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg] at hex
  have hW := tp12e_W_growth j u hu
  have hR := tp12c_integer_spin_exterior_majorant j u 1 hu.le (by norm_num)
  change tp12e_W j u * Real.exp (-E) ≤ _
  calc
    _ ≤ (2 * Real.sqrt E) * (Real.exp 1 * Real.exp (-Real.sqrt E)) :=
      mul_le_mul hW hex (Real.exp_pos _).le (by positivity)
    _ = (2 * Real.exp 1) * (Real.sqrt E * Real.exp (-Real.sqrt E)) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [neg_mul, one_mul] using hR

theorem tp12e_thermal_envelope_row (j : ℤ) :
    IntegrableOn (fun u => tp12e_W j u * Real.exp (-(abs (j : ℝ) + u^2)))
      (Ioi 0) volume := by
  have ha : 0 < (1 : ℝ) / Real.sqrt 2 := by positivity
  have h := (tp12c_factored_majorant_integrable (abs (j : ℝ))
    (1 / Real.sqrt 2) ha).const_mul (2 * Real.exp 1)
  have hm : Measurable (fun u : ℝ =>
      tp12e_W j u * Real.exp (-(abs (j : ℝ) + u^2))) := by
    have hw := tp12e_W_measurable j
    fun_prop
  apply h.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
  have hp := tp12e_W_positive j u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp.le (Real.exp_pos _).le)]
  exact tp12e_thermal_envelope_bound j u hu

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12c_exterior_spin_integrable (j : ℤ) (rate : ℝ) (hr : 0 < rate) :
    IntegrableOn (fun u : ℝ =>
      Real.sqrt (|(j : ℝ)| + u ^ 2) *
        Real.exp (-rate * Real.sqrt (|(j : ℝ)| + u ^ 2))) (Ioi 0) := by
  have ha : 0 < rate / Real.sqrt 2 := by positivity
  apply (tp12c_factored_majorant_integrable |(j : ℝ)| (rate / Real.sqrt 2) ha).mono'
  · exact (by fun_prop : Measurable (fun u : ℝ =>
      Real.sqrt (|(j : ℝ)| + u ^ 2) *
        Real.exp (-rate * Real.sqrt (|(j : ℝ)| + u ^ 2)))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact tp12c_integer_spin_exterior_majorant j u rate (le_of_lt hu) hr.le

theorem tp12c_exterior_spin_integral_bound (j : ℤ) (rate : ℝ) (hr : 0 < rate) :
    (∫ u : ℝ in Ioi 0, Real.sqrt (|(j : ℝ)| + u ^ 2) *
        Real.exp (-rate * Real.sqrt (|(j : ℝ)| + u ^ 2))) ≤
      Real.exp (-(rate / Real.sqrt 2) * Real.sqrt |(j : ℝ)|) *
        (Real.sqrt |(j : ℝ)| / (rate / Real.sqrt 2) +
          1 / (rate / Real.sqrt 2) ^ 2) := by
  have ha : 0 < rate / Real.sqrt 2 := by positivity
  rw [← tp12c_factored_majorant_integral |(j : ℝ)| (rate / Real.sqrt 2) ha]
  apply integral_mono_ae (tp12c_exterior_spin_integrable j rate hr)
    (tp12c_factored_majorant_integrable |(j : ℝ)| (rate / Real.sqrt 2) ha)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact tp12c_integer_spin_exterior_majorant j u rate (le_of_lt hu) hr.le

theorem tp12c_exterior_global_integrability (rate : ℝ) (hr : 0 < rate) :
    (∀ j : ℤ, IntegrableOn (fun u : ℝ =>
      Real.sqrt (|(j : ℝ)| + u ^ 2) *
        Real.exp (-rate * Real.sqrt (|(j : ℝ)| + u ^ 2))) (Ioi 0)) ∧
    Summable (fun j : ℤ => ∫ u : ℝ in Ioi 0,
      Real.sqrt (|(j : ℝ)| + u ^ 2) *
        Real.exp (-rate * Real.sqrt (|(j : ℝ)| + u ^ 2))) := by
  refine ⟨fun j => tp12c_exterior_spin_integrable j rate hr, ?_⟩
  have ha : 0 < rate / Real.sqrt 2 := by positivity
  refine Summable.of_nonneg_of_le (fun j => integral_nonneg (fun u => by positivity))
    (fun j => tp12c_exterior_spin_integral_bound j rate hr)
    (tp12c_radial_spin_summable (rate / Real.sqrt 2) ha)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open Wariorge.WeakStarFixedPoint
open MacM.EMB.C02.Hilbert

theorem tp12e_thermal_envelope_summable :
    Summable (fun j : ℤ => ∫ u in Ioi (0 : ℝ),
      tp12e_W j u * Real.exp (-(abs (j : ℝ) + u^2)) ∂volume) := by
  let a : ℝ := 1 / Real.sqrt 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hs := (tp12c_radial_spin_summable a ha).mul_left (2 * Real.exp 1)
  refine Summable.of_nonneg_of_le ?_ ?_ hs
  · intro j
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    exact mul_nonneg (tp12e_W_positive j u hu).le (Real.exp_pos _).le
  · intro j
    rw [← tp12c_factored_majorant_integral (abs (j : ℝ)) a ha,
      ← integral_const_mul]
    apply integral_mono_ae (tp12e_thermal_envelope_row j)
      ((tp12c_factored_majorant_integrable (abs (j : ℝ)) a ha).const_mul (2 * Real.exp 1))
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    exact tp12e_thermal_envelope_bound j u hu

theorem tp12e_halfline_measure :
    μh = (volume : Measure ℝ).restrict (Ioi 0) := by
  unfold μh
  apply Measure.restrict_congr_set
  have hne : ∀ᵐ u : ℝ ∂(volume : Measure ℝ), u ≠ 0 := by
    rw [ae_iff]
    simpa only [not_ne_iff] using (measure_singleton (0 : ℝ) : (volume : Measure ℝ) {0} = 0)
  filter_upwards [hne] with u hu
  apply propext
  change (0 ≤ u ↔ 0 < u)
  exact ⟨fun h => lt_of_le_of_ne h (Ne.symm hu), le_of_lt⟩

theorem tp12e_thermal_weight_finite :
    (∑' j : ℤ, ∫⁻ u, weight tp12e_W
      (fun k v => abs (k : ℝ) + v^2) 1 (j,u) ∂μh) < ⊤ := by
  rw [tp12e_halfline_measure]
  have hn (j : ℤ) : 0 ≤ ∫ u in Ioi (0 : ℝ),
      tp12e_W j u * Real.exp (-(abs (j : ℝ) + u^2)) ∂volume := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    exact mul_nonneg (tp12e_W_positive j u hu).le (Real.exp_pos _).le
  have he (j : ℤ) :
      (∫⁻ u, weight tp12e_W (fun k v => abs (k : ℝ) + v^2) 1 (j,u)
        ∂((volume : Measure ℝ).restrict (Ioi 0))) =
      ENNReal.ofReal (∫ u in Ioi (0 : ℝ),
        tp12e_W j u * Real.exp (-(abs (j : ℝ) + u^2)) ∂volume) := by
    simp only [weight, neg_mul, one_mul]
    exact (ofReal_integral_eq_lintegral_ofReal (tp12e_thermal_envelope_row j)
      (by
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
        exact mul_nonneg (tp12e_W_positive j u hu).le (Real.exp_pos _).le)).symm
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg hn tp12e_thermal_envelope_summable]
  exact ENNReal.ofReal_lt_top

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12c_exterior_reciprocal_integrability
    (p : ℤ → ℝ → ℝ) (C rate : ℝ)
    (hC : 0 < C) (hr : 0 < rate)
    (hm : ∀ j, Measurable (p j))
    (hlower : ∀ (j : ℤ) (u : ℝ), 0 < u →
      C * Real.exp (rate * Real.sqrt (|(j : ℝ)| + u ^ 2)) ≤
      Real.sqrt (|(j : ℝ)| + u ^ 2) * p j u) :
    (∀ j : ℤ, IntegrableOn (fun u : ℝ => (p j u)⁻¹) (Ioi 0)) ∧
    Summable (fun j : ℤ => ∫ u : ℝ in Ioi 0, (p j u)⁻¹) := by
  let G : ℤ → ℝ → ℝ := fun j u =>
    Real.sqrt (|(j : ℝ)| + u ^ 2) *
      Real.exp (-rate * Real.sqrt (|(j : ℝ)| + u ^ 2))
  have hG := tp12c_exterior_global_integrability rate hr
  have hdom (j : ℤ) (u : ℝ) (hu : 0 < u) :
      0 ≤ (p j u)⁻¹ ∧ (p j u)⁻¹ ≤ C⁻¹ * G j u := by
    let x := Real.sqrt (|(j : ℝ)| + u ^ 2)
    have hx : 0 < x := by
      dsimp [x]
      apply Real.sqrt_pos.2
      positivity
    have hl : C * Real.exp (rate * x) ≤ x * p j u := hlower j u hu
    have he : 0 < Real.exp (rate * x) := Real.exp_pos _
    have hp : 0 < p j u := by
      by_contra! hn
      have hnp := mul_nonpos_of_nonneg_of_nonpos hx.le hn
      have hpos := mul_pos hC he
      linarith
    refine ⟨inv_nonneg.mpr hp.le, ?_⟩
    change (p j u)⁻¹ ≤ C⁻¹ * (x * Real.exp (-rate * x))
    rw [neg_mul, Real.exp_neg, ← one_div]
    apply (div_le_iff₀ hp).2
    have hh := mul_le_mul_of_nonneg_left hl
      (inv_nonneg.mpr (mul_nonneg hC.le he.le))
    have hc : (C * Real.exp (rate * x))⁻¹ *
        (C * Real.exp (rate * x)) = 1 := by
      field_simp [hC.ne', he.ne']
    rw [hc] at hh
    rw [mul_inv] at hh
    convert hh using 1 <;> ring
  have hi (j : ℤ) : IntegrableOn (fun u : ℝ => (p j u)⁻¹) (Ioi 0) := by
    apply ((hG.1 j).const_mul C⁻¹).mono' (hm j).inv.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    obtain ⟨hn, hb⟩ := hdom j u hu
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact hb
  refine ⟨hi, ?_⟩
  have hs : Summable (fun j : ℤ => C⁻¹ * ∫ u : ℝ in Ioi 0, G j u) :=
    hG.2.mul_left C⁻¹
  apply Summable.of_nonneg_of_le _ _ hs
  · intro j
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (hdom j u hu).1
  · intro j
    rw [← integral_const_mul]
    apply integral_mono_ae (hi j) ((hG.1 j).const_mul C⁻¹)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (hdom j u hu).2

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

-- The prescribed scalar threshold atom, supported at one index.
def tp12e_thresholdMass (K : ℕ) (z : ℤ × ℕ) : ℝ :=
  if z = (0, 0) then (K : ℝ) else 0

theorem tp12e_thresholdMass_thermal (K : ℕ) (b : ℝ) :
    Summable (fun z : ℤ × ℕ => abs (tp12e_thresholdMass K z) *
      Real.exp (-b * (0 : ℝ))) := by
  apply summable_of_ne_finset_zero (s := {(0, 0)})
  intro z hz
  have h : z ≠ (0, 0) := by simpa using hz
  unfold tp12e_thresholdMass
  rw [if_neg h, abs_zero, zero_mul]

def tp12e_thresholdDiscrete (K : ℕ) : TP11SignedDiscrete where
  energy := fun _ => 0
  mass := tp12e_thresholdMass K
  thermal := fun b _ => tp12e_thresholdMass_thermal K b

theorem tp12e_thresholdMass_exact (K : ℕ) :
    (tp12e_thresholdDiscrete K).mass (0, 0) = (K : ℝ) := by
  simp [tp12e_thresholdDiscrete, tp12e_thresholdMass]

theorem tp12e_thresholdMass_off (K : ℕ) (z : ℤ × ℕ)
    (hz : z ≠ (0, 0)) : (tp12e_thresholdDiscrete K).mass z = 0 := by
  change tp12e_thresholdMass K z = 0
  unfold tp12e_thresholdMass
  exact if_neg hz

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

-- A finite spin and bounded radial correction to the exterior envelope.
theorem tp12c_compact_envelope_integrable (S : Finset ℤ) (U M : ℝ)
    (j : ℤ) :
    IntegrableOn (fun u : ℝ =>
      if j ∈ S then (Ioc (0 : ℝ) U).indicator (fun _ => M) u else 0)
      (Ioi 0) := by
  classical
  by_cases hj : j ∈ S
  · simp only [hj, if_true]
    have h : IntegrableOn (fun _ : ℝ => M) (Ioc 0 U) :=
      integrableOn_const.mpr (Or.inr (by simp))
    exact (h.integrable_indicator measurableSet_Ioc).integrableOn
  · simp [hj]

theorem tp12c_compact_envelope_summable (S : Finset ℤ) (U M : ℝ) :
    Summable (fun j : ℤ => ∫ u : ℝ in Ioi 0,
      if j ∈ S then (Ioc (0 : ℝ) U).indicator (fun _ => M) u else 0) := by
  classical
  apply summable_of_ne_finset_zero (s := S)
  intro j hj
  simp [hj]

-- Combine a bounded interior with the actual exterior majorant.
theorem tp12c_reciprocal_compact_exterior
    (p : ℤ → ℝ → ℝ) (S : Finset ℤ) (U M C rate : ℝ)
    (hM : 0 ≤ M) (hC : 0 < C) (hr : 0 < rate)
    (hm : ∀ j, Measurable (p j))
    (hp : ∀ j u, 0 < u → 0 < p j u)
    (hint : ∀ j u, j ∈ S → 0 < u → u ≤ U → (p j u)⁻¹ ≤ M)
    (hext : ∀ j u, 0 < u → (j ∉ S ∨ U < u) →
      (p j u)⁻¹ ≤ C⁻¹ * (Real.sqrt (|(j : ℝ)| + u ^ 2) *
        Real.exp (-rate * Real.sqrt (|(j : ℝ)| + u ^ 2)))) :
    (∀ j : ℤ, IntegrableOn (fun u : ℝ => (p j u)⁻¹) (Ioi 0)) ∧
    Summable (fun j : ℤ => ∫ u : ℝ in Ioi 0, (p j u)⁻¹) := by
  classical
  let G : ℤ → ℝ → ℝ := fun j u =>
    Real.sqrt (|(j : ℝ)| + u ^ 2) *
      Real.exp (-rate * Real.sqrt (|(j : ℝ)| + u ^ 2))
  let B : ℤ → ℝ → ℝ := fun j u =>
    if j ∈ S then (Ioc (0 : ℝ) U).indicator (fun _ => M) u else 0
  have hG := tp12c_exterior_global_integrability rate hr
  have hB (j : ℤ) : IntegrableOn (B j) (Ioi 0) :=
    tp12c_compact_envelope_integrable S U M j
  have hE (j : ℤ) : IntegrableOn (fun u => C⁻¹ * G j u + B j u) (Ioi 0) :=
    ((hG.1 j).const_mul C⁻¹).add (hB j)
  have hdom (j : ℤ) (u : ℝ) (hu : 0 < u) :
      (p j u)⁻¹ ≤ C⁻¹ * G j u + B j u := by
    have hg : 0 ≤ C⁻¹ * G j u := by dsimp [G]; positivity
    by_cases hj : j ∈ S
    · by_cases hU : u ≤ U
      · have hb : B j u = M := by simp [B, hj, Set.indicator_of_mem, show u ∈ Ioc 0 U from ⟨hu,hU⟩]
        rw [hb]
        linarith [hint j u hj hu hU]
      · have hb : B j u = 0 := by
          simp [B, hj, show u ∉ Ioc 0 U from fun h => hU h.2]
        rw [hb, add_zero]
        exact hext j u hu (Or.inr (lt_of_not_ge hU))
    · have hb : B j u = 0 := by simp [B, hj]
      rw [hb, add_zero]
      exact hext j u hu (Or.inl hj)
  have hi (j : ℤ) : IntegrableOn (fun u : ℝ => (p j u)⁻¹) (Ioi 0) := by
    apply (hE j).mono' (hm j).inv.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hp j u hu).le)]
    exact hdom j u hu
  refine ⟨hi, ?_⟩
  have hs : Summable (fun j : ℤ =>
      C⁻¹ * (∫ u : ℝ in Ioi 0, G j u) + ∫ u : ℝ in Ioi 0, B j u) :=
    (hG.2.mul_left C⁻¹).add (tp12c_compact_envelope_summable S U M)
  apply Summable.of_nonneg_of_le _ _ hs
  · intro j
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact inv_nonneg.mpr (hp j u hu).le
  · intro j
    rw [← integral_const_mul, ← integral_add ((hG.1 j).const_mul C⁻¹) (hB j)]
    apply integral_mono_ae (hi j) (hE j)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact hdom j u hu

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12c_scaled_reciprocal_integral (p : ℝ → ℝ) (K : ℝ)
    (hK : 0 < K) :
    (∫ u : ℝ in Ioi 0, (K * p u)⁻¹) =
      K⁻¹ * (∫ u : ℝ in Ioi 0, (p u)⁻¹) := by
  simp only [mul_inv, integral_const_mul]

theorem tp12c_scaled_reciprocal_budget (p : ℤ → ℝ → ℝ) (K : ℝ)
    (hK : 0 < K)
    (hi : ∀ j, IntegrableOn (fun u : ℝ => (p j u)⁻¹) (Ioi 0))
    (hs : Summable (fun j : ℤ => ∫ u : ℝ in Ioi 0, (p j u)⁻¹)) :
    (∀ j, IntegrableOn (fun u : ℝ => (K * p j u)⁻¹) (Ioi 0)) ∧
    Summable (fun j : ℤ => ∫ u : ℝ in Ioi 0, (K * p j u)⁻¹) ∧
    (∑' j : ℤ, ∫ u : ℝ in Ioi 0, (K * p j u)⁻¹) =
      K⁻¹ * (∑' j : ℤ, ∫ u : ℝ in Ioi 0, (p j u)⁻¹) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    simpa only [mul_inv] using (hi j).const_mul K⁻¹
  · simpa only [tp12c_scaled_reciprocal_integral _ K hK] using hs.mul_left K⁻¹
  · simp only [tp12c_scaled_reciprocal_integral _ K hK, tsum_mul_left]

theorem tp12c_large_K_budget (C B : ℝ) :
    ∃ K0 : ℕ, ∀ K : ℕ, K0 ≤ K →
      0 < (K : ℝ) ∧ (C / 8) * ((K : ℝ)⁻¹ * B) ≤ 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (C / 8 * B))
  refine ⟨N, fun K hK => ?_⟩
  have hn : (N : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hp : 0 < (K : ℝ) := by linarith [le_max_left (1 : ℝ) (C / 8 * B)]
  refine ⟨hp, ?_⟩
  calc
    _ = (C / 8 * B) / (K : ℝ) := by ring
    _ ≤ 1 := (div_le_iff₀ hp).2 (by
      rw [one_mul]
      linarith [le_max_right (1 : ℝ) (C / 8 * B)])

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

-- Reserve index zero in every row; shift the prescribed seed without
-- changing its spin, energy, or signed multiplicity.
def tp12e_combinedEnergy (S : TP11SignedDiscrete) (z : ℤ × ℕ) : ℝ :=
  match z.2 with
  | 0 => 0
  | n + 1 => S.energy (z.1, n)

def tp12e_combinedMass (S : TP11SignedDiscrete) (K : ℕ) (z : ℤ × ℕ) : ℝ :=
  match z.2 with
  | 0 => tp12e_thresholdMass K z
  | n + 1 => S.mass (z.1, n)

theorem tp12e_combined_seed_exact (S : TP11SignedDiscrete) (K : ℕ)
    (j : ℤ) (n : ℕ) :
    tp12e_combinedEnergy S (j, n+1) = S.energy (j,n) ∧
    tp12e_combinedMass S K (j,n+1) = S.mass (j,n) := by
  exact ⟨rfl, rfl⟩

theorem tp12e_combined_threshold_exact (S : TP11SignedDiscrete) (K : ℕ) :
    tp12e_combinedEnergy S (0,0) = 0 ∧
    tp12e_combinedMass S K (0,0) = (K : ℝ) := by
  refine ⟨rfl, ?_⟩
  exact tp12e_thresholdMass_exact K

theorem tp12e_combined_other_zero (S : TP11SignedDiscrete) (K : ℕ)
    (j : ℤ) (hj : j ≠ 0) :
    tp12e_combinedMass S K (j,0) = 0 := by
  change tp12e_thresholdMass K (j,0) = 0
  apply tp12e_thresholdMass_off
  intro h
  exact hj (congrArg Prod.fst h)

theorem tp12e_combined_thermal (S : TP11SignedDiscrete) (K : ℕ)
    (b : ℝ) (hb : 0 < b) :
    Summable (fun z : ℤ × ℕ => abs (tp12e_combinedMass S K z) *
      Real.exp (-b * tp12e_combinedEnergy S z)) := by
  let f : ℤ × ℕ → ℝ := fun z =>
    abs (tp12e_combinedMass S K z) * Real.exp (-b * tp12e_combinedEnergy S z)
  have hseed := S.thermal b hb
  have hzero := tp12e_thresholdMass_thermal K b
  have hrows : ∀ j : ℤ, Summable (fun n : ℕ => f (j,n)) := by
    intro j
    apply (summable_nat_add_iff 1).mp
    simpa [f, tp12e_combinedMass, tp12e_combinedEnergy, Nat.add_comm] using hseed.prod_factor j
  apply summable_prod_of_nonneg (fun z => by dsimp [f]; positivity) |>.mpr
  refine ⟨hrows, ?_⟩
  have hsum : ∀ j : ℤ, (∑' n : ℕ, f (j,n)) =
      (abs (tp12e_thresholdMass K (j,0)) * Real.exp (-b * (0 : ℝ))) +
      ∑' n : ℕ, abs (S.mass (j,n)) * Real.exp (-b * S.energy (j,n)) := by
    intro j
    rw [← (hrows j).sum_add_tsum_nat_add 1]
    simp [f, tp12e_combinedMass, tp12e_combinedEnergy, Nat.add_comm]
  change Summable (fun j : ℤ => ∑' n : ℕ, f (j,n))
  simp_rw [hsum]
  exact (hzero.prod.congr (fun j => by
    rw [tsum_eq_single 0]
    intro n hn
    have hz : (j,n) ≠ (0,0) := fun h => hn (congrArg Prod.snd h)
    unfold tp12e_thresholdMass
    rw [if_neg hz, abs_zero, zero_mul])).add hseed.prod

def tp12e_combinedDiscrete (S : TP11SignedDiscrete) (K : ℕ) : TP11SignedDiscrete where
  energy := tp12e_combinedEnergy S
  mass := tp12e_combinedMass S K
  thermal := tp12e_combined_thermal S K

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12c_affine_density_monotone (s g W K0 K : ℝ)
    (hg : 0 ≤ g) (hK : K0 ≤ K) :
    s + K0 * g - W ≤ s + K * g - W := by
  linarith [mul_le_mul_of_nonneg_right hK hg]

theorem tp12c_affine_reciprocal_monotone (s g W K0 K : ℝ)
    (hg : 0 ≤ g) (hK : K0 ≤ K)
    (hp : 0 < s + K0 * g - W) :
    0 < s + K * g - W ∧
    (s + K * g - W)⁻¹ ≤ (s + K0 * g - W)⁻¹ := by
  have hm := tp12c_affine_density_monotone s g W K0 K hg hK
  refine ⟨lt_of_lt_of_le hp hm, ?_⟩
  simpa only [one_div] using one_div_le_one_div_of_le hp hm

theorem tp12c_affine_reciprocal_eventually_small (s g W : ℝ)
    (hg : 0 < g) (e : ℝ) (he : 0 < e) :
    ∃ N : ℕ, ∀ K : ℕ, N ≤ K →
      0 < s + (K : ℝ) * g - W ∧
      (s + (K : ℝ) * g - W)⁻¹ ≤ e := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((e⁻¹ - s + W) / g)
  refine ⟨N, fun K hK => ?_⟩
  have hn : (N : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hh := (div_lt_iff₀ hg).1 (lt_of_lt_of_le hN hn)
  have hp : 0 < s + (K : ℝ) * g - W := by
    linarith [inv_pos.mpr he]
  refine ⟨hp, ?_⟩
  rw [← one_div]
  apply (div_le_iff₀ hp).2
  have h := mul_le_mul_of_nonneg_left
    (show e⁻¹ ≤ s + (K : ℝ) * g - W by linarith) he.le
  simpa [he.ne'] using h

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

def tp12e_radiusWeight (r : ℝ) : ℝ :=
  (Real.sqrt Real.pi)⁻¹ * Real.exp (-r^2)

def tp12e_radiusVectorDensity (j : ℤ) (r d u : ℝ) : ℝ :=
  (tp12e_radiusWeight (r+d) + tp12e_radiusWeight (r-d)) /
    Real.sqrt (2 * abs (j : ℝ) + u^2)

theorem tp12e_radiusWeight_pos (r : ℝ) : 0 < tp12e_radiusWeight r := by
  unfold tp12e_radiusWeight
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.2 Real.pi_pos)) (Real.exp_pos _)

theorem tp12e_radiusVectorDensity_pos (j : ℤ) (hj : j ≠ 0)
    (r d u : ℝ) : 0 < tp12e_radiusVectorDensity j r d u := by
  have hjr : (j : ℝ) ≠ 0 := by exact_mod_cast hj
  unfold tp12e_radiusVectorDensity
  apply div_pos (add_pos (tp12e_radiusWeight_pos _) (tp12e_radiusWeight_pos _))
  apply Real.sqrt_pos.2
  have h := abs_pos.mpr hjr
  nlinarith [sq_nonneg u]

def tp12e_scalarFiller (ordinary : ℝ → ℝ) (u : ℝ) : ℝ :=
  ordinary u + 2 * Real.sqrt 2

theorem tp12e_scalarFiller_pos (ordinary : ℝ → ℝ) (u : ℝ)
    (h : 0 ≤ ordinary u) : 0 < tp12e_scalarFiller ordinary u := by
  unfold tp12e_scalarFiller
  have hp : 0 < Real.sqrt (2 : ℝ) := by positivity
  linarith

theorem tp12e_scalarFiller_threshold (ordinary : ℝ → ℝ)
    (h : ordinary 0 = 0) : tp12e_scalarFiller ordinary 0 = 2 * Real.sqrt 2 := by
  simp [tp12e_scalarFiller, h]

def tp12e_background (s g : ℤ → ℝ → ℝ) (K : ℕ) (j : ℤ) (u : ℝ) : ℝ :=
  s j u + (K : ℝ) * g j u

theorem tp12e_background_measurable (s g : ℤ → ℝ → ℝ) (K : ℕ)
    (hs : ∀ j, Measurable (s j)) (hg : ∀ j, Measurable (g j)) (j : ℤ) :
    Measurable (tp12e_background s g K j) := by
  exact (hs j).add (measurable_const.mul (hg j))

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open scoped BigOperators

-- Enumerate signed lattice vectors of nonzero spin by positive divisors.
-- The two simultaneous sign choices give the factor two.
def tp12e_radiusDivisors (j : ℤ) : Finset ℕ :=
  (Finset.Icc 1 j.natAbs).filter (fun d => d ∣ j.natAbs)

def tp12e_radiusCenter (j : ℤ) (d : ℕ) : ℝ :=
  Real.log (Real.sqrt (abs (j : ℝ)) / (d : ℝ))

def tp12e_radiusDelta (j : ℤ) (u : ℝ) : ℝ :=
  Real.arsinh (u / Real.sqrt (2 * abs (j : ℝ)))

def tp12e_nonzeroFiller (j : ℤ) (u : ℝ) : ℝ :=
  2 * ∑ d ∈ tp12e_radiusDivisors j,
    tp12e_radiusVectorDensity j (tp12e_radiusCenter j d)
      (tp12e_radiusDelta j u) u

theorem tp12e_radiusDivisors_one (j : ℤ) (hj : j ≠ 0) :
    1 ∈ tp12e_radiusDivisors j := by
  have hn : 0 < j.natAbs := by
    exact Nat.pos_of_ne_zero (by simpa using hj)
  have hle : 1 ≤ j.natAbs := by omega
  simp [tp12e_radiusDivisors, hle]

theorem tp12e_nonzeroFiller_pos (j : ℤ) (hj : j ≠ 0) (u : ℝ) :
    0 < tp12e_nonzeroFiller j u := by
  unfold tp12e_nonzeroFiller
  apply mul_pos (by norm_num)
  apply Finset.sum_pos
  · intro d hd
    exact tp12e_radiusVectorDensity_pos j hj _ _ _
  · exact ⟨1, tp12e_radiusDivisors_one j hj⟩

def tp12e_scalarOrdinary (u : ℝ) : ℝ :=
  4 / u * ∑' n : ℕ,
    tp12e_radiusWeight (Real.log (Real.sqrt 2 * u / ((n : ℝ) + 1)))

def tp12e_filler (j : ℤ) (u : ℝ) : ℝ :=
  if j = 0 then tp12e_scalarFiller tp12e_scalarOrdinary u
  else tp12e_nonzeroFiller j u

theorem tp12e_scalarOrdinary_nonneg (u : ℝ) (hu : 0 ≤ u) :
    0 ≤ tp12e_scalarOrdinary u := by
  unfold tp12e_scalarOrdinary
  apply mul_nonneg (div_nonneg (by norm_num) hu)
  exact tsum_nonneg (fun n => (tp12e_radiusWeight_pos _).le)

theorem tp12e_scalarOrdinary_zero : tp12e_scalarOrdinary 0 = 0 := by
  simp [tp12e_scalarOrdinary]

theorem tp12e_filler_pos (j : ℤ) (u : ℝ) (hu : 0 ≤ u) :
    0 < tp12e_filler j u := by
  unfold tp12e_filler
  split
  · exact tp12e_scalarFiller_pos _ _ (tp12e_scalarOrdinary_nonneg u hu)
  · exact tp12e_nonzeroFiller_pos j (by assumption) u

theorem tp12e_filler_scalar_threshold :
    tp12e_filler 0 0 = 2 * Real.sqrt 2 := by
  simpa only [tp12e_filler, if_pos rfl] using
    tp12e_scalarFiller_threshold tp12e_scalarOrdinary tp12e_scalarOrdinary_zero

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12e_radiusWeight_log_bound (x : ℝ) (hx : 0 < x) :
    tp12e_radiusWeight (Real.log x) ≤
      ((Real.sqrt Real.pi)⁻¹ * Real.exp 1) * x^2 := by
  have h : -(Real.log x)^2 ≤ 1 + (Real.log x + Real.log x) := by
    nlinarith [sq_nonneg (Real.log x + 1)]
  unfold tp12e_radiusWeight
  calc
    _ ≤ (Real.sqrt Real.pi)⁻¹ * Real.exp (1 + (Real.log x + Real.log x)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (by positivity)
    _ = _ := by rw [Real.exp_add, Real.exp_add, Real.exp_log hx]; ring

def tp12e_scalarMajorant (u : ℝ) (n : ℕ) : ℝ :=
  (((Real.sqrt Real.pi)⁻¹ * Real.exp 1) * (Real.sqrt 2 * u)^2) *
    (1 / ((n : ℝ) + 1)^2)

theorem tp12e_scalarMajorant_summable (u : ℝ) :
    Summable (tp12e_scalarMajorant u) := by
  have h := (Real.summable_one_div_nat_add_rpow 1 2).2 (by norm_num)
  have h' : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)^2) := by
    simpa [Real.rpow_natCast] using h
  exact h'.mul_left _

theorem tp12e_scalarTerm_le (u : ℝ) (hu : 0 < u) (n : ℕ) :
    tp12e_radiusWeight (Real.log (Real.sqrt 2 * u / ((n : ℝ) + 1))) ≤
      tp12e_scalarMajorant u n := by
  have h := tp12e_radiusWeight_log_bound
    (Real.sqrt 2 * u / ((n : ℝ) + 1)) (by positivity)
  unfold tp12e_scalarMajorant
  rw [div_pow] at h
  simpa only [div_eq_mul_inv, one_mul, mul_assoc] using h

theorem tp12e_scalarSeries_summable (u : ℝ) (hu : 0 < u) :
    Summable (fun n : ℕ =>
      tp12e_radiusWeight (Real.log (Real.sqrt 2 * u / ((n : ℝ) + 1)))) := by
  exact Summable.of_nonneg_of_le (fun n => (tp12e_radiusWeight_pos _).le)
    (tp12e_scalarTerm_le u hu) (tp12e_scalarMajorant_summable u)

theorem tp12e_scalarOrdinary_linear_bound (u : ℝ) (hu : 0 < u) :
    tp12e_scalarOrdinary u ≤
      (8 * ((Real.sqrt Real.pi)⁻¹ * Real.exp 1) *
        (∑' n : ℕ, 1 / ((n : ℝ) + 1)^2)) * u := by
  have h := (tp12e_scalarSeries_summable u hu).tsum_le_tsum
    (tp12e_scalarTerm_le u hu) (tp12e_scalarMajorant_summable u)
  unfold tp12e_scalarOrdinary
  calc
    _ ≤ 4 / u * (∑' n : ℕ, tp12e_scalarMajorant u n) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      simp only [tp12e_scalarMajorant, tsum_mul_left]
      have hs : (Real.sqrt (2 : ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
      rw [mul_pow, hs]
      field_simp [ne_of_gt hu]
      <;> ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open Filter

theorem tp12c_affine_ray_decay (s g W : ℝ → ℝ) (K0 : ℕ)
    (hm : ∀ n : ℕ, Measurable (fun u => (s u + ((K0+n : ℕ) : ℝ) * g u - W u)⁻¹))
    (hg : ∀ u, 0 < u → 0 < g u)
    (hp : ∀ u, 0 < u → 0 < s u + (K0 : ℝ) * g u - W u)
    (hi : IntegrableOn (fun u => (s u + (K0 : ℝ) * g u - W u)⁻¹) (Ioi 0)) :
    Tendsto (fun n : ℕ => ∫ u : ℝ in Ioi 0,
      (s u + ((K0+n : ℕ) : ℝ) * g u - W u)⁻¹) atTop (nhds 0) := by
  have h := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun n : ℕ => fun u : ℝ => (s u + ((K0+n : ℕ) : ℝ) * g u - W u)⁻¹)
    (f := fun _ => (0 : ℝ))
    (fun u => (s u + (K0 : ℝ) * g u - W u)⁻¹)
    (fun n => (hm n).aestronglyMeasurable) hi
  have hb : ∀ n : ℕ, ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      ‖(s u + ((K0+n : ℕ) : ℝ) * g u - W u)⁻¹‖ ≤
        (s u + (K0 : ℝ) * g u - W u)⁻¹ := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hk : (K0 : ℝ) ≤ ((K0+n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right K0 n
    obtain ⟨hpos, hle⟩ := tp12c_affine_reciprocal_monotone
      (s u) (g u) (W u) K0 (K0+n : ℕ) (hg u hu).le hk (hp u hu)
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
    exact hle
  have hl : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      Tendsto (fun n : ℕ => (s u + ((K0+n : ℕ) : ℝ) * g u - W u)⁻¹) atTop (nhds 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    apply Metric.tendsto_atTop.2
    intro e he
    obtain ⟨N,hN⟩ := tp12c_affine_reciprocal_eventually_small (s u) (g u) (W u) (hg u hu) (e/2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hpos, hle⟩ := hN (K0+n) (hn.trans (Nat.le_add_left n K0))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
    linarith
  simpa using h hb hl

theorem tp12c_spin_dominated_decay (A : ℕ → ℤ → ℝ) (B : ℤ → ℝ)
    (hs : Summable B) (hb : ∀ n j, 0 ≤ A n j ∧ A n j ≤ B j)
    (hl : ∀ j, Tendsto (fun n => A n j) atTop (nhds 0)) :
    Tendsto (fun n => ∑' j, A n j) atTop (nhds 0) := by
  have hi : Integrable B (Measure.count : Measure ℤ) := by
    rw [integrable_count_iff]
    have he : (fun j => ‖B j‖) = B := by
      funext j
      rw [Real.norm_eq_abs, abs_of_nonneg ((hb 0 j).1.trans (hb 0 j).2)]
    rw [he]
    exact hs
  have h := tendsto_integral_of_dominated_convergence
    (μ := (Measure.count : Measure ℤ)) (F := A) (f := fun _ => (0 : ℝ))
    B (fun n => (Measurable.of_discrete : Measurable (A n)).aestronglyMeasurable)
    hi (fun n => ae_of_all _ fun j => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb n j).1]
      exact (hb n j).2) (ae_of_all _ hl)
  have he (n : ℕ) : (∫ j : ℤ, A n j ∂Measure.count) = ∑' j, A n j := by
    have ha : Integrable (A n) (Measure.count : Measure ℤ) := by
      apply hi.mono' (Measurable.of_discrete : Measurable (A n)).aestronglyMeasurable
      exact ae_of_all _ fun j => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hb n j).1]
        exact (hb n j).2
    rw [integral_countable' ha]
    simp [measureReal_def]
  have hz : (∫ j : ℤ, (0 : ℝ) ∂Measure.count) = 0 := by
    exact integral_zero ℤ ℝ
  rw [hz] at h
  simpa only [he] using h

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open Filter

theorem tp12c_affine_global_decay (s g W : ℤ → ℝ → ℝ) (K0 : ℕ)
    (hm : ∀ n : ℕ, ∀ j : ℤ, Measurable
      (fun u => (s j u + ((K0+n : ℕ) : ℝ) * g j u - W j u)⁻¹))
    (hg : ∀ j u, 0 < u → 0 < g j u)
    (hp : ∀ j u, 0 < u → 0 < s j u + (K0 : ℝ) * g j u - W j u)
    (hi : ∀ j, IntegrableOn (fun u => (s j u + (K0 : ℝ) * g j u - W j u)⁻¹) (Ioi 0))
    (hs : Summable (fun j => ∫ u : ℝ in Ioi 0,
      (s j u + (K0 : ℝ) * g j u - W j u)⁻¹)) :
    Tendsto (fun n : ℕ => ∑' j : ℤ, ∫ u : ℝ in Ioi 0,
      (s j u + ((K0+n : ℕ) : ℝ) * g j u - W j u)⁻¹) atTop (nhds 0) := by
  apply tp12c_spin_dominated_decay _ _ hs
  · intro n j
    have hk : (K0 : ℝ) ≤ ((K0+n : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right K0 n
    have hb : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
        0 ≤ (s j u + ((K0+n : ℕ) : ℝ) * g j u - W j u)⁻¹ ∧
        (s j u + ((K0+n : ℕ) : ℝ) * g j u - W j u)⁻¹ ≤
          (s j u + (K0 : ℝ) * g j u - W j u)⁻¹ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      obtain ⟨hpos, hle⟩ := tp12c_affine_reciprocal_monotone
        (s j u) (g j u) (W j u) K0 (K0+n : ℕ) (hg j u hu).le hk (hp j u hu)
      exact ⟨inv_nonneg.mpr hpos.le, hle⟩
    have hn : IntegrableOn (fun u => (s j u + ((K0+n : ℕ) : ℝ) * g j u - W j u)⁻¹) (Ioi 0) := by
      apply (hi j).mono' (hm n j).aestronglyMeasurable
      filter_upwards [hb] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg hu.1]
      exact hu.2
    exact ⟨integral_nonneg_of_ae (hb.mono fun u hu => hu.1),
      integral_mono_ae hn (hi j) (hb.mono fun u hu => hu.2)⟩
  · intro j
    exact tp12c_affine_ray_decay (s j) (g j) (W j) K0
      (fun n => hm n j) (hg j) (hp j) (hi j)

theorem tp12c_eventual_abundance (F : ℕ → ℝ) (C : ℝ)
    (h : Tendsto F atTop (nhds 0)) :
    ∃ N : ℕ, ∀ n ≥ N, (C / 8) * F n ≤ 1 := by
  have hh : Tendsto (fun n => (C / 8) * F n) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := C / 8)).mul h
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hh 1 (by norm_num)
  refine ⟨N, fun n hn => ?_⟩
  have he := hN n hn
  rw [Real.dist_eq, sub_zero] at he
  exact (le_abs_self _).trans he.le

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open Filter

theorem tp12c_compact_normalization (s g W : ℤ → ℝ → ℝ)
    (S : Finset ℤ) (U M d : ℝ) (hd : 0 < d)
    (hs : ∀ j u, j ∈ S → 0 ≤ u → u ≤ U → -M ≤ s j u - W j u)
    (hg : ∀ j u, j ∈ S → 0 ≤ u → u ≤ U → d ≤ g j u) :
    ∃ K0 : ℕ, ∀ K : ℕ, K0 ≤ K → ∀ j u,
      j ∈ S → 0 ≤ u → u ≤ U →
      1 ≤ s j u + (K : ℝ) * g j u - W j u := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 + M) / d)
  refine ⟨N, fun K hK j u hj hu hU => ?_⟩
  have hk : (N : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hkd := (div_lt_iff₀ hd).1 (lt_of_lt_of_le hN hk)
  have hm := mul_le_mul_of_nonneg_left (hg j u hj hu hU) (Nat.cast_nonneg K : (0 : ℝ) ≤ K)
  linarith [hs j u hj hu hU]

theorem tp12c_affine_baseline (s g W : ℤ → ℝ → ℝ)
    (S : Finset ℤ) (U M d C rate : ℝ)
    (hd : 0 < d) (hC : 0 < C) (hr : 0 < rate)
    (hm : ∀ j, Measurable (s j) ∧ Measurable (g j) ∧ Measurable (W j))
    (hg : ∀ j u, 0 ≤ u → 0 < g j u)
    (hs : ∀ j u, j ∈ S → 0 ≤ u → u ≤ U → -M ≤ s j u - W j u)
    (hc : ∀ j u, j ∈ S → 0 ≤ u → u ≤ U → d ≤ g j u)
    (he : ∀ j u, 0 ≤ u → (j ∉ S ∨ U < u) →
      0 < s j u - W j u)
    (hext : ∀ j u, 0 < u → (j ∉ S ∨ U < u) →
      (s j u - W j u)⁻¹ ≤ C⁻¹ *
        (Real.sqrt (|(j : ℝ)| + u ^ 2) *
          Real.exp (-rate * Real.sqrt (|(j : ℝ)| + u ^ 2)))) :
    ∃ K0 : ℕ, (∀ j u, 0 ≤ u →
      0 < s j u + (K0 : ℝ) * g j u - W j u) ∧
      (∀ j, IntegrableOn (fun u => (s j u + (K0 : ℝ) * g j u - W j u)⁻¹) (Ioi 0)) ∧
      Summable (fun j => ∫ u : ℝ in Ioi 0,
        (s j u + (K0 : ℝ) * g j u - W j u)⁻¹) := by
  obtain ⟨K0, hK⟩ := tp12c_compact_normalization s g W S U M d hd hs hc
  have hp : ∀ j u, 0 ≤ u → 0 < s j u + (K0 : ℝ) * g j u - W j u := by
    intro j u hu
    by_cases hj : j ∈ S ∧ u ≤ U
    · linarith [hK K0 le_rfl j u hj.1 hu hj.2]
    · have hx : j ∉ S ∨ U < u := by
        by_cases h : j ∈ S
        · exact Or.inr (lt_of_not_ge (fun hh => hj ⟨h, hh⟩))
        · exact Or.inl h
      have hn : 0 ≤ (K0 : ℝ) * g j u := mul_nonneg (Nat.cast_nonneg _) (hg j u hu).le
      linarith [he j u hu hx]
  refine ⟨K0, hp, ?_⟩
  apply tp12c_reciprocal_compact_exterior
    (fun j u => s j u + (K0 : ℝ) * g j u - W j u) S U 1 C rate
    (by norm_num) hC hr
  · intro j
    exact ((hm j).1.add (measurable_const.mul (hm j).2.1)).sub (hm j).2.2
  · exact fun j u hu => hp j u hu.le
  · intro j u hj hu hU
    have h := hK K0 le_rfl j u hj hu.le hU
    simpa using (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) h)
  · intro j u hu hx
    have h := tp12c_affine_reciprocal_monotone (s j u) (g j u) (W j u)
      0 (K0 : ℝ) (hg j u hu.le).le (Nat.cast_nonneg _)
      (by simpa using he j u hu.le hx)
    exact (by simpa using h.2 : (s j u + (K0 : ℝ) * g j u - W j u)⁻¹ ≤
      (s j u - W j u)⁻¹).trans (hext j u hu hx)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open Filter

theorem tp12c_sufficient_abundance (s g W : ℤ → ℝ → ℝ)
    (S : Finset ℤ) (U M d C rate A : ℝ)
    (hd : 0 < d) (hC : 0 < C) (hr : 0 < rate)
    (hm : ∀ j, Measurable (s j) ∧ Measurable (g j) ∧ Measurable (W j))
    (hg : ∀ j u, 0 ≤ u → 0 < g j u)
    (hs : ∀ j u, j ∈ S → 0 ≤ u → u ≤ U → -M ≤ s j u - W j u)
    (hc : ∀ j u, j ∈ S → 0 ≤ u → u ≤ U → d ≤ g j u)
    (he : ∀ j u, 0 ≤ u → (j ∉ S ∨ U < u) → 0 < s j u - W j u)
    (hext : ∀ j u, 0 < u → (j ∉ S ∨ U < u) →
      (s j u - W j u)⁻¹ ≤ C⁻¹ *
        (Real.sqrt (|(j : ℝ)| + u ^ 2) *
          Real.exp (-rate * Real.sqrt (|(j : ℝ)| + u ^ 2)))) :
    ∃ N : ℕ, ∀ K : ℕ, N ≤ K →
      (∀ j u, 0 ≤ u → 0 < s j u + (K : ℝ) * g j u - W j u) ∧
      (∀ j, IntegrableOn (fun u => (s j u + (K : ℝ) * g j u - W j u)⁻¹) (Ioi 0)) ∧
      Summable (fun j => ∫ u : ℝ in Ioi 0, (s j u + (K : ℝ) * g j u - W j u)⁻¹) ∧
      (A / 8) * (∑' j : ℤ, ∫ u : ℝ in Ioi 0,
        (s j u + (K : ℝ) * g j u - W j u)⁻¹) ≤ 1 := by
  obtain ⟨K0, hp, hi, hsum⟩ := tp12c_affine_baseline s g W S U M d C rate
    hd hC hr hm hg hs hc he hext
  have hmeas (K : ℕ) (j : ℤ) : Measurable
      (fun u => (s j u + (K : ℝ) * g j u - W j u)⁻¹) :=
    (((hm j).1.add (measurable_const.mul (hm j).2.1)).sub (hm j).2.2).inv
  have hlim := tp12c_affine_global_decay s g W K0
    (fun n j => hmeas (K0+n) j) (fun j u hu => hg j u hu.le)
    (fun j u hu => hp j u hu.le) hi hsum
  obtain ⟨N, hN⟩ := tp12c_eventual_abundance _ A hlim
  refine ⟨K0+N, fun K hK => ?_⟩
  have hk : K0 ≤ K := by omega
  have hkr : (K0 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk
  have hpoint (j : ℤ) (u : ℝ) (hu : 0 ≤ u) :=
    tp12c_affine_reciprocal_monotone (s j u) (g j u) (W j u)
      K0 K (hg j u hu).le hkr (hp j u hu)
  have hpos : ∀ j u, 0 ≤ u → 0 < s j u + (K : ℝ) * g j u - W j u :=
    fun j u hu => (hpoint j u hu).1
  have hbound (j : ℤ) : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      0 ≤ (s j u + (K : ℝ) * g j u - W j u)⁻¹ ∧
      (s j u + (K : ℝ) * g j u - W j u)⁻¹ ≤
        (s j u + (K0 : ℝ) * g j u - W j u)⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact ⟨inv_nonneg.mpr (hpos j u hu.le).le, (hpoint j u hu.le).2⟩
  have hint (j : ℤ) : IntegrableOn
      (fun u => (s j u + (K : ℝ) * g j u - W j u)⁻¹) (Ioi 0) := by
    apply (hi j).mono' (hmeas K j).aestronglyMeasurable
    filter_upwards [hbound j] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg hu.1]
    exact hu.2
  refine ⟨hpos, hint, ?_, ?_⟩
  · exact Summable.of_nonneg_of_le
      (fun j => integral_nonneg_of_ae ((hbound j).mono fun u hu => hu.1))
      (fun j => integral_mono_ae (hint j) (hi j) ((hbound j).mono fun u hu => hu.2))
      hsum
  · have hn : N ≤ K-K0 := by omega
    have h := hN (K-K0) hn
    simpa only [Nat.add_sub_of_le hk] using h

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open scoped BigOperators
open Set

theorem tp12e_radiusWeight_continuous : Continuous tp12e_radiusWeight := by
  unfold tp12e_radiusWeight
  fun_prop

theorem tp12e_nonzeroFiller_continuous (j : ℤ) (hj : j ≠ 0) :
    Continuous (tp12e_nonzeroFiller j) := by
  have hjr : (j : ℝ) ≠ 0 := by exact_mod_cast hj
  have hpos : ∀ u : ℝ, 0 < 2 * abs (j : ℝ) + u^2 := by
    intro u
    nlinarith [abs_pos.mpr hjr, sq_nonneg u]
  unfold tp12e_nonzeroFiller
  apply continuous_const.mul
  apply continuous_finset_sum
  intro d hd
  unfold tp12e_radiusVectorDensity tp12e_radiusDelta
  apply Continuous.div
  · exact (tp12e_radiusWeight_continuous.comp
      (continuous_const.add (Real.continuous_arsinh.comp
        (continuous_id.div_const _)))).add
      (tp12e_radiusWeight_continuous.comp
        (continuous_const.sub (Real.continuous_arsinh.comp
          (continuous_id.div_const _))))
  · fun_prop
  · intro u
    exact ne_of_gt (Real.sqrt_pos.2 (hpos u))

theorem tp12e_nonzeroFiller_compact_min (j : ℤ) (hj : j ≠ 0)
    (U : ℝ) (hU : 0 ≤ U) :
    ∃ d : ℝ, 0 < d ∧ ∀ u ∈ Icc (0 : ℝ) U, d ≤ tp12e_nonzeroFiller j u := by
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (0 : ℝ) U).Nonempty from ⟨0, le_rfl, hU⟩)
    (tp12e_nonzeroFiller_continuous j hj).continuousOn
  exact ⟨tp12e_nonzeroFiller j x, tp12e_nonzeroFiller_pos j hj x, fun u hu => hmin hu⟩

theorem tp12e_scalarFiller_uniform_lower (u : ℝ) (hu : 0 ≤ u) :
    2 * Real.sqrt 2 ≤ tp12e_filler 0 u := by
  have h := tp12e_scalarOrdinary_nonneg u hu
  have he : tp12e_filler 0 u = tp12e_scalarOrdinary u + 2 * Real.sqrt 2 := by
    unfold tp12e_filler
    rw [if_pos (show (0 : ℤ) = 0 from rfl)]
    rfl
  rw [he]
  linarith

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open Set

theorem tp12e_filler_ray_compact_min (j : ℤ) (U : ℝ) (hU : 0 ≤ U) :
    ∃ d : ℝ, 0 < d ∧ ∀ u ∈ Icc (0 : ℝ) U, d ≤ tp12e_filler j u := by
  by_cases hj : j = 0
  · subst j
    exact ⟨2 * Real.sqrt 2, by positivity,
      fun u hu => tp12e_scalarFiller_uniform_lower u hu.1⟩
  · obtain ⟨d, hd, hmin⟩ := tp12e_nonzeroFiller_compact_min j hj U hU
    exact ⟨d, hd, fun u hu => by
      simpa only [tp12e_filler, if_neg hj] using hmin u hu⟩

theorem tp12e_filler_compact_min (S : Finset ℤ) (U : ℝ) (hU : 0 ≤ U) :
    ∃ d : ℝ, 0 < d ∧ ∀ j u, j ∈ S → 0 ≤ u → u ≤ U → d ≤ tp12e_filler j u := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨1, by norm_num, by simp⟩
  | @insert j S hj ih =>
    obtain ⟨d, hd, hmin⟩ := ih
    obtain ⟨e, he, hray⟩ := tp12e_filler_ray_compact_min j U hU
    refine ⟨min d e, lt_min hd he, ?_⟩
    intro k u hk hu hU'
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact (min_le_right d e).trans (hray u ⟨hu, hU'⟩)
    · exact (min_le_left d e).trans (hmin k u hk hu hU')

theorem tp12e_scalarOrdinary_threshold_bound (u : ℝ) (hu : 0 ≤ u) :
    0 ≤ tp12e_scalarOrdinary u ∧
      tp12e_scalarOrdinary u ≤
        (8 * ((Real.sqrt Real.pi)⁻¹ * Real.exp 1) *
          (∑' n : ℕ, 1 / ((n : ℝ) + 1)^2)) * u := by
  refine ⟨tp12e_scalarOrdinary_nonneg u hu, ?_⟩
  rcases eq_or_lt_of_le hu with h | h
  · subst u
    simp [tp12e_scalarOrdinary_zero]
  · exact tp12e_scalarOrdinary_linear_bound u h

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open scoped BigOperators

theorem tp12e_radiusWeight_upper (r : ℝ) :
    tp12e_radiusWeight r ≤ (Real.sqrt Real.pi)⁻¹ := by
  unfold tp12e_radiusWeight
  have h : Real.exp (-r^2) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg r])
  simpa using mul_le_mul_of_nonneg_left h
    (inv_nonneg.mpr (Real.sqrt_nonneg Real.pi))

theorem tp12e_radiusVectorDensity_upper (j : ℤ) (hj : j ≠ 0)
    (r d u : ℝ) :
    tp12e_radiusVectorDensity j r d u ≤ 2 * (Real.sqrt Real.pi)⁻¹ := by
  have hn : (1 : ℤ) ≤ |j| := by
    have hp : 0 < |j| := abs_pos.mpr hj
    omega
  have ha : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast hn
  have hden : 1 ≤ Real.sqrt (2 * abs (j : ℝ) + u^2) := by
    calc
      1 = Real.sqrt 1 := by norm_num
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u])
  unfold tp12e_radiusVectorDensity
  apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hden)).2
  calc
    _ ≤ 2 * (Real.sqrt Real.pi)⁻¹ := by
      linarith [tp12e_radiusWeight_upper (r+d), tp12e_radiusWeight_upper (r-d)]
    _ ≤ _ := by
      simpa using mul_le_mul_of_nonneg_left hden
        (show 0 ≤ 2 * (Real.sqrt Real.pi)⁻¹ by positivity)

theorem tp12e_nonzeroFiller_upper (j : ℤ) (hj : j ≠ 0) (u : ℝ) :
    tp12e_nonzeroFiller j u ≤
      4 * (Real.sqrt Real.pi)⁻¹ * (tp12e_radiusDivisors j).card := by
  unfold tp12e_nonzeroFiller
  calc
    _ ≤ 2 * ∑ d ∈ tp12e_radiusDivisors j, (2 * (Real.sqrt Real.pi)⁻¹) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum fun d hd => tp12e_radiusVectorDensity_upper j hj _ _ _
    _ = _ := by simp; ring

theorem tp12e_filler_measurable (j : ℤ) : Measurable (tp12e_filler j) := by
  by_cases hj : j = 0
  · subst j
    have hterm (n : ℕ) : Measurable (fun u : ℝ =>
        tp12e_radiusWeight (Real.log (Real.sqrt 2 * u / ((n : ℝ) + 1)))) :=
      tp12e_radiusWeight_continuous.measurable.comp
        (Real.measurable_log.comp ((measurable_const.mul measurable_id).div_const _))
    have hs : Measurable (fun u : ℝ => ∑' n : ℕ,
        tp12e_radiusWeight (Real.log (Real.sqrt 2 * u / ((n : ℝ) + 1)))) :=
      by
        let F : ℕ → ℝ → ℝ := fun N u => if u = 0 then 0 else
          ∑ n ∈ Finset.range N, tp12e_radiusWeight
            (Real.log (Real.sqrt 2 * u / ((n : ℝ) + 1)))
        apply measurable_of_tendsto_metrizable (f := F)
        · intro N
          exact Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const
            (Finset.measurable_sum _ (fun n _ => hterm n))
        · apply tendsto_pi_nhds.2
          intro u
          by_cases hu : u = 0
          · subst u
            have hn : ¬ Summable (fun _ : ℕ => tp12e_radiusWeight 0) := by
              intro h
              have ht := h.tendsto_atTop_zero
              exact (ne_of_gt (tp12e_radiusWeight_pos 0)) (tendsto_nhds_unique tendsto_const_nhds ht)
            simpa [F, tsum_eq_zero_of_not_summable hn] using
              (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds 0))
          · have hsum : Summable (fun n : ℕ =>
                tp12e_radiusWeight (Real.log (Real.sqrt 2 * u / ((n : ℝ) + 1)))) := by
              apply (tp12e_scalarSeries_summable |u| (abs_pos.mpr hu)).congr
              intro n
              congr 1
              rw [← Real.log_abs (Real.sqrt 2 * u / ((n : ℝ) + 1)), abs_div, abs_mul,
                abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (by positivity : 0 < (n : ℝ) + 1)]
            simpa [F, hu] using hsum.hasSum.tendsto_sum_nat
    have ho : Measurable tp12e_scalarOrdinary :=
      (measurable_const.div measurable_id).mul hs
    have he : tp12e_filler 0 = fun u => tp12e_scalarOrdinary u + 2 * Real.sqrt 2 := by
      funext u
      unfold tp12e_filler
      rw [if_pos (show (0 : ℤ) = 0 from rfl)]
      rfl
    rw [he]
    exact ho.add measurable_const
  · have he : tp12e_filler j = tp12e_nonzeroFiller j := by
      funext u
      unfold tp12e_filler
      rw [if_neg hj]
    rw [he]
    exact (tp12e_nonzeroFiller_continuous j hj).measurable

end
end WP14.Terminal
