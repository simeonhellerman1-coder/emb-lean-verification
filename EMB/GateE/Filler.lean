import Mathlib
import EMB.GateDE

/-! Gate E: filler construction, from R38b. -/

open MeasureTheory Set
open scoped ENNReal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open scoped BigOperators

theorem tp12e_divisor_card_bound (j : ℤ) :
    ((tp12e_radiusDivisors j).card : ℝ) ≤ |(j : ℝ)| := by
  have h : (tp12e_radiusDivisors j).card ≤ j.natAbs := by
    unfold tp12e_radiusDivisors
    calc
      _ ≤ (Finset.Icc 1 j.natAbs).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      _ = j.natAbs := by simp
  have hc : ((tp12e_radiusDivisors j).card : ℝ) ≤ (j.natAbs : ℝ) := by exact_mod_cast h
  simpa only [Int.cast_natAbs, Int.cast_abs] using hc

theorem tp12e_filler_polynomial_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ j : ℤ, ∀ u : ℝ, 0 ≤ u →
      tp12e_filler j u ≤ D * (1 + |(j : ℝ)| + u^2) := by
  let L := 8 * ((Real.sqrt Real.pi)⁻¹ * Real.exp 1) *
          (∑' n : ℕ, 1 / ((n : ℝ) + 1)^2)
  let D := |L| + 2 * Real.sqrt 2 + 4 * (Real.sqrt Real.pi)⁻¹ + 1
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro j u hu
  by_cases hj : j = 0
  · subst j
    have h := (tp12e_scalarOrdinary_threshold_bound u hu).2
    change tp12e_scalarOrdinary u ≤ L * u at h
    have he : tp12e_filler 0 u = tp12e_scalarOrdinary u + 2 * Real.sqrt 2 := by
      unfold tp12e_filler
      rw [if_pos (show (0 : ℤ) = 0 from rfl)]
      rfl
    rw [he]
    have h1 : u ≤ 1 + u^2 := by nlinarith [sq_nonneg (u - 1)]
    have h2 : L * u ≤ |L| * (1 + u^2) :=
      (mul_le_mul_of_nonneg_right (le_abs_self L) hu).trans
        (mul_le_mul_of_nonneg_left h1 (abs_nonneg L))
    have h3 : |L| + 2 * Real.sqrt 2 ≤ D := by
      dsimp [D]
      linarith [show 0 ≤ 4 * (Real.sqrt Real.pi)⁻¹ by positivity]
    have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 1 + u^2 by positivity)
    have h5 : 0 ≤ 2 * Real.sqrt 2 * u^2 := by positivity
    simp only [Int.cast_zero, abs_zero, add_zero]
    nlinarith
  · have h := tp12e_nonzeroFiller_upper j hj u
    have hc := mul_le_mul_of_nonneg_left (tp12e_divisor_card_bound j)
      (show 0 ≤ 4 * (Real.sqrt Real.pi)⁻¹ by positivity)
    have hD' : 4 * (Real.sqrt Real.pi)⁻¹ ≤ D := by
      dsimp [D]
      linarith [abs_nonneg L, Real.sqrt_nonneg 2]
    have hE : |(j : ℝ)| ≤ 1 + |(j : ℝ)| + u^2 := by nlinarith [sq_nonneg u]
    rw [tp12e_filler, if_neg hj]
    exact h.trans (hc.trans ((mul_le_mul_of_nonneg_right hD' (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hE hD.le)))

theorem tp12e_filler_thermal_bound (b : ℝ) (hb : 0 < b) :
    ∃ M : ℝ, 0 < M ∧ ∀ j : ℤ, ∀ u : ℝ, 0 ≤ u →
      tp12e_filler j u * Real.exp (-b * (|(j : ℝ)| + u^2)) ≤
        M * Real.exp (-(b / 2) * Real.sqrt |(j : ℝ)|) *
          Real.exp (-(b / 2) * u) := by
  obtain ⟨D, hD, hbound⟩ := tp12e_filler_polynomial_bound
  let M := D * (1 + 2 / b) * Real.exp (b / 2)
  refine ⟨M, by dsimp [M]; positivity, ?_⟩
  intro j u hu
  let E := |(j : ℝ)| + u^2
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hex := Real.add_one_le_exp (b / 2 * E)
  have hpoly : 1 + E ≤ (1 + 2 / b) * Real.exp (b / 2 * E) := by
    have hcoef : 0 ≤ 1 + 2 / b := by positivity
    have h := mul_le_mul_of_nonneg_left hex hcoef
    have heq : (1 + 2 / b) * (b / 2 * E + 1) =
        1 + E + 2 / b + b / 2 * E := by field_simp [ne_of_gt hb] <;> ring
    rw [heq] at h
    linarith [show 0 ≤ 2 / b by positivity, mul_nonneg (show 0 ≤ b / 2 by positivity) hE]
  have hs := Real.sq_sqrt (abs_nonneg (j : ℝ))
  have hr : Real.sqrt |(j : ℝ)| + u ≤ E + 1 := by
    dsimp [E]
    nlinarith [sq_nonneg (Real.sqrt |(j : ℝ)| - 1 / 2), sq_nonneg (u - 1 / 2)]
  have hExp : Real.exp (-(b / 2) * E) ≤
      Real.exp (b / 2) * Real.exp (-(b / 2) * Real.sqrt |(j : ℝ)|) *
        Real.exp (-(b / 2) * u) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (show 0 ≤ b / 2 by positivity) (sub_nonneg.mpr hr)]
  calc
    _ ≤ (D * (1 + E)) * Real.exp (-b * E) :=
      mul_le_mul_of_nonneg_right (show tp12e_filler j u ≤ D * (1 + E) by
        dsimp [E]
        simpa only [add_assoc] using hbound j u hu) (Real.exp_pos _).le
    _ ≤ (D * ((1 + 2 / b) * Real.exp (b / 2 * E))) * Real.exp (-b * E) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hD.le) (Real.exp_pos _).le
    _ = D * (1 + 2 / b) * Real.exp (-(b / 2) * E) := by
      rw [show -(b / 2) * E = b / 2 * E + -b * E by ring, Real.exp_add]
      ring
    _ ≤ _ := by
      dsimp [M]
      calc
        _ ≤ D * (1 + 2 / b) * (Real.exp (b / 2) *
          Real.exp (-(b / 2) * Real.sqrt |(j : ℝ)|) *
          Real.exp (-(b / 2) * u)) :=
          mul_le_mul_of_nonneg_left hExp (by positivity)
        _ = _ := by ring

theorem tp12e_filler_thermal_row (b : ℝ) (hb : 0 < b) (j : ℤ) :
    IntegrableOn (fun u => tp12e_filler j u *
      Real.exp (-b * (|(j : ℝ)| + u^2))) (Ioi 0) volume := by
  obtain ⟨M, hM, hbound⟩ := tp12e_filler_thermal_bound b hb
  have h := (tp12c_radial_exp_integrable (b / 2) (by positivity)).const_mul
    (M * Real.exp (-(b / 2) * Real.sqrt |(j : ℝ)|))
  have hm : Measurable (fun u => tp12e_filler j u *
      Real.exp (-b * (|(j : ℝ)| + u^2))) := by
    have hf := tp12e_filler_measurable j
    fun_prop
  apply h.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (tp12e_filler_pos j u hu.le).le (Real.exp_pos _).le)]
  exact hbound j u hu.le

theorem tp12e_filler_thermal_summable (b : ℝ) (hb : 0 < b) :
    Summable (fun j : ℤ => ∫ u in Ioi (0 : ℝ), tp12e_filler j u *
      Real.exp (-b * (|(j : ℝ)| + u^2)) ∂volume) := by
  obtain ⟨M, hM, hbound⟩ := tp12e_filler_thermal_bound b hb
  let a := b / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hs := (tp12c_radial_spin_summable a ha).mul_left (M * a)
  refine Summable.of_nonneg_of_le ?_ ?_ hs
  · intro j
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    exact mul_nonneg (tp12e_filler_pos j u hu.le).le (Real.exp_pos _).le
  · intro j
    have hi := (tp12c_radial_exp_integrable a ha).const_mul
      (M * Real.exp (-a * Real.sqrt |(j : ℝ)|))
    calc
      _ ≤ ∫ u in Ioi (0 : ℝ), (M * Real.exp (-a * Real.sqrt |(j : ℝ)|)) *
          Real.exp (-a * u) ∂volume := by
        apply integral_mono_ae (tp12e_filler_thermal_row b hb j) hi
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
        exact hbound j u hu.le
      _ = M * Real.exp (-a * Real.sqrt |(j : ℝ)|) * (1 / a) := by
        rw [integral_const_mul, tp12c_radial_exp_integral a ha]
      _ ≤ _ := by
        have h : 1 / a ≤ a * (Real.sqrt |(j : ℝ)| / a + 1 / a^2) := by
          have he : a * (Real.sqrt |(j : ℝ)| / a + 1 / a^2) =
              Real.sqrt |(j : ℝ)| + 1 / a := by field_simp [ne_of_gt ha] <;> ring
          rw [he]
          linarith [Real.sqrt_nonneg |(j : ℝ)|]
        calc
          _ ≤ (M * Real.exp (-a * Real.sqrt |(j : ℝ)|)) *
              (a * (Real.sqrt |(j : ℝ)| / a + 1 / a^2)) :=
            mul_le_mul_of_nonneg_left h (by positivity)
          _ = _ := by ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

-- Radius-lattice energy and the two inverse branches in the nonzero-spin ray.
def tp12e_latticeEnergy (m n : ℤ) (r : ℝ) : ℝ :=
  ((m : ℝ)^2 * Real.exp (2*r) + (n : ℝ)^2 * Real.exp (-2*r)) / 2

theorem tp12e_latticeEnergy_gap (m n : ℤ) (r : ℝ) :
    tp12e_latticeEnergy m n r - |((m*n : ℤ) : ℝ)| =
      (|(m : ℝ)| * Real.exp r - |(n : ℝ)| * Real.exp (-r))^2 / 2 := by
  have he : Real.exp r * Real.exp (-r) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hp : Real.exp (2*r) = Real.exp r * Real.exp r := by
    rw [show 2*r = r+r by ring, Real.exp_add]
  have hn : Real.exp (-2*r) = Real.exp (-r) * Real.exp (-r) := by
    rw [show -2*r = -r + -r by ring, Real.exp_add]
  unfold tp12e_latticeEnergy
  rw [Int.cast_mul, abs_mul, hp, hn]
  have hm : |(m : ℝ)|^2 = (m : ℝ)^2 := sq_abs _
  have hnn : |(n : ℝ)|^2 = (n : ℝ)^2 := sq_abs _
  calc
    _ = (|(m : ℝ)|^2 * (Real.exp r)^2 +
      |(n : ℝ)|^2 * (Real.exp (-r))^2) / 2 -
        |(m : ℝ)| * |(n : ℝ)| := by rw [hm, hnn]; ring
    _ = _ := by
      have hh := congrArg (fun x : ℝ => |(m : ℝ)| * |(n : ℝ)| * x) he
      dsimp at hh
      nlinarith only [hh]

theorem tp12e_latticeEnergy_threshold (m n : ℤ) (r : ℝ) :
    |((m*n : ℤ) : ℝ)| ≤ tp12e_latticeEnergy m n r := by
  have h := tp12e_latticeEnergy_gap m n r
  linarith [sq_nonneg (|(m : ℝ)| * Real.exp r - |(n : ℝ)| * Real.exp (-r))]

-- The positive root gives the exact inverse of the difference coordinate.
theorem tp12e_radius_inverse_root (a u : ℝ) (ha : 0 < a) :
    let v := Real.sqrt (2*a + u^2)
    let p := (v+u)/Real.sqrt 2
    let q := (v-u)/Real.sqrt 2
    0 < p ∧ 0 < q ∧ p*q = a ∧
      (p-q)/Real.sqrt 2 = u ∧ (p^2+q^2)/2 = a+u^2 := by
  dsimp
  let v := Real.sqrt (2*a + u^2)
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hv2 : v^2 = 2*a+u^2 := Real.sq_sqrt (by positivity)
  have hplus : 0 < v+u := by nlinarith
  have hminus : 0 < v-u := by nlinarith
  have hs : 0 < Real.sqrt (2 : ℝ) := by positivity
  have hs2 : (Real.sqrt (2 : ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  change 0 < (v+u)/Real.sqrt 2 ∧ 0 < (v-u)/Real.sqrt 2 ∧ _
  refine ⟨div_pos hplus hs, div_pos hminus hs, ?_, ?_, ?_⟩
  · field_simp [ne_of_gt hs]
    nlinarith
  · field_simp [ne_of_gt hs] <;> nlinarith
  · field_simp [ne_of_gt hs]
    nlinarith

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

-- Signed radial coordinate and its exact energy relation.
def tp12e_latticeRadial (m n : ℤ) (r : ℝ) : ℝ :=
  (|(m : ℝ)| * Real.exp r - |(n : ℝ)| * Real.exp (-r)) / Real.sqrt 2

theorem tp12e_latticeRadial_energy (m n : ℤ) (r : ℝ) :
    tp12e_latticeEnergy m n r =
      |((m*n : ℤ) : ℝ)| + (tp12e_latticeRadial m n r)^2 := by
  have hs : (Real.sqrt (2 : ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt (2 : ℝ) ≠ 0 := by positivity
  have h := tp12e_latticeEnergy_gap m n r
  unfold tp12e_latticeRadial
  rw [div_pow, hs]
  linarith

theorem tp12e_latticeRadial_deriv (m n : ℤ) (r : ℝ) :
    HasDerivAt (tp12e_latticeRadial m n)
      ((|(m : ℝ)| * Real.exp r + |(n : ℝ)| * Real.exp (-r)) / Real.sqrt 2) r := by
  unfold tp12e_latticeRadial
  have h1 := (Real.hasDerivAt_exp r).const_mul |(m : ℝ)|
  have h2 := ((Real.hasDerivAt_exp (-r)).comp r (hasDerivAt_id r).neg).const_mul |(n : ℝ)|
  convert (h1.sub h2).div_const (Real.sqrt 2) using 1 <;> ring

theorem tp12e_latticeRadial_jacobian (m n : ℤ) (r : ℝ) :
    (|(m : ℝ)| * Real.exp r + |(n : ℝ)| * Real.exp (-r)) / Real.sqrt 2 =
      Real.sqrt (2 * |((m*n : ℤ) : ℝ)| + (tp12e_latticeRadial m n r)^2) := by
  have he : Real.exp r * Real.exp (-r) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  let p := |(m : ℝ)| * Real.exp r
  let q := |(n : ℝ)| * Real.exp (-r)
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p*q = |((m*n : ℤ) : ℝ)| := by
    rw [Int.cast_mul, abs_mul]
    dsimp [p,q]
    calc
      _ = |(m : ℝ)| * |(n : ℝ)| * (Real.exp r * Real.exp (-r)) := by ring
      _ = _ := by rw [he, mul_one]
  have hs : (Real.sqrt (2 : ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  change (p+q)/Real.sqrt 2 = Real.sqrt (2 * |((m*n : ℤ) : ℝ)| + ((p-q)/Real.sqrt 2)^2)
  rw [← hpq]
  have hsq : 2*(p*q) + ((p-q)/Real.sqrt 2)^2 = ((p+q)/Real.sqrt 2)^2 := by
    rw [div_pow, div_pow, hs]
    ring
  rw [hsq, Real.sqrt_sq (by positivity)]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

def tp12e_latticeRadiusInverse (m n : ℤ) (u : ℝ) : ℝ :=
  Real.log (((Real.sqrt (2 * |((m*n : ℤ) : ℝ)| + u^2) + u) /
    Real.sqrt 2) / |(m : ℝ)|)

theorem tp12e_latticeRadial_rightInverse (m n : ℤ)
    (hm : m ≠ 0) (hn : n ≠ 0) :
    Function.RightInverse (tp12e_latticeRadiusInverse m n)
      (tp12e_latticeRadial m n) := by
  intro u
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hmpos : 0 < |(m : ℝ)| := abs_pos.mpr hm0
  have hnpos : 0 < |(n : ℝ)| := abs_pos.mpr hn0
  let a := |((m*n : ℤ) : ℝ)|
  have haeq : a = |(m : ℝ)| * |(n : ℝ)| := by
    dsimp [a]
    rw [Int.cast_mul, abs_mul]
  have ha : 0 < a := by rw [haeq]; exact mul_pos hmpos hnpos
  let p := (Real.sqrt (2*a+u^2)+u)/Real.sqrt 2
  let q := (Real.sqrt (2*a+u^2)-u)/Real.sqrt 2
  have hroot := tp12e_radius_inverse_root a u ha
  change 0 < p ∧ 0 < q ∧ p*q = a ∧
    (p-q)/Real.sqrt 2 = u ∧ (p^2+q^2)/2 = a+u^2 at hroot
  obtain ⟨hp,hq,hpq,hu,_⟩ := hroot
  have hex : Real.exp (Real.log (p / |(m : ℝ)|)) = p / |(m : ℝ)| :=
    Real.exp_log (div_pos hp hmpos)
  have hfirst : |(m : ℝ)| * Real.exp (Real.log (p / |(m : ℝ)|)) = p := by
    rw [hex]
    field_simp [ne_of_gt hmpos] <;> ring
  have hsecond : |(n : ℝ)| * Real.exp (-Real.log (p / |(m : ℝ)|)) = q := by
    rw [Real.exp_neg, hex]
    field_simp [ne_of_gt hmpos, ne_of_gt hp] <;> nlinarith [hpq, haeq]
  change (|(m : ℝ)| * Real.exp (Real.log (p / |(m : ℝ)|)) -
    |(n : ℝ)| * Real.exp (-Real.log (p / |(m : ℝ)|))) / Real.sqrt 2 = u
  rw [hfirst, hsecond]
  exact hu

theorem tp12e_latticeRadial_strictMono (m n : ℤ)
    (hm : m ≠ 0) (hn : n ≠ 0) :
    StrictMono (tp12e_latticeRadial m n) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  intro x y hxy
  have h1 := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hxy) (abs_pos.mpr hm0)
  have h2 := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg hxy)) (abs_pos.mpr hn0)
  unfold tp12e_latticeRadial
  exact div_lt_div_of_pos_right (sub_lt_sub h1 h2) (by positivity)

theorem tp12e_latticeRadial_leftInverse (m n : ℤ)
    (hm : m ≠ 0) (hn : n ≠ 0) :
    Function.LeftInverse (tp12e_latticeRadiusInverse m n)
      (tp12e_latticeRadial m n) := by
  intro r
  apply (tp12e_latticeRadial_strictMono m n hm hn).injective
  exact tp12e_latticeRadial_rightInverse m n hm hn (tp12e_latticeRadial m n r)

theorem tp12e_latticeRadial_bijective (m n : ℤ)
    (hm : m ≠ 0) (hn : n ≠ 0) :
    Function.Bijective (tp12e_latticeRadial m n) :=
  ⟨(tp12e_latticeRadial_strictMono m n hm hn).injective,
    (tp12e_latticeRadial_rightInverse m n hm hn).surjective⟩

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

-- Exact global change of variables, using the certified radial bijection.
theorem tp12e_latticeRadial_integral (m n : ℤ)
    (hm : m ≠ 0) (hn : n ≠ 0) (g : ℝ → ℝ) :
    (∫ u : ℝ, g u) =
      ∫ r : ℝ, Real.sqrt (2 * |((m*n : ℤ) : ℝ)| +
        (tp12e_latticeRadial m n r)^2) * g (tp12e_latticeRadial m n r) := by
  have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Set.univ) (f := tp12e_latticeRadial m n)
    (f' := fun r => (|(m : ℝ)| * Real.exp r +
      |(n : ℝ)| * Real.exp (-r)) / Real.sqrt 2)
    MeasurableSet.univ
    (fun r _ => (tp12e_latticeRadial_deriv m n r).hasDerivWithinAt)
    (tp12e_latticeRadial_bijective m n hm hn).1.injOn g
  rw [Set.image_univ, (tp12e_latticeRadial_bijective m n hm hn).2.range_eq] at h
  simp only [Measure.restrict_univ, smul_eq_mul] at h
  rw [h]
  apply integral_congr_ae
  filter_upwards [] with r
  rw [tp12e_latticeRadial_jacobian, abs_of_nonneg (Real.sqrt_nonneg _)]

-- Push forward the radius weight, with an arbitrary spectral test function.
theorem tp12e_latticeRadius_pushforward (m n : ℤ)
    (hm : m ≠ 0) (hn : n ≠ 0) (g : ℝ → ℝ) :
    (∫ r : ℝ, tp12e_radiusWeight r * g (tp12e_latticeEnergy m n r)) =
      ∫ u : ℝ, (tp12e_radiusWeight (tp12e_latticeRadiusInverse m n u) /
        Real.sqrt (2 * |((m*n : ℤ) : ℝ)| + u^2)) *
        g (|((m*n : ℤ) : ℝ)| + u^2) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have ha : 0 < |((m*n : ℤ) : ℝ)| := by
    rw [Int.cast_mul, abs_mul]
    exact mul_pos (abs_pos.mpr hm0) (abs_pos.mpr hn0)
  rw [tp12e_latticeRadial_integral m n hm hn
    (fun u => (tp12e_radiusWeight (tp12e_latticeRadiusInverse m n u) /
      Real.sqrt (2 * |((m*n : ℤ) : ℝ)| + u^2)) *
      g (|((m*n : ℤ) : ℝ)| + u^2))]
  apply integral_congr_ae
  filter_upwards [] with r
  rw [tp12e_latticeRadial_leftInverse m n hm hn r, tp12e_latticeRadial_energy]
  have hp : 0 < Real.sqrt (2 * |((m*n : ℤ) : ℝ)| +
      (tp12e_latticeRadial m n r)^2) := by
    apply Real.sqrt_pos.2
    nlinarith [sq_nonneg (tp12e_latticeRadial m n r)]
  field_simp [ne_of_gt hp] <;> ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

-- The logarithmic inverse agrees with the physical center and arsinh shift.
theorem tp12e_latticeRadiusInverse_center (m n : ℤ)
    (hm : m ≠ 0) (hn : n ≠ 0) (u : ℝ) :
    tp12e_latticeRadiusInverse m n u =
      Real.log (Real.sqrt |((m*n : ℤ) : ℝ)| / |(m : ℝ)|) +
        tp12e_radiusDelta (m*n) u := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hmpos := abs_pos.mpr hm0
  let a := |((m*n : ℤ) : ℝ)|
  have ha : 0 < a := by
    dsimp [a]
    rw [Int.cast_mul, abs_mul]
    exact mul_pos hmpos (abs_pos.mpr hn0)
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have ht : 0 < Real.sqrt (2*a) := Real.sqrt_pos.2 (by positivity)
  have htwo : 0 < Real.sqrt (2 : ℝ) := by positivity
  have hmul : Real.sqrt (2*a) = Real.sqrt 2 * Real.sqrt a := by
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
  have hrad : Real.sqrt (2*a + u^2) =
      Real.sqrt (2*a) * Real.sqrt (1 + (u / Real.sqrt (2*a))^2) := by
    rw [← Real.sqrt_mul (show 0 ≤ 2*a by positivity)]
    congr 1
    have ht2 : (Real.sqrt (2*a))^2 = 2*a := Real.sq_sqrt (by positivity)
    rw [div_pow, ht2]
    field_simp [ne_of_gt ha] <;> ring
  have hroot := tp12e_radius_inverse_root a u ha
  have hp : 0 < (Real.sqrt (2*a+u^2)+u)/Real.sqrt 2 := hroot.1
  change Real.log (((Real.sqrt (2*a+u^2)+u)/Real.sqrt 2)/|(m : ℝ)|) =
    Real.log (Real.sqrt a / |(m : ℝ)|) +
      Real.arsinh (u / Real.sqrt (2*a))
  apply Real.exp_injective
  rw [Real.exp_log (div_pos hp hmpos), Real.exp_add,
    Real.exp_log (div_pos hs hmpos), Real.exp_arsinh, hrad]
  rw [hmul]
  field_simp [ne_of_gt hmpos, ne_of_gt hs, ne_of_gt htwo] <;> ring

theorem tp12e_radiusDelta_neg (j : ℤ) (u : ℝ) :
    tp12e_radiusDelta j (-u) = -tp12e_radiusDelta j u := by
  unfold tp12e_radiusDelta
  rw [neg_div, Real.arsinh_neg]

theorem tp12e_latticeRadiusInverse_branches (m n : ℤ)
    (hm : m ≠ 0) (hn : n ≠ 0) (u : ℝ) :
    tp12e_latticeRadiusInverse m n u =
      tp12e_radiusCenter (m*n) m.natAbs + tp12e_radiusDelta (m*n) u ∧
    tp12e_latticeRadiusInverse m n (-u) =
      tp12e_radiusCenter (m*n) m.natAbs - tp12e_radiusDelta (m*n) u := by
  have hc : (m.natAbs : ℝ) = |(m : ℝ)| := by
    rw [Int.cast_natAbs, Int.cast_abs]
  unfold tp12e_radiusCenter
  rw [hc, tp12e_latticeRadiusInverse_center m n hm hn u,
    tp12e_latticeRadiusInverse_center m n hm hn (-u),
    tp12e_radiusDelta_neg, sub_eq_add_neg]
  exact ⟨rfl, rfl⟩

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

theorem tp12e_fold_integral (g : ℝ → ℝ) (hg : Integrable g)
    (hn : Integrable (fun x => g (-x))) :
    (∫ x : ℝ, g x) = ∫ x in Ioi (0 : ℝ), (g x + g (-x)) := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (Homeomorph.neg ℝ).measurableEmbedding
    ((Ioi (0 : ℝ)).indicator (fun x => g (-x)))
  have he : (∫ x in Iio (0 : ℝ), g x) =
      ∫ x in Ioi (0 : ℝ), g (-x) := by
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi, ← h]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x < 0
    · rw [Set.indicator_of_mem (show x ∈ Iio (0 : ℝ) from hx),
        Set.indicator_of_mem (show -x ∈ Ioi (0 : ℝ) from neg_pos.mpr hx)]
      simp
    · rw [Set.indicator_of_not_mem (show x ∉ Iio (0 : ℝ) from hx),
        Set.indicator_of_not_mem (show -x ∉ Ioi (0 : ℝ) from by
          change ¬ 0 < -x
          linarith)]
  have hc := integral_add_compl (s := Iio (0 : ℝ)) measurableSet_Iio hg
  rw [compl_Iio, integral_Ici_eq_integral_Ioi, he] at hc
  rw [integral_add hg.integrableOn hn.integrableOn, ← hc]
  ring

theorem tp12e_latticeRadius_folded (m n : ℤ)
    (hm : m ≠ 0) (hn : n ≠ 0) (g : ℝ → ℝ)
    (hi : Integrable (fun u : ℝ =>
      (tp12e_radiusWeight (tp12e_latticeRadiusInverse m n u) /
        Real.sqrt (2 * |((m*n : ℤ) : ℝ)| + u^2)) *
        g (|((m*n : ℤ) : ℝ)| + u^2)))
    (hir : Integrable (fun u : ℝ =>
      (tp12e_radiusWeight (tp12e_latticeRadiusInverse m n (-u)) /
        Real.sqrt (2 * |((m*n : ℤ) : ℝ)| + (-u)^2)) *
        g (|((m*n : ℤ) : ℝ)| + (-u)^2))) :
    (∫ r : ℝ, tp12e_radiusWeight r * g (tp12e_latticeEnergy m n r)) =
      ∫ u in Ioi (0 : ℝ),
        tp12e_radiusVectorDensity (m*n) (tp12e_radiusCenter (m*n) m.natAbs)
          (tp12e_radiusDelta (m*n) u) u * g (|((m*n : ℤ) : ℝ)| + u^2) := by
  rw [tp12e_latticeRadius_pushforward m n hm hn g,
    tp12e_fold_integral _ hi hir]
  apply integral_congr_ae
  filter_upwards [] with u
  obtain ⟨hp, hq⟩ := tp12e_latticeRadiusInverse_branches m n hm hn u
  rw [hp, hq, neg_sq]
  unfold tp12e_radiusVectorDensity
  rw [add_div, add_mul]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

theorem tp12e_radius_thermal_integrable (j : ℤ) (hj : j ≠ 0)
    (b : ℝ) (hb : 0 < b) (R : ℝ → ℝ) (hR : Measurable R) :
    Integrable (fun u : ℝ =>
      (tp12e_radiusWeight (R u) / Real.sqrt (2 * |(j : ℝ)| + u^2)) *
        Real.exp (-b * (|(j : ℝ)| + u^2))) := by
  have hn : (1 : ℤ) ≤ |j| := by
    have hp : 0 < |j| := abs_pos.mpr hj
    omega
  have ha : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast hn
  have hm : Measurable (fun u : ℝ =>
      (tp12e_radiusWeight (R u) / Real.sqrt (2 * |(j : ℝ)| + u^2)) *
        Real.exp (-b * (|(j : ℝ)| + u^2))) := by
    have hw := tp12e_radiusWeight_continuous.measurable.comp hR
    fun_prop
  apply ((integrable_exp_neg_mul_sq hb).const_mul
    ((Real.sqrt Real.pi)⁻¹)).mono' hm.aestronglyMeasurable
  filter_upwards [] with u
  have hd : 1 ≤ Real.sqrt (2 * |(j : ℝ)| + u^2) := by
    calc
      1 = Real.sqrt 1 := by norm_num
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u])
  have hp := (tp12e_radiusWeight_pos (R u)).le
  have hq : tp12e_radiusWeight (R u) / Real.sqrt (2 * |(j : ℝ)| + u^2)
      ≤ (Real.sqrt Real.pi)⁻¹ := by
    apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hd)).2
    calc
      _ ≤ (Real.sqrt Real.pi)⁻¹ := tp12e_radiusWeight_upper _
      _ ≤ _ := by
        simpa using mul_le_mul_of_nonneg_left hd
          (show 0 ≤ (Real.sqrt Real.pi)⁻¹ by positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
    (div_nonneg hp (Real.sqrt_nonneg _)) (Real.exp_pos _).le)]
  exact mul_le_mul hq (Real.exp_le_exp.mpr (by nlinarith [abs_nonneg (j : ℝ)]))
    (Real.exp_pos _).le (by positivity)

theorem tp12e_latticeRadius_thermal_folded (m n : ℤ)
    (hm : m ≠ 0) (hn : n ≠ 0) (b : ℝ) (hb : 0 < b) :
    (∫ r : ℝ, tp12e_radiusWeight r * Real.exp (-b * tp12e_latticeEnergy m n r)) =
      ∫ u in Ioi (0 : ℝ),
        tp12e_radiusVectorDensity (m*n) (tp12e_radiusCenter (m*n) m.natAbs)
          (tp12e_radiusDelta (m*n) u) u *
          Real.exp (-b * (|((m*n : ℤ) : ℝ)| + u^2)) := by
  have hR : Measurable (tp12e_latticeRadiusInverse m n) := by
    unfold tp12e_latticeRadiusInverse
    fun_prop
  apply tp12e_latticeRadius_folded m n hm hn (fun E => Real.exp (-b * E))
  · exact tp12e_radius_thermal_integrable (m*n) (mul_ne_zero hm hn) b hb _ hR
  · simp only [neg_sq]
    exact tp12e_radius_thermal_integrable (m*n) (mul_ne_zero hm hn) b hb _
      (hR.comp measurable_id.neg)

theorem tp12e_latticeRadius_sign_pair (m n : ℤ) (r : ℝ) :
    tp12e_latticeEnergy (-m) (-n) r = tp12e_latticeEnergy m n r := by
  unfold tp12e_latticeEnergy
  simp only [Int.cast_neg, neg_sq]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

theorem tp12e_divisor_of_lattice (m n : ℤ) (hm : m ≠ 0) (hn : n ≠ 0) :
    m.natAbs ∈ tp12e_radiusDivisors (m*n) := by
  have hp : 0 < m.natAbs := Int.natAbs_pos.mpr hm
  have hq : 0 < n.natAbs := Int.natAbs_pos.mpr hn
  unfold tp12e_radiusDivisors
  rw [Finset.mem_filter, Finset.mem_Icc, Int.natAbs_mul]
  exact ⟨⟨by omega, by nlinarith⟩, dvd_mul_right _ _⟩

theorem tp12e_positive_divisor_lattice (j : ℤ) (d : ℕ)
    (hd : d ∈ tp12e_radiusDivisors j) :
    0 < (d : ℤ) ∧ (d : ℤ) * (j / (d : ℤ)) = j := by
  unfold tp12e_radiusDivisors at hd
  rw [Finset.mem_filter, Finset.mem_Icc] at hd
  have hp : 0 < (d : ℤ) := by exact_mod_cast (show 0 < d by omega)
  have hab : (d : ℤ) ∣ (j.natAbs : ℤ) := by exact_mod_cast hd.2
  have hj : (d : ℤ) ∣ j := by
    apply Int.natAbs_dvd_natAbs.mp
    simpa using hd.2
  exact ⟨hp, by rw [mul_comm, Int.ediv_mul_cancel hj]⟩

theorem tp12e_lattice_divisor_thermal_sum (j : ℤ) (hj : j ≠ 0)
    (b : ℝ) (hb : 0 < b) :
    (2 * ∑ d ∈ tp12e_radiusDivisors j,
      ∫ r : ℝ, tp12e_radiusWeight r *
        Real.exp (-b * tp12e_latticeEnergy (d : ℤ) (j / (d : ℤ)) r)) =
      2 * ∑ d ∈ tp12e_radiusDivisors j,
        ∫ u in Ioi (0 : ℝ),
          tp12e_radiusVectorDensity j (tp12e_radiusCenter j d)
            (tp12e_radiusDelta j u) u *
            Real.exp (-b * (|(j : ℝ)| + u^2)) := by
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  obtain ⟨hp, he⟩ := tp12e_positive_divisor_lattice j d hd
  have hn : j / (d : ℤ) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at he
    exact hj he.symm
  rw [tp12e_latticeRadius_thermal_folded _ _ (ne_of_gt hp) hn b hb, he]
  simp

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

theorem tp12e_lattice_positive_unique (j m n : ℤ)
    (hm : 0 < m) (he : m*n = j) :
    n = j / m := by
  rw [← he, mul_comm, Int.mul_ediv_cancel _ (ne_of_gt hm)]

theorem tp12e_lattice_signed_exhaustive (j m n : ℤ)
    (hj : j ≠ 0) (he : m*n = j) :
    ∃ d : ℕ, d ∈ tp12e_radiusDivisors j ∧
      ((m = (d : ℤ) ∧ n = j / (d : ℤ)) ∨
       (m = -(d : ℤ) ∧ n = -(j / (d : ℤ)))) := by
  have hm : m ≠ 0 := by intro h; simp [h] at he; exact hj he.symm
  have hn : n ≠ 0 := by intro h; simp [h] at he; exact hj he.symm
  have hd := tp12e_divisor_of_lattice m n hm hn
  rw [he] at hd
  refine ⟨m.natAbs, hd, ?_⟩
  have hc : (m.natAbs : ℤ) = |m| := Int.natCast_natAbs m
  by_cases hp : 0 < m
  · have h : (m.natAbs : ℤ) = m := by rw [hc, abs_of_pos hp]
    left
    rw [h]
    exact ⟨rfl, tp12e_lattice_positive_unique j m n hp he⟩
  · have h : (m.natAbs : ℤ) = -m := by rw [hc, abs_of_neg (by omega)]
    right
    rw [h]
    have he' : (-m)*(-n) = j := by simpa using he
    have hh := tp12e_lattice_positive_unique j (-m) (-n) (by omega) he'
    exact ⟨by simp, by omega⟩

theorem tp12e_lattice_signed_divisor_unique (m : ℤ) (d : ℕ)
    (h : m = (d : ℤ) ∨ m = -(d : ℤ)) :
    m.natAbs = d := by
  rcases h with h | h <;> rw [h] <;> simp

theorem tp12e_vector_thermal_integrable (j : ℤ) (hj : j ≠ 0)
    (d : ℕ) (b : ℝ) (hb : 0 < b) :
    Integrable (fun u : ℝ =>
      tp12e_radiusVectorDensity j (tp12e_radiusCenter j d)
        (tp12e_radiusDelta j u) u * Real.exp (-b * (|(j : ℝ)| + u^2))) := by
  have hp : Measurable (fun u : ℝ => tp12e_radiusCenter j d + tp12e_radiusDelta j u) := by
    unfold tp12e_radiusDelta
    exact measurable_const.add (Real.continuous_arsinh.measurable.comp
      (measurable_id.div_const _))
  have hn : Measurable (fun u : ℝ => tp12e_radiusCenter j d - tp12e_radiusDelta j u) := by
    unfold tp12e_radiusDelta
    exact measurable_const.sub (Real.continuous_arsinh.measurable.comp
      (measurable_id.div_const _))
  have h := (tp12e_radius_thermal_integrable j hj b hb _ hp).add
    (tp12e_radius_thermal_integrable j hj b hb _ hn)
  convert h using 1
  funext u
  unfold tp12e_radiusVectorDensity
  rw [add_div, add_mul]
  rfl

theorem tp12e_nonzeroFiller_thermal_identity (j : ℤ) (hj : j ≠ 0)
    (b : ℝ) (hb : 0 < b) :
    (2 * ∑ d ∈ tp12e_radiusDivisors j,
      ∫ r : ℝ, tp12e_radiusWeight r *
        Real.exp (-b * tp12e_latticeEnergy (d : ℤ) (j / (d : ℤ)) r)) =
      ∫ u in Ioi (0 : ℝ), tp12e_nonzeroFiller j u *
        Real.exp (-b * (|(j : ℝ)| + u^2)) := by
  rw [tp12e_lattice_divisor_thermal_sum j hj b hb,
    ← integral_finset_sum _ (fun d _ =>
      (tp12e_vector_thermal_integrable j hj d b hb).integrableOn),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with u
  unfold tp12e_nonzeroFiller
  rw [← Finset.sum_mul]
  ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

def tp12e_scalarRadial (a r : ℝ) : ℝ := a * Real.exp r / Real.sqrt 2

theorem tp12e_scalarRadial_pos (a r : ℝ) (ha : 0 < a) :
    0 < tp12e_scalarRadial a r := by
  unfold tp12e_scalarRadial
  positivity

theorem tp12e_scalarRadial_deriv (a r : ℝ) :
    HasDerivAt (tp12e_scalarRadial a) (tp12e_scalarRadial a r) r := by
  unfold tp12e_scalarRadial
  exact ((Real.hasDerivAt_exp r).const_mul a).div_const (Real.sqrt 2)

theorem tp12e_scalarRadial_inverse (a u : ℝ) (ha : 0 < a) (hu : 0 < u) :
    tp12e_scalarRadial a (Real.log (Real.sqrt 2 * u / a)) = u := by
  unfold tp12e_scalarRadial
  rw [Real.exp_log (by positivity : 0 < Real.sqrt 2 * u / a)]
  field_simp [ne_of_gt ha, ne_of_gt (Real.sqrt_pos.2 (by norm_num : 0 < (2 : ℝ)))] <;> ring

theorem tp12e_scalarRadial_leftInverse (a r : ℝ) (ha : 0 < a) :
    Real.log (Real.sqrt 2 * tp12e_scalarRadial a r / a) = r := by
  have h : Real.sqrt 2 * tp12e_scalarRadial a r / a = Real.exp r := by
    unfold tp12e_scalarRadial
    field_simp [ne_of_gt ha, ne_of_gt (Real.sqrt_pos.2 (by norm_num : 0 < (2 : ℝ)))] <;> ring
  rw [h, Real.log_exp]

theorem tp12e_scalarRadial_range (a : ℝ) (ha : 0 < a) :
    Set.range (tp12e_scalarRadial a) = Ioi 0 := by
  ext u
  constructor
  · rintro ⟨r, rfl⟩
    exact tp12e_scalarRadial_pos a r ha
  · intro hu
    exact ⟨Real.log (Real.sqrt 2 * u / a), tp12e_scalarRadial_inverse a u ha hu⟩

theorem tp12e_scalarRadial_injective (a : ℝ) (ha : 0 < a) :
    Function.Injective (tp12e_scalarRadial a) := by
  intro r s h
  have h' := congrArg (fun u => Real.log (Real.sqrt 2 * u / a)) h
  simpa only [tp12e_scalarRadial_leftInverse a _ ha] using h'

theorem tp12e_scalarRadial_integral (a : ℝ) (ha : 0 < a) (g : ℝ → ℝ) :
    (∫ u in Ioi (0 : ℝ), g u) =
      ∫ r : ℝ, tp12e_scalarRadial a r * g (tp12e_scalarRadial a r) := by
  have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Set.univ) (f := tp12e_scalarRadial a)
    (f' := tp12e_scalarRadial a) MeasurableSet.univ
    (fun r _ => (tp12e_scalarRadial_deriv a r).hasDerivWithinAt)
    (tp12e_scalarRadial_injective a ha).injOn g
  rw [Set.image_univ, tp12e_scalarRadial_range a ha] at h
  simp only [Measure.restrict_univ, smul_eq_mul] at h
  rw [h]
  apply integral_congr_ae
  filter_upwards [] with r
  rw [abs_of_pos (tp12e_scalarRadial_pos a r ha)]

theorem tp12e_scalarRadius_pushforward (a : ℝ) (ha : 0 < a) (g : ℝ → ℝ) :
    (∫ r : ℝ, tp12e_radiusWeight r * g ((tp12e_scalarRadial a r)^2)) =
      ∫ u in Ioi (0 : ℝ),
        (tp12e_radiusWeight (Real.log (Real.sqrt 2 * u / a)) / u) * g (u^2) := by
  rw [tp12e_scalarRadial_integral a ha]
  apply integral_congr_ae
  filter_upwards [] with r
  rw [tp12e_scalarRadial_leftInverse a r ha]
  field_simp [ne_of_gt (tp12e_scalarRadial_pos a r ha)] <;> ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

theorem tp12e_radiusWeight_even (r : ℝ) :
    tp12e_radiusWeight (-r) = tp12e_radiusWeight r := by
  simp [tp12e_radiusWeight, neg_sq]

theorem tp12e_scalar_axis_energy (n : ℕ) (r : ℝ) :
    tp12e_latticeEnergy ((n : ℤ) + 1) 0 r =
      (tp12e_scalarRadial ((n : ℝ) + 1) r)^2 := by
  unfold tp12e_latticeEnergy tp12e_scalarRadial
  push_cast
  simp only [Int.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, add_zero]
  rw [div_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), mul_pow, ← Real.exp_nat_mul]
  ring_nf

theorem tp12e_scalar_axis_swap (m : ℤ) (r : ℝ) :
    tp12e_latticeEnergy 0 m r = tp12e_latticeEnergy m 0 (-r) := by
  simp [tp12e_latticeEnergy]

theorem tp12e_scalar_axis_exhaustive (m n : ℤ) (h : m*n = 0) :
    (m = 0 ∧ n = 0) ∨
      (∃ k : ℕ, (m = (k : ℤ) + 1 ∨ m = -((k : ℤ) + 1)) ∧ n = 0) ∨
      (∃ k : ℕ, m = 0 ∧ (n = (k : ℤ) + 1 ∨ n = -((k : ℤ) + 1))) := by
  rcases mul_eq_zero.mp h with hm | hn
  · by_cases hz : n = 0
    · exact Or.inl ⟨hm, hz⟩
    · right; right
      refine ⟨n.natAbs - 1, hm, ?_⟩
      have hp : 0 < n.natAbs := Int.natAbs_pos.mpr hz
      have hc : (n.natAbs : ℤ) = |n| := Int.natCast_natAbs n
      by_cases hpos : 0 ≤ n
      · left; rw [abs_of_nonneg hpos] at hc; omega
      · right; rw [abs_of_neg (by omega)] at hc; omega
  · by_cases hz : m = 0
    · exact Or.inl ⟨hz, hn⟩
    · right; left
      refine ⟨m.natAbs - 1, ?_, hn⟩
      have hp : 0 < m.natAbs := Int.natAbs_pos.mpr hz
      have hc : (m.natAbs : ℤ) = |m| := Int.natCast_natAbs m
      by_cases hpos : 0 ≤ m
      · left; rw [abs_of_nonneg hpos] at hc; omega
      · right; rw [abs_of_neg (by omega)] at hc; omega

theorem tp12e_scalar_axis_pushforward (n : ℕ) (g : ℝ → ℝ) :
    (∫ r : ℝ, tp12e_radiusWeight r *
      g (tp12e_latticeEnergy ((n : ℤ) + 1) 0 r)) =
    ∫ u in Ioi (0 : ℝ),
      (tp12e_radiusWeight (Real.log (Real.sqrt 2 * u / ((n : ℝ) + 1))) / u) *
      g (u^2) := by
  simp only [tp12e_scalar_axis_energy]
  exact tp12e_scalarRadius_pushforward _ (by positivity) g

theorem tp12e_scalar_density_tsum (u : ℝ) (hu : 0 < u) :
    Summable (fun n : ℕ =>
      4 * (tp12e_radiusWeight (Real.log (Real.sqrt 2 * u / ((n : ℝ) + 1))) / u)) ∧
    (∑' n : ℕ, 4 * (tp12e_radiusWeight
      (Real.log (Real.sqrt 2 * u / ((n : ℝ) + 1))) / u)) =
      tp12e_scalarOrdinary u := by
  have h := (tp12e_scalarSeries_summable u hu).mul_left (4 / u)
  have he : (fun n : ℕ => 4 * (tp12e_radiusWeight
      (Real.log (Real.sqrt 2 * u / ((n : ℝ) + 1))) / u)) =
      fun n : ℕ => (4 / u) * tp12e_radiusWeight
        (Real.log (Real.sqrt 2 * u / ((n : ℝ) + 1))) := by
    funext n
    ring
  rw [he]
  exact ⟨h, by rw [tsum_mul_left]; rfl⟩

theorem tp12e_scalar_zero_energy (r : ℝ) :
    tp12e_latticeEnergy 0 0 r = 0 := by
  simp [tp12e_latticeEnergy]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

def tp12e_scalarThermalTerm (b : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  4 * (tp12e_radiusWeight (Real.log (Real.sqrt 2 * u / ((n : ℝ) + 1))) / u) *
    Real.exp (-b * u^2)

theorem tp12e_scalarThermalTerm_measurable (b : ℝ) (n : ℕ) :
    Measurable (tp12e_scalarThermalTerm b n) := by
  unfold tp12e_scalarThermalTerm
  have hw := tp12e_radiusWeight_continuous.measurable
  fun_prop

theorem tp12e_scalarThermalTerm_nonneg (b : ℝ) (n : ℕ) (u : ℝ) (hu : 0 < u) :
    0 ≤ tp12e_scalarThermalTerm b n u := by
  unfold tp12e_scalarThermalTerm
  have hw := tp12e_radiusWeight_pos (Real.log (Real.sqrt 2 * u / ((n : ℝ) + 1)))
  positivity

theorem tp12e_scalarThermalTerm_bound (b : ℝ) (n : ℕ) (u : ℝ) (hu : 0 < u) :
    tp12e_scalarThermalTerm b n u ≤
      (8 * ((Real.sqrt Real.pi)⁻¹ * Real.exp 1) *
        (1 / ((n : ℝ) + 1)^2)) * (u * Real.exp (-b*u^2)) := by
  have h := tp12e_scalarTerm_le u hu n
  unfold tp12e_scalarMajorant at h
  have hs : (Real.sqrt (2 : ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  rw [mul_pow, hs] at h
  unfold tp12e_scalarThermalTerm
  have he : 4 * (tp12e_radiusWeight (Real.log (Real.sqrt 2 * u / ((n : ℝ) + 1))) / u) =
      (4/u) * tp12e_radiusWeight (Real.log (Real.sqrt 2 * u / ((n : ℝ) + 1))) := by ring
  rw [he]
  calc
    _ ≤ ((4/u) * (((Real.sqrt Real.pi)⁻¹ * Real.exp 1) * (2*u^2) *
        (1 / ((n : ℝ) + 1)^2))) * Real.exp (-b*u^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)
    _ = _ := by field_simp [ne_of_gt hu] <;> ring

theorem tp12e_scalarThermalTerm_tsum (b u : ℝ) (hu : 0 < u) :
    (∑' n : ℕ, tp12e_scalarThermalTerm b n u) =
      tp12e_scalarOrdinary u * Real.exp (-b*u^2) := by
  unfold tp12e_scalarThermalTerm
  rw [tsum_mul_right, (tp12e_scalar_density_tsum u hu).2]

theorem tp12e_radiusWeight_integral :
    (∫ r : ℝ, tp12e_radiusWeight r) = 1 := by
  unfold tp12e_radiusWeight
  rw [integral_const_mul]
  have he : (fun r : ℝ => Real.exp (-r^2)) =
      fun r : ℝ => Real.exp (-(1 : ℝ)*r^2) := by funext r; ring_nf
  rw [he, integral_gaussian]
  simp [ne_of_gt (Real.sqrt_pos.2 Real.pi_pos)]

theorem tp12e_zeroVector_thermal (b : ℝ) :
    (∫ r : ℝ, tp12e_radiusWeight r *
      Real.exp (-b * tp12e_latticeEnergy 0 0 r)) = 1 := by
  simpa only [tp12e_scalar_zero_energy, mul_zero, Real.exp_zero, mul_one]
    using tp12e_radiusWeight_integral

theorem tp12e_scalarThermal_interchange (b : ℝ)
    (hi : IntegrableOn (fun u : ℝ => u * Real.exp (-b*u^2)) (Ioi 0)) :
    (∑' n : ℕ, ∫ u in Ioi (0 : ℝ), tp12e_scalarThermalTerm b n u) =
      ∫ u in Ioi (0 : ℝ), tp12e_scalarOrdinary u * Real.exp (-b*u^2) := by
  let C : ℕ → ℝ := fun n => 8 * ((Real.sqrt Real.pi)⁻¹ * Real.exp 1) *
    (1 / ((n : ℝ) + 1)^2)
  have hC (n : ℕ) : 0 ≤ C n := by dsimp [C]; positivity
  have hs : Summable C := by
    have h := (Real.summable_one_div_nat_add_rpow 1 2).2 (by norm_num)
    have h' : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)^2) := by
      simpa [Real.rpow_natCast] using h
    exact h'.mul_left _
  have hb (n : ℕ) : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      ‖tp12e_scalarThermalTerm b n u‖ ≤ C n * (u * Real.exp (-b*u^2)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (tp12e_scalarThermalTerm_nonneg b n u hu)]
    exact tp12e_scalarThermalTerm_bound b n u hu
  have hF (n : ℕ) : IntegrableOn (tp12e_scalarThermalTerm b n) (Ioi 0) :=
    (hi.const_mul (C n)).mono' (tp12e_scalarThermalTerm_measurable b n).aestronglyMeasurable (hb n)
  have hn : Summable (fun n => ∫ u in Ioi (0 : ℝ), ‖tp12e_scalarThermalTerm b n u‖) := by
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _)) _ (hs.mul_right (∫ u in Ioi (0 : ℝ), u * Real.exp (-b*u^2)))
    intro n
    rw [← integral_const_mul]
    exact integral_mono_ae (hF n).norm (hi.const_mul (C n)) (hb n)
  rw [integral_tsum_of_summable_integral_norm hF hn]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
  exact tp12e_scalarThermalTerm_tsum b u hu

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

theorem tp12e_gaussian_first_moment_integrable (b : ℝ) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ => u * Real.exp (-b*u^2)) (Ioi 0) := by
  have h := (tp12c_radial_first_moment_integrable b hb).const_mul (Real.exp b)
  have hm : Measurable (fun u : ℝ => u * Real.exp (-b*u^2)) := by fun_prop
  apply h.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hu.le (Real.exp_pos _).le)]
  have he : -b*u^2 ≤ b + (-b*u) := by
    nlinarith [mul_nonneg hb.le (sq_nonneg (u - 1/2))]
  calc
    _ ≤ u * Real.exp (b + (-b*u)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hu.le
    _ = _ := by rw [Real.exp_add]; ring

theorem tp12e_scalarThermal_interchange_positive (b : ℝ) (hb : 0 < b) :
    (∑' n : ℕ, ∫ u in Ioi (0 : ℝ), tp12e_scalarThermalTerm b n u) =
      ∫ u in Ioi (0 : ℝ), tp12e_scalarOrdinary u * Real.exp (-b*u^2) :=
  tp12e_scalarThermal_interchange b (tp12e_gaussian_first_moment_integrable b hb)

theorem tp12e_scalar_axis_thermal (b : ℝ) (n : ℕ) :
    4 * (∫ r : ℝ, tp12e_radiusWeight r *
      Real.exp (-b * tp12e_latticeEnergy ((n : ℤ) + 1) 0 r)) =
      ∫ u in Ioi (0 : ℝ), tp12e_scalarThermalTerm b n u := by
  rw [tp12e_scalar_axis_pushforward n (fun E => Real.exp (-b*E)),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with u
  unfold tp12e_scalarThermalTerm
  ring

theorem tp12e_scalar_axis_thermal_sum (b : ℝ) (hb : 0 < b) :
    (∑' n : ℕ, 4 * (∫ r : ℝ, tp12e_radiusWeight r *
      Real.exp (-b * tp12e_latticeEnergy ((n : ℤ) + 1) 0 r))) =
      ∫ u in Ioi (0 : ℝ), tp12e_scalarOrdinary u * Real.exp (-b*u^2) := by
  simp only [tp12e_scalar_axis_thermal]
  exact tp12e_scalarThermal_interchange_positive b hb

theorem tp12e_scalarOrdinary_thermal_integrable (b : ℝ) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ => tp12e_scalarOrdinary u * Real.exp (-b*u^2)) (Ioi 0) := by
  let C : ℝ := 8 * ((Real.sqrt Real.pi)⁻¹ * Real.exp 1) *
    (∑' n : ℕ, 1 / ((n : ℝ) + 1)^2)
  have hm : Measurable tp12e_scalarOrdinary := by
    unfold tp12e_scalarOrdinary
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
    exact (measurable_const.div measurable_id).mul hs
  apply ((tp12e_gaussian_first_moment_integrable b hb).const_mul C).mono'
    (hm.mul (by fun_prop)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (tp12e_scalarOrdinary_nonneg u hu.le) (Real.exp_pos _).le)]
  calc
    _ ≤ (C*u) * Real.exp (-b*u^2) :=
      mul_le_mul_of_nonneg_right (tp12e_scalarOrdinary_linear_bound u hu) (Real.exp_pos _).le
    _ = _ := by ring

theorem tp12e_scalar_filler_thermal_identity (y : ℝ) (hy : 0 < y) :
    Real.sqrt y * (∫ u in Ioi (0 : ℝ), tp12e_filler 0 u *
      Real.exp (-(2*Real.pi*y)*u^2)) =
    1 + Real.sqrt y * (∑' n : ℕ, 4 * (∫ r : ℝ, tp12e_radiusWeight r *
      Real.exp (-(2*Real.pi*y)*tp12e_latticeEnergy ((n : ℤ) + 1) 0 r))) := by
  let b := 2*Real.pi*y
  have hb : 0 < b := by dsimp [b]; positivity
  change Real.sqrt y * (∫ u in Ioi (0 : ℝ), tp12e_filler 0 u *
    Real.exp (-b*u^2)) = 1 + Real.sqrt y * _
  rw [tp12e_scalar_axis_thermal_sum b hb]
  have he : (fun u : ℝ => tp12e_filler 0 u * Real.exp (-b*u^2)) =
      fun u : ℝ => tp12e_scalarOrdinary u * Real.exp (-b*u^2) +
        (2*Real.sqrt 2) * Real.exp (-b*u^2) := by
    funext u
    simp [tp12e_filler, tp12e_scalarFiller]
    <;> ring
  rw [he, integral_add (tp12e_scalarOrdinary_thermal_integrable b hb)
    (((integrable_exp_neg_mul_sq hb).const_mul (2*Real.sqrt 2)).integrableOn),
    integral_const_mul]
  have hs : Real.sqrt (2*y) = Real.sqrt 2 * Real.sqrt y :=
    Real.sqrt_mul (by norm_num) y
  have h := tp11_emb02_scalar_constant_gaussian y hy
  rw [hs] at h
  dsimp [b]
  nlinarith [h]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

def tp12e_latticeThermal (b : ℝ) (m n : ℤ) : ℝ :=
  ∫ r : ℝ, tp12e_radiusWeight r * Real.exp (-b * tp12e_latticeEnergy m n r)

theorem tp12e_latticeThermal_sign (b : ℝ) (m n : ℤ) :
    tp12e_latticeThermal b (-m) (-n) = tp12e_latticeThermal b m n := by
  simp only [tp12e_latticeThermal, tp12e_latticeRadius_sign_pair]

theorem tp12e_latticeThermal_axis_swap (b : ℝ) (m : ℤ) :
    tp12e_latticeThermal b 0 m = tp12e_latticeThermal b m 0 := by
  unfold tp12e_latticeThermal
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (Homeomorph.neg ℝ).measurableEmbedding
    (fun r : ℝ => tp12e_radiusWeight r * Real.exp (-b * tp12e_latticeEnergy m 0 r))
  rw [← h]
  apply integral_congr_ae
  filter_upwards [] with r
  simp only [Function.comp_apply, tp12e_radiusWeight_even, tp12e_scalar_axis_swap]

theorem tp12e_latticeThermal_four_axes (b : ℝ) (m : ℤ) :
    tp12e_latticeThermal b m 0 + tp12e_latticeThermal b (-m) 0 +
      tp12e_latticeThermal b 0 m + tp12e_latticeThermal b 0 (-m) =
      4 * tp12e_latticeThermal b m 0 := by
  have h := tp12e_latticeThermal_sign b m 0
  simp only [neg_zero] at h
  rw [tp12e_latticeThermal_axis_swap b m, tp12e_latticeThermal_axis_swap b (-m), h]
  ring

def tp12e_latticeSpinRow (b : ℝ) (j : ℤ) : ℝ :=
  if j = 0 then ∑' n : ℕ, 4 * tp12e_latticeThermal b ((n : ℤ)+1) 0
  else 2 * ∑ d ∈ tp12e_radiusDivisors j, tp12e_latticeThermal b (d : ℤ) (j / (d : ℤ))

theorem tp12e_latticeSpinRow_nonzero (b : ℝ) (hb : 0 < b) (j : ℤ) (hj : j ≠ 0) :
    tp12e_latticeSpinRow b j =
      ∫ u in Ioi (0 : ℝ), tp12e_filler j u * Real.exp (-b*(|(j : ℝ)|+u^2)) := by
  simpa only [tp12e_latticeSpinRow, if_neg hj, tp12e_latticeThermal, tp12e_filler]
    using tp12e_nonzeroFiller_thermal_identity j hj b hb

theorem tp12e_latticeSpinRow_zero (b : ℝ) (hb : 0 < b) :
    tp12e_latticeSpinRow b 0 =
      ∫ u in Ioi (0 : ℝ), tp12e_scalarOrdinary u * Real.exp (-b*u^2) := by
  simpa [tp12e_latticeSpinRow, tp12e_latticeThermal] using tp12e_scalar_axis_thermal_sum b hb

theorem tp12e_filler_spin_assembly (y : ℝ) (hy : 0 < y) (j : ℤ) :
    Real.sqrt y * (∫ u in Ioi (0 : ℝ), tp12e_filler j u *
      Real.exp (-(2*Real.pi*y)*(|(j : ℝ)|+u^2))) =
      (if j = 0 then 1 else 0) + Real.sqrt y * tp12e_latticeSpinRow (2*Real.pi*y) j := by
  by_cases hj : j = 0
  · subst j
    simpa [tp12e_latticeSpinRow, tp12e_latticeThermal] using tp12e_scalar_filler_thermal_identity y hy
  · rw [if_neg hj, zero_add, tp12e_latticeSpinRow_nonzero _ (by positivity) j hj]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

def tp12e_spinPhase (e : Bool) (x : ℝ) (j : ℤ) : ℝ :=
  if e then Real.sin (2 * Real.pi * (j : ℝ) * x)
  else Real.cos (2 * Real.pi * (j : ℝ) * x)

theorem tp12e_spinPhase_bound (e : Bool) (x : ℝ) (j : ℤ) :
    |tp12e_spinPhase e x j| ≤ 1 := by
  cases e <;> simp [tp12e_spinPhase, Real.abs_sin_le_one, Real.abs_cos_le_one]

theorem tp12e_spinPhase_zero (e : Bool) (x : ℝ) :
    tp12e_spinPhase e x 0 = if e then 0 else 1 := by
  cases e <;> simp [tp12e_spinPhase]

theorem tp12e_latticeSpinRow_summable (y : ℝ) (hy : 0 < y) :
    Summable (tp12e_latticeSpinRow (2*Real.pi*y)) := by
  have hb : 0 < 2*Real.pi*y := by positivity
  have hs := (tp12e_filler_thermal_summable _ hb).mul_left (Real.sqrt y)
  have hd : Summable (fun j : ℤ => if j = 0 then (1 : ℝ) else 0) := by
    exact summable_of_ne_finset_zero (s := {0}) (by intro j hj; simp at hj; simp [hj])
  have he : (fun j : ℤ => Real.sqrt y * (∫ u in Ioi (0 : ℝ), tp12e_filler j u *
      Real.exp (-(2*Real.pi*y)*(|(j : ℝ)|+u^2))) -
        (if j = 0 then 1 else 0)) =
      fun j : ℤ => Real.sqrt y * tp12e_latticeSpinRow (2*Real.pi*y) j := by
    funext j
    rw [tp12e_filler_spin_assembly y hy j]
    ring
  have hh := hs.sub hd
  rw [he] at hh
  have h := hh.mul_left (Real.sqrt y)⁻¹
  have hfun : (fun j : ℤ => (Real.sqrt y)⁻¹ *
      (Real.sqrt y * tp12e_latticeSpinRow (2*Real.pi*y) j)) =
      tp12e_latticeSpinRow (2*Real.pi*y) := by
    funext j
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.2 hy)), one_mul]
  rwa [hfun] at h

theorem tp12e_filler_phase_row (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) (j : ℤ) :
    Real.sqrt t.val.2 * (∫ u in Ioi (0 : ℝ), tp12e_filler j u *
      tp12_partition_probe e t j u) =
      tp12e_spinPhase e t.val.1 j *
        ((if j = 0 then 1 else 0) + Real.sqrt t.val.2 *
          tp12e_latticeSpinRow (2*Real.pi*t.val.2) j) := by
  have he : (fun u : ℝ => tp12e_filler j u * tp12_partition_probe e t j u) =
      fun u : ℝ => tp12e_spinPhase e t.val.1 j *
        (tp12e_filler j u * Real.exp (-(2*Real.pi*t.val.2)*(|(j : ℝ)|+u^2))) := by
    funext u
    unfold tp12_partition_probe tp12e_spinPhase
    ring
  rw [he, integral_const_mul, ← mul_assoc, mul_comm (Real.sqrt t.val.2), mul_assoc,
    tp12e_filler_spin_assembly t.val.2 t.property j]

theorem tp12e_latticeThermal_nonneg (b : ℝ) (m n : ℤ) :
    0 ≤ tp12e_latticeThermal b m n := by
  apply integral_nonneg
  intro r
  exact mul_nonneg (tp12e_radiusWeight_pos r).le (Real.exp_pos _).le

theorem tp12e_latticeSpinRow_nonneg (b : ℝ) (j : ℤ) :
    0 ≤ tp12e_latticeSpinRow b j := by
  unfold tp12e_latticeSpinRow
  split
  · exact tsum_nonneg (fun n => mul_nonneg (by norm_num) (tp12e_latticeThermal_nonneg b _ _))
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun d _ => tp12e_latticeThermal_nonneg b _ _))

theorem tp12e_latticePhase_summable (e : Bool) (x y : ℝ) (hy : 0 < y) :
    Summable (fun j : ℤ => tp12e_spinPhase e x j * tp12e_latticeSpinRow (2*Real.pi*y) j) := by
  apply Summable.of_norm_bounded _ (tp12e_latticeSpinRow_summable y hy)
  intro j
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tp12e_latticeSpinRow_nonneg _ j)]
  simpa using mul_le_mul_of_nonneg_right (tp12e_spinPhase_bound e x j)
    (tp12e_latticeSpinRow_nonneg _ j)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

def tp12e_fillerPartition (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) : ℝ :=
  Real.sqrt t.val.2 * ∑' j : ℤ, ∫ u in Ioi (0 : ℝ),
    tp12e_filler j u * tp12_partition_probe e t j u

theorem tp12e_filler_phase_assembly (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) :
    tp12e_fillerPartition e t =
      (if e then 0 else 1) + Real.sqrt t.val.2 *
        ∑' j : ℤ, tp12e_spinPhase e t.val.1 j *
          tp12e_latticeSpinRow (2*Real.pi*t.val.2) j := by
  let D : ℤ → ℝ := fun j => if j = 0 then tp12e_spinPhase e t.val.1 0 else 0
  let L : ℤ → ℝ := fun j => tp12e_spinPhase e t.val.1 j *
    tp12e_latticeSpinRow (2*Real.pi*t.val.2) j
  have hd : Summable D := by
    exact summable_of_ne_finset_zero (s := {0}) (by intro j hj; simp at hj; simp [D, hj])
  have hl : Summable L := tp12e_latticePhase_summable e t.val.1 t.val.2 t.property
  have hD : (∑' j : ℤ, D j) = if e then 0 else 1 := by
    rw [tsum_eq_single 0]
    · simpa [D] using tp12e_spinPhase_zero e t.val.1
    · intro j hj
      simp [D, hj]
  have he : (fun j : ℤ => Real.sqrt t.val.2 *
      (∫ u in Ioi (0 : ℝ), tp12e_filler j u * tp12_partition_probe e t j u)) =
      fun j => D j + Real.sqrt t.val.2 * L j := by
    funext j
    rw [tp12e_filler_phase_row]
    by_cases hj : j = 0
    · subst j
      simp [D, L]
      <;> ring
    · simp [D, L, hj]
      <;> ring
  unfold tp12e_fillerPartition
  rw [← tsum_mul_left, he, hd.tsum_add (hl.mul_left _), tsum_mul_left, hD]

theorem tp12e_filler_phase_summable (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) :
    Summable (fun j : ℤ => ∫ u in Ioi (0 : ℝ),
      tp12e_filler j u * tp12_partition_probe e t j u) := by
  let D : ℤ → ℝ := fun j => if j = 0 then tp12e_spinPhase e t.val.1 0 else 0
  let L : ℤ → ℝ := fun j => tp12e_spinPhase e t.val.1 j *
    tp12e_latticeSpinRow (2*Real.pi*t.val.2) j
  have hd : Summable D := by
    exact summable_of_ne_finset_zero (s := {0}) (by intro j hj; simp at hj; simp [D, hj])
  have hl : Summable L := tp12e_latticePhase_summable e t.val.1 t.val.2 t.property
  have he : (fun j : ℤ => Real.sqrt t.val.2 *
      (∫ u in Ioi (0 : ℝ), tp12e_filler j u * tp12_partition_probe e t j u)) =
      fun j => D j + Real.sqrt t.val.2 * L j := by
    funext j
    rw [tp12e_filler_phase_row]
    by_cases hj : j = 0
    · subst j
      simp [D, L]
      <;> ring
    · simp [D, L, hj]
      <;> ring
  have hs := hd.add (hl.mul_left (Real.sqrt t.val.2))
  rw [← he] at hs
  have h := hs.mul_left (Real.sqrt t.val.2)⁻¹
  have hf : (fun j : ℤ => (Real.sqrt t.val.2)⁻¹ *
      (Real.sqrt t.val.2 * (∫ u in Ioi (0 : ℝ),
        tp12e_filler j u * tp12_partition_probe e t j u))) =
      fun j : ℤ => ∫ u in Ioi (0 : ℝ), tp12e_filler j u * tp12_partition_probe e t j u := by
    funext j
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.2 t.property)), one_mul]
  rwa [hf] at h

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

def tp12e_signedDivisorPair (j : ℤ)
    (a : {d : ℕ // d ∈ tp12e_radiusDivisors j} × Bool) : ℤ × ℤ :=
  if a.2 then (-(a.1.val : ℤ), -(j / (a.1.val : ℤ)))
  else ((a.1.val : ℤ), j / (a.1.val : ℤ))

theorem tp12e_signedDivisorPair_spin (j : ℤ)
    (a : {d : ℕ // d ∈ tp12e_radiusDivisors j} × Bool) :
    (tp12e_signedDivisorPair j a).1 * (tp12e_signedDivisorPair j a).2 = j := by
  obtain ⟨d, e⟩ := a
  have h := (tp12e_positive_divisor_lattice j d.val d.property).2
  cases e <;> simp [tp12e_signedDivisorPair, h]

theorem tp12e_signedDivisorPair_abs (j : ℤ)
    (a : {d : ℕ // d ∈ tp12e_radiusDivisors j} × Bool) :
    (tp12e_signedDivisorPair j a).1.natAbs = a.1.val := by
  obtain ⟨d, e⟩ := a
  cases e <;> simp [tp12e_signedDivisorPair]

theorem tp12e_signedDivisorPair_injective (j : ℤ) :
    Function.Injective (tp12e_signedDivisorPair j) := by
  rintro ⟨d,e⟩ ⟨c,g⟩ h
  have ha := congrArg (fun z : ℤ × ℤ => z.1.natAbs) h
  change (tp12e_signedDivisorPair j (d,e)).1.natAbs =
    (tp12e_signedDivisorPair j (c,g)).1.natAbs at ha
  rw [tp12e_signedDivisorPair_abs, tp12e_signedDivisorPair_abs] at ha
  have hc : d = c := Subtype.ext ha
  subst c
  have hp := (tp12e_positive_divisor_lattice j d.val d.property).1
  have hh := congrArg Prod.fst h
  cases e <;> cases g <;> simp_all [tp12e_signedDivisorPair] <;> omega

theorem tp12e_signedDivisorPair_exhaustive (j : ℤ) (hj : j ≠ 0)
    (z : ℤ × ℤ) (hz : z.1*z.2 = j) :
    ∃ a, tp12e_signedDivisorPair j a = z := by
  obtain ⟨m,n⟩ := z
  obtain ⟨d,hd,h⟩ := tp12e_lattice_signed_exhaustive j m n hj hz
  rcases h with ⟨hm,hn⟩ | ⟨hm,hn⟩
  · exact ⟨(⟨d,hd⟩,false), by simp [tp12e_signedDivisorPair, hm, hn]⟩
  · exact ⟨(⟨d,hd⟩,true), by simp [tp12e_signedDivisorPair, hm, hn]⟩

def tp12e_signedDivisorEquiv (j : ℤ) (hj : j ≠ 0) :
    ({d : ℕ // d ∈ tp12e_radiusDivisors j} × Bool) ≃
      {z : ℤ × ℤ // z.1*z.2 = j} :=
  Equiv.ofBijective (fun a => ⟨tp12e_signedDivisorPair j a,
    tp12e_signedDivisorPair_spin j a⟩) (by
      constructor
      · intro a b h
        exact tp12e_signedDivisorPair_injective j (congrArg Subtype.val h)
      · intro z
        obtain ⟨a,ha⟩ := tp12e_signedDivisorPair_exhaustive j hj z.val z.property
        exact ⟨a, Subtype.ext ha⟩)

theorem tp12e_signedDivisorPair_thermal (b : ℝ) (j : ℤ)
    (a : {d : ℕ // d ∈ tp12e_radiusDivisors j} × Bool) :
    tp12e_latticeThermal b (tp12e_signedDivisorPair j a).1
      (tp12e_signedDivisorPair j a).2 =
      tp12e_latticeThermal b (a.1.val : ℤ) (j / (a.1.val : ℤ)) := by
  obtain ⟨d,e⟩ := a
  cases e <;> simp [tp12e_signedDivisorPair, tp12e_latticeThermal_sign]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

theorem tp12e_nonzero_fiber_thermal_sum (b : ℝ) (j : ℤ) (hj : j ≠ 0) :
    (∑' z : {z : ℤ × ℤ // z.1*z.2 = j},
      tp12e_latticeThermal b z.val.1 z.val.2) =
      tp12e_latticeSpinRow b j := by
  rw [← (tp12e_signedDivisorEquiv j hj).tsum_eq]
  have he : (fun a : {d : ℕ // d ∈ tp12e_radiusDivisors j} × Bool =>
      tp12e_latticeThermal b ((tp12e_signedDivisorEquiv j hj a).val.1)
        ((tp12e_signedDivisorEquiv j hj a).val.2)) =
      fun a => tp12e_latticeThermal b (a.1.val : ℤ) (j / (a.1.val : ℤ)) := by
    funext a
    exact tp12e_signedDivisorPair_thermal b j a
  rw [he, tsum_fintype]
  unfold tp12e_latticeSpinRow
  rw [if_neg hj, Fintype.sum_prod_type]
  simp [Finset.sum_subtype, Finset.mul_sum, two_mul]
  exact Finset.sum_attach (tp12e_radiusDivisors j)
    (fun d : ℕ => tp12e_latticeThermal b (d : ℤ) (j / (d : ℤ)) +
      tp12e_latticeThermal b (d : ℤ) (j / (d : ℤ)))

theorem tp12e_nonzero_fiber_phase_sum (b x : ℝ) (e : Bool) (j : ℤ) (hj : j ≠ 0) :
    (∑' z : {z : ℤ × ℤ // z.1*z.2 = j},
      tp12e_spinPhase e x j * tp12e_latticeThermal b z.val.1 z.val.2) =
      tp12e_spinPhase e x j * tp12e_latticeSpinRow b j := by
  rw [tsum_mul_left, tp12e_nonzero_fiber_thermal_sum b j hj]

theorem tp12e_nonzero_filler_fiber (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2})
    (j : ℤ) (hj : j ≠ 0) :
    Real.sqrt t.val.2 * (∫ u in Ioi (0 : ℝ), tp12e_filler j u *
      tp12_partition_probe e t j u) =
      Real.sqrt t.val.2 * (∑' z : {z : ℤ × ℤ // z.1*z.2 = j},
        tp12e_spinPhase e t.val.1 j *
          tp12e_latticeThermal (2*Real.pi*t.val.2) z.val.1 z.val.2) := by
  rw [tp12e_filler_phase_row, if_neg hj, zero_add,
    tp12e_nonzero_fiber_phase_sum _ _ _ j hj]
  ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

def tp12e_axisPair (a : ℕ × (Bool × Bool)) : ℤ × ℤ :=
  let k : ℤ := (a.1 : ℤ) + 1
  let v := if a.2.1 then -k else k
  if a.2.2 then (0,v) else (v,0)

theorem tp12e_axisPair_spec (a : ℕ × (Bool × Bool)) :
    (tp12e_axisPair a).1 * (tp12e_axisPair a).2 = 0 ∧
      tp12e_axisPair a ≠ (0,0) := by
  obtain ⟨k,s,d⟩ := a
  cases s <;> cases d <;> simp [tp12e_axisPair] <;> omega

theorem tp12e_axisPair_injective : Function.Injective tp12e_axisPair := by
  rintro ⟨k,s,d⟩ ⟨l,t,e⟩ h
  cases s <;> cases d <;> cases t <;> cases e <;>
    simp [tp12e_axisPair] at h ⊢ <;> omega

theorem tp12e_axisPair_surjective (z : ℤ × ℤ)
    (hz : z.1*z.2 = 0) (hn : z ≠ (0,0)) :
    ∃ a, tp12e_axisPair a = z := by
  obtain ⟨m,n⟩ := z
  rcases tp12e_scalar_axis_exhaustive m n hz with h | h | h
  · exact False.elim (hn (Prod.ext h.1 h.2))
  · obtain ⟨k,hk,hn⟩ := h
    rcases hk with hk | hk
    · exact ⟨(k,false,false), by simp [tp12e_axisPair,hk,hn]⟩
    · exact ⟨(k,true,false), by simp [tp12e_axisPair,hk,hn]⟩
  · obtain ⟨k,hm,hk⟩ := h
    rcases hk with hk | hk
    · exact ⟨(k,false,true), by simp [tp12e_axisPair,hm,hk]⟩
    · exact ⟨(k,true,true), by simp [tp12e_axisPair,hm,hk]⟩

def tp12e_axisEquiv : (ℕ × (Bool × Bool)) ≃
    {z : ℤ × ℤ // z.1*z.2 = 0 ∧ z ≠ (0,0)} :=
  Equiv.ofBijective (fun a => ⟨tp12e_axisPair a,tp12e_axisPair_spec a⟩) (by
    constructor
    · intro a b h
      exact tp12e_axisPair_injective (congrArg Subtype.val h)
    · intro z
      obtain ⟨a,ha⟩ := tp12e_axisPair_surjective z.val z.property.1 z.property.2
      exact ⟨a,Subtype.ext ha⟩)

theorem tp12e_axisPair_thermal (b : ℝ) (a : ℕ × (Bool × Bool)) :
    tp12e_latticeThermal b (tp12e_axisPair a).1 (tp12e_axisPair a).2 =
      tp12e_latticeThermal b ((a.1 : ℤ)+1) 0 := by
  obtain ⟨k,s,d⟩ := a
  have h := tp12e_latticeThermal_sign b ((k : ℤ)+1) 0
  simp only [neg_zero] at h
  have h' : tp12e_latticeThermal b (-1 + -(k : ℤ)) 0 =
      tp12e_latticeThermal b ((k : ℤ)+1) 0 := by
    rw [show (-1 + -(k : ℤ)) = -((k : ℤ)+1) by ring]
    exact h
  cases s <;> cases d <;> simp [tp12e_axisPair,tp12e_latticeThermal_axis_swap,h,h']

theorem tp12e_axis_finite_sum (b : ℝ) (k : ℕ) :
    (∑ a : Bool × Bool, tp12e_latticeThermal b (tp12e_axisPair (k,a)).1
      (tp12e_axisPair (k,a)).2) =
      4 * tp12e_latticeThermal b ((k : ℤ)+1) 0 := by
  simp [tp12e_axisPair_thermal]
  <;> norm_num

theorem tp12e_zeroVector_latticeThermal (b : ℝ) :
    tp12e_latticeThermal b 0 0 = 1 :=
  tp12e_zeroVector_thermal b

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

-- The discrete threshold atom is separate from the continuous constant invariant.
def tp12e_fullFiller (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) : ℝ :=
  tp12e_fillerPartition e t + (if e then 0 else Real.sqrt t.val.2)

theorem tp12e_fullFiller_assembly (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) :
    tp12e_fullFiller e t =
      (if e then 0 else 1) + Real.sqrt t.val.2 *
        ((if e then 0 else 1) + ∑' j : ℤ, tp12e_spinPhase e t.val.1 j *
          tp12e_latticeSpinRow (2*Real.pi*t.val.2) j) := by
  unfold tp12e_fullFiller
  rw [tp12e_filler_phase_assembly]
  cases e <;> simp <;> ring

theorem tp12e_spinPhase_translate (e : Bool) (x : ℝ) (j k : ℤ) :
    tp12e_spinPhase e (x + (k : ℝ)) j = tp12e_spinPhase e x j := by
  have h : 2 * Real.pi * (j : ℝ) * (x + (k : ℝ)) =
      2 * Real.pi * (j : ℝ) * x + (↑(j*k) : ℝ) * (2*Real.pi) := by
    push_cast
    ring
  unfold tp12e_spinPhase
  rw [h]
  cases e
  · simp only [Bool.false_eq_true, if_false]
    exact Real.cos_add_int_mul_two_pi _ _
  · simp only [if_true]
    exact Real.sin_add_int_mul_two_pi _ _

theorem tp12e_fullFiller_translate (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2})
    (k : ℤ) :
    tp12e_fullFiller e ⟨(t.val.1 + (k : ℝ),t.val.2),t.property⟩ =
      tp12e_fullFiller e t := by
  rw [tp12e_fullFiller_assembly,tp12e_fullFiller_assembly]
  simp only [tp12e_spinPhase_translate]

theorem tp12e_axis_thermal_sum (b : ℝ)
    (hs : Summable (fun n : ℕ => 4 * tp12e_latticeThermal b ((n : ℤ)+1) 0)) :
    (∑' z : {z : ℤ × ℤ // z.1*z.2 = 0 ∧ z ≠ (0,0)},
      tp12e_latticeThermal b z.val.1 z.val.2) = tp12e_latticeSpinRow b 0 := by
  rw [← tp12e_axisEquiv.tsum_eq]
  have he : (fun a : ℕ × (Bool × Bool) =>
      tp12e_latticeThermal b (tp12e_axisEquiv a).val.1
        (tp12e_axisEquiv a).val.2) =
      fun a => tp12e_latticeThermal b ((a.1 : ℤ)+1) 0 := by
    funext a
    exact tp12e_axisPair_thermal b a
  rw [he]
  have hbase : Summable (fun n : ℕ => tp12e_latticeThermal b ((n : ℤ)+1) 0) := by
    have h := hs.mul_left (1/4 : ℝ)
    convert h using 1
    ext n
    ring
  have hp : Summable (fun a : ℕ × (Bool × Bool) =>
      tp12e_latticeThermal b ((a.1 : ℤ)+1) 0) := by
    exact summable_prod_of_nonneg (fun a => tp12e_latticeThermal_nonneg b _ _) |>.2
      ⟨fun _ => summable_of_ne_finset_zero (s := Finset.univ) (by simp), by simpa [tsum_fintype] using hs⟩
  rw [hp.tsum_prod]
  simp [tp12e_latticeSpinRow,tsum_fintype]

end
end WP14.Terminal
