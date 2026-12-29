import Mathlib
import EMB.GateC.Base

/-! Gate C material reused by Gate D. -/

open MeasureTheory Set
open scoped ENNReal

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
