import Mathlib
import EMB.GateB.Base

/-! Gate B: curvature of the normalized physical kernel, from R34. -/

open MeasureTheory Set
open scoped ENNReal

/-!
F02-B, R03: continuous probability-cell moments. The measure can be the
unit-mass restriction of an ordinary density to a bounded interval.
No integrated inequality, moment finiteness, or custom axiom is assumed.
Strict interiority and density-specific Cauchy-Schwarz belong to later modules.
-/
open MeasureTheory Set
open scoped ENNReal

namespace WP14.Terminal
noncomputable section

def tp12a_kloosterman_phase (J j : ℤ) (m : ℕ) (k : (ZMod m)ˣ) : ℝ :=
  2 * Real.pi * ((J : ℝ) * ((k : ZMod m).val : ℝ) +
    (j : ℝ) * (((k⁻¹ : (ZMod m)ˣ) : ZMod m).val : ℝ)) / (m : ℝ)

def tp12a_kloosterman_real (J j : ℤ) (m : ℕ) : ℝ :=
  if hm : m = 0 then 0 else
    letI : NeZero m := ⟨hm⟩
    ∑ k : (ZMod m)ˣ, Real.cos (tp12a_kloosterman_phase J j m k)

theorem tp12a_kloosterman_real_bound (J j : ℤ) (m : ℕ) :
    abs (tp12a_kloosterman_real J j m) ≤ (Nat.totient m : ℝ) := by
  classical
  by_cases hm : m = 0
  · simp [tp12a_kloosterman_real, hm]
  · letI : NeZero m := ⟨hm⟩
    rw [tp12a_kloosterman_real, dif_neg hm]
    calc
      _ ≤ ∑ k : (ZMod m)ˣ, abs (Real.cos (tp12a_kloosterman_phase J j m k)) :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : (ZMod m)ˣ, (1 : ℝ) :=
        Finset.sum_le_sum (fun k _ => Real.abs_cos_le_one _)
      _ = (Nat.totient m : ℝ) := by
        simp [ZMod.card_units_eq_totient]

def tp12a_physical_coefficient (J j : ℤ) (m : ℕ) : ℝ :=
  2 * tp12a_kloosterman_real J j m / (m : ℝ)

theorem tp12a_physical_coefficient_bound (J j : ℤ) (m : ℕ) :
    abs (tp12a_physical_coefficient J j m) ≤
      2 * (Nat.totient m : ℝ) / (m : ℝ) := by
  unfold tp12a_physical_coefficient
  rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg (show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (tp12a_kloosterman_real_bound J j m) (by norm_num))
    (Nat.cast_nonneg m)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

def tp12a_kr (E : ℝ) (J j : ℤ) (m : ℕ) : ℝ :=
  (2*Real.pi/(m : ℝ))*Real.sqrt (if 0 ≤ j then E+(J : ℝ) else E-(J : ℝ))

def tp12a_ku (E : ℝ) (J j : ℤ) (m : ℕ) : ℝ :=
  (2*Real.pi/(m : ℝ))*Real.sqrt (if 0 ≤ j then E-(J : ℝ) else E+(J : ℝ))

theorem tp12a_spin_frequency_identity (E : ℝ) (J j : ℤ)
    (hp : 0 ≤ E+(J : ℝ)) (hm : 0 ≤ E-(J : ℝ)) (n : ℕ) :
    tp12a_kr E J j n ^ 2 + tp12a_ku E J j n ^ 2 =
      8*Real.pi^2*E/(n : ℝ)^2 := by
  unfold tp12a_kr tp12a_ku
  split_ifs with h
  · exact tp12a_physical_frequency_identity E (J : ℝ) hp hm n
  · rw [add_comm]
    exact tp12a_physical_frequency_identity E (J : ℝ) hp hm n

def tp12a_physical_kernel (E : ℝ) (J j : ℤ) (u : ℝ) : ℝ :=
  ∑' n : ℕ, tp12a_physical_coefficient J j n *
    tp12a_summand (tp12a_kr E J j n) (tp12a_ku E J j n) (j : ℝ) u

theorem tp12a_physical_kernel_certificate (E : ℝ) (J j : ℤ) (u : ℝ)
    (hE : 0 < E) (hu : 0 < u)
    (hp : 0 ≤ E+(J : ℝ)) (hm : 0 ≤ E-(J : ℝ)) :
    HasDerivAt (fun x => tp12a_physical_kernel E J j x / E)
      ((∑' n, tp12a_physical_coefficient J j n *
        tp12a_summand_d (tp12a_kr E J j n) (tp12a_ku E J j n) (j : ℝ) u)/E) u ∧
    HasDerivAt (fun x => (∑' n, tp12a_physical_coefficient J j n *
        tp12a_summand_d (tp12a_kr E J j n) (tp12a_ku E J j n) (j : ℝ) x)/E)
      ((∑' n, tp12a_physical_coefficient J j n *
        tp12a_summand_dd (tp12a_kr E J j n) (tp12a_ku E J j n) (j : ℝ) u)/E) u ∧
    abs ((∑' n, tp12a_physical_coefficient J j n *
        tp12a_summand_dd (tp12a_kr E J j n) (tp12a_ku E J j n) (j : ℝ) u)/E) ≤
      8*Real.pi^4/(3*(riemannZeta 3).re) := by
  have hd := tp12a_normalized_series_certificate (tp12a_kr E J j)
    (tp12a_ku E J j) (tp12a_physical_coefficient J j) E (j : ℝ) u hE hu
    (tp12a_spin_frequency_identity E J j hp hm) (tp12a_physical_coefficient_bound J j)
  exact ⟨hd.1, hd.2.1, tp12a_exact_normalized_curvature (tp12a_kr E J j)
    (tp12a_ku E J j) (tp12a_physical_coefficient J j) E (j : ℝ) u hE hu
    (tp12a_spin_frequency_identity E J j hp hm) (tp12a_physical_coefficient_bound J j)⟩

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

def tp12a_kloosterman_complex (J j : ℤ) (m : ℕ) : ℂ :=
  if hm : m = 0 then 0 else
    letI : NeZero m := ⟨hm⟩
    ∑ k : (ZMod m)ˣ, Complex.exp
      ((tp12a_kloosterman_phase J j m k : ℂ) * Complex.I)

theorem tp12a_kloosterman_real_part (J j : ℤ) (m : ℕ) :
    (tp12a_kloosterman_complex J j m).re = tp12a_kloosterman_real J j m := by
  classical
  by_cases hm : m = 0
  · simp [tp12a_kloosterman_complex, tp12a_kloosterman_real, hm]
  · letI : NeZero m := ⟨hm⟩
    rw [tp12a_kloosterman_complex, tp12a_kloosterman_real, dif_neg hm, dif_neg hm,
      Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Complex.exp_mul_I]
    simp [← Complex.ofReal_cos]

theorem tp12a_kloosterman_complex_bound (J j : ℤ) (m : ℕ) :
    ‖tp12a_kloosterman_complex J j m‖ ≤ (Nat.totient m : ℝ) := by
  classical
  by_cases hm : m = 0
  · simp [tp12a_kloosterman_complex, hm]
  · letI : NeZero m := ⟨hm⟩
    rw [tp12a_kloosterman_complex, dif_neg hm]
    calc
      _ ≤ ∑ k : (ZMod m)ˣ, ‖Complex.exp
        ((tp12a_kloosterman_phase J j m k : ℂ) * Complex.I)‖ :=
        norm_sum_le _ _
      _ = ∑ _k : (ZMod m)ˣ, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Complex.norm_exp]
        simp
      _ = (Nat.totient m : ℝ) := by simp [ZMod.card_units_eq_totient]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12a_neg_phase_sine (J j : ℤ) (m : ℕ) [NeZero m]
    (k : (ZMod m)ˣ) :
    Real.sin (tp12a_kloosterman_phase J j m (-k)) =
      -Real.sin (tp12a_kloosterman_phase J j m k) := by
  by_cases h : (m : ℕ) = 1
  · subst m
    have hk : (k : ZMod 1) = 0 := Subsingleton.elim _ _
    have hi : ((k⁻¹ : (ZMod 1)ˣ) : ZMod 1) = 0 := Subsingleton.elim _ _
    simp [tp12a_kloosterman_phase, hk, hi]
  · have hm : m ≠ 0 := NeZero.ne m
    haveI : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr h
    have hk : (k : ZMod m) ≠ 0 := Units.ne_zero k
    have hi : ((k⁻¹ : (ZMod m)ˣ) : ZMod m) ≠ 0 := Units.ne_zero _
    letI : NeZero (k : ZMod m) := ⟨hk⟩
    letI : NeZero ((k⁻¹ : (ZMod m)ˣ) : ZMod m) := ⟨hi⟩
    have hv := ZMod.val_neg_of_ne_zero (k : ZMod m)
    have hw := ZMod.val_neg_of_ne_zero ((k⁻¹ : (ZMod m)ˣ) : ZMod m)
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    have he : tp12a_kloosterman_phase J j m (-k) =
        ((J+j : ℤ) : ℝ)*(2*Real.pi) - tp12a_kloosterman_phase J j m k := by
      unfold tp12a_kloosterman_phase
      simp only [Units.val_neg, inv_neg, hv, hw]
      rw [Nat.cast_sub (ZMod.val_lt (k : ZMod m)).le,
        Nat.cast_sub (ZMod.val_lt ((k⁻¹ : (ZMod m)ˣ) : ZMod m)).le]
      push_cast
      field_simp [hmR] <;> ring
    rw [he, Real.sin_int_mul_two_pi_sub]

theorem tp12a_kloosterman_im_zero (J j : ℤ) (m : ℕ) :
    (tp12a_kloosterman_complex J j m).im = 0 := by
  classical
  by_cases hm : m = 0
  · simp [tp12a_kloosterman_complex, hm]
  · letI : NeZero m := ⟨hm⟩
    rw [tp12a_kloosterman_complex, dif_neg hm, Complex.im_sum]
    simp_rw [Complex.exp_mul_I]
    simp only [Complex.add_im, Complex.mul_im, Complex.I_im, Complex.I_re,
      mul_one, mul_zero, add_zero, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.ofReal_im, Complex.ofReal_re, zero_add]
    let f : (ZMod m)ˣ → ℝ := fun k => Real.sin (tp12a_kloosterman_phase J j m k)
    change ∑ k, f k = 0
    let e : (ZMod m)ˣ ≃ (ZMod m)ˣ :=
      ⟨fun k => -k, fun k => -k, fun k => neg_neg k, fun k => neg_neg k⟩
    have he : (∑ k, f (e k)) = ∑ k, f k := Equiv.sum_comp e f
    have hn : (∑ k, f (e k)) = -(∑ k, f k) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      exact tp12a_neg_phase_sine J j m k
    linarith

theorem tp12a_kloosterman_identification (J j : ℤ) (m : ℕ) :
    tp12a_kloosterman_complex J j m =
      (tp12a_kloosterman_real J j m : ℂ) := by
  apply Complex.ext
  · simpa using tp12a_kloosterman_real_part J j m
  · simpa using tp12a_kloosterman_im_zero J j m

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

def tp12a_summand_dd_extended (a b j u : ℝ) : ℝ :=
  if j = 0 ∧ u = 0 then -(a^2+b^2) else tp12a_summand_dd a b j u

theorem tp12a_threshold_curvature (a b j : ℝ) :
    abs (tp12a_summand_dd_extended a b j 0) ≤ a^2+b^2 := by
  by_cases hj : j = 0
  · rw [tp12a_summand_dd_extended, if_pos ⟨hj, rfl⟩, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ a^2+b^2)]
  · have hr : 0 < tp12a_radial j 0 := by
      unfold tp12a_radial
      apply Real.sqrt_pos.2
      have := abs_pos.mpr hj
      nlinarith
    have hid : 2 * abs j / (tp12a_radial j 0)^3 =
        1 / tp12a_radial j 0 := by
      have hs : (tp12a_radial j 0)^2 = 2*abs j := by
        unfold tp12a_radial
        rw [Real.sq_sqrt (by positivity)]
        ring
      field_simp [ne_of_gt hr] <;> nlinarith
    simp only [tp12a_summand_dd_extended, hj, false_and, if_false,
      tp12a_summand_dd, zero_div, zero_pow (by decide : 2 ≠ 0), mul_zero,
      zero_add, Real.cos_zero, Real.sin_zero, mul_one, add_zero, sub_zero]
    rw [hid]
    have hsin : abs (Real.sin (a*tp12a_radial j 0)) ≤ abs (a*tp12a_radial j 0) :=
      Real.abs_sin_le_abs
    have hc := Real.abs_cos_le_one (a*tp12a_radial j 0)
    have h1 : abs (-(b^2) * Real.cos (a*tp12a_radial j 0)) ≤ b^2 := by
      rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg b)]
      nlinarith [mul_le_mul_of_nonneg_left hc (sq_nonneg b)]
    have h2 : abs (a*(1/tp12a_radial j 0)*Real.sin (a*tp12a_radial j 0)) ≤ a^2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1/tp12a_radial j 0)]
      rw [abs_mul, abs_of_pos hr] at hsin
      calc
        _ ≤ abs a*(1/tp12a_radial j 0)*(abs a*tp12a_radial j 0) :=
          mul_le_mul_of_nonneg_left hsin (by positivity)
        _ = a^2 := by
          field_simp [ne_of_gt hr]
          rw [← sq_abs]
          ring
    exact (abs_sub _ _).trans (by linarith)

theorem tp12a_extended_curvature (a b j u : ℝ) (hu : 0 ≤ u) :
    abs (tp12a_summand_dd_extended a b j u) ≤ a^2+b^2 := by
  rcases eq_or_lt_of_le hu with h | h
  · subst u
    exact tp12a_threshold_curvature a b j
  · simpa [tp12a_summand_dd_extended, ne_of_gt h] using
      tp12a_summand_curvature a b j u h

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

def tp12a_normalized_kernel (E : ℝ) (J j : ℤ) (u : ℝ) : ℝ :=
  tp12a_physical_kernel E J j u / E

def tp12a_normalized_kernel_d (E : ℝ) (J j : ℤ) (u : ℝ) : ℝ :=
  (∑' n, tp12a_physical_coefficient J j n *
    tp12a_summand_d (tp12a_kr E J j n) (tp12a_ku E J j n) (j : ℝ) u)/E

def tp12a_normalized_kernel_dd (E : ℝ) (J j : ℤ) (u : ℝ) : ℝ :=
  (∑' n, tp12a_physical_coefficient J j n *
    tp12a_summand_dd_extended (tp12a_kr E J j n) (tp12a_ku E J j n) (j : ℝ) u)/E

theorem tp12a_closed_ray_curvature (E : ℝ) (J j : ℤ) (u : ℝ)
    (hE : 0 < E) (hu : 0 ≤ u)
    (hp : 0 ≤ E+(J : ℝ)) (hm : 0 ≤ E-(J : ℝ)) :
    abs (tp12a_normalized_kernel_dd E J j u) ≤
      8*Real.pi^4/(3*(riemannZeta 3).re) := by
  let a := tp12a_kr E J j
  let b := tp12a_ku E J j
  let c := tp12a_physical_coefficient J j
  let f : ℕ → ℝ := fun n => c n * tp12a_summand_dd_extended (a n) (b n) (j : ℝ) u
  have hs := tp12a_totient_majorant_summable.mul_left (16*Real.pi^2*E)
  have hb (n : ℕ) : abs (f n) ≤
      16*Real.pi^2*E*((Nat.totient n : ℝ)/(n : ℝ)^3) := by
    calc
      _ ≤ (2*(Nat.totient n : ℝ)/(n : ℝ)) * (a n ^ 2 + b n ^ 2) := by
        unfold f
        rw [abs_mul]
        exact mul_le_mul (tp12a_physical_coefficient_bound J j n)
          (tp12a_extended_curvature _ _ _ _ hu) (abs_nonneg _) (by positivity)
      _ = _ := by
        change (2*(Nat.totient n : ℝ)/(n : ℝ)) *
          (tp12a_kr E J j n ^ 2 + tp12a_ku E J j n ^ 2) = _
        rw [tp12a_spin_frequency_identity E J j hp hm n]
        by_cases hn : n = 0
        · simp [hn]
        · have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn
          field_simp [hnr] <;> ring
  have habs : Summable (fun n => abs (f n)) :=
    Summable.of_nonneg_of_le (fun n => abs_nonneg _) hb hs
  have hn : Summable (fun n => ‖f n‖) := by
    simpa only [Real.norm_eq_abs] using habs
  have H : abs (∑' n, f n) ≤ 16*Real.pi^2*E*
      (∑' n : ℕ, (Nat.totient n : ℝ)/(n : ℝ)^3) := by
    calc
      _ ≤ ∑' n, abs (f n) := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hn
      _ ≤ ∑' n : ℕ, 16*Real.pi^2*E*((Nat.totient n : ℝ)/(n : ℝ)^3) :=
        tsum_le_tsum hb habs hs
      _ = _ := tsum_mul_left
  change abs ((∑' n, f n)/E) ≤ _
  rw [abs_div, abs_of_pos hE]
  apply (div_le_iff₀ hE).2
  rw [tp12a_totient_real_exact] at H
  calc
    _ ≤ _ := H
    _ = _ := by ring

theorem tp12a_physical_compensation_certificate (E : ℝ) (J j : ℤ)
    (hE : 0 < E) (hp : 0 ≤ E+(J : ℝ)) (hm : 0 ≤ E-(J : ℝ)) :
    let k := tp12a_normalized_kernel E J j
    let k1 := tp12a_normalized_kernel_d E J j
    let k2 := tp12a_normalized_kernel_dd E J j
    let C := 8*Real.pi^4/(3*(riemannZeta 3).re)
    (∀ u, 0 < u → HasDerivAt k (k1 u) u) ∧
    (∀ u, 0 < u → HasDerivAt k1 (k2 u) u) ∧
    (∀ u, 0 ≤ u → abs (k2 u) ≤ C) ∧
    (∀ R : ℝ, 1 ≤ R → ∀ x y : ℝ, 0 < x → x ≤ R → 0 < y → y ≤ R →
      abs ((k x-k1 1*x)-(k y-k1 1*y)) ≤ C*R*abs (x-y)) ∧
    (∀ x : ℝ, 0 < x → ∃ M : ℝ, ∀ y : ℝ, 0 < y → y ≤ x → abs (k y) ≤ M) := by
  dsimp only
  let k := tp12a_normalized_kernel E J j
  let k1 := tp12a_normalized_kernel_d E J j
  let k2 := tp12a_normalized_kernel_dd E J j
  let C := 8*Real.pi^4/(3*(riemannZeta 3).re)
  have h1 (u : ℝ) (hu : 0 < u) : HasDerivAt k (k1 u) u :=
    (tp12a_physical_kernel_certificate E J j u hE hu hp hm).1
  have h2 (u : ℝ) (hu : 0 < u) : HasDerivAt k1 (k2 u) u := by
    simpa [k1, k2, tp12a_normalized_kernel_d, tp12a_normalized_kernel_dd,
      tp12a_summand_dd_extended, ne_of_gt hu] using
      (tp12a_physical_kernel_certificate E J j u hE hu hp hm).2.1
  have hc (u : ℝ) (hu : 0 ≤ u) : abs (k2 u) ≤ C :=
    tp12a_closed_ray_curvature E J j u hE hu hp hm
  have hC : 0 ≤ C := (abs_nonneg (k2 0)).trans (hc 0 le_rfl)
  exact ⟨h1, h2, hc,
    fun R hR => MacM.EMB.C03.tp07_tangent_lipschitz_proved k k1 k2 C R hC hR h1 h2
      (fun u hu => hc u hu.le),
    MacM.EMB.C03.tp07_kernel_local_bound_proved k k1 k2 C h1 h2
      (fun u hu => hc u hu.le)⟩

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12a_scalar_curvature_formula (a b u : ℝ) (hu : 0 < u) :
    tp12a_summand_dd_extended a b 0 u =
      -(a^2+b^2)*Real.cos (a*u)*Real.cos (b*u) +
        2*a*b*Real.sin (a*u)*Real.sin (b*u) := by
  have hr : tp12a_radial 0 u = u := by
    unfold tp12a_radial
    simp [Real.sqrt_sq_eq_abs, abs_of_pos hu]
  simp [tp12a_summand_dd_extended, tp12a_summand_dd, hr, ne_of_gt hu]

theorem tp12a_summand_threshold_limit (a b j : ℝ) :
    Filter.Tendsto (tp12a_summand_dd_extended a b j) (nhdsWithin (0 : ℝ) (Ioi 0))
      (nhds (tp12a_summand_dd_extended a b j 0)) := by
  by_cases hj : j = 0
  · subst j
    let g : ℝ → ℝ := fun u =>
      -(a^2+b^2)*Real.cos (a*u)*Real.cos (b*u) +
        2*a*b*Real.sin (a*u)*Real.sin (b*u)
    have hg : Continuous g := by unfold g; fun_prop
    have he : tp12a_summand_dd_extended a b 0 =ᶠ[nhdsWithin (0 : ℝ) (Ioi 0)] g := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with u hu
      exact tp12a_scalar_curvature_formula a b u hu
    have ht : Filter.Tendsto g (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (g 0)) :=
      hg.continuousAt.continuousWithinAt
    have h0 : g 0 = tp12a_summand_dd_extended a b 0 0 := by
      simp [g, tp12a_summand_dd_extended] <;> ring
    rw [h0] at ht
    exact ht.congr' he.symm
  · have hr : tp12a_radial j 0 ≠ 0 := by
      apply ne_of_gt
      unfold tp12a_radial
      apply Real.sqrt_pos.2
      have := abs_pos.mpr hj
      nlinarith
    have hrad : Continuous (tp12a_radial j) := by
      unfold tp12a_radial
      fun_prop
    have hcont : ContinuousAt (tp12a_summand_dd a b j) 0 := by
      unfold tp12a_summand_dd
      have hd : ContinuousAt (fun u : ℝ => u / tp12a_radial j u) 0 :=
        continuousAt_id.div hrad.continuousAt hr
      have he : ContinuousAt (fun u : ℝ => 2*abs j/(tp12a_radial j u)^3) 0 :=
        continuousAt_const.div (hrad.continuousAt.pow 3) (pow_ne_zero _ hr)
      fun_prop
    have heq : tp12a_summand_dd_extended a b j = tp12a_summand_dd a b j := by
      funext u
      simp [tp12a_summand_dd_extended, hj]
    rw [heq]
    exact hcont.continuousWithinAt

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12a_normalized_threshold_limit (E : ℝ) (J j : ℤ)
    (hE : 0 < E) (hp : 0 ≤ E+(J : ℝ)) (hm : 0 ≤ E-(J : ℝ)) :
    Filter.Tendsto (tp12a_normalized_kernel_dd E J j)
      (nhdsWithin (0 : ℝ) (Ioi 0))
      (nhds (tp12a_normalized_kernel_dd E J j 0)) := by
  let a := tp12a_kr E J j
  let b := tp12a_ku E J j
  let c := tp12a_physical_coefficient J j
  let f : ℝ → ℕ → ℝ := fun u n =>
    c n * tp12a_summand_dd_extended (a n) (b n) (j : ℝ) u
  have hs := tp12a_physical_weighted_summability a b c E hE.le
    (tp12a_spin_frequency_identity E J j hp hm)
    (tp12a_physical_coefficient_bound J j)
  have ht (n : ℕ) : Filter.Tendsto (fun u => f u n)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (f 0 n)) := by
    exact Filter.Tendsto.const_mul (c n)
      (tp12a_summand_threshold_limit (a n) (b n) (j : ℝ))
  have hb : ∀ᶠ u in nhdsWithin (0 : ℝ) (Ioi 0), ∀ n : ℕ,
      ‖f u n‖ ≤ abs (c n)*(a n ^ 2+b n ^ 2) := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with u hu
    intro n
    change 0 < u at hu
    rw [Real.norm_eq_abs]
    unfold f
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (tp12a_extended_curvature _ _ _ _ hu.le)
      (abs_nonneg _)
  have H := tendsto_tsum_of_dominated_convergence
    (f := f) (g := f 0) hs ht hb
  change Filter.Tendsto (fun u => (∑' n, f u n)/E)
    (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds ((∑' n, f 0 n)/E))
  exact H.div_const E

end
end WP14.Terminal
