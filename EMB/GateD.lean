import Mathlib
import EMB.GateDE
import EMB.GateC.Seed

/-! Gate D: positivity, budget and abundance, from R45b. -/

open MeasureTheory Set
open scoped ENNReal

namespace WP14.Terminal
noncomputable section

theorem tp12c_physical_filler_closed_positive (j : ℤ) (u : ℝ)
    (hu : 0 ≤ u) : 0 < tp12e_filler j u :=
  tp12e_filler_pos j u hu

theorem tp12c_physical_background_monotone (s : ℤ → ℝ → ℝ)
    (K0 K : ℕ) (j : ℤ) (u : ℝ) (hu : 0 ≤ u) (hK : K0 ≤ K) :
    tp12e_background s tp12e_filler K0 j u - tp12e_W j u ≤
      tp12e_background s tp12e_filler K j u - tp12e_W j u := by
  have hk : (K0 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  simpa only [tp12e_background] using
    tp12c_affine_density_monotone (s j u) (tp12e_filler j u)
      (tp12e_W j u) (K0 : ℝ) (K : ℝ)
      (tp12e_filler_pos j u hu).le hk

theorem tp12c_physical_scalar_threshold_background (s : ℤ → ℝ → ℝ)
    (K : ℕ) :
    tp12e_background s tp12e_filler K 0 0 - tp12e_W 0 0 =
      s 0 0 + (K : ℝ) * (2 * Real.sqrt 2) := by
  simp only [tp12e_background, tp12e_filler_scalar_threshold,
    tp12e_W_scalar, abs_zero, mul_zero, sub_zero]

theorem tp12c_physical_scalar_threshold_eventually (s : ℤ → ℝ → ℝ) :
    ∃ N : ℕ, ∀ K : ℕ, N ≤ K →
      0 < tp12e_background s tp12e_filler K 0 0 - tp12e_W 0 0 := by
  obtain ⟨N, hN⟩ := tp12c_affine_reciprocal_eventually_small
    (s 0 0) (tp12e_filler 0 0) (tp12e_W 0 0)
    (tp12e_filler_pos 0 0 le_rfl) 1 (by norm_num)
  refine ⟨N, fun K hK => ?_⟩
  simpa only [tp12e_background] using (hN K hK).1

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12c_physical_filler_compact_min (S : Finset ℤ)
    (U : ℝ) (hU : 0 ≤ U) :
    ∃ d : ℝ, 0 < d ∧ ∀ j u, j ∈ S → 0 ≤ u → u ≤ U →
      d ≤ tp12e_filler j u := by
  classical
  have hjmin (j : ℤ) : ∃ d : ℝ, 0 < d ∧
      ∀ u, 0 ≤ u → u ≤ U → d ≤ tp12e_filler j u := by
    by_cases hj : j = 0
    · subst j
      exact ⟨2 * Real.sqrt 2, by positivity,
        fun u hu _ => tp12e_scalarFiller_uniform_lower u hu⟩
    · obtain ⟨d, hd, hmin⟩ := tp12e_nonzeroFiller_compact_min j hj U hU
      refine ⟨d, hd, fun u hu hUu => ?_⟩
      simpa only [tp12e_filler, if_neg hj] using hmin u ⟨hu, hUu⟩
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨1, by norm_num, by simp⟩
  | @insert j S hj ih =>
    obtain ⟨d, hd, hbound⟩ := ih
    obtain ⟨e, he, hebound⟩ := hjmin j
    refine ⟨min d e, lt_min hd he, ?_⟩
    intro k u hk hu hUu
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact (min_le_right d e).trans (hebound u hu hUu)
    · exact (min_le_left d e).trans (hbound k u hk hu hUu)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

-- Uniform bound for a concrete balanced image series on a bounded output-energy region.
theorem tp12c_physical_atom_compact_bound (z H : ℝ) (j : ℤ)
    (hH : 0 ≤ H) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (E : ℝ) (J : ℤ),
      |(J : ℝ)| ≤ E → E ≤ H →
      |tp12b_allImages z E j J| ≤ M := by
  let C := |z| + |(j : ℝ)|
  let M := (8*Real.pi^2*C*H *
    Real.exp (2*Real.pi*Real.sqrt C*(2*Real.sqrt (2*H)))) *
    (∑' n : ℕ, 1 / ((n : ℝ)+1)^2)
  refine ⟨M, by dsimp [M,C]; positivity, ?_⟩
  intro E J hJ hEH
  have hp : 0 ≤ E+(J : ℝ) := by linarith [neg_abs_le (J : ℝ)]
  have hn : 0 ≤ E-(J : ℝ) := by linarith [le_abs_self (J : ℝ)]
  have hc1 : |z+(j : ℝ)| ≤ C := abs_add_le _ _
  have hc2 : |z-(j : ℝ)| ≤ C := abs_sub _ _
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have h := (tp12b_concrete_tail_bound z E C C j J 0 hp hn hc1 hc2 hc
    ((neg_le_abs _).trans hc1) ((neg_le_abs _).trans hc2)).2.2
  have hbound : |tp12b_allImages z E j J| ≤
      (8*Real.pi^2*C*E *
        Real.exp (2*Real.pi*Real.sqrt C *
          (Real.sqrt (E+(J : ℝ))+Real.sqrt (E-(J : ℝ))))) *
        (∑' n : ℕ, 1 / ((n : ℝ)+1)^2) := by
    simpa [tp12b_allImages] using h
  have hplus : Real.sqrt (E+(J : ℝ)) ≤ Real.sqrt (2*H) :=
    Real.sqrt_le_sqrt (by linarith [le_abs_self (J : ℝ)])
  have hminus : Real.sqrt (E-(J : ℝ)) ≤ Real.sqrt (2*H) :=
    Real.sqrt_le_sqrt (by linarith [neg_abs_le (J : ℝ)])
  have hexp := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (show Real.sqrt (E+(J : ℝ)) +
      Real.sqrt (E-(J : ℝ)) ≤ 2*Real.sqrt (2*H) by linarith)
      (show 0 ≤ 2*Real.pi*Real.sqrt C by positivity))
  apply hbound.trans
  dsimp [M]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_left hEH (by positivity)
  · exact hexp
  · positivity
  · positivity

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open scoped BigOperators

theorem tp12c_signed_images_compact_bound {ι : Type*} (I : Finset ι)
    (w z : ι → ℝ) (j : ι → ℤ) (H : ℝ) (hH : 0 ≤ H) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (E : ℝ) (J : ℤ),
      |(J : ℝ)| ≤ E → E ≤ H →
      |∑ i ∈ I, w i * tp12b_allImages (z i) E (j i) J| ≤ M := by
  classical
  choose B hB hbound using fun i : ι =>
    tp12c_physical_atom_compact_bound (z i) H (j i) hH
  refine ⟨∑ i ∈ I, |w i| * B i, Finset.sum_nonneg (fun i _ =>
    mul_nonneg (abs_nonneg _) (hB i)), ?_⟩
  intro E J hJ hE
  calc
    _ ≤ ∑ i ∈ I, |w i * tp12b_allImages (z i) E (j i) J| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hbound i E J hJ hE) (abs_nonneg _)

theorem tp12c_physical_envelope_closed_bound (J : ℤ) (u : ℝ)
    (hu : 0 ≤ u) :
    tp12e_W J u ≤ 2 * Real.sqrt (|(J : ℝ)| + u^2) := by
  rcases eq_or_lt_of_le hu with h | h
  · subst u
    unfold tp12e_W
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
    by_cases hj : |(J : ℝ)| = 0
    · simp [hj]
    · have hp : 0 < |(J : ℝ)| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hj)
      have hs : Real.sqrt |(J : ℝ)| ≤ Real.sqrt (2 * |(J : ℝ)|) :=
        Real.sqrt_le_sqrt (by linarith)
      apply (div_le_iff₀ (Real.sqrt_pos.2 (by positivity))).2
      have hh := mul_le_mul_of_nonneg_left hs
        (show 0 ≤ 2 * Real.sqrt |(J : ℝ)| by positivity)
      nlinarith [Real.sq_sqrt (abs_nonneg (J : ℝ))]
  · exact tp12e_W_growth J u h

theorem tp12c_signed_balanced_compact_lower {ι : Type*} (I : Finset ι)
    (w z : ι → ℝ) (j : ι → ℤ) (H : ℝ) (hH : 0 ≤ H) :
    ∃ M : ℝ, ∀ (J : ℤ) (u : ℝ), 0 ≤ u →
      |(J : ℝ)| + u^2 ≤ H →
      -M ≤ (∑ i ∈ I, w i *
        (tp12b_allImages (z i) (|(J : ℝ)| + u^2) (j i) J -
          tp12b_balancingImage (|(J : ℝ)| + u^2) (j i) J)) -
        tp12e_W J u := by
  obtain ⟨B, hB, hb⟩ := tp12c_signed_images_compact_bound I w z j H hH
  let Q := 8*Real.pi^2 * (∑' n : ℕ, 1 / ((n : ℝ)+1)^2) *
    (∑ i ∈ I, |w i| * (2*|(j i : ℝ)|+4))
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨B + H*Q + 2*Real.sqrt H, ?_⟩
  intro J u hu hH'
  let E := |(J : ℝ)| + u^2
  have hJ : |(J : ℝ)| ≤ E := by dsimp [E]; nlinarith [sq_nonneg u]
  have hp : 0 ≤ E+(J : ℝ) := by linarith [neg_abs_le (J : ℝ)]
  have hn : 0 ≤ E-(J : ℝ) := by linarith [le_abs_self (J : ℝ)]
  have ha := hb E J hJ hH'
  have hb' := tp12b_signed_balancing_subtraction_lower I w j E J hp hn
  have hb'' : -(E*Q) ≤ -(∑ i ∈ I, w i * tp12b_balancingImage E (j i) J) := by
    convert hb' using 1 <;> dsimp [Q] <;> ring
  have hmul := mul_le_mul_of_nonneg_right (show E ≤ H from hH') hQ
  have hw := (tp12c_physical_envelope_closed_bound J u hu).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hH') (by norm_num))
  change -_ ≤ (∑ i ∈ I, w i *
    (tp12b_allImages (z i) E (j i) J - tp12b_balancingImage E (j i) J)) -
    tp12e_W J u
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith [neg_abs_le (∑ i ∈ I, w i * tp12b_allImages (z i) E (j i) J)]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open scoped BigOperators
open Set MeasureTheory Filter

theorem tp12c_physical_atom_ray_measurable (z : ℝ) (j J : ℤ) :
    Measurable (fun u : ℝ => tp12b_allImages z (|(J : ℝ)|+u^2) j J) := by
  let f := fun (n : ℕ) (u : ℝ) =>
    2*tp12b_kloosterman J j (n+0+1)/((n : ℝ)+0+1) *
      tp12b_physicalBalanced z (j : ℝ) (|(J : ℝ)|+u^2) (J : ℝ) ((n : ℝ)+0+1)
  have hf : ∀ n, Measurable (f n) := by
    intro n
    dsimp [f]
    unfold tp12b_physicalBalanced tp12b_physicalChiral tp12b_chiralFactor
    cases decide (z+(j : ℝ) < 0) <;> cases decide (z-(j : ℝ) < 0) <;>
      simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop
  apply measurable_of_tendsto_metrizable
    (f := fun n u => ∑ k ∈ Finset.range n, f k u)
  · intro n
    exact Finset.measurable_sum _ (fun k _ => hf k)
  · rw [tendsto_pi_nhds]
    intro u
    let C := |z|+|(j : ℝ)|
    have hc1 : |z+(j : ℝ)| ≤ C := abs_add_le _ _
    have hc2 : |z-(j : ℝ)| ≤ C := abs_sub _ _
    have h := (tp12b_concrete_tail_bound z (|(J : ℝ)|+u^2) C C j J 0
      (by linarith [sq_nonneg u, neg_abs_le (J : ℝ)])
      (by linarith [sq_nonneg u, le_abs_self (J : ℝ)])
      hc1 hc2 (by dsimp [C]; positivity)
      ((neg_le_abs _).trans hc1) ((neg_le_abs _).trans hc2)).2.1
    simpa only [f, tp12b_allImages, Nat.cast_zero] using h.hasSum.tendsto_sum_nat

theorem tp12c_signed_image_ray_measurable {ι : Type*} (I : Finset ι)
    (w z : ι → ℝ) (j : ι → ℤ) (J : ℤ) :
    Measurable (fun u : ℝ => ∑ i ∈ I,
      w i * tp12b_allImages (z i) (|(J : ℝ)|+u^2) (j i) J) := by
  exact Finset.measurable_sum _ (fun i _ =>
    measurable_const.mul (tp12c_physical_atom_ray_measurable (z i) (j i) J))

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators

theorem tp12c_balancing_joint_measurable (j J : ℤ) :
    Measurable (fun p : ℝ × ℝ =>
      tp12b_allImages (|(j : ℝ)|+p.2^2) (|(J : ℝ)|+p.1^2) j J) := by
  let f := fun (n : ℕ) (p : ℝ × ℝ) =>
    2*tp12b_kloosterman J j (n+0+1)/((n : ℝ)+0+1) *
      tp12b_physicalBalanced (|(j : ℝ)|+p.2^2) (j : ℝ)
        (|(J : ℝ)|+p.1^2) (J : ℝ) ((n : ℝ)+0+1)
  have hf : ∀ n, Measurable (f n) := by
    intro n
    dsimp [f]
    have hp (p : ℝ × ℝ) : ¬ (|(j : ℝ)|+p.2^2+(j : ℝ) < 0) := by
      linarith [sq_nonneg p.2, neg_abs_le (j : ℝ)]
    have hn (p : ℝ × ℝ) : ¬ (|(j : ℝ)|+p.2^2-(j : ℝ) < 0) := by
      linarith [sq_nonneg p.2, le_abs_self (j : ℝ)]
    unfold tp12b_physicalBalanced tp12b_physicalChiral tp12b_chiralFactor
    simp only [hp, hn, decide_false, Bool.false_eq_true, if_false]
    fun_prop
  apply measurable_of_tendsto_metrizable
    (f := fun n p => ∑ k ∈ Finset.range n, f k p)
  · intro n
    exact Finset.measurable_sum _ (fun k _ => hf k)
  · rw [tendsto_pi_nhds]
    intro p
    have h := (tp12b_concrete_tail_bound (|(j : ℝ)|+p.2^2)
      (|(J : ℝ)|+p.1^2) (2*|(j : ℝ)|+p.2^2) 0 j J 0
      (by linarith [sq_nonneg p.1, neg_abs_le (J : ℝ)])
      (by linarith [sq_nonneg p.1, le_abs_self (J : ℝ)])
      (by rw [abs_of_nonneg (by linarith [sq_nonneg p.2, neg_abs_le (j : ℝ)])]; linarith [le_abs_self (j : ℝ)])
      (by rw [abs_of_nonneg (by linarith [sq_nonneg p.2, le_abs_self (j : ℝ)])]; linarith [neg_abs_le (j : ℝ)])
      (le_refl 0)
      (by linarith [sq_nonneg p.2, neg_abs_le (j : ℝ)])
      (by linarith [sq_nonneg p.2, le_abs_self (j : ℝ)])).2.1
    simpa only [f, tp12b_allImages, Nat.cast_zero] using h.hasSum.tendsto_sum_nat

theorem tp12c_balancing_ray_measurable (j J : ℤ) :
    Measurable (fun u : ℝ => tp12b_balancingImage (|(J : ℝ)|+u^2) j J) := by
  have hd : Measurable (fun p : ℝ × ℝ => tp12b_balancingDensity p.2) := by
    unfold tp12b_balancingDensity
    fun_prop
  have hm := (hd.mul (tp12c_balancing_joint_measurable j J)).stronglyMeasurable
  have h := (hm.integral_prod_right' (ν := volume.restrict (Ioc (1:ℝ) 2))).measurable
  simpa [tp12b_balancingImage, intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2)] using h

theorem tp12c_signed_balanced_ray_measurable {ι : Type*} (I : Finset ι)
    (w z : ι → ℝ) (j : ι → ℤ) (J : ℤ) :
    Measurable (fun u : ℝ => ∑ i ∈ I, w i *
      (tp12b_allImages (z i) (|(J : ℝ)|+u^2) (j i) J -
       tp12b_balancingImage (|(J : ℝ)|+u^2) (j i) J)) := by
  exact Finset.measurable_sum _ (fun i _ => measurable_const.mul
    ((tp12c_physical_atom_ray_measurable (z i) (j i) J).sub
      (tp12c_balancing_ray_measurable (j i) J)))

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open scoped BigOperators

theorem tp12c_signed_balanced_split {ι : Type*} (I : Finset ι)
    (w z : ι → ℝ) (j : ι → ℤ) (E : ℝ) (J : ℤ)
    (hp : 0 ≤ E+(J : ℝ)) (hn : 0 ≤ E-(J : ℝ)) :
    (∑ i ∈ I, w i * (tp12b_allImages (z i) E (j i) J -
      tp12b_balancingImage E (j i) J)) =
    (∑ i ∈ I, w i * (2*tp12b_physicalBalanced (z i) (j i : ℝ) E (J : ℝ) 1)) +
    (∑ i ∈ I, w i * tp12b_higherImage (z i) E (j i) J) -
    (∑ i ∈ I, w i * tp12b_balancingImage E (j i) J) := by
  have h (i : ι) : tp12b_allImages (z i) E (j i) J =
      2*tp12b_physicalBalanced (z i) (j i : ℝ) E (J : ℝ) 1 +
      tp12b_higherImage (z i) E (j i) J := by
    let C := |z i| + |(j i : ℝ)|
    have hc1 : |z i+(j i : ℝ)| ≤ C := abs_add_le _ _
    have hc2 : |z i-(j i : ℝ)| ≤ C := abs_sub _ _
    exact tp12b_allImages_split (z i) E C C (j i) J hp hn hc1 hc2
      (by dsimp [C]; positivity) ((neg_le_abs _).trans hc1) ((neg_le_abs _).trans hc2)
  simp only [h, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]

theorem tp12c_exterior_density_reciprocal (s W C rate R : ℝ)
    (hC : 0 < C) (hR : 0 < R)
    (h : C * Real.exp (rate*R) / R ≤ s-W) :
    0 < s-W ∧ (s-W)⁻¹ ≤ C⁻¹ * (R * Real.exp (-rate*R)) := by
  have hp : 0 < C * Real.exp (rate*R) / R := by positivity
  have hs : 0 < s-W := hp.trans_le h
  refine ⟨hs, ?_⟩
  calc
    (s-W)⁻¹ ≤ (C * Real.exp (rate*R) / R)⁻¹ :=
      inv_le_inv₀ hs hp |>.2 h
    _ = C⁻¹ * (R * Real.exp (-rate*R)) := by
      rw [show -rate*R = -(rate*R) by ring, Real.exp_neg]
      field_simp
      <;> ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

-- Conversion from an exterior image numerator to the density in the u coordinate.
theorem tp12c_exterior_ray_normalization (J : ℤ) (u N C rate : ℝ)
    (hu : 0 ≤ u) (hE : 0 < |(J : ℝ)|+u^2)
    (hC : 0 < C)
    (hN : C * Real.exp (rate * Real.sqrt (|(J : ℝ)|+u^2)) ≤
      N - (|(J : ℝ)|+u^2)) :
    let E := |(J : ℝ)|+u^2
    let s := 2*N / Real.sqrt (2*|(J : ℝ)|+u^2)
    0 < s-tp12e_W J u ∧
      (s-tp12e_W J u)⁻¹ ≤ C⁻¹ *
        (Real.sqrt E * Real.exp (-rate*Real.sqrt E)) := by
  let E := |(J : ℝ)|+u^2
  let D := Real.sqrt (2*|(J : ℝ)|+u^2)
  let R := Real.sqrt E
  have hR : 0 < R := Real.sqrt_pos.2 hE
  have hD : 0 < D := Real.sqrt_pos.2 (by linarith [abs_nonneg (J : ℝ)])
  have hDR : D ≤ 2*R := by
    have h := Real.sqrt_le_sqrt (show 2*|(J : ℝ)|+u^2 ≤ 4*E by
      dsimp [E]; nlinarith [abs_nonneg (J : ℝ), sq_nonneg u])
    have he : Real.sqrt (4*E) = 2*R := by
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
      norm_num [R]
    exact h.trans_eq he
  have hpos : 0 < C*Real.exp (rate*R) := by positivity
  have hlow : C*Real.exp (rate*R)/R ≤ 2*N/D - tp12e_W J u := by
    change _ ≤ 2*N/D - 2*E/D
    rw [← sub_div]
    apply (le_div_iff₀ hD).2
    have hh := mul_le_mul_of_nonneg_left hDR
      (show 0 ≤ C*Real.exp (rate*R)/R by positivity)
    have heq : C*Real.exp (rate*R)/R*(2*R) = 2*(C*Real.exp (rate*R)) := by
      field_simp <;> ring
    rw [heq] at hh
    have hN' : C * Real.exp (rate*R) ≤ N-E := hN
    exact hh.trans (by linarith only [hN'])
  exact tp12c_exterior_density_reciprocal _ _ C rate R hC hR hlow

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open Set MeasureTheory
open scoped BigOperators

theorem tp12c_normalized_seed_measurable {ι : Type*} (I : Finset ι)
    (w z : ι → ℝ) (j : ι → ℤ) (J : ℤ) :
    Measurable (fun u : ℝ =>
      2*(∑ i ∈ I, w i *
        (tp12b_allImages (z i) (|(J : ℝ)|+u^2) (j i) J -
         tp12b_balancingImage (|(J : ℝ)|+u^2) (j i) J)) /
        Real.sqrt (2*|(J : ℝ)|+u^2)) := by
  have h := tp12c_signed_balanced_ray_measurable I w z j J
  have hd : Measurable (fun u : ℝ => Real.sqrt (2*|(J : ℝ)|+u^2)) := by
    fun_prop
  exact (measurable_const.mul h).div hd

theorem tp12c_nonzero_ray_compact_normalization (J : ℤ) (u N M : ℝ)
    (hj : J ≠ 0) (hM : 0 ≤ M)
    (hN : -M ≤ N - (|(J : ℝ)|+u^2)) :
    -(2*M) ≤ 2*N / Real.sqrt (2*|(J : ℝ)|+u^2) - tp12e_W J u := by
  have hj' : (1 : ℤ) ≤ |J| := by
    have h := abs_pos.mpr hj
    omega
  have hjr : (1 : ℝ) ≤ |(J : ℝ)| := by
    exact_mod_cast hj'
  let D := Real.sqrt (2*|(J : ℝ)|+u^2)
  have hD : 1 ≤ D := by
    have h := Real.sqrt_le_sqrt (show (1:ℝ) ≤ 2*|(J : ℝ)|+u^2 by
      linarith [sq_nonneg u])
    simpa [D] using h
  have hd : 0 < D := by linarith
  change -(2*M) ≤ 2*N/D - 2*(|(J : ℝ)|+u^2)/D
  rw [← sub_div]
  apply (le_div_iff₀ hd).2
  have hh := mul_le_mul_of_nonpos_left hD (show -(2*M) ≤ 0 by linarith)
  linarith

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open scoped BigOperators

theorem tp12c_scalar_atom_quadratic (z U : ℝ) (j : ℤ) (hU : 0 ≤ U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, 0 ≤ u → u ≤ U →
      |tp12b_allImages z (u^2) j 0| ≤ M*u^2 := by
  let C := |z|+|(j : ℝ)|
  let Q := ∑' n : ℕ, 1/((n : ℝ)+1)^2
  let M := 8*Real.pi^2*C*Real.exp (2*Real.pi*Real.sqrt C*(U+U))*Q
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨M, by dsimp [M]; positivity, ?_⟩
  intro u hu hUu
  have hc1 : |z+(j : ℝ)| ≤ C := abs_add_le _ _
  have hc2 : |z-(j : ℝ)| ≤ C := abs_sub _ _
  have h := (tp12b_concrete_tail_bound z (u^2) C C j 0 0
    (by simpa using sq_nonneg u) (by simpa using sq_nonneg u) hc1 hc2 hC
    ((neg_le_abs _).trans hc1) ((neg_le_abs _).trans hc2)).2.2
  simp only [Int.cast_zero, add_zero, sub_zero, Nat.cast_zero, zero_add,
    div_one, Real.sqrt_sq_eq_abs, abs_of_nonneg hu] at h
  have h' : |tp12b_allImages z (u^2) j 0| ≤
    8*Real.pi^2*C*u^2*Real.exp (2*Real.pi*Real.sqrt C*(u+u))*Q := by
    simpa only [tp12b_allImages, Q, Nat.add_zero, Nat.cast_zero, add_zero, Int.cast_zero] using h
  have he : Real.exp (2*Real.pi*Real.sqrt C*(u+u)) ≤
      Real.exp (2*Real.pi*Real.sqrt C*(U+U)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  calc
    _ ≤ _ := h'
    _ ≤ 8*Real.pi^2*C*u^2*Real.exp (2*Real.pi*Real.sqrt C*(U+U))*Q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) hQ
    _ = M*u^2 := by dsimp [M]; ring

theorem tp12c_scalar_compact_normalization (u N M U : ℝ)
    (hu : 0 ≤ u) (hU : u ≤ U) (hM : 0 ≤ M)
    (hN : -M*u^2 ≤ N) :
    -2*(M+1)*U ≤ 2*N / Real.sqrt (u^2) - tp12e_W 0 u := by
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hu, tp12e_W_scalar, abs_of_nonneg hu]
  by_cases h : u = 0
  · subst u
    simp
    positivity
  · have hp : 0 < u := lt_of_le_of_ne hu (Ne.symm h)
    have hh : -2*M*u ≤ 2*N/u := by
      apply (le_div_iff₀ hp).2
      nlinarith only [hN]
    have hm := mul_le_mul_of_nonneg_left hU (show 0 ≤ 2*(M+1) by linarith)
    nlinarith only [hh, hm]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open scoped BigOperators

theorem tp12c_scalar_signed_quadratic {ι : Type*} (I : Finset ι)
    (w z : ι → ℝ) (j : ι → ℤ) (U : ℝ) (hU : 0 ≤ U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, 0 ≤ u → u ≤ U →
      -M*u^2 ≤ ∑ i ∈ I, w i *
        (tp12b_allImages (z i) (u^2) (j i) 0 -
         tp12b_balancingImage (u^2) (j i) 0) := by
  classical
  choose B hB hb using fun i : ι => tp12c_scalar_atom_quadratic (z i) U (j i) hU
  let P := ∑ i ∈ I, |w i| *B i
  let Q := 8*Real.pi^2*(∑' n : ℕ, 1/((n : ℝ)+1)^2)*
    (∑ i ∈ I, |w i| *(2*|(j i : ℝ)|+4))
  have hP : 0 ≤ P := by
    dsimp [P]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (abs_nonneg _) (hB i))
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨P+Q, add_nonneg hP hQ, ?_⟩
  intro u hu hUu
  have ha : |∑ i ∈ I, w i*tp12b_allImages (z i) (u^2) (j i) 0| ≤ P*u^2 := by
    calc
      _ ≤ ∑ i ∈ I, |w i*tp12b_allImages (z i) (u^2) (j i) 0| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ I, (|w i| *B i)*u^2 := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hb i u hu hUu) (abs_nonneg _)
      _ = P*u^2 := by
        dsimp [P]
        exact (Finset.sum_mul I (fun i => |w i| * B i) (u^2)).symm
  have hbal := tp12b_signed_balancing_bound I w j (u^2) 0
    (by simpa using sq_nonneg u) (by simpa using sq_nonneg u)
  have hbal' : |∑ i ∈ I, w i*tp12b_balancingImage (u^2) (j i) 0| ≤ Q*u^2 := by
    convert hbal using 1 <;> dsimp [Q] <;> ring
  simp only [mul_sub, Finset.sum_sub_distrib]
  have h1 := (neg_le_abs (∑ i ∈ I, w i*tp12b_allImages (z i) (u^2) (j i) 0)).trans ha
  have h2 := (le_abs_self (∑ i ∈ I, w i*tp12b_balancingImage (u^2) (j i) 0)).trans hbal'
  nlinarith only [h1,h2]

theorem tp12c_scalar_signed_compact_lower {ι : Type*} (I : Finset ι)
    (w z : ι → ℝ) (j : ι → ℤ) (U : ℝ) (hU : 0 ≤ U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, 0 ≤ u → u ≤ U →
      -M ≤ 2*(∑ i ∈ I, w i *
        (tp12b_allImages (z i) (u^2) (j i) 0 -
         tp12b_balancingImage (u^2) (j i) 0))/Real.sqrt (u^2) -
        tp12e_W 0 u := by
  obtain ⟨B,hB,hb⟩ := tp12c_scalar_signed_quadratic I w z j U hU
  refine ⟨2*(B+1)*U, by positivity, ?_⟩
  intro u hu hUu
  simpa only [neg_mul] using
    (tp12c_scalar_compact_normalization u _ B U hu hUu hB (hb u hu hUu))

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open scoped BigOperators

def tp12c_normalizedSeed {ι : Type*} (I : Finset ι)
    (w z : ι → ℝ) (j : ι → ℤ) (J : ℤ) (u : ℝ) : ℝ :=
  2*(∑ i ∈ I, w i *
    (tp12b_allImages (z i) (|(J : ℝ)|+u^2) (j i) J -
     tp12b_balancingImage (|(J : ℝ)|+u^2) (j i) J)) /
    Real.sqrt (2*|(J : ℝ)|+u^2)

theorem tp12c_normalizedSeed_measurable {ι : Type*} (I : Finset ι)
    (w z : ι → ℝ) (j : ι → ℤ) (J : ℤ) :
    Measurable (tp12c_normalizedSeed I w z j J) :=
  tp12c_normalized_seed_measurable I w z j J

theorem tp12c_normalizedSeed_compact_lower {ι : Type*} (I : Finset ι)
    (w z : ι → ℝ) (j : ι → ℤ) (H : ℝ) (hH : 0 ≤ H) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (J : ℤ) (u : ℝ), 0 ≤ u →
      |(J : ℝ)|+u^2 ≤ H →
      -M ≤ tp12c_normalizedSeed I w z j J u - tp12e_W J u := by
  obtain ⟨B,hB,hb⟩ := tp12c_signed_images_compact_bound I w z j H hH
  obtain ⟨D,hD,hd⟩ := tp12c_scalar_signed_compact_lower I w z j
    (Real.sqrt H) (Real.sqrt_nonneg H)
  let Q := 8*Real.pi^2*(∑' n : ℕ, 1/((n : ℝ)+1)^2)*
    (∑ i ∈ I, |w i| * (2*|(j i : ℝ)|+4))
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  let A := B+H*Q+H
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨D+2*A, by positivity, ?_⟩
  intro J u hu henergy
  by_cases hJ : J = 0
  · subst J
    have huH : u^2 ≤ H := by simpa using henergy
    have hu' : u ≤ Real.sqrt H := by
      have hh := Real.sqrt_le_sqrt huH
      simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg hu] using hh
    have hh := hd u hu hu'
    have hh' : -D ≤ tp12c_normalizedSeed I w z j 0 u - tp12e_W 0 u := by
      simpa [tp12c_normalizedSeed] using hh
    linarith
  · let E := |(J : ℝ)|+u^2
    have he : |(J : ℝ)| ≤ E := by dsimp [E]; nlinarith [sq_nonneg u]
    have hp : 0 ≤ E+(J : ℝ) := by linarith [neg_abs_le (J : ℝ)]
    have hn : 0 ≤ E-(J : ℝ) := by linarith [le_abs_self (J : ℝ)]
    have ha := hb E J he henergy
    have hbal := tp12b_signed_balancing_bound I w j E J hp hn
    have hbal' : |∑ i ∈ I, w i * tp12b_balancingImage E (j i) J| ≤ E*Q := by
      convert hbal using 1 <;> dsimp [Q] <;> ring
    have h1 := (neg_le_abs (∑ i ∈ I, w i * tp12b_allImages (z i) E (j i) J)).trans ha
    have h2 := (le_abs_self (∑ i ∈ I, w i * tp12b_balancingImage E (j i) J)).trans hbal'
    have h3 : E*Q ≤ H*Q := mul_le_mul_of_nonneg_right henergy hQ
    have hN : -A ≤ (∑ i ∈ I, w i *
      (tp12b_allImages (z i) E (j i) J -
       tp12b_balancingImage E (j i) J)) - E := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      dsimp [A]
      have hEH : E ≤ H := henergy
      linarith only [h1,h2,h3,hEH]
    have hh := tp12c_nonzero_ray_compact_normalization J u _ A hJ hA hN
    change -(2*A) ≤ tp12c_normalizedSeed I w z j J u - tp12e_W J u at hh
    linarith

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open scoped BigOperators

-- Physical specialization of the abundance assembly, with the exterior
-- numerator estimate isolated for the Gate C integration.
theorem tp12c_physical_abundance_from_exterior {ι : Type*} (I : Finset ι)
    (w z : ι → ℝ) (j : ι → ℤ) (L : ℕ) (U C rate A : ℝ)
    (hU : 0 ≤ U) (hC : 0 < C) (hr : 0 < rate)
    (he : ∀ (J : ℤ) (u : ℝ), 0 ≤ u →
      (J ∉ Finset.Icc (-(L : ℤ)) (L : ℤ) ∨ U < u) →
      0 < |(J : ℝ)| + u^2 ∧
      C * Real.exp (rate * Real.sqrt (|(J : ℝ)|+u^2)) ≤
        (∑ i ∈ I, w i *
          (tp12b_allImages (z i) (|(J : ℝ)|+u^2) (j i) J -
           tp12b_balancingImage (|(J : ℝ)|+u^2) (j i) J)) -
          (|(J : ℝ)|+u^2)) :
    ∃ N : ℕ, ∀ K : ℕ, N ≤ K →
      (∀ J u, 0 ≤ u → 0 <
        tp12e_background (tp12c_normalizedSeed I w z j) tp12e_filler K J u - tp12e_W J u) ∧
      (∀ J, IntegrableOn (fun u =>
        (tp12e_background (tp12c_normalizedSeed I w z j) tp12e_filler K J u - tp12e_W J u)⁻¹) (Ioi 0)) ∧
      Summable (fun J => ∫ u : ℝ in Ioi 0,
        (tp12e_background (tp12c_normalizedSeed I w z j) tp12e_filler K J u - tp12e_W J u)⁻¹) ∧
      (A / 8) * (∑' J : ℤ, ∫ u : ℝ in Ioi 0,
        (tp12e_background (tp12c_normalizedSeed I w z j) tp12e_filler K J u - tp12e_W J u)⁻¹) ≤ 1 := by
  let S := Finset.Icc (-(L : ℤ)) (L : ℤ)
  obtain ⟨M, hM, hm⟩ := tp12c_normalizedSeed_compact_lower I w z j
    ((L : ℝ)+U^2) (by positivity)
  obtain ⟨d, hd, hc⟩ := tp12c_physical_filler_compact_min S U hU
  have hs : ∀ J u, J ∈ S → 0 ≤ u → u ≤ U →
      -M ≤ tp12c_normalizedSeed I w z j J u - tp12e_W J u := by
    intro J u hJ hu huU
    have hj := Finset.mem_Icc.mp hJ
    have hjl : -(L : ℝ) ≤ (J : ℝ) := by exact_mod_cast hj.1
    have hjr : (J : ℝ) ≤ (L : ℝ) := by exact_mod_cast hj.2
    have ha : |(J : ℝ)| ≤ (L : ℝ) := abs_le.mpr ⟨hjl, hjr⟩
    exact hm J u hu (by nlinarith [mul_nonneg (sub_nonneg.mpr huU) (add_nonneg hU hu)])
  have hx : ∀ J u, 0 ≤ u → (J ∉ S ∨ U < u) →
      0 < tp12c_normalizedSeed I w z j J u - tp12e_W J u ∧
      (tp12c_normalizedSeed I w z j J u - tp12e_W J u)⁻¹ ≤
        C⁻¹ * (Real.sqrt (|(J : ℝ)|+u^2) *
          Real.exp (-rate * Real.sqrt (|(J : ℝ)|+u^2))) := by
    intro J u hu hout
    obtain ⟨hE, hN⟩ := he J u hu hout
    exact tp12c_exterior_ray_normalization J u _ C rate hu hE hC hN
  simpa only [tp12e_background] using
    tp12c_sufficient_abundance (tp12c_normalizedSeed I w z j) tp12e_filler
      tp12e_W S U M d C rate A hd hC hr
      (fun J => ⟨tp12c_normalizedSeed_measurable I w z j J,
        tp12e_filler_measurable J, tp12e_W_measurable J⟩)
      (fun J u hu => tp12e_filler_pos J u hu) hs hc
      (fun J u hu hout => (hx J u hu hout).1)
      (fun J u hu hout => (hx J u hu.le hout).2)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open scoped BigOperators

def tp12c_vacuumNumerator (a E : ℝ) (J : ℤ) : ℝ :=
  tp12b_allImages (-a) E 0 J -
  tp12b_allImages (1-a) E 1 J -
  tp12b_allImages (1-a) E (-1) J +
  tp12b_allImages (2-a) E 0 J

def tp12c_fullSeed {ι : Type*} (I : Finset ι)
    (n z : ι → ℝ) (j : ι → ℤ) (a : ℝ) (J : ℤ) (u : ℝ) : ℝ :=
  2 * tp12c_vacuumNumerator a (|(J : ℝ)|+u^2) J /
    Real.sqrt (2*|(J : ℝ)|+u^2) + tp12c_normalizedSeed I n z j J u

theorem tp12c_fullSeed_measurable {ι : Type*} (I : Finset ι)
    (n z : ι → ℝ) (j : ι → ℤ) (a : ℝ) (J : ℤ) :
    Measurable (tp12c_fullSeed I n z j a J) := by
  have hv : Measurable (fun u : ℝ =>
      tp12c_vacuumNumerator a (|(J : ℝ)|+u^2) J) :=
    (((tp12c_physical_atom_ray_measurable (-a) 0 J).sub
      (tp12c_physical_atom_ray_measurable (1-a) 1 J)).sub
      (tp12c_physical_atom_ray_measurable (1-a) (-1) J)).add
      (tp12c_physical_atom_ray_measurable (2-a) 0 J)
  have hd : Measurable (fun u : ℝ => Real.sqrt (2*|(J : ℝ)|+u^2)) := by fun_prop
  exact ((measurable_const.mul hv).div hd).add
    (tp12c_normalizedSeed_measurable I n z j J)

theorem tp12c_fullSeed_compact_lower {ι : Type*} (I : Finset ι)
    (n z : ι → ℝ) (j : ι → ℤ) (a H : ℝ) (hH : 0 ≤ H) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (J : ℤ) (u : ℝ), 0 ≤ u →
      |(J : ℝ)|+u^2 ≤ H →
      -M ≤ tp12c_fullSeed I n z j a J u - tp12e_W J u := by
  obtain ⟨M,hM,hm⟩ := tp12c_normalizedSeed_compact_lower I n z j H hH
  obtain ⟨B0,hB0,b0⟩ := tp12c_physical_atom_compact_bound (-a) H 0 hH
  obtain ⟨B1,hB1,b1⟩ := tp12c_physical_atom_compact_bound (1-a) H 1 hH
  obtain ⟨B2,hB2,b2⟩ := tp12c_physical_atom_compact_bound (1-a) H (-1) hH
  obtain ⟨B3,hB3,b3⟩ := tp12c_physical_atom_compact_bound (2-a) H 0 hH
  obtain ⟨D0,hD0,d0⟩ := tp12c_scalar_atom_quadratic (-a) (Real.sqrt H) 0 (Real.sqrt_nonneg H)
  obtain ⟨D1,hD1,d1⟩ := tp12c_scalar_atom_quadratic (1-a) (Real.sqrt H) 1 (Real.sqrt_nonneg H)
  obtain ⟨D2,hD2,d2⟩ := tp12c_scalar_atom_quadratic (1-a) (Real.sqrt H) (-1) (Real.sqrt_nonneg H)
  obtain ⟨D3,hD3,d3⟩ := tp12c_scalar_atom_quadratic (2-a) (Real.sqrt H) 0 (Real.sqrt_nonneg H)
  let B := B0+B1+B2+B3
  let D := D0+D1+D2+D3
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨M+2*(B+H)+2*(D+1)*Real.sqrt H, by positivity, ?_⟩
  intro J u hu hE
  have hw : 0 ≤ tp12e_W J u := by unfold tp12e_W; positivity
  have hseed := hm J u hu hE
  by_cases hj : J = 0
  · subst J
    have huH : u^2 ≤ H := by simpa using hE
    have hu' : u ≤ Real.sqrt H := by
      have hh := Real.sqrt_le_sqrt huH
      simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg hu] using hh
    have h0 := (abs_le.mp (d0 u hu hu')).1
    have h1 := (abs_le.mp (d1 u hu hu')).2
    have h2 := (abs_le.mp (d2 u hu hu')).2
    have h3 := (abs_le.mp (d3 u hu hu')).1
    have hv : -D*u^2 ≤ tp12c_vacuumNumerator a (u^2) 0 := by
      dsimp [D,tp12c_vacuumNumerator]
      linarith only [h0,h1,h2,h3]
    have hn := tp12c_scalar_compact_normalization u _ D (Real.sqrt H) hu hu' hD hv
    simp only [tp12c_fullSeed, Int.cast_zero, abs_zero, zero_add, mul_zero] 
    have hpad : 0 ≤ 2*(B+H) := by positivity
    have hsum : -M-2*(D+1)*Real.sqrt H ≤
        2*tp12c_vacuumNumerator a (u^2) 0 / Real.sqrt (u^2) +
          tp12c_normalizedSeed I n z j 0 u - tp12e_W 0 u := by
      linarith only [hn,hseed,hw]
    exact (by linarith only [hpad] : -(M+2*(B+H)+2*(D+1)*Real.sqrt H) ≤ -M-2*(D+1)*Real.sqrt H).trans hsum
  · let E := |(J : ℝ)|+u^2
    have hJ : |(J : ℝ)| ≤ E := by dsimp [E]; nlinarith [sq_nonneg u]
    have h0 := (abs_le.mp (b0 E J hJ hE)).1
    have h1 := (abs_le.mp (b1 E J hJ hE)).2
    have h2 := (abs_le.mp (b2 E J hJ hE)).2
    have h3 := (abs_le.mp (b3 E J hJ hE)).1
    have hv : -(B+H) ≤ tp12c_vacuumNumerator a E J - E := by
      dsimp [B,tp12c_vacuumNumerator]
      have hEH : E ≤ H := hE
      linarith only [h0,h1,h2,h3,hEH]
    have hn := tp12c_nonzero_ray_compact_normalization J u _ (B+H) hj
      (add_nonneg hB hH) hv
    have hd : 0 ≤ 2*(D+1)*Real.sqrt H := by positivity
    change -(2*(B+H)) ≤ 2*tp12c_vacuumNumerator a E J /
      Real.sqrt (2*|(J : ℝ)|+u^2) - tp12e_W J u at hn
    change _ ≤ 2*tp12c_vacuumNumerator a E J /
      Real.sqrt (2*|(J : ℝ)|+u^2) + tp12c_normalizedSeed I n z j J u - tp12e_W J u
    have hsum : -M-2*(B+H) ≤ 2*tp12c_vacuumNumerator a E J /
        Real.sqrt (2*|(J : ℝ)|+u^2) + tp12c_normalizedSeed I n z j J u - tp12e_W J u := by
      linarith only [hn,hseed,hw]
    exact (by linarith only [hd] : -(M+2*(B+H)+2*(D+1)*Real.sqrt H) ≤ -M-2*(B+H)).trans hsum

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open scoped BigOperators

theorem tp12c_fullSeed_exterior {ι : Type*} (I : Finset ι)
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
    ∃ T A q : ℝ, 1 ≤ T ∧ 0 < A ∧ 0 < q ∧
      ∀ (J : ℤ) (u : ℝ), 0 ≤ u → T^2 ≤ |(J : ℝ)|+u^2 →
        0 < tp12c_fullSeed I n z j a J u - tp12e_W J u ∧
        (tp12c_fullSeed I n z j a J u - tp12e_W J u)⁻¹ ≤
          A⁻¹ * (Real.sqrt (|(J : ℝ)|+u^2) *
            Real.exp (-q*Real.sqrt (|(J : ℝ)|+u^2))) := by
  let D := min ((tp12b_vacuumCoefficient (2*Real.pi*Real.sqrt a)
    (2*Real.pi*Real.sqrt (max (a-2) 0)) δ)^2) (Real.exp (-r*δ)/4)
  have hD : 0 < D := tp12b_exterior_coefficient_pos a δ r ha hδ
  have hr' : 0 < r := lt_of_le_of_lt (by positivity) hstripgap
  obtain ⟨R,hR,hdom⟩ := tp12b_physical_exterior_density I z n j a bL bR C δ r B
    ha hbL hbR hδ hC hB hBa hr hrL hrR hra hgap hstripgap hn hc₁ hc₂ hb₁ hb₂ hs hl hh
  obtain ⟨S,hS,hmargin⟩ := tp12b_ordinary_exterior_margin D r hD hr'
  refine ⟨max R S,D/Real.sqrt 2,Real.sqrt 2*r,
    hR.trans (le_max_left _ _),by positivity,by positivity,?_⟩
  intro J u hu hcut
  let E := |(J : ℝ)|+u^2
  let X := Real.sqrt (E+|(J : ℝ)|)
  let v := Real.sqrt (E-|(J : ℝ)|)
  let N := tp12c_vacuumNumerator a E J +
    ∑ i ∈ I, n i*(tp12b_allImages (z i) E (j i) J -
      tp12b_balancingImage E (j i) J)
  have hR2 : R^2 ≤ E := by
    have h := le_max_left R S
    exact (pow_le_pow_left₀ (by linarith : 0 ≤ R) h 2).trans hcut
  have hS2 : S^2 ≤ E := by
    have h := le_max_right R S
    exact (pow_le_pow_left₀ (by linarith : 0 ≤ S) h 2).trans hcut
  have hE : 0 < E := by nlinarith
  have hp : 0 ≤ E+(J : ℝ) := by dsimp [E]; linarith [neg_abs_le (J : ℝ),sq_nonneg u]
  have hm : 0 ≤ E-(J : ℝ) := by dsimp [E]; linarith [le_abs_self (J : ℝ),sq_nonneg u]
  have hx : 0 < X := Real.sqrt_pos.2 (by dsimp [E] at *; positivity)
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hsum : X^2+v^2 = 2*E := by
    dsimp [X,v]
    rw [Real.sq_sqrt (by positivity : 0 ≤ E+|(J : ℝ)|),
      Real.sq_sqrt (by dsimp [E]; nlinarith [sq_nonneg u] : 0 ≤ E-|(J : ℝ)|)]
    ring
  have hdom' : D*Real.exp (r*(X+v)) ≤ N := hdom E J hp hm hR2
  have hx' : X = Real.sqrt (2*|(J : ℝ)|+u^2) := by
    dsimp [X,E]
    congr 1
    ring
  have hw : tp12e_W J u ≤ 2*E/X := by
    rw [hx']
    unfold tp12e_W
    rfl
  have hseed : tp12c_fullSeed I n z j a J u = 2*N/X := by
    rw [hx']
    unfold tp12c_fullSeed tp12c_normalizedSeed
    dsimp [N,E]
    ring
  have h := hmargin E X v N (tp12e_W J u) hS2 hv hx hsum hdom' hw
  rw [← hseed] at h
  have hroot : 0 < Real.sqrt E := Real.sqrt_pos.2 hE
  have hden : Real.sqrt (2*E) = Real.sqrt 2*Real.sqrt E :=
    Real.sqrt_mul (by norm_num) E
  rw [hden] at h
  have hpos : 0 < D*Real.exp ((Real.sqrt 2*r)*Real.sqrt E) /
      (Real.sqrt 2*Real.sqrt E) := by positivity
  refine ⟨hpos.trans_le h,?_⟩
  have hi := one_div_le_one_div_of_le hpos h
  simp only [one_div] at hi
  apply hi.trans_eq
  change (D * Real.exp ((Real.sqrt 2*r)*Real.sqrt E) / (Real.sqrt 2*Real.sqrt E))⁻¹ =
    (D/Real.sqrt 2)⁻¹ * (Real.sqrt E * Real.exp (-(Real.sqrt 2*r)*Real.sqrt E))
  rw [show -(Real.sqrt 2*r)*Real.sqrt E = -((Real.sqrt 2*r)*Real.sqrt E) by ring, Real.exp_neg]
  field_simp [ne_of_gt hD,ne_of_gt hroot,ne_of_gt (Real.exp_pos ((Real.sqrt 2*r)*Real.sqrt E))]
  <;> ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open scoped BigOperators

theorem tp12c_fullSeed_abundance {ι : Type*} (I : Finset ι)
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
    ∃ N : ℕ, ∀ K : ℕ, N ≤ K →
      (∀ J u, 0 ≤ u → 0 <
        tp12e_background (tp12c_fullSeed I n z j a) tp12e_filler K J u - tp12e_W J u) ∧
      (∀ J, IntegrableOn (fun u =>
        (tp12e_background (tp12c_fullSeed I n z j a) tp12e_filler K J u - tp12e_W J u)⁻¹) (Ioi 0)) ∧
      Summable (fun J => ∫ u : ℝ in Ioi 0,
        (tp12e_background (tp12c_fullSeed I n z j a) tp12e_filler K J u - tp12e_W J u)⁻¹) ∧
      ((8*Real.pi^4/(3*(riemannZeta 3).re))/8) *
        (∑' J : ℤ, ∫ u : ℝ in Ioi 0,
          (tp12e_background (tp12c_fullSeed I n z j a) tp12e_filler K J u - tp12e_W J u)⁻¹) ≤ 1 := by
  obtain ⟨T,D,q,hT,hD,hq,he⟩ := tp12c_fullSeed_exterior I z n j a bL bR C δ r B
    ha hbL hbR hδ hC hB hBa hr hrL hrR hra hgap hstripgap hn hc₁ hc₂ hb₁ hb₂ hs hl hh
  obtain ⟨L,hL⟩ := exists_nat_ge (T^2)
  let S := Finset.Icc (-(L : ℤ)) (L : ℤ)
  have hU : 0 ≤ T := by linarith
  obtain ⟨M,hM,hm⟩ := tp12c_fullSeed_compact_lower I n z j a
    ((L : ℝ)+T^2) (by positivity)
  obtain ⟨d,hd,hc⟩ := tp12c_physical_filler_compact_min S T hU
  have hcompact : ∀ J u, J ∈ S → 0 ≤ u → u ≤ T →
      -M ≤ tp12c_fullSeed I n z j a J u - tp12e_W J u := by
    intro J u hJ hu huT
    have hj := Finset.mem_Icc.mp hJ
    have hjl : -(L : ℝ) ≤ (J : ℝ) := by exact_mod_cast hj.1
    have hjr : (J : ℝ) ≤ (L : ℝ) := by exact_mod_cast hj.2
    have hab : |(J : ℝ)| ≤ (L : ℝ) := abs_le.mpr ⟨hjl,hjr⟩
    exact hm J u hu (by linarith [pow_le_pow_left₀ hu huT 2])
  have hcut : ∀ (J : ℤ) (u : ℝ), 0 ≤ u → (J ∉ S ∨ T < u) →
      T^2 ≤ |(J : ℝ)|+u^2 := by
    intro J u hu hout
    rcases hout with hj | ht
    · have hab : (L : ℝ) < |(J : ℝ)| := by
        by_contra h
        have hh := abs_le.mp (le_of_not_gt h)
        apply hj
        exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hh.1,by exact_mod_cast hh.2⟩
      linarith [sq_nonneg u]
    · linarith [pow_le_pow_left₀ hU ht.le 2,abs_nonneg (J : ℝ)]
  simpa only [tp12e_background] using
    tp12c_sufficient_abundance (tp12c_fullSeed I n z j a) tp12e_filler
      tp12e_W S T M d D q (8*Real.pi^4/(3*(riemannZeta 3).re)) hd hD hq
      (fun J => ⟨tp12c_fullSeed_measurable I n z j a J,
        tp12e_filler_measurable J,tp12e_W_measurable J⟩)
      (fun J u hu => tp12e_filler_pos J u hu) hcompact hc
      (fun J u hu hout => (he J u hu (hcut J u hu hout)).1)
      (fun J u hu hout => (he J u hu.le (hcut J u hu.le hout)).2)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open scoped BigOperators

theorem tp12c_fullSeed_abundance_threshold {ι : Type*} (I : Finset ι)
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
    ∃ N : ℕ, ∀ K : ℕ, N ≤ K →
      (∀ J u, 0 ≤ u → 0 <
        tp12e_background (tp12c_fullSeed I n z j a) tp12e_filler K J u - tp12e_W J u) ∧
      (∀ J, IntegrableOn (fun u =>
        (tp12e_background (tp12c_fullSeed I n z j a) tp12e_filler K J u - tp12e_W J u)⁻¹) (Ioi 0)) ∧
      Summable (fun J => ∫ u : ℝ in Ioi 0,
        (tp12e_background (tp12c_fullSeed I n z j a) tp12e_filler K J u - tp12e_W J u)⁻¹) ∧
      ((8*Real.pi^4/(3*(riemannZeta 3).re))/8) *
        (∑' J : ℤ, ∫ u : ℝ in Ioi 0,
          (tp12e_background (tp12c_fullSeed I n z j a) tp12e_filler K J u - tp12e_W J u)⁻¹) ≤ 1 ∧
      (tp12e_thresholdDiscrete K).mass (0,0) = (K : ℝ) ∧
      (∀ p : ℤ × ℕ, p ≠ (0,0) → (tp12e_thresholdDiscrete K).mass p = 0) := by
  obtain ⟨N,hN⟩ := tp12c_fullSeed_abundance I z n j a bL bR C δ r B
    ha hbL hbR hδ hC hB hBa hr hrL hrR hra hgap hstripgap hn hc₁ hc₂ hb₁ hb₂ hs hl hh
  refine ⟨N,?_⟩
  intro K hK
  obtain ⟨hp,hi,hsum,hbound⟩ := hN K hK
  exact ⟨hp,hi,hsum,hbound,tp12e_thresholdMass_exact K,
    fun p hp => tp12e_thresholdMass_off K p hp⟩

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open scoped BigOperators

def tp12c_directBalance (u : ℝ) : ℝ :=
  if u ∈ Icc (1:ℝ) 2 then tp12b_balancingDensity u else 0

def tp12c_signedSpinMass {ι : Type*} (I : Finset ι)
    (n : ι → ℝ) (j : ι → ℤ) (J : ℤ) : ℝ :=
  (∑ i ∈ I, if j i = J then n i else 0) -
    (if J = 1 then 1 else 0) - (if J = -1 then 1 else 0) +
    (if J = 0 then 2 else 0)

def tp12c_correctedSeed {ι : Type*} (I : Finset ι)
    (n z : ι → ℝ) (j : ι → ℤ) (a : ℝ) (J : ℤ) (u : ℝ) : ℝ :=
  tp12c_fullSeed I n z j a J u +
    2*(tp12b_balancingImage (|(J : ℝ)|+u^2) 1 J +
       tp12b_balancingImage (|(J : ℝ)|+u^2) (-1) J -
       2*tp12b_balancingImage (|(J : ℝ)|+u^2) 0 J) /
      Real.sqrt (2*|(J : ℝ)|+u^2) -
    tp12c_signedSpinMass I n j J * tp12c_directBalance u

theorem tp12c_directBalance_bound (u : ℝ) :
    0 ≤ tp12c_directBalance u ∧ tp12c_directBalance u ≤ 6 := by
  unfold tp12c_directBalance
  split_ifs with h
  · refine ⟨tp12b_balancingDensity_nonneg u h,?_⟩
    unfold tp12b_balancingDensity
    have h1 : 0 ≤ u-1 := sub_nonneg.mpr h.1
    have h2 : 0 ≤ 2-u := sub_nonneg.mpr h.2
    have h3 : u-1 ≤ 1 := by linarith [h.2]
    have h4 : 2-u ≤ 1 := by linarith [h.1]
    have hh := mul_le_mul h3 h4 h2 (by norm_num : (0:ℝ) ≤ 1)
    nlinarith only [hh]
  · norm_num

theorem tp12c_directBalance_measurable : Measurable tp12c_directBalance := by
  unfold tp12c_directBalance
  apply Measurable.ite measurableSet_Icc
  · unfold tp12b_balancingDensity
    fun_prop
  · exact measurable_const

theorem tp12c_signedSpinMass_upper {ι : Type*} (I : Finset ι)
    (n : ι → ℝ) (j : ι → ℤ) (J : ℤ)
    (hn : ∀ i ∈ I, 0 ≤ n i) :
    tp12c_signedSpinMass I n j J ≤ (∑ i ∈ I, n i) + 2 := by
  have hs : (∑ i ∈ I, if j i = J then n i else 0) ≤ ∑ i ∈ I, n i := by
    apply Finset.sum_le_sum
    intro i hi
    split_ifs <;> simp_all
  have h1 : 0 ≤ (if J = 1 then (1:ℝ) else 0) := by split_ifs <;> norm_num
  have h2 : 0 ≤ (if J = -1 then (1:ℝ) else 0) := by split_ifs <;> norm_num
  have h3 : (if J = 0 then (2:ℝ) else 0) ≤ 2 := by split_ifs <;> norm_num
  unfold tp12c_signedSpinMass
  linarith

theorem tp12c_direct_subtraction_lower {ι : Type*} (I : Finset ι)
    (n : ι → ℝ) (j : ι → ℤ) (J : ℤ) (u : ℝ)
    (hn : ∀ i ∈ I, 0 ≤ n i) :
    -(6*((∑ i ∈ I, n i)+2)) ≤
      -(tp12c_signedSpinMass I n j J * tp12c_directBalance u) := by
  obtain ⟨h0,h6⟩ := tp12c_directBalance_bound u
  have hs : 0 ≤ (∑ i ∈ I, n i) + 2 := add_nonneg (Finset.sum_nonneg hn) (by norm_num)
  have h := mul_le_mul (tp12c_signedSpinMass_upper I n j J hn) h6 h0 hs
  linarith

theorem tp12c_correctedSeed_measurable {ι : Type*} (I : Finset ι)
    (n z : ι → ℝ) (j : ι → ℤ) (a : ℝ) (J : ℤ) :
    Measurable (tp12c_correctedSeed I n z j a J) := by
  have hb := ((tp12c_balancing_ray_measurable 1 J).add
    (tp12c_balancing_ray_measurable (-1) J)).sub
    ((tp12c_balancing_ray_measurable 0 J).const_mul 2)
  have hd : Measurable (fun u : ℝ => Real.sqrt (2*|(J : ℝ)|+u^2)) := by fun_prop
  exact ((tp12c_fullSeed_measurable I n z j a J).add
    ((measurable_const.mul hb).div hd)).sub
      (measurable_const.mul tp12c_directBalance_measurable)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open scoped BigOperators

def tp12c_vacBalanceConstant : ℝ :=
  96*Real.pi^2*(∑' k : ℕ, 1/((k : ℝ)+1)^2)

theorem tp12c_vacBalanceConstant_nonneg : 0 ≤ tp12c_vacBalanceConstant := by
  unfold tp12c_vacBalanceConstant
  positivity

theorem tp12c_vacBalance_normalized_bound (J : ℤ) (u : ℝ) :
    |2*(tp12b_balancingImage (|(J : ℝ)|+u^2) 1 J +
       tp12b_balancingImage (|(J : ℝ)|+u^2) (-1) J -
       2*tp12b_balancingImage (|(J : ℝ)|+u^2) 0 J) /
      Real.sqrt (2*|(J : ℝ)|+u^2)| ≤
      4*tp12c_vacBalanceConstant*Real.sqrt (|(J : ℝ)|+u^2) := by
  let E := |(J : ℝ)|+u^2
  let X := Real.sqrt (2*|(J : ℝ)|+u^2)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hp : 0 ≤ E+(J : ℝ) := by dsimp [E]; linarith [neg_abs_le (J : ℝ),sq_nonneg u]
  have hm : 0 ≤ E-(J : ℝ) := by dsimp [E]; linarith [le_abs_self (J : ℝ),sq_nonneg u]
  have h1 : 2*|tp12b_balancingImage E 1 J| ≤ tp12c_vacBalanceConstant*E := by
    have h := tp12b_balancing_integrated_physical E 1 J hp hm
    change |tp12b_balancingImage E 1 J| ≤ _ at h
    norm_num at h
    refine (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq ?_
    unfold tp12c_vacBalanceConstant
    ring
  have h0 : 3*|tp12b_balancingImage E 0 J| ≤ tp12c_vacBalanceConstant*E := by
    have h := tp12b_balancing_integrated_physical E 0 J hp hm
    change |tp12b_balancingImage E 0 J| ≤ _ at h
    norm_num at h
    refine (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq ?_
    unfold tp12c_vacBalanceConstant
    ring
  have h2 : 2*|tp12b_balancingImage E (-1) J| ≤ tp12c_vacBalanceConstant*E := by
    have h := tp12b_balancing_integrated_physical E (-1) J hp hm
    change |tp12b_balancingImage E (-1) J| ≤ _ at h
    norm_num at h
    refine (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq ?_
    unfold tp12c_vacBalanceConstant
    ring
  change |2*(tp12b_balancingImage E 1 J+tp12b_balancingImage E (-1) J-
    2*tp12b_balancingImage E 0 J)/X| ≤ _
  have hx : Real.sqrt E ≤ X := Real.sqrt_le_sqrt (by dsimp [E]; linarith [abs_nonneg (J : ℝ)])
  by_cases hz : X = 0
  · rw [hz,div_zero,abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) tp12c_vacBalanceConstant_nonneg) (Real.sqrt_nonneg _)
  · have hxpos : 0 < X := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz)
    rw [abs_div,abs_of_pos hxpos,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    apply (div_le_iff₀ hxpos).2
    have hb : |tp12b_balancingImage E 1 J+tp12b_balancingImage E (-1) J-
        2*tp12b_balancingImage E 0 J| ≤ |tp12b_balancingImage E 1 J| +
        |tp12b_balancingImage E (-1) J| + 2*|tp12b_balancingImage E 0 J| := by
      rw [abs_le]
      constructor <;> linarith [neg_abs_le (tp12b_balancingImage E 1 J),
        le_abs_self (tp12b_balancingImage E 1 J),
        neg_abs_le (tp12b_balancingImage E (-1) J),
        le_abs_self (tp12b_balancingImage E (-1) J),
        neg_abs_le (tp12b_balancingImage E 0 J),
        le_abs_self (tp12b_balancingImage E 0 J)]
    have hcE : 0 ≤ tp12c_vacBalanceConstant*E := mul_nonneg tp12c_vacBalanceConstant_nonneg hE
    have hh := mul_le_mul_of_nonneg_left hx (show 0 ≤ 4*tp12c_vacBalanceConstant*Real.sqrt E by
      exact mul_nonneg (mul_nonneg (by norm_num) tp12c_vacBalanceConstant_nonneg) (Real.sqrt_nonneg _))
    have hsq := Real.sq_sqrt hE
    change _ ≤ 4*tp12c_vacBalanceConstant*Real.sqrt E*X
    calc
      _ ≤ 4*tp12c_vacBalanceConstant*E := by linarith only [hb,h0,h1,h2,hcE]
      _ ≤ _ := by nlinarith only [hh, congrArg (fun x : ℝ => 4*tp12c_vacBalanceConstant*x) hsq]

theorem tp12c_correctedSeed_compact_lower {ι : Type*} (I : Finset ι)
    (n z : ι → ℝ) (j : ι → ℤ) (a H : ℝ) (hH : 0 ≤ H)
    (hn : ∀ i ∈ I, 0 ≤ n i) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (J : ℤ) (u : ℝ), 0 ≤ u →
      |(J : ℝ)|+u^2 ≤ H →
      -M ≤ tp12c_correctedSeed I n z j a J u - tp12e_W J u := by
  obtain ⟨M,hM,hm⟩ := tp12c_fullSeed_compact_lower I n z j a H hH
  have hc := tp12c_vacBalanceConstant_nonneg
  have hs : 0 ≤ ∑ i ∈ I, n i := Finset.sum_nonneg hn
  refine ⟨M+4*tp12c_vacBalanceConstant*Real.sqrt H+6*((∑ i ∈ I,n i)+2),by positivity,?_⟩
  intro J u hu hcut
  have h1 := hm J u hu hcut
  have h2 := tp12c_vacBalance_normalized_bound J u
  have h3 := tp12c_direct_subtraction_lower I n j J u hn
  have h4 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcut)
    (show 0 ≤ 4*tp12c_vacBalanceConstant by positivity)
  unfold tp12c_correctedSeed
  have h5 := (abs_le.mp h2).1
  linarith

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open scoped BigOperators

theorem tp12c_correctedSeed_exterior {ι : Type*} (I : Finset ι)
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
    ∃ T A q : ℝ, 1 ≤ T ∧ 0 < A ∧ 0 < q ∧
      ∀ (J : ℤ) (u : ℝ), 0 ≤ u → T^2 ≤ |(J : ℝ)|+u^2 →
        0 < tp12c_correctedSeed I n z j a J u - tp12e_W J u ∧
        (tp12c_correctedSeed I n z j a J u - tp12e_W J u)⁻¹ ≤
          A⁻¹ * (Real.sqrt (|(J : ℝ)|+u^2) *
            Real.exp (-q*Real.sqrt (|(J : ℝ)|+u^2))) := by
  obtain ⟨R,D,q,hR,hD,hq,he⟩ := tp12c_fullSeed_exterior I z n j a bL bR C δ r B
    ha hbL hbR hδ hC hB hBa hr hrL hrR hra hgap hstripgap hn hc₁ hc₂ hb₁ hb₂ hs hl hh
  let P := 4*tp12c_vacBalanceConstant + 6*((∑ i ∈ I,n i)+2)
  have hc := tp12c_vacBalanceConstant_nonneg
  have hn' : 0 ≤ ∑ i ∈ I,n i := Finset.sum_nonneg hn
  have hP : 0 ≤ P := by dsimp [P]; positivity
  let T := max R (12*P/(D*q^3))
  refine ⟨T,D/2,q,hR.trans (le_max_left _ _),by positivity,hq,?_⟩
  intro J u hu hcut
  let E := |(J : ℝ)|+u^2
  let x := Real.sqrt E
  have hT : 1 ≤ T := hR.trans (le_max_left _ _)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hxs : x^2 = E := Real.sq_sqrt hE
  have hTx : T ≤ x := by
    by_contra h
    have hh := mul_pos (sub_pos.mpr (lt_of_not_ge h)) (show 0 < T+x by linarith)
    change T^2 ≤ E at hcut
    nlinarith only [hh,hxs,hcut]
  have hx : 0 < x := by linarith
  have hx1 : 1 ≤ x := hT.trans hTx
  have hRx : R ≤ x := (le_max_left _ _).trans hTx
  have hRcut : R^2 ≤ E := by
    rw [← hxs]
    exact pow_le_pow_left₀ (by linarith) hRx 2
  obtain ⟨hpos,hinv⟩ := he J u hu hRcut
  let L := tp12c_fullSeed I n z j a J u - tp12e_W J u
  have hL : 0 < L := hpos
  have hi : L⁻¹ ≤ (x*Real.exp (-q*x))/D := by
    change L⁻¹ ≤ D⁻¹*(x*Real.exp (-q*x)) at hinv
    simpa only [div_eq_mul_inv,mul_comm] using hinv
  have hexpos : 0 < Real.exp (q*x) := Real.exp_pos _
  have hmain : D*Real.exp (q*x)/x ≤ L := by
    have hh := (le_div_iff₀ hD).mp hi
    rw [show -q*x = -(q*x) by ring,Real.exp_neg] at hh
    have hhh := mul_le_mul_of_nonneg_right hh (show 0 ≤ L*Real.exp (q*x) by positivity)
    have hcancel : L⁻¹*D*(L*Real.exp (q*x)) = D*Real.exp (q*x) := by
      field_simp [ne_of_gt hL] <;> ring
    have hcancel' : x*(Real.exp (q*x))⁻¹*(L*Real.exp (q*x)) = x*L := by
      field_simp [ne_of_gt hexpos] <;> ring
    rw [hcancel,hcancel'] at hhh
    exact (div_le_iff₀ hx).2 (by linarith)
  have hbig : 12*P ≤ D*q^3*x := by
    have hh := (le_max_right R (12*P/(D*q^3))).trans hTx
    exact ((div_le_iff₀ (by positivity : 0 < D*q^3)).mp hh).trans_eq (by ring)
  have hpow := Real.pow_div_factorial_le_exp (q*x) (by positivity) 3
  norm_num at hpow
  have hpoly : P*x ≤ D*Real.exp (q*x)/x/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).2
    apply (le_div_iff₀ hx).2
    have h1 := mul_le_mul_of_nonneg_right hbig (sq_nonneg x)
    have h2 := mul_le_mul_of_nonneg_left hpow hD.le
    nlinarith only [h1,h2]
  have hv := (abs_le.mp (tp12c_vacBalance_normalized_bound J u)).1
  have hd := tp12c_direct_subtraction_lower I n j J u hn
  have hconst := mul_le_mul_of_nonneg_left hx1 (show 0 ≤ 6*((∑ i ∈ I,n i)+2) by positivity)
  have hcorr : D*Real.exp (q*x)/x/2 ≤
      tp12c_correctedSeed I n z j a J u - tp12e_W J u := by
    unfold tp12c_correctedSeed
    change -(4*tp12c_vacBalanceConstant*x) ≤ _ at hv
    dsimp [P] at hpoly
    change (6*((∑ i ∈ I,n i)+2))*1 ≤ _ at hconst
    dsimp [L] at hmain
    linarith
  have hpp : 0 < D*Real.exp (q*x)/x/2 := by positivity
  refine ⟨hpp.trans_le hcorr,?_⟩
  have hh := one_div_le_one_div_of_le hpp hcorr
  simp only [one_div] at hh
  apply hh.trans_eq
  change (D*Real.exp (q*x)/x/2)⁻¹ = (D/2)⁻¹*(x*Real.exp (-q*x))
  rw [show -q*x = -(q*x) by ring,Real.exp_neg]
  field_simp [ne_of_gt hD,ne_of_gt hx,ne_of_gt hexpos] <;> ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open scoped BigOperators

theorem tp12c_correctedSeed_abundance {ι : Type*} (I : Finset ι)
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
    ∃ N : ℕ, ∀ K : ℕ, N ≤ K →
      (∀ J u, 0 ≤ u → 0 <
        tp12e_background (tp12c_correctedSeed I n z j a) tp12e_filler K J u - tp12e_W J u) ∧
      (∀ J, IntegrableOn (fun u =>
        (tp12e_background (tp12c_correctedSeed I n z j a) tp12e_filler K J u - tp12e_W J u)⁻¹) (Ioi 0)) ∧
      Summable (fun J => ∫ u : ℝ in Ioi 0,
        (tp12e_background (tp12c_correctedSeed I n z j a) tp12e_filler K J u - tp12e_W J u)⁻¹) ∧
      ((8*Real.pi^4/(3*(riemannZeta 3).re))/8) *
        (∑' J : ℤ, ∫ u : ℝ in Ioi 0,
          (tp12e_background (tp12c_correctedSeed I n z j a) tp12e_filler K J u - tp12e_W J u)⁻¹) ≤ 1 := by
  obtain ⟨T,D,q,hT,hD,hq,he⟩ := tp12c_correctedSeed_exterior I z n j a bL bR C δ r B
    ha hbL hbR hδ hC hB hBa hr hrL hrR hra hgap hstripgap hn hc₁ hc₂ hb₁ hb₂ hs hl hh
  obtain ⟨L,hL⟩ := exists_nat_ge (T^2)
  let S := Finset.Icc (-(L : ℤ)) (L : ℤ)
  have hU : 0 ≤ T := by linarith
  obtain ⟨M,hM,hm⟩ := tp12c_correctedSeed_compact_lower I n z j a
    ((L : ℝ)+T^2) (by positivity) hn
  obtain ⟨d,hd,hc⟩ := tp12c_physical_filler_compact_min S T hU
  have hcompact : ∀ J u, J ∈ S → 0 ≤ u → u ≤ T →
      -M ≤ tp12c_correctedSeed I n z j a J u - tp12e_W J u := by
    intro J u hJ hu huT
    have hj := Finset.mem_Icc.mp hJ
    have hjl : -(L : ℝ) ≤ (J : ℝ) := by exact_mod_cast hj.1
    have hjr : (J : ℝ) ≤ (L : ℝ) := by exact_mod_cast hj.2
    have hab : |(J : ℝ)| ≤ (L : ℝ) := abs_le.mpr ⟨hjl,hjr⟩
    exact hm J u hu (by linarith [pow_le_pow_left₀ hu huT 2])
  have hcut : ∀ (J : ℤ) (u : ℝ), 0 ≤ u → (J ∉ S ∨ T < u) →
      T^2 ≤ |(J : ℝ)|+u^2 := by
    intro J u hu hout
    rcases hout with hj | ht
    · have hab : (L : ℝ) < |(J : ℝ)| := by
        by_contra h
        have hh := abs_le.mp (le_of_not_gt h)
        apply hj
        exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hh.1,by exact_mod_cast hh.2⟩
      linarith [sq_nonneg u]
    · linarith [pow_le_pow_left₀ hU ht.le 2,abs_nonneg (J : ℝ)]
  simpa only [tp12e_background] using
    tp12c_sufficient_abundance (tp12c_correctedSeed I n z j a) tp12e_filler
      tp12e_W S T M d D q (8*Real.pi^4/(3*(riemannZeta 3).re)) hd hD hq
      (fun J => ⟨tp12c_correctedSeed_measurable I n z j a J,
        tp12e_filler_measurable J,tp12e_W_measurable J⟩)
      (fun J u hu => tp12e_filler_pos J u hu) hcompact hc
      (fun J u hu hout => (he J u hu (hcut J u hu hout)).1)
      (fun J u hu hout => (he J u hu.le (hcut J u hu.le hout)).2)

theorem tp12c_correctedSeed_abundance_threshold {ι : Type*} (I : Finset ι)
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
    ∃ N : ℕ, ∀ K : ℕ, N ≤ K →
      (∀ J u, 0 ≤ u → 0 <
        tp12e_background (tp12c_correctedSeed I n z j a) tp12e_filler K J u - tp12e_W J u) ∧
      (∀ J, IntegrableOn (fun u =>
        (tp12e_background (tp12c_correctedSeed I n z j a) tp12e_filler K J u - tp12e_W J u)⁻¹) (Ioi 0)) ∧
      Summable (fun J => ∫ u : ℝ in Ioi 0,
        (tp12e_background (tp12c_correctedSeed I n z j a) tp12e_filler K J u - tp12e_W J u)⁻¹) ∧
      ((8*Real.pi^4/(3*(riemannZeta 3).re))/8) *
        (∑' J : ℤ, ∫ u : ℝ in Ioi 0,
          (tp12e_background (tp12c_correctedSeed I n z j a) tp12e_filler K J u - tp12e_W J u)⁻¹) ≤ 1 ∧
      (tp12e_thresholdDiscrete K).mass (0,0) = (K : ℝ) ∧
      (∀ p : ℤ × ℕ, p ≠ (0,0) → (tp12e_thresholdDiscrete K).mass p = 0) := by
  obtain ⟨N,hN⟩ := tp12c_correctedSeed_abundance I z n j a bL bR C δ r B
    ha hbL hbR hδ hC hB hBa hr hrL hrR hra hgap hstripgap hn hc₁ hc₂ hb₁ hb₂ hs hl hh
  refine ⟨N,?_⟩
  intro K hK
  obtain ⟨hp,hi,hsum,hbound⟩ := hN K hK
  exact ⟨hp,hi,hsum,hbound,tp12e_thresholdMass_exact K,
    fun p hp => tp12e_thresholdMass_off K p hp⟩

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open scoped BigOperators

theorem tp12c_gateD_combined_certificate {ι : Type*} (I : Finset ι) (S : TP11SignedDiscrete)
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
    ∃ N : ℕ, ∀ K : ℕ, N ≤ K →
      (∀ J u, 0 ≤ u → 0 <
        tp12e_background (tp12c_correctedSeed I n z j a) tp12e_filler K J u - tp12e_W J u) ∧
      (∀ J, IntegrableOn (fun u =>
        (tp12e_background (tp12c_correctedSeed I n z j a) tp12e_filler K J u - tp12e_W J u)⁻¹) (Ioi 0)) ∧
      Summable (fun J => ∫ u : ℝ in Ioi 0,
        (tp12e_background (tp12c_correctedSeed I n z j a) tp12e_filler K J u - tp12e_W J u)⁻¹) ∧
      ((8*Real.pi^4/(3*(riemannZeta 3).re))/8) *
        (∑' J : ℤ, ∫ u : ℝ in Ioi 0,
          (tp12e_background (tp12c_correctedSeed I n z j a) tp12e_filler K J u - tp12e_W J u)⁻¹) ≤ 1 ∧
      tp12e_combinedEnergy S (0,0) = 0 ∧
      tp12e_combinedMass S K (0,0) = (K : ℝ) ∧
      (∀ j : ℤ, j ≠ 0 → tp12e_combinedMass S K (j,0) = 0) := by
  obtain ⟨N,hN⟩ := tp12c_correctedSeed_abundance I z n j a bL bR C δ r B
    ha hbL hbR hδ hC hB hBa hr hrL hrR hra hgap hstripgap hn hc₁ hc₂ hb₁ hb₂ hs hl hh
  refine ⟨N,?_⟩
  intro K hK
  obtain ⟨hp,hi,hsum,hbound⟩ := hN K hK
  obtain ⟨he,hm⟩ := tp12e_combined_threshold_exact S K
  exact ⟨hp,hi,hsum,hbound,he,hm,fun j hj => tp12e_combined_other_zero S K j hj⟩

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open scoped BigOperators

theorem tp12c_gateD_preservation_certificate {ι : Type*} (I : Finset ι) (S : TP11SignedDiscrete)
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
    ∃ N : ℕ, ∀ K : ℕ, N ≤ K →
      (∀ J u, 0 ≤ u → 0 <
        tp12e_background (tp12c_correctedSeed I n z j a) tp12e_filler K J u - tp12e_W J u) ∧
      (∀ J, IntegrableOn (fun u =>
        (tp12e_background (tp12c_correctedSeed I n z j a) tp12e_filler K J u - tp12e_W J u)⁻¹) (Ioi 0)) ∧
      Summable (fun J => ∫ u : ℝ in Ioi 0,
        (tp12e_background (tp12c_correctedSeed I n z j a) tp12e_filler K J u - tp12e_W J u)⁻¹) ∧
      ((8*Real.pi^4/(3*(riemannZeta 3).re))/8) *
        (∑' J : ℤ, ∫ u : ℝ in Ioi 0,
          (tp12e_background (tp12c_correctedSeed I n z j a) tp12e_filler K J u - tp12e_W J u)⁻¹) ≤ 1 ∧
      tp12e_combinedEnergy S (0,0) = 0 ∧
      tp12e_combinedMass S K (0,0) = (K : ℝ) ∧
      (∀ j : ℤ, j ≠ 0 → tp12e_combinedMass S K (j,0) = 0) ∧
      (∀ j : ℤ, ∀ k : ℕ, (tp12e_combinedDiscrete S K).energy (j,k+1) = S.energy (j,k) ∧
        (tp12e_combinedDiscrete S K).mass (j,k+1) = S.mass (j,k)) ∧
      (∀ b : ℝ, 0 < b → Summable (fun p : ℤ × ℕ =>
        |(tp12e_combinedDiscrete S K).mass p| * Real.exp (-b*(tp12e_combinedDiscrete S K).energy p))) := by
  obtain ⟨N,hN⟩ := tp12c_gateD_combined_certificate I S z n j a bL bR C δ r B
    ha hbL hbR hδ hC hB hBa hr hrL hrR hra hgap hstripgap hn hc₁ hc₂ hb₁ hb₂ hs hl hh
  refine ⟨N,?_⟩
  intro K hK
  obtain ⟨hp,hi,hsum,hbound,he,hm,hzero⟩ := hN K hK
  exact ⟨hp,hi,hsum,hbound,he,hm,hzero,
    fun j k => tp12e_combined_seed_exact S K j k,
    (tp12e_combinedDiscrete S K).thermal⟩

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open scoped BigOperators

-- Finite physical seed, with four reserved vacuum slots and primary slots.
def tp12c_seedEnergy (a : ℝ) (z : ℕ → ℝ) (p : ℤ × ℕ) : ℝ :=
  match p.2 with
  | 0 => -a
  | 1 => 1-a
  | 2 => 1-a
  | 3 => 2-a
  | k+4 => z k

def tp12c_seedMass (I : Finset ℕ) (n : ℕ → ℝ) (j : ℕ → ℤ)
    (p : ℤ × ℕ) : ℝ :=
  match p.2 with
  | 0 => if p.1 = 0 then 1 else 0
  | 1 => if p.1 = 1 then -1 else 0
  | 2 => if p.1 = -1 then -1 else 0
  | 3 => if p.1 = 0 then 1 else 0
  | k+4 => if k ∈ I ∧ p.1 = j k then n k else 0

theorem tp12c_seed_primary_exact (I : Finset ℕ) (a : ℝ)
    (z n : ℕ → ℝ) (j : ℕ → ℤ) (k : ℕ) (hk : k ∈ I) :
    tp12c_seedEnergy a z (j k,k+4) = z k ∧
    tp12c_seedMass I n j (j k,k+4) = n k := by
  simp [tp12c_seedEnergy,tp12c_seedMass,hk]

theorem tp12c_seed_thermal (I : Finset ℕ) (a : ℝ)
    (z n : ℕ → ℝ) (j : ℕ → ℤ) (b : ℝ) :
    Summable (fun p : ℤ × ℕ => |tp12c_seedMass I n j p| *
      Real.exp (-b*tp12c_seedEnergy a z p)) := by
  classical
  let F : Finset (ℤ × ℕ) :=
    {(0,0),(1,1),(-1,2),(0,3)} ∪ I.image (fun k => (j k,k+4))
  apply summable_of_ne_finset_zero (s := F)
  intro p hp
  rcases p with ⟨J,k⟩
  have hz : tp12c_seedMass I n j (J,k) = 0 := by
    rcases k with _ | k
    · have h : J ≠ 0 := by
        intro h
        subst J
        apply hp
        simp [F]
      simp [tp12c_seedMass,h]
    rcases k with _ | k
    · have h : J ≠ 1 := by
        intro h
        subst J
        apply hp
        simp [F]
      simp [tp12c_seedMass,h]
    rcases k with _ | k
    · have h : J ≠ -1 := by
        intro h
        subst J
        apply hp
        simp [F]
      simp [tp12c_seedMass,h]
    rcases k with _ | k
    · have h : J ≠ 0 := by
        intro h
        subst J
        apply hp
        simp [F]
      simp [tp12c_seedMass,h]
    · have h : ¬ (k ∈ I ∧ J = j k) := by
        rintro ⟨hk,rfl⟩
        apply hp
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨k,hk,rfl⟩
      simp [tp12c_seedMass,h]
  rw [hz,abs_zero,zero_mul]

def tp12c_physicalSeedDiscrete (I : Finset ℕ) (a : ℝ)
    (z n : ℕ → ℝ) (j : ℕ → ℤ) : TP11SignedDiscrete where
  energy := tp12c_seedEnergy a z
  mass := tp12c_seedMass I n j
  thermal := fun b _ => tp12c_seed_thermal I a z n j b

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open scoped BigOperators

theorem tp12c_gateD_physical_certificate (I : Finset ℕ)
    (z n : ℕ → ℝ) (j : ℕ → ℤ) (a bL bR C δ r B : ℝ)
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
    ∃ N : ℕ, ∀ K : ℕ, N ≤ K →
      (∀ J u, 0 ≤ u → 0 <
        tp12e_background (tp12c_correctedSeed I n z j a) tp12e_filler K J u - tp12e_W J u) ∧
      (∀ J, IntegrableOn (fun u =>
        (tp12e_background (tp12c_correctedSeed I n z j a) tp12e_filler K J u - tp12e_W J u)⁻¹) (Ioi 0)) ∧
      Summable (fun J => ∫ u : ℝ in Ioi 0,
        (tp12e_background (tp12c_correctedSeed I n z j a) tp12e_filler K J u - tp12e_W J u)⁻¹) ∧
      ((8*Real.pi^4/(3*(riemannZeta 3).re))/8) *
        (∑' J : ℤ, ∫ u : ℝ in Ioi 0,
          (tp12e_background (tp12c_correctedSeed I n z j a) tp12e_filler K J u - tp12e_W J u)⁻¹) ≤ 1 ∧
      tp12e_combinedEnergy (tp12c_physicalSeedDiscrete I a z n j) (0,0) = 0 ∧
      tp12e_combinedMass (tp12c_physicalSeedDiscrete I a z n j) K (0,0) = (K : ℝ) ∧
      (∀ J : ℤ, J ≠ 0 → tp12e_combinedMass (tp12c_physicalSeedDiscrete I a z n j) K (J,0) = 0) ∧
      (∀ J : ℤ, ∀ k : ℕ, (tp12e_combinedDiscrete (tp12c_physicalSeedDiscrete I a z n j) K).energy (J,k+1) = (tp12c_physicalSeedDiscrete I a z n j).energy (J,k) ∧
        (tp12e_combinedDiscrete (tp12c_physicalSeedDiscrete I a z n j) K).mass (J,k+1) = (tp12c_physicalSeedDiscrete I a z n j).mass (J,k)) ∧
      (∀ b : ℝ, 0 < b → Summable (fun p : ℤ × ℕ =>
        |(tp12e_combinedDiscrete (tp12c_physicalSeedDiscrete I a z n j) K).mass p| * Real.exp (-b*(tp12e_combinedDiscrete (tp12c_physicalSeedDiscrete I a z n j) K).energy p))) := by
  exact tp12c_gateD_preservation_certificate I (tp12c_physicalSeedDiscrete I a z n j)
    z n j a bL bR C δ r B
    ha hbL hbR hδ hC hB hBa hr hrL hrR hra hgap hstripgap hn hc₁ hc₂ hb₁ hb₂ hs hl hh

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12c_physical_primary_preserved (I : Finset ℕ) (a : ℝ)
    (z n : ℕ → ℝ) (j : ℕ → ℤ) (K k : ℕ) (hk : k ∈ I) :
    (tp12e_combinedDiscrete (tp12c_physicalSeedDiscrete I a z n j) K).energy
      (j k,(k+4)+1) = z k ∧
    (tp12e_combinedDiscrete (tp12c_physicalSeedDiscrete I a z n j) K).mass
      (j k,(k+4)+1) = n k := by
  obtain ⟨he,hm⟩ := tp12e_combined_seed_exact
    (tp12c_physicalSeedDiscrete I a z n j) K (j k) (k+4)
  obtain ⟨he',hm'⟩ := tp12c_seed_primary_exact I a z n j k hk
  exact ⟨he.trans he',hm.trans hm'⟩

theorem tp12c_physical_vacuum_preserved (I : Finset ℕ) (a : ℝ)
    (z n : ℕ → ℝ) (j : ℕ → ℤ) (K : ℕ) :
    let S := tp12e_combinedDiscrete (tp12c_physicalSeedDiscrete I a z n j) K
    S.energy (0,1) = -a ∧ S.mass (0,1) = 1 ∧
    S.energy (1,2) = 1-a ∧ S.mass (1,2) = -1 ∧
    S.energy (-1,3) = 1-a ∧ S.mass (-1,3) = -1 ∧
    S.energy (0,4) = 2-a ∧ S.mass (0,4) = 1 := by
  norm_num [tp12e_combinedDiscrete,tp12e_combinedEnergy,tp12e_combinedMass,
    tp12c_physicalSeedDiscrete,tp12c_seedEnergy,tp12c_seedMass]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open scoped BigOperators

theorem tp12b_primary_sum_strip_general {ι : Type*} (I : Finset ι)
    (i₀ : ι) (hi : i₀ ∈ I) (z w n : ι → ℝ) (b X v C : ℝ)
    (hn : ∀ i ∈ I, 0 ≤ n i) (hn₀ : 1 ≤ n i₀)
    (hb : 0 < b) (hX : 0 ≤ X) (hv : 0 ≤ v) (hC : 0 ≤ C)
    (hw : ∀ i ∈ I, |w i| ≤ C)
    (hs : 2*Real.pi*Real.sqrt C*v ≤ Real.pi/3)
    (hz₀ : z i₀ = -b) :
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
    have hq := (tp12b_physical_chiral_strip_bounds (w i₀) v C hv hC (hw i₀ hi) hs).1
    rw [tp12b_physical_chiral_negative b X hb hX]
    exact tp12b_light_first_image_lower (2*Real.pi*Real.sqrt b) X _ hq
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

theorem tp12b_strip_uniform_primary_general {ι : Type*} (I : Finset ι)
    (i₀ : ι) (hi : i₀ ∈ I) (z w n : ι → ℝ)
    (a b X v C δ r : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hX : 0 ≤ X) (hv : 0 ≤ v)
    (hC : 0 ≤ C) (hδ : v ≤ δ)
    (hr : 0 ≤ r) (hrb : r ≤ 2*Real.pi*Real.sqrt b)
    (hn : ∀ i ∈ I, 0 ≤ n i) (hn₀ : 1 ≤ n i₀)
    (hw : ∀ i ∈ I, |w i| ≤ C)
    (hs : 2*Real.pi*Real.sqrt C*δ ≤ Real.pi/3)
    (hz₀ : z i₀ = -b) :
    Real.exp (-r*δ)/2 * Real.exp (r*(X+v)) -
      (2*(Real.exp (2*Real.pi*Real.sqrt C*δ)+1))*(∑ i ∈ I, n i) ≤
    tp12b_physicalVacuumFirst a X v +
      ∑ i ∈ I, n i * tp12b_primaryFirst (z i) (w i) X v := by
  have hfreq : 2*Real.pi*Real.sqrt C*v ≤ 2*Real.pi*Real.sqrt C*δ :=
    mul_le_mul_of_nonneg_left hδ (by positivity)
  have hp := tp12b_primary_sum_strip_general I i₀ hi z w n b X v C hn hn₀ hb hX hv hC hw
    (hfreq.trans hs) hz₀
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

theorem tp12b_physical_exterior_assembled_general {ι : Type*} (I : Finset ι)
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
    (hz₀ : z i₀ = -b)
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
  · have hp := tp12b_strip_uniform_primary_general I i₀ hi z w n a b X v C δ r
      ha hb hX hv hC (le_of_lt (lt_of_not_ge hvδ)) hr hrb hn hn₀ hw hs hz₀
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

theorem tp12b_select_light_oriented_general {ι : Type*} (I : Finset ι)
    (z n : ι → ℝ) (j : ι → ℤ) (J : ℤ) (bL bR : ℝ)
    (hL : ∃ i ∈ I, 1 ≤ n i ∧ z i+(j i : ℝ) = -bL)
    (hR : ∃ i ∈ I, 1 ≤ n i ∧ z i-(j i : ℝ) = -bR) :
    ∃ i ∈ I, 1 ≤ n i ∧
      tp12b_orientedLarge (z i) (j i) J = -(if 0 ≤ J then bL else bR) := by
  by_cases h : 0 ≤ J
  · obtain ⟨i, hi, hn, hz⟩ := hL
    exact ⟨i, hi, hn, by simpa [tp12b_orientedLarge, h] using hz⟩
  · obtain ⟨i, hi, hn, hz⟩ := hR
    exact ⟨i, hi, hn, by simpa [tp12b_orientedLarge, h] using hz⟩

theorem tp12b_uniform_exterior_oriented_general {ι : Type*} (I : Finset ι)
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
    (hl : ∃ i ∈ I, 1 ≤ n i ∧ z i+(j i : ℝ) = -bL)
    (hh : ∃ i ∈ I, 1 ≤ n i ∧ z i-(j i : ℝ) = -bR)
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
  obtain ⟨i,hi,hiN,hiz⟩ := tp12b_select_light_oriented_general I z n j J bL bR hl hh
  have hb : 0 < (if 0 ≤ J then bL else bR) := by split_ifs <;> assumption
  have hrb : r ≤ 2*Real.pi*Real.sqrt (if 0 ≤ J then bL else bR) := by
    split_ifs <;> assumption
  exact tp12b_physical_exterior_assembled_general I i hi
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
    hs hiz hcoord.2.2.1 hcoord.2.2.2.1 hK hM hH hQ
    hcut'.1 hcut'.2.1 hcut'.2.2

theorem tp12b_physical_exterior_density_general {ι : Type*} (I : Finset ι)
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
    (hl : ∃ i ∈ I, 1 ≤ n i ∧ z i+(j i : ℝ) = -bL)
    (hh : ∃ i ∈ I, 1 ≤ n i ∧ z i-(j i : ℝ) = -bR) :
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
  obtain ⟨R,hR,hmain⟩ := tp12b_uniform_exterior_oriented_general I z n j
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

theorem tp12c_fullSeed_exterior_general {ι : Type*} (I : Finset ι)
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
    (hl : ∃ i ∈ I, 1 ≤ n i ∧ z i+(j i : ℝ) = -bL)
    (hh : ∃ i ∈ I, 1 ≤ n i ∧ z i-(j i : ℝ) = -bR) :
    ∃ T A q : ℝ, 1 ≤ T ∧ 0 < A ∧ 0 < q ∧
      ∀ (J : ℤ) (u : ℝ), 0 ≤ u → T^2 ≤ |(J : ℝ)|+u^2 →
        0 < tp12c_fullSeed I n z j a J u - tp12e_W J u ∧
        (tp12c_fullSeed I n z j a J u - tp12e_W J u)⁻¹ ≤
          A⁻¹ * (Real.sqrt (|(J : ℝ)|+u^2) *
            Real.exp (-q*Real.sqrt (|(J : ℝ)|+u^2))) := by
  let D := min ((tp12b_vacuumCoefficient (2*Real.pi*Real.sqrt a)
    (2*Real.pi*Real.sqrt (max (a-2) 0)) δ)^2) (Real.exp (-r*δ)/4)
  have hD : 0 < D := tp12b_exterior_coefficient_pos a δ r ha hδ
  have hr' : 0 < r := lt_of_le_of_lt (by positivity) hstripgap
  obtain ⟨R,hR,hdom⟩ := tp12b_physical_exterior_density_general I z n j a bL bR C δ r B
    ha hbL hbR hδ hC hB hBa hr hrL hrR hra hgap hstripgap hn hc₁ hc₂ hb₁ hb₂ hs hl hh
  obtain ⟨S,hS,hmargin⟩ := tp12b_ordinary_exterior_margin D r hD hr'
  refine ⟨max R S,D/Real.sqrt 2,Real.sqrt 2*r,
    hR.trans (le_max_left _ _),by positivity,by positivity,?_⟩
  intro J u hu hcut
  let E := |(J : ℝ)|+u^2
  let X := Real.sqrt (E+|(J : ℝ)|)
  let v := Real.sqrt (E-|(J : ℝ)|)
  let N := tp12c_vacuumNumerator a E J +
    ∑ i ∈ I, n i*(tp12b_allImages (z i) E (j i) J -
      tp12b_balancingImage E (j i) J)
  have hR2 : R^2 ≤ E := by
    have h := le_max_left R S
    exact (pow_le_pow_left₀ (by linarith : 0 ≤ R) h 2).trans hcut
  have hS2 : S^2 ≤ E := by
    have h := le_max_right R S
    exact (pow_le_pow_left₀ (by linarith : 0 ≤ S) h 2).trans hcut
  have hE : 0 < E := by nlinarith
  have hp : 0 ≤ E+(J : ℝ) := by dsimp [E]; linarith [neg_abs_le (J : ℝ),sq_nonneg u]
  have hm : 0 ≤ E-(J : ℝ) := by dsimp [E]; linarith [le_abs_self (J : ℝ),sq_nonneg u]
  have hx : 0 < X := Real.sqrt_pos.2 (by dsimp [E] at *; positivity)
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hsum : X^2+v^2 = 2*E := by
    dsimp [X,v]
    rw [Real.sq_sqrt (by positivity : 0 ≤ E+|(J : ℝ)|),
      Real.sq_sqrt (by dsimp [E]; nlinarith [sq_nonneg u] : 0 ≤ E-|(J : ℝ)|)]
    ring
  have hdom' : D*Real.exp (r*(X+v)) ≤ N := hdom E J hp hm hR2
  have hx' : X = Real.sqrt (2*|(J : ℝ)|+u^2) := by
    dsimp [X,E]
    congr 1
    ring
  have hw : tp12e_W J u ≤ 2*E/X := by
    rw [hx']
    unfold tp12e_W
    rfl
  have hseed : tp12c_fullSeed I n z j a J u = 2*N/X := by
    rw [hx']
    unfold tp12c_fullSeed tp12c_normalizedSeed
    dsimp [N,E]
    ring
  have h := hmargin E X v N (tp12e_W J u) hS2 hv hx hsum hdom' hw
  rw [← hseed] at h
  have hroot : 0 < Real.sqrt E := Real.sqrt_pos.2 hE
  have hden : Real.sqrt (2*E) = Real.sqrt 2*Real.sqrt E :=
    Real.sqrt_mul (by norm_num) E
  rw [hden] at h
  have hpos : 0 < D*Real.exp ((Real.sqrt 2*r)*Real.sqrt E) /
      (Real.sqrt 2*Real.sqrt E) := by positivity
  refine ⟨hpos.trans_le h,?_⟩
  have hi := one_div_le_one_div_of_le hpos h
  simp only [one_div] at hi
  apply hi.trans_eq
  change (D * Real.exp ((Real.sqrt 2*r)*Real.sqrt E) / (Real.sqrt 2*Real.sqrt E))⁻¹ =
    (D/Real.sqrt 2)⁻¹ * (Real.sqrt E * Real.exp (-(Real.sqrt 2*r)*Real.sqrt E))
  rw [show -(Real.sqrt 2*r)*Real.sqrt E = -((Real.sqrt 2*r)*Real.sqrt E) by ring, Real.exp_neg]
  field_simp [ne_of_gt hD,ne_of_gt hroot,ne_of_gt (Real.exp_pos ((Real.sqrt 2*r)*Real.sqrt E))]
  <;> ring

theorem tp12c_correctedSeed_exterior_general {ι : Type*} (I : Finset ι)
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
    (hl : ∃ i ∈ I, 1 ≤ n i ∧ z i+(j i : ℝ) = -bL)
    (hh : ∃ i ∈ I, 1 ≤ n i ∧ z i-(j i : ℝ) = -bR) :
    ∃ T A q : ℝ, 1 ≤ T ∧ 0 < A ∧ 0 < q ∧
      ∀ (J : ℤ) (u : ℝ), 0 ≤ u → T^2 ≤ |(J : ℝ)|+u^2 →
        0 < tp12c_correctedSeed I n z j a J u - tp12e_W J u ∧
        (tp12c_correctedSeed I n z j a J u - tp12e_W J u)⁻¹ ≤
          A⁻¹ * (Real.sqrt (|(J : ℝ)|+u^2) *
            Real.exp (-q*Real.sqrt (|(J : ℝ)|+u^2))) := by
  obtain ⟨R,D,q,hR,hD,hq,he⟩ := tp12c_fullSeed_exterior_general I z n j a bL bR C δ r B
    ha hbL hbR hδ hC hB hBa hr hrL hrR hra hgap hstripgap hn hc₁ hc₂ hb₁ hb₂ hs hl hh
  let P := 4*tp12c_vacBalanceConstant + 6*((∑ i ∈ I,n i)+2)
  have hc := tp12c_vacBalanceConstant_nonneg
  have hn' : 0 ≤ ∑ i ∈ I,n i := Finset.sum_nonneg hn
  have hP : 0 ≤ P := by dsimp [P]; positivity
  let T := max R (12*P/(D*q^3))
  refine ⟨T,D/2,q,hR.trans (le_max_left _ _),by positivity,hq,?_⟩
  intro J u hu hcut
  let E := |(J : ℝ)|+u^2
  let x := Real.sqrt E
  have hT : 1 ≤ T := hR.trans (le_max_left _ _)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hxs : x^2 = E := Real.sq_sqrt hE
  have hTx : T ≤ x := by
    by_contra h
    have hh := mul_pos (sub_pos.mpr (lt_of_not_ge h)) (show 0 < T+x by linarith)
    change T^2 ≤ E at hcut
    nlinarith only [hh,hxs,hcut]
  have hx : 0 < x := by linarith
  have hx1 : 1 ≤ x := hT.trans hTx
  have hRx : R ≤ x := (le_max_left _ _).trans hTx
  have hRcut : R^2 ≤ E := by
    rw [← hxs]
    exact pow_le_pow_left₀ (by linarith) hRx 2
  obtain ⟨hpos,hinv⟩ := he J u hu hRcut
  let L := tp12c_fullSeed I n z j a J u - tp12e_W J u
  have hL : 0 < L := hpos
  have hi : L⁻¹ ≤ (x*Real.exp (-q*x))/D := by
    change L⁻¹ ≤ D⁻¹*(x*Real.exp (-q*x)) at hinv
    simpa only [div_eq_mul_inv,mul_comm] using hinv
  have hexpos : 0 < Real.exp (q*x) := Real.exp_pos _
  have hmain : D*Real.exp (q*x)/x ≤ L := by
    have hh := (le_div_iff₀ hD).mp hi
    rw [show -q*x = -(q*x) by ring,Real.exp_neg] at hh
    have hhh := mul_le_mul_of_nonneg_right hh (show 0 ≤ L*Real.exp (q*x) by positivity)
    have hcancel : L⁻¹*D*(L*Real.exp (q*x)) = D*Real.exp (q*x) := by
      field_simp [ne_of_gt hL] <;> ring
    have hcancel' : x*(Real.exp (q*x))⁻¹*(L*Real.exp (q*x)) = x*L := by
      field_simp [ne_of_gt hexpos] <;> ring
    rw [hcancel,hcancel'] at hhh
    exact (div_le_iff₀ hx).2 (by linarith)
  have hbig : 12*P ≤ D*q^3*x := by
    have hh := (le_max_right R (12*P/(D*q^3))).trans hTx
    exact ((div_le_iff₀ (by positivity : 0 < D*q^3)).mp hh).trans_eq (by ring)
  have hpow := Real.pow_div_factorial_le_exp (q*x) (by positivity) 3
  norm_num at hpow
  have hpoly : P*x ≤ D*Real.exp (q*x)/x/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).2
    apply (le_div_iff₀ hx).2
    have h1 := mul_le_mul_of_nonneg_right hbig (sq_nonneg x)
    have h2 := mul_le_mul_of_nonneg_left hpow hD.le
    nlinarith only [h1,h2]
  have hv := (abs_le.mp (tp12c_vacBalance_normalized_bound J u)).1
  have hd := tp12c_direct_subtraction_lower I n j J u hn
  have hconst := mul_le_mul_of_nonneg_left hx1 (show 0 ≤ 6*((∑ i ∈ I,n i)+2) by positivity)
  have hcorr : D*Real.exp (q*x)/x/2 ≤
      tp12c_correctedSeed I n z j a J u - tp12e_W J u := by
    unfold tp12c_correctedSeed
    change -(4*tp12c_vacBalanceConstant*x) ≤ _ at hv
    dsimp [P] at hpoly
    change (6*((∑ i ∈ I,n i)+2))*1 ≤ _ at hconst
    dsimp [L] at hmain
    linarith
  have hpp : 0 < D*Real.exp (q*x)/x/2 := by positivity
  refine ⟨hpp.trans_le hcorr,?_⟩
  have hh := one_div_le_one_div_of_le hpp hcorr
  simp only [one_div] at hh
  apply hh.trans_eq
  change (D*Real.exp (q*x)/x/2)⁻¹ = (D/2)⁻¹*(x*Real.exp (-q*x))
  rw [show -q*x = -(q*x) by ring,Real.exp_neg]
  field_simp [ne_of_gt hD,ne_of_gt hx,ne_of_gt hexpos] <;> ring

theorem tp12c_correctedSeed_abundance_general {ι : Type*} (I : Finset ι)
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
    (hl : ∃ i ∈ I, 1 ≤ n i ∧ z i+(j i : ℝ) = -bL)
    (hh : ∃ i ∈ I, 1 ≤ n i ∧ z i-(j i : ℝ) = -bR) :
    ∃ N : ℕ, ∀ K : ℕ, N ≤ K →
      (∀ J u, 0 ≤ u → 0 <
        tp12e_background (tp12c_correctedSeed I n z j a) tp12e_filler K J u - tp12e_W J u) ∧
      (∀ J, IntegrableOn (fun u =>
        (tp12e_background (tp12c_correctedSeed I n z j a) tp12e_filler K J u - tp12e_W J u)⁻¹) (Ioi 0)) ∧
      Summable (fun J => ∫ u : ℝ in Ioi 0,
        (tp12e_background (tp12c_correctedSeed I n z j a) tp12e_filler K J u - tp12e_W J u)⁻¹) ∧
      ((8*Real.pi^4/(3*(riemannZeta 3).re))/8) *
        (∑' J : ℤ, ∫ u : ℝ in Ioi 0,
          (tp12e_background (tp12c_correctedSeed I n z j a) tp12e_filler K J u - tp12e_W J u)⁻¹) ≤ 1 := by
  obtain ⟨T,D,q,hT,hD,hq,he⟩ := tp12c_correctedSeed_exterior_general I z n j a bL bR C δ r B
    ha hbL hbR hδ hC hB hBa hr hrL hrR hra hgap hstripgap hn hc₁ hc₂ hb₁ hb₂ hs hl hh
  obtain ⟨L,hL⟩ := exists_nat_ge (T^2)
  let S := Finset.Icc (-(L : ℤ)) (L : ℤ)
  have hU : 0 ≤ T := by linarith
  obtain ⟨M,hM,hm⟩ := tp12c_correctedSeed_compact_lower I n z j a
    ((L : ℝ)+T^2) (by positivity) hn
  obtain ⟨d,hd,hc⟩ := tp12c_physical_filler_compact_min S T hU
  have hcompact : ∀ J u, J ∈ S → 0 ≤ u → u ≤ T →
      -M ≤ tp12c_correctedSeed I n z j a J u - tp12e_W J u := by
    intro J u hJ hu huT
    have hj := Finset.mem_Icc.mp hJ
    have hjl : -(L : ℝ) ≤ (J : ℝ) := by exact_mod_cast hj.1
    have hjr : (J : ℝ) ≤ (L : ℝ) := by exact_mod_cast hj.2
    have hab : |(J : ℝ)| ≤ (L : ℝ) := abs_le.mpr ⟨hjl,hjr⟩
    exact hm J u hu (by linarith [pow_le_pow_left₀ hu huT 2])
  have hcut : ∀ (J : ℤ) (u : ℝ), 0 ≤ u → (J ∉ S ∨ T < u) →
      T^2 ≤ |(J : ℝ)|+u^2 := by
    intro J u hu hout
    rcases hout with hj | ht
    · have hab : (L : ℝ) < |(J : ℝ)| := by
        by_contra h
        have hh := abs_le.mp (le_of_not_gt h)
        apply hj
        exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hh.1,by exact_mod_cast hh.2⟩
      linarith [sq_nonneg u]
    · linarith [pow_le_pow_left₀ hU ht.le 2,abs_nonneg (J : ℝ)]
  simpa only [tp12e_background] using
    tp12c_sufficient_abundance (tp12c_correctedSeed I n z j a) tp12e_filler
      tp12e_W S T M d D q (8*Real.pi^4/(3*(riemannZeta 3).re)) hd hD hq
      (fun J => ⟨tp12c_correctedSeed_measurable I n z j a J,
        tp12e_filler_measurable J,tp12e_W_measurable J⟩)
      (fun J u hu => tp12e_filler_pos J u hu) hcompact hc
      (fun J u hu hout => (he J u hu (hcut J u hu hout)).1)
      (fun J u hu hout => (he J u hu.le (hcut J u hu.le hout)).2)

theorem tp12c_gateD_combined_certificate_general {ι : Type*} (I : Finset ι) (S : TP11SignedDiscrete)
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
    (hl : ∃ i ∈ I, 1 ≤ n i ∧ z i+(j i : ℝ) = -bL)
    (hh : ∃ i ∈ I, 1 ≤ n i ∧ z i-(j i : ℝ) = -bR) :
    ∃ N : ℕ, ∀ K : ℕ, N ≤ K →
      (∀ J u, 0 ≤ u → 0 <
        tp12e_background (tp12c_correctedSeed I n z j a) tp12e_filler K J u - tp12e_W J u) ∧
      (∀ J, IntegrableOn (fun u =>
        (tp12e_background (tp12c_correctedSeed I n z j a) tp12e_filler K J u - tp12e_W J u)⁻¹) (Ioi 0)) ∧
      Summable (fun J => ∫ u : ℝ in Ioi 0,
        (tp12e_background (tp12c_correctedSeed I n z j a) tp12e_filler K J u - tp12e_W J u)⁻¹) ∧
      ((8*Real.pi^4/(3*(riemannZeta 3).re))/8) *
        (∑' J : ℤ, ∫ u : ℝ in Ioi 0,
          (tp12e_background (tp12c_correctedSeed I n z j a) tp12e_filler K J u - tp12e_W J u)⁻¹) ≤ 1 ∧
      tp12e_combinedEnergy S (0,0) = 0 ∧
      tp12e_combinedMass S K (0,0) = (K : ℝ) ∧
      (∀ j : ℤ, j ≠ 0 → tp12e_combinedMass S K (j,0) = 0) := by
  obtain ⟨N,hN⟩ := tp12c_correctedSeed_abundance_general I z n j a bL bR C δ r B
    ha hbL hbR hδ hC hB hBa hr hrL hrR hra hgap hstripgap hn hc₁ hc₂ hb₁ hb₂ hs hl hh
  refine ⟨N,?_⟩
  intro K hK
  obtain ⟨hp,hi,hsum,hbound⟩ := hN K hK
  obtain ⟨he,hm⟩ := tp12e_combined_threshold_exact S K
  exact ⟨hp,hi,hsum,hbound,he,hm,fun j hj => tp12e_combined_other_zero S K j hj⟩

theorem tp12c_gateD_preservation_certificate_general {ι : Type*} (I : Finset ι) (S : TP11SignedDiscrete)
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
    (hl : ∃ i ∈ I, 1 ≤ n i ∧ z i+(j i : ℝ) = -bL)
    (hh : ∃ i ∈ I, 1 ≤ n i ∧ z i-(j i : ℝ) = -bR) :
    ∃ N : ℕ, ∀ K : ℕ, N ≤ K →
      (∀ J u, 0 ≤ u → 0 <
        tp12e_background (tp12c_correctedSeed I n z j a) tp12e_filler K J u - tp12e_W J u) ∧
      (∀ J, IntegrableOn (fun u =>
        (tp12e_background (tp12c_correctedSeed I n z j a) tp12e_filler K J u - tp12e_W J u)⁻¹) (Ioi 0)) ∧
      Summable (fun J => ∫ u : ℝ in Ioi 0,
        (tp12e_background (tp12c_correctedSeed I n z j a) tp12e_filler K J u - tp12e_W J u)⁻¹) ∧
      ((8*Real.pi^4/(3*(riemannZeta 3).re))/8) *
        (∑' J : ℤ, ∫ u : ℝ in Ioi 0,
          (tp12e_background (tp12c_correctedSeed I n z j a) tp12e_filler K J u - tp12e_W J u)⁻¹) ≤ 1 ∧
      tp12e_combinedEnergy S (0,0) = 0 ∧
      tp12e_combinedMass S K (0,0) = (K : ℝ) ∧
      (∀ j : ℤ, j ≠ 0 → tp12e_combinedMass S K (j,0) = 0) ∧
      (∀ j : ℤ, ∀ k : ℕ, (tp12e_combinedDiscrete S K).energy (j,k+1) = S.energy (j,k) ∧
        (tp12e_combinedDiscrete S K).mass (j,k+1) = S.mass (j,k)) ∧
      (∀ b : ℝ, 0 < b → Summable (fun p : ℤ × ℕ =>
        |(tp12e_combinedDiscrete S K).mass p| * Real.exp (-b*(tp12e_combinedDiscrete S K).energy p))) := by
  obtain ⟨N,hN⟩ := tp12c_gateD_combined_certificate_general I S z n j a bL bR C δ r B
    ha hbL hbR hδ hC hB hBa hr hrL hrR hra hgap hstripgap hn hc₁ hc₂ hb₁ hb₂ hs hl hh
  refine ⟨N,?_⟩
  intro K hK
  obtain ⟨hp,hi,hsum,hbound,he,hm,hzero⟩ := hN K hK
  exact ⟨hp,hi,hsum,hbound,he,hm,hzero,
    fun j k => tp12e_combined_seed_exact S K j k,
    (tp12e_combinedDiscrete S K).thermal⟩

theorem tp12c_gateD_physical_certificate_general (I : Finset ℕ)
    (z n : ℕ → ℝ) (j : ℕ → ℤ) (a bL bR C δ r B : ℝ)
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
    (hl : ∃ i ∈ I, 1 ≤ n i ∧ z i+(j i : ℝ) = -bL)
    (hh : ∃ i ∈ I, 1 ≤ n i ∧ z i-(j i : ℝ) = -bR) :
    ∃ N : ℕ, ∀ K : ℕ, N ≤ K →
      (∀ J u, 0 ≤ u → 0 <
        tp12e_background (tp12c_correctedSeed I n z j a) tp12e_filler K J u - tp12e_W J u) ∧
      (∀ J, IntegrableOn (fun u =>
        (tp12e_background (tp12c_correctedSeed I n z j a) tp12e_filler K J u - tp12e_W J u)⁻¹) (Ioi 0)) ∧
      Summable (fun J => ∫ u : ℝ in Ioi 0,
        (tp12e_background (tp12c_correctedSeed I n z j a) tp12e_filler K J u - tp12e_W J u)⁻¹) ∧
      ((8*Real.pi^4/(3*(riemannZeta 3).re))/8) *
        (∑' J : ℤ, ∫ u : ℝ in Ioi 0,
          (tp12e_background (tp12c_correctedSeed I n z j a) tp12e_filler K J u - tp12e_W J u)⁻¹) ≤ 1 ∧
      tp12e_combinedEnergy (tp12c_physicalSeedDiscrete I a z n j) (0,0) = 0 ∧
      tp12e_combinedMass (tp12c_physicalSeedDiscrete I a z n j) K (0,0) = (K : ℝ) ∧
      (∀ J : ℤ, J ≠ 0 → tp12e_combinedMass (tp12c_physicalSeedDiscrete I a z n j) K (J,0) = 0) ∧
      (∀ J : ℤ, ∀ k : ℕ, (tp12e_combinedDiscrete (tp12c_physicalSeedDiscrete I a z n j) K).energy (J,k+1) = (tp12c_physicalSeedDiscrete I a z n j).energy (J,k) ∧
        (tp12e_combinedDiscrete (tp12c_physicalSeedDiscrete I a z n j) K).mass (J,k+1) = (tp12c_physicalSeedDiscrete I a z n j).mass (J,k)) ∧
      (∀ b : ℝ, 0 < b → Summable (fun p : ℤ × ℕ =>
        |(tp12e_combinedDiscrete (tp12c_physicalSeedDiscrete I a z n j) K).mass p| * Real.exp (-b*(tp12e_combinedDiscrete (tp12c_physicalSeedDiscrete I a z n j) K).energy p))) := by
  exact tp12c_gateD_preservation_certificate_general I (tp12c_physicalSeedDiscrete I a z n j)
    z n j a bL bR C δ r B
    ha hbL hbR hδ hC hB hBa hr hrL hrR hra hgap hstripgap hn hc₁ hc₂ hb₁ hb₂ hs hl hh

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open scoped BigOperators

theorem tp12c_gateD_manuscript_certificate (I : Finset ℕ)
    (z n : ℕ → ℝ) (j : ℕ → ℤ) (a : ℝ)
    (ha : 0 < a)
    (hn : ∀ i ∈ I, 0 ≤ n i)
    (hp : ∀ i ∈ I, -a < z i + (j i : ℝ))
    (hm : ∀ i ∈ I, -a < z i - (j i : ℝ))
    (hl : ∃ i ∈ I, 1 ≤ n i ∧ z i + (j i : ℝ) < -a/4)
    (hh : ∃ i ∈ I, 1 ≤ n i ∧ z i - (j i : ℝ) < -a/4) :
    ∃ N : ℕ, ∀ K : ℕ, N ≤ K →
      (∀ J u, 0 ≤ u → 0 <
        tp12e_background (tp12c_correctedSeed I n z j a) tp12e_filler K J u - tp12e_W J u) ∧
      (∀ J, IntegrableOn (fun u =>
        (tp12e_background (tp12c_correctedSeed I n z j a) tp12e_filler K J u - tp12e_W J u)⁻¹) (Ioi 0)) ∧
      Summable (fun J => ∫ u : ℝ in Ioi 0,
        (tp12e_background (tp12c_correctedSeed I n z j a) tp12e_filler K J u - tp12e_W J u)⁻¹) ∧
      ((8*Real.pi^4/(3*(riemannZeta 3).re))/8) *
        (∑' J : ℤ, ∫ u : ℝ in Ioi 0,
          (tp12e_background (tp12c_correctedSeed I n z j a) tp12e_filler K J u - tp12e_W J u)⁻¹) ≤ 1 ∧
      tp12e_combinedEnergy (tp12c_physicalSeedDiscrete I a z n j) (0,0) = 0 ∧
      tp12e_combinedMass (tp12c_physicalSeedDiscrete I a z n j) K (0,0) = (K : ℝ) ∧
      (∀ J : ℤ, J ≠ 0 → tp12e_combinedMass (tp12c_physicalSeedDiscrete I a z n j) K (J,0) = 0) ∧
      (∀ J : ℤ, ∀ k : ℕ, (tp12e_combinedDiscrete (tp12c_physicalSeedDiscrete I a z n j) K).energy (J,k+1) = (tp12c_physicalSeedDiscrete I a z n j).energy (J,k) ∧
        (tp12e_combinedDiscrete (tp12c_physicalSeedDiscrete I a z n j) K).mass (J,k+1) = (tp12c_physicalSeedDiscrete I a z n j).mass (J,k)) ∧
      (∀ b : ℝ, 0 < b → Summable (fun p : ℤ × ℕ =>
        |(tp12e_combinedDiscrete (tp12c_physicalSeedDiscrete I a z n j) K).mass p| * Real.exp (-b*(tp12e_combinedDiscrete (tp12c_physicalSeedDiscrete I a z n j) K).energy p))) := by
  classical
  obtain ⟨l,hlI,hln,hlight⟩ := hl
  obtain ⟨k,hkI,hkn,hheavy⟩ := hh
  let bL := -(z l + (j l : ℝ))
  let bR := -(z k - (j k : ℝ))
  have hbL : a/4 < bL := by dsimp [bL]; linarith
  have hbR : a/4 < bR := by dsimp [bR]; linarith
  have hbLa : bL < a := by dsimp [bL]; linarith [hp l hlI]
  have hbRa : bR < a := by dsimp [bR]; linarith [hm k hkI]
  let F : ℕ → ℝ := fun i => max 0 (max (-(z i+(j i : ℝ))) (-(z i-(j i : ℝ))))
  have hF : ∀ i ∈ I, F i < a := by
    intro i hi
    dsimp [F]
    exact max_lt_iff.mpr ⟨ha, max_lt_iff.mpr ⟨by linarith [hp i hi], by linarith [hm i hi]⟩⟩
  have hne : I.Nonempty := ⟨l,hlI⟩
  let B := I.sup' hne F
  have hFB : ∀ i ∈ I, F i ≤ B := by
    intro i hi
    exact Finset.le_sup' F hi
  have hBa : B < a := (Finset.sup'_lt_iff hne).mpr hF
  have hB : 0 ≤ B := (le_max_left _ _).trans (hFB l hlI)
  let C := ∑ i ∈ I, (|z i+(j i : ℝ)| + |z i-(j i : ℝ)|)
  have hC : 0 ≤ C := Finset.sum_nonneg (fun i hi => by positivity)
  have hCi : ∀ i ∈ I, |z i+(j i : ℝ)| + |z i-(j i : ℝ)| ≤ C := by
    intro i hi
    exact Finset.single_le_sum (f := fun k : ℕ => |z k+(j k : ℝ)| + |z k-(j k : ℝ)|) (fun k hk => by positivity) hi
  let δ := (Real.pi/3)/(2*Real.pi*Real.sqrt C+1)
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hs : 2*Real.pi*Real.sqrt C*δ ≤ Real.pi/3 := by
    dsimp [δ]
    have hp0 : 0 < 2*Real.pi*Real.sqrt C+1 := by positivity
    rw [← mul_div_assoc, div_le_iff₀ hp0]
    nlinarith [Real.pi_pos]
  let r := 2*Real.pi*Real.sqrt (min bL bR)
  have hbmin : a/4 < min bL bR := lt_min hbL hbR
  have hroot : Real.sqrt a < 2*Real.sqrt (min bL bR) := by
    have h1 := Real.sq_sqrt (le_of_lt ha)
    have h2 := Real.sq_sqrt (show 0 ≤ min bL bR by linarith)
    nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg (min bL bR)]
  have hgap : max (2*Real.pi*Real.sqrt B) (Real.pi*Real.sqrt a) <
      2*Real.pi*Real.sqrt a := by
    apply max_lt_iff.mpr
    constructor
    · exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hB hBa) (by positivity)
    · nlinarith [Real.pi_pos, Real.sqrt_pos.2 ha]
  apply tp12c_gateD_physical_certificate_general I z n j a bL bR C δ r B
    ha (lt_trans (by positivity : 0 < a/4) hbL) (lt_trans (by positivity : 0 < a/4) hbR) hd hC hB hBa.le
  · dsimp [r]; positivity
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_left _ _)) (by positivity)
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_right _ _)) (by positivity)
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ((min_le_left bL bR).trans hbLa.le)) (by positivity)
  · exact hgap
  · dsimp [r]; nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hroot)]
  · exact hn
  · intro i hi; linarith [hCi i hi, abs_nonneg (z i-(j i : ℝ))]
  · intro i hi; linarith [hCi i hi, abs_nonneg (z i+(j i : ℝ))]
  · intro i hi; exact (le_max_left _ _).trans ((le_max_right _ _).trans (hFB i hi))
  · intro i hi; exact (le_max_right _ _).trans ((le_max_right _ _).trans (hFB i hi))
  · exact hs
  · exact ⟨l,hlI,hln,by dsimp [bL]; ring⟩
  · exact ⟨k,hkI,hkn,by dsimp [bR]; ring⟩

end
end WP14.Terminal
