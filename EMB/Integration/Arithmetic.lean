import Mathlib
import EMB.Integration.Existence
import EMB.GateA.Spectral

/-! The three independently defined Kloosterman sums, and the two forms of the
modular kernel, agree. Without this the spectral identity, the curvature bound
and the background concern different objects. -/

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal

/-- Sums over coprime residues in `range m` are sums over units of `ZMod m`. -/
theorem emb_units_sum {M : Type*} [AddCommMonoid M] (m : ℕ) [NeZero m]
    (F : ℕ → M) (G : (ZMod m)ˣ → M)
    (h : ∀ k : (ZMod m)ˣ, F (k : ZMod m).val = G k) :
    ∑ d ∈ (Finset.range m).filter (fun d => Nat.Coprime d m), F d = ∑ k, G k := by
  symm
  refine Finset.sum_bij (fun k _ => ((k : (ZMod m)ˣ) : ZMod m).val) ?_ ?_ ?_ ?_
  · intro k _
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨ZMod.val_lt _, ZMod.val_coe_unit_coprime k⟩
  · intro a _ b _ hab
    exact Units.ext (ZMod.val_injective m hab)
  · intro d hd
    rw [Finset.mem_filter, Finset.mem_range] at hd
    refine ⟨ZMod.unitOfCoprime d hd.2, Finset.mem_univ _, ?_⟩
    dsimp only
    rw [ZMod.coe_unitOfCoprime]
    exact ZMod.val_cast_of_lt hd.1
  · intro k _
    exact (h k).symm

theorem emb_inverse_shift (m : ℕ) [NeZero m] (k : (ZMod m)ˣ) (r : ℤ)
    (hr : (((k : ZMod m).val : ℕ) : ZMod m) * (r : ZMod m) = 1) :
    ∃ q : ℤ, (r : ℝ) =
      ((((k⁻¹ : (ZMod m)ˣ) : ZMod m).val : ℕ) : ℝ) + (q : ℝ) * (m : ℝ) := by
  rw [ZMod.natCast_zmod_val] at hr
  have h1 : (r : ZMod m) = ((k⁻¹ : (ZMod m)ˣ) : ZMod m) := by
    calc
      (r : ZMod m) = (((k⁻¹ : (ZMod m)ˣ) : ZMod m) * (k : ZMod m)) * (r : ZMod m) := by
        rw [Units.inv_mul, one_mul]
      _ = ((k⁻¹ : (ZMod m)ˣ) : ZMod m) * ((k : ZMod m) * (r : ZMod m)) := mul_assoc _ _ _
      _ = _ := by rw [hr, mul_one]
  have h2 : (((((k⁻¹ : (ZMod m)ˣ) : ZMod m).val : ℕ) : ℤ) : ZMod m) = (r : ZMod m) := by
    rw [h1, Int.cast_natCast, ZMod.natCast_zmod_val]
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).1 h2
  refine ⟨q, ?_⟩
  have h3 : (r : ℝ) - ((((k⁻¹ : (ZMod m)ˣ) : ZMod m).val : ℕ) : ℝ) = (m : ℝ) * (q : ℝ) := by
    exact_mod_cast hq
  linarith

theorem emb_kloosterman_eq (J j : ℤ) (m : ℕ) (hm : m ≠ 0) :
    tp12b_kloosterman J j m = tp12a_kloosterman_real J j m := by
  haveI : NeZero m := ⟨hm⟩
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  rw [tp12a_kloosterman_real, dif_neg hm, tp12b_kloosterman]
  apply emb_units_sum
  intro k
  have hP : ((k : ZMod m).val * Nat.findGreatest
      (fun r => ((k : ZMod m).val * r) % m = 1 % m) m) % m = 1 % m := by
    apply Nat.findGreatest_spec (P := fun r => ((k : ZMod m).val * r) % m = 1 % m)
      (m := ((k⁻¹ : (ZMod m)ˣ) : ZMod m).val) (ZMod.val_lt _).le
    apply (ZMod.natCast_eq_natCast_iff' _ _ m).1
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Units.mul_inv,
      Nat.cast_one]
  generalize Nat.findGreatest
    (fun r => ((k : ZMod m).val * r) % m = 1 % m) m = r at hP ⊢
  have hr : (((k : ZMod m).val : ℕ) : ZMod m) * (((r : ℕ) : ℤ) : ZMod m) = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff' _ _ m).2 hP
    rw [Nat.cast_mul, Nat.cast_one] at h
    rw [Int.cast_natCast]
    exact h
  obtain ⟨q, hq⟩ := emb_inverse_shift m k _ hr
  rw [Int.cast_natCast] at hq
  have he : 2*Real.pi * ((J : ℝ)*(((k : ZMod m).val : ℕ) : ℝ)+(j : ℝ)*(r : ℝ))/(m : ℝ) =
      tp12a_kloosterman_phase J j m k + ((j*q : ℤ) : ℝ) * (2*Real.pi) := by
    rw [hq, tp12a_kloosterman_phase]
    push_cast
    field_simp
    ring
  rw [he, Real.cos_add_int_mul_two_pi]

theorem emb_residueSum_eq (J j : ℤ) (m : ℕ) (hm : m ≠ 0) :
    tp13_residueSum (m : ℤ) j J (tp13_modularResidues m) =
      (tp12a_kloosterman_real J j m : ℂ) := by
  haveI : NeZero m := ⟨hm⟩
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  rw [← tp12a_kloosterman_identification, tp12a_kloosterman_complex, dif_neg hm,
    tp13_residueSum, tp13_modularResidues, Finset.sum_image]
  · apply emb_units_sum m (fun d => tp13_residueWeight (m : ℤ)
      (Nat.gcdA d m % (m : ℤ)) (d : ℤ) j J)
    intro k
    dsimp only
    have hr : (((k : ZMod m).val : ℕ) : ZMod m) *
        ((Nat.gcdA (k : ZMod m).val m % (m : ℤ) : ℤ) : ZMod m) = 1 := by
      have hb := congrArg (Int.cast : ℤ → ZMod m) (Nat.gcd_eq_gcd_ab (k : ZMod m).val m)
      rw [(ZMod.val_coe_unit_coprime k).gcd_eq_one] at hb
      rw [ZMod.intCast_mod]
      push_cast at hb
      rw [ZMod.natCast_self, zero_mul, add_zero] at hb
      exact hb.symm
    obtain ⟨q, hq⟩ := emb_inverse_shift m k _ hr
    have hq' : ((Nat.gcdA (k : ZMod m).val m % (m : ℤ) : ℤ) : ℂ) =
        ((((k⁻¹ : (ZMod m)ˣ) : ZMod m).val : ℕ) : ℂ) + (q : ℂ) * (m : ℂ) := by
      exact_mod_cast congrArg (Complex.ofReal) hq
    rw [tp13_residueWeight_exp, hq']
    apply Complex.exp_eq_exp_iff_exists_int.2
    refine ⟨j*q, ?_⟩
    rw [tp12a_kloosterman_phase]
    push_cast
    field_simp
    ring
  · intro a _ b _ hab
    have h := congrArg Prod.snd hab
    dsimp only at h
    exact_mod_cast h

theorem emb_cos_of_sq (x y : ℂ) (h : x^2 = y^2) : Complex.cos x = Complex.cos y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · rw [h]
  · rw [h, Complex.cos_neg]

theorem emb_chiral_eq (w e m : ℝ) (he : 0 ≤ e) :
    Complex.cos (tp12_chiralFrequency m w * (Real.sqrt e : ℂ)) =
      (tp12b_physicalChiral w e m : ℂ) := by
  have hx : (tp12_chiralFrequency m w * (Real.sqrt e : ℂ))^2 =
      (2*(Real.pi : ℂ)/(m : ℂ))^2 * (w : ℂ) * (e : ℂ) := by
    rw [mul_pow, tp12_chiralFrequency_sq]
    congr 1
    exact_mod_cast Real.sq_sqrt he
  have hy : ((2*Real.pi/m * Real.sqrt (|w| * e) : ℝ) : ℂ)^2 =
      (2*(Real.pi : ℂ)/(m : ℂ))^2 * ((|w| : ℝ) : ℂ) * (e : ℂ) := by
    rw [← Complex.ofReal_pow, mul_pow, Real.sq_sqrt (by positivity)]
    push_cast
    ring
  unfold tp12b_physicalChiral tp12b_chiralFactor
  by_cases hw : w < 0
  · rw [decide_eq_true hw, if_pos rfl]
    have h := emb_cos_of_sq (tp12_chiralFrequency m w * (Real.sqrt e : ℂ))
      (((2*Real.pi/m * Real.sqrt (|w| * e) : ℝ) : ℂ) * Complex.I) (by
        rw [hx, mul_pow, hy, Complex.I_sq, abs_of_neg hw]
        push_cast
        ring)
    rw [h, Complex.cos_mul_I, ← Complex.ofReal_cosh, Real.cosh_eq]
  · rw [decide_eq_false hw, if_neg (by simp)]
    have h := emb_cos_of_sq (tp12_chiralFrequency m w * (Real.sqrt e : ℂ))
      ((2*Real.pi/m * Real.sqrt (|w| * e) : ℝ) : ℂ) (by
        rw [hx, hy, abs_of_nonneg (not_lt.1 hw)])
    rw [h, ← Complex.ofReal_cos]

theorem emb_weightedKernel_eq (n : ℕ) (j J : ℤ) (z E : ℝ)
    (hp : 0 ≤ E + (J : ℝ)) (hm : 0 ≤ E - (J : ℝ)) :
    tp13_weightedKernel n j J z E =
      ((2*tp12b_kloosterman J j (n+0+1)/((n : ℝ)+0+1) *
        tp12b_physicalBalanced z (j : ℝ) E (J : ℝ) ((n : ℝ)+0+1) : ℝ) : ℂ) := by
  unfold tp13_weightedKernel tp13_rowRelativeKernel tp12_physicalCosine
  rw [emb_residueSum_eq J j (n+1) (Nat.succ_ne_zero n), emb_chiral_eq _ _ _ hp,
    emb_chiral_eq _ _ _ hm, add_zero, add_zero,
    emb_kloosterman_eq J j (n+1) (Nat.succ_ne_zero n)]
  unfold tp12b_physicalBalanced
  push_cast
  ring

/-- Gate A's spectral density is Gate C's image density, with its Jacobian. -/
theorem emb_fullSpectralDensity_eq (j J : ℤ) (z E : ℝ) (h : |(J : ℝ)| < E) :
    tp13_fullSpectralDensity j J z E =
      ((tp12b_allImages z E j J / Real.sqrt (E^2 - (J : ℝ)^2) : ℝ) : ℂ) := by
  have hp : 0 ≤ E + (J : ℝ) := by linarith [neg_abs_le (J : ℝ)]
  have hm : 0 ≤ E - (J : ℝ) := by linarith [le_abs_self (J : ℝ)]
  unfold tp13_fullSpectralDensity
  rw [Set.indicator_of_mem (show E ∈ Ioi |(J : ℝ)| from h),
    tsum_congr (fun n => emb_weightedKernel_eq n j J z E hp hm), ← Complex.ofReal_tsum,
    Complex.ofReal_div]
  rfl

/-- Gate B's kernel is Gate C's image sum at input energy `|j| + w^2`. -/
theorem emb_physical_kernel_eq (J j : ℤ) (v w : ℝ) :
    tp12a_physical_kernel (|(J : ℝ)| + v^2) J j w =
      tp12b_allImages (|(j : ℝ)| + w^2) (|(J : ℝ)| + v^2) j J := by
  have hs := emb_kernel_summable J j v w
  unfold tp12a_physical_kernel tp12b_allImages
  rw [tsum_eq_zero_add hs]
  have h0 : tp12a_physical_coefficient J j 0 = 0 := by
    simp [tp12a_physical_coefficient]
  rw [h0, zero_mul, zero_add]
  apply tsum_congr
  intro n
  have hp := emb_energy_plus J v
  have hm := emb_energy_minus J v
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [add_zero, add_zero, emb_kloosterman_eq J j (n+1) (Nat.succ_ne_zero n)]
  unfold tp12a_physical_coefficient
  have hc : (((n+1 : ℕ)) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [hc]
  congr 1
  unfold tp12a_summand tp12a_radial tp12a_kr tp12a_ku tp12b_physicalBalanced
    tp12b_physicalChiral tp12b_chiralFactor
  rw [hc]
  by_cases hj : 0 ≤ j
  · have hj' : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have e1 : |(j : ℝ)| + w^2 + (j : ℝ) = w^2 + 2*|(j : ℝ)| := by
      rw [abs_of_nonneg hj']; ring
    have e2 : |(j : ℝ)| + w^2 - (j : ℝ) = w^2 := by rw [abs_of_nonneg hj']; ring
    have p1 : 0 ≤ w^2 + 2*|(j : ℝ)| := by positivity
    have p2 : 0 ≤ w^2 := sq_nonneg w
    rw [if_pos hj, if_pos hj, e1, e2, decide_eq_false (not_lt.2 p1),
      decide_eq_false (not_lt.2 p2), if_neg (by simp), if_neg (by simp),
      abs_of_nonneg p1, abs_of_nonneg p2, Real.sqrt_mul p1, Real.sqrt_mul p2,
      Real.sqrt_sq_eq_abs]
    have hcos : Real.cos (2*Real.pi/((n : ℝ)+1) * Real.sqrt (|(J : ℝ)|+v^2-(J : ℝ)) * w) =
        Real.cos (2*Real.pi/((n : ℝ)+1) * (|w| * Real.sqrt (|(J : ℝ)|+v^2-(J : ℝ)))) := by
      rcases abs_choice w with h | h
      · rw [h]; congr 1; ring
      · rw [h, ← Real.cos_neg]; congr 1; ring
    rw [hcos]
    congr 3
    ring
  · have hj' : (j : ℝ) < 0 := by exact_mod_cast not_le.1 hj
    have e1 : |(j : ℝ)| + w^2 + (j : ℝ) = w^2 := by rw [abs_of_neg hj']; ring
    have e2 : |(j : ℝ)| + w^2 - (j : ℝ) = w^2 + 2*|(j : ℝ)| := by
      rw [abs_of_neg hj']; ring
    have p1 : 0 ≤ w^2 + 2*|(j : ℝ)| := by positivity
    have p2 : 0 ≤ w^2 := sq_nonneg w
    rw [if_neg hj, if_neg hj, e1, e2, decide_eq_false (not_lt.2 p1),
      decide_eq_false (not_lt.2 p2), if_neg (by simp), if_neg (by simp),
      abs_of_nonneg p1, abs_of_nonneg p2, Real.sqrt_mul p1, Real.sqrt_mul p2,
      Real.sqrt_sq_eq_abs]
    have hcos : Real.cos (2*Real.pi/((n : ℝ)+1) * Real.sqrt (|(J : ℝ)|+v^2+(J : ℝ)) * w) =
        Real.cos (2*Real.pi/((n : ℝ)+1) * (|w| * Real.sqrt (|(J : ℝ)|+v^2+(J : ℝ)))) := by
      rcases abs_choice w with h | h
      · rw [h]; congr 1; ring
      · rw [h, ← Real.cos_neg]; congr 1; ring
    rw [hcos, mul_comm (Real.cos _) (Real.cos _)]
    congr 3
    ring

/-- The density produced by one unit at input position `w` is the envelope
times the normalized kernel used by the fixed point map. -/
theorem emb_imageRay_eq_kernel (J j : ℤ) (v w : ℝ) :
    embImageRay (|(j : ℝ)| + w^2) j J v = tp12e_W J v * embKernels.k J j v w := by
  change _ = tp12e_W J v * tp12a_normalized_kernel (|(J : ℝ)| + v^2) J j w
  unfold embImageRay tp12e_W tp12a_normalized_kernel
  rw [emb_physical_kernel_eq]
  by_cases hE : |(J : ℝ)| + v^2 = 0
  · have h1 : |(J : ℝ)| = 0 := by nlinarith [abs_nonneg (J : ℝ), sq_nonneg v]
    have h2 : v^2 = 0 := by nlinarith [abs_nonneg (J : ℝ), sq_nonneg v]
    rw [h1, h2]
    simp
  · have h : ∀ A s E : ℝ, 2 * E / s * (A / E) = 2 * A / s * (E / E) := by
      intro A s E
      ring
    rw [h, div_self hE, mul_one]

end
end WP14.Terminal
