import Mathlib
import EMB.GateE.Filler

/-! Gate E: modular invariance of the filler, from R38b. -/

open MeasureTheory Set
open scoped ENNReal
open Set
open scoped BigOperators

namespace WP14.Terminal
noncomputable section
theorem tp12e_partial_poisson (r x y : ℝ)
    (hy : 0 < y) (m : ℤ) :
    let a : ℂ := ↑(y * Real.exp (-2*r))
    let b : ℂ := Complex.I * ↑x * (m : ℂ)
    (∑' n : ℤ, Complex.exp (-↑Real.pi * a * (n : ℂ)^2 +
        2 * ↑Real.pi * b * (n : ℂ))) =
      1 / a ^ (1 / 2 : ℂ) *
        ∑' k : ℤ, Complex.exp (-↑Real.pi / a *
            ((k : ℂ) + Complex.I * b)^2) := by
  dsimp only
  apply Complex.tsum_exp_neg_quadratic
  rw [Complex.ofReal_re]
  exact mul_pos hy (Real.exp_pos _)
end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

theorem tp12e_axis_base_summable (b : ℝ) (hbpos : 0 < b) :
    Summable (fun n : ℕ => 4 * tp12e_latticeThermal b ((n : ℤ)+1) 0) := by
  have hi := tp12e_gaussian_first_moment_integrable b hbpos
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

  apply hn.congr
  intro n
  rw [tp12e_latticeThermal, tp12e_scalar_axis_thermal]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (tp12e_scalarThermalTerm_nonneg b n u hu)]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

def tp12e_zeroFiberEquiv :
    Unit ⊕ (ℕ × (Bool × Bool)) ≃ {z : ℤ × ℤ // z.1*z.2 = 0} :=
  Equiv.ofBijective (fun a => match a with
    | Sum.inl _ => ⟨(0,0), by simp⟩
    | Sum.inr v => ⟨(tp12e_axisEquiv v).val, (tp12e_axisEquiv v).property.1⟩) (by
      constructor
      · intro a b h
        cases a with
        | inl a =>
          cases b with
          | inl b => cases a; cases b; rfl
          | inr b => exact False.elim ((tp12e_axisEquiv b).property.2 (congrArg Subtype.val h).symm)
        | inr a =>
          cases b with
          | inl b => exact False.elim ((tp12e_axisEquiv a).property.2 (congrArg Subtype.val h))
          | inr b =>
            congr 1
            have hv := congrArg (fun z : {z : ℤ × ℤ // z.1*z.2 = 0} => z.val) h
            exact tp12e_axisEquiv.injective (Subtype.ext hv)
      · intro z
        by_cases h : z.val = (0,0)
        · exact ⟨Sum.inl (), Subtype.ext h.symm⟩
        · let v : {z : ℤ × ℤ // z.1*z.2 = 0 ∧ z ≠ (0,0)} := ⟨z.val,z.property,h⟩
          refine ⟨Sum.inr (tp12e_axisEquiv.symm v), Subtype.ext ?_⟩
          change (tp12e_axisEquiv (tp12e_axisEquiv.symm v)).val = z.val
          rw [Equiv.apply_symm_apply])

theorem tp12e_axis_product_summable (b : ℝ) (hb : 0 < b) :
    Summable (fun a : ℕ × (Bool × Bool) =>
      tp12e_latticeThermal b ((a.1 : ℤ)+1) 0) := by
  exact summable_prod_of_nonneg (fun a => tp12e_latticeThermal_nonneg b _ _) |>.2
    ⟨fun _ => summable_of_ne_finset_zero (s := Finset.univ) (by simp),
      by simpa [tsum_fintype] using tp12e_axis_base_summable b hb⟩

theorem tp12e_zeroFiber_summable (b : ℝ) (hb : 0 < b) :
    Summable (fun z : {z : ℤ × ℤ // z.1*z.2 = 0} =>
      tp12e_latticeThermal b z.val.1 z.val.2) := by
  apply tp12e_zeroFiberEquiv.summable_iff.mp
  apply Summable.sum
  · exact summable_of_ne_finset_zero (s := Finset.univ) (by simp)
  · apply (tp12e_axis_product_summable b hb).congr
    intro a
    exact (tp12e_axisPair_thermal b a).symm

set_option maxHeartbeats 4000000 in
theorem tp12e_zeroFiber_thermal_sum (b : ℝ) (hb : 0 < b) :
    (∑' z : {z : ℤ × ℤ // z.1*z.2 = 0},
      tp12e_latticeThermal b z.val.1 z.val.2) =
      1 + tp12e_latticeSpinRow b 0 := by
  rw [← tp12e_zeroFiberEquiv.tsum_eq]
  have h := tp12e_zeroFiberEquiv.summable_iff.mpr (tp12e_zeroFiber_summable b hb)
  have hl : Summable (fun u : Unit => tp12e_latticeThermal b
      (tp12e_zeroFiberEquiv (Sum.inl u)).val.1
      (tp12e_zeroFiberEquiv (Sum.inl u)).val.2) :=
    summable_of_ne_finset_zero (s := Finset.univ) (by simp)
  have hr : Summable (fun a : ℕ × (Bool × Bool) => tp12e_latticeThermal b
      (tp12e_zeroFiberEquiv (Sum.inr a)).val.1
      (tp12e_zeroFiberEquiv (Sum.inr a)).val.2) := by
    apply (tp12e_axis_product_summable b hb).congr
    intro a
    exact (tp12e_axisPair_thermal b a).symm
  rw [Summable.tsum_sum hl hr]
  have h0 : (∑' u : Unit, tp12e_latticeThermal b
      (tp12e_zeroFiberEquiv (Sum.inl u)).val.1
      (tp12e_zeroFiberEquiv (Sum.inl u)).val.2) = 1 := by
    change (∑' _ : Unit, tp12e_latticeThermal b 0 0) = 1
    simp [tsum_fintype, tp12e_zeroVector_latticeThermal]
  have h1 : (∑' a : ℕ × (Bool × Bool), tp12e_latticeThermal b
      (tp12e_zeroFiberEquiv (Sum.inr a)).val.1
      (tp12e_zeroFiberEquiv (Sum.inr a)).val.2) = tp12e_latticeSpinRow b 0 := by
    rw [← tp12e_axis_thermal_sum b (tp12e_axis_base_summable b hb)]
    rw [← tp12e_axisEquiv.tsum_eq]
    rfl
  rw [h0, h1]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12e_nonzero_fiber_summable (b : ℝ) (j : ℤ) (hj : j ≠ 0) :
    Summable (fun z : {z : ℤ × ℤ // z.1*z.2 = j} =>
      tp12e_latticeThermal b z.val.1 z.val.2) := by
  apply (tp12e_signedDivisorEquiv j hj).summable_iff.mp
  exact summable_of_ne_finset_zero (s := Finset.univ) (by simp)

theorem tp12e_nonzero_fiber_phase_summable (b x : ℝ) (e : Bool)
    (j : ℤ) (hj : j ≠ 0) :
    Summable (fun z : {z : ℤ × ℤ // z.1*z.2 = j} =>
      tp12e_spinPhase e x j * tp12e_latticeThermal b z.val.1 z.val.2) :=
  (tp12e_nonzero_fiber_summable b j hj).mul_left _

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

def tp12e_spinFiberEquiv :
    (Σ j : ℤ, {z : ℤ × ℤ // z.1*z.2 = j}) ≃ ℤ × ℤ where
  toFun a := a.2.val
  invFun z := ⟨z.1*z.2, ⟨z,rfl⟩⟩
  left_inv := by
    rintro ⟨j,⟨z,h⟩⟩
    subst j
    rfl
  right_inv := by intro z; rfl

theorem tp12e_allFiber_thermal_sum (b : ℝ) (hb : 0 < b) (j : ℤ) :
    (∑' z : {z : ℤ × ℤ // z.1*z.2 = j},
      tp12e_latticeThermal b z.val.1 z.val.2) =
      tp12e_latticeSpinRow b j + (if j = 0 then 1 else 0) := by
  by_cases hj : j = 0
  · subst j
    rw [tp12e_zeroFiber_thermal_sum b hb]
    simp [add_comm]
  · rw [tp12e_nonzero_fiber_thermal_sum b j hj, if_neg hj, add_zero]

theorem tp12e_global_lattice_summable (y : ℝ) (hy : 0 < y) :
    Summable (fun z : ℤ × ℤ =>
      tp12e_latticeThermal (2*Real.pi*y) z.1 z.2) := by
  let b : ℝ := 2*Real.pi*y
  have hb : 0 < b := by dsimp [b]; positivity
  change Summable (fun z : ℤ × ℤ => tp12e_latticeThermal b z.1 z.2)
  apply tp12e_spinFiberEquiv.summable_iff.mp
  change Summable (fun a : Σ j : ℤ, {z : ℤ × ℤ // z.1*z.2 = j} =>
    tp12e_latticeThermal b a.2.val.1 a.2.val.2)
  apply (summable_sigma_of_nonneg (fun a => tp12e_latticeThermal_nonneg b _ _)).2
  constructor
  · intro j
    by_cases hj : j = 0
    · subst j
      exact tp12e_zeroFiber_summable b hb
    · exact tp12e_nonzero_fiber_summable b j hj
  · have hd : Summable (fun j : ℤ => if j = 0 then (1 : ℝ) else 0) := by
      apply summable_of_ne_finset_zero (s := {0})
      intro j hj
      have hn : j ≠ 0 := by simpa using hj
      simp [hn]
    have hs : Summable (tp12e_latticeSpinRow b) :=
      tp12e_latticeSpinRow_summable y hy
    apply (hs.add hd).congr
    intro j
    exact (tp12e_allFiber_thermal_sum b hb j).symm

theorem tp12e_global_lattice_summable_pos (b : ℝ) (hb : 0 < b) :
    Summable (fun z : ℤ × ℤ => tp12e_latticeThermal b z.1 z.2) := by
  have hp : 0 < 2 * Real.pi := by positivity
  have h := tp12e_global_lattice_summable (b / (2*Real.pi)) (div_pos hb hp)
  have he : 2*Real.pi*(b/(2*Real.pi)) = b := by
    field_simp
  rw [he] at h
  exact h

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

theorem tp12e_global_phase_abs_summable (e : Bool) (x b : ℝ) (hb : 0 < b) :
    Summable (fun z : ℤ × ℤ =>
      |tp12e_spinPhase e x (z.1*z.2) * tp12e_latticeThermal b z.1 z.2|) := by
  apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _ (tp12e_global_lattice_summable_pos b hb)
  intro z
  rw [abs_mul, abs_of_nonneg (tp12e_latticeThermal_nonneg b _ _)]
  exact (mul_le_mul_of_nonneg_right (tp12e_spinPhase_bound e x _) (tp12e_latticeThermal_nonneg b _ _)).trans_eq (one_mul _)

theorem tp12e_global_phase_summable (e : Bool) (x b : ℝ) (hb : 0 < b) :
    Summable (fun z : ℤ × ℤ =>
      tp12e_spinPhase e x (z.1*z.2) * tp12e_latticeThermal b z.1 z.2) := by
  apply Summable.of_norm
  simpa only [Real.norm_eq_abs] using tp12e_global_phase_abs_summable e x b hb

set_option maxHeartbeats 4000000 in
theorem tp12e_fullFiller_lattice (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) :
    tp12e_fullFiller e t = (if e then 0 else 1) + Real.sqrt t.val.2 *
      ∑' z : ℤ × ℤ, tp12e_spinPhase e t.val.1 (z.1*z.2) *
        tp12e_latticeThermal (2*Real.pi*t.val.2) z.1 z.2 := by
  let b := 2*Real.pi*t.val.2
  have hb : 0 < b := mul_pos (mul_pos (by norm_num) Real.pi_pos) t.property
  have hs := tp12e_spinFiberEquiv.summable_iff.mpr
    (tp12e_global_phase_summable e t.val.1 b hb)
  rw [tp12e_fullFiller_assembly, ← tp12e_spinFiberEquiv.tsum_eq]
  change _ = _ + Real.sqrt t.val.2 *
    ∑' a : Σ j : ℤ, {z : ℤ × ℤ // z.1*z.2 = j},
      tp12e_spinPhase e t.val.1 (a.2.val.1*a.2.val.2) *
        tp12e_latticeThermal b a.2.val.1 a.2.val.2
  change Summable (fun a : Σ j : ℤ, {z : ℤ × ℤ // z.1*z.2 = j} =>
    tp12e_spinPhase e t.val.1 (a.2.val.1*a.2.val.2) *
      tp12e_latticeThermal b a.2.val.1 a.2.val.2) at hs
  rw [hs.tsum_sigma]
  have hf (j : ℤ) : (∑' z : {z : ℤ × ℤ // z.1*z.2 = j},
      tp12e_spinPhase e t.val.1 (z.val.1*z.val.2) *
        tp12e_latticeThermal b z.val.1 z.val.2) =
      tp12e_spinPhase e t.val.1 j * tp12e_latticeSpinRow b j +
        (if j = 0 then (if e then 0 else 1) else 0) := by
    have hphase (z : {z : ℤ × ℤ // z.1*z.2 = j}) :
        tp12e_spinPhase e t.val.1 (z.val.1*z.val.2) = tp12e_spinPhase e t.val.1 j :=
      congrArg (tp12e_spinPhase e t.val.1) z.property
    simp only [hphase, tsum_mul_left, tp12e_allFiber_thermal_sum b hb, mul_add]
    by_cases hj : j = 0
    · subst j
      simp [tp12e_spinPhase_zero]
    · simp [hj]
  simp_rw [hf]
  have hd : Summable (fun j : ℤ => if j = 0 then (if e then (0 : ℝ) else 1) else 0) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro j hj
    have hn : j ≠ 0 := by simpa using hj
    simp [hn]
  have hm : Summable (fun j : ℤ => tp12e_spinPhase e t.val.1 j * tp12e_latticeSpinRow b j) :=
    tp12e_latticePhase_summable e t.val.1 t.val.2 t.property
  rw [hm.tsum_add hd]
  dsimp only [b]
  simp [tsum_ite_eq, add_comm]

theorem tp12e_radiusKernel_integrable (b : ℝ) (hb : 0 < b) (m n : ℤ) :
    Integrable (fun r : ℝ => tp12e_radiusWeight r *
      Real.exp (-b * tp12e_latticeEnergy m n r)) := by
  have hw : Integrable tp12e_radiusWeight := by
    unfold tp12e_radiusWeight
    simpa only [neg_mul, one_mul] using
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul
        ((Real.sqrt Real.pi)⁻¹)
  apply hw.mono'
  · apply Continuous.aestronglyMeasurable
    unfold tp12e_radiusWeight tp12e_latticeEnergy
    fun_prop
  · filter_upwards [] with r
    have he : 0 ≤ tp12e_latticeEnergy m n r := by
      unfold tp12e_latticeEnergy
      positivity
    have hp := (tp12e_radiusWeight_pos r).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp (Real.exp_pos _).le)]
    calc
      _ ≤ tp12e_radiusWeight r * 1 := mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hb.le he])) hp
      _ = _ := mul_one _

def tp12e_radiusPhaseKernel (e : Bool) (x b : ℝ) (z : ℤ × ℤ) (r : ℝ) : ℝ :=
  tp12e_spinPhase e x (z.1*z.2) *
    (tp12e_radiusWeight r * Real.exp (-b * tp12e_latticeEnergy z.1 z.2 r))

theorem tp12e_radiusPhase_interchange (e : Bool) (x b : ℝ) (hb : 0 < b) :
    (∑' z : ℤ × ℤ, tp12e_spinPhase e x (z.1*z.2) *
      tp12e_latticeThermal b z.1 z.2) =
    ∫ r : ℝ, ∑' z : ℤ × ℤ, tp12e_radiusPhaseKernel e x b z r := by
  have hF (z : ℤ × ℤ) : Integrable (tp12e_radiusPhaseKernel e x b z) :=
    (tp12e_radiusKernel_integrable b hb z.1 z.2).const_mul _
  have hn : Summable (fun z : ℤ × ℤ => ∫ r : ℝ, ‖tp12e_radiusPhaseKernel e x b z r‖) := by
    apply Summable.of_nonneg_of_le (fun z => integral_nonneg (fun _ => norm_nonneg _)) _
      (tp12e_global_lattice_summable_pos b hb)
    intro z
    unfold tp12e_latticeThermal
    apply integral_mono_ae (hF z).norm (tp12e_radiusKernel_integrable b hb z.1 z.2)
    filter_upwards [] with r
    have hk := mul_nonneg (tp12e_radiusWeight_pos r).le (Real.exp_pos (-b * tp12e_latticeEnergy z.1 z.2 r)).le
    rw [tp12e_radiusPhaseKernel, Real.norm_eq_abs, abs_mul, abs_of_nonneg hk]
    exact (mul_le_mul_of_nonneg_right (tp12e_spinPhase_bound e x _) hk).trans_eq (one_mul _)
  calc
    _ = ∑' z : ℤ × ℤ, ∫ r : ℝ, tp12e_radiusPhaseKernel e x b z r := by
      apply tsum_congr
      intro z
      unfold tp12e_radiusPhaseKernel tp12e_latticeThermal
      rw [integral_const_mul]
    _ = _ := integral_tsum_of_summable_integral_norm hF hn

theorem tp12e_fullFiller_integrated (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) :
    tp12e_fullFiller e t = (if e then 0 else 1) + Real.sqrt t.val.2 *
      (∫ r : ℝ, ∑' z : ℤ × ℤ,
        tp12e_radiusPhaseKernel e t.val.1 (2*Real.pi*t.val.2) z r) := by
  have hb : 0 < 2 * Real.pi * t.val.2 :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) t.property
  rw [tp12e_fullFiller_lattice, tp12e_radiusPhase_interchange e t.val.1 _ hb]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

def tp12e_thetaTerm (x y r : ℝ) (z : ℤ × ℤ) : ℂ :=
  Complex.exp (Complex.mk (-(2*Real.pi*y) * tp12e_latticeEnergy z.1 z.2 r)
    (2*Real.pi*((z.1*z.2 : ℤ) : ℝ)*x))

def tp12e_dualTerm (x y r : ℝ) (z : ℤ × ℤ) : ℝ :=
  Real.exp (-Real.pi * Real.exp (2*r) *
    (y^2 * (z.1 : ℝ)^2 + ((z.2 : ℝ) - x*(z.1 : ℝ))^2) / y)

theorem tp12e_gauss_Z (a : ℝ) (ha : 0 < a) :
    Summable (fun m : ℤ => Real.exp (-a * (m : ℝ)^2)) := by
  have h : Summable (fun n : ℕ => Real.exp (-a * (n : ℝ)^2)) := by
    apply Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) _
      (summable_geometric_of_lt_one (Real.exp_pos (-a)).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)))
    intro n
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have hn : (n : ℝ) ≤ (n : ℝ)^2 := by
      exact_mod_cast (show n ≤ n^2 by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left hn ha.le]
  apply Summable.of_nat_of_neg
  · simpa only [Int.cast_natCast] using h
  · simpa only [Int.cast_neg, neg_sq, Int.cast_natCast] using h

theorem tp12e_gauss_pair (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Summable (fun z : ℤ × ℤ =>
      Real.exp (-a * (z.1 : ℝ)^2) * Real.exp (-b * (z.2 : ℝ)^2)) :=
  (tp12e_gauss_Z a ha).mul_of_nonneg (tp12e_gauss_Z b hb)
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)

theorem tp12e_thetaTerm_summable (x y r : ℝ) (hy : 0 < y) :
    Summable (tp12e_thetaTerm x y r) := by
  apply Summable.of_norm
  apply (tp12e_gauss_pair (Real.pi*y*Real.exp (2*r)) (Real.pi*y*Real.exp (-2*r))
    (by positivity) (by positivity)).congr
  intro z
  rw [tp12e_thetaTerm, Complex.norm_exp, ← Real.exp_add]
  congr 1
  dsimp [tp12e_latticeEnergy]
  ring

theorem tp12e_dual_bound (x y a b : ℝ) :
    y^2 * (a^2 + b^2) ≤
      (y^2*a^2 + (b-x*a)^2) * (1 + 2*x^2 + 2*y^2) := by
  have h : 0 ≤ (1+2*x^2)*(b-x*a)^2 + 2*y^4*a^2 + y^2*(b-2*x*a)^2 := by
    positivity
  linarith only [h]

set_option maxHeartbeats 800000 in
theorem tp12e_dualTerm_summable (x y r : ℝ) (hy : 0 < y) :
    Summable (tp12e_dualTerm x y r) := by
  let D := 1 + 2*x^2 + 2*y^2
  have hD : 0 < D := by unfold D; positivity
  let c := Real.pi * Real.exp (2*r) * y / D
  have hc : 0 < c := by unfold c; positivity
  apply Summable.of_nonneg_of_le (fun z => (Real.exp_pos _).le) _
    (tp12e_gauss_pair c c hc hc)
  intro z
  rw [← Real.exp_add, Real.exp_le_exp]
  have h := tp12e_dual_bound x y (z.1 : ℝ) (z.2 : ℝ)
  change y^2 * ((z.1 : ℝ)^2 + (z.2 : ℝ)^2) ≤
    (y^2 * (z.1 : ℝ)^2 + ((z.2 : ℝ) - x*(z.1 : ℝ))^2) * D at h
  have hq : y / D * ((z.1 : ℝ)^2 + (z.2 : ℝ)^2) ≤
      (y^2 * (z.1 : ℝ)^2 + ((z.2 : ℝ) - x*(z.1 : ℝ))^2) / y := by
    apply (le_div_iff₀ hy).2
    rw [show y / D * ((z.1 : ℝ)^2 + (z.2 : ℝ)^2) * y =
      (y^2 * ((z.1 : ℝ)^2 + (z.2 : ℝ)^2)) / D by ring]
    exact (div_le_iff₀ hD).2 h
  have hh := mul_le_mul_of_nonneg_left hq (mul_pos Real.pi_pos (Real.exp_pos (2*r))).le
  unfold c
  calc
    _ = -(Real.pi * Real.exp (2*r) *
      ((y^2 * (z.1 : ℝ)^2 + ((z.2 : ℝ) - x*(z.1 : ℝ))^2) / y)) := by ring
    _ ≤ -(Real.pi * Real.exp (2*r) *
      (y / D * ((z.1 : ℝ)^2 + (z.2 : ℝ)^2))) := neg_le_neg hh
    _ = _ := by ring

theorem tp12e_poisson_prefactor (y r : ℝ) (hy : 0 < y) :
    (Real.sqrt y : ℂ) *
      (1 / ((y * Real.exp (-2*r) : ℝ) : ℂ) ^ (1 / 2 : ℂ)) =
      (Real.exp r : ℂ) := by
  have ha : 0 < y * Real.exp (-2*r) := mul_pos hy (Real.exp_pos _)
  have hc : ((y * Real.exp (-2*r) : ℝ) : ℂ) ^ (1/2 : ℂ) =
      (Real.sqrt (y * Real.exp (-2*r)) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ha.le]
    congr 1
    norm_num
  rw [hc, Real.sqrt_mul hy.le]
  have he : Real.sqrt (Real.exp (-2*r)) = (Real.exp r)⁻¹ := by
    rw [show -2*r = -r + -r by ring, Real.exp_add, ← sq,
      Real.sqrt_sq (Real.exp_pos _).le, Real.exp_neg]
  rw [he, Complex.ofReal_mul, Complex.ofReal_inv]
  have hs : (Real.sqrt y : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hy).ne'
  have hr : (Real.exp r : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos r).ne'
  field_simp [hs,hr] <;> ring


set_option maxHeartbeats 1200000 in
theorem tp12e_theta_split (x y r : ℝ) (m n : ℤ) :
    tp12e_thetaTerm x y r (m,n) =
      Complex.exp (-↑Real.pi * (y : ℂ) * ↑(Real.exp (2*r)) * (m : ℂ)^2) *
      Complex.exp (-↑Real.pi * ((y * Real.exp (-2*r) : ℝ) : ℂ) * (n : ℂ)^2 +
        2*↑Real.pi*(Complex.I * ↑x * (m : ℂ)) * (n : ℂ)) := by
  have hm (a b : ℝ) : Complex.mk a b = (a : ℂ) + (b : ℂ)*Complex.I := by
    apply Complex.ext <;> simp
  rw [tp12e_thetaTerm, ← Complex.exp_add, hm]
  congr 1
  dsimp only [tp12e_latticeEnergy]
  push_cast
  ring

set_option maxHeartbeats 1200000 in
theorem tp12e_dual_split (x y r : ℝ) (hy : 0 < y) (m k : ℤ) :
    Complex.exp (-↑Real.pi * (y : ℂ) * ↑(Real.exp (2*r)) * (m : ℂ)^2) *
      Complex.exp (-↑Real.pi / ((y * Real.exp (-2*r) : ℝ) : ℂ) *
        ((k : ℂ) + Complex.I * (Complex.I * ↑x * (m : ℂ)))^2) =
    (tp12e_dualTerm x y r (m,k) : ℂ) := by
  have hi : Complex.I * (Complex.I * ↑x * (m : ℂ)) = -((x : ℂ) * (m : ℂ)) := by
    rw [← mul_assoc, ← mul_assoc, Complex.I_mul_I]
    ring
  have he : Real.exp (-2*r) = (Real.exp (2*r))⁻¹ := by rw [neg_mul, Real.exp_neg]
  rw [hi, he, ← Complex.exp_add, tp12e_dualTerm, Complex.ofReal_exp]
  congr 1
  try dsimp only
  push_cast
  have ha : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hb : (Real.exp (2*r) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos (2*r)).ne'
  field_simp [ha,hb] <;> ring

theorem tp12e_row_poisson (x y r : ℝ) (hy : 0 < y) (m : ℤ) :
    (Real.sqrt y : ℂ) * (∑' n : ℤ, tp12e_thetaTerm x y r (m,n)) =
      (Real.exp r : ℂ) * (∑' k : ℤ, (tp12e_dualTerm x y r (m,k) : ℂ)) := by
  have h := tp12e_partial_poisson r x y hy m
  try dsimp only at h
  simp_rw [tp12e_theta_split x y r m, ← tp12e_dual_split x y r hy m]
  rw [tsum_mul_left, tsum_mul_left, h, ← tp12e_poisson_prefactor y r hy]
  ring

theorem tp12e_theta_poisson (x y r : ℝ) (hy : 0 < y) :
    (Real.sqrt y : ℂ) * (∑' z : ℤ × ℤ, tp12e_thetaTerm x y r z) =
      (Real.exp r : ℂ) * ((∑' z : ℤ × ℤ, tp12e_dualTerm x y r z : ℝ) : ℂ) := by
  rw [(tp12e_thetaTerm_summable x y r hy).tsum_prod,
      (tp12e_dualTerm_summable x y r hy).tsum_prod]
  simp_rw [Complex.ofReal_tsum]
  rw [← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr (tp12e_row_poisson x y r hy)

def tp12e_quarterTurn : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun z := (-z.2, z.1)
  invFun z := (z.2, -z.1)
  left_inv z := by simp
  right_inv z := by simp

set_option maxHeartbeats 1500000 in
theorem tp12e_dual_S (x y r : ℝ) (hy : 0 < y) (z : ℤ × ℤ) :
    tp12e_dualTerm (-x/(x^2+y^2)) (y/(x^2+y^2)) r (tp12e_quarterTurn z) =
      tp12e_dualTerm x y r z := by
  have h : 0 < x^2+y^2 := by positivity
  unfold tp12e_dualTerm
  congr 1
  change -Real.pi * Real.exp (2*r) *
    ((y/(x^2+y^2))^2 * ((-z.2 : ℤ) : ℝ)^2 +
      ((z.1 : ℝ) - (-x/(x^2+y^2))*((-z.2 : ℤ) : ℝ))^2) / (y/(x^2+y^2)) = _
  rw [Int.cast_neg]
  field_simp [hy,h] <;> ring

theorem tp12e_theta_S (x y r : ℝ) (hy : 0 < y) :
    (Real.sqrt (y/(x^2+y^2)) : ℂ) *
        (∑' z, tp12e_thetaTerm (-x/(x^2+y^2)) (y/(x^2+y^2)) r z) =
      (Real.sqrt y : ℂ) * (∑' z, tp12e_thetaTerm x y r z) := by
  have hy' : 0 < y/(x^2+y^2) := by positivity
  rw [tp12e_theta_poisson _ _ _ hy', tp12e_theta_poisson _ _ _ hy]
  have h := tp12e_quarterTurn.tsum_eq
    (tp12e_dualTerm (-x/(x^2+y^2)) (y/(x^2+y^2)) r)
  simp_rw [tp12e_dual_S x y r hy] at h
  rw [h]


def tp12e_Spoint (t : {t : ℝ × ℝ // 0 < t.2}) :
    {t : ℝ × ℝ // 0 < t.2} :=
  ⟨(-t.val.1 / (t.val.1^2 + t.val.2^2), t.val.2 / (t.val.1^2 + t.val.2^2)),
    div_pos t.property (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos t.property _))⟩

theorem tp12e_radiusPhase_projection (e : Bool) (x y r : ℝ) (hy : 0 < y) :
    Real.sqrt y * (∑' z, tp12e_radiusPhaseKernel e x (2*Real.pi*y) z r) =
    tp12e_radiusWeight r *
      (if e then ((Real.sqrt y : ℂ) * ∑' z, tp12e_thetaTerm x y r z).im
       else ((Real.sqrt y : ℂ) * ∑' z, tp12e_thetaTerm x y r z).re) := by
  have h := tp12e_thetaTerm_summable x y r hy
  cases e
  · simp only [Bool.false_eq_true, if_false, Complex.re_ofReal_mul, Complex.re_tsum h]
    rw [mul_left_comm (tp12e_radiusWeight r) (Real.sqrt y), ← tsum_mul_left (a := tp12e_radiusWeight r)]
    congr 1
    apply tsum_congr
    intro z
    simp only [tp12e_radiusPhaseKernel, tp12e_spinPhase, Bool.false_eq_true, if_false,
      tp12e_thetaTerm, Complex.exp_re]
    try dsimp only
    ring
  · simp only [if_true, Complex.im_ofReal_mul, Complex.im_tsum h]
    rw [mul_left_comm (tp12e_radiusWeight r) (Real.sqrt y), ← tsum_mul_left (a := tp12e_radiusWeight r)]
    congr 1
    apply tsum_congr
    intro z
    simp only [tp12e_radiusPhaseKernel, tp12e_spinPhase, if_true, tp12e_thetaTerm, Complex.exp_im]
    try dsimp only
    ring

theorem tp12e_fullFiller_S (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) :
    tp12e_fullFiller e (tp12e_Spoint t) = tp12e_fullFiller e t := by
  rw [tp12e_fullFiller_integrated, tp12e_fullFiller_integrated,
    ← integral_const_mul, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with r
  rw [tp12e_radiusPhase_projection _ _ _ _ (tp12e_Spoint t).property,
      tp12e_radiusPhase_projection _ _ _ _ t.property]
  dsimp only [tp12e_Spoint]
  rw [tp12e_theta_S _ _ _ t.property]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open scoped MatrixGroups

def tp12e_upperPoint (z : ℍ) : {t : ℝ × ℝ // 0 < t.2} :=
  ⟨(z.re,z.im),z.im_pos⟩

theorem tp12e_upperPoint_T (z : ℍ) (n : ℤ) :
    tp12e_upperPoint (ModularGroup.T ^ n • z) =
      ⟨(z.re + (n : ℝ),z.im),z.im_pos⟩ := by
  apply Subtype.ext
  simp only [tp12e_upperPoint, ModularGroup.re_T_zpow_smul, ModularGroup.im_T_zpow_smul]

theorem tp12e_upperPoint_S (z : ℍ) :
    tp12e_upperPoint (ModularGroup.S • z) = tp12e_Spoint (tp12e_upperPoint z) := by
  apply Subtype.ext
  rw [UpperHalfPlane.modular_S_smul]
  apply Prod.ext
  · change ((-(z : ℂ))⁻¹).re = -z.re / (z.re^2+z.im^2)
    simp [Complex.inv_re, Complex.normSq, pow_two, neg_div]
  · change ((-(z : ℂ))⁻¹).im = z.im / (z.re^2+z.im^2)
    simp [Complex.inv_im, Complex.normSq, pow_two, neg_div]

theorem tp12e_fullFiller_upper_T (e : Bool) (z : ℍ) (n : ℤ) :
    tp12e_fullFiller e (tp12e_upperPoint (ModularGroup.T ^ n • z)) =
      tp12e_fullFiller e (tp12e_upperPoint z) := by
  rw [tp12e_upperPoint_T]
  exact tp12e_fullFiller_translate e (tp12e_upperPoint z) n

theorem tp12e_fullFiller_upper_S (e : Bool) (z : ℍ) :
    tp12e_fullFiller e (tp12e_upperPoint (ModularGroup.S • z)) =
      tp12e_fullFiller e (tp12e_upperPoint z) := by
  rw [tp12e_upperPoint_S]
  exact tp12e_fullFiller_S e (tp12e_upperPoint z)

theorem tp12e_euclidean_step (g : SL(2, ℤ)) (hc : g 1 0 ≠ 0) :
    ((ModularGroup.S * ModularGroup.T ^ (-(g 0 0 / g 1 0)) * g) 1 0).natAbs <
      (g 1 0).natAbs := by
  have he : (ModularGroup.S * ModularGroup.T ^ (-(g 0 0 / g 1 0)) * g) 1 0 =
      g 0 0 % g 1 0 := by
    simp only [coe_mul, ModularGroup.coe_S, ModularGroup.coe_T_zpow, Matrix.mul_fin_two]
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    have hd := Int.emod_add_ediv (g 0 0) (g 1 0)
    nlinarith only [hd]
  rw [he]
  have hp := Int.emod_nonneg (g 0 0) hc
  have hl := Int.emod_lt_abs (g 0 0) hc
  have ha : |g 0 0 % g 1 0| = g 0 0 % g 1 0 := abs_of_nonneg hp
  have hb : |g 0 0 % g 1 0| < |g 1 0| := by rw [ha]; exact hl
  exact_mod_cast (show ((g 0 0 % g 1 0).natAbs : ℤ) < ((g 1 0).natAbs : ℤ) by
    simpa only [Int.natCast_natAbs] using hb)

set_option maxHeartbeats 1000000 in
theorem tp12e_fullFiller_modular (e : Bool) (g : SL(2, ℤ)) (z : ℍ) :
    tp12e_fullFiller e (tp12e_upperPoint (g • z)) =
      tp12e_fullFiller e (tp12e_upperPoint z) := by
  generalize hn : (g 1 0).natAbs = n
  induction n using Nat.strong_induction_on generalizing g with
  | h n ih =>
    by_cases hc : g 1 0 = 0
    · obtain ⟨k,hk⟩ := ModularGroup.exists_eq_T_zpow_of_c_eq_zero hc
      rw [hk z]
      exact tp12e_fullFiller_upper_T e z k
    · let k : ℤ := -(g 0 0 / g 1 0)
      let h : SL(2, ℤ) := ModularGroup.S * ModularGroup.T ^ k * g
      have hd : (h 1 0).natAbs < n := by
        rw [← hn]
        exact tp12e_euclidean_step g hc
      have hi := ih (h 1 0).natAbs hd h rfl
      change tp12e_fullFiller e (tp12e_upperPoint
        ((ModularGroup.S * ModularGroup.T ^ k * g) • z)) = _ at hi
      rw [MulAction.mul_smul, MulAction.mul_smul,
        tp12e_fullFiller_upper_S, tp12e_fullFiller_upper_T] at hi
      exact hi

end
end WP14.Terminal
