import Mathlib
import EMB.Foundations.Part5

/-! Material shared by all five gates. -/

open MeasureTheory Set
open scoped ENNReal

namespace WP14.Terminal
noncomputable section

/-!
Proposition 3.1, Step E: strict threshold exclusion for every positive
barycenter. This uses the positive barycenter conclusion of the certified
Proposition 2.1, and introduces no modular-invariance or positivity interface.
The concrete Steps A-D are not asserted here.
-/

theorem tp11_emb02_generated_twist_strict
    (a u : ℝ) (hu : 0 < u) : a < a + u ^ 2 := by
  have hs : 0 < u ^ 2 := sq_pos_of_pos hu
  linarith

theorem tp11_emb02_generated_not_subthreshold
    (a u E : ℝ) (hu : 0 < u) (hE : E < a) :
    E ≠ a + u ^ 2 := by
  have ht := tp11_emb02_generated_twist_strict a u hu
  intro heq
  linarith

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

/-! Cumulative Gate A development. Preserve R51 and Step E of R01.
    Recover the certified Gaussian scalar identity and prove the concrete
    modular T-generator law for the actual physical probes. -/

theorem tp11_emb02_scalar_constant_gaussian
    (y : ℝ) (hy : 0 < y) :
    2 * Real.sqrt (2 * y) *
      (∫ u in Ioi (0 : ℝ), Real.exp (-(2 * Real.pi * y) * u ^ 2) ∂volume) = 1 := by
  rw [integral_gaussian_Ioi]
  have hden : 0 < 2 * y := by positivity
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hr : Real.pi / (2 * Real.pi * y) = (2 * y)⁻¹ := by
    field_simp
    <;> ring
  rw [hr]
  calc
    2 * Real.sqrt (2 * y) * (Real.sqrt ((2 * y)⁻¹) / 2)
        = Real.sqrt (2 * y) * Real.sqrt ((2 * y)⁻¹) := by ring
    _ = Real.sqrt ((2 * y) * ((2 * y)⁻¹)) := by
      rw [Real.sqrt_mul (le_of_lt hden)]
    _ = 1 := by rw [mul_inv_cancel₀ (ne_of_gt hden)]; norm_num


def tp11_translation (t : {t : ℝ × ℝ // 0 < t.2}) :
    {t : ℝ × ℝ // 0 < t.2} := ⟨(t.val.1 + 1, t.val.2), t.property⟩

theorem tp11_translation_partition_probe (e : Bool)
    (t : {t : ℝ × ℝ // 0 < t.2}) (j : ℤ) (u : ℝ) :
    tp12_partition_probe e (tp11_translation t) j u =
      tp12_partition_probe e t j u := by
  unfold tp12_partition_probe tp11_translation
  change Real.exp (-(2 * Real.pi * t.val.2) * (|(j : ℝ)| + u^2)) *
    (if e then Real.sin (2 * Real.pi * (j : ℝ) * (t.val.1 + 1))
     else Real.cos (2 * Real.pi * (j : ℝ) * (t.val.1 + 1))) =
    Real.exp (-(2 * Real.pi * t.val.2) * (|(j : ℝ)| + u^2)) *
    (if e then Real.sin (2 * Real.pi * (j : ℝ) * t.val.1)
     else Real.cos (2 * Real.pi * (j : ℝ) * t.val.1))
  have hp : 2 * Real.pi * (j : ℝ) * (t.val.1 + 1) =
      2 * Real.pi * (j : ℝ) * t.val.1 + (j : ℝ) * (2 * Real.pi) := by ring
  rw [hp, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

theorem tp11_translation_fixed_probe (e : Bool)
    (t : {t : ℝ × ℝ // 0 < t.2}) (j : ℤ) (E : ℝ) :
    tp11_fixed_probe e (tp11_translation t) j E =
      tp11_fixed_probe e t j E := by
  unfold tp11_fixed_probe tp11_translation
  change Real.exp (-(2 * Real.pi * t.val.2) * E) *
    (if e then Real.sin (2 * Real.pi * (j : ℝ) * (t.val.1 + 1))
     else Real.cos (2 * Real.pi * (j : ℝ) * (t.val.1 + 1))) =
    Real.exp (-(2 * Real.pi * t.val.2) * E) *
    (if e then Real.sin (2 * Real.pi * (j : ℝ) * t.val.1)
     else Real.cos (2 * Real.pi * (j : ℝ) * t.val.1))
  have hp : 2 * Real.pi * (j : ℝ) * (t.val.1 + 1) =
      2 * Real.pi * (j : ℝ) * t.val.1 + (j : ℝ) * (2 * Real.pi) := by ring
  rw [hp, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

theorem tp11_translation_fixed_signed_row (S : TP11SignedDiscrete)
    (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) (j : ℤ) :
    tp11_fixed_signed_row S e (tp11_translation t) j =
      tp11_fixed_signed_row S e t j := by
  unfold tp11_fixed_signed_row
  apply tsum_congr
  intro n
  rw [tp11_translation_fixed_probe]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

/-! R05: discharging the exact background and individual cellwise hypotheses
of R51 for the concrete translation generator. Keep R51 unchanged; never
re-expand its long fixed-point conclusion in the new theorem statement. -/

theorem tp11_T_background_invariant
    (P : NormalizedInputs ℤ) (S : TP11SignedDiscrete)
    (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) :
    Real.sqrt (tp11_translation t).val.2 *
      tsum (fun j : ℤ => tp11_fixed_signed_row S e (tp11_translation t) j +
        (∫ u, P.p0 j u * tp12_partition_probe e (tp11_translation t) j u ∂μh)) =
    Real.sqrt t.val.2 *
      tsum (fun j : ℤ => tp11_fixed_signed_row S e t j +
        (∫ u, P.p0 j u * tp12_partition_probe e t j u ∂μh)) := by
  simp_rw [tp11_translation_fixed_signed_row, tp11_translation_partition_probe]
  rfl

theorem tp11_T_cellwise_invariant
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1)) :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
    ∀ (f : region μ) e t (z : ℤ × ℕ),
      let Q := fun t => tp10_balanced_contribution
        (fun z : ℤ × ℕ => tp12_partition_probe e t z.1
          (barycenter (A.p f z.1) (A.local_rec f z.1) z.2))
        (fun z : ℤ × ℕ => ∫ u, tp12_partition_probe e t z.1 u
          ∂(quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure)
        (fun z : ℤ × (ℤ × ℕ) => ∫ u, P.W z.1 u *
          tp12_partition_probe e t z.1 u *
          term A (positiveWrapper K) f z.1 u z.2 ∂μh) z
      Real.sqrt (tp11_translation t).val.2 * Q (tp11_translation t) =
        Real.sqrt t.val.2 * Q t := by
  dsimp only
  intro f e t z
  try dsimp only
  unfold tp10_balanced_contribution
  simp_rw [tp11_translation_partition_probe]
  rfl

/-! The exact R51 invariance obligations have now been discharged for T.
This theorem extracts a deliberately *small* conclusion of the unchanged
R51 full theorem, preventing gigantic dependent definitional equality
elaboration. The full R51 conclusions remain certified and available. -/
set_option maxHeartbeats 1000000 in
theorem tp11_T_partition_exists
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ),
      (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hq : ∀ b : ℝ, 0 < b → ∀ j : ℤ, IntegrableOn
      (fun u => (P.p0 j u + P.W j u) *
        Real.exp (-b*(|(j : ℝ)|+u^2))) (Ici 0) volume)
    (ht : ∀ b : ℝ, 0 < b → Summable (fun j : ℤ =>
      ∫ u in Ioi (0 : ℝ), (P.p0 j u + P.W j u) *
        Real.exp (-b*(|(j : ℝ)|+u^2)) ∂volume))
    (S : TP11SignedDiscrete)
    (schauder : let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) → ∃ f, T f = f) :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let A := band (normalizedInputs μ ha P)
    ∃ f : region μ,
      ∀ t : {t : ℝ × ℝ // 0 < t.2},
        let Z := fun t => Complex.mk
          (Real.sqrt t.val.2 * tsum (fun j => tp11_fixed_signed_row S false t j +
            tsum (fun n : ℕ => tp12_partition_probe false t j
              (barycenter (A.p f j) (A.local_rec f j) n))))
          (Real.sqrt t.val.2 * tsum (fun j => tp11_fixed_signed_row S true t j +
            tsum (fun n : ℕ => tp12_partition_probe true t j
              (barycenter (A.p f j) (A.local_rec f j) n))))
        Z (tp11_translation t) = Z t := by
  have h := proposition_2_1_signed_discrete_cellwise_normalized
    P K hw hs hb hq ht S schauder
    (fun (_ : Unit) => tp11_translation)
    (by intro e g t
        exact tp11_T_background_invariant P S e t)
    (by
      dsimp only
      intro f e g t z
      exact tp11_T_cellwise_invariant P K hw f e t z)
  dsimp only at h ⊢
  obtain ⟨T, f, hresp, hfix, hcancel, hbound, hpos, hinj,
    hfin, hthermal, hmod⟩ := h
  exact ⟨f, fun t => hmod () t⟩

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open Wariorge.BalancedPoincare Wariorge.SpinfulSpectralTests
open scoped BigOperators

/-! Gate A, concrete S transformation on modular lower rows.
The denominator identity is the geometric input for reindexing the actual
nonidentity modular images. No modular-invariance hypothesis is added. -/

def tp11_S_lower_row : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun r := (r.2, -r.1)
  invFun r := (-r.2, r.1)
  left_inv := by
    intro r
    cases r
    simp
  right_inv := by
    intro r
    cases r
    simp

theorem tp11_S_lower_row_denominator (t : Torus) (r : ℤ × ℤ) :
    denominator (Smove t) (tp11_S_lower_row r) *
      (t.x ^ 2 + t.y ^ 2) = denominator t r := by
  have hq : t.x ^ 2 + t.y ^ 2 ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg t.x) (sq_pos_of_pos t.hy))
  dsimp [denominator, tp11_S_lower_row, Smove]
  field_simp
  ring

theorem tp11_S_lower_row_tsum (f : (ℤ × ℤ) → ℂ)
    (hf : Summable f) :
    (∑' r, f (tp11_S_lower_row r)) = ∑' r, f r := by
  exact (tp10_classical_coset_rules (ℤ × ℤ)).permutation_sum
    tp11_S_lower_row f hf

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open Matrix Matrix.SpecialLinearGroup ModularGroup
open Wariorge.BalancedPoincare
open scoped MatrixGroups

/-! Gate A, the actual SL(2,Z) primitive-row parametrization.
    This is a direct specialization of certified Mathlib theorems;
    neither primality nor existence of modular lifts is assumed. -/

def tp11_modular_lower_row (g : SL(2, ℤ)) : ℤ × ℤ :=
  ((↑g : Matrix (Fin 2) (Fin 2) ℤ) 1 0,
   (↑g : Matrix (Fin 2) (Fin 2) ℤ) 1 1)

theorem tp11_modular_lower_row_coprime (g : SL(2, ℤ)) :
    IsCoprime (tp11_modular_lower_row g).1
      (tp11_modular_lower_row g).2 := by
  exact ModularGroup.bottom_row_coprime g

theorem tp11_primitive_lower_row_lift
    (p : Fin 2 → ℤ) (hp : IsCoprime (p 0) (p 1)) :
    ∃ g : SL(2, ℤ),
      ((↑g : Matrix (Fin 2) (Fin 2) ℤ) 1) = p := by
  obtain ⟨g, _, hg⟩ := (ModularGroup.bottom_row_surj (R := ℤ)) hp
  exact ⟨g, hg⟩

theorem tp11_modular_lower_row_range :
    Set.range tp11_modular_lower_row =
      {p : ℤ × ℤ | IsCoprime p.1 p.2} := by
  ext p
  constructor
  · rintro ⟨g, rfl⟩
    exact tp11_modular_lower_row_coprime g
  · intro hp
    obtain ⟨g, hg⟩ :=
      tp11_primitive_lower_row_lift (![p.1, p.2]) (by simpa using hp)
    refine ⟨g, ?_⟩
    apply Prod.ext
    · exact congrFun hg 0
    · exact congrFun hg 1

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open Matrix Matrix.SpecialLinearGroup ModularGroup
open scoped MatrixGroups

/-! A concrete modular S-generator computation on primitive lower rows.
    This identifies the action of genuine SL(2,Z) right multiplication
    rather than introducing an abstract coset-action hypothesis. -/

theorem tp11_S_lower_row_right_mul (g : SL(2, ℤ)) :
    tp11_modular_lower_row (g * ModularGroup.S) =
      tp11_S_lower_row (tp11_modular_lower_row g) := by
  simp [tp11_modular_lower_row, tp11_S_lower_row,
    Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S,
    Matrix.mul_apply, Fin.sum_univ_two]
    
theorem tp11_primitive_S_row_coprime (p : ℤ × ℤ)
    (hp : IsCoprime p.1 p.2) :
    IsCoprime (tp11_S_lower_row p).1 (tp11_S_lower_row p).2 := by
  obtain ⟨g, hg⟩ := (tp11_modular_lower_row_range).symm ▸
    (show p ∈ {q : ℤ × ℤ | IsCoprime q.1 q.2} from hp)
  rw [← hg, ← tp11_S_lower_row_right_mul]
  exact tp11_modular_lower_row_coprime (g * ModularGroup.S)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open scoped MatrixGroups

theorem tp11_same_row_relative_c_zero (g h : SL(2, ℤ))
    (hr : tp11_modular_lower_row g = tp11_modular_lower_row h) :
    (↑(g * h⁻¹) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by
  have hc := congrArg Prod.fst hr
  have hd := congrArg Prod.snd hr
  change (↑g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 =
    (↑h : Matrix (Fin 2) (Fin 2) ℤ) 1 0 at hc
  change (↑g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 =
    (↑h : Matrix (Fin 2) (Fin 2) ℤ) 1 1 at hd
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hc, hd]
  <;> ring

theorem tp11_same_row_translation (g h : SL(2, ℤ))
    (hr : tp11_modular_lower_row g = tp11_modular_lower_row h) :
    ∃ n : ℤ, ∀ z : ℍ, g • z = ModularGroup.T ^ n • (h • z) := by
  obtain ⟨n, hn⟩ := ModularGroup.exists_eq_T_zpow_of_c_eq_zero
    (tp11_same_row_relative_c_zero g h hr)
  refine ⟨n, fun z => ?_⟩
  have hh := hn (h • z)
  calc
    g • z = (g * h⁻¹ * h) • z := by rw [mul_assoc, inv_mul_cancel, mul_one]
    _ = (g * h⁻¹) • (h • z) := by
      exact MulAction.mul_smul (g * h⁻¹) h z
    _ = ModularGroup.T ^ n • (h • z) := hh

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open Wariorge.BalancedPoincare Wariorge.SpinfulSpectralTests
open scoped MatrixGroups

theorem tp11_signed_row_translation (g h : SL(2, ℤ))
    (hr : tp11_modular_lower_row g = tp11_modular_lower_row h ∨
      tp11_modular_lower_row g = tp11_modular_lower_row (-h)) :
    ∃ n : ℤ, ∀ z : ℍ, g • z = ModularGroup.T ^ n • (h • z) := by
  rcases hr with hr | hr
  · exact tp11_same_row_translation g h hr
  · obtain ⟨n, hn⟩ := tp11_same_row_translation g (-h) hr
    exact ⟨n, fun z => by simpa only [SL_neg_smul] using hn z⟩

def tp11_upper_torus (z : ℍ) : Torus := ⟨z.re, z.im, z.im_pos⟩

theorem tp11_integer_translation_phase (z : ℍ) (n j : ℤ) :
    rowPhase (tp11_upper_torus (ModularGroup.T ^ n • z)) j =
      rowPhase (tp11_upper_torus z) j := by
  unfold rowPhase energyReading phase beta tp11_upper_torus
  simp only [ModularGroup.re_T_zpow_smul, ModularGroup.im_T_zpow_smul]
  have hp : 2 * Real.pi * (z.re + (n : ℝ)) * (j : ℝ) =
      2 * Real.pi * z.re * (j : ℝ) + ((j * n : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [hp, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem tp11_S_phase_reindex (g h : SL(2, ℤ)) (z : ℍ) (j : ℤ)
    (hr : tp11_modular_lower_row (g * ModularGroup.S) = tp11_modular_lower_row h ∨
      tp11_modular_lower_row (g * ModularGroup.S) = tp11_modular_lower_row (-h)) :
    rowPhase (tp11_upper_torus (g • (ModularGroup.S • z))) j =
      rowPhase (tp11_upper_torus (h • z)) j := by
  obtain ⟨n, hn⟩ := tp11_signed_row_translation (g * ModularGroup.S) h hr
  calc
    _ = rowPhase (tp11_upper_torus ((g * ModularGroup.S) • z)) j := by
      rw [MulAction.mul_smul]
    _ = rowPhase (tp11_upper_torus (ModularGroup.T ^ n • (h • z))) j := by rw [hn z]
    _ = _ := tp11_integer_translation_phase (h • z) n j

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open Wariorge.BalancedPoincare Wariorge.SpinfulSpectralTests
open scoped MatrixGroups

def tp11_rowSign (p : ℤ × ℤ) : ℤ × ℤ := (-p.1, -p.2)

def tp11_signedRowSetoid : Setoid (ℤ × ℤ) where
  r p q := p = q ∨ p = tp11_rowSign q
  iseqv := {
    refl := fun p => Or.inl rfl
    symm := by
      intro p q h
      rcases h with h | h
      · exact Or.inl h.symm
      · right
        rw [h]
        cases q
        simp [tp11_rowSign]
    trans := by
      intro p q r hp hq
      rcases hp with hp | hp <;> rcases hq with hq | hq
      · exact Or.inl (hp.trans hq)
      · exact Or.inr (hp.trans hq)
      · exact Or.inr (hp.trans (congrArg tp11_rowSign hq))
      · left
        rw [hp, hq]
        cases r
        simp [tp11_rowSign] }

theorem tp11_S_sign_compatible (p q : ℤ × ℤ)
    (h : tp11_signedRowSetoid.r p q) :
    tp11_signedRowSetoid.r (tp11_S_lower_row p) (tp11_S_lower_row q) := by
  change p = q ∨ p = tp11_rowSign q at h
  change tp11_S_lower_row p = tp11_S_lower_row q ∨
    tp11_S_lower_row p = tp11_rowSign (tp11_S_lower_row q)
  rcases h with h | h
  · exact Or.inl (congrArg tp11_S_lower_row h)
  · right
    rw [h]
    cases q
    simp [tp11_S_lower_row, tp11_rowSign]

def tp11_signedRowS : Quotient tp11_signedRowSetoid → Quotient tp11_signedRowSetoid :=
  Quotient.map tp11_S_lower_row tp11_S_sign_compatible

theorem tp11_signedRowS_involution :
    Function.Involutive tp11_signedRowS := by
  intro q
  induction q using Quotient.inductionOn with
  | _ p =>
    apply Quotient.sound
    change tp11_S_lower_row (tp11_S_lower_row p) = p ∨
      tp11_S_lower_row (tp11_S_lower_row p) = tp11_rowSign p
    right
    cases p
    simp [tp11_S_lower_row, tp11_rowSign]

def tp11_signedRowSEquiv : Quotient tp11_signedRowSetoid ≃ Quotient tp11_signedRowSetoid :=
  ⟨tp11_signedRowS, tp11_signedRowS, tp11_signedRowS_involution,
    tp11_signedRowS_involution⟩

def tp11_primitiveClass : Set (Quotient tp11_signedRowSetoid) :=
  Set.range (fun g : SL(2, ℤ) => Quotient.mk tp11_signedRowSetoid (tp11_modular_lower_row g))

theorem tp11_primitiveClass_S (q : Quotient tp11_signedRowSetoid)
    (hq : q ∈ tp11_primitiveClass) :
    tp11_signedRowS q ∈ tp11_primitiveClass := by
  obtain ⟨g, rfl⟩ := hq
  refine ⟨g * ModularGroup.S, ?_⟩
  change Quotient.mk tp11_signedRowSetoid (tp11_modular_lower_row (g * ModularGroup.S)) =
    Quotient.mk tp11_signedRowSetoid (tp11_S_lower_row (tp11_modular_lower_row g))
  rw [tp11_S_lower_row_right_mul]

def tp11_primitiveClassSEquiv : tp11_primitiveClass ≃ tp11_primitiveClass where
  toFun q := ⟨tp11_signedRowS q.val, tp11_primitiveClass_S q.val q.property⟩
  invFun q := ⟨tp11_signedRowS q.val, tp11_primitiveClass_S q.val q.property⟩
  left_inv q := Subtype.ext (tp11_signedRowS_involution q.val)
  right_inv q := Subtype.ext (tp11_signedRowS_involution q.val)

theorem tp11_primitiveClass_global_reindex (F : tp11_primitiveClass → ℂ)
    (hF : Summable F) :
    (∑' q, F (tp11_primitiveClassSEquiv q)) = ∑' q, F q :=
  (tp10_classical_coset_rules tp11_primitiveClass).permutation_sum
    tp11_primitiveClassSEquiv F hF

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open Wariorge.BalancedPoincare Wariorge.SpinfulSpectralTests
open scoped MatrixGroups

def tp11_cosetRep (q : tp11_primitiveClass) : SL(2, ℤ) :=
  Classical.choose q.property

theorem tp11_cosetRep_spec (q : tp11_primitiveClass) :
    Quotient.mk tp11_signedRowSetoid (tp11_modular_lower_row (tp11_cosetRep q)) =
      q.val := Classical.choose_spec q.property

theorem tp11_cosetRep_row_injective :
    Function.Injective (fun q : tp11_primitiveClass =>
      tp11_modular_lower_row (tp11_cosetRep q)) := by
  intro q r h
  apply Subtype.ext
  calc
    q.val = Quotient.mk tp11_signedRowSetoid
        (tp11_modular_lower_row (tp11_cosetRep q)) :=
      (tp11_cosetRep_spec q).symm
    _ = Quotient.mk tp11_signedRowSetoid
        (tp11_modular_lower_row (tp11_cosetRep r)) := congrArg _ h
    _ = r.val := tp11_cosetRep_spec r

theorem tp11_cosetRep_row_nonzero (q : tp11_primitiveClass) :
    tp11_modular_lower_row (tp11_cosetRep q) ≠ (0,0) := by
  intro h
  have hc := tp11_modular_lower_row_coprime (tp11_cosetRep q)
  rw [h] at hc
  norm_num [IsCoprime] at hc

def tp11_torus_upper (t : Torus) : ℍ :=
  ⟨Complex.mk t.x t.y, t.hy⟩

theorem tp11_actual_image_height (g : SL(2, ℤ)) (t : Torus) :
    (tp11_upper_torus (g • tp11_torus_upper t)).y =
      t.y / denominator t (tp11_modular_lower_row g) := by
  change (g • tp11_torus_upper t).im = _
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply]
  congr 1
  simp [tp11_torus_upper, tp11_modular_lower_row, denominator,
    Complex.normSq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  <;> ring

def tp11_actualCosetGeometry : CosetGeometry tp11_primitiveClass where
  row q := tp11_modular_lower_row (tp11_cosetRep q)
  row_injective := tp11_cosetRep_row_injective
  row_nonzero := tp11_cosetRep_row_nonzero
  image q t := tp11_upper_torus (tp11_cosetRep q • tp11_torus_upper t)
  image_height q t := tp11_actual_image_height (tp11_cosetRep q) t

theorem tp11_cosetRep_S_relation (q : tp11_primitiveClass) :
    tp11_modular_lower_row (tp11_cosetRep q * ModularGroup.S) =
      tp11_modular_lower_row (tp11_cosetRep (tp11_primitiveClassSEquiv q)) ∨
    tp11_modular_lower_row (tp11_cosetRep q * ModularGroup.S) =
      tp11_modular_lower_row (-tp11_cosetRep (tp11_primitiveClassSEquiv q)) := by
  have h : Quotient.mk tp11_signedRowSetoid
      (tp11_modular_lower_row (tp11_cosetRep q * ModularGroup.S)) =
      Quotient.mk tp11_signedRowSetoid
        (tp11_modular_lower_row (tp11_cosetRep (tp11_primitiveClassSEquiv q))) := by
    rw [tp11_cosetRep_spec, tp11_S_lower_row_right_mul]
    change tp11_signedRowS (Quotient.mk tp11_signedRowSetoid
      (tp11_modular_lower_row (tp11_cosetRep q))) = tp11_signedRowS q.val
    rw [tp11_cosetRep_spec]
  have hh := Quotient.exact h
  change _ = _ ∨ _ = tp11_rowSign _ at hh
  simpa [tp11_rowSign, tp11_modular_lower_row] using hh

theorem tp11_actual_poincare_S (σ : CompactIntegral) (j : ℤ) (z : ℍ) :
    poincare tp11_actualCosetGeometry σ j (tp11_upper_torus (ModularGroup.S • z)) =
      poincare tp11_actualCosetGeometry σ j (tp11_upper_torus z) := by
  apply poincare_invariant tp10_exp_remainder_proved tp11_actualCosetGeometry
    (tp10_classical_coset_rules tp11_primitiveClass) σ j
    (tp11_upper_torus z) (tp11_upper_torus (ModularGroup.S • z))
    tp11_primitiveClassSEquiv
  · intro q
    obtain ⟨n, hn⟩ := tp11_signed_row_translation
      (tp11_cosetRep q * ModularGroup.S)
      (tp11_cosetRep (tp11_primitiveClassSEquiv q)) (tp11_cosetRep_S_relation q)
    change (tp11_cosetRep q • (ModularGroup.S • z)).im =
      (tp11_cosetRep (tp11_primitiveClassSEquiv q) • z).im
    rw [← MulAction.mul_smul, hn z, ModularGroup.im_T_zpow_smul]
  · intro q
    exact tp11_S_phase_reindex (tp11_cosetRep q)
      (tp11_cosetRep (tp11_primitiveClassSEquiv q)) z j (tp11_cosetRep_S_relation q)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory

-- Appendix D.7: both chiral Gaussian factors, with complex frequency.
theorem tp12_chiral_gaussian (y x : ℝ) (hy : 0 < y) (t : ℂ) :
    (∫ u : ℝ, Complex.exp (Complex.I * t * u) *
      Complex.exp (-(Real.pi : ℂ) * Complex.mk y x * (u : ℂ)^2)) =
    ((Real.pi : ℂ) / ((Real.pi : ℂ) * Complex.mk y x)) ^ (1 / 2 : ℂ) *
      Complex.exp (-t^2 / (4 * ((Real.pi : ℂ) * Complex.mk y x))) := by
  have hb : 0 < ((Real.pi : ℂ) * Complex.mk y x).re := by
    simpa [Complex.mul_re] using mul_pos Real.pi_pos hy
  simpa only [neg_mul] using (fourierIntegral_gaussian hb t)

theorem tp12_chiral_gaussian_integrable (y x : ℝ) (hy : 0 < y) (t : ℂ) :
    Integrable (fun u : ℝ => Complex.exp (Complex.I * t * u) *
      Complex.exp (-(Real.pi : ℂ) * Complex.mk y x * (u : ℂ)^2)) := by
  have hb : 0 < ((Real.pi : ℂ) * Complex.mk y x).re := by
    simpa [Complex.mul_re] using mul_pos Real.pi_pos hy
  have h := integrable_cexp_quadratic hb (Complex.I * t) 0
  convert h using 1
  ext u
  rw [← Complex.exp_add]
  congr 1
  ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory

def tp12_gaussFactor (y x : ℝ) (t : ℂ) (u : ℝ) : ℂ :=
  Complex.exp (Complex.I * t * u) *
    Complex.exp (-(Real.pi : ℂ) * Complex.mk y x * (u : ℂ)^2)

def tp12_gaussValue (y x : ℝ) (t : ℂ) : ℂ :=
  ((Real.pi : ℂ) / ((Real.pi : ℂ) * Complex.mk y x)) ^ (1 / 2 : ℂ) *
    Complex.exp (-t^2 / (4 * ((Real.pi : ℂ) * Complex.mk y x)))

theorem tp12_gaussFactor_integrable (y x : ℝ) (hy : 0 < y) (t : ℂ) :
    Integrable (tp12_gaussFactor y x t) :=
  tp12_chiral_gaussian_integrable y x hy t

theorem tp12_gaussFactor_integral (y x : ℝ) (hy : 0 < y) (t : ℂ) :
    (∫ u : ℝ, tp12_gaussFactor y x t u) = tp12_gaussValue y x t :=
  tp12_chiral_gaussian y x hy t

-- Balanced two-chiral integral, before simplifying the Gaussian prefactors.
theorem tp12_balanced_gaussian_iterated (y x : ℝ) (hy : 0 < y) (a b : ℂ) :
    (∫ u : ℝ, ∫ v : ℝ,
      (tp12_gaussFactor y (-x) a u * tp12_gaussFactor y x b v -
       tp12_gaussFactor y (-x) 0 u * tp12_gaussFactor y x 0 v)) =
    tp12_gaussValue y (-x) a * tp12_gaussValue y x b -
      tp12_gaussValue y (-x) 0 * tp12_gaussValue y x 0 := by
  have h (u : ℝ) :
      (∫ v : ℝ,
        (tp12_gaussFactor y (-x) a u * tp12_gaussFactor y x b v -
         tp12_gaussFactor y (-x) 0 u * tp12_gaussFactor y x 0 v)) =
      tp12_gaussFactor y (-x) a u * tp12_gaussValue y x b -
        tp12_gaussFactor y (-x) 0 u * tp12_gaussValue y x 0 := by
    rw [integral_sub ((tp12_gaussFactor_integrable y x hy b).const_mul _)
      ((tp12_gaussFactor_integrable y x hy 0).const_mul _)]
    rw [integral_const_mul, integral_const_mul,
      tp12_gaussFactor_integral y x hy b, tp12_gaussFactor_integral y x hy 0]
  simp_rw [h]
  rw [integral_sub ((tp12_gaussFactor_integrable y (-x) hy a).mul_const _)
    ((tp12_gaussFactor_integrable y (-x) hy 0).mul_const _)]
  rw [integral_mul_const, integral_mul_const,
    tp12_gaussFactor_integral y (-x) hy a, tp12_gaussFactor_integral y (-x) hy 0]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory

def tp12_chiralFrequency (m : ℝ) (w : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ) / (m : ℂ)) * (w : ℂ) ^ (1 / 2 : ℂ)

theorem tp12_complex_half_power_sq (w : ℂ) :
    (w ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = w := by
  rw [← Complex.cpow_nat_mul]
  norm_num

theorem tp12_chiralFrequency_sq (m w : ℝ) :
    tp12_chiralFrequency m w ^ (2 : ℕ) =
      (2 * (Real.pi : ℂ) / (m : ℂ)) ^ (2 : ℕ) * (w : ℂ) := by
  rw [tp12_chiralFrequency, mul_pow, tp12_complex_half_power_sq]

theorem tp12_chiral_denominator_ne (y x : ℝ) (hy : 0 < y) :
    Complex.mk y x ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  change y = 0 at h'
  exact hy.ne' h'

theorem tp12_chiral_exponent (m y x w : ℝ) (hm : m ≠ 0) (hy : 0 < y) :
    -(tp12_chiralFrequency m w)^2 /
      (4 * ((Real.pi : ℂ) * Complex.mk y x)) =
    -(Real.pi : ℂ) * (w : ℂ) / ((m : ℂ)^2 * Complex.mk y x) := by
  rw [tp12_chiralFrequency_sq]
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hd := tp12_chiral_denominator_ne y x hy
  field_simp [hm', hp, hd] <;> ring

theorem tp12_gaussian_prefactor_sq (y x : ℝ) (hy : 0 < y) :
    (((Real.pi : ℂ) / ((Real.pi : ℂ) * Complex.mk y x)) ^
      (1 / 2 : ℂ)) ^ (2 : ℕ) = (Complex.mk y x)⁻¹ := by
  rw [tp12_complex_half_power_sq]
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hd := tp12_chiral_denominator_ne y x hy
  field_simp [hp, hd]

end
end WP14.Terminal
