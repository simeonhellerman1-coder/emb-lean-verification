import Mathlib

/-!
Mini-Jules B, Division B2, R03: continuous finite weights.
Pinned Mathlib v4.19.0. No fixed-point theorem or approximation
axiom is introduced. This is a standalone module.
-/

open Set
open scoped BigOperators

namespace MiniJulesB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ}

noncomputable def score (y : Fin n → E) (ε : ℝ) (i : Fin n) (x : E) : ℝ :=
  max 0 (ε - ‖x - y i‖)

theorem score_nonneg (y : Fin n → E) (ε : ℝ) (i : Fin n) (x : E) :
    0 ≤ score y ε i x := by
  unfold score
  exact le_max_left _ _

theorem score_pos (y : Fin n → E) (ε : ℝ) (i : Fin n) (x : E)
    (h : ‖x - y i‖ < ε) : 0 < score y ε i x := by
  unfold score
  exact lt_of_lt_of_le (sub_pos.mpr h) (le_max_right _ _)

theorem continuous_score (y : Fin n → E) (ε : ℝ) (i : Fin n) :
    Continuous (score y ε i) := by
  unfold score
  fun_prop

noncomputable def denominator (y : Fin n → E) (ε : ℝ) (x : E) : ℝ :=
  ∑ i : Fin n, score y ε i x

theorem denominator_nonneg (y : Fin n → E) (ε : ℝ) (x : E) :
    0 ≤ denominator y ε x := by
  unfold denominator
  exact Finset.sum_nonneg (fun i hi => score_nonneg y ε i x)

theorem continuous_denominator (y : Fin n → E) (ε : ℝ) :
    Continuous (denominator y ε) := by
  unfold denominator
  exact continuous_finset_sum _ (fun i _ => continuous_score y ε i)

theorem denominator_pos (y : Fin n → E) (ε : ℝ) (x : E)
    (hcover : ∃ i : Fin n, ‖x - y i‖ < ε) :
    0 < denominator y ε x := by
  obtain ⟨i, hi⟩ := hcover
  unfold denominator
  exact Finset.sum_pos' (fun j hj => score_nonneg y ε j x)
    ⟨i, Finset.mem_univ i, score_pos y ε i x hi⟩

noncomputable def coefficient (y : Fin n → E) (ε : ℝ)
    (i : Fin n) (x : E) : ℝ :=
  score y ε i x / denominator y ε x

theorem coefficient_nonneg (y : Fin n → E) (ε : ℝ)
    (i : Fin n) (x : E) :
    0 ≤ coefficient y ε i x := by
  unfold coefficient
  exact div_nonneg (score_nonneg y ε i x) (denominator_nonneg y ε x)

theorem continuous_coefficient (y : Fin n → E) (ε : ℝ) (i : Fin n)
    (hcover : ∀ x : E, ∃ j : Fin n, ‖x - y j‖ < ε) :
    Continuous (coefficient y ε i) := by
  unfold coefficient
  apply Continuous.div (continuous_score y ε i) (continuous_denominator y ε)
  intro x
  exact ne_of_gt (denominator_pos y ε x (hcover x))

theorem coefficient_sum_one (y : Fin n → E) (ε : ℝ) (x : E)
    (hcover : ∃ i : Fin n, ‖x - y i‖ < ε) :
    (∑ i : Fin n, coefficient y ε i x) = 1 := by
  have hpos := denominator_pos y ε x hcover
  simp only [coefficient, ← Finset.sum_div, denominator]
  exact div_self (ne_of_gt hpos)

theorem continuous_coefficient_on_compact (K : Set E)
    (y : Fin n → E) (ε : ℝ) (i : Fin n)
    (hcover : ∀ x : K, ∃ j : Fin n, ‖(x : E) - y j‖ < ε) :
    Continuous (fun x : K => coefficient y ε i (x : E)) := by
  change Continuous (fun x : K => score y ε i (x : E) /
    denominator y ε (x : E))
  exact ((continuous_score y ε i).comp continuous_subtype_val).div
    ((continuous_denominator y ε).comp continuous_subtype_val)
    (fun x => ne_of_gt (denominator_pos y ε x (hcover x)))

theorem continuous_coefficient_vector (K : Set E)
    (y : Fin n → E) (ε : ℝ)
    (hcover : ∀ x : K, ∃ j : Fin n, ‖(x : E) - y j‖ < ε) :
    Continuous (fun x : K => fun i : Fin n => coefficient y ε i (x : E)) := by
  exact continuous_pi (fun i => continuous_coefficient_on_compact K y ε i hcover)

theorem compact_finite_strict_cover (K : Set E) (hK : IsCompact K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, ∃ y : Fin m → E,
      (∀ i, y i ∈ K) ∧
      (∀ x : K, ∃ i, ‖(x : E) - y i‖ < ε) := by
  classical
  obtain ⟨t, htK, htf, hcover⟩ := hK.finite_cover_balls hε
  letI : Fintype t := htf.fintype
  let e := Fintype.equivFin t
  let y : Fin (Fintype.card t) → E := fun i => (e.symm i : E)
  refine ⟨Fintype.card t, y, fun i => htK (e.symm i).property, ?_⟩
  intro x
  obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hcover x.property)
  obtain ⟨hzt, hball⟩ := Set.mem_iUnion.mp hz
  refine ⟨e ⟨z, hzt⟩, ?_⟩
  simpa [y, Metric.mem_ball, dist_eq_norm] using hball

theorem coefficient_zero_of_radius_le (y : Fin n → E) (ε : ℝ)
    (i : Fin n) (x : E) (h : ε ≤ ‖x - y i‖) :
    coefficient y ε i x = 0 := by
  unfold coefficient score
  rw [max_eq_left (sub_nonpos.mpr h), zero_div]

end MiniJulesB
