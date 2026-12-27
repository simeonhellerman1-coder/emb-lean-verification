import Mathlib

/-!
Juliusz S. (I), independent Schauder Division B, R08.

Pinned EMB Mathlib: v4.19.0. The accepted R51 source is not modified.
R08 preserves the 14 certified R07b facts, incorporates the 27\ncertified Mini-Jules B R10 theorems, and proves the R51-shaped adapter.
No fixed-point theorem is granted, claimed, or assumed.
-/

open Set

namespace JuliuszS.Schauder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem image_subset_domain (C : Set E) (T : C → C) :
    Set.range (fun x : C => (T x).val) ⊆ C := by
  rintro y ⟨x, rfl⟩
  exact (T x).property

theorem image_nonempty (C : Set E) (hne : C.Nonempty) (T : C → C) :
    (Set.range (fun x : C => (T x).val)).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  refine ⟨(T ⟨x, hx⟩).val, ?_⟩
  exact ⟨⟨x, hx⟩, rfl⟩

theorem compact_image_closed (C : Set E) (T : C → C)
    (hk : IsCompact (Set.range (fun x : C => (T x).val))) :
    IsClosed (Set.range (fun x : C => (T x).val)) :=
  hk.isClosed

/-- A convex combination of two admissible points stays admissible. -/
theorem convex_weighted_pair_mem (C : Set E) (hconvex : Convex ℝ C)
    (x y : C) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • (x : E) + b • (y : E) ∈ C :=
  hconvex x.property y.property ha hb hab

/-- Compactness of the range provides a norm bound on the image. -/
theorem compact_image_bounded (C : Set E) (T : C → C)
    (hk : IsCompact (Set.range (fun x : C => (T x).val))) :
    Bornology.IsBounded (Set.range (fun x : C => (T x).val)) :=
  hk.isBounded

/-- A closed admissible region contains a limit of a convergent sequence
    of its admissible points. -/
theorem closed_domain_seq_limit (C : Set E) (hclosed : IsClosed C)
    (u : ℕ → E) (x : E)
    (hu : Filter.Tendsto u Filter.atTop (nhds x))
    (hin : ∀ n, u n ∈ C) : x ∈ C :=
  hclosed.mem_of_tendsto hu (Filter.Eventually.of_forall hin)


/-- A convergent sequence of approximate fixed points with vanishing
    norm residual converges to an actual fixed point. This lemma does not
    assume or hide any fixed-point theorem. -/
theorem fixed_point_of_convergent_approximation
    (C : Set E) (T : C → C)
    (hcont : Continuous (fun x : C => (T x).val))
    (u : ℕ → C) (x : C)
    (hu : Filter.Tendsto u Filter.atTop (nhds x))
    (hr : Filter.Tendsto
      (fun n => ‖(u n : E) - (T (u n) : E)‖)
      Filter.atTop (nhds (0 : ℝ))) :
    T x = x := by
  have huval : Filter.Tendsto (fun n => (u n : E))
      Filter.atTop (nhds (x : E)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hu
  have hT : Filter.Tendsto (fun n => (T (u n) : E))
      Filter.atTop (nhds (T x : E)) :=
    hcont.continuousAt.tendsto.comp hu
  have hd : Filter.Tendsto
      (fun n => (u n : E) - (T (u n) : E))
      Filter.atTop (nhds ((x : E) - (T x : E))) :=
    huval.sub hT
  have hn : Filter.Tendsto
      (fun n => ‖(u n : E) - (T (u n) : E)‖)
      Filter.atTop (nhds (‖(x : E) - (T x : E)‖)) :=
    hd.norm
  have hz : ‖(x : E) - (T x : E)‖ = 0 :=
    tendsto_nhds_unique hn hr
  apply Subtype.ext
  exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm


/-- The key compact-image limiting step: convergence of the images together
    with vanishing residuals forces an exact fixed point in a closed domain.
    Compactness will supply the image-convergent subsequence in the eventual
    Schauder argument; this lemma does not assume compactness or a fixed point. -/
theorem fixed_point_of_image_convergence_and_residual
    (C : Set E) (hclosed : IsClosed C) (T : C → C)
    (hcont : Continuous (fun x : C => (T x).val))
    (u : ℕ → C) (x : E)
    (himage : Filter.Tendsto
      (fun n => (T (u n) : E)) Filter.atTop (nhds x))
    (hr : Filter.Tendsto
      (fun n => ‖(u n : E) - (T (u n) : E)‖)
      Filter.atTop (nhds (0 : ℝ))) :
    ∃ z : C, (z : E) = x ∧ T z = z := by
  have hzero : Filter.Tendsto
      (fun n => (u n : E) - (T (u n) : E))
      Filter.atTop (nhds (0 : E)) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hr
  have huval : Filter.Tendsto (fun n => (u n : E))
      Filter.atTop (nhds x) := by
    simpa only [sub_add_cancel, zero_add] using hzero.add himage
  have hx : x ∈ C :=
    closed_domain_seq_limit C hclosed (fun n => (u n : E)) x
      huval (fun n => (u n).property)
  let z : C := ⟨x, hx⟩
  have hu : Filter.Tendsto u Filter.atTop (nhds z) :=
    tendsto_subtype_rng.mpr huval
  exact ⟨z, rfl,
    fixed_point_of_convergent_approximation C T hcont u z hu hr⟩


/-- An exact fixed point of the approximated return map Q ∘ T is an
    approximate fixed point of T whenever Q uniformly approximates the
    identity on the image of T. -/
theorem residual_of_approximate_return_fixed_point
    (C : Set E) (T Q : C → C) (ε : ℝ)
    (happrox : ∀ y ∈ Set.range T,
      ‖(Q y : E) - (y : E)‖ < ε)
    (x : C) (hfixed : Q (T x) = x) :
    ‖(x : E) - (T x : E)‖ < ε := by
  have h := happrox (T x) ⟨x, rfl⟩
  simpa only [hfixed] using h

/-- The finite-approximation-to-approximate-fixed-point interface.
    Its hypotheses describe the two independently proved ingredients
    to be supplied by Mini-Jules A and B, not an assumed Schauder theorem. -/
theorem approximate_fixed_point_of_return_map
    (C : Set E) (T Q : C → C) (ε : ℝ)
    (happrox : ∀ y ∈ Set.range T,
      ‖(Q y : E) - (y : E)‖ < ε)
    (hreturn : ∃ x : C, Q (T x) = x) :
    ∃ x : C, ‖(x : E) - (T x : E)‖ < ε := by
  obtain ⟨x, hx⟩ := hreturn
  exact ⟨x, residual_of_approximate_return_fixed_point C T Q ε happrox x hx⟩


/-- An approximation need only be defined on the image of T, not on all
    of the (possibly noncompact) convex domain. This is the natural
    interface for compact-image finite partition constructions. -/
theorem residual_of_image_only_return_fixed_point
    (C : Set E) (T : C → C) (ε : ℝ)
    (Q : Set.range T → C)
    (happrox : ∀ y : Set.range T,
      ‖(Q y : E) - (y.val : E)‖ < ε)
    (x : C)
    (hfixed : Q ⟨T x, ⟨x, rfl⟩⟩ = x) :
    ‖(x : E) - (T x : E)‖ < ε := by
  have h := happrox ⟨T x, ⟨x, rfl⟩⟩
  simpa only [hfixed] using h

/-- The image-restricted return-map approximation scheme yields
    approximate fixed points at every positive accuracy. The hypothesis
    is the explicit finite-dimensional construction still to be proved,
    not a granted Schauder or Brouwer fixed-point theorem. -/
theorem approximate_fixed_points_of_image_return_scheme
    (C : Set E) (T : C → C)
    (hscheme : ∀ ε : ℝ, 0 < ε →
      ∃ Q : Set.range T → C,
        (∀ y : Set.range T, ‖(Q y : E) - (y.val : E)‖ < ε) ∧
        ∃ x : C, Q ⟨T x, ⟨x, rfl⟩⟩ = x) :
    ∀ ε : ℝ, 0 < ε →
      ∃ x : C, ‖(x : E) - (T x : E)‖ < ε := by
  intro ε hε
  obtain ⟨Q, happrox, x, hx⟩ := hscheme ε hε
  exact ⟨x, residual_of_image_only_return_fixed_point C T ε Q happrox x hx⟩


/-- Compactness of the full image supplies a convergent subsequence of
    images of any sequence of admissible points. -/
theorem compact_image_subsequence
    (C : Set E) (T : C → C)
    (hk : IsCompact (Set.range (fun x : C => (T x).val)))
    (u : ℕ → C) :
    ∃ x : E, x ∈ Set.range (fun z : C => (T z).val) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Filter.Tendsto (fun n => (T (u (φ n)) : E))
          Filter.atTop (nhds x) := by
  obtain ⟨x, hx, φ, hφ, hlim⟩ :=
    hk.tendsto_subseq (x := fun n => (T (u n) : E))
      (fun n => ⟨u n, rfl⟩)
  exact ⟨x, hx, φ, hφ, by simpa only [Function.comp_def] using hlim⟩

/-- The compact-image half of Schauder: a sequence of approximate
    fixed points with residual converging to zero has an exact fixed
    point. No finite-dimensional theorem is assumed. -/
theorem fixed_point_of_compact_image_and_residual_sequence
    (C : Set E) (hclosed : IsClosed C) (T : C → C)
    (hcont : Continuous (fun x : C => (T x).val))
    (hk : IsCompact (Set.range (fun x : C => (T x).val)))
    (u : ℕ → C)
    (hr : Filter.Tendsto
      (fun n => ‖(u n : E) - (T (u n) : E)‖)
      Filter.atTop (nhds (0 : ℝ))) :
    ∃ z : C, T z = z := by
  obtain ⟨x, _hx, φ, hφ, hlim⟩ :=
    compact_image_subsequence C T hk u
  have hres : Filter.Tendsto
      (fun n => ‖(u (φ n) : E) - (T (u (φ n)) : E)‖)
      Filter.atTop (nhds (0 : ℝ)) := by
    simpa only [Function.comp_def] using hr.comp hφ.tendsto_atTop
  obtain ⟨z, _hz, hfix⟩ :=
    fixed_point_of_image_convergence_and_residual
      C hclosed T hcont (fun n => u (φ n)) x hlim hres
  exact ⟨z, hfix⟩

end JuliuszS.Schauder

/-!
Mini-Jules B certified source carried verbatim (apart from its duplicate
import Mathlib), from MJB_APPROX_R10.lean at e3bf00994658d446bb03f7d10c0be3f0244db04d.
All 27 theorem names remain unchanged and are individually audited.
-/
/-!
Mini-Jules B, Division B2, R10: continuous finite weights.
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

noncomputable def barycenter (y : Fin n → E) (ε : ℝ) (x : E) : E :=
  ∑ i : Fin n, coefficient y ε i x • y i

theorem barycenter_mem (C : Set E) (hC : Convex ℝ C)
    (y : Fin n → E) (hy : ∀ i, y i ∈ C) (ε : ℝ) (x : E)
    (hcover : ∃ i, ‖x - y i‖ < ε) :
    barycenter y ε x ∈ C := by
  unfold barycenter
  exact hC.sum_mem (fun i _ => coefficient_nonneg y ε i x)
    (coefficient_sum_one y ε x hcover) (fun i _ => hy i)

theorem continuous_barycenter (K : Set E) (y : Fin n → E) (ε : ℝ)
    (hcover : ∀ x : K, ∃ i, ‖(x : E) - y i‖ < ε) :
    Continuous (fun x : K => barycenter y ε (x : E)) := by
  unfold barycenter
  exact continuous_finset_sum _ (fun i _ =>
    (continuous_coefficient_on_compact K y ε i hcover).smul continuous_const)

theorem weighted_distance_le (y : Fin n → E) (ε : ℝ) (x : E)
    (i : Fin n) :
    coefficient y ε i x * ‖x - y i‖ ≤ coefficient y ε i x * ε := by
  by_cases h : ‖x - y i‖ < ε
  · exact mul_le_mul_of_nonneg_left h.le (coefficient_nonneg y ε i x)
  · rw [coefficient_zero_of_radius_le y ε i x (le_of_not_gt h)]
    simp

theorem barycenter_error_le (y : Fin n → E) (ε : ℝ) (x : E)
    (hcover : ∃ i, ‖x - y i‖ < ε) :
    ‖x - barycenter y ε x‖ ≤ ε := by
  have hs := coefficient_sum_one y ε x hcover
  have hx : x = ∑ i : Fin n, coefficient y ε i x • x := by
    rw [← Finset.sum_smul, hs, one_smul]
  have he : x - barycenter y ε x =
      ∑ i : Fin n, coefficient y ε i x • (x - y i) := by
    simp only [smul_sub, Finset.sum_sub_distrib, barycenter]
    rw [← hx]
  rw [he]
  calc
    _ ≤ ∑ i : Fin n, ‖coefficient y ε i x • (x - y i)‖ :=
      norm_sum_le _ _
    _ = ∑ i : Fin n, coefficient y ε i x * ‖x - y i‖ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (coefficient_nonneg y ε i x)]
    _ ≤ ∑ i : Fin n, coefficient y ε i x * ε :=
      Finset.sum_le_sum (fun i _ => weighted_distance_le y ε x i)
    _ = ε := by rw [← Finset.sum_mul, hs, one_mul]

noncomputable def simplexCoefficients (K : Set E) (y : Fin n → E) (ε : ℝ)
    (hcover : ∀ x : K, ∃ i, ‖(x : E) - y i‖ < ε)
    (x : K) : stdSimplex ℝ (Fin n) :=
  ⟨fun i => coefficient y ε i (x : E),
    ⟨fun i => coefficient_nonneg y ε i x,
      coefficient_sum_one y ε x (hcover x)⟩⟩

theorem continuous_simplexCoefficients (K : Set E) (y : Fin n → E) (ε : ℝ)
    (hcover : ∀ x : K, ∃ i, ‖(x : E) - y i‖ < ε) :
    Continuous (simplexCoefficients K y ε hcover) := by
  exact (continuous_coefficient_vector K y ε hcover).subtype_mk _

noncomputable def simplexBarycenter (C : Set E) (hC : Convex ℝ C)
    (y : Fin n → E) (hy : ∀ i, y i ∈ C)
    (a : stdSimplex ℝ (Fin n)) : C :=
  ⟨∑ i : Fin n, (a : Fin n → ℝ) i • y i,
    hC.sum_mem (fun i _ => a.property.1 i) a.property.2 (fun i _ => hy i)⟩

theorem continuous_simplexBarycenter (C : Set E) (hC : Convex ℝ C)
    (y : Fin n → E) (hy : ∀ i, y i ∈ C) :
    Continuous (simplexBarycenter C hC y hy) := by
  apply Continuous.subtype_mk
  exact continuous_finset_sum _ (fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const)

theorem simplex_factorization (C K : Set E) (hC : Convex ℝ C)
    (y : Fin n → E) (hy : ∀ i, y i ∈ C) (ε : ℝ)
    (hcover : ∀ x : K, ∃ i, ‖(x : E) - y i‖ < ε) (x : K) :
    (simplexBarycenter C hC y hy (simplexCoefficients K y ε hcover x) : E)
      = barycenter y ε (x : E) := rfl

theorem compact_image_simplex_approximation (C K : Set E)
    (hC : Convex ℝ C) (hK : IsCompact K) (hKC : K ⊆ C)
    (hne : K.Nonempty) (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧
      ∃ a : K → stdSimplex ℝ (Fin m),
      ∃ b : stdSimplex ℝ (Fin m) → C,
        Continuous a ∧ Continuous b ∧
        ∀ x : K, ‖(x : E) - (b (a x) : E)‖ < ε := by
  have hr : 0 < ε / 2 := by linarith
  obtain ⟨m, y, hy, hc⟩ := compact_finite_strict_cover K hK (ε / 2) hr
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hi⟩ := hc ⟨x, hx⟩
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  have hyC : ∀ i, y i ∈ C := fun i => hKC (hy i)
  refine ⟨m, hm, simplexCoefficients K y (ε / 2) hc,
    simplexBarycenter C hC y hyC,
    continuous_simplexCoefficients K y (ε / 2) hc,
    continuous_simplexBarycenter C hC y hyC, ?_⟩
  intro z
  rw [simplex_factorization C K hC y hyC (ε / 2) hc z]
  exact lt_of_le_of_lt (barycenter_error_le y (ε / 2) z (hc z)) (by linarith)

/-- Explicit finite centers and continuous normalized weights, with strict error. -/
theorem compact_image_explicit_approximation (C K : Set E)
    (hC : Convex ℝ C) (hK : IsCompact K) (hKC : K ⊆ C)
    (hne : K.Nonempty) (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧
      ∃ y : Fin m → E, (∀ i, y i ∈ K) ∧
      ∃ w : K → Fin m → ℝ,
        Continuous w ∧
        (∀ i, Continuous (fun x : K => w x i)) ∧
        (∀ x i, 0 ≤ w x i) ∧
        (∀ x, ∑ i, w x i = 1) ∧
        (∀ x : K, (∑ i, w x i • y i) ∈ C) ∧
        (∀ x : K, ‖(x : E) - ∑ i, w x i • y i‖ < ε) := by
  have hr : 0 < ε / 2 := by linarith
  obtain ⟨m, y, hy, hc⟩ := compact_finite_strict_cover K hK (ε / 2) hr
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hi⟩ := hc ⟨x, hx⟩
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  refine ⟨m, hm, y, hy, (fun x j => coefficient y (ε / 2) j (x : E)),
    continuous_coefficient_vector K y (ε / 2) hc,
    (fun j => continuous_coefficient_on_compact K y (ε / 2) j hc),
    (fun z j => coefficient_nonneg y (ε / 2) j z),
    (fun z => coefficient_sum_one y (ε / 2) z (hc z)), ?_, ?_⟩
  · intro z
    exact barycenter_mem C hC y (fun j => hKC (hy j)) (ε / 2) z (hc z)
  · intro z
    exact lt_of_le_of_lt (barycenter_error_le y (ε / 2) z (hc z)) (by linarith)

/-- Integration bridge: Brouwer on standard simplices gives approximate fixed
points for continuous maps with compact image. Brouwer is an explicit input,
not an axiom or a claimed discharge of Division B1. -/
theorem approximate_fixed_point_of_simplex_brouwer (C : Set E)
    (hC : Convex ℝ C) (hne : C.Nonempty)
    (T : C → C) (hT : Continuous (fun x => (T x : E)))
    (hK : IsCompact (Set.range (fun x => (T x : E))))
    (hB : ∀ m : ℕ, 0 < m →
      ∀ F : stdSimplex ℝ (Fin m) → stdSimplex ℝ (Fin m),
        Continuous F → ∃ a, F a = a)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ x : C, ‖(T x : E) - (x : E)‖ < ε := by
  let K : Set E := Set.range (fun x => (T x : E))
  have hKC : K ⊆ C := by
    rintro z ⟨x, rfl⟩
    exact (T x).property
  have hnK : K.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨(T ⟨x, hx⟩ : E), ⟨⟨x, hx⟩, rfl⟩⟩
  obtain ⟨m, hm, a, b, ha, hb, herr⟩ :=
    compact_image_simplex_approximation C K hC hK hKC hnK ε hε
  let t : C → K := fun x => ⟨(T x : E), ⟨x, rfl⟩⟩
  have ht : Continuous t := hT.subtype_mk _
  let F : stdSimplex ℝ (Fin m) → stdSimplex ℝ (Fin m) :=
    fun z => a (t (b z))
  have hF : Continuous F := ha.comp (ht.comp hb)
  obtain ⟨z, hz⟩ := hB m hm F hF
  refine ⟨b z, ?_⟩
  have he := herr (t (b z))
  change ‖(T (b z) : E) - (b (F z) : E)‖ < ε at he
  rwa [hz] at he

open Filter Topology in
theorem exact_fixed_point_of_approximate (C : Set E)
    (T : C → C) (hT : Continuous (fun x => (T x : E)))
    (hK : IsCompact (Set.range (fun x => (T x : E))))
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ x : C, ‖(T x : E) - (x : E)‖ < ε) :
    ∃ x : C, T x = x := by
  classical
  have hp (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity
  choose u hu using fun n : ℕ => happrox _ (hp n)
  obtain ⟨p, hpK, φ, hφ, hlim⟩ :=
    hK.tendsto_subseq (x := fun n => (T (u n) : E)) (fun n => ⟨u n, rfl⟩)
  obtain ⟨v, hv⟩ := hpK
  have hpC : p ∈ C := hv ▸ (T v).property
  let q : C := ⟨p, hpC⟩
  have hr : Tendsto (fun n : ℕ => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hlimU : Tendsto (fun n => (u (φ n) : E)) atTop (𝓝 p) := by
    rw [Metric.tendsto_nhds] at hlim ⊢
    intro ε hε
    have hhalf : 0 < ε / 2 := by linarith
    have h1 := hlim (ε / 2) hhalf
    have h2 := (Metric.tendsto_nhds.mp hr) (ε / 2) hhalf
    filter_upwards [h1, h2] with n hn1 hn2
    have hn3 : dist (u (φ n) : E) (T (u (φ n)) : E) < ε / 2 := by
      rw [dist_comm, dist_eq_norm]
      have hh := hu (φ n)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hp (φ n)).le] at hn2
      exact lt_trans hh hn2
    have hn4 := dist_triangle (u (φ n) : E) (T (u (φ n)) : E) p
    change dist (T (u (φ n)) : E) p < ε / 2 at hn1
    linarith
  have hsub : Tendsto (fun n => u (φ n)) atTop (𝓝 q) :=
    tendsto_subtype_rng.mpr hlimU
  have hlimT : Tendsto (fun n => (T (u (φ n)) : E)) atTop (𝓝 (T q : E)) :=
    hT.continuousAt.tendsto.comp hsub
  have heq : (T q : E) = p := tendsto_nhds_unique hlimT hlim
  exact ⟨q, Subtype.ext heq⟩

theorem schauder_of_simplex_brouwer (C : Set E)
    (hC : Convex ℝ C) (hne : C.Nonempty)
    (T : C → C) (hT : Continuous (fun x => (T x : E)))
    (hK : IsCompact (Set.range (fun x => (T x : E))))
    (hB : ∀ m : ℕ, 0 < m →
      ∀ F : stdSimplex ℝ (Fin m) → stdSimplex ℝ (Fin m),
        Continuous F → ∃ a, F a = a) :
    ∃ x : C, T x = x := by
  exact exact_fixed_point_of_approximate C T hT hK
    (fun ε hε => approximate_fixed_point_of_simplex_brouwer C hC hne T hT hK hB ε hε)

/-- Universally quantified interface for the EMB fixed-point assembly.
The only fixed-point input is finite-dimensional Brouwer. -/
theorem schauder_interface_of_simplex_brouwer (C : Set E)
    (hC : Convex ℝ C) (hne : C.Nonempty)
    (hB : ∀ m : ℕ, 0 < m →
      ∀ F : stdSimplex ℝ (Fin m) → stdSimplex ℝ (Fin m),
        Continuous F → ∃ a, F a = a) :
    ∀ T : C → C, Continuous (fun x => (T x : E)) →
      IsCompact (Set.range (fun x => (T x : E))) →
      ∃ x : C, T x = x := by
  intro T hT hK
  exact schauder_of_simplex_brouwer C hC hne T hT hK hB

/-- Adapter for Brouwer stated on the n-dimensional simplex with n+1 vertices. -/
theorem schauder_interface_of_successor_simplex_brouwer (C : Set E)
    (hC : Convex ℝ C) (hne : C.Nonempty)
    (hB : ∀ n : ℕ,
      ∀ F : stdSimplex ℝ (Fin (n + 1)) → stdSimplex ℝ (Fin (n + 1)),
        Continuous F → ∃ a, F a = a) :
    ∀ T : C → C, Continuous (fun x => (T x : E)) →
      IsCompact (Set.range (fun x => (T x : E))) →
      ∃ x : C, T x = x := by
  apply schauder_interface_of_simplex_brouwer C hC hne
  intro m hm
  cases m with
  | zero => omega
  | succ n => exact hB n

end MiniJulesB


namespace JuliuszS.Schauder

/-- Exact abstract interface of the EMB R51 Schauder parameter, for
    any nonempty convex domain. Mini-Jules B supplies the construction,
    and the sole remaining fixed-point input is simplex Brouwer.
    When specialized to R51's `region μ`, its already-certified
    `region_nonempty` and `region_convex` discharge the two hypotheses. -/
theorem emb_r51_fixed_point_interface_of_successor_simplex_brouwer
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (hconvex : Convex ℝ C) (hne : C.Nonempty)
    (hB : ∀ n : ℕ,
      ∀ F : stdSimplex ℝ (Fin (n + 1)) → stdSimplex ℝ (Fin (n + 1)),
        Continuous F → ∃ a, F a = a) :
    ∀ T : C → C, Continuous (fun f => (T f).val) →
      IsCompact (Set.range (fun f : C => (T f).val)) →
      ∃ f, T f = f := by
  exact MiniJulesB.schauder_interface_of_successor_simplex_brouwer
    C hconvex hne hB

end JuliuszS.Schauder
