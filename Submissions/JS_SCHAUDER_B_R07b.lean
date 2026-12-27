import Mathlib

/-!
Juliusz S. (I), independent Schauder Division B, R07b.

Pinned EMB Mathlib: v4.19.0. The accepted R51 source is not modified.
R07 preserves all twelve certified R06 facts and derives the\ncompact-image convergent-subsequence and exact-limit arguments.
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
