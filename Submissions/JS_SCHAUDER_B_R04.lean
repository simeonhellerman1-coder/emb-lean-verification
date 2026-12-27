import Mathlib

/-!
Juliusz S. (I), independent Schauder Division B, R04.

Pinned EMB Mathlib: v4.19.0. The accepted R51 source is not modified.
R04 retains all seven certified R03 facts and proves image-convergence\nplus vanishing residuals imply an exact fixed point in a closed domain.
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

end JuliuszS.Schauder
