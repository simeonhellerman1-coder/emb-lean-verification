import Mathlib

/-!
Juliusz S. (I), independent Schauder Division B, R01.

Pinned EMB Mathlib: v4.19.0. The accepted R51 source is not modified.
R02 preserves the three certified R01 facts and adds convex-combination,\ncompact-image boundedness, and closed-domain limit lemmas.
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

end JuliuszS.Schauder
