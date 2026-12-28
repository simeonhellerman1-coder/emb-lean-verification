import MJDLibrary.Approximation
/-! Standalone public entrypoints; no EMB dependencies. -/
namespace Schauder.Public

theorem compact_image_fixed_point
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (hC : Convex ℝ C) (hne : C.Nonempty)
    (T : C → C) (hT : Continuous T)
    (hcompact : IsCompact (Set.range (fun x : C => (T x : E)))) :
    ∃ x : C, T x = x := by
  have hB : ∀ m : ℕ, 0 < m →
      ∀ F : stdSimplex ℝ (Fin m) → stdSimplex ℝ (Fin m),
        Continuous F → ∃ a, F a = a := by
    intro m hm F hF
    let N : ℕ+ := ⟨m, hm⟩
    change ∃ a : stdSimplex ℝ (Fin N), F a = a
    exact MiniJulesA.Brouwer (n := N) (f := F) hF
  exact MiniJulesB.schauder_of_continuous_selfmap C hC hne T hT hcompact hB

theorem compact_domain_fixed_point
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (hcompact : IsCompact K)
    (hconvex : Convex ℝ K) (hne : K.Nonempty)
    (T : K → K) (hT : Continuous T) :
    ∃ x : K, T x = x := by
  have hB : ∀ m : ℕ, 0 < m →
      ∀ F : stdSimplex ℝ (Fin m) → stdSimplex ℝ (Fin m),
        Continuous F → ∃ a, F a = a := by
    intro m hm F hF
    let N : ℕ+ := ⟨m, hm⟩
    change ∃ a : stdSimplex ℝ (Fin N), F a = a
    exact MiniJulesA.Brouwer (n := N) (f := F) hF
  exact MiniJulesB.schauder_of_compact_convex_domain K hconvex hne hcompact T hT hB

end Schauder.Public

/-- Exact challenge statement from lean-eval, without completeness dependency in proof. -/
theorem schauder_fixed_point {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set E}
    (_hK_compact : IsCompact K) (_hK_convex : Convex ℝ K)
    (_hK_nonempty : K.Nonempty)
    (f : E → E)
    (_hf_cont : ContinuousOn f K) (_hf_maps : Set.MapsTo f K K) :
    ∃ x ∈ K, f x = x := by
  let T : K → K := fun x => ⟨f x.val, _hf_maps x.property⟩
  have hf_restrict : Continuous (fun x : K => f x.val) :=
    continuousOn_iff_continuous_restrict.mp _hf_cont
  have hT : Continuous T := hf_restrict.subtype_mk (fun x => _hf_maps x.property)
  obtain ⟨x, hx⟩ := Schauder.Public.compact_domain_fixed_point
    K _hK_compact _hK_convex _hK_nonempty T hT
  exact ⟨x.val, x.property, congrArg Subtype.val hx⟩

/-! Public library adapters: no completeness hypothesis is needed. -/
namespace Schauder.Public

/-- Compact range in the subtype topology suffices. -/
theorem compact_subtype_range_fixed_point
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (hC : Convex ℝ C) (hne : C.Nonempty)
    (T : C → C) (hT : Continuous T)
    (hcompact : IsCompact (Set.range T)) :
    ∃ x : C, T x = x := by
  have hB : ∀ m : ℕ, 0 < m →
      ∀ F : stdSimplex ℝ (Fin m) → stdSimplex ℝ (Fin m),
        Continuous F → ∃ a, F a = a := by
    intro m hm F hF
    let N : ℕ+ := ⟨m, hm⟩
    change ∃ a : stdSimplex ℝ (Fin N), F a = a
    exact MiniJulesA.Brouwer (n := N) (f := F) hF
  exact MiniJulesB.schauder_of_compact_subtype_range C hC hne T hT hcompact hB

/-- Ambient-map formulation of the stronger compact-image theorem. -/
theorem compact_image_mapsTo_fixed_point
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (hC : Convex ℝ C) (hne : C.Nonempty)
    (f : E → E) (hf : ContinuousOn f C) (hm : Set.MapsTo f C C)
    (hc : IsCompact (f '' C)) :
    ∃ x ∈ C, f x = x := by
  let T : C → C := fun x => ⟨f x.val, hm x.property⟩
  have hr : Continuous (fun x : C => f x.val) :=
    continuousOn_iff_continuous_restrict.mp hf
  have hT : Continuous T := hr.subtype_mk (fun x => hm x.property)
  have he : Set.range (fun x : C => (T x : E)) = f '' C := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨x, hx⟩ := compact_image_fixed_point C hC hne T hT (he.symm ▸ hc)
  exact ⟨x.val, x.property, congrArg Subtype.val hx⟩

/-- Classical ambient-map formulation without a completeness assumption. -/
theorem compact_domain_mapsTo_fixed_point
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (hc : IsCompact C) (hC : Convex ℝ C) (hne : C.Nonempty)
    (f : E → E) (hf : ContinuousOn f C) (hm : Set.MapsTo f C C) :
    ∃ x ∈ C, f x = x :=
  compact_image_mapsTo_fixed_point C hC hne f hf hm (hc.image_of_continuousOn hf)

end Schauder.Public

/-! Regression examples for the public library interfaces. -/
namespace Schauder.Public

/-- Every continuous self-map of a nonempty closed real interval has a fixed point. -/
theorem interval_fixed_point (a b : ℝ) (hab : a ≤ b)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc a b))
    (hm : Set.MapsTo f (Set.Icc a b) (Set.Icc a b)) :
    ∃ x ∈ Set.Icc a b, f x = x :=
  compact_domain_mapsTo_fixed_point (Set.Icc a b) isCompact_Icc
    (convex_Icc a b) ⟨a, le_rfl, hab⟩ f hf hm

/-- Compact-image formulation applies even when the ambient domain is not compact. -/
theorem constant_map_fixed_point
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (hC : Convex ℝ C) (p : E) (hp : p ∈ C) :
    ∃ x ∈ C, (fun _ : E => p) x = x := by
  apply compact_image_mapsTo_fixed_point C hC ⟨p, hp⟩
    (fun _ : E => p) continuousOn_const
  · intro x hx
    exact hp
  · have he : (fun _ : E => p) '' C = {p} := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        simp
      · intro hz
        have hz' : z = p := Set.mem_singleton_iff.mp hz
        exact ⟨p, hp, hz'.symm⟩
    rw [he]
    exact isCompact_singleton

end Schauder.Public
