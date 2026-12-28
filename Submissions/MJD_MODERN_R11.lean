import MJDLibrary

/-! Independent consumer tests: exercise the public library from a separate module. -/
namespace Schauder.Consumer

theorem interval_selfmap (a b : ℝ) (hab : a ≤ b)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc a b))
    (hm : Set.MapsTo f (Set.Icc a b) (Set.Icc a b)) :
    ∃ x ∈ Set.Icc a b, f x = x :=
  Schauder.Public.interval_fixed_point a b hab f hf hm

theorem compact_image_no_completeness
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (hC : Convex ℝ C) (hne : C.Nonempty)
    (f : E → E) (hf : ContinuousOn f C) (hm : Set.MapsTo f C C)
    (hc : IsCompact (f '' C)) :
    ∃ x ∈ C, f x = x :=
  Schauder.Public.compact_image_mapsTo_fixed_point C hC hne f hf hm hc

theorem challenge_signature {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hc : IsCompact K) (hv : Convex ℝ K)
    (hn : K.Nonempty) (f : E → E)
    (hf : ContinuousOn f K) (hm : Set.MapsTo f K K) :
    ∃ x ∈ K, f x = x :=
  schauder_fixed_point hc hv hn f hf hm

end Schauder.Consumer

namespace Schauder.Consumer

theorem benchmark_submission {E : Type*}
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

end Schauder.Consumer
