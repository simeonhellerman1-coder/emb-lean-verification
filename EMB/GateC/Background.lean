import Mathlib
import EMB.GateC.Seed

/-! Gate C: filler and background, from R73. -/

open MeasureTheory Set
open scoped ENNReal

namespace WP14.Terminal
noncomputable section

/-!
Gate C, Tower P. XII-B', R34.
The direct balancing subtraction in the ordinary ray-coordinate density has
support contained in [1,2].  This is distinct from the modular images of that
subtraction, which were already included in R32c's signed physical density.
The exterior estimate here uses the precise Gate B polynomial envelope
2*E/X, without a new envelope hypothesis.
-/

def tp12b_directBalancingDensity (u : ℝ) : ℝ :=
  if u ∈ Set.Icc (1 : ℝ) 2 then tp12b_balancingDensity u else 0

theorem tp12b_directBalancingDensity_vanishes_exterior (u : ℝ)
    (hu : 2 < u) : tp12b_directBalancingDensity u = 0 := by
  simp [tp12b_directBalancingDensity, Set.mem_Icc, not_le.mpr hu]

def tp12b_ordinarySeedWithDirectSubtraction (u X ρ M : ℝ) : ℝ :=
  -M * tp12b_directBalancingDensity u + 2*ρ/X

theorem tp12b_exterior_physical_envelope (A r : ℝ)
    (hA : 0 < A) (hr : 0 < r) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ (E X u ρ M : ℝ),
      T^2 ≤ E → 2 < u → 0 < X → X^2+u^2 = 2*E →
      A*Real.exp (r*(X+u)) ≤ ρ →
      A*Real.exp ((Real.sqrt 2*r)*Real.sqrt E)/Real.sqrt (2*E) ≤
        tp12b_ordinarySeedWithDirectSubtraction u X ρ M - 2*E/X := by
  obtain ⟨T, hT, hmain⟩ := tp12b_ordinary_exterior_margin A r hA hr
  refine ⟨T, hT, ?_⟩
  intro E X u ρ M hE hu hX hcoord hρ
  have hzero := tp12b_directBalancingDensity_vanishes_exterior u hu
  have h := hmain E X u ρ (2*E/X)
    hE (by linarith) hX hcoord hρ (le_refl _)
  simpa [tp12b_ordinarySeedWithDirectSubtraction, hzero] using h

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

/-!
Gate C, Tower P. XII-B', R35.
The full finite signed direct balancing subtraction has compact support.
In the exterior region the certified scalar filler contributes a strictly
positive density, while the ordinary physical vacuum-and-seed contribution
retains the R34 quantitative exponential lower bound.
-/

theorem tp12b_signed_directBalancing_vanishes {ι : Type*}
    (I : Finset ι) (w : ι → ℝ) (u : ℝ) (hu : 2 < u) :
    (∑ i ∈ I, w i * tp12b_directBalancingDensity u) = 0 := by
  rw [tp12b_directBalancingDensity_vanishes_exterior u hu]
  simp

def tp12b_ordinaryScalarBackground (K : ℕ) (u X ρ M : ℝ) : ℝ :=
  tp12b_ordinarySeedWithDirectSubtraction u X ρ M +
    (K : ℝ) * (2 * Real.sqrt 2)

theorem tp12b_scalar_background_exterior_lower (K : ℕ)
    (A r : ℝ) (hA : 0 < A) (hr : 0 < r) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ (E X u ρ M : ℝ),
      T^2 ≤ E → 2 < u → 0 < X → X^2+u^2 = 2*E →
      A*Real.exp (r*(X+u)) ≤ ρ →
      A*Real.exp ((Real.sqrt 2*r)*Real.sqrt E)/Real.sqrt (2*E) ≤
        tp12b_ordinaryScalarBackground K u X ρ M - 2*E/X := by
  obtain ⟨T, hT, hmain⟩ :=
    tp12b_exterior_physical_envelope A r hA hr
  refine ⟨T, hT, ?_⟩
  intro E X u ρ M hE hu hX hcoord hρ
  have hmain' := hmain E X u ρ M hE hu hX hcoord hρ
  have hscalar : 0 ≤ (K : ℝ) * (2 * Real.sqrt 2) := by positivity
  dsimp [tp12b_ordinaryScalarBackground]
  linarith

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

/-!
Gate C, Tower P. XII-B', R36.
The bounded-support direct subtraction is controlled by the exact
quadratic balancing profile.  This gives a quantitative finite-core
positivity criterion for the physical scalar-augmented ordinary density,
complementing the unconditional exterior estimate in R35.
-/

theorem tp12b_directBalancingDensity_nonneg (u : ℝ) :
    0 ≤ tp12b_directBalancingDensity u := by
  unfold tp12b_directBalancingDensity
  split_ifs with h
  · exact tp12b_balancingDensity_nonneg u h
  · exact le_refl 0

theorem tp12b_directBalancingDensity_le (u : ℝ) :
    tp12b_directBalancingDensity u ≤ 3 / 2 := by
  unfold tp12b_directBalancingDensity
  split_ifs with h
  · have hsq : 0 ≤ (u - 3 / 2)^2 := sq_nonneg _
    unfold tp12b_balancingDensity
    nlinarith
  · norm_num

theorem tp12b_scalar_background_core_nonneg (K : ℕ) (u X ρ M : ℝ)
    (hX : 0 < X) (hρ : 0 ≤ ρ) (hM : 0 ≤ M)
    (hK : 3*M/2 ≤ (K : ℝ) * (2 * Real.sqrt 2)) :
    0 ≤ tp12b_ordinaryScalarBackground K u X ρ M := by
  have hb := tp12b_directBalancingDensity_le u
  have hprod := mul_le_mul_of_nonneg_left hb hM
  have hρX : 0 ≤ 2*ρ/X := div_nonneg (by positivity) (le_of_lt hX)
  dsimp [tp12b_ordinaryScalarBackground,
    tp12b_ordinarySeedWithDirectSubtraction]
  linarith

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

/-!
Gate C, Tower P. XII-B', R37.
The manuscript's Gaussian radius-averaging weight and the positive
two-branch density of a nonzero-spin compact-boson lattice vector,
equation (3.31) / the displayed radius-density equation.  The branch
displacement d is kept explicit; its physical value is arsinh of the
ray coordinate divided by sqrt(2*|J|).
-/

def tp12b_radiusGaussianWeight (r : ℝ) : ℝ :=
  Real.exp (-(r^2)) / Real.sqrt Real.pi

theorem tp12b_radiusGaussianWeight_pos (r : ℝ) :
    0 < tp12b_radiusGaussianWeight r := by
  unfold tp12b_radiusGaussianWeight
  exact div_pos (Real.exp_pos _) (Real.sqrt_pos.2 Real.pi_pos)

def tp12b_radiusBranchDensity (J : ℤ) (r d u : ℝ) : ℝ :=
  (tp12b_radiusGaussianWeight (r+d) +
    tp12b_radiusGaussianWeight (r-d)) /
      Real.sqrt (2*|(J : ℝ)|+u^2)

theorem tp12b_radiusBranchDensity_pos (J : ℤ) (r d u : ℝ)
    (hJ : 0 < |(J : ℝ)|) :
    0 < tp12b_radiusBranchDensity J r d u := by
  unfold tp12b_radiusBranchDensity
  apply div_pos
  · exact add_pos (tp12b_radiusGaussianWeight_pos _)
      (tp12b_radiusGaussianWeight_pos _)
  · apply Real.sqrt_pos.2
    nlinarith [sq_nonneg u]

theorem tp12b_radiusBranchDensity_threshold_pos (J : ℤ) (r : ℝ)
    (hJ : 0 < |(J : ℝ)|) :
    0 < tp12b_radiusBranchDensity J r 0 0 := by
  exact tp12b_radiusBranchDensity_pos J r 0 0 hJ

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

/-!
Tower P. XII-B', Gate C R38.
Physical specialization of the radius-averaged nonzero-spin lattice vector.
Here J = m*n and the logarithmic center is (log |n/m|)/2.
The real inverse hyperbolic sine is expressed by its elementary log formula.
This is the displacement in manuscript (3.31), not an independent parameter.
-/

def tp12b_physicalRadiusDisplacement (J : ℤ) (u : ℝ) : ℝ :=
  let x := u / Real.sqrt (2 * |(J : ℝ)|)
  Real.log (x + Real.sqrt (1 + x^2))

def tp12b_physicalRadiusCenter (m n : ℤ) : ℝ :=
  Real.log (|(n : ℝ) / (m : ℝ)|) / 2

def tp12b_physicalRadiusVectorDensity (m n : ℤ) (u : ℝ) : ℝ :=
  tp12b_radiusBranchDensity (m*n)
    (tp12b_physicalRadiusCenter m n)
    (tp12b_physicalRadiusDisplacement (m*n) u) u

theorem tp12b_physicalRadiusVectorDensity_pos (m n : ℤ) (u : ℝ)
    (hm : m ≠ 0) (hn : n ≠ 0) :
    0 < tp12b_physicalRadiusVectorDensity m n u := by
  have hJ : m*n ≠ 0 := mul_ne_zero hm hn
  have hJr : ((m*n : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hJ
  have habs : 0 < |((m*n : ℤ) : ℝ)| := abs_pos.mpr hJr
  exact tp12b_radiusBranchDensity_pos (m*n)
    (tp12b_physicalRadiusCenter m n)
    (tp12b_physicalRadiusDisplacement (m*n) u) u habs

theorem tp12b_physicalRadiusVectorDensity_threshold_pos
    (m n : ℤ) (hm : m ≠ 0) (hn : n ≠ 0) :
    0 < tp12b_physicalRadiusVectorDensity m n 0 :=
  tp12b_physicalRadiusVectorDensity_pos m n 0 hm hn

theorem tp12b_physicalRadiusVectorDensity_scaled_pos
    (K : ℕ) (hK : 0 < K) (m n : ℤ) (u : ℝ)
    (hm : m ≠ 0) (hn : n ≠ 0) :
    0 < (K : ℝ) * tp12b_physicalRadiusVectorDensity m n u := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  exact mul_pos hKr (tp12b_physicalRadiusVectorDensity_pos m n u hm hn)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

/-!
Gate C R39: finite lattice-vector assembly of the physical
Gaussian radius-averaged density.  The finite set contains only
nonzero-coordinate vectors, so every summand is strictly positive.
This controls finite lattice truncations; the infinite lattice sum
and its required convergence estimates are subsequent obligations.
-/

def tp12b_finiteRadiusDensity (S : Finset (ℤ × ℤ)) (u : ℝ) : ℝ :=
  ∑ p ∈ S, tp12b_physicalRadiusVectorDensity p.1 p.2 u

theorem tp12b_finiteRadiusDensity_nonneg (S : Finset (ℤ × ℤ)) (u : ℝ)
    (hS : ∀ p ∈ S, p.1 ≠ 0 ∧ p.2 ≠ 0) :
    0 ≤ tp12b_finiteRadiusDensity S u := by
  unfold tp12b_finiteRadiusDensity
  apply Finset.sum_nonneg
  intro p hp
  exact (tp12b_physicalRadiusVectorDensity_pos p.1 p.2 u
    (hS p hp).1 (hS p hp).2).le

theorem tp12b_finiteRadiusDensity_pos (S : Finset (ℤ × ℤ)) (u : ℝ)
    (hS : ∀ p ∈ S, p.1 ≠ 0 ∧ p.2 ≠ 0)
    (hne : S.Nonempty) :
    0 < tp12b_finiteRadiusDensity S u := by
  unfold tp12b_finiteRadiusDensity
  apply Finset.sum_pos
  · intro p hp
    exact tp12b_physicalRadiusVectorDensity_pos p.1 p.2 u
      (hS p hp).1 (hS p hp).2
  · exact hne

theorem tp12b_finiteRadiusDensity_scaled_pos (K : ℕ)
    (hK : 0 < K) (S : Finset (ℤ × ℤ)) (u : ℝ)
    (hS : ∀ p ∈ S, p.1 ≠ 0 ∧ p.2 ≠ 0)
    (hne : S.Nonempty) :
    0 < (K : ℝ) * tp12b_finiteRadiusDensity S u := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  exact mul_pos hKr (tp12b_finiteRadiusDensity_pos S u hS hne)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

/-!
Gate C R40: compatibility of finite physical lattice truncations.
The radius-averaged density is a sum of individually positive
nonzero-spin vector densities. Hence enlarging an admissible finite
set cannot decrease the resulting density, and an individual vector
supplies a strictly positive lower bound to any truncation containing it.
The existence of a finite infinite-lattice sum still requires a separate
summable majorant; no convergence assumption is smuggled into these facts.
-/

theorem tp12b_finiteRadiusDensity_mono
    (S T : Finset (ℤ × ℤ)) (u : ℝ)
    (hST : S ⊆ T)
    (hT : ∀ p ∈ T, p.1 ≠ 0 ∧ p.2 ≠ 0) :
    tp12b_finiteRadiusDensity S u ≤ tp12b_finiteRadiusDensity T u := by
  unfold tp12b_finiteRadiusDensity
  apply Finset.sum_le_sum_of_subset_of_nonneg hST
  intro p hpT hpS
  exact (tp12b_physicalRadiusVectorDensity_pos p.1 p.2 u
    (hT p hpT).1 (hT p hpT).2).le

theorem tp12b_finiteRadiusDensity_singleton_lower
    (T : Finset (ℤ × ℤ)) (p : ℤ × ℤ) (u : ℝ)
    (hp : p ∈ T)
    (hT : ∀ q ∈ T, q.1 ≠ 0 ∧ q.2 ≠ 0) :
    tp12b_physicalRadiusVectorDensity p.1 p.2 u ≤
      tp12b_finiteRadiusDensity T u := by
  have hsubset : ({p} : Finset (ℤ × ℤ)) ⊆ T := by
    intro q hq
    have hqp : q = p := Finset.mem_singleton.mp hq
    simpa [hqp] using hp
  have h := tp12b_finiteRadiusDensity_mono {p} T u hsubset hT
  simpa [tp12b_finiteRadiusDensity] using h

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

/-!
Gate C R41: explicit physical nonzero-spin lattice contributions.
Every nonzero integer spin J is realized by the two actual lattice
vectors (1,J) and (-1,-J), each having product mn=J.
Their positive Gaussian radius density provides a concrete spinwise
lower bound for finite truncations containing either vector.
No summability or infinite-series convergence hypothesis is introduced.
-/

def tp12b_canonicalSpinRayDensity (J : ℤ) (u : ℝ) : ℝ :=
  tp12b_physicalRadiusVectorDensity 1 J u +
    tp12b_physicalRadiusVectorDensity (-1) (-J) u

theorem tp12b_canonicalSpinRayDensity_pos (J : ℤ) (u : ℝ)
    (hJ : J ≠ 0) :
    0 < tp12b_canonicalSpinRayDensity J u := by
  unfold tp12b_canonicalSpinRayDensity
  have hfirst : 0 < tp12b_physicalRadiusVectorDensity 1 J u :=
    tp12b_physicalRadiusVectorDensity_pos 1 J u (by norm_num) hJ
  have hsecond : 0 < tp12b_physicalRadiusVectorDensity (-1) (-J) u :=
    tp12b_physicalRadiusVectorDensity_pos (-1) (-J) u
      (by norm_num) (neg_ne_zero.mpr hJ)
  exact add_pos hfirst hsecond

theorem tp12b_canonicalSpinRayDensity_scaled_pos (K : ℕ)
    (hK : 0 < K) (J : ℤ) (u : ℝ) (hJ : J ≠ 0) :
    0 < (K : ℝ) * tp12b_canonicalSpinRayDensity J u := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  exact mul_pos hKr (tp12b_canonicalSpinRayDensity_pos J u hJ)

theorem tp12b_canonicalSpinRayDensity_singleton_lower
    (S : Finset (ℤ × ℤ)) (J : ℤ) (u : ℝ)
    (hJ : J ≠ 0) (hm : (1,J) ∈ S)
    (hS : ∀ p ∈ S, p.1 ≠ 0 ∧ p.2 ≠ 0) :
    0 < tp12b_physicalRadiusVectorDensity 1 J u ∧
    tp12b_physicalRadiusVectorDensity 1 J u ≤
      tp12b_finiteRadiusDensity S u := by
  constructor
  · exact tp12b_physicalRadiusVectorDensity_pos 1 J u (by norm_num) hJ
  · exact tp12b_finiteRadiusDensity_singleton_lower S (1,J) u hm hS

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

/-!
Gate C R42: actual fixed-spin finite lattice slices.
A slice selects those integer lattice vectors whose coordinate product
is exactly the prescribed nonzero spin.  Every selected vector therefore
has nonzero coordinates, so the R39-R41 radius-density positivity results
apply without a separately stipulated admissibility assumption.
The remaining infinite-sum convergence obligation is not assumed here.
-/

def tp12b_fixedSpinSlice (S : Finset (ℤ × ℤ)) (J : ℤ) :
    Finset (ℤ × ℤ) :=
  S.filter (fun p => p.1 * p.2 = J)

theorem tp12b_fixedSpinSlice_admissible
    (S : Finset (ℤ × ℤ)) (J : ℤ) (hJ : J ≠ 0) :
    ∀ p ∈ tp12b_fixedSpinSlice S J, p.1 ≠ 0 ∧ p.2 ≠ 0 := by
  intro p hp
  have hprod : p.1 * p.2 = J :=
    (Finset.mem_filter.mp hp).2
  constructor
  · intro hp0
    apply hJ
    simpa [hp0] using hprod.symm
  · intro hp0
    apply hJ
    simpa [hp0] using hprod.symm

theorem tp12b_fixedSpinSlice_density_nonneg
    (S : Finset (ℤ × ℤ)) (J : ℤ) (u : ℝ) (hJ : J ≠ 0) :
    0 ≤ tp12b_finiteRadiusDensity (tp12b_fixedSpinSlice S J) u := by
  exact tp12b_finiteRadiusDensity_nonneg _ u
    (tp12b_fixedSpinSlice_admissible S J hJ)

theorem tp12b_fixedSpinSlice_density_pos
    (S : Finset (ℤ × ℤ)) (J : ℤ) (u : ℝ)
    (hJ : J ≠ 0) (hmem : (1,J) ∈ S) :
    0 < tp12b_finiteRadiusDensity (tp12b_fixedSpinSlice S J) u := by
  have hcanonical : (1,J) ∈ tp12b_fixedSpinSlice S J := by
    apply Finset.mem_filter.mpr
    refine ⟨hmem, ?_⟩
    simp
  exact tp12b_finiteRadiusDensity_pos _ u
    (tp12b_fixedSpinSlice_admissible S J hJ)
    ⟨(1,J), hcanonical⟩

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

/-!
Gate C R43: compatibility and uniform positive lower bounds for
finite fixed-spin lattice slices.  Enlargement of a lattice truncation
preserves both fixed-spin membership and the positive radius-averaged
density on each nonzero-spin ray.  This prepares the finite-divisor
description of a complete fixed-spin lattice sector; no infinite-series
convergence theorem is claimed here.
-/

theorem tp12b_fixedSpinSlice_mono
    (S T : Finset (ℤ × ℤ)) (J : ℤ)
    (hST : S ⊆ T) :
    tp12b_fixedSpinSlice S J ⊆ tp12b_fixedSpinSlice T J := by
  intro p hp
  have h := Finset.mem_filter.mp hp
  apply Finset.mem_filter.mpr
  exact ⟨hST h.1, h.2⟩

theorem tp12b_fixedSpinSlice_density_mono
    (S T : Finset (ℤ × ℤ)) (J : ℤ) (u : ℝ)
    (hST : S ⊆ T) (hJ : J ≠ 0) :
    tp12b_finiteRadiusDensity (tp12b_fixedSpinSlice S J) u ≤
      tp12b_finiteRadiusDensity (tp12b_fixedSpinSlice T J) u := by
  exact tp12b_finiteRadiusDensity_mono _ _ u
    (tp12b_fixedSpinSlice_mono S T J hST)
    (tp12b_fixedSpinSlice_admissible T J hJ)

theorem tp12b_fixedSpinSlice_canonical_lower
    (S : Finset (ℤ × ℤ)) (J : ℤ) (u : ℝ)
    (hJ : J ≠ 0) (hp : (1,J) ∈ S) :
    0 < tp12b_physicalRadiusVectorDensity 1 J u ∧
    tp12b_physicalRadiusVectorDensity 1 J u ≤
      tp12b_finiteRadiusDensity (tp12b_fixedSpinSlice S J) u := by
  have hmem : (1,J) ∈ tp12b_fixedSpinSlice S J := by
    apply Finset.mem_filter.mpr
    refine ⟨hp, ?_⟩
    simp
  exact tp12b_canonicalSpinRayDensity_singleton_lower
    (tp12b_fixedSpinSlice S J) J u hJ hmem
    (tp12b_fixedSpinSlice_admissible S J hJ)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

/-!
Gate C R44: the explicit pair of canonical lattice representatives at
every prescribed nonzero integer spin.  Unlike an unspecified truncation,
this finite physical sector contains both (1,J) and (-1,-J).
Both vectors have nonzero coordinates, so its density is strictly positive.
Its contribution is inherited as a lower bound by every larger admissible
finite lattice truncation.  The complete divisor-indexed sector remains a
separate finiteness and normalization obligation.
-/

def tp12b_canonicalSpinPair (J : ℤ) : Finset (ℤ × ℤ) :=
  {(1,J),(-1,-J)}

theorem tp12b_canonicalSpinPair_admissible (J : ℤ) (hJ : J ≠ 0) :
    ∀ p ∈ tp12b_canonicalSpinPair J, p.1 ≠ 0 ∧ p.2 ≠ 0 := by
  intro p hp
  have hp' : p = (1,J) ∨ p = (-1,-J) := by
    simpa [tp12b_canonicalSpinPair] using hp
  rcases hp' with rfl | rfl
  · exact ⟨by norm_num, hJ⟩
  · exact ⟨by norm_num, neg_ne_zero.mpr hJ⟩

theorem tp12b_canonicalSpinPair_density_pos (J : ℤ) (u : ℝ)
    (hJ : J ≠ 0) :
    0 < tp12b_finiteRadiusDensity (tp12b_canonicalSpinPair J) u := by
  apply tp12b_finiteRadiusDensity_pos
  · exact tp12b_canonicalSpinPair_admissible J hJ
  · refine ⟨(1,J), ?_⟩
    simp [tp12b_canonicalSpinPair]

theorem tp12b_canonicalSpinPair_density_lower (S : Finset (ℤ × ℤ))
    (J : ℤ) (u : ℝ) (hJ : J ≠ 0)
    (hpos : (1,J) ∈ S) (hneg : (-1,-J) ∈ S)
    (hS : ∀ p ∈ S, p.1 ≠ 0 ∧ p.2 ≠ 0) :
    0 < tp12b_finiteRadiusDensity (tp12b_canonicalSpinPair J) u ∧
    tp12b_finiteRadiusDensity (tp12b_canonicalSpinPair J) u ≤
      tp12b_finiteRadiusDensity S u := by
  constructor
  · exact tp12b_canonicalSpinPair_density_pos J u hJ
  · apply tp12b_finiteRadiusDensity_mono
    · intro p hp
      have hp' : p = (1,J) ∨ p = (-1,-J) := by
        simpa [tp12b_canonicalSpinPair] using hp
      rcases hp' with rfl | rfl
      · exact hpos
      · exact hneg
    · exact hS

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

/-!
Gate C R45: exact spin support of the canonical physical lattice sector.
Both signed representatives have product mn = J, so the canonical pair
is fixed by the spin-filter operation and its positive density is exactly
the canonical two-branch sum.  The divisor-complete sector and its
normalization remain separate obligations.
-/

theorem tp12b_canonicalSpinPair_spin (J : ℤ) :
    ∀ p ∈ tp12b_canonicalSpinPair J, p.1 * p.2 = J := by
  intro p hp
  have hp' : p = (1,J) ∨ p = (-1,-J) := by
    simpa [tp12b_canonicalSpinPair] using hp
  rcases hp' with rfl | rfl
  · simp
  · simp

theorem tp12b_canonicalSpinPair_fixedSpin (J : ℤ) :
    tp12b_fixedSpinSlice (tp12b_canonicalSpinPair J) J =
      tp12b_canonicalSpinPair J := by
  apply Finset.filter_true_of_mem
  intro p hp
  exact tp12b_canonicalSpinPair_spin J p hp

theorem tp12b_canonicalSpinPair_density_eq (J : ℤ) (u : ℝ) :
    tp12b_finiteRadiusDensity (tp12b_canonicalSpinPair J) u =
      tp12b_canonicalSpinRayDensity J u := by
  have hneq : (1,J) ≠ ((-1 : ℤ),-J) := by
    intro heq
    have hfirst : (1 : ℤ) = -1 := congrArg Prod.fst heq
    norm_num at hfirst
  simp [tp12b_finiteRadiusDensity, tp12b_canonicalSpinPair,
    tp12b_canonicalSpinRayDensity, hneq]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

/-!
Gate C R46: exact canonical spin-sector lower bounds.
The certified R45 identity identifies the physical sum over the two
canonical integer lattice vectors with the positive two-branch density.
Every larger admissible truncation inherits this precise, not merely
single-vector, bound.  Scalar multiplication by K retains the estimate
without changing the physical seed or inserting any convergence grant.
The complete finite divisor-indexed sector remains to be constructed.
-/

theorem tp12b_fixedSpinCanonicalDensity_eq (J : ℤ) (u : ℝ) :
    tp12b_finiteRadiusDensity
      (tp12b_fixedSpinSlice (tp12b_canonicalSpinPair J) J) u =
      tp12b_canonicalSpinRayDensity J u := by
  rw [tp12b_canonicalSpinPair_fixedSpin]
  exact tp12b_canonicalSpinPair_density_eq J u

theorem tp12b_canonicalSpinRayDensity_lower
    (S : Finset (ℤ × ℤ)) (J : ℤ) (u : ℝ)
    (hJ : J ≠ 0) (hpos : (1,J) ∈ S)
    (hneg : (-1,-J) ∈ S)
    (hS : ∀ p ∈ S, p.1 ≠ 0 ∧ p.2 ≠ 0) :
    0 < tp12b_canonicalSpinRayDensity J u ∧
      tp12b_canonicalSpinRayDensity J u ≤
        tp12b_finiteRadiusDensity S u := by
  have h := tp12b_canonicalSpinPair_density_lower S J u
    hJ hpos hneg hS
  simpa [tp12b_canonicalSpinPair_density_eq] using h

theorem tp12b_canonicalSpinRayDensity_scaled_lower (K : ℕ)
    (S : Finset (ℤ × ℤ)) (J : ℤ) (u : ℝ)
    (hJ : J ≠ 0) (hpos : (1,J) ∈ S)
    (hneg : (-1,-J) ∈ S)
    (hS : ∀ p ∈ S, p.1 ≠ 0 ∧ p.2 ≠ 0) :
    (K : ℝ) * tp12b_canonicalSpinRayDensity J u ≤
      (K : ℝ) * tp12b_finiteRadiusDensity S u := by
  have h := (tp12b_canonicalSpinRayDensity_lower S J u
    hJ hpos hneg hS).2
  exact mul_le_mul_of_nonneg_left h (by positivity)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

/-!
Gate C R47: explicitly finite integer-box realization of a fixed-spin
lattice sector.  For J != 0, all of the canonical physical representatives
lie inside the integer box [-|J|-1, |J|+1]^2; selecting those vectors with
product mn=J yields a finite, admissible and strictly positive sector.
The box is concrete, without any summability or convergence grant.
-/

def tp12b_spinBoundingBox (J : ℤ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(|J| + 1)) (|J| + 1)).product
    (Finset.Icc (-(|J| + 1)) (|J| + 1))

def tp12b_boundedSpinSector (J : ℤ) : Finset (ℤ × ℤ) :=
  tp12b_fixedSpinSlice (tp12b_spinBoundingBox J) J

theorem tp12b_boundedSpinSector_admissible (J : ℤ) (hJ : J ≠ 0) :
    ∀ p ∈ tp12b_boundedSpinSector J, p.1 ≠ 0 ∧ p.2 ≠ 0 := by
  exact tp12b_fixedSpinSlice_admissible (tp12b_spinBoundingBox J) J hJ

theorem tp12b_boundedSpinSector_canonical_mem (J : ℤ) :
    (1,J) ∈ tp12b_boundedSpinSector J := by
  unfold tp12b_boundedSpinSector tp12b_fixedSpinSlice
  apply Finset.mem_filter.mpr
  constructor
  · change (1, J) ∈
      (Finset.Icc (-(|J| + 1)) (|J| + 1)).product
        (Finset.Icc (-(|J| + 1)) (|J| + 1))
    apply Finset.mem_product.mpr
    have h1 : 0 ≤ |J| := abs_nonneg J
    have h2 : -|J| ≤ J := neg_abs_le J
    have h3 : J ≤ |J| := le_abs_self J
    constructor
    · apply Finset.mem_Icc.mpr
      constructor <;> omega
    · apply Finset.mem_Icc.mpr
      constructor <;> omega
  · simp

theorem tp12b_boundedSpinSector_density_pos
    (J : ℤ) (u : ℝ) (hJ : J ≠ 0) :
    0 < tp12b_finiteRadiusDensity (tp12b_boundedSpinSector J) u := by
  apply tp12b_finiteRadiusDensity_pos
  · exact tp12b_boundedSpinSector_admissible J hJ
  · exact ⟨(1,J), tp12b_boundedSpinSector_canonical_mem J⟩

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

/-!
Gate C R48: both canonical sign-related lattice vectors lie in the
concrete bounded fixed-spin sector.  Hence its finite physical density
dominates the exact positive canonical two-vector density, and the
comparison persists under nonnegative scalar multiplicity K.  This is
a strict, explicit physical spinwise filler lower bound; completion
of all divisor representatives and normalization remain separate.
-/

theorem tp12b_boundedSpinSector_negative_mem (J : ℤ) :
    (-1,-J) ∈ tp12b_boundedSpinSector J := by
  unfold tp12b_boundedSpinSector tp12b_fixedSpinSlice
  apply Finset.mem_filter.mpr
  constructor
  · change (-1, -J) ∈
      (Finset.Icc (-(|J| + 1)) (|J| + 1)).product
        (Finset.Icc (-(|J| + 1)) (|J| + 1))
    apply Finset.mem_product.mpr
    have h1 : 0 ≤ |J| := abs_nonneg J
    have h2 : -|J| ≤ J := neg_abs_le J
    have h3 : J ≤ |J| := le_abs_self J
    constructor
    · apply Finset.mem_Icc.mpr
      constructor <;> omega
    · apply Finset.mem_Icc.mpr
      constructor <;> omega
  · simp

theorem tp12b_boundedSpinSector_canonical_lower (J : ℤ)
    (u : ℝ) (hJ : J ≠ 0) :
    0 < tp12b_canonicalSpinRayDensity J u ∧
      tp12b_canonicalSpinRayDensity J u ≤
        tp12b_finiteRadiusDensity (tp12b_boundedSpinSector J) u := by
  exact tp12b_canonicalSpinRayDensity_lower
    (tp12b_boundedSpinSector J) J u hJ
    (tp12b_boundedSpinSector_canonical_mem J)
    (tp12b_boundedSpinSector_negative_mem J)
    (tp12b_boundedSpinSector_admissible J hJ)

theorem tp12b_boundedSpinSector_scaled_lower (K : ℕ) (J : ℤ)
    (u : ℝ) (hJ : J ≠ 0) :
    (K : ℝ) * tp12b_canonicalSpinRayDensity J u ≤
      (K : ℝ) * tp12b_finiteRadiusDensity
        (tp12b_boundedSpinSector J) u := by
  exact tp12b_canonicalSpinRayDensity_scaled_lower
    K (tp12b_boundedSpinSector J) J u hJ
    (tp12b_boundedSpinSector_canonical_mem J)
    (tp12b_boundedSpinSector_negative_mem J)
    (tp12b_boundedSpinSector_admissible J hJ)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

/-!
Gate C R49: COMPLETE nonzero-spin physical lattice sector.
Mathlib v4.19.0 supplies Int.divisorsAntidiag J, the finite set of
ALL integer pairs (m,n) satisfying mn = J, J != 0.
This eliminates the artificial integer-box approximation as a
mathematical dependency: at each nonzero spin, the full physical
radius-averaged lattice density is a finite sum, not an infinite series.
The J=0 sector, physical normalization, and the terminal combined
background remain independent analytical obligations.
-/

def tp12b_completeSpinSector (J : ℤ) : Finset (ℤ × ℤ) :=
  J.divisorsAntidiag

def tp12b_completeSpinDensity (J : ℤ) (u : ℝ) : ℝ :=
  tp12b_finiteRadiusDensity (tp12b_completeSpinSector J) u

theorem tp12b_completeSpinSector_exact (J : ℤ) (hJ : J ≠ 0)
    (p : ℤ × ℤ) :
    p ∈ tp12b_completeSpinSector J ↔ p.1 * p.2 = J := by
  simp [tp12b_completeSpinSector, Int.mem_divisorsAntidiag, hJ]

theorem tp12b_completeSpinSector_admissible (J : ℤ) (hJ : J ≠ 0) :
    ∀ p ∈ tp12b_completeSpinSector J, p.1 ≠ 0 ∧ p.2 ≠ 0 := by
  intro p hp
  have hprod := (tp12b_completeSpinSector_exact J hJ p).mp hp
  have hmul : p.1 * p.2 ≠ 0 := by rw [hprod]; exact hJ
  exact mul_ne_zero_iff.mp hmul

theorem tp12b_completeSpinDensity_pos (J : ℤ) (u : ℝ)
    (hJ : J ≠ 0) :
    0 < tp12b_completeSpinDensity J u := by
  unfold tp12b_completeSpinDensity
  apply tp12b_finiteRadiusDensity_pos
  · exact tp12b_completeSpinSector_admissible J hJ
  · refine ⟨(1,J), ?_⟩
    apply (tp12b_completeSpinSector_exact J hJ (1,J)).mpr
    simp

theorem tp12b_completeSpinDensity_canonical_lower (J : ℤ) (u : ℝ)
    (hJ : J ≠ 0) :
    0 < tp12b_canonicalSpinRayDensity J u ∧
      tp12b_canonicalSpinRayDensity J u ≤
        tp12b_completeSpinDensity J u := by
  unfold tp12b_completeSpinDensity
  apply tp12b_canonicalSpinRayDensity_lower
  · exact hJ
  · apply (tp12b_completeSpinSector_exact J hJ (1,J)).mpr
    simp
  · apply (tp12b_completeSpinSector_exact J hJ (-1,-J)).mpr
    simp
  · exact tp12b_completeSpinSector_admissible J hJ

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

/-!
Gate C R50: assemble the COMPLETE nonzero-spin physical divisor-sector
density with the previously certified ordinary seed, compactly supported
direct balancing subtraction, and positive scalar filler.  This is
a true sum over all mn=J at fixed nonzero J, not a canonical truncation.
The scalar-core and exponential-exterior estimates are inherited without
inventing an additional background positivity grant.
The J=0 lattice sector and full spectral normalization are not asserted.
-/

def tp12b_nonzeroSpinPhysicalBackground (K : ℕ) (J : ℤ)
    (u X ρ M : ℝ) : ℝ :=
  tp12b_ordinaryScalarBackground K u X ρ M +
    (K : ℝ) * tp12b_completeSpinDensity J u

theorem tp12b_nonzeroSpinBackground_core_pos (K : ℕ) (J : ℤ)
    (u X ρ M : ℝ) (hJ : J ≠ 0) (hK : 0 < K)
    (hX : 0 < X) (hρ : 0 ≤ ρ) (hM : 0 ≤ M)
    (hcapacity : 3*M/2 ≤ (K : ℝ) * (2 * Real.sqrt 2)) :
    0 < tp12b_nonzeroSpinPhysicalBackground K J u X ρ M := by
  have hcore := tp12b_scalar_background_core_nonneg K u X ρ M
    hX hρ hM hcapacity
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hfiller : 0 < (K : ℝ) * tp12b_completeSpinDensity J u :=
    mul_pos hKr (tp12b_completeSpinDensity_pos J u hJ)
  dsimp [tp12b_nonzeroSpinPhysicalBackground]
  linarith

theorem tp12b_nonzeroSpinBackground_exterior_lower (K : ℕ)
    (J : ℤ) (A r : ℝ) (hA : 0 < A) (hr : 0 < r)
    (hJ : J ≠ 0) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ (E X u ρ M : ℝ),
      T^2 ≤ E → 2 < u → 0 < X → X^2+u^2 = 2*E →
      A*Real.exp (r*(X+u)) ≤ ρ →
      A*Real.exp ((Real.sqrt 2*r)*Real.sqrt E)/Real.sqrt (2*E) ≤
        tp12b_nonzeroSpinPhysicalBackground K J u X ρ M - 2*E/X := by
  obtain ⟨T,hT,hbound⟩ :=
    tp12b_scalar_background_exterior_lower K A r hA hr
  refine ⟨T,hT,?_⟩
  intro E X u ρ M hE hu hX hcoord hρ
  have hmain := hbound E X u ρ M hE hu hX hcoord hρ
  have hfill : 0 ≤ (K : ℝ) * tp12b_completeSpinDensity J u := by
    apply mul_nonneg
    · positivity
    · exact le_of_lt (tp12b_completeSpinDensity_pos J u hJ)
  dsimp [tp12b_nonzeroSpinPhysicalBackground]
  linarith

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

/-!
Gate C R51: discharge the scalar-capacity parameter selection for ALL
nonzero integer-spin rays simultaneously.  Choose one concrete integer K
large enough to absorb the bounded direct balancing subtraction in the
core.  The same K, together with a single exterior cutoff independent of
spin, gives both the strict core positivity and the certified
exponential exterior lower bound for every J != 0.
No hypothesis of the form 'there exists a sufficiently large K' or an
assumed scalar-capacity inequality enters the statement.
The zero-spin and exact spectral-normalization obligations remain open.
-/

theorem tp12b_nonzeroSpinBackground_uniform_choice
    (A r M : ℝ) (hA : 0 < A) (hr : 0 < r) (hM : 0 ≤ M) :
    ∃ K : ℕ, 0 < K ∧
      (∀ (J : ℤ) (u X ρ : ℝ),
        J ≠ 0 → 0 < X → 0 ≤ ρ →
          0 < tp12b_nonzeroSpinPhysicalBackground K J u X ρ M) ∧
      (∃ T : ℝ, 1 ≤ T ∧
        ∀ (J : ℤ) (E X u ρ : ℝ),
          J ≠ 0 → T^2 ≤ E → 2 < u → 0 < X →
          X^2+u^2 = 2*E → A*Real.exp (r*(X+u)) ≤ ρ →
          A*Real.exp ((Real.sqrt 2*r)*Real.sqrt E)/Real.sqrt (2*E) ≤
            tp12b_nonzeroSpinPhysicalBackground K J u X ρ M - 2*E/X) := by
  obtain ⟨K, hKbig⟩ :=
    exists_nat_gt (max (1 : ℝ) (3*M/2))
  have hKreal : (1 : ℝ) < (K : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) hKbig
  have hK : 0 < K := by
    exact_mod_cast (show (0 : ℝ) < K by linarith)
  have hsqrt : 1 ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_nonneg 2]
  have hMbound : 3*M/2 ≤ (K : ℝ) :=
    (le_max_right _ _).trans hKbig.le
  have hscale : (K : ℝ) ≤ (K : ℝ) * (2*Real.sqrt 2) := by
    have hk0 : (0 : ℝ) ≤ K := by positivity
    have hs : 0 ≤ 2*Real.sqrt 2 - 1 := by linarith
    nlinarith [mul_nonneg hk0 hs]
  have hcapacity : 3*M/2 ≤ (K : ℝ) * (2*Real.sqrt 2) :=
    hMbound.trans hscale
  obtain ⟨T, hT, hbound⟩ :=
    tp12b_scalar_background_exterior_lower K A r hA hr
  refine ⟨K, hK, ?_, T, hT, ?_⟩
  · intro J u X ρ hJ hX hρ
    exact tp12b_nonzeroSpinBackground_core_pos K J u X ρ M
      hJ hK hX hρ hM hcapacity
  · intro J E X u ρ hJ hE hu hX hcoord hρ
    have hmain := hbound E X u ρ M hE hu hX hcoord hρ
    have hfill : 0 ≤ (K : ℝ) * tp12b_completeSpinDensity J u := by
      exact mul_nonneg (by positivity)
        (le_of_lt (tp12b_completeSpinDensity_pos J u hJ))
    dsimp [tp12b_nonzeroSpinPhysicalBackground]
    linarith

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

/-!
Gate C R52: decisive necessity check for the terminal positivity theorem.
The physical balancing subtraction has a strictly positive coefficient
at the midpoint of its prescribed support.  Consequently, with a
fixed scalar multiplicity K and fixed nonzero J, the assembled
R50 background cannot be nonnegative for ALL nonnegative prescribed
subtraction amplitudes M.  This is a theorem about the exact formula,
not an added assumption, a bypass, or a claimed Gate C completion.
It shows that the terminal physical theorem must enforce the actual
relation of M to the seed or make its K choice depend on M as in R51b.
-/

theorem tp12b_scalarBackground_midpoint_exact (K : ℕ) (M : ℝ) :
    tp12b_ordinaryScalarBackground K (3/2) 1 0 M =
      (K : ℝ) * (2 * Real.sqrt 2) - 3*M/2 := by
  have hmid : (3 / 2 : ℝ) ∈ Set.Icc (1 : ℝ) 2 := by
    constructor <;> norm_num
  simp only [tp12b_ordinaryScalarBackground,
    tp12b_ordinarySeedWithDirectSubtraction,
    tp12b_directBalancingDensity, if_pos hmid,
    tp12b_balancingDensity]
  ring

theorem tp12b_nonzeroSpinBackground_fixedK_obstruction
    (K : ℕ) (J : ℤ) (hJ : J ≠ 0) :
    ∃ M : ℝ, 0 ≤ M ∧
      tp12b_nonzeroSpinPhysicalBackground K J (3/2) 1 0 M < 0 := by
  let C : ℝ := (K : ℝ) * (2 * Real.sqrt 2) +
    (K : ℝ) * tp12b_completeSpinDensity J (3/2)
  have hC : 0 ≤ C := by
    dsimp [C]
    apply add_nonneg
    · positivity
    · exact mul_nonneg (by positivity)
        (le_of_lt (tp12b_completeSpinDensity_pos J (3/2) hJ))
  refine ⟨C + 1, by linarith, ?_⟩
  dsimp [tp12b_nonzeroSpinPhysicalBackground]
  rw [tp12b_scalarBackground_midpoint_exact]
  dsimp [C] at hC
  dsimp [C]
  linarith

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

/-!
Gate C R53: sharp midpoint criterion for the actual assembled formula.
Unlike the older sufficient scalar-capacity condition, this is an exact
iff statement incorporating the complete nonzero-spin physical density.
It exposes the necessary physical relation between prescribed
balancing amplitude and the combined scalar plus lattice filler,
without importing or postulating that relation.
-/

theorem tp12b_nonzeroSpinBackground_midpoint_exact (K : ℕ)
    (J : ℤ) (M : ℝ) :
    tp12b_nonzeroSpinPhysicalBackground K J (3/2) 1 0 M =
      (K : ℝ) * (2 * Real.sqrt 2) +
        (K : ℝ) * tp12b_completeSpinDensity J (3/2) - 3*M/2 := by
  unfold tp12b_nonzeroSpinPhysicalBackground
  rw [tp12b_scalarBackground_midpoint_exact]
  ring

theorem tp12b_nonzeroSpinBackground_midpoint_criterion (K : ℕ)
    (J : ℤ) (M : ℝ) :
    0 ≤ tp12b_nonzeroSpinPhysicalBackground K J (3/2) 1 0 M ↔
      3*M/2 ≤ (K : ℝ) * (2 * Real.sqrt 2) +
        (K : ℝ) * tp12b_completeSpinDensity J (3/2) := by
  rw [tp12b_nonzeroSpinBackground_midpoint_exact]
  constructor <;> intro h <;> linarith

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

/-!
Gate C R54: exact physical lattice spin decomposition, including the
zero-spin axes and the unique zero vector.  The nonzero sectors are the
complete finite divisor sets certified at R49, while the zero-spin
sector is an infinite union of the two coordinate axes, not the empty
Finset returned by Int.divisorsAntidiag 0.  In particular the vacuum
is separated from the nonvacuum axis vectors.  No artificial
zero-spin regularization, divergent series value, or spectral atom is
introduced.  This is the exact lattice partition needed before any
analytic zero-spin sum can be certified.
-/

def tp12b_zeroSpinLattice : Set (ℤ × ℤ) :=
  {p | p.1 * p.2 = 0}

def tp12b_zeroSpinNonvacuum : Set (ℤ × ℤ) :=
  {p | p.1 * p.2 = 0 ∧ p ≠ (0,0)}

theorem tp12b_zeroSpinLattice_axes (p : ℤ × ℤ) :
    p ∈ tp12b_zeroSpinLattice ↔ p.1 = 0 ∨ p.2 = 0 := by
  simp [tp12b_zeroSpinLattice, mul_eq_zero]

theorem tp12b_zeroSpinNonvacuum_axes (p : ℤ × ℤ) :
    p ∈ tp12b_zeroSpinNonvacuum ↔
      (p.1 = 0 ∧ p.2 ≠ 0) ∨ (p.2 = 0 ∧ p.1 ≠ 0) := by
  rcases p with ⟨m,n⟩
  change (m * n = 0 ∧ (m,n) ≠ (0,0)) ↔
    (m = 0 ∧ n ≠ 0) ∨ (n = 0 ∧ m ≠ 0)
  constructor
  · rintro ⟨hmul, hneq⟩
    rcases mul_eq_zero.mp hmul with hm | hn
    · left
      refine ⟨hm, ?_⟩
      intro hn
      exact hneq (Prod.ext hm hn)
    · right
      refine ⟨hn, ?_⟩
      intro hm
      exact hneq (Prod.ext hm hn)
  · rintro (⟨hm, hn⟩ | ⟨hn, hm⟩)
    · refine ⟨mul_eq_zero.mpr (Or.inl hm), ?_⟩
      intro heq
      exact hn (congrArg Prod.snd heq)
    · refine ⟨mul_eq_zero.mpr (Or.inr hn), ?_⟩
      intro heq
      exact hm (congrArg Prod.fst heq)

theorem tp12b_zeroSpinLattice_vacuum_split (p : ℤ × ℤ) :
    p ∈ tp12b_zeroSpinLattice ↔
      p = (0,0) ∨ p ∈ tp12b_zeroSpinNonvacuum := by
  constructor
  · intro hp
    by_cases hv : p = (0,0)
    · exact Or.inl hv
    · exact Or.inr ⟨hp,hv⟩
  · rintro (rfl | hp)
    · simp [tp12b_zeroSpinLattice]
    · exact hp.1

theorem tp12b_allSpinLattice_partition (p : ℤ × ℤ) :
    (p ∈ tp12b_zeroSpinLattice) ∨
      (p.1 * p.2 ≠ 0 ∧
        p ∈ tp12b_completeSpinSector (p.1 * p.2)) := by
  by_cases hz : p.1 * p.2 = 0
  · exact Or.inl hz
  · refine Or.inr ⟨hz, ?_⟩
    exact (tp12b_completeSpinSector_exact (p.1 * p.2) hz p).mpr rfl

theorem tp12b_spinSectors_disjoint (J : ℤ) (hJ : J ≠ 0) :
    Disjoint tp12b_zeroSpinLattice
      (↑(tp12b_completeSpinSector J) : Set (ℤ × ℤ)) := by
  apply Set.disjoint_left.mpr
  intro p hz hp
  have h0 : p.1 * p.2 = 0 := hz
  have hprod : p.1 * p.2 = J :=
    (tp12b_completeSpinSector_exact J hJ p).mp hp
  exact hJ (hprod.symm.trans h0)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

/-!
Gate C R55: eliminate a spectral bookkeeping ambiguity before the
zero-spin analytic construction. Mathlib's complete divisor sector is
empty at J=0 BY DEFINITION; this cannot be used as the physical
zero-spin sector. For nonzero J the existing fixed-spin finite
truncations are exactly the intersections with the complete
physical divisor sector. At J=0 the finite truncations instead
select the two lattice axes. These equalities identify the correct
index sets for an eventual zero-spin spectral sum without inventing
a convergence or normalization assumption.
-/

theorem tp12b_completeSpinSector_zero_empty :
    tp12b_completeSpinSector 0 = ∅ := by
  simp [tp12b_completeSpinSector]

theorem tp12b_fixedSpinSlice_complete_inter (S : Finset (ℤ × ℤ))
    (J : ℤ) (hJ : J ≠ 0) :
    tp12b_fixedSpinSlice S J =
      S ∩ tp12b_completeSpinSector J := by
  ext p
  simp only [tp12b_fixedSpinSlice, Finset.mem_filter, Finset.mem_inter]
  rw [tp12b_completeSpinSector_exact J hJ p]

theorem tp12b_zeroSpinSlice_exact (S : Finset (ℤ × ℤ))
    (p : ℤ × ℤ) :
    p ∈ tp12b_fixedSpinSlice S 0 ↔
      p ∈ S ∧ p ∈ tp12b_zeroSpinLattice := by
  simp only [tp12b_fixedSpinSlice, Finset.mem_filter,
    tp12b_zeroSpinLattice, Set.mem_setOf_eq]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

/-!
Gate C R56: exact normalization and integrability of the ACTUAL
Gaussian radius-averaging weight used in the physical nonzero-spin
branch construction. This is the full-line radius integral, not the
previous scalar-half-line partition probe. No integrability or
normalization axiom is admitted. This does not yet prove summability
of the infinitely many zero-spin axis states or the physical
spectral normalization of their energy pushforward.
-/

theorem tp12b_radiusGaussianWeight_integrable :
    MeasureTheory.Integrable tp12b_radiusGaussianWeight
      MeasureTheory.volume := by
  unfold tp12b_radiusGaussianWeight
  have h := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1))
  have h' : MeasureTheory.Integrable
      (fun r : ℝ => Real.exp (-(1 : ℝ) * r ^ 2))
      MeasureTheory.volume := h
  convert h'.div_const (Real.sqrt Real.pi) using 1
  funext r
  ring

theorem tp12b_radiusGaussianWeight_normalized :
    (∫ r : ℝ, tp12b_radiusGaussianWeight r
      ∂MeasureTheory.volume) = 1 := by
  unfold tp12b_radiusGaussianWeight
  rw [MeasureTheory.integral_div]
  have heq : (fun r : ℝ => Real.exp (-(r^2))) =
      (fun r : ℝ => Real.exp (-(1 : ℝ) * r^2)) := by
    funext r
    ring
  rw [heq, integral_gaussian]
  simp only [div_one]
  exact div_self (ne_of_gt (Real.sqrt_pos.2 Real.pi_pos))

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

/-!
Gate C R57: ACTUAL infinite zero-spin coordinate-axis Gaussian sums.
For every positive modular height y and every finite real radius r,
the nonvacuum momentum and winding axes each have a convergent
thermal Gaussian series. We use Mathlib's genuine domination theorem
Real.summable_exp_nat_mul_of_ge, rather than postulating convergence.
The n=0 term is excluded so that the vacuum is not double-counted.
The two positive/nonnegative charge signs each contribute multiplicity 2.
This establishes pointwise thermal convergence of the zero-spin
partition sector. Its inverse Laplace spectral density and interchange
with the radius integral remain further analytic obligations.
-/

def tp12b_zeroAxisGaussianTerm (a : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-a * ((n + 1 : ℕ) : ℝ)^2)

theorem tp12b_zeroAxisGaussian_summable (a : ℝ) (ha : 0 < a) :
    Summable (tp12b_zeroAxisGaussianTerm a) := by
  have hc : -a < 0 := neg_lt_zero.mpr ha
  have hbound : ∀ n : ℕ, (n : ℝ) ≤ (((n + 1 : ℕ) : ℝ)^2) := by
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hsucc : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hsucc]
    nlinarith [sq_nonneg (n : ℝ)]
  have hbase : Summable
      (fun n : ℕ => Real.exp ((n : ℝ) * (-a))) :=
    Real.summable_exp_nat_mul_iff.mpr hc
  have hgauss : Summable
      (fun n : ℕ => Real.exp
        (-a * (((n + 1 : ℕ) : ℝ)^2))) :=
    hbase.of_nonneg_of_le
      (fun n => (Real.exp_pos _).le)
      (fun n => Real.exp_monotone (by
        calc
          -a * (((n + 1 : ℕ) : ℝ)^2) ≤
              -a * (n : ℝ) :=
            mul_le_mul_of_nonpos_left (hbound n) (neg_nonpos.mpr ha.le)
          _ = (n : ℝ) * (-a) := by ring))
  exact hgauss

def tp12b_zeroSpinThermalAxisTerm (y r : ℝ) (n : ℕ) : ℝ :=
  2 * tp12b_zeroAxisGaussianTerm
      (2 * Real.pi * y * Real.exp (2*r)) n +
    2 * tp12b_zeroAxisGaussianTerm
      (2 * Real.pi * y * Real.exp (-(2*r))) n

theorem tp12b_zeroSpinThermalAxis_summable (y r : ℝ) (hy : 0 < y) :
    Summable (tp12b_zeroSpinThermalAxisTerm y r) := by
  have ha : 0 < 2 * Real.pi * y * Real.exp (2*r) := by positivity
  have hb : 0 < 2 * Real.pi * y * Real.exp (-(2*r)) := by positivity
  have h1 := tp12b_zeroAxisGaussian_summable
    (2 * Real.pi * y * Real.exp (2*r)) ha
  have h2 := tp12b_zeroAxisGaussian_summable
    (2 * Real.pi * y * Real.exp (-(2*r))) hb
  unfold tp12b_zeroSpinThermalAxisTerm
  exact (h1.mul_left 2).add (h2.mul_left 2)

def tp12b_zeroSpinThermalPartition (y r : ℝ) : ℝ :=
  ∑' n : ℕ, tp12b_zeroSpinThermalAxisTerm y r n

theorem tp12b_zeroSpinThermalPartition_wellDefined (y r : ℝ)
    (hy : 0 < y) :
    Summable (tp12b_zeroSpinThermalAxisTerm y r) :=
  tp12b_zeroSpinThermalAxis_summable y r hy

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12b_zeroAxisGaussian_inverse_bound (a : ℝ) (ha : 0 < a)
    (n : ℕ) :
    tp12b_zeroAxisGaussianTerm a n ≤
      (1 / a) * (1 / ((n : ℝ)+1)^2) := by
  have hn : 0 < (n : ℝ)+1 := by positivity
  let z : ℝ := a * ((n : ℝ)+1)^2
  have hz : 0 < z := by dsimp [z]; positivity
  have he : z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
  have h := (div_le_div_iff₀ (Real.exp_pos z) hz).2
    (show (1 : ℝ) * z ≤ 1 * Real.exp z by simpa using he)
  have hcast : ((n+1 : ℕ) : ℝ) = (n : ℝ)+1 := by push_cast; ring
  unfold tp12b_zeroAxisGaussianTerm
  rw [hcast]
  rw [show -a * ((n : ℝ)+1)^2 = -z by dsimp [z]; ring]
  rw [Real.exp_neg, ← one_div]
  calc
    1 / Real.exp z ≤ 1 / z := h
    _ = _ := by dsimp [z]; field_simp

theorem tp12b_zeroAxisGaussian_tsum_bound (a : ℝ) (ha : 0 < a) :
    (∑' n : ℕ, tp12b_zeroAxisGaussianTerm a n) ≤
      (1/a) * (∑' n : ℕ, 1 / ((n : ℝ)+1)^2) := by
  have hs := tp12b_inverse_square_summable.mul_left (1/a)
  have h := (tp12b_zeroAxisGaussian_summable a ha).tsum_le_tsum
    (tp12b_zeroAxisGaussian_inverse_bound a ha) hs
  simpa only [tsum_mul_left] using h

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory

def tp12b_zeroRadiusTerm (y : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  tp12b_radiusGaussianWeight r * tp12b_zeroSpinThermalAxisTerm y r n

def tp12b_zeroRadiusMajor (y r : ℝ) : ℝ :=
  (4 * Real.exp 2 / (2 * Real.pi * y * Real.sqrt Real.pi)) *
    Real.exp (-(1/2 : ℝ) * r^2)

theorem tp12b_zeroRadiusMajor_integrable (y : ℝ) :
    Integrable (tp12b_zeroRadiusMajor y) volume := by
  unfold tp12b_zeroRadiusMajor
  exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1/2)).const_mul _

theorem tp12b_zeroRadiusTerm_nonneg (y : ℝ) (n : ℕ) (r : ℝ) :
    0 ≤ tp12b_zeroRadiusTerm y n r := by
  unfold tp12b_zeroRadiusTerm tp12b_radiusGaussianWeight
    tp12b_zeroSpinThermalAxisTerm tp12b_zeroAxisGaussianTerm
  positivity

theorem tp12b_zeroRadiusTerm_bound (y : ℝ) (hy : 0 < y) (n : ℕ) (r : ℝ) :
    tp12b_zeroRadiusTerm y n r ≤
      tp12b_zeroRadiusMajor y r * (1 / ((n : ℝ)+1)^2) := by
  let c : ℝ := 2 * Real.pi * y
  let d : ℝ := 1 / ((n : ℝ)+1)^2
  have hc : 0 < c := by dsimp [c]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hp := tp12b_zeroAxisGaussian_inverse_bound (c * Real.exp (2*r))
    (mul_pos hc (Real.exp_pos _)) n
  have hm := tp12b_zeroAxisGaussian_inverse_bound (c * Real.exp (-(2*r)))
    (mul_pos hc (Real.exp_pos _)) n
  have hs : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hw : 0 ≤ tp12b_radiusGaussianWeight r := by
    unfold tp12b_radiusGaussianWeight; positivity
  have h1 : Real.exp (-(r^2) - 2*r) ≤ Real.exp (2 - (1/2 : ℝ)*r^2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (r+2)])
  have h2 : Real.exp (-(r^2) + 2*r) ≤ Real.exp (2 - (1/2 : ℝ)*r^2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (r-2)])
  calc
    tp12b_zeroRadiusTerm y n r ≤ tp12b_radiusGaussianWeight r *
        (2 * ((1/(c * Real.exp (2*r))) * d) +
         2 * ((1/(c * Real.exp (-(2*r)))) * d)) := by
      unfold tp12b_zeroRadiusTerm tp12b_zeroSpinThermalAxisTerm
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hp (by norm_num))
          (mul_le_mul_of_nonneg_left hm (by norm_num))) hw
    _ = (2/(c * Real.sqrt Real.pi)) *
        (Real.exp (-(r^2)-2*r) + Real.exp (-(r^2)+2*r)) * d := by
      unfold tp12b_radiusGaussianWeight
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_neg]
      field_simp [ne_of_gt hc, ne_of_gt hs, Real.exp_ne_zero]
      <;> ring
    _ ≤ (2/(c * Real.sqrt Real.pi)) *
        (Real.exp (2-(1/2 : ℝ)*r^2) + Real.exp (2-(1/2 : ℝ)*r^2)) * d :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)) hd
    _ = _ := by
      unfold tp12b_zeroRadiusMajor
      rw [sub_eq_add_neg, Real.exp_add]
      dsimp [c,d]
      ring

theorem tp12b_zeroRadiusTerm_integrable (y : ℝ) (hy : 0 < y) (n : ℕ) :
    Integrable (tp12b_zeroRadiusTerm y n) volume := by
  have hcont : Continuous (tp12b_zeroRadiusTerm y n) := by
    unfold tp12b_zeroRadiusTerm tp12b_radiusGaussianWeight
      tp12b_zeroSpinThermalAxisTerm tp12b_zeroAxisGaussianTerm
    fun_prop
  apply ((tp12b_zeroRadiusMajor_integrable y).mul_const
    (1 / ((n : ℝ)+1)^2)).mono' hcont.aestronglyMeasurable
  filter_upwards [] with r
  rw [Real.norm_eq_abs, abs_of_nonneg (tp12b_zeroRadiusTerm_nonneg y n r)]
  exact tp12b_zeroRadiusTerm_bound y hy n r

theorem tp12b_zeroRadius_integral_norm_summable (y : ℝ) (hy : 0 < y) :
    Summable (fun n : ℕ => ∫ r : ℝ, ‖tp12b_zeroRadiusTerm y n r‖ ∂volume) := by
  apply Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _)) _
    (tp12b_inverse_square_summable.mul_left (∫ r : ℝ, tp12b_zeroRadiusMajor y r ∂volume))
  intro n
  rw [← integral_mul_const]
  apply integral_mono_ae (tp12b_zeroRadiusTerm_integrable y hy n).norm
    ((tp12b_zeroRadiusMajor_integrable y).mul_const _)
  filter_upwards [] with r
  rw [Real.norm_eq_abs, abs_of_nonneg (tp12b_zeroRadiusTerm_nonneg y n r)]
  exact tp12b_zeroRadiusTerm_bound y hy n r

theorem tp12b_zeroRadius_partition_integrable (y : ℝ) (hy : 0 < y) :
    Integrable (fun r : ℝ => tp12b_radiusGaussianWeight r *
      tp12b_zeroSpinThermalPartition y r) volume := by
  have hm (n : ℕ) : Measurable (tp12b_zeroRadiusTerm y n) := by
    unfold tp12b_zeroRadiusTerm tp12b_radiusGaussianWeight
      tp12b_zeroSpinThermalAxisTerm tp12b_zeroAxisGaussianTerm
    fun_prop
  have hmeas : Measurable (fun r : ℝ => ∑' n, tp12b_zeroRadiusTerm y n r) :=
    by
      apply measurable_of_tendsto_metrizable
        (f := fun n r => ∑ k ∈ Finset.range n, tp12b_zeroRadiusTerm y k r)
      · intro n
        exact Finset.measurable_sum _ (fun k _ => hm k)
      · rw [tendsto_pi_nhds]
        intro r
        exact ((tp12b_zeroSpinThermalAxis_summable y r hy).mul_left
          (tp12b_radiusGaussianWeight r)).hasSum.tendsto_sum_nat
  have heq (r : ℝ) : (∑' n, tp12b_zeroRadiusTerm y n r) =
      tp12b_radiusGaussianWeight r * tp12b_zeroSpinThermalPartition y r := by
    unfold tp12b_zeroRadiusTerm tp12b_zeroSpinThermalPartition
    exact tsum_mul_left
  have hs (r : ℝ) : Summable (fun n => tp12b_zeroRadiusTerm y n r) :=
    (tp12b_zeroSpinThermalAxis_summable y r hy).mul_left _
  have hdom (r : ℝ) := (hs r).tsum_le_tsum
    (fun n => tp12b_zeroRadiusTerm_bound y hy n r)
    (tp12b_inverse_square_summable.mul_left (tp12b_zeroRadiusMajor y r))
  have h := (tp12b_zeroRadiusMajor_integrable y).mul_const
    (∑' n : ℕ, 1 / ((n : ℝ)+1)^2)
  apply h.mono' (by simpa only [heq] using hmeas.aestronglyMeasurable)
  filter_upwards [] with r
  rw [← heq r, Real.norm_eq_abs, abs_of_nonneg
    (tsum_nonneg (fun n => tp12b_zeroRadiusTerm_nonneg y n r))]
  simpa only [tsum_mul_left] using hdom r

theorem tp12b_zeroRadius_integral_interchange (y : ℝ) (hy : 0 < y) :
    (∑' n : ℕ, ∫ r : ℝ, tp12b_zeroRadiusTerm y n r ∂volume) =
      ∫ r : ℝ, tp12b_radiusGaussianWeight r *
        tp12b_zeroSpinThermalPartition y r ∂volume := by
  rw [integral_tsum_of_summable_integral_norm
    (tp12b_zeroRadiusTerm_integrable y hy)
    (tp12b_zeroRadius_integral_norm_summable y hy)]
  apply integral_congr_ae
  filter_upwards [] with r
  unfold tp12b_zeroRadiusTerm tp12b_zeroSpinThermalPartition
  exact tsum_mul_left

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

def tp12b_axisMap (a r : ℝ) : ℝ := a * Real.exp r

def tp12b_axisDensity (a u : ℝ) : ℝ :=
  tp12b_radiusGaussianWeight (Real.log (u / a)) / u

theorem tp12b_axisMap_image (a : ℝ) (ha : 0 < a) :
    tp12b_axisMap a '' (Set.univ : Set ℝ) = Set.Ioi 0 := by
  ext u
  constructor
  · rintro ⟨r, _, rfl⟩
    exact mul_pos ha (Real.exp_pos _)
  · intro hu
    have hu' : 0 < u := hu
    refine ⟨Real.log (u/a), Set.mem_univ _, ?_⟩
    unfold tp12b_axisMap
    rw [Real.exp_log (div_pos hu' ha)]
    field_simp

theorem tp12b_axisMap_deriv (a r : ℝ) :
    HasDerivAt (tp12b_axisMap a) (tp12b_axisMap a r) r := by
  exact (Real.hasDerivAt_exp r).const_mul a

theorem tp12b_axisMap_injective (a : ℝ) (ha : 0 < a) :
    Function.Injective (tp12b_axisMap a) := by
  intro x y h
  apply Real.exp_injective
  exact mul_left_cancel₀ (ne_of_gt ha) h

theorem tp12b_axisDensity_change (a : ℝ) (ha : 0 < a) (g : ℝ → ℝ) :
    (∫ u in Set.Ioi (0 : ℝ), tp12b_axisDensity a u * g u) =
      ∫ r : ℝ, tp12b_radiusGaussianWeight r * g (tp12b_axisMap a r) := by
  have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := (Set.univ : Set ℝ)) (f := tp12b_axisMap a)
    (f' := tp12b_axisMap a) MeasurableSet.univ
    (fun x _ => (tp12b_axisMap_deriv a x).hasDerivWithinAt)
    (tp12b_axisMap_injective a ha).injOn
    (fun u => tp12b_axisDensity a u * g u)
  rw [tp12b_axisMap_image a ha, MeasureTheory.setIntegral_univ] at h
  rw [h]
  apply integral_congr_ae
  filter_upwards [] with x
  have hp : 0 < tp12b_axisMap a x := mul_pos ha (Real.exp_pos _)
  have hl : Real.log (tp12b_axisMap a x / a) = x := by
    unfold tp12b_axisMap
    rw [show a * Real.exp x / a = Real.exp x by field_simp]
    exact Real.log_exp x
  rw [smul_eq_mul, abs_of_pos hp]
  unfold tp12b_axisDensity
  rw [hl]
  field_simp
  <;> ring

theorem tp12b_axisDensity_normalized (a : ℝ) (ha : 0 < a) :
    (∫ u in Set.Ioi (0 : ℝ), tp12b_axisDensity a u) = 1 := by
  simpa only [mul_one, tp12b_radiusGaussianWeight_normalized] using
    tp12b_axisDensity_change a ha (fun _ => 1)

theorem tp12b_axisDensity_thermal (a : ℝ) (ha : 0 < a) (y : ℝ) :
    (∫ u in Set.Ioi (0 : ℝ), tp12b_axisDensity a u *
      Real.exp (-2 * Real.pi * y * u^2)) =
    ∫ r : ℝ, tp12b_radiusGaussianWeight r *
      Real.exp (-2 * Real.pi * y * (a * Real.exp r)^2) :=
  tp12b_axisDensity_change a ha _

theorem tp12b_axisDensity_four_normalized (a : ℝ) (ha : 0 < a) :
    (∫ u in Set.Ioi (0 : ℝ), 4 * tp12b_axisDensity a u) = 4 := by
  rw [integral_const_mul, tp12b_axisDensity_normalized a ha]
  ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

theorem tp12b_radiusGaussianWeight_even (r : ℝ) :
    tp12b_radiusGaussianWeight (-r) = tp12b_radiusGaussianWeight r := by
  unfold tp12b_radiusGaussianWeight
  rw [neg_sq]

theorem tp12b_axisThermal_integrable (a y : ℝ) (hy : 0 < y) :
    Integrable (fun r : ℝ => tp12b_radiusGaussianWeight r *
      Real.exp (-2 * Real.pi * y * (a * Real.exp r)^2)) volume := by
  apply tp12b_radiusGaussianWeight_integrable.mono'
  · apply Continuous.aestronglyMeasurable
    unfold tp12b_radiusGaussianWeight
    fun_prop
  · filter_upwards [] with r
    have hw : 0 ≤ tp12b_radiusGaussianWeight r := by
      unfold tp12b_radiusGaussianWeight
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right hw (Real.exp_le_one_iff.mpr (by
      have hp : 0 ≤ 2 * Real.pi * y := by positivity
      nlinarith [mul_nonneg hp (sq_nonneg (a * Real.exp r))]))

theorem tp12b_axisThermal_reflection (a y : ℝ) :
    (∫ r : ℝ, tp12b_radiusGaussianWeight r *
      Real.exp (-2 * Real.pi * y * (a * Real.exp (-r))^2)) =
    ∫ r : ℝ, tp12b_radiusGaussianWeight r *
      Real.exp (-2 * Real.pi * y * (a * Real.exp r)^2) := by
  let f : ℝ → ℝ := fun r => tp12b_radiusGaussianWeight r *
    Real.exp (-2 * Real.pi * y * (a * Real.exp r)^2)
  calc
    _ = ∫ r : ℝ, f (-r) := by
      apply integral_congr_ae
      filter_upwards [] with r
      simp only [f, tp12b_radiusGaussianWeight_even]
    _ = ∫ r : ℝ, f r := by
      first
      | exact integral_comp_neg f
      | exact (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding f
      | exact (MeasureTheory.measurePreserving_neg (volume : Measure ℝ)).integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding f

theorem tp12b_zeroRadius_fourfold_thermal (y : ℝ) (hy : 0 < y) (n : ℕ) :
    (∫ r : ℝ, tp12b_zeroRadiusTerm y n r) =
      ∫ u in Set.Ioi (0 : ℝ), (4 * tp12b_axisDensity ((n : ℝ)+1) u) *
        Real.exp (-2 * Real.pi * y * u^2) := by
  let a : ℝ := (n : ℝ)+1
  have ha : 0 < a := by dsimp [a]; positivity
  let f : ℝ → ℝ := fun r => tp12b_radiusGaussianWeight r *
    Real.exp (-2 * Real.pi * y * (a * Real.exp r)^2)
  have hf : Integrable f volume := tp12b_axisThermal_integrable a y hy
  have hg : Integrable (fun r : ℝ => f (-r)) volume := by
    first
    | exact hf.comp_neg
    | exact hf.comp_measurePreserving (Measure.measurePreserving_neg (volume : Measure ℝ))
    | exact hf.comp_measurePreserving (MeasureTheory.measurePreserving_neg (volume : Measure ℝ))
  have heq (r : ℝ) : tp12b_zeroRadiusTerm y n r = 2 * f r + 2 * f (-r) := by
    unfold tp12b_zeroRadiusTerm tp12b_zeroSpinThermalAxisTerm tp12b_zeroAxisGaussianTerm
    simp only [f, tp12b_radiusGaussianWeight_even]
    push_cast
    have h1 : Real.exp (2*r) = (Real.exp r)^2 := by
      rw [show 2*r = r+r by ring, Real.exp_add]; ring
    have h2 : Real.exp (-(2*r)) = (Real.exp (-r))^2 := by
      rw [show -(2*r) = -r + -r by ring, Real.exp_add]; ring
    rw [h1,h2]
    dsimp [a]
    congr 1 <;> ring_nf
  have hr : (∫ r : ℝ, f (-r)) = ∫ r : ℝ, f r := by
    simpa only [f, tp12b_radiusGaussianWeight_even] using tp12b_axisThermal_reflection a y
  calc
    _ = ∫ r : ℝ, (2 * f r + 2 * f (-r)) := integral_congr_ae (Filter.Eventually.of_forall heq)
    _ = 4 * (∫ r : ℝ, f r) := by
      rw [integral_add (hf.const_mul 2) (hg.const_mul 2), integral_const_mul, integral_const_mul, hr]
      ring
    _ = _ := by
      rw [← tp12b_axisDensity_thermal a ha y]
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with u
      ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

def tp12b_scalarAxisDensity (n : ℕ) (u : ℝ) : ℝ :=
  4 * tp12b_axisDensity ((n : ℝ)+1) u

def tp12b_scalarAxisThermal (y : ℝ) (n : ℕ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), tp12b_scalarAxisDensity n u *
    Real.exp (-2 * Real.pi * y * u^2)

theorem tp12b_scalarAxisDensity_normalized (n : ℕ) :
    (∫ u in Set.Ioi (0 : ℝ), tp12b_scalarAxisDensity n u) = 4 := by
  exact tp12b_axisDensity_four_normalized _ (by positivity)

theorem tp12b_scalarAxisDensity_nonneg (n : ℕ) (u : ℝ) (hu : 0 < u) :
    0 ≤ tp12b_scalarAxisDensity n u := by
  unfold tp12b_scalarAxisDensity tp12b_axisDensity tp12b_radiusGaussianWeight
  positivity

theorem tp12b_scalarAxisThermal_summable (y : ℝ) (hy : 0 < y) :
    Summable (tp12b_scalarAxisThermal y) := by
  have h := tp12b_zeroRadius_integral_norm_summable y hy
  have heq (n : ℕ) : (∫ r : ℝ, ‖tp12b_zeroRadiusTerm y n r‖) =
      tp12b_scalarAxisThermal y n := by
    calc
      _ = ∫ r : ℝ, tp12b_zeroRadiusTerm y n r := by
        apply integral_congr_ae
        filter_upwards [] with r
        exact Real.norm_of_nonneg (tp12b_zeroRadiusTerm_nonneg y n r)
      _ = _ := tp12b_zeroRadius_fourfold_thermal y hy n
  simpa only [heq] using h

theorem tp12b_scalarAxisThermal_nonneg (y : ℝ) (n : ℕ) :
    0 ≤ tp12b_scalarAxisThermal y n := by
  unfold tp12b_scalarAxisThermal
  apply setIntegral_nonneg measurableSet_Ioi
  intro u hu
  exact mul_nonneg (tp12b_scalarAxisDensity_nonneg n u hu) (Real.exp_pos _).le

theorem tp12b_zeroSpin_spectral_representation (y : ℝ) (hy : 0 < y) :
    (∫ r : ℝ, tp12b_radiusGaussianWeight r *
      tp12b_zeroSpinThermalPartition y r) =
      ∑' n : ℕ, tp12b_scalarAxisThermal y n := by
  rw [← tp12b_zeroRadius_integral_interchange y hy]
  apply tsum_congr
  intro n
  exact tp12b_zeroRadius_fourfold_thermal y hy n

theorem tp12b_zeroSpin_spectral_certificate (y : ℝ) (hy : 0 < y) :
    Summable (tp12b_scalarAxisThermal y) ∧
    (∀ n, (∫ u in Set.Ioi (0 : ℝ), tp12b_scalarAxisDensity n u) = 4) ∧
    (∀ n u, 0 < u → 0 ≤ tp12b_scalarAxisDensity n u) ∧
    (∫ r : ℝ, tp12b_radiusGaussianWeight r *
      tp12b_zeroSpinThermalPartition y r) =
      ∑' n : ℕ, tp12b_scalarAxisThermal y n :=
  ⟨tp12b_scalarAxisThermal_summable y hy,
    tp12b_scalarAxisDensity_normalized,
    tp12b_scalarAxisDensity_nonneg,
    tp12b_zeroSpin_spectral_representation y hy⟩

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

def tp12b_scalarCompletionScale (n : ℕ) : ℝ :=
  ((n : ℝ)+1) / Real.sqrt 2

def tp12b_scalarCompletionDensity (n : ℕ) (v : ℝ) : ℝ :=
  if 0 < v then 4 * tp12b_axisDensity (tp12b_scalarCompletionScale n) v else 0

theorem tp12b_scalarCompletionScale_pos (n : ℕ) :
    0 < tp12b_scalarCompletionScale n := by
  unfold tp12b_scalarCompletionScale
  positivity

theorem tp12b_scalarCompletionDensity_formula (n : ℕ) (v : ℝ) (hv : 0 < v) :
    tp12b_scalarCompletionDensity n v =
      4 * tp12b_radiusGaussianWeight (Real.log (Real.sqrt 2 * v / ((n : ℝ)+1))) / v := by
  unfold tp12b_scalarCompletionDensity tp12b_axisDensity tp12b_scalarCompletionScale
  rw [if_pos hv]
  rw [show v / (((n : ℝ)+1) / Real.sqrt 2) =
      Real.sqrt 2 * v / ((n : ℝ)+1) by
        have hn : (n : ℝ)+1 ≠ 0 := by positivity
        have hs : Real.sqrt 2 ≠ 0 := by positivity
        field_simp [hn, hs] <;> ring]
  ring

theorem tp12b_scalarCompletionDensity_pos (n : ℕ) (v : ℝ) (hv : 0 < v) :
    0 < tp12b_scalarCompletionDensity n v := by
  rw [tp12b_scalarCompletionDensity_formula n v hv]
  exact div_pos (mul_pos (by norm_num) (tp12b_radiusGaussianWeight_pos _)) hv

theorem tp12b_scalarCompletionDensity_threshold (n : ℕ) :
    tp12b_scalarCompletionDensity n 0 = 0 := by
  simp [tp12b_scalarCompletionDensity]

theorem tp12b_scalarCompletionDensity_normalized (n : ℕ) :
    (∫ v in Set.Ioi (0 : ℝ), tp12b_scalarCompletionDensity n v) = 4 := by
  rw [← tp12b_axisDensity_four_normalized _ (tp12b_scalarCompletionScale_pos n)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  exact if_pos hv

theorem tp12b_scalarCompletionDensity_no_atom (n : ℕ) (v : ℝ) :
    (∫ x in ({v} : Set ℝ), tp12b_scalarCompletionDensity n x) = 0 := by
  simp

theorem tp12b_scalarCompletion_thermal (y : ℝ) (n : ℕ) :
    (∫ v in Set.Ioi (0 : ℝ), tp12b_scalarCompletionDensity n v *
      Real.exp (-2 * Real.pi * y * v^2)) =
      tp12b_scalarAxisThermal (y/2) n := by
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hs2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  calc
    _ = ∫ v in Set.Ioi (0 : ℝ), 4 * (tp12b_axisDensity
        (tp12b_scalarCompletionScale n) v * Real.exp (-2 * Real.pi * y * v^2)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro v hv
      have hv' : 0 < v := hv
      change tp12b_scalarCompletionDensity n v * Real.exp (-2 * Real.pi * y * v^2) = _
      simp only [tp12b_scalarCompletionDensity, if_pos hv']
      ring
    _ = 4 * (∫ r : ℝ, tp12b_radiusGaussianWeight r *
        Real.exp (-2 * Real.pi * y * (tp12b_scalarCompletionScale n * Real.exp r)^2)) := by
      rw [integral_const_mul, tp12b_axisDensity_thermal _ (tp12b_scalarCompletionScale_pos n)]
    _ = _ := by
      unfold tp12b_scalarAxisThermal tp12b_scalarAxisDensity
      rw [show (fun u : ℝ => 4 * tp12b_axisDensity ((n : ℝ)+1) u *
          Real.exp (-2 * Real.pi * (y/2) * u^2)) =
          (fun u : ℝ => 4 * (tp12b_axisDensity ((n : ℝ)+1) u *
          Real.exp (-2 * Real.pi * (y/2) * u^2))) by funext u; ring]
      rw [integral_const_mul, tp12b_axisDensity_thermal _ (by positivity)]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with r
      congr 2
      unfold tp12b_scalarCompletionScale
      field_simp <;> rw [hs2] <;> ring

theorem tp12b_scalarCompletion_spectral (y : ℝ) (hy : 0 < y) :
    Summable (fun n : ℕ => ∫ v in Set.Ioi (0 : ℝ),
      tp12b_scalarCompletionDensity n v * Real.exp (-2 * Real.pi * y * v^2)) ∧
    (∫ r : ℝ, tp12b_radiusGaussianWeight r *
      tp12b_zeroSpinThermalPartition (y/2) r) =
      ∑' n : ℕ, ∫ v in Set.Ioi (0 : ℝ),
        tp12b_scalarCompletionDensity n v * Real.exp (-2 * Real.pi * y * v^2) := by
  simp only [tp12b_scalarCompletion_thermal]
  exact ⟨tp12b_scalarAxisThermal_summable _ (by positivity),
    tp12b_zeroSpin_spectral_representation _ (by positivity)⟩

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology

def tp12b_scalarDensityTotal (v : ℝ) : ℝ :=
  ∑' n : ℕ, tp12b_scalarCompletionDensity n v

def tp12b_scalarDensityBound : ℝ :=
  8 * Real.exp 1 / Real.sqrt Real.pi

theorem tp12b_scalarCompletionDensity_bound (n : ℕ) (v : ℝ) :
    0 ≤ tp12b_scalarCompletionDensity n v ∧
    tp12b_scalarCompletionDensity n v ≤
      tp12b_scalarDensityBound * max v 0 * (1 / ((n : ℝ)+1)^2) := by
  by_cases hv : 0 < v
  · have hn : 0 < (n : ℝ)+1 := by positivity
    have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
    let x : ℝ := Real.sqrt 2 * v / ((n : ℝ)+1)
    have hx : 0 < x := by dsimp [x]; positivity
    have he : Real.exp (-(Real.log x)^2) ≤ Real.exp 1 * x^2 := by
      calc
        _ ≤ Real.exp (1 + 2 * Real.log x) :=
          Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (Real.log x + 1)])
        _ = _ := by
          rw [Real.exp_add, show 2 * Real.log x = Real.log x + Real.log x by ring,
            Real.exp_add, Real.exp_log hx]
          ring
    constructor
    · exact (tp12b_scalarCompletionDensity_pos n v hv).le
    · rw [tp12b_scalarCompletionDensity_formula n v hv, max_eq_left hv.le]
      unfold tp12b_radiusGaussianWeight tp12b_scalarDensityBound
      change 4 * (Real.exp (-(Real.log x)^2) / Real.sqrt Real.pi) / v ≤ _
      calc
        _ ≤ 4 * (Real.exp 1 * x^2 / Real.sqrt Real.pi) / v := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he hp.le) (by norm_num)) hv.le
        _ = _ := by
          dsimp [x]
          have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
          field_simp [ne_of_gt hv, ne_of_gt hn, ne_of_gt hp]
          <;> rw [mul_pow, hs] <;> ring
  · simp [tp12b_scalarCompletionDensity, hv, max_eq_right (le_of_not_gt hv)]

theorem tp12b_scalarDensityTotal_summable (v : ℝ) :
    Summable (fun n : ℕ => tp12b_scalarCompletionDensity n v) :=
  Summable.of_nonneg_of_le
    (fun n => (tp12b_scalarCompletionDensity_bound n v).1)
    (fun n => (tp12b_scalarCompletionDensity_bound n v).2)
    (tp12b_inverse_square_summable.mul_left (tp12b_scalarDensityBound * max v 0))

theorem tp12b_scalarDensityTotal_bound (v : ℝ) :
    0 ≤ tp12b_scalarDensityTotal v ∧
    tp12b_scalarDensityTotal v ≤
      tp12b_scalarDensityBound * max v 0 * (∑' n : ℕ, 1 / ((n : ℝ)+1)^2) := by
  unfold tp12b_scalarDensityTotal
  constructor
  · exact tsum_nonneg (fun n => (tp12b_scalarCompletionDensity_bound n v).1)
  · have h := (tp12b_scalarDensityTotal_summable v).tsum_le_tsum
      (fun n => (tp12b_scalarCompletionDensity_bound n v).2)
      (tp12b_inverse_square_summable.mul_left (tp12b_scalarDensityBound * max v 0))
    simpa only [tsum_mul_left] using h

theorem tp12b_scalarDensityTotal_threshold_limit :
    Tendsto tp12b_scalarDensityTotal (𝓝 0) (𝓝 0) := by
  have hc : Continuous (fun v : ℝ => tp12b_scalarDensityBound * max v 0 *
      (∑' n : ℕ, 1 / ((n : ℝ)+1)^2)) := by fun_prop
  have ht := hc.continuousAt (x := (0 : ℝ))
  have ht' : Tendsto (fun v : ℝ => tp12b_scalarDensityBound * max v 0 *
      (∑' n : ℕ, 1 / ((n : ℝ)+1)^2)) (𝓝 0) (𝓝 0) := by
    simpa [ContinuousAt] using ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
    (fun v => (tp12b_scalarDensityTotal_bound v).1)
    (fun v => (tp12b_scalarDensityTotal_bound v).2)

def tp12b_fullLatticeContinuousDensity (J : ℤ) (v : ℝ) : ℝ :=
  if J = 0 then tp12b_scalarDensityTotal v else tp12b_completeSpinDensity J v

theorem tp12b_fullLatticeContinuousDensity_scalar (v : ℝ) :
    tp12b_fullLatticeContinuousDensity 0 v = tp12b_scalarDensityTotal v := by
  simp [tp12b_fullLatticeContinuousDensity]

theorem tp12b_fullLatticeContinuousDensity_nonzero (J : ℤ) (hJ : J ≠ 0) (v : ℝ) :
    tp12b_fullLatticeContinuousDensity J v = tp12b_completeSpinDensity J v := by
  simp [tp12b_fullLatticeContinuousDensity, hJ]

theorem tp12b_fullLatticeContinuousDensity_no_atom (J : ℤ) (v : ℝ) :
    (∫ x in ({v} : Set ℝ), tp12b_fullLatticeContinuousDensity J x) = 0 := by
  simp

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology

theorem tp12b_scalarCompletionDensity_continuous (n : ℕ) :
    Continuous (tp12b_scalarCompletionDensity n) := by
  rw [continuous_iff_continuousAt]
  intro v
  rcases lt_trichotomy v 0 with hv | hv | hv
  · have he : tp12b_scalarCompletionDensity n =ᶠ[𝓝 v] (fun _ : ℝ => 0) := by
      filter_upwards [gt_mem_nhds hv] with x hx
      simp [tp12b_scalarCompletionDensity, not_lt_of_ge hx.le]
    exact continuousAt_const.congr_of_eventuallyEq he
  · subst v
    rw [ContinuousAt, tp12b_scalarCompletionDensity_threshold]
    have hc : Continuous (fun v : ℝ => tp12b_scalarDensityBound * max v 0 *
        (1 / ((n : ℝ)+1)^2)) := by fun_prop
    have ht : Tendsto (fun v : ℝ => tp12b_scalarDensityBound * max v 0 *
        (1 / ((n : ℝ)+1)^2)) (𝓝 0) (𝓝 0) := by
      simpa [ContinuousAt] using hc.continuousAt (x := (0 : ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun v => (tp12b_scalarCompletionDensity_bound n v).1)
      (fun v => (tp12b_scalarCompletionDensity_bound n v).2)
  · have he : tp12b_scalarCompletionDensity n =ᶠ[𝓝 v]
        (fun x => 4 * tp12b_radiusGaussianWeight
          (Real.log (Real.sqrt 2 * x / ((n : ℝ)+1))) / x) := by
      filter_upwards [lt_mem_nhds hv] with x hx
      exact tp12b_scalarCompletionDensity_formula n x hx
    have hn : (n : ℝ)+1 ≠ 0 := by positivity
    have hx : Real.sqrt 2 * v / ((n : ℝ)+1) ≠ 0 := by positivity
    have hc : ContinuousAt (fun x : ℝ => 4 * tp12b_radiusGaussianWeight
        (Real.log (Real.sqrt 2 * x / ((n : ℝ)+1))) / x) v := by
      unfold tp12b_radiusGaussianWeight
      have hv0 : v ≠ 0 := ne_of_gt hv
      have hpi : Real.sqrt Real.pi ≠ 0 := by positivity
      fun_prop (disch := assumption)
    exact hc.congr_of_eventuallyEq he

theorem tp12b_scalarDensityTotal_continuous :
    Continuous tp12b_scalarDensityTotal := by
  let f : ℕ → ℝ → ℝ := fun n v => tp12b_scalarCompletionDensity n v / (1 + max v 0)
  have hp (v : ℝ) : 0 < 1 + max v 0 := by
    linarith [le_max_right v 0]
  have hc (n : ℕ) : Continuous (f n) := by
    exact (tp12b_scalarCompletionDensity_continuous n).div
      (continuous_const.add (continuous_id.max continuous_const))
      (fun v => ne_of_gt (hp v))
  have hb (n : ℕ) (v : ℝ) : ‖f n v‖ ≤
      tp12b_scalarDensityBound * (1 / ((n : ℝ)+1)^2) := by
    dsimp [f]
    rw [abs_of_nonneg (div_nonneg (tp12b_scalarCompletionDensity_bound n v).1 (hp v).le)]
    apply (div_le_iff₀ (hp v)).2
    have h := (tp12b_scalarCompletionDensity_bound n v).2
    have hnon : 0 ≤ tp12b_scalarDensityBound * (1 / ((n : ℝ)+1)^2) := by
      unfold tp12b_scalarDensityBound
      positivity
    calc
      _ ≤ tp12b_scalarDensityBound * max v 0 * (1 / ((n : ℝ)+1)^2) := h
      _ = (tp12b_scalarDensityBound * (1 / ((n : ℝ)+1)^2)) * max v 0 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hnon
  have hs := tp12b_inverse_square_summable.mul_left tp12b_scalarDensityBound
  have ht : Continuous (fun v : ℝ => ∑' n, f n v) :=
    continuous_tsum hc hs hb
  have he : tp12b_scalarDensityTotal =
      fun v => (∑' n, f n v) * (1 + max v 0) := by
    funext v
    unfold tp12b_scalarDensityTotal
    rw [← tsum_mul_right]
    apply tsum_congr
    intro n
    dsimp [f]
    field_simp [ne_of_gt (hp v)]
  rw [he]
  exact ht.mul (continuous_const.add (continuous_id.max continuous_const))

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter

theorem tp12b_scalarCompletion_integrable (n : ℕ) :
    Integrable (tp12b_scalarCompletionDensity n) (volume.restrict (Ioi 0)) := by
  by_contra h
  have hz := integral_undef h
  rw [tp12b_scalarCompletionDensity_normalized] at hz
  norm_num at hz

theorem tp12b_scalarCompletionThermal_integrable (y : ℝ) (hy : 0 < y) (n : ℕ) :
    Integrable (fun v => tp12b_scalarCompletionDensity n v *
      Real.exp (-2 * Real.pi * y * v^2)) (volume.restrict (Ioi 0)) := by
  apply (tp12b_scalarCompletion_integrable n).mono'
  · exact ((tp12b_scalarCompletionDensity_continuous n).mul
      (by fun_prop)).aestronglyMeasurable
  · filter_upwards [] with v
    have hn := (tp12b_scalarCompletionDensity_bound n v).1
    rw [Real.norm_of_nonneg (mul_nonneg hn (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right hn (Real.exp_le_one_iff.mpr (by
      have hp : 0 ≤ 2 * Real.pi * y := by positivity
      nlinarith [mul_nonneg hp (sq_nonneg v)]))

theorem tp12b_scalarCompletion_integral_norm_summable (y : ℝ) (hy : 0 < y) :
    Summable (fun n : ℕ => ∫ v in Ioi (0 : ℝ),
      ‖tp12b_scalarCompletionDensity n v * Real.exp (-2 * Real.pi * y * v^2)‖) := by
  have he (n : ℕ) : (∫ v in Ioi (0 : ℝ),
      ‖tp12b_scalarCompletionDensity n v * Real.exp (-2 * Real.pi * y * v^2)‖) =
      ∫ v in Ioi (0 : ℝ), tp12b_scalarCompletionDensity n v *
        Real.exp (-2 * Real.pi * y * v^2) := by
    apply integral_congr_ae
    filter_upwards [] with v
    exact Real.norm_of_nonneg (mul_nonneg
      (tp12b_scalarCompletionDensity_bound n v).1 (Real.exp_pos _).le)
  simpa only [he] using (tp12b_scalarCompletion_spectral y hy).1

theorem tp12b_scalarDensityTotal_thermal_spectral (y : ℝ) (hy : 0 < y) :
    (∫ r : ℝ, tp12b_radiusGaussianWeight r *
      tp12b_zeroSpinThermalPartition (y/2) r) =
      ∫ v in Ioi (0 : ℝ), tp12b_scalarDensityTotal v *
        Real.exp (-2 * Real.pi * y * v^2) := by
  rw [(tp12b_scalarCompletion_spectral y hy).2]
  rw [integral_tsum_of_summable_integral_norm
    (tp12b_scalarCompletionThermal_integrable y hy)
    (tp12b_scalarCompletion_integral_norm_summable y hy)]
  apply integral_congr_ae
  filter_upwards [] with v
  unfold tp12b_scalarDensityTotal
  exact tsum_mul_right

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

/-- The radius inverse in the existing physical density, expressed at scale a. -/
def tp12b_radiusInverse (a u : ℝ) : ℝ :=
  Real.log (u / a + Real.sqrt (1 + (u / a)^2))

theorem tp12b_radiusInverse_sinh (a u : ℝ) (ha : 0 < a) (hu : 0 < u) :
    a * Real.sinh (tp12b_radiusInverse a u) = u := by
  let x := u / a
  let q := Real.sqrt (1 + x^2)
  have hx : 0 < x := div_pos hu ha
  have hq : 0 < q := Real.sqrt_pos.2 (by positivity)
  have hq2 : q^2 = 1 + x^2 := Real.sq_sqrt (by positivity)
  have hp : 0 < x + q := add_pos hx hq
  have hi : (x+q)⁻¹ = q-x := by
    field_simp [ne_of_gt hp] <;> nlinarith
  change a * Real.sinh (Real.log (x+q)) = u
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hp, hi]
  dsimp [x]
  field_simp [ne_of_gt ha] <;> ring

theorem tp12b_radiusInverse_pos (a u : ℝ) (ha : 0 < a) (hu : 0 < u) :
    0 < tp12b_radiusInverse a u := by
  apply Real.sinh_pos_iff.mp
  have h := tp12b_radiusInverse_sinh a u ha hu
  have hh : 0 < a * Real.sinh (tp12b_radiusInverse a u) := by rw [h]; exact hu
  by_contra! hneg
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ha.le hneg)) hh

theorem tp12b_radiusInverse_left (a t : ℝ) (ha : 0 < a) (ht : 0 < t) :
    tp12b_radiusInverse a (a * Real.sinh t) = t := by
  have hu := mul_pos ha (Real.sinh_pos_iff.mpr ht)
  apply Real.sinh_injective
  exact mul_left_cancel₀ (ne_of_gt ha) (tp12b_radiusInverse_sinh a _ ha hu)

theorem tp12b_radiusInverse_deriv (a u : ℝ) (ha : 0 < a) (hu : 0 < u) :
    HasDerivAt (tp12b_radiusInverse a) (1 / Real.sqrt (a^2+u^2)) u := by
  let x := u/a
  let q := Real.sqrt (1+x^2)
  have ha0 := ne_of_gt ha
  have hx : 0 < x := div_pos hu ha
  have hq : 0 < q := Real.sqrt_pos.2 (by positivity)
  have hp : 0 < x+q := add_pos hx hq
  have hs : Real.sqrt (a^2+u^2) = a*q := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (mul_nonneg ha.le hq.le)).2
    rw [mul_pow]
    change a^2+u^2 = a^2 * (Real.sqrt (1+(u/a)^2))^2
    rw [Real.sq_sqrt (by positivity : 0 ≤ 1+(u/a)^2)]
    field_simp [ha0] <;> ring
  have hd : HasDerivAt (fun v : ℝ => v/a) (1/a) u := by
    simpa only [id] using (hasDerivAt_id u).div_const a
  have hsq : HasDerivAt (fun v : ℝ => 1+(v/a)^2)
      (2*x*(1/a)) u := by
    convert (hd.pow 2).const_add 1 using 1 <;> simp [x] <;> ring
  have hroot := hsq.sqrt (by positivity : 1+(u/a)^2 ≠ 0)
  have hlog := (hd.add hroot).log (show x+q ≠ 0 from ne_of_gt hp)
  unfold tp12b_radiusInverse
  convert hlog using 1
  rw [hs]
  change 1/(a*q) = (1/a + (2*x*(1/a))/(2*q))/(x+q)
  field_simp [ha0, ne_of_gt hq, ne_of_gt hp] <;> ring

def tp12b_radiusPlus (a c u : ℝ) : ℝ := c + tp12b_radiusInverse a u
def tp12b_radiusMinus (a c u : ℝ) : ℝ := c - tp12b_radiusInverse a u

theorem tp12b_radiusPlus_image (a c : ℝ) (ha : 0 < a) :
    tp12b_radiusPlus a c '' Ioi 0 = Ioi c := by
  ext r
  constructor
  · rintro ⟨u, hu, rfl⟩
    change c < c + tp12b_radiusInverse a u
    linarith [tp12b_radiusInverse_pos a u ha hu]
  · intro hr
    have ht : 0 < r-c := sub_pos.mpr hr
    refine ⟨a*Real.sinh (r-c), mul_pos ha (Real.sinh_pos_iff.mpr ht), ?_⟩
    unfold tp12b_radiusPlus
    rw [tp12b_radiusInverse_left a (r-c) ha ht]
    ring

theorem tp12b_radiusMinus_image (a c : ℝ) (ha : 0 < a) :
    tp12b_radiusMinus a c '' Ioi 0 = Iio c := by
  ext r
  constructor
  · rintro ⟨u, hu, rfl⟩
    change c - tp12b_radiusInverse a u < c
    linarith [tp12b_radiusInverse_pos a u ha hu]
  · intro hr
    have ht : 0 < c-r := sub_pos.mpr hr
    refine ⟨a*Real.sinh (c-r), mul_pos ha (Real.sinh_pos_iff.mpr ht), ?_⟩
    unfold tp12b_radiusMinus
    rw [tp12b_radiusInverse_left a (c-r) ha ht]
    ring

theorem tp12b_radiusPlus_injOn (a c : ℝ) (ha : 0 < a) :
    InjOn (tp12b_radiusPlus a c) (Ioi 0) := by
  intro u hu v hv h
  have he : tp12b_radiusInverse a u = tp12b_radiusInverse a v := by
    unfold tp12b_radiusPlus at h
    linarith
  rw [← tp12b_radiusInverse_sinh a u ha hu, ← tp12b_radiusInverse_sinh a v ha hv, he]

theorem tp12b_radiusMinus_injOn (a c : ℝ) (ha : 0 < a) :
    InjOn (tp12b_radiusMinus a c) (Ioi 0) := by
  intro u hu v hv h
  have he : tp12b_radiusInverse a u = tp12b_radiusInverse a v := by
    unfold tp12b_radiusMinus at h
    linarith
  rw [← tp12b_radiusInverse_sinh a u ha hu, ← tp12b_radiusInverse_sinh a v ha hv, he]

theorem tp12b_radiusPlus_deriv (a c u : ℝ) (ha : 0 < a) (hu : 0 < u) :
    HasDerivAt (tp12b_radiusPlus a c) (1/Real.sqrt (a^2+u^2)) u :=
  (tp12b_radiusInverse_deriv a u ha hu).const_add c

theorem tp12b_radiusMinus_deriv (a c u : ℝ) (ha : 0 < a) (hu : 0 < u) :
    HasDerivAt (tp12b_radiusMinus a c) (-(1/Real.sqrt (a^2+u^2))) u := by
  change HasDerivAt (fun v => c - tp12b_radiusInverse a v) (-(1/Real.sqrt (a^2+u^2))) u
  exact (tp12b_radiusInverse_deriv a u ha hu).const_sub c

theorem tp12b_radius_branches_coordinate (a c u : ℝ) (ha : 0 < a) (hu : 0 < u) :
    a * |Real.sinh (tp12b_radiusPlus a c u-c)| = u ∧
    a * |Real.sinh (tp12b_radiusMinus a c u-c)| = u := by
  have h := tp12b_radiusInverse_sinh a u ha hu
  have hp := Real.sinh_pos_iff.mpr (tp12b_radiusInverse_pos a u ha hu)
  constructor
  · rw [show tp12b_radiusPlus a c u-c = tp12b_radiusInverse a u by unfold tp12b_radiusPlus; ring,
      abs_of_pos hp, h]
  · rw [show tp12b_radiusMinus a c u-c = -tp12b_radiusInverse a u by unfold tp12b_radiusMinus; ring,
      Real.sinh_neg, abs_neg, abs_of_pos hp, h]

/-- The two absolute-Jacobian substitutions, with the turning point a null set. -/
theorem tp12b_radius_twoBranch_change (a c : ℝ) (ha : 0 < a) (f : ℝ → ℝ)
    (hf : Integrable f volume) :
    (∫ r : ℝ, f r) =
      (∫ u in Ioi (0 : ℝ), (1/Real.sqrt (a^2+u^2)) * f (tp12b_radiusPlus a c u)) +
      (∫ u in Ioi (0 : ℝ), (1/Real.sqrt (a^2+u^2)) * f (tp12b_radiusMinus a c u)) := by
  have hplus := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Ioi (0 : ℝ)) (f := tp12b_radiusPlus a c)
    (f' := fun u => 1/Real.sqrt (a^2+u^2)) measurableSet_Ioi
    (fun u hu => (tp12b_radiusPlus_deriv a c u ha hu).hasDerivWithinAt)
    (tp12b_radiusPlus_injOn a c ha) f
  have hminus := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Ioi (0 : ℝ)) (f := tp12b_radiusMinus a c)
    (f' := fun u => -(1/Real.sqrt (a^2+u^2))) measurableSet_Ioi
    (fun u hu => (tp12b_radiusMinus_deriv a c u ha hu).hasDerivWithinAt)
    (tp12b_radiusMinus_injOn a c ha) f
  rw [tp12b_radiusPlus_image a c ha] at hplus
  rw [tp12b_radiusMinus_image a c ha] at hminus
  have hsplit := integral_add_compl (s := Ioi c) measurableSet_Ioi hf
  rw [compl_Ioi, integral_Iic_eq_integral_Iio] at hsplit
  have hp : (∫ r in Ioi c, f r) =
      ∫ u in Ioi (0 : ℝ), (1/Real.sqrt (a^2+u^2))*f (tp12b_radiusPlus a c u) := by
    rw [hplus]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    simp only [smul_eq_mul, abs_of_nonneg (by positivity : 0 ≤ 1/Real.sqrt (a^2+u^2))]
  have hm : (∫ r in Iio c, f r) =
      ∫ u in Ioi (0 : ℝ), (1/Real.sqrt (a^2+u^2))*f (tp12b_radiusMinus a c u) := by
    rw [hminus]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    simp only [smul_eq_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 1/Real.sqrt (a^2+u^2))]
  rw [← hsplit, hp, hm]

/-- Exact physical radius pushforward at nonzero spin. -/
theorem tp12b_physicalRadiusVector_change (m n : ℤ) (hm : m ≠ 0) (hn : n ≠ 0)
    (g : ℝ → ℝ)
    (hg : Integrable (fun r => tp12b_radiusGaussianWeight r *
      g (Real.sqrt (2*|((m*n : ℤ) : ℝ)|) *
        |Real.sinh (r-tp12b_physicalRadiusCenter m n)|)) volume) :
    (∫ r : ℝ, tp12b_radiusGaussianWeight r *
      g (Real.sqrt (2*|((m*n : ℤ) : ℝ)|) *
        |Real.sinh (r-tp12b_physicalRadiusCenter m n)|)) =
    ∫ u in Ioi (0 : ℝ), tp12b_physicalRadiusVectorDensity m n u * g u := by
  let a := Real.sqrt (2*|((m*n : ℤ) : ℝ)|)
  let c := tp12b_physicalRadiusCenter m n
  have hJz : m*n ≠ 0 := mul_ne_zero hm hn
  have hJ : ((m*n : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hJz
  have ha : 0 < a := Real.sqrt_pos.2 (mul_pos (by norm_num) (abs_pos.mpr hJ))
  have ha2 : a^2 = 2*|((m*n : ℤ) : ℝ)| := Real.sq_sqrt (by positivity)
  let f := fun r : ℝ => tp12b_radiusGaussianWeight r * g (a * |Real.sinh (r-c)|)
  have hf : Integrable f volume := hg
  have h := tp12b_radius_twoBranch_change a c ha f hf
  let P := fun u : ℝ => (1/Real.sqrt (a^2+u^2)) * f (tp12b_radiusPlus a c u)
  let M := fun u : ℝ => (1/Real.sqrt (a^2+u^2)) * f (tp12b_radiusMinus a c u)
  have hiP : Integrable P (volume.restrict (Ioi 0)) := by
    have h := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      (s := Ioi (0 : ℝ)) (f := tp12b_radiusPlus a c)
      (f' := fun u => 1/Real.sqrt (a^2+u^2)) measurableSet_Ioi
      (fun u hu => (tp12b_radiusPlus_deriv a c u ha hu).hasDerivWithinAt)
      (tp12b_radiusPlus_injOn a c ha) f
    rw [tp12b_radiusPlus_image a c ha] at h
    apply (h.mp hf.integrableOn).congr
    filter_upwards [] with u
    simp [P, smul_eq_mul, abs_of_nonneg (by positivity : 0 ≤ 1/Real.sqrt (a^2+u^2))]
  have hiM : Integrable M (volume.restrict (Ioi 0)) := by
    have h := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      (s := Ioi (0 : ℝ)) (f := tp12b_radiusMinus a c)
      (f' := fun u => -(1/Real.sqrt (a^2+u^2))) measurableSet_Ioi
      (fun u hu => (tp12b_radiusMinus_deriv a c u ha hu).hasDerivWithinAt)
      (tp12b_radiusMinus_injOn a c ha) f
    rw [tp12b_radiusMinus_image a c ha] at h
    apply (h.mp hf.integrableOn).congr
    filter_upwards [] with u
    simp [M, smul_eq_mul, abs_of_nonneg (by positivity : 0 ≤ 1/Real.sqrt (a^2+u^2))]
  change (∫ r, f r) = _
  rw [h, ← integral_add hiP hiM]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hb := tp12b_radius_branches_coordinate a c u ha hu
  change P u + M u = _
  dsimp [P, M, f]
  rw [hb.1, hb.2, ha2]
  unfold tp12b_physicalRadiusVectorDensity tp12b_radiusBranchDensity
  change (1 / Real.sqrt (2*|((m*n : ℤ) : ℝ)|+u^2)) *
      (tp12b_radiusGaussianWeight (tp12b_radiusPlus a c u) * g u) +
      (1 / Real.sqrt (2*|((m*n : ℤ) : ℝ)|+u^2)) *
      (tp12b_radiusGaussianWeight (tp12b_radiusMinus a c u) * g u) = _
  unfold tp12b_radiusPlus tp12b_radiusMinus tp12b_radiusInverse
    tp12b_physicalRadiusDisplacement
  dsimp [a, c]
  ring

theorem tp12b_physicalRadiusVector_normalized (m n : ℤ) (hm : m ≠ 0) (hn : n ≠ 0) :
    (∫ u in Ioi (0 : ℝ), tp12b_physicalRadiusVectorDensity m n u) = 1 := by
  have h := tp12b_physicalRadiusVector_change m n hm hn (fun _ => 1)
    (by simpa only [mul_one] using tp12b_radiusGaussianWeight_integrable)
  simpa only [mul_one, tp12b_radiusGaussianWeight_normalized] using h.symm

theorem tp12b_physicalRadiusVector_integrable (m n : ℤ) (hm : m ≠ 0) (hn : n ≠ 0) :
    Integrable (tp12b_physicalRadiusVectorDensity m n) (volume.restrict (Ioi 0)) := by
  by_contra h
  have hz := integral_undef h
  rw [tp12b_physicalRadiusVector_normalized m n hm hn] at hz
  norm_num at hz

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

/-- Physical energy of the momentum-winding vector in logarithmic radius. -/
def tp12b_latticeVectorEnergy (m n : ℤ) (r : ℝ) : ℝ :=
  ((m : ℝ)^2 * Real.exp (2*r) + (n : ℝ)^2 * Real.exp (-2*r))/2

theorem tp12b_latticeVectorEnergy_coordinate (m n : ℤ) (hm : m ≠ 0) (hn : n ≠ 0)
    (r : ℝ) :
    tp12b_latticeVectorEnergy m n r =
      |((m*n : ℤ) : ℝ)| +
        (Real.sqrt (2*|((m*n : ℤ) : ℝ)|) *
          |Real.sinh (r-tp12b_physicalRadiusCenter m n)|)^2 := by
  let c := tp12b_physicalRadiusCenter m n
  let t := r-c
  let A := |(m : ℝ)|
  let B := |(n : ℝ)|
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hA : 0 < A := abs_pos.mpr hm0
  have hB : 0 < B := abs_pos.mpr hn0
  have hJ : |((m*n : ℤ) : ℝ)| = A*B := by
    push_cast
    exact abs_mul _ _
  have hc : Real.exp (2*c) = B/A := by
    dsimp [c, tp12b_physicalRadiusCenter]
    rw [show (2 * (Real.log (|(n : ℝ)/(m : ℝ)|)/2)) =
        Real.log (|(n : ℝ)/(m : ℝ)|) by ring, abs_div]
    exact Real.exp_log (div_pos hB hA)
  have hc' : Real.exp (- (2*c)) = A/B := by
    rw [Real.exp_neg, hc]
    field_simp [ne_of_gt hA, ne_of_gt hB]
  have h1 : Real.exp (2*r) = (B/A) * (Real.exp t)^2 := by
    rw [show 2*r = 2*c + (t+t) by dsimp [t]; ring,
      Real.exp_add, hc, Real.exp_add]
    ring
  have h2 : Real.exp (-2*r) = (A/B) * (Real.exp (-t))^2 := by
    rw [show -2*r = -(2*c) + (-t + -t) by dsimp [t]; ring,
      Real.exp_add, hc', Real.exp_add]
    ring
  have hAB : (m : ℝ)^2 = A^2 := by simp [A, sq_abs]
  have hBA : (n : ℝ)^2 = B^2 := by simp [B, sq_abs]
  have hprod : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  unfold tp12b_latticeVectorEnergy
  rw [h1,h2,hJ,mul_pow,Real.sq_sqrt (by positivity),sq_abs (Real.sinh (r-tp12b_physicalRadiusCenter m n)),hAB,hBA]
  change (A^2*(B/A*(Real.exp t)^2) + B^2*(A/B*(Real.exp (-t))^2))/2 =
    A*B + 2*(A*B)*(Real.sinh t)^2
  rw [Real.sinh_eq]
  calc
    _ = A*B*((Real.exp t)^2+(Real.exp (-t))^2)/2 := by
      field_simp [ne_of_gt hA, ne_of_gt hB] <;> ring
    _ = _ := by
      nlinarith only [congrArg (fun x : ℝ => A*B*x) hprod]

theorem tp12b_radiusVectorThermal_integrable (m n : ℤ) (y : ℝ) (hy : 0 < y) :
    Integrable (fun r => tp12b_radiusGaussianWeight r *
      Real.exp (-2*Real.pi*y*tp12b_latticeVectorEnergy m n r)) volume := by
  apply tp12b_radiusGaussianWeight_integrable.mono'
  · apply Continuous.aestronglyMeasurable
    unfold tp12b_radiusGaussianWeight tp12b_latticeVectorEnergy
    fun_prop
  · filter_upwards [] with r
    have hw := (tp12b_radiusGaussianWeight_pos r).le
    rw [Real.norm_of_nonneg (mul_nonneg hw (Real.exp_pos _).le)]
    apply mul_le_of_le_one_right hw
    apply Real.exp_le_one_iff.mpr
    have hE : 0 ≤ tp12b_latticeVectorEnergy m n r := by
      unfold tp12b_latticeVectorEnergy
      positivity
    have hy' : 0 ≤ 2*Real.pi*y := by positivity
    nlinarith only [mul_nonneg hy' hE]

theorem tp12b_physicalRadiusVector_thermal (m n : ℤ) (hm : m ≠ 0) (hn : n ≠ 0)
    (y : ℝ) (hy : 0 < y) :
    (∫ r : ℝ, tp12b_radiusGaussianWeight r *
      Real.exp (-2*Real.pi*y*tp12b_latticeVectorEnergy m n r)) =
    ∫ u in Ioi (0 : ℝ), tp12b_physicalRadiusVectorDensity m n u *
      Real.exp (-2*Real.pi*y*(|((m*n : ℤ) : ℝ)|+u^2)) := by
  let g := fun u : ℝ => Real.exp (-2*Real.pi*y*(|((m*n : ℤ) : ℝ)|+u^2))
  have h := tp12b_physicalRadiusVector_change m n hm hn g (by
    simpa only [g, ← tp12b_latticeVectorEnergy_coordinate m n hm hn] using
      tp12b_radiusVectorThermal_integrable m n y hy)
  simpa only [g, ← tp12b_latticeVectorEnergy_coordinate m n hm hn] using h

theorem tp12b_physicalVectorDensity_continuous (m n : ℤ) (hm : m ≠ 0) (hn : n ≠ 0) :
    Continuous (tp12b_physicalRadiusVectorDensity m n) := by
  have hJz : m*n ≠ 0 := mul_ne_zero hm hn
  have hJ : ((m*n : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hJz
  have ha : 0 < Real.sqrt (2*|((m*n : ℤ) : ℝ)|) :=
    Real.sqrt_pos.2 (mul_pos (by norm_num) (abs_pos.mpr hJ))
  have hs (u : ℝ) : 0 < Real.sqrt (1+(u/Real.sqrt (2*|((m*n : ℤ) : ℝ)|))^2) :=
    Real.sqrt_pos.2 (by positivity)
  have hlog (u : ℝ) : u/Real.sqrt (2*|((m*n : ℤ) : ℝ)|) +
      Real.sqrt (1+(u/Real.sqrt (2*|((m*n : ℤ) : ℝ)|))^2) ≠ 0 := by
    intro h
    have hsq := Real.sq_sqrt (show 0 ≤ 1+(u/Real.sqrt (2*|((m*n : ℤ) : ℝ)|))^2 by positivity)
    nlinarith only [hsq, congrArg (fun x : ℝ => x * (Real.sqrt
      (1+(u/Real.sqrt (2*|((m*n : ℤ) : ℝ)|))^2) -
      u/Real.sqrt (2*|((m*n : ℤ) : ℝ)|))) h]
  have hden (u : ℝ) : Real.sqrt (2*|((m*n : ℤ) : ℝ)|+u^2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg
      (mul_pos (by norm_num) (abs_pos.mpr hJ)) (sq_nonneg u)))
  have hx : Continuous (fun u : ℝ => u / Real.sqrt (2*|((m*n : ℤ) : ℝ)|)) :=
    continuous_id.div_const _
  have hroot : Continuous (fun u : ℝ =>
      Real.sqrt (1+(u/Real.sqrt (2*|((m*n : ℤ) : ℝ)|))^2)) :=
    (continuous_const.add (hx.pow 2)).sqrt
  have hd : Continuous (tp12b_physicalRadiusDisplacement (m*n)) :=
    (hx.add hroot).log hlog
  have hw : Continuous tp12b_radiusGaussianWeight := by
    unfold tp12b_radiusGaussianWeight
    exact (Real.continuous_exp.comp (continuous_id.pow 2).neg).div_const _
  have hp := hw.comp (continuous_const.add hd :
    Continuous (fun u => tp12b_physicalRadiusCenter m n +
      tp12b_physicalRadiusDisplacement (m*n) u))
  have hm' := hw.comp (continuous_const.sub hd :
    Continuous (fun u => tp12b_physicalRadiusCenter m n -
      tp12b_physicalRadiusDisplacement (m*n) u))
  have he : Continuous (fun u : ℝ => Real.sqrt (2*|((m*n : ℤ) : ℝ)|+u^2)) :=
    (continuous_const.add (continuous_id.pow 2)).sqrt
  exact (hp.add hm').div he hden

theorem tp12b_physicalVectorThermal_integrable (m n : ℤ) (hm : m ≠ 0) (hn : n ≠ 0)
    (y : ℝ) (hy : 0 < y) (J : ℤ) :
    Integrable (fun u => tp12b_physicalRadiusVectorDensity m n u *
      Real.exp (-2*Real.pi*y*(|(J : ℝ)|+u^2))) (volume.restrict (Ioi 0)) := by
  apply (tp12b_physicalRadiusVector_integrable m n hm hn).mono'
  · exact ((tp12b_physicalVectorDensity_continuous m n hm hn).mul (by fun_prop)).aestronglyMeasurable
  · filter_upwards [] with u
    have hw := (tp12b_physicalRadiusVectorDensity_pos m n u hm hn).le
    rw [Real.norm_of_nonneg (mul_nonneg hw (Real.exp_pos _).le)]
    apply mul_le_of_le_one_right hw
    apply Real.exp_le_one_iff.mpr
    have h1 : 0 ≤ 2*Real.pi*y := by positivity
    have h2 : 0 ≤ |(J : ℝ)|+u^2 := by positivity
    nlinarith only [mul_nonneg h1 h2]

def tp12b_nonzeroSpinThermalPartition (J : ℤ) (y r : ℝ) : ℝ :=
  ∑ p ∈ tp12b_completeSpinSector J, Real.exp (-2*Real.pi*y*
    tp12b_latticeVectorEnergy p.1 p.2 r)

theorem tp12b_nonzeroSpin_thermal_spectral (J : ℤ) (hJ : J ≠ 0) (y : ℝ) (hy : 0 < y) :
    (∫ r : ℝ, tp12b_radiusGaussianWeight r * tp12b_nonzeroSpinThermalPartition J y r) =
    ∫ u in Ioi (0 : ℝ), tp12b_completeSpinDensity J u *
      Real.exp (-2*Real.pi*y*(|(J : ℝ)|+u^2)) := by
  classical
  let S := tp12b_completeSpinSector J
  have hadm := tp12b_completeSpinSector_admissible J hJ
  have hL : (fun r => tp12b_radiusGaussianWeight r *
      tp12b_nonzeroSpinThermalPartition J y r) =
      fun r => ∑ p ∈ S, tp12b_radiusGaussianWeight r *
        Real.exp (-2*Real.pi*y*tp12b_latticeVectorEnergy p.1 p.2 r) := by
    funext r
    simp only [tp12b_nonzeroSpinThermalPartition, S, Finset.mul_sum]
  have hR : (fun u => tp12b_completeSpinDensity J u *
      Real.exp (-2*Real.pi*y*(|(J : ℝ)|+u^2))) =
      fun u => ∑ p ∈ S, tp12b_physicalRadiusVectorDensity p.1 p.2 u *
        Real.exp (-2*Real.pi*y*(|(J : ℝ)|+u^2)) := by
    funext u
    simp only [tp12b_completeSpinDensity, tp12b_finiteRadiusDensity, S, Finset.sum_mul]
  rw [hL, hR, integral_finset_sum S (fun p _ => tp12b_radiusVectorThermal_integrable p.1 p.2 y hy),
    integral_finset_sum S (fun p hp =>
      tp12b_physicalVectorThermal_integrable p.1 p.2 (hadm p hp).1 (hadm p hp).2 y hy J)]
  apply Finset.sum_congr rfl
  intro p hp
  have he := tp12b_physicalRadiusVector_thermal p.1 p.2 (hadm p hp).1 (hadm p hp).2 y hy
  rw [(tp12b_completeSpinSector_exact J hJ p).mp hp] at he
  exact he

theorem tp12b_nonzeroSpin_density_normalized (J : ℤ) (hJ : J ≠ 0) :
    (∫ u in Ioi (0 : ℝ), tp12b_completeSpinDensity J u) =
      (tp12b_completeSpinSector J).card := by
  classical
  unfold tp12b_completeSpinDensity tp12b_finiteRadiusDensity
  rw [integral_finset_sum _ (fun p hp => tp12b_physicalRadiusVector_integrable p.1 p.2
    (tp12b_completeSpinSector_admissible J hJ p hp).1
    (tp12b_completeSpinSector_admissible J hJ p hp).2)]
  calc
    _ = ∑ _p ∈ tp12b_completeSpinSector J, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro p hp
      exact tp12b_physicalRadiusVector_normalized p.1 p.2
        (tp12b_completeSpinSector_admissible J hJ p hp).1
        (tp12b_completeSpinSector_admissible J hJ p hp).2
    _ = _ := by simp

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

-- Step 5.1
def tp12b_allSpinNonzeroVectorPartition (J : ℤ) (y r : ℝ) : ℝ :=
  if J = 0 then tp12b_zeroSpinThermalPartition (y / 2) r else tp12b_nonzeroSpinThermalPartition J y r
theorem tp12b_allSpinLattice_thermal (J : ℤ) (y : ℝ) (hy : 0 < y) :
    (∫ r : ℝ, tp12b_radiusGaussianWeight r * tp12b_allSpinNonzeroVectorPartition J y r) =
    ∫ u in Ioi (0 : ℝ), tp12b_fullLatticeContinuousDensity J u * Real.exp (-2 * Real.pi * y * (|(J : ℝ)| + u^2)) := by
  by_cases hJ : J = 0
  · subst J
    simpa [tp12b_allSpinNonzeroVectorPartition, tp12b_fullLatticeContinuousDensity] using tp12b_scalarDensityTotal_thermal_spectral y hy
  · simpa [tp12b_allSpinNonzeroVectorPartition, tp12b_fullLatticeContinuousDensity, hJ] using tp12b_nonzeroSpin_thermal_spectral J hJ y hy
def tp12b_fillerContinuousDensity (J : ℤ) (u : ℝ) : ℝ :=
  tp12b_fullLatticeContinuousDensity J u + (if J = 0 then 2 * Real.sqrt 2 else 0)
theorem tp12b_fillerContinuousDensity_no_atom (J : ℤ) (u : ℝ) :
    (∫ v in ({u} : Set ℝ), tp12b_fillerContinuousDensity J v) = 0 := by simp
theorem tp12b_constantFiller_thermal (y : ℝ) (hy : 0 < y) :
    Real.sqrt y * (2 * Real.sqrt 2 * (∫ u in Ioi (0 : ℝ), Real.exp (-2 * Real.pi * y * u^2))) = 1 := by
  have h := tp11_emb02_scalar_constant_gaussian y hy
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
  convert h using 1 <;> ring
theorem tp12b_filler_zeroVector_thermal (y : ℝ) :
    (∫ r : ℝ, tp12b_radiusGaussianWeight r * Real.exp (-2 * Real.pi * y * tp12b_latticeVectorEnergy 0 0 r)) = 1 := by
  simpa [tp12b_latticeVectorEnergy] using tp12b_radiusGaussianWeight_normalized

def tp12b_completionEnergy (J : ℤ) (v : ℝ) : ℝ := |(J : ℝ)| + v^2
theorem tp12b_completionEnergy_above_threshold (J : ℤ) (v : ℝ) (hv : 0 < v) : |(J : ℝ)| < tp12b_completionEnergy J v := by
  unfold tp12b_completionEnergy
  nlinarith

def tp12b_thermalKernel (J : ℤ) (y v : ℝ) : ℝ := Real.exp (-2 * Real.pi * y * tp12b_completionEnergy J v)
theorem tp12b_thermalKernel_pos (J : ℤ) (y v : ℝ) : 0 < tp12b_thermalKernel J y v := by
  exact Real.exp_pos _

theorem tp12b_thermalKernel_le_one (J : ℤ) (y v : ℝ) (hy : 0 ≤ y) : tp12b_thermalKernel J y v ≤ 1 := by
  unfold tp12b_thermalKernel tp12b_completionEnergy
  apply Real.exp_le_one_iff.mpr
  have h₁ : 0 ≤ 2 * Real.pi * y := by positivity
  have h₂ : 0 ≤ |(J : ℝ)| + v^2 := by positivity
  nlinarith only [mul_nonneg h₁ h₂]

def tp12b_fillerContinuousThermal (J : ℤ) (y : ℝ) : ℝ :=
  ∫ v in Ioi (0 : ℝ), tp12b_fillerContinuousDensity J v * tp12b_thermalKernel J y v
def tp12b_completeFillerThermal (J : ℤ) (y : ℝ) : ℝ :=
  (if J = 0 then 1 else 0) + tp12b_fillerContinuousThermal J y
theorem tp12b_fillerThermal_nonzero (J : ℤ) (hJ : J ≠ 0) (y : ℝ) (hy : 0 < y) :
    tp12b_completeFillerThermal J y = ∫ r : ℝ, tp12b_radiusGaussianWeight r * tp12b_allSpinNonzeroVectorPartition J y r := by
  rw [tp12b_allSpinLattice_thermal J y hy]
  simp [tp12b_completeFillerThermal, tp12b_fillerContinuousThermal, tp12b_fillerContinuousDensity, tp12b_thermalKernel, tp12b_completionEnergy, hJ]

theorem tp12b_fillerThermal_scalar (y : ℝ) (hy : 0 < y)
    (hl : Integrable (fun v => tp12b_fullLatticeContinuousDensity 0 v * tp12b_thermalKernel 0 y v) (volume.restrict (Ioi (0 : ℝ))))
    (hc : Integrable (fun v => tp12b_thermalKernel 0 y v) (volume.restrict (Ioi (0 : ℝ)))) :
    Real.sqrt y * tp12b_completeFillerThermal 0 y = Real.sqrt y * (1 + ∫ r : ℝ, tp12b_radiusGaussianWeight r * tp12b_allSpinNonzeroVectorPartition 0 y r) + 1 := by
  have he : (fun v => tp12b_fillerContinuousDensity 0 v * tp12b_thermalKernel 0 y v) = fun v => tp12b_fullLatticeContinuousDensity 0 v * tp12b_thermalKernel 0 y v + (2 * Real.sqrt 2) * tp12b_thermalKernel 0 y v := by
    funext v
    simp only [tp12b_fillerContinuousDensity, if_pos rfl, if_true]
    ring
  have hk : Real.sqrt y * ((2 * Real.sqrt 2) * (∫ v in Ioi (0 : ℝ), tp12b_thermalKernel 0 y v)) = 1 := by
    simpa [tp12b_thermalKernel, tp12b_completionEnergy] using tp12b_constantFiller_thermal y hy
  have hlat : (∫ v in Ioi (0 : ℝ), tp12b_fullLatticeContinuousDensity 0 v * tp12b_thermalKernel 0 y v) = ∫ r : ℝ, tp12b_radiusGaussianWeight r * tp12b_allSpinNonzeroVectorPartition 0 y r := by
    exact (tp12b_allSpinLattice_thermal 0 y hy).symm
  unfold tp12b_completeFillerThermal tp12b_fillerContinuousThermal
  simp only [if_pos rfl, if_true]
  rw [he, integral_add hl (hc.const_mul _), integral_const_mul, hlat]
  calc
    _ = Real.sqrt y * (1 + ∫ r : ℝ, tp12b_radiusGaussianWeight r * tp12b_allSpinNonzeroVectorPartition 0 y r) + Real.sqrt y * ((2 * Real.sqrt 2) * (∫ v in Ioi (0 : ℝ), tp12b_thermalKernel 0 y v)) := by ring
    _ = _ := by rw [hk]

-- Step 5.2
structure TP12BPhysicalPrimary where
  h : ℝ
  hbar : ℝ
  J : ℤ
  multiplicity : ℕ
  h_pos : 0 < h
  hbar_pos : 0 < hbar
  spin_exact : h - hbar = (J : ℝ)
  multiplicity_pos : 0 < multiplicity
structure TP12BDiscreteAtom where
  J : ℤ
  energy : ℝ
  coefficient : ℤ
def tp12b_physicalSeedAtom (a : ℝ) (p : TP12BPhysicalPrimary) : TP12BDiscreteAtom := ⟨p.J, p.h + p.hbar - a, (p.multiplicity : ℤ)⟩
def tp12b_signedVacuumAtoms (a : ℝ) : List TP12BDiscreteAtom := [⟨0,-a,1⟩,⟨1,1-a,-1⟩,⟨-1,1-a,-1⟩,⟨0,2-a,1⟩]
def tp12b_prescribedDiscreteAtoms (a : ℝ) (seed : List TP12BPhysicalPrimary) := tp12b_signedVacuumAtoms a ++ seed.map (tp12b_physicalSeedAtom a)
def tp12b_discreteAtomThermal (J : ℤ) (y : ℝ) (p : TP12BDiscreteAtom) : ℝ := if p.J = J then (p.coefficient : ℝ) * Real.exp (-2 * Real.pi * y * p.energy) else 0
def tp12b_discreteThermal (J : ℤ) (y : ℝ) (atoms : List TP12BDiscreteAtom) : ℝ := (atoms.map (tp12b_discreteAtomThermal J y)).sum
theorem tp12b_discreteThermal_append (J : ℤ) (y : ℝ) (A B : List TP12BDiscreteAtom) : tp12b_discreteThermal J y (A ++ B) = tp12b_discreteThermal J y A + tp12b_discreteThermal J y B := by simp [tp12b_discreteThermal]
theorem tp12b_signedVacuum_scalar (a y : ℝ) : tp12b_discreteThermal 0 y (tp12b_signedVacuumAtoms a) = Real.exp (-2 * Real.pi * y * (-a)) + Real.exp (-2 * Real.pi * y * (2-a)) := by
  simp [tp12b_discreteThermal, tp12b_discreteAtomThermal, tp12b_signedVacuumAtoms]

theorem tp12b_signedVacuum_spin_one (a y : ℝ) : tp12b_discreteThermal 1 y (tp12b_signedVacuumAtoms a) = -Real.exp (-2 * Real.pi * y * (1-a)) := by
  simp [tp12b_discreteThermal, tp12b_discreteAtomThermal, tp12b_signedVacuumAtoms]

theorem tp12b_signedVacuum_spin_neg_one (a y : ℝ) : tp12b_discreteThermal (-1) y (tp12b_signedVacuumAtoms a) = -Real.exp (-2 * Real.pi * y * (1-a)) := by
  simp [tp12b_discreteThermal, tp12b_discreteAtomThermal, tp12b_signedVacuumAtoms]

theorem tp12b_signedVacuum_other_spin (a y : ℝ) (J : ℤ) (h0 : J ≠ 0) (hp : J ≠ 1) (hm : J ≠ -1) : tp12b_discreteThermal J y (tp12b_signedVacuumAtoms a) = 0 := by
  simp [tp12b_discreteThermal, tp12b_discreteAtomThermal, tp12b_signedVacuumAtoms, Ne.symm h0, Ne.symm hp, Ne.symm hm]

theorem tp12b_prescribedDiscrete_thermal (a y : ℝ) (J : ℤ) (seed : List TP12BPhysicalPrimary) : tp12b_discreteThermal J y (tp12b_prescribedDiscreteAtoms a seed) = tp12b_discreteThermal J y (tp12b_signedVacuumAtoms a) + tp12b_discreteThermal J y (seed.map (tp12b_physicalSeedAtom a)) := by
  exact tp12b_discreteThermal_append J y _ _

theorem tp12b_physicalSeedAtom_thermal (a y : ℝ) (J : ℤ) (p : TP12BPhysicalPrimary) : tp12b_discreteAtomThermal J y (tp12b_physicalSeedAtom a p) = if p.J = J then (p.multiplicity : ℝ) * Real.exp (-2 * Real.pi * y * (p.h + p.hbar - a)) else 0 := by
  simp [tp12b_discreteAtomThermal, tp12b_physicalSeedAtom]

def tp12b_thresholdAtom (K : ℕ) : TP12BDiscreteAtom := ⟨0,0,(K : ℤ)⟩
def tp12b_thresholdMultiplicity (K : ℕ) (J : ℤ) : ℕ := if J = 0 then K else 0
def tp12b_backgroundDiscreteAtoms (K : ℕ) (atoms : List TP12BDiscreteAtom) := atoms ++ [tp12b_thresholdAtom K]
theorem tp12b_thresholdMultiplicity_exact (K : ℕ) : tp12b_thresholdMultiplicity K 0 = K ∧ (∀ J : ℤ, J ≠ 0 → tp12b_thresholdMultiplicity K J = 0) := by
  constructor
  · simp [tp12b_thresholdMultiplicity]
  · intro J hJ; simp [tp12b_thresholdMultiplicity,hJ]
theorem tp12b_thresholdAtom_thermal (K : ℕ) (J : ℤ) (y : ℝ) : tp12b_discreteAtomThermal J y (tp12b_thresholdAtom K) = (K : ℝ) * (if J = 0 then 1 else 0) := by
  by_cases hJ : J = 0
  · subst J; simp [tp12b_discreteAtomThermal,tp12b_thresholdAtom]
  · simp [tp12b_discreteAtomThermal,tp12b_thresholdAtom,hJ,Ne.symm hJ]
theorem tp12b_backgroundDiscrete_thermal (K : ℕ) (atoms : List TP12BDiscreteAtom) (J : ℤ) (y : ℝ) : tp12b_discreteThermal J y (tp12b_backgroundDiscreteAtoms K atoms) = tp12b_discreteThermal J y atoms + (K : ℝ) * (if J = 0 then 1 else 0) := by
  rw [tp12b_backgroundDiscreteAtoms,tp12b_discreteThermal_append]
  simpa [tp12b_discreteThermal] using congrArg (fun x : ℝ => tp12b_discreteThermal J y atoms + x) (tp12b_thresholdAtom_thermal K J y)
-- Step 5.3
def tp12b_balanceRayDensity := tp12b_directBalancingDensity
theorem tp12b_balanceRay_nonneg (u : ℝ) : 0 ≤ tp12b_balanceRayDensity u := tp12b_directBalancingDensity_nonneg u

theorem tp12b_balanceRay_outside (u : ℝ) (h : u ∉ Icc (1 : ℝ) 2) : tp12b_balanceRayDensity u = 0 := by
  simp [tp12b_balanceRayDensity, tp12b_directBalancingDensity, h]

theorem tp12b_balanceRay_threshold : tp12b_balanceRayDensity 0 = 0 := by
  apply tp12b_balanceRay_outside
  norm_num

theorem tp12b_balanceRay_indicator : tp12b_balanceRayDensity = (Icc (1 : ℝ) 2).indicator tp12b_balancingDensity := by
  classical
  funext u
  by_cases h : u ∈ Icc (1 : ℝ) 2 <;> simp [tp12b_balanceRayDensity,tp12b_directBalancingDensity,h]
theorem tp12b_balanceRay_integrable : Integrable tp12b_balanceRayDensity volume := by
  rw [tp12b_balanceRay_indicator]
  apply IntegrableOn.integrable_indicator
  · exact Continuous.integrableOn_Icc (by unfold tp12b_balancingDensity; fun_prop)
  · exact measurableSet_Icc
theorem tp12b_balanceRay_normalized : (∫ u : ℝ, tp12b_balanceRayDensity u) = 1 := by
  rw [tp12b_balanceRay_indicator, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  exact tp12b_balancingDensity_integral
def tp12b_balanceEnergyDensity (J : ℤ) (z : ℝ) : ℝ := if |(J : ℝ)| < z then tp12b_balanceRayDensity (Real.sqrt (z - |(J : ℝ)|)) / (2 * Real.sqrt (z - |(J : ℝ)|)) else 0

theorem tp12b_balanceEnergy_nonneg (J : ℤ) (z : ℝ) : 0 ≤ tp12b_balanceEnergyDensity J z := by
  unfold tp12b_balanceEnergyDensity
  split_ifs
  · exact div_nonneg (tp12b_balanceRay_nonneg _) (by positivity)
  · exact le_rfl

theorem tp12b_balanceEnergy_below_threshold (J : ℤ) (z : ℝ) (hz : z ≤ |(J : ℝ)|) : tp12b_balanceEnergyDensity J z = 0 := by
  simp [tp12b_balanceEnergyDensity, not_lt_of_ge hz]

theorem tp12b_balanceEnergy_jacobian (J : ℤ) (u : ℝ) (hu : 0 < u) : (2 * u) * tp12b_balanceEnergyDensity J (|(J : ℝ)| + u^2) = tp12b_balanceRayDensity u := by
  have hz : |(J : ℝ)| < |(J : ℝ)| + u^2 := by nlinarith
  unfold tp12b_balanceEnergyDensity
  rw [if_pos hz, show |(J : ℝ)| + u^2 - |(J : ℝ)| = u^2 by ring, Real.sqrt_sq_eq_abs, abs_of_pos hu]
  field_simp [ne_of_gt hu]

theorem tp12b_balanceEnergy_no_atom (J : ℤ) (z : ℝ) : (∫ x in ({z} : Set ℝ), tp12b_balanceEnergyDensity J x) = 0 := by simp

theorem tp12b_balanceEnergy_compact_support (J : ℤ) (z : ℝ) (hz : z ∉ Icc (|(J : ℝ)| + 1) (|(J : ℝ)| + 4)) : tp12b_balanceEnergyDensity J z = 0 := by
  by_cases h : |(J : ℝ)| < z
  · unfold tp12b_balanceEnergyDensity
    rw [if_pos h]
    have hout : Real.sqrt (z - |(J : ℝ)|) ∉ Icc (1 : ℝ) 2 := by
      intro hm
      have hs := Real.sq_sqrt (sub_nonneg.mpr (le_of_lt h))
      have hs0 := Real.sqrt_nonneg (z - |(J : ℝ)|)
      have hlo : 1 ≤ (Real.sqrt (z - |(J : ℝ)|))^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hm.1) (add_nonneg hs0 (by norm_num : (0 : ℝ) ≤ 1))]
      have hhi : (Real.sqrt (z - |(J : ℝ)|))^2 ≤ 4 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hm.2) (add_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs0)]
      apply hz
      constructor <;> linarith
    rw [tp12b_balanceRay_outside _ hout, zero_div]
  · exact tp12b_balanceEnergy_below_threshold J z (le_of_not_gt h)

def tp12b_signedSpinMass (J : ℤ) (atoms : List TP12BDiscreteAtom) : ℝ := (atoms.map (fun p => if p.J = J then (p.coefficient : ℝ) else 0)).sum
theorem tp12b_signedSpinMass_thermal_zero (J : ℤ) (atoms : List TP12BDiscreteAtom) : tp12b_discreteThermal J 0 atoms = tp12b_signedSpinMass J atoms := by
  unfold tp12b_discreteThermal tp12b_signedSpinMass
  induction atoms with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih]
    by_cases h : p.J = J <;> simp [tp12b_discreteAtomThermal,h]
def tp12b_signedBalanceRay (J : ℤ) (atoms : List TP12BDiscreteAtom) (u : ℝ) : ℝ := -(tp12b_signedSpinMass J atoms) * tp12b_balanceRayDensity u
theorem tp12b_signedBalanceRay_integrable (J : ℤ) (atoms : List TP12BDiscreteAtom) : Integrable (tp12b_signedBalanceRay J atoms) volume := by exact tp12b_balanceRay_integrable.const_mul _
theorem tp12b_signedBalanceRay_mass (J : ℤ) (atoms : List TP12BDiscreteAtom) : (∫ u : ℝ, tp12b_signedBalanceRay J atoms u) = -(tp12b_signedSpinMass J atoms) := by
  unfold tp12b_signedBalanceRay
  rw [integral_const_mul,tp12b_balanceRay_normalized,mul_one]
theorem tp12b_prescribedSpectrum_balanced (J : ℤ) (atoms : List TP12BDiscreteAtom) : tp12b_signedSpinMass J atoms + (∫ u : ℝ, tp12b_signedBalanceRay J atoms u) = 0 := by
  rw [tp12b_signedBalanceRay_mass]
  ring

def tp12b_balanceThermal (J : ℤ) (y : ℝ) (atoms : List TP12BDiscreteAtom) : ℝ := ∫ u : ℝ, tp12b_signedBalanceRay J atoms u * Real.exp (-2 * Real.pi * y * (|(J : ℝ)| + u^2))

theorem tp12b_balanceThermal_integrable (J : ℤ) (y : ℝ) (hy : 0 < y) (atoms : List TP12BDiscreteAtom) : Integrable (fun u => tp12b_signedBalanceRay J atoms u * Real.exp (-2 * Real.pi * y * (|(J : ℝ)| + u^2))) volume := by
  apply (tp12b_signedBalanceRay_integrable J atoms).norm.mono'
  · exact (tp12b_signedBalanceRay_integrable J atoms).aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))
  · filter_upwards [] with u
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have he : Real.exp (-2 * Real.pi * y * (|(J : ℝ)| + u^2)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have h₁ : 0 ≤ 2 * Real.pi * y := by positivity
      have h₂ : 0 ≤ |(J : ℝ)| + u^2 := by positivity
      nlinarith only [mul_nonneg h₁ h₂]
    exact mul_le_of_le_one_right (norm_nonneg _) he

def tp12b_balancedInputThermal (J : ℤ) (y : ℝ) (atoms : List TP12BDiscreteAtom) : ℝ := tp12b_discreteThermal J y atoms + tp12b_balanceThermal J y atoms

theorem tp12b_balancedInput_zero_mass (J : ℤ) (atoms : List TP12BDiscreteAtom) : tp12b_balancedInputThermal J 0 atoms = 0 := by
  unfold tp12b_balancedInputThermal tp12b_balanceThermal
  simp only [mul_zero, zero_mul, Real.exp_zero, mul_one]
  rw [tp12b_signedSpinMass_thermal_zero]
  exact tp12b_prescribedSpectrum_balanced J atoms

def tp12b_discreteEval (atoms : List TP12BDiscreteAtom) (j : ℤ) (f : ℝ → ℝ) : ℝ := (atoms.map (fun p => if p.J = j then (p.coefficient : ℝ) * f p.energy else 0)).sum
theorem tp12b_discreteEval_one (atoms : List TP12BDiscreteAtom) (j : ℤ) : tp12b_discreteEval atoms j (fun _ => 1) = tp12b_signedSpinMass j atoms := by
  unfold tp12b_discreteEval tp12b_signedSpinMass
  induction atoms with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih]
    by_cases h : p.J = j <;> simp [h]
def tp12b_subtractionEval (atoms : List TP12BDiscreteAtom) (j : ℤ) (f : ℝ → ℝ) : ℝ := ∫ u : ℝ, tp12b_signedBalanceRay j atoms u * f (tp12b_completionEnergy j u)
def tp12b_balancedSeedEval (atoms : List TP12BDiscreteAtom) (j : ℤ) (f : ℝ → ℝ) : ℝ := tp12b_discreteEval atoms j f + tp12b_subtractionEval atoms j f
theorem tp12b_balancedSeedEval_one (atoms : List TP12BDiscreteAtom) (j : ℤ) : tp12b_balancedSeedEval atoms j (fun _ => 1) = 0 := by
  unfold tp12b_balancedSeedEval tp12b_subtractionEval
  simp only [mul_one]
  rw [tp12b_discreteEval_one,tp12b_signedBalanceRay_mass]
  ring
theorem tp12b_subtractionEval_one (atoms : List TP12BDiscreteAtom) (j : ℤ) : tp12b_subtractionEval atoms j (fun _ => 1) = -(tp12b_signedSpinMass j atoms) := by
  simpa [tp12b_subtractionEval] using tp12b_signedBalanceRay_mass j atoms

theorem tp12b_discreteEval_thermal (atoms : List TP12BDiscreteAtom) (j : ℤ) (y : ℝ) : tp12b_discreteEval atoms j (fun z => Real.exp (-2 * Real.pi * y * z)) = tp12b_discreteThermal j y atoms := by rfl

theorem tp12b_balancedSeedEval_thermal (atoms : List TP12BDiscreteAtom) (j : ℤ) (y : ℝ) : tp12b_balancedSeedEval atoms j (fun z => Real.exp (-2 * Real.pi * y * z)) = tp12b_balancedInputThermal j y atoms := by
  unfold tp12b_balancedSeedEval tp12b_balancedInputThermal
  rw [tp12b_discreteEval_thermal]
  rfl

-- Step 5.4
def tp12b_seedInputSpins (atoms : List TP12BDiscreteAtom) : Finset ℤ := (atoms.map (fun p => p.J)).toFinset

def tp12b_seedKernelEval (atoms : List TP12BDiscreteAtom) (j J : ℤ) (E m : ℝ) : ℝ := tp12b_balancedSeedEval atoms j (fun z => tp12b_physicalBalanced z (j : ℝ) E (J : ℝ) m)

def tp12b_relativeToOrdinary (J : ℤ) (v rho : ℝ) : ℝ := 2 * rho / Real.sqrt (2 * |(J : ℝ)| + v^2)
theorem tp12b_relativeToOrdinary_den_pos (J : ℤ) (v : ℝ) (hv : 0 < v) : 0 < Real.sqrt (2 * |(J : ℝ)| + v^2) := by
  apply Real.sqrt_pos.2
  have h : 0 ≤ 2 * |(J : ℝ)| := by positivity
  nlinarith

def tp12b_ordinarySeedDensity (atoms : List TP12BDiscreteAtom) (rho : ℤ → ℝ → ℝ) (J : ℤ) (v : ℝ) : ℝ := tp12b_relativeToOrdinary J v (rho J (tp12b_completionEnergy J v)) + tp12b_signedBalanceRay J atoms v
theorem tp12b_ordinarySeedDensity_exact (atoms : List TP12BDiscreteAtom) (rho : ℤ → ℝ → ℝ) (J : ℤ) (v : ℝ) : tp12b_ordinarySeedDensity atoms rho J v = 2 * rho J (|(J : ℝ)| + v^2) / Real.sqrt (2 * |(J : ℝ)| + v^2) - tp12b_signedSpinMass J atoms * tp12b_balanceRayDensity v := by
  unfold tp12b_ordinarySeedDensity tp12b_relativeToOrdinary tp12b_completionEnergy tp12b_signedBalanceRay
  ring

theorem tp12b_ordinarySeedDensity_exterior (atoms : List TP12BDiscreteAtom) (rho : ℤ → ℝ → ℝ) (J : ℤ) (v : ℝ) (hv : 2 < v) : tp12b_ordinarySeedDensity atoms rho J v = tp12b_relativeToOrdinary J v (rho J (tp12b_completionEnergy J v)) := by
  have hout : v ∉ Icc (1 : ℝ) 2 := by
    intro h
    exact (not_le_of_gt hv) h.2
  simp [tp12b_ordinarySeedDensity, tp12b_signedBalanceRay, tp12b_balanceRay_outside v hout]

theorem tp12b_ordinarySeedDensity_no_atom (atoms : List TP12BDiscreteAtom) (rho : ℤ → ℝ → ℝ) (J : ℤ) (v : ℝ) : (∫ u in ({v} : Set ℝ), tp12b_ordinarySeedDensity atoms rho J u) = 0 := by simp

def tp12b_ordinarySeedThermal (atoms : List TP12BDiscreteAtom) (rho : ℤ → ℝ → ℝ) (J : ℤ) (y : ℝ) : ℝ := ∫ v in Ioi (0 : ℝ), tp12b_ordinarySeedDensity atoms rho J v * tp12b_thermalKernel J y v

def tp12b_completeSeedThermal (atoms : List TP12BDiscreteAtom) (rho : ℤ → ℝ → ℝ) (J : ℤ) (y : ℝ) : ℝ := tp12b_discreteThermal J y atoms + tp12b_ordinarySeedThermal atoms rho J y

-- Step 5.5
def tp12b_physicalBackgroundDensity (K : ℕ) (atoms : List TP12BDiscreteAtom) (rho : ℤ → ℝ → ℝ) (J : ℤ) (v : ℝ) : ℝ := tp12b_ordinarySeedDensity atoms rho J v + (K : ℝ) * tp12b_fillerContinuousDensity J v
theorem tp12b_physicalBackground_no_atom (K : ℕ) (atoms : List TP12BDiscreteAtom) (rho : ℤ → ℝ → ℝ) (J : ℤ) (v : ℝ) : (∫ u in ({v} : Set ℝ), tp12b_physicalBackgroundDensity K atoms rho J u) = 0 := by simp
theorem tp12b_physicalBackgroundDensity_exact (K : ℕ) (atoms : List TP12BDiscreteAtom) (rho : ℤ → ℝ → ℝ) (J : ℤ) (v : ℝ) : tp12b_physicalBackgroundDensity K atoms rho J v = 2 * rho J (|(J : ℝ)| + v^2) / Real.sqrt (2 * |(J : ℝ)| + v^2) - tp12b_signedSpinMass J atoms * tp12b_balanceRayDensity v + (K : ℝ) * (tp12b_fullLatticeContinuousDensity J v + (if J = 0 then 2 * Real.sqrt 2 else 0)) := by
  unfold tp12b_physicalBackgroundDensity tp12b_fillerContinuousDensity
  rw [tp12b_ordinarySeedDensity_exact]

theorem tp12b_physicalBackground_increment (K L : ℕ) (atoms : List TP12BDiscreteAtom) (rho : ℤ → ℝ → ℝ) (J : ℤ) (v : ℝ) : tp12b_physicalBackgroundDensity (K + L) atoms rho J v = tp12b_physicalBackgroundDensity K atoms rho J v + (L : ℝ) * tp12b_fillerContinuousDensity J v := by
  unfold tp12b_physicalBackgroundDensity
  push_cast
  ring

theorem tp12b_physicalBackground_monotone (K L : ℕ) (hKL : K ≤ L) (atoms : List TP12BDiscreteAtom) (rho : ℤ → ℝ → ℝ) (J : ℤ) (v : ℝ) (hg : 0 ≤ tp12b_fillerContinuousDensity J v) : tp12b_physicalBackgroundDensity K atoms rho J v ≤ tp12b_physicalBackgroundDensity L atoms rho J v := by
  unfold tp12b_physicalBackgroundDensity
  have hcast : (K : ℝ) ≤ (L : ℝ) := by exact_mod_cast hKL
  exact add_le_add_left (mul_le_mul_of_nonneg_right hcast hg) _

theorem tp12b_physicalBackground_exterior (K : ℕ) (atoms : List TP12BDiscreteAtom) (rho : ℤ → ℝ → ℝ) (J : ℤ) (v : ℝ) (hv : 2 < v) : tp12b_physicalBackgroundDensity K atoms rho J v = tp12b_relativeToOrdinary J v (rho J (tp12b_completionEnergy J v)) + (K : ℝ) * tp12b_fillerContinuousDensity J v := by
  unfold tp12b_physicalBackgroundDensity
  rw [tp12b_ordinarySeedDensity_exterior atoms rho J v hv]

def tp12b_backgroundContinuousThermal (K : ℕ) (atoms : List TP12BDiscreteAtom) (rho : ℤ → ℝ → ℝ) (J : ℤ) (y : ℝ) : ℝ := ∫ v in Ioi (0 : ℝ), tp12b_physicalBackgroundDensity K atoms rho J v * tp12b_thermalKernel J y v

def tp12b_completeBackgroundThermal (K : ℕ) (atoms : List TP12BDiscreteAtom) (rho : ℤ → ℝ → ℝ) (J : ℤ) (y : ℝ) : ℝ := tp12b_discreteThermal J y (tp12b_backgroundDiscreteAtoms K atoms) + tp12b_backgroundContinuousThermal K atoms rho J y

theorem tp12b_backgroundContinuous_integrable (K : ℕ) (atoms : List TP12BDiscreteAtom) (rho : ℤ → ℝ → ℝ) (J : ℤ) (y : ℝ)
    (hs : Integrable (fun v => tp12b_ordinarySeedDensity atoms rho J v * tp12b_thermalKernel J y v) (volume.restrict (Ioi (0 : ℝ))))
    (hg : Integrable (fun v => tp12b_fillerContinuousDensity J v * tp12b_thermalKernel J y v) (volume.restrict (Ioi (0 : ℝ)))) :
    Integrable (fun v => tp12b_physicalBackgroundDensity K atoms rho J v * tp12b_thermalKernel J y v) (volume.restrict (Ioi (0 : ℝ))) := by
  have he : (fun v => tp12b_physicalBackgroundDensity K atoms rho J v * tp12b_thermalKernel J y v) = fun v => tp12b_ordinarySeedDensity atoms rho J v * tp12b_thermalKernel J y v + (K : ℝ) * (tp12b_fillerContinuousDensity J v * tp12b_thermalKernel J y v) := by
    funext v
    unfold tp12b_physicalBackgroundDensity
    ring
  rw [he]
  exact hs.add (hg.const_mul _)

theorem tp12b_backgroundContinuous_decomposition (K : ℕ) (atoms : List TP12BDiscreteAtom) (rho : ℤ → ℝ → ℝ) (J : ℤ) (y : ℝ)
    (hs : Integrable (fun v => tp12b_ordinarySeedDensity atoms rho J v * tp12b_thermalKernel J y v) (volume.restrict (Ioi (0 : ℝ))))
    (hg : Integrable (fun v => tp12b_fillerContinuousDensity J v * tp12b_thermalKernel J y v) (volume.restrict (Ioi (0 : ℝ)))) :
    tp12b_backgroundContinuousThermal K atoms rho J y = tp12b_ordinarySeedThermal atoms rho J y + (K : ℝ) * tp12b_fillerContinuousThermal J y := by
  unfold tp12b_backgroundContinuousThermal tp12b_ordinarySeedThermal tp12b_fillerContinuousThermal
  have he : (fun v => tp12b_physicalBackgroundDensity K atoms rho J v * tp12b_thermalKernel J y v) = fun v => tp12b_ordinarySeedDensity atoms rho J v * tp12b_thermalKernel J y v + (K : ℝ) * (tp12b_fillerContinuousDensity J v * tp12b_thermalKernel J y v) := by
    funext v
    unfold tp12b_physicalBackgroundDensity
    ring
  rw [he, integral_add hs (hg.const_mul _), integral_const_mul]

theorem tp12b_completeBackground_decomposition (K : ℕ) (atoms : List TP12BDiscreteAtom) (rho : ℤ → ℝ → ℝ) (J : ℤ) (y : ℝ)
    (hs : Integrable (fun v => tp12b_ordinarySeedDensity atoms rho J v * tp12b_thermalKernel J y v) (volume.restrict (Ioi (0 : ℝ))))
    (hg : Integrable (fun v => tp12b_fillerContinuousDensity J v * tp12b_thermalKernel J y v) (volume.restrict (Ioi (0 : ℝ)))) :
    tp12b_completeBackgroundThermal K atoms rho J y = tp12b_completeSeedThermal atoms rho J y + (K : ℝ) * tp12b_completeFillerThermal J y := by
  unfold tp12b_completeBackgroundThermal tp12b_completeSeedThermal tp12b_completeFillerThermal
  rw [tp12b_backgroundDiscrete_thermal, tp12b_backgroundContinuous_decomposition K atoms rho J y hs hg]
  ring

-- Step 5.6: Consolidated assembly theorems.
theorem tp12b_step5_background_formula (a : ℝ) (K : ℕ) (seed : List TP12BPhysicalPrimary) (rho : ℤ → ℝ → ℝ) (J : ℤ) (v : ℝ) : tp12b_physicalBackgroundDensity K (tp12b_prescribedDiscreteAtoms a seed) rho J v = 2 * rho J (|(J : ℝ)| + v^2) / Real.sqrt (2 * |(J : ℝ)| + v^2) - tp12b_signedSpinMass J (tp12b_prescribedDiscreteAtoms a seed) * tp12b_balanceRayDensity v + (K : ℝ) * (tp12b_fullLatticeContinuousDensity J v + (if J = 0 then 2 * Real.sqrt 2 else 0)) := by
  exact tp12b_physicalBackgroundDensity_exact K _ rho J v

theorem tp12b_step5_input_balance (a : ℝ) (seed : List TP12BPhysicalPrimary) (J : ℤ) : tp12b_balancedSeedEval (tp12b_prescribedDiscreteAtoms a seed) J (fun _ => 1) = 0 := by
  exact tp12b_balancedSeedEval_one _ J

theorem tp12b_step5_discrete_preservation (a : ℝ) (K : ℕ) (seed : List TP12BPhysicalPrimary) (J : ℤ) (y : ℝ) : tp12b_discreteThermal J y (tp12b_backgroundDiscreteAtoms K (tp12b_prescribedDiscreteAtoms a seed)) = tp12b_discreteThermal J y (tp12b_signedVacuumAtoms a) + tp12b_discreteThermal J y (seed.map (tp12b_physicalSeedAtom a)) + (K : ℝ) * (if J = 0 then 1 else 0) := by
  rw [tp12b_backgroundDiscrete_thermal, tp12b_prescribedDiscrete_thermal]

theorem tp12b_step5_threshold_exact (K : ℕ) : tp12b_thresholdMultiplicity K 0 = K ∧ (∀ J : ℤ, J ≠ 0 → tp12b_thresholdMultiplicity K J = 0) := tp12b_thresholdMultiplicity_exact K

theorem tp12b_step5_continuous_no_atoms (a : ℝ) (K : ℕ) (seed : List TP12BPhysicalPrimary) (rho : ℤ → ℝ → ℝ) (J : ℤ) (v : ℝ) : (∫ u in ({v} : Set ℝ), tp12b_physicalBackgroundDensity K (tp12b_prescribedDiscreteAtoms a seed) rho J u) = 0 := by
  exact tp12b_physicalBackground_no_atom K _ rho J v

theorem tp12b_step5_exterior_formula (a : ℝ) (K : ℕ) (seed : List TP12BPhysicalPrimary) (rho : ℤ → ℝ → ℝ) (J : ℤ) (v : ℝ) (hv : 2 < v) : tp12b_physicalBackgroundDensity K (tp12b_prescribedDiscreteAtoms a seed) rho J v = tp12b_relativeToOrdinary J v (rho J (tp12b_completionEnergy J v)) + (K : ℝ) * tp12b_fillerContinuousDensity J v := by
  exact tp12b_physicalBackground_exterior K _ rho J v hv

theorem tp12b_step5_filler_increment (a : ℝ) (K L : ℕ) (seed : List TP12BPhysicalPrimary) (rho : ℤ → ℝ → ℝ) (J : ℤ) (v : ℝ) : tp12b_physicalBackgroundDensity (K + L) (tp12b_prescribedDiscreteAtoms a seed) rho J v = tp12b_physicalBackgroundDensity K (tp12b_prescribedDiscreteAtoms a seed) rho J v + (L : ℝ) * tp12b_fillerContinuousDensity J v := by
  exact tp12b_physicalBackground_increment K L _ rho J v

theorem tp12b_step5_assembly (a : ℝ) (K : ℕ) (seed : List TP12BPhysicalPrimary) (rho : ℤ → ℝ → ℝ) :
    let atoms := tp12b_prescribedDiscreteAtoms a seed
    (∀ J : ℤ, tp12b_balancedSeedEval atoms J (fun _ => 1) = 0) ∧
    (tp12b_thresholdMultiplicity K 0 = K) ∧
    (∀ J : ℤ, J ≠ 0 → tp12b_thresholdMultiplicity K J = 0) ∧
    (∀ (J : ℤ) (v : ℝ), (∫ u in ({v} : Set ℝ), tp12b_physicalBackgroundDensity K atoms rho J u) = 0) ∧
    (∀ (J : ℤ) (y : ℝ), tp12b_discreteThermal J y (tp12b_backgroundDiscreteAtoms K atoms) = tp12b_discreteThermal J y atoms + (K : ℝ) * (if J = 0 then 1 else 0)) := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro J; exact tp12b_balancedSeedEval_one _ J
  · exact (tp12b_thresholdMultiplicity_exact K).1
  · exact (tp12b_thresholdMultiplicity_exact K).2
  · intro J v; exact tp12b_physicalBackground_no_atom K _ rho J v
  · intro J y; exact tp12b_backgroundDiscrete_thermal K _ J y
end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

theorem tp12b_actualImage_absolute (z E : ℝ) (j J : ℤ)
    (hp : 0 ≤ E+(J : ℝ)) (hn : 0 ≤ E-(J : ℝ)) :
    Summable (fun n : ℕ => |2*tp12b_kloosterman J j (n+0+1)/((n : ℝ)+0+1) *
      tp12b_physicalBalanced z (j : ℝ) E (J : ℝ) ((n : ℝ)+0+1)|) := by
  let C := |z+(j : ℝ)| + |z-(j : ℝ)|
  have h1 : |z+(j : ℝ)| ≤ C := by dsimp [C]; linarith [abs_nonneg (z-(j : ℝ))]
  have h2 : |z-(j : ℝ)| ≤ C := by dsimp [C]; linarith [abs_nonneg (z+(j : ℝ))]
  have h0 : 0 ≤ C := by dsimp [C]; positivity
  simpa only [Nat.cast_zero] using (tp12b_concrete_tail_bound z E C C j J 0 hp hn h1 h2 h0
    (le_trans (neg_le_abs _) h1) (le_trans (neg_le_abs _) h2)).1

def tp12b_actualSeedRho (atoms : List TP12BDiscreteAtom) (J : ℤ) (E : ℝ) : ℝ :=
  (atoms.map (fun p => (p.coefficient : ℝ) *
    (tp12b_allImages p.energy E p.J J - tp12b_balancingImage E p.J J))).sum

def tp12b_actualOrdinarySeed (atoms : List TP12BDiscreteAtom) (J : ℤ) (v : ℝ) : ℝ :=
  tp12b_ordinarySeedDensity atoms (tp12b_actualSeedRho atoms) J v

def tp12b_actualBackground (a : ℝ) (K : ℕ) (seed : List TP12BPhysicalPrimary)
    (J : ℤ) (v : ℝ) : ℝ :=
  tp12b_physicalBackgroundDensity K (tp12b_prescribedDiscreteAtoms a seed)
    (tp12b_actualSeedRho (tp12b_prescribedDiscreteAtoms a seed)) J v

theorem tp12b_actualSeedRho_cons (p : TP12BDiscreteAtom) (ps : List TP12BDiscreteAtom)
    (J : ℤ) (E : ℝ) :
    tp12b_actualSeedRho (p :: ps) J E =
      (p.coefficient : ℝ) * (tp12b_allImages p.energy E p.J J -
        tp12b_balancingImage E p.J J) + tp12b_actualSeedRho ps J E := by
  simp [tp12b_actualSeedRho]

theorem tp12b_actualBackground_formula (a : ℝ) (K : ℕ)
    (seed : List TP12BPhysicalPrimary) (J : ℤ) (v : ℝ) :
    tp12b_actualBackground a K seed J v =
      tp12b_actualOrdinarySeed (tp12b_prescribedDiscreteAtoms a seed) J v +
        (K : ℝ) * tp12b_fillerContinuousDensity J v := by rfl

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

theorem tp12b_thermalKernel_integrable (J : ℤ) (y : ℝ) (hy : 0 < y) :
    Integrable (fun v => tp12b_thermalKernel J y v) (volume.restrict (Ioi (0 : ℝ))) := by
  have h : 0 < 2 * Real.pi * y := by positivity
  have he : (fun v => tp12b_thermalKernel J y v) =
      fun v => Real.exp (-2 * Real.pi * y * |(J : ℝ)|) *
        Real.exp (-(2 * Real.pi * y) * v^2) := by
    funext v
    unfold tp12b_thermalKernel tp12b_completionEnergy
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  exact ((integrable_exp_neg_mul_sq h).const_mul _).restrict

theorem tp12b_nonzeroLatticeThermal_integrable (J : ℤ) (hJ : J ≠ 0)
    (y : ℝ) (hy : 0 < y) :
    Integrable (fun v => tp12b_fullLatticeContinuousDensity J v *
      tp12b_thermalKernel J y v) (volume.restrict (Ioi (0 : ℝ))) := by
  classical
  have he : (fun v => tp12b_fullLatticeContinuousDensity J v *
      tp12b_thermalKernel J y v) =
      fun v => ∑ p ∈ tp12b_completeSpinSector J,
        tp12b_physicalRadiusVectorDensity p.1 p.2 v *
          Real.exp (-2 * Real.pi * y * (|(J : ℝ)| + v^2)) := by
    funext v
    simp only [tp12b_fullLatticeContinuousDensity, if_neg hJ,
      tp12b_completeSpinDensity, tp12b_finiteRadiusDensity,
      tp12b_thermalKernel, tp12b_completionEnergy, Finset.sum_mul]
  rw [he]
  exact integrable_finset_sum _ (fun p hp =>
    tp12b_physicalVectorThermal_integrable p.1 p.2
      (tp12b_completeSpinSector_admissible J hJ p hp).1
      (tp12b_completeSpinSector_admissible J hJ p hp).2 y hy J)

theorem tp12b_nonzeroFillerThermal_integrable (J : ℤ) (hJ : J ≠ 0)
    (y : ℝ) (hy : 0 < y) :
    Integrable (fun v => tp12b_fillerContinuousDensity J v *
      tp12b_thermalKernel J y v) (volume.restrict (Ioi (0 : ℝ))) := by
  simpa only [tp12b_fillerContinuousDensity, if_neg hJ, add_zero] using
    tp12b_nonzeroLatticeThermal_integrable J hJ y hy

end
end WP14.Terminal
