import Mathlib
import EMB.Foundations.Part4

/-! Shared foundations, part 5 of 5. -/

open MeasureTheory Set
open scoped ENNReal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse

theorem tp10_spectral_atom_mass {J X : Type*} [MeasurableSpace J]
    [MeasurableSingletonClass J] (A : DensityBand J X) (f : X)
    (seed : Measure (J × ℝ)) (z : J × ℕ) :
    let p := fun w : J × ℕ =>
      (w.1, barycenter (A.p f w.1) (A.local_rec f w.1) w.2)
    tp10_spectral_measure A f seed {p z} = seed {p z} + 1 := by
  classical
  dsimp only
  rw [tp10_spectral_measure_apply A f seed _ (measurableSet_singleton _)]
  congr 1
  rw [tsum_eq_single z]
  · exact Measure.dirac_apply_of_mem (mem_singleton _)
  · intro w hw
    rw [Measure.dirac_apply, indicator_of_not_mem]
    intro hm
    exact hw (tp10_atom_injective A f (mem_singleton_iff.mp hm))

theorem tp10_spectral_off_atoms {J X : Type*} [MeasurableSpace J]
    [MeasurableSingletonClass J] (A : DensityBand J X) (f : X)
    (seed : Measure (J × ℝ)) (x : J × ℝ)
    (hx : x ∉ Set.range (fun w : J × ℕ =>
      (w.1, barycenter (A.p f w.1) (A.local_rec f w.1) w.2))) :
    tp10_spectral_measure A f seed {x} = seed {x} := by
  rw [tp10_spectral_measure_apply A f seed _ (measurableSet_singleton _)]
  have he : (fun w : J × ℕ =>
      Measure.dirac (w.1, barycenter (A.p f w.1) (A.local_rec f w.1) w.2) {x}) =
      fun _ => 0 := by
    funext w
    rw [Measure.dirac_apply, indicator_of_not_mem]
    intro hm
    exact hx ⟨w, mem_singleton_iff.mp hm⟩
  rw [he]
  simp

theorem tp10_spectral_lintegral {J X : Type*} [MeasurableSpace J]
    (A : DensityBand J X) (f : X) (seed : Measure (J × ℝ))
    (k : J × ℝ → ℝ≥0∞) (hk : Measurable k) :
    (∫⁻ x, k x ∂tp10_spectral_measure A f seed) =
      (∫⁻ x, k x ∂seed) + tsum (fun w : J × ℕ =>
        k (w.1, barycenter (A.p f w.1) (A.local_rec f w.1) w.2)) := by
  unfold tp10_spectral_measure
  rw [lintegral_add_measure, lintegral_sum_measure]
  congr 1
  apply tsum_congr
  intro w
  exact lintegral_dirac' _ hk

theorem tp10_spectral_thermal_finite {J X : Type*} [MeasurableSpace J]
    (A : DensityBand J X) (f : X) (seed : Measure (J × ℝ))
    (spin : J → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (hq : ∀ i, IntegrableOn (fun x => A.q i x * Real.exp (-(β/2)*(|spin i|+x^2))) (Ici 0) volume)
    (hs : Summable (thermalEnvelope A spin (β/2)))
    (hk : Measurable (fun x : J × ℝ => ENNReal.ofReal (Real.exp (-β*(|spin x.1|+x.2^2)))))
    (hseed : (∫⁻ x : J × ℝ, ENNReal.ofReal (Real.exp (-β*(|spin x.1|+x.2^2))) ∂seed) < ∞) :
    (∫⁻ x : J × ℝ, ENNReal.ofReal (Real.exp (-β*(|spin x.1|+x.2^2))) ∂tp10_spectral_measure A f seed) < ∞ := by
  rw [tp10_spectral_lintegral A f seed _ hk]
  apply ENNReal.add_lt_top.mpr
  refine ⟨hseed, ?_⟩
  have h := (atoms_global_thermal A f spin β hβ hq hs).1
  change (∑' w : J × ℕ, ENNReal.ofReal (atomWeight A f spin β w.1 w.2)) < ∞
  have hn : ∀ w : J × ℕ, 0 ≤ atomWeight A f spin β w.1 w.2 :=
    fun w => (Real.exp_pos _).le
  have he := ENNReal.ofReal_tsum_of_nonneg hn h
  exact he ▸ ENNReal.ofReal_lt_top

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse

theorem tp10_common_measure_consistency {J X T L : Type*} [MeasurableSpace J]
    (A : DensityBand J X) (f : X) (seed : Measure (J × ℝ))
    (g : L → T → T) (k : T → J × ℝ → ℝ≥0∞)
    (hk : ∀ t, Measurable (k t))
    (B : T → ℝ≥0∞) (Q : T → ℝ≥0∞)
    (hbalance : ∀ t,
      (∫⁻ x, k t x ∂seed) + tsum (fun w : J × ℕ =>
        k t (w.1, barycenter (A.p f w.1) (A.local_rec f w.1) w.2)) = B t + Q t)
    (hB : ∀ l t, B (g l t) = B t)
    (hQ : ∀ l t, Q (g l t) = Q t) :
    ∀ l t, (∫⁻ x, k (g l t) x ∂tp10_spectral_measure A f seed) =
      (∫⁻ x, k t x ∂tp10_spectral_measure A f seed) := by
  intro l t
  rw [tp10_spectral_lintegral A f seed _ (hk (g l t)),
      tp10_spectral_lintegral A f seed _ (hk t),
      hbalance (g l t), hbalance t, hB l t, hQ l t]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

theorem tp10_existential_spectral_certificate {J : Type*}
    [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
    (P : NormalizedInputs J) (a : J → ℝ) (β : ℝ)
    (hw : Measurable (weight P.W (fun k v => a k + v^2) β))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => a k + v^2) β (j,u) ∂μh) < ⊤)
    (K : Kernels J)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hfixed : let μ := weighted P.W (fun k v => a k + v^2) β
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) →
        ∃ f, T f = f)
    (seed : Measure (J × ℝ)) :
    let μ := weighted P.W (fun k v => a k + v^2) β
    let ha := weighted_rows P.W (fun k v => a k + v^2) β hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let A := band (normalizedInputs μ ha P)
    ∃ (T : region μ → region μ) (f : region μ) (ξ : Measure (J × ℝ)),
      (∀ v : region μ, (fun z => (T v).val z) =ᵐ[μ]
        responseFunction μ (normalizedInputs μ ha P) K v) ∧
      T f = f ∧
      (∀ j, ∀ᵐ u ∂μh, P.p0 j u - (A.p f j).p u +
        P.W j u * responseFunction μ (normalizedInputs μ ha P) K f (j,u) = 0) ∧
      ξ = tp10_spectral_measure A f seed ∧ seed ≤ ξ ∧
      (∀ z : J × ℕ, 0 < barycenter (A.p f z.1) (A.local_rec f z.1) z.2) ∧
      (∀ z : J × ℕ, ξ {(z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)} =
        seed {(z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)} + 1) ∧
      (∀ k : J × ℝ → ℝ≥0∞, Measurable k →
        (∫⁻ x, k x ∂ξ) = (∫⁻ x, k x ∂seed) + tsum (fun z : J × ℕ =>
          k (z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2))) := by
  dsimp only
  obtain ⟨T, f, hT, hf, hc⟩ := tp10_common_fixedpoint P a β hw hs K hb hfixed
  let A := band (normalizedInputs (weighted P.W (fun k v => a k + v^2) β)
    (weighted_rows P.W (fun k v => a k + v^2) β hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))) P)
  exact ⟨T, f, tp10_spectral_measure A f seed, hT, hf, hc, rfl,
    tp10_spectral_seed_le A f seed, tp10_atom_positive A f,
    tp10_spectral_atom_mass A f seed, tp10_spectral_lintegral A f seed⟩

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

theorem tp10_full_spectral_certificate
    [MeasurableSpace ℤ] [MeasurableSingletonClass ℤ]
    (P : NormalizedInputs ℤ) (a : ℤ → ℝ) (β : ℝ)
    (hw : Measurable (weight P.W (fun k v => a k + v^2) β))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => a k + v^2) β (j,u) ∂μh) < ⊤)
    (K : Kernels ℤ)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hfixed : let μ := weighted P.W (fun k v => a k + v^2) β
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) →
        ∃ f, T f = f)
    (seed : Measure (ℤ × ℝ)) :
    let μ := weighted P.W (fun k v => a k + v^2) β
    let ha := weighted_rows P.W (fun k v => a k + v^2) β hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let A := band (normalizedInputs μ ha P)
    ∃ (T : region μ → region μ) (f : region μ) (ξ : Measure (ℤ × ℝ)),
      (∀ v : region μ, (fun z => (T v).val z) =ᵐ[μ]
        responseFunction μ (normalizedInputs μ ha P) K v) ∧
      T f = f ∧
      (∀ j, ∀ᵐ u ∂μh, P.p0 j u - (A.p f j).p u +
        P.W j u * responseFunction μ (normalizedInputs μ ha P) K f (j,u) = 0) ∧
      ξ = tp10_spectral_measure A f seed ∧ seed ≤ ξ ∧
      (∀ z : ℤ × ℕ, 0 < barycenter (A.p f z.1) (A.local_rec f z.1) z.2) ∧
      (∀ z : ℤ × ℕ, ξ {(z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)} =
        seed {(z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)} + 1) ∧
      (∀ k : ℤ × ℝ → ℝ≥0∞, Measurable k →
        (∫⁻ x, k x ∂ξ) = (∫⁻ x, k x ∂seed) + tsum (fun z : ℤ × ℕ =>
          k (z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2))) ∧
      (∀ x : ℤ × ℝ, x ∉ Set.range (fun w : ℤ × ℕ =>
        (w.1, barycenter (A.p f w.1) (A.local_rec f w.1) w.2)) → ξ {x} = seed {x}) ∧
      (∀ (R : ℝ) (S : Set (ℤ × ℝ)), MeasurableSet S →
        (∀ z ∈ S, |(z.1 : ℝ)| + z.2^2 ≤ R) → seed S < ∞ → ξ S < ∞) ∧
      (∀ (b : ℝ), 0 ≤ b →
        (∀ i, IntegrableOn (fun x => A.q i x * Real.exp (-(b/2)*(|(i : ℝ)|+x^2))) (Ici 0) volume) →
        Summable (thermalEnvelope A (fun i => (i : ℝ)) (b/2)) →
        Measurable (fun x : ℤ × ℝ => ENNReal.ofReal (Real.exp (-b*(|(x.1 : ℝ)|+x.2^2)))) →
        (∫⁻ x : ℤ × ℝ, ENNReal.ofReal (Real.exp (-b*(|(x.1 : ℝ)|+x.2^2))) ∂seed) < ∞ →
        (∫⁻ x : ℤ × ℝ, ENNReal.ofReal (Real.exp (-b*(|(x.1 : ℝ)|+x.2^2))) ∂ξ) < ∞) := by
  dsimp only
  obtain ⟨T, f, hT, hf, hc⟩ := tp10_common_fixedpoint P a β hw hs K hb hfixed
  let A := band (normalizedInputs (weighted P.W (fun k v => a k + v^2) β)
    (weighted_rows P.W (fun k v => a k + v^2) β hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))) P)
  exact ⟨T, f, tp10_spectral_measure A f seed, hT, hf, hc, rfl,
    tp10_spectral_seed_le A f seed, tp10_atom_positive A f,
    tp10_spectral_atom_mass A f seed, tp10_spectral_lintegral A f seed,
    tp10_spectral_off_atoms A f seed, tp10_spectral_bounded_finite A f seed,
    fun b => tp10_spectral_thermal_finite A f seed (fun i => (i : ℝ)) b⟩

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

theorem tp10_conditional_emb_certificate {L U : Type*}
    [MeasurableSpace ℤ] [MeasurableSingletonClass ℤ]
    (P : NormalizedInputs ℤ) (a : ℤ → ℝ) (β : ℝ)
    (hw : Measurable (weight P.W (fun k v => a k + v^2) β))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => a k + v^2) β (j,u) ∂μh) < ⊤)
    (K : Kernels ℤ)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hfixed : let μ := weighted P.W (fun k v => a k + v^2) β
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) →
        ∃ f, T f = f)
    (seed : Measure (ℤ × ℝ)) :
    let μ := weighted P.W (fun k v => a k + v^2) β
    let ha := weighted_rows P.W (fun k v => a k + v^2) β hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let A := band (normalizedInputs μ ha P)
    ∃ (T : region μ → region μ) (f : region μ) (ξ : Measure (ℤ × ℝ)),
      (∀ v : region μ, (fun z => (T v).val z) =ᵐ[μ]
        responseFunction μ (normalizedInputs μ ha P) K v) ∧
      T f = f ∧
      (∀ j, ∀ᵐ u ∂μh, P.p0 j u - (A.p f j).p u +
        P.W j u * responseFunction μ (normalizedInputs μ ha P) K f (j,u) = 0) ∧
      ξ = tp10_spectral_measure A f seed ∧ seed ≤ ξ ∧
      (∀ z : ℤ × ℕ, 0 < barycenter (A.p f z.1) (A.local_rec f z.1) z.2) ∧
      (∀ z : ℤ × ℕ, ξ {(z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)} =
        seed {(z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)} + 1) ∧
      (∀ k : ℤ × ℝ → ℝ≥0∞, Measurable k →
        (∫⁻ x, k x ∂ξ) = (∫⁻ x, k x ∂seed) + tsum (fun z : ℤ × ℕ =>
          k (z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2))) ∧
      (∀ x : ℤ × ℝ, x ∉ Set.range (fun w : ℤ × ℕ =>
        (w.1, barycenter (A.p f w.1) (A.local_rec f w.1) w.2)) → ξ {x} = seed {x}) ∧
      (∀ (R : ℝ) (S : Set (ℤ × ℝ)), MeasurableSet S →
        (∀ z ∈ S, |(z.1 : ℝ)| + z.2^2 ≤ R) → seed S < ∞ → ξ S < ∞) ∧
      (∀ (b : ℝ), 0 ≤ b →
        (∀ i, IntegrableOn (fun x => A.q i x * Real.exp (-(b/2)*(|(i : ℝ)|+x^2))) (Ici 0) volume) →
        Summable (thermalEnvelope A (fun i => (i : ℝ)) (b/2)) →
        Measurable (fun x : ℤ × ℝ => ENNReal.ofReal (Real.exp (-b*(|(x.1 : ℝ)|+x.2^2)))) →
        (∫⁻ x : ℤ × ℝ, ENNReal.ofReal (Real.exp (-b*(|(x.1 : ℝ)|+x.2^2))) ∂seed) < ∞ →
        (∫⁻ x : ℤ × ℝ, ENNReal.ofReal (Real.exp (-b*(|(x.1 : ℝ)|+x.2^2))) ∂ξ) < ∞) ∧
      (∀ (g : L → U → U) (k : U → ℤ × ℝ → ℝ≥0∞),
        (∀ t, Measurable (k t)) →
        ∀ (B Q : U → ℝ≥0∞),
        (∀ t, (∫⁻ x, k t x ∂seed) + tsum (fun w : ℤ × ℕ =>
          k t (w.1, barycenter (A.p f w.1) (A.local_rec f w.1) w.2)) = B t + Q t) →
        (∀ l t, B (g l t) = B t) →
        (∀ l t, Q (g l t) = Q t) →
        ∀ l t, (∫⁻ x, k (g l t) x ∂ξ) = (∫⁻ x, k t x ∂ξ)) := by
  dsimp only
  obtain ⟨T, f, hT, hf, hc⟩ := tp10_common_fixedpoint P a β hw hs K hb hfixed
  let A := band (normalizedInputs (weighted P.W (fun k v => a k + v^2) β)
    (weighted_rows P.W (fun k v => a k + v^2) β hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))) P)
  exact ⟨T, f, tp10_spectral_measure A f seed, hT, hf, hc, rfl,
    tp10_spectral_seed_le A f seed, tp10_atom_positive A f,
    tp10_spectral_atom_mass A f seed, tp10_spectral_lintegral A f seed,
    tp10_spectral_off_atoms A f seed, tp10_spectral_bounded_finite A f seed,
    fun b => tp10_spectral_thermal_finite A f seed (fun i => (i : ℝ)) b,
    fun g k hk B Q hb hB hQ => tp10_common_measure_consistency A f seed g k hk B Q hb hB hQ⟩

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open Wariorge.CellMeasure Wariorge.CellResponse Wariorge.Quantile Wariorge.QuantilePopulation
open scoped ENNReal

theorem tp10_quantile_balanced_pair (P : HalfLineDensity) (hr : ReciprocalLocal P) (n : ℕ) :
    let c := quantileCell P hr n
    let p := Measure.dirac (barycenter P hr n)
    let q := c.measure
    p.real univ = q.real univ ∧
    (∃ Z : ℝ, 0 ≤ Z ∧ (∀ᵐ z ∂p, |z| ≤ Z) ∧ (∀ᵐ z ∂q, |z| ≤ Z)) ∧
    (∀ f : ℝ → ℝ, Continuous f → Integrable f p ∧ Integrable f q) ∧
    (∀ f : ℝ → ℝ, signedIntegral (cellSigned c) f =
      (∫ x, f x ∂p) - (∫ x, f x ∂q)) := by
  dsimp only
  let c := quantileCell P hr n
  have hb : barycenter P hr n ∈ Icc c.l c.r := barycenter_in_cell c
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [measureReal_def]
  · let Z := max |c.l| |c.r|
    have hz (x : ℝ) (hx : x ∈ Icc c.l c.r) : |x| ≤ Z := by
      apply abs_le.mpr
      constructor
      · have h := le_max_left |c.l| |c.r|
        have h' := neg_abs_le c.l
        dsimp [Z]
        linarith [hx.1]
      · exact hx.2.trans ((le_abs_self c.r).trans (le_max_right _ _))
    refine ⟨Z, (abs_nonneg c.l).trans (le_max_left _ _), ?_, ?_⟩
    · exact (ae_dirac_iff (measurableSet_le measurable_id.abs measurable_const)).2 (hz _ hb)
    · exact (density_measure_support c).mono (fun x hx => hz x hx)
  · intro f hf
    refine ⟨integrable_dirac, ?_⟩
    obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image (f := fun x => ‖f x‖)
      (hf.norm.continuousOn : ContinuousOn (fun x => ‖f x‖) (Icc c.l c.r))
    apply (integrable_const M : Integrable (fun _ : ℝ => M) c.measure).mono'
      hf.measurable.aestronglyMeasurable
    filter_upwards [density_measure_support c] with x hx
    exact hM ⟨x,hx,rfl⟩
  · intro f
    rw [signed_integral_eq_defect, integral_dirac]
    rfl

end
end WP14.Terminal

namespace Wariorge.BalancedPoincare
noncomputable section
open MeasureTheory Set
open scoped BigOperators Topology ENNReal

-- Generic integration properties of a compact signed row, implemented
-- below by a difference of finite positive measures. The domain of
-- the integration identities is continuous functions, not arbitrary
-- functions with potentially undefined integrals.
structure CompactIntegral where
  eval : (ℝ → ℝ) → ℝ
  Z : ℝ
  M : ℝ
  Z_nonneg : 0 ≤ Z
  M_nonneg : 0 ≤ M
  subtract_constant : ∀ (f : ℝ → ℝ) (c : ℝ), Continuous f →
    eval (fun z => f z-c)=eval f-c*eval (fun _ => 1)
  bound : ∀ (f : ℝ → ℝ) (C : ℝ), Continuous f →
    (∀ z, |z| ≤ Z → |f z| ≤ C) → |eval f| ≤ M*C

def signedEval (p n : Measure ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ z, f z ∂p)-(∫ z, f z ∂n)

theorem finite_integral_bound (p : Measure ℝ) [IsFiniteMeasure p]
    (f : ℝ → ℝ) (C Z : ℝ) (hp : ∀ᵐ z ∂p, |z| ≤ Z)
    (hb : ∀ z, |z| ≤ Z → |f z| ≤ C) :
    |∫ z, f z ∂p| ≤ p.real univ*C := by
  have h := norm_integral_le_of_norm_le (f := f)
    (integrable_const C : Integrable (fun _ : ℝ => C) p) (by
      filter_upwards [hp] with z hz
      rw [Real.norm_eq_abs]
      exact hb z hz)
  simpa only [Real.norm_eq_abs,integral_const,smul_eq_mul] using h

def fromMeasures (p n : Measure ℝ) [IsFiniteMeasure p] [IsFiniteMeasure n]
    (Z : ℝ) (hZ : 0 ≤ Z)
    (hp : ∀ᵐ z ∂p, |z| ≤ Z) (hn : ∀ᵐ z ∂n, |z| ≤ Z)
    (hi : ∀ f : ℝ → ℝ, Continuous f → Integrable f p ∧ Integrable f n) :
    CompactIntegral where
  eval := signedEval p n
  Z := Z
  M := p.real univ+n.real univ
  Z_nonneg := hZ
  M_nonneg := by
    unfold Measure.real
    positivity
  subtract_constant := by
    intro f c hf
    unfold signedEval
    rw [integral_sub (hi f hf).1 (integrable_const c),
      integral_sub (hi f hf).2 (integrable_const c)]
    simp only [integral_const,smul_eq_mul,mul_one]
    ring
  bound := by
    intro f C hf hb
    unfold signedEval
    calc
      _ ≤ |∫ z, f z ∂p|+|∫ z, f z ∂n| := abs_sub _ _
      _ ≤ p.real univ*C+n.real univ*C :=
        add_le_add (finite_integral_bound p f C Z hp hb)
          (finite_integral_bound n f C Z hn hb)
      _ = _ := by ring

theorem signed_mass (p n : Measure ℝ) :
    signedEval p n (fun _ => 1)=p.real univ-n.real univ := by
  simp only [signedEval,integral_const,smul_eq_mul,mul_one]

def Balanced (σ : CompactIntegral) : Prop := σ.eval (fun _ => 1)=0

theorem equal_mass_balanced (p n : Measure ℝ) [IsFiniteMeasure p] [IsFiniteMeasure n]
    (Z : ℝ) (hZ : 0 ≤ Z)
    (hp : ∀ᵐ z ∂p, |z| ≤ Z) (hn : ∀ᵐ z ∂n, |z| ≤ Z)
    (hi : ∀ f : ℝ → ℝ, Continuous f → Integrable f p ∧ Integrable f n)
    (hm : p.real univ=n.real univ) :
    Balanced (fromMeasures p n Z hZ hp hn hi) := by
  change signedEval p n (fun _ => 1)=0
  rw [signed_mass,hm,sub_self]


end
end Wariorge.BalancedPoincare

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open Wariorge.CellMeasure Wariorge.CellResponse Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.BalancedPoincare

theorem tp10_quantile_compact_restoration_input (P : HalfLineDensity)
    (hr : ReciprocalLocal P) (n : ℕ) :
    ∃ σ : CompactIntegral, Balanced σ ∧
      (∀ f : ℝ → ℝ, σ.eval f = signedIntegral (cellSigned (quantileCell P hr n)) f) := by
  obtain ⟨hm, ⟨Z,hZ,hp,hq⟩, hi, he⟩ := tp10_quantile_balanced_pair P hr n
  let p := Measure.dirac (barycenter P hr n)
  let q := (quantileCell P hr n).measure
  refine ⟨fromMeasures p q Z hZ hp hq hi, equal_mass_balanced p q Z hZ hp hq hi hm, ?_⟩
  intro f
  exact (he f).symm

end
end WP14.Terminal

namespace Wariorge.SpinfulSpectralTests
noncomputable section
structure Torus where
  x : ℝ
  y : ℝ
  hy : 0 < y

def beta (t : Torus) : ℝ := 2*Real.pi*t.y
def phase (t : Torus) (J : ℤ) : ℝ := 2*Real.pi*t.x*(J : ℝ)
def Tmove (t : Torus) : Torus := ⟨t.x+1,t.y,t.hy⟩
def Smove (t : Torus) : Torus :=
  ⟨-t.x/(t.x^2+t.y^2),t.y/(t.x^2+t.y^2),
    div_pos t.hy (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos t.hy))⟩

theorem beta_pos (t : Torus) : 0 < beta t := by
  unfold beta
  exact mul_pos (mul_pos (by norm_num) Real.pi_pos) t.hy

def energyReading (t : Torus) (J : ℤ) (E : ℝ) : ℂ :=
  ⟨Real.exp (-beta t*E)*Real.cos (phase t J),
   Real.exp (-beta t*E)*Real.sin (phase t J)⟩

theorem energy_reading_exp (t : Torus) (J : ℤ) (E : ℝ) :
    energyReading t J E=Complex.exp (Complex.mk (-beta t*E) (phase t J)) := by
  apply Complex.ext
  · rw [Complex.exp_re]
    rfl
  · rw [Complex.exp_im]
    rfl

theorem phase_T (t : Torus) (J : ℤ) :
    phase (Tmove t) J=phase t J+(J : ℝ)*(2*Real.pi) := by
  unfold phase Tmove
  ring

theorem energy_reading_T (t : Torus) (J : ℤ) (E : ℝ) :
    energyReading (Tmove t) J E=energyReading t J E := by
  have hb : beta (Tmove t)=beta t := rfl
  apply Complex.ext
  · change Real.exp (-beta (Tmove t)*E)*Real.cos (phase (Tmove t) J) =
      Real.exp (-beta t*E)*Real.cos (phase t J)
    rw [hb,phase_T,Real.cos_add_int_mul_two_pi]
  · change Real.exp (-beta (Tmove t)*E)*Real.sin (phase (Tmove t) J) =
      Real.exp (-beta t*E)*Real.sin (phase t J)
    rw [hb,phase_T,Real.sin_add_int_mul_two_pi]


end
end Wariorge.SpinfulSpectralTests

namespace Wariorge.BalancedPoincare
noncomputable section
open MeasureTheory Set Wariorge.SpinfulSpectralTests
open scoped BigOperators Topology ENNReal
def expReading (y z : ℝ) : ℝ := Real.exp (-2*Real.pi*y*z)
def expDifference (y z : ℝ) : ℝ := expReading y z-1

theorem exp_reading_cont (y : ℝ) : Continuous (expReading y) := by
  unfold expReading
  fun_prop

theorem exp_difference_cont (y : ℝ) : Continuous (expDifference y) :=
  (exp_reading_cont y).sub continuous_const

theorem balanced_subtraction (σ : CompactIntegral) (hb : Balanced σ) (y : ℝ) :
    σ.eval (expDifference y)=σ.eval (expReading y) := by
  unfold expDifference
  rw [σ.subtract_constant _ _ (exp_reading_cont y),hb,mul_zero,sub_zero]

-- Standard scalar Taylor/mean value estimate, independent of modularity.
def ExpRemainder : Prop :=
  ∀ r : ℝ, |Real.exp r-1| ≤ |r| * Real.exp |r|

def seedConstant (σ : CompactIntegral) (Y : ℝ) : ℝ :=
  σ.M*(2*Real.pi*σ.Z*Real.exp (2*Real.pi*σ.Z*Y))

theorem exp_difference_bound (H : ExpRemainder) (Z Y y z : ℝ)
    (hZ : 0 ≤ Z) (hy : 0 ≤ y) (hyY : y ≤ Y) (hz : |z| ≤ Z) :
    |expDifference y z| ≤ (2*Real.pi*Z*Real.exp (2*Real.pi*Z*Y))*y := by
  have hp : 0 ≤ 2*Real.pi := by positivity
  have h0 : |-2*Real.pi*y*z| ≤ (2*Real.pi*Z)*y := by
    rw [show -2*Real.pi*y*z= -(2*Real.pi*y*z) by ring,abs_neg,abs_mul,abs_mul,
      abs_of_nonneg hp,abs_of_nonneg hy]
    calc
      _ ≤ (2*Real.pi*y)*Z := mul_le_mul_of_nonneg_left hz (mul_nonneg hp hy)
      _ = _ := by ring
  have h1 : |-2*Real.pi*y*z| ≤ (2*Real.pi*Z)*Y :=
    h0.trans (mul_le_mul_of_nonneg_left hyY (mul_nonneg hp hZ))
  unfold expDifference expReading
  calc
    _ ≤ |-2*Real.pi*y*z| * Real.exp |-2*Real.pi*y*z| := H _
    _ ≤ ((2*Real.pi*Z)*y)*Real.exp ((2*Real.pi*Z)*Y) :=
      mul_le_mul h0 (Real.exp_le_exp.mpr h1) (Real.exp_pos _).le
        (mul_nonneg (mul_nonneg hp hZ) hy)
    _ = _ := by ring

theorem balanced_integral_bound (H : ExpRemainder) (σ : CompactIntegral)
    (Y y : ℝ) (hy : 0 ≤ y) (hyY : y ≤ Y) :
    |σ.eval (expDifference y)| ≤ seedConstant σ Y*y := by
  calc
    _ ≤ σ.M*((2*Real.pi*σ.Z*Real.exp (2*Real.pi*σ.Z*Y))*y) :=
      σ.bound _ _ (exp_difference_cont y)
        (fun z hz => exp_difference_bound H σ.Z Y y z σ.Z_nonneg hy hyY hz)
    _ = _ := by unfold seedConstant; ring

theorem seedConstant_nonneg (σ : CompactIntegral) (Y : ℝ) :
    0 ≤ seedConstant σ Y := by
  have hM := σ.M_nonneg
  have hZ := σ.Z_nonneg
  unfold seedConstant
  positivity

-- Actual spin phase of the already certified reduced torus reading.
def rowPhase (t : Torus) (j : ℤ) : ℂ := energyReading t j 0
def rowTerm (σ : CompactIntegral) (j : ℤ) (t : Torus) : ℂ :=
  ((Real.sqrt t.y*σ.eval (expDifference t.y) : ℝ) : ℂ)*rowPhase t j

theorem rowPhase_norm (t : Torus) (j : ℤ) : ‖rowPhase t j‖=1 := by
  unfold rowPhase
  rw [energy_reading_exp,Complex.norm_exp]
  simp

theorem rowTerm_T (σ : CompactIntegral) (j : ℤ) (t : Torus) :
    rowTerm σ j (Tmove t)=rowTerm σ j t := by
  unfold rowTerm rowPhase
  rw [energy_reading_T]
  rfl

theorem rowTerm_unsubtracted (σ : CompactIntegral) (hb : Balanced σ)
    (j : ℤ) (t : Torus) :
    rowTerm σ j t =
      ((Real.sqrt t.y*σ.eval (expReading t.y) : ℝ) : ℂ)*rowPhase t j := by
  unfold rowTerm
  rw [balanced_subtraction σ hb]

theorem rowTerm_bound (H : ExpRemainder) (σ : CompactIntegral) (j : ℤ)
    (t : Torus) (Y : ℝ) (hyY : t.y ≤ Y) :
    ‖rowTerm σ j t‖ ≤ seedConstant σ Y*(Real.sqrt t.y)^3 := by
  unfold rowTerm
  rw [norm_mul,rowPhase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ Real.sqrt t.y*(seedConstant σ Y*t.y) :=
      mul_le_mul_of_nonneg_left (balanced_integral_bound H σ Y t.y t.hy.le hyY)
        (Real.sqrt_nonneg _)
    _ = _ := by
      rw [show (Real.sqrt t.y)^3=Real.sqrt t.y*t.y by
        rw [pow_succ,Real.sq_sqrt t.hy.le]; ring]
      ring

-- Compact-strip coercivity, with an explicit constant rather than
-- an assumed uniform lower bound on modular denominators.
def rowSquare (r : ℤ × ℤ) : ℝ := (r.1 : ℝ)^2+(r.2 : ℝ)^2
def denominator (t : Torus) (r : ℤ × ℤ) : ℝ :=
  ((r.1 : ℝ)*t.x+(r.2 : ℝ))^2+((r.1 : ℝ)*t.y)^2
def stripK (X δ : ℝ) : ℝ := 2+(1+2*X^2)/δ^2

theorem rowSquare_pos (r : ℤ × ℤ) (hr : r ≠ (0,0)) : 0 < rowSquare r := by
  have h : 0 ≤ rowSquare r := by unfold rowSquare; positivity
  apply lt_of_le_of_ne h
  intro he
  unfold rowSquare at he
  have h1 : (r.1 : ℝ)=0 := by nlinarith [sq_nonneg (r.1 : ℝ),sq_nonneg (r.2 : ℝ)]
  have h2 : (r.2 : ℝ)=0 := by nlinarith [sq_nonneg (r.1 : ℝ),sq_nonneg (r.2 : ℝ)]
  apply hr
  exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)

theorem stripK_ge_two (X δ : ℝ) : 2 ≤ stripK X δ := by
  unfold stripK
  have h : 0 ≤ (1+2*X^2)/δ^2 := by positivity
  linarith

theorem stripK_y (t : Torus) (X δ : ℝ) (hδ : 0 < δ)
    (hx : |t.x| ≤ X) (hy : δ ≤ t.y) :
    1+2*t.x^2 ≤ stripK X δ*t.y^2 := by
  have hX : 0 ≤ X := (abs_nonneg _).trans hx
  have hx2 : t.x^2 ≤ X^2 := by
    have hh := mul_le_mul hx hx (abs_nonneg _) hX
    simpa only [← sq,sq_abs] using hh
  have hy2 : δ^2 ≤ t.y^2 := by
    have hh := mul_le_mul hy hy hδ.le t.hy.le
    simpa only [pow_two] using hh
  have hc : 0 ≤ (1+2*X^2)/δ^2 := by positivity
  have he : ((1+2*X^2)/δ^2)*δ^2=1+2*X^2 := by
    field_simp [hδ.ne']
  calc
    _ ≤ 1+2*X^2 := by linarith only [hx2]
    _ = ((1+2*X^2)/δ^2)*δ^2 := he.symm
    _ ≤ ((1+2*X^2)/δ^2)*t.y^2 := mul_le_mul_of_nonneg_left hy2 hc
    _ ≤ _ := by
      unfold stripK
      nlinarith only [sq_nonneg t.y]

theorem denominator_coercive (t : Torus) (r : ℤ × ℤ) (X δ : ℝ)
    (hδ : 0 < δ) (hx : |t.x| ≤ X) (hy : δ ≤ t.y) :
    rowSquare r ≤ stripK X δ*denominator t r := by
  let m : ℝ := r.1
  let d : ℝ := r.2
  have hK := stripK_ge_two X δ
  have hY := stripK_y t X δ hδ hx hy
  have hd : d^2 ≤ 2*(m*t.x+d)^2+2*m^2*t.x^2 := by
    nlinarith only [sq_nonneg (m*t.x+d+m*t.x)]
  have h1 := mul_le_mul_of_nonneg_left hK (sq_nonneg (m*t.x+d))
  have h2 := mul_le_mul_of_nonneg_left hY (sq_nonneg m)
  change m^2+d^2 ≤ stripK X δ*((m*t.x+d)^2+(m*t.y)^2)
  nlinarith only [hd,h1,h2]

theorem denominator_pos (t : Torus) (r : ℤ × ℤ) (hr : r ≠ (0,0))
    (X δ : ℝ) (hδ : 0 < δ) (hx : |t.x| ≤ X) (hy : δ ≤ t.y) :
    0 < denominator t r := by
  have h := (rowSquare_pos r hr).trans_le (denominator_coercive t r X δ hδ hx hy)
  have hK : 0 < stripK X δ := lt_of_lt_of_le (by norm_num) (stripK_ge_two X δ)
  exact pos_of_mul_pos_right h hK.le

def latticeWeight (r : ℤ × ℤ) : ℝ := ((Real.sqrt (rowSquare r))⁻¹)^3

theorem height_comparison (t : Torus) (r : ℤ × ℤ) (hr : r ≠ (0,0))
    (X δ Y : ℝ) (hδ : 0 < δ) (hx : |t.x| ≤ X) (hy : δ ≤ t.y)
    (hY : t.y ≤ Y) :
    t.y/denominator t r ≤ (Y*stripK X δ)/rowSquare r := by
  have hq := rowSquare_pos r hr
  have hden := denominator_pos t r hr X δ hδ hx hy
  have hYY : 0 ≤ Y := t.hy.le.trans hY
  apply (div_le_div_iff₀ hden hq).mpr
  calc
    _ ≤ Y*rowSquare r := mul_le_mul_of_nonneg_right hY hq.le
    _ ≤ Y*(stripK X δ*denominator t r) :=
      mul_le_mul_of_nonneg_left (denominator_coercive t r X δ hδ hx hy) hYY
    _ = _ := by ring

theorem height_power_comparison (h C : ℝ) (r : ℤ × ℤ)
    (hr : r ≠ (0,0)) (hh : 0 ≤ h) (hC : 0 ≤ C)
    (hle : h ≤ C/rowSquare r) :
    (Real.sqrt h)^3 ≤ (Real.sqrt C)^3*latticeWeight r := by
  have hq := rowSquare_pos r hr
  have hs := Real.sqrt_le_sqrt hle
  rw [Real.sqrt_div hC] at hs
  have hp := pow_le_pow_left₀ (Real.sqrt_nonneg h) hs 3
  unfold latticeWeight
  calc
    _ ≤ (Real.sqrt C/Real.sqrt (rowSquare r))^3 := hp
    _ = _ := by rw [div_eq_mul_inv,mul_pow]

-- Standard arithmetic and group geometry interface: canonical primitive
-- lower rows modulo sign, including the identity (0,1). No convergence
-- or modularity of a Poincare sum is a field of this structure.
structure CosetGeometry (ι : Type*) where
  row : ι → ℤ × ℤ
  row_injective : Function.Injective row
  row_nonzero : ∀ i, row i ≠ (0,0)
  image : ι → Torus → Torus
  image_height : ∀ i t, (image i t).y=t.y/denominator t (row i)

-- Explicit generic summability and reindexing inputs.
structure ClassicalCosetRules (ι : Type*) : Prop where
  lattice_summable : Summable latticeWeight
  restrict_lattice : ∀ r : ι → ℤ × ℤ, Function.Injective r →
    Summable (fun i => latticeWeight (r i))
  permutation_sum : ∀ (e : ι ≃ ι) (f : ι → ℂ), Summable f →
    (∑' i, f (e i))=∑' i, f i

def cosetTerm {ι : Type*} (G : CosetGeometry ι) (σ : CompactIntegral)
    (j : ℤ) (t : Torus) (i : ι) : ℂ := rowTerm σ j (G.image i t)

def poincare {ι : Type*} (G : CosetGeometry ι) (σ : CompactIntegral)
    (j : ℤ) (t : Torus) : ℂ := ∑' i, cosetTerm G σ j t i

-- The integer lattice norm is at least one away from the zero pair.
theorem rowSquare_ge_one (r : ℤ × ℤ) (hr : r ≠ (0,0)) : 1 ≤ rowSquare r := by
  have h : 0 < r.1^2+r.2^2 := by
    have hh := rowSquare_pos r hr
    unfold rowSquare at hh
    exact_mod_cast hh
  have h1 : (1:ℤ) ≤ r.1^2+r.2^2 := by omega
  unfold rowSquare
  exact_mod_cast h1

theorem image_height_bound {ι : Type*} (G : CosetGeometry ι) (t : Torus)
    (i : ι) (X δ Y : ℝ) (hδ : 0 < δ) (hx : |t.x| ≤ X)
    (hy : δ ≤ t.y) (hY : t.y ≤ Y) :
    (G.image i t).y ≤ Y*stripK X δ := by
  have hC : 0 ≤ Y*stripK X δ :=
    mul_nonneg (t.hy.le.trans hY) (le_trans (by norm_num) (stripK_ge_two X δ))
  rw [G.image_height]
  exact (height_comparison t (G.row i) (G.row_nonzero i) X δ Y hδ hx hy hY).trans
    ((div_le_iff₀ (rowSquare_pos _ (G.row_nonzero i))).mpr (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (rowSquare_ge_one _ (G.row_nonzero i)) hC))

def compactMajor {ι : Type*} (G : CosetGeometry ι) (σ : CompactIntegral)
    (X δ Y : ℝ) (i : ι) : ℝ :=
  (seedConstant σ (Y*stripK X δ)*(Real.sqrt (Y*stripK X δ))^3)*latticeWeight (G.row i)

theorem coset_term_majorized {ι : Type*} (H : ExpRemainder) (G : CosetGeometry ι)
    (σ : CompactIntegral) (j : ℤ) (t : Torus) (i : ι)
    (X δ Y : ℝ) (hδ : 0 < δ) (hx : |t.x| ≤ X) (hy : δ ≤ t.y) (hY : t.y ≤ Y) :
    ‖cosetTerm G σ j t i‖ ≤ compactMajor G σ X δ Y i := by
  let C := Y*stripK X δ
  have hC : 0 ≤ C :=
    mul_nonneg (t.hy.le.trans hY) (le_trans (by norm_num) (stripK_ge_two X δ))
  have hH : (G.image i t).y ≤ C/rowSquare (G.row i) := by
    rw [G.image_height]
    exact height_comparison t _ (G.row_nonzero i) X δ Y hδ hx hy hY
  have hpow := height_power_comparison (G.image i t).y C (G.row i)
    (G.row_nonzero i) (G.image i t).hy.le hC hH
  unfold cosetTerm
  calc
    _ ≤ seedConstant σ C*(Real.sqrt (G.image i t).y)^3 :=
      rowTerm_bound H σ j (G.image i t) C (image_height_bound G t i X δ Y hδ hx hy hY)
    _ ≤ seedConstant σ C*((Real.sqrt C)^3*latticeWeight (G.row i)) :=
      mul_le_mul_of_nonneg_left hpow (seedConstant_nonneg σ C)
    _ = _ := by unfold compactMajor C; ring

theorem compact_major_summable {ι : Type*} (G : CosetGeometry ι)
    (L : ClassicalCosetRules ι) (σ : CompactIntegral) (X δ Y : ℝ) :
    Summable (compactMajor G σ X δ Y) :=
  (L.restrict_lattice G.row G.row_injective).mul_left _

-- One summable majorant for every point of the strip, not just one
-- pointwise convergent series. This supplies the classical M-test.
theorem uniform_absolute_majorant {ι : Type*} (H : ExpRemainder)
    (G : CosetGeometry ι) (L : ClassicalCosetRules ι) (σ : CompactIntegral)
    (j : ℤ) (X δ Y : ℝ) (hδ : 0 < δ) :
    ∃ b : ι → ℝ, Summable b ∧ ∀ t : Torus, |t.x| ≤ X → δ ≤ t.y → t.y ≤ Y →
      ∀ i, ‖cosetTerm G σ j t i‖ ≤ b i :=
  ⟨compactMajor G σ X δ Y,compact_major_summable G L σ X δ Y,
    fun t hx hy hY i => coset_term_majorized H G σ j t i X δ Y hδ hx hy hY⟩

theorem coset_abs_summable {ι : Type*} (H : ExpRemainder)
    (G : CosetGeometry ι) (L : ClassicalCosetRules ι) (σ : CompactIntegral)
    (j : ℤ) (t : Torus) : Summable (fun i => ‖cosetTerm G σ j t i‖) := by
  obtain ⟨b,hb,hmajor⟩ := uniform_absolute_majorant H G L σ j |t.x| t.y t.y t.hy
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hmajor t le_rfl le_rfl le_rfl) hb

theorem coset_summable {ι : Type*} (H : ExpRemainder)
    (G : CosetGeometry ι) (L : ClassicalCosetRules ι) (σ : CompactIntegral)
    (j : ℤ) (t : Torus) : Summable (cosetTerm G σ j t) :=
  Summable.of_norm_bounded _ (coset_abs_summable H G L σ j t) (fun _ => le_rfl)

-- Coset right multiplication supplies a permutation and an integral
-- translation of each representative. Encode the classical phase fact
-- as the explicit equality of the unit spin phases, not an equality
-- of completed sums. The height and phase equalities imply equality
-- of the actual seed summands.
theorem term_reindex {ι : Type*} (G : CosetGeometry ι) (σ : CompactIntegral)
    (j : ℤ) (t t' : Torus) (e : ι ≃ ι)
    (hh : ∀ i, (G.image i t').y=(G.image (e i) t).y)
    (hp : ∀ i, rowPhase (G.image i t') j=rowPhase (G.image (e i) t) j) :
    ∀ i, cosetTerm G σ j t' i=cosetTerm G σ j t (e i) := by
  intro i
  unfold cosetTerm rowTerm
  rw [hh i,hp i]

theorem poincare_invariant {ι : Type*} (H : ExpRemainder)
    (G : CosetGeometry ι) (L : ClassicalCosetRules ι) (σ : CompactIntegral)
    (j : ℤ) (t t' : Torus) (e : ι ≃ ι)
    (hh : ∀ i, (G.image i t').y=(G.image (e i) t).y)
    (hp : ∀ i, rowPhase (G.image i t') j=rowPhase (G.image (e i) t) j) :
    poincare G σ j t'=poincare G σ j t := by
  unfold poincare
  calc
    _ = ∑' i, cosetTerm G σ j t (e i) :=
      tsum_congr (term_reindex G σ j t t' e hh hp)
    _ = _ := L.permutation_sum e _ (coset_summable H G L σ j t)

theorem balanced_poincare_original {ι : Type*} (G : CosetGeometry ι)
    (σ : CompactIntegral) (hb : Balanced σ) (j : ℤ) (t : Torus) :
    poincare G σ j t =
      ∑' i, ((Real.sqrt (G.image i t).y*σ.eval (expReading (G.image i t).y) : ℝ) : ℂ)*
        rowPhase (G.image i t) j := by
  unfold poincare cosetTerm
  exact tsum_congr (fun i => rowTerm_unsubtracted σ hb j (G.image i t))


end
end Wariorge.BalancedPoincare

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open Wariorge.CellMeasure Wariorge.CellResponse Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.BalancedPoincare Wariorge.SpinfulSpectralTests

theorem tp10_quantile_poincare_convergence {ι : Type*}
    (H : ExpRemainder) (G : CosetGeometry ι) (L : ClassicalCosetRules ι)
    (P : HalfLineDensity) (hr : ReciprocalLocal P) (n : ℕ) (j : ℤ) :
    ∃ σ : CompactIntegral, Balanced σ ∧
      (∀ f : ℝ → ℝ, σ.eval f = signedIntegral (cellSigned (quantileCell P hr n)) f) ∧
      (∀ t : Torus, Summable (fun i => ‖cosetTerm G σ j t i‖)) ∧
      (∀ t : Torus, Summable (cosetTerm G σ j t)) := by
  obtain ⟨σ,hb,he⟩ := tp10_quantile_compact_restoration_input P hr n
  exact ⟨σ,hb,he,fun t => coset_abs_summable H G L σ j t,
    fun t => coset_summable H G L σ j t⟩

end
end WP14.Terminal

namespace Wariorge.BalancedPoincare
noncomputable section

theorem tp10_exp_remainder_proved : ExpRemainder := by
  intro r
  by_cases hr : 0 ≤ r
  · have he : 1 ≤ Real.exp r := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hr
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-r)) (Real.exp_pos r).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    rw [abs_of_nonneg (sub_nonneg.mpr he), abs_of_nonneg hr]
    linarith
  · have hn : r ≤ 0 := le_of_not_ge hr
    have he : Real.exp r ≤ 1 := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hn
    have h := Real.add_one_le_exp r
    have h1 : 1 ≤ Real.exp (-r) := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (neg_nonneg.mpr hn)
    rw [abs_of_nonpos (sub_nonpos.mpr he), abs_of_nonpos hn]
    calc
      _ ≤ -r := by linarith
      _ ≤ (-r)*Real.exp (-r) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (neg_nonneg.mpr hn)

end
end Wariorge.BalancedPoincare

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open Wariorge.CellMeasure Wariorge.CellResponse Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.BalancedPoincare Wariorge.SpinfulSpectralTests

theorem tp10_quantile_poincare_convergence_exp {ι : Type*}
    (G : CosetGeometry ι) (L : ClassicalCosetRules ι)
    (P : HalfLineDensity) (hr : ReciprocalLocal P) (n : ℕ) (j : ℤ) :
    ∃ σ : CompactIntegral, Balanced σ ∧
      (∀ f : ℝ → ℝ, σ.eval f = signedIntegral (cellSigned (quantileCell P hr n)) f) ∧
      (∀ t : Torus, Summable (fun i => ‖cosetTerm G σ j t i‖)) ∧
      (∀ t : Torus, Summable (cosetTerm G σ j t)) :=
  tp10_quantile_poincare_convergence tp10_exp_remainder_proved G L P hr n j

end
end WP14.Terminal

namespace Wariorge.BalancedPoincare
noncomputable section

def tp10_axisMajor (n : ℤ) : ℝ := (1 + |(n : ℝ)|) ^ (-(3/2 : ℝ))

theorem tp10_axisMajor_summable : Summable tp10_axisMajor := by
  have h := (Real.summable_one_div_nat_add_rpow 1 (3/2)).2 (by norm_num)
  have hn (n : ℕ) : tp10_axisMajor (n : ℤ) = 1 / |(n : ℝ)+1| ^ (3/2 : ℝ) := by
    unfold tp10_axisMajor
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)+1), Real.rpow_neg (by positivity : 0 ≤ 1+(n : ℝ)), one_div, add_comm]
  apply Summable.of_nat_of_neg
  · exact h.congr (fun n => (hn n).symm)
  · apply h.congr
    intro n
    rw [← hn n]
    simp [tp10_axisMajor]

set_option maxHeartbeats 2000000 in
theorem tp10_product_major_summable :
    Summable (fun r : ℤ × ℤ => tp10_axisMajor r.1 * tp10_axisMajor r.2) := by
  have hn (n : ℤ) : 0 ≤ tp10_axisMajor n := by unfold tp10_axisMajor; positivity
  apply (summable_prod_of_nonneg (f := fun r : ℤ × ℤ => tp10_axisMajor r.1 * tp10_axisMajor r.2) (fun r => mul_nonneg (hn r.1) (hn r.2))).2
  refine ⟨fun x => tp10_axisMajor_summable.mul_left (tp10_axisMajor x), ?_⟩
  simp_rw [tsum_mul_left]
  exact tp10_axisMajor_summable.mul_right _

theorem tp10_lattice_major_bound (r : ℤ × ℤ) :
    latticeWeight r ≤ 8 * (tp10_axisMajor r.1 * tp10_axisMajor r.2) := by
  by_cases hr : r = (0,0)
  · subst r
    simp [latticeWeight, rowSquare, tp10_axisMajor]
  have hq := rowSquare_ge_one r hr
  have hq0 : 0 ≤ rowSquare r := by linarith
  have hs := Real.sq_sqrt hq0
  have hs1 : 1 ≤ Real.sqrt (rowSquare r) := by
    simpa using Real.sqrt_le_sqrt hq
  have h1 : |(r.1 : ℝ)| ≤ Real.sqrt (rowSquare r) := by
    have ha := sq_abs (r.1 : ℝ)
    have hb : (r.1 : ℝ)^2 ≤ rowSquare r := by unfold rowSquare; linarith [sq_nonneg (r.2 : ℝ)]
    nlinarith [abs_nonneg (r.1 : ℝ), Real.sqrt_nonneg (rowSquare r)]
  have h2 : |(r.2 : ℝ)| ≤ Real.sqrt (rowSquare r) := by
    have ha := sq_abs (r.2 : ℝ)
    have hb : (r.2 : ℝ)^2 ≤ rowSquare r := by unfold rowSquare; linarith [sq_nonneg (r.1 : ℝ)]
    nlinarith [abs_nonneg (r.2 : ℝ), Real.sqrt_nonneg (rowSquare r)]
  have hm : (1+|(r.1 : ℝ)|)*(1+|(r.2 : ℝ)|) ≤ 4*rowSquare r := by
    calc
      _ ≤ (2*Real.sqrt (rowSquare r))*(2*Real.sqrt (rowSquare r)) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ = _ := by nlinarith
  have hh := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (1+|(r.1 : ℝ)|)*(1+|(r.2 : ℝ)|)) hm (by norm_num : -(3/2 : ℝ) ≤ 0)
  rw [Real.mul_rpow (by norm_num : 0 ≤ (4:ℝ)) hq0,
    Real.mul_rpow (by positivity : 0 ≤ 1+|(r.1 : ℝ)|) (by positivity : 0 ≤ 1+|(r.2 : ℝ)|)] at hh
  have hfour : (4:ℝ) ^ (-(3/2 : ℝ)) = 1/8 := by
    rw [Real.rpow_neg (by norm_num : 0 ≤ (4:ℝ)), Real.rpow_div_two_eq_sqrt 3 (by norm_num : 0 ≤ (4:ℝ))]
    have hs4 : Real.sqrt (4:ℝ) = 2 := by
      have h := Real.sq_sqrt (by norm_num : 0 ≤ (4:ℝ))
      nlinarith [Real.sqrt_nonneg (4:ℝ)]
    rw [hs4]
    norm_num [show (3:ℝ) = (3:ℕ) by norm_num, Real.rpow_natCast]
  rw [hfour] at hh
  unfold tp10_axisMajor
  have he : latticeWeight r = rowSquare r ^ (-(3/2 : ℝ)) := by
    unfold latticeWeight
    rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq0,
      ← Real.rpow_neg hq0]
    congr 1
    norm_num
  change latticeWeight r ≤ _
  rw [he]
  linarith

theorem tp10_lattice_summable : Summable latticeWeight := by
  exact Summable.of_nonneg_of_le (fun r => by unfold latticeWeight; positivity)
    tp10_lattice_major_bound (tp10_product_major_summable.mul_left 8)

end
end Wariorge.BalancedPoincare

namespace Wariorge.BalancedPoincare
noncomputable section

theorem tp10_classical_coset_rules (ι : Type*) : ClassicalCosetRules ι := by
  refine ⟨tp10_lattice_summable, ?_, ?_⟩
  · intro r hr
    exact tp10_lattice_summable.comp_injective hr
  · intro e f hf
    exact e.tsum_eq f

end
end Wariorge.BalancedPoincare

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open Wariorge.CellMeasure Wariorge.CellResponse Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.BalancedPoincare Wariorge.SpinfulSpectralTests

theorem tp10_quantile_poincare_convergence_coset {ι : Type*}
    (G : CosetGeometry ι)
    (P : HalfLineDensity) (hr : ReciprocalLocal P) (n : ℕ) (j : ℤ) :
    ∃ σ : CompactIntegral, Balanced σ ∧
      (∀ f : ℝ → ℝ, σ.eval f = signedIntegral (cellSigned (quantileCell P hr n)) f) ∧
      (∀ t : Torus, Summable (fun i => ‖cosetTerm G σ j t i‖)) ∧
      (∀ t : Torus, Summable (cosetTerm G σ j t)) :=
  tp10_quantile_poincare_convergence_exp G (tp10_classical_coset_rules ι) P hr n j

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open Wariorge.CellMeasure Wariorge.CellResponse Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.BalancedPoincare Wariorge.SpinfulSpectralTests

def tp10_physical_energy (j : ℤ) (u : ℝ) : ℝ := |(j : ℝ)| + u^2

theorem tp10_physical_energy_cont (j : ℤ) : Continuous (tp10_physical_energy j) := by
  unfold tp10_physical_energy
  fun_prop

def tp10_energy_atom (P : HalfLineDensity) (hr : ReciprocalLocal P) (n : ℕ) (j : ℤ) :
    Measure ℝ := Measure.map (tp10_physical_energy j) (Measure.dirac (barycenter P hr n))

def tp10_energy_removed (P : HalfLineDensity) (hr : ReciprocalLocal P) (n : ℕ) (j : ℤ) :
    Measure ℝ := Measure.map (tp10_physical_energy j) (quantileCell P hr n).measure

theorem tp10_energy_defect_pairing (P : HalfLineDensity) (hr : ReciprocalLocal P)
    (n : ℕ) (j : ℤ) (f : ℝ → ℝ) (hf : Continuous f) :
    signedEval (tp10_energy_atom P hr n j) (tp10_energy_removed P hr n j) f =
      signedIntegral (cellSigned (quantileCell P hr n)) (fun u => f (tp10_physical_energy j u)) := by
  obtain ⟨hm, hz, hi, he⟩ := tp10_quantile_balanced_pair P hr n
  unfold signedEval tp10_energy_atom tp10_energy_removed
  rw [integral_map (tp10_physical_energy_cont j).measurable.aemeasurable hf.aestronglyMeasurable,
      integral_map (tp10_physical_energy_cont j).measurable.aemeasurable hf.aestronglyMeasurable]
  exact (he _).symm

theorem tp10_energy_defect_balanced (P : HalfLineDensity) (hr : ReciprocalLocal P)
    (n : ℕ) (j : ℤ) :
    (tp10_energy_atom P hr n j).real univ = (tp10_energy_removed P hr n j).real univ := by
  obtain ⟨hm, hz, hi, he⟩ := tp10_quantile_balanced_pair P hr n
  unfold tp10_energy_atom tp10_energy_removed Measure.real
  rw [Measure.map_apply (tp10_physical_energy_cont j).measurable MeasurableSet.univ,
      Measure.map_apply (tp10_physical_energy_cont j).measurable MeasurableSet.univ]
  simpa only [preimage_univ, Measure.real] using hm

theorem tp10_energy_defect_thermal (P : HalfLineDensity) (hr : ReciprocalLocal P)
    (n : ℕ) (j : ℤ) (y : ℝ) :
    signedEval (tp10_energy_atom P hr n j) (tp10_energy_removed P hr n j) (expReading y) =
      signedIntegral (cellSigned (quantileCell P hr n))
        (fun u => Real.exp (-2*Real.pi*y*(|(j : ℝ)|+u^2))) :=
  tp10_energy_defect_pairing P hr n j (expReading y) (exp_reading_cont y)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open Wariorge.CellMeasure Wariorge.CellResponse Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.BalancedPoincare Wariorge.SpinfulSpectralTests

theorem tp10_energy_map_support (p : Measure ℝ) (j : ℤ) (Z : ℝ)
    (hZ : 0 ≤ Z) (hp : ∀ᵐ u ∂p, |u| ≤ Z) :
    ∀ᵐ E ∂Measure.map (tp10_physical_energy j) p, |E| ≤ |(j : ℝ)| + Z^2 := by
  apply (ae_map_iff (tp10_physical_energy_cont j).measurable.aemeasurable
    (measurableSet_le measurable_id.abs measurable_const)).2
  filter_upwards [hp] with u hu
  change |tp10_physical_energy j u| ≤ |(j : ℝ)| + Z^2
  unfold tp10_physical_energy
  rw [abs_of_nonneg (by positivity : 0 ≤ |(j : ℝ)| + u^2)]
  have h := abs_le.mp hu
  have hsum : 0 ≤ Z + u := by linarith [h.1]
  nlinarith [mul_nonneg (sub_nonneg.mpr h.2) hsum]

theorem tp10_energy_compact_convergence {ι : Type*} (G : CosetGeometry ι)
    (P : HalfLineDensity) (hr : ReciprocalLocal P) (n : ℕ) (j : ℤ) :
    ∃ σ : CompactIntegral, Balanced σ ∧
      (∀ f : ℝ → ℝ, Continuous f →
        σ.eval f = signedIntegral (cellSigned (quantileCell P hr n))
          (fun u => f (tp10_physical_energy j u))) ∧
      (∀ t : Torus, Summable (fun i => ‖cosetTerm G σ j t i‖)) ∧
      (∀ t : Torus, Summable (cosetTerm G σ j t)) := by
  obtain ⟨hm, ⟨Z,hZ,hp,hq⟩, hi, he⟩ := tp10_quantile_balanced_pair P hr n
  let p := tp10_energy_atom P hr n j
  let q := tp10_energy_removed P hr n j
  haveI : IsFiniteMeasure p := by dsimp [p, tp10_energy_atom]; infer_instance
  haveI : IsFiniteMeasure q := by dsimp [q, tp10_energy_removed]; infer_instance
  let B := |(j : ℝ)| + Z^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hp' : ∀ᵐ E ∂p, |E| ≤ B := tp10_energy_map_support _ j Z hZ hp
  have hq' : ∀ᵐ E ∂q, |E| ≤ B := tp10_energy_map_support _ j Z hZ hq
  have hi' : ∀ f : ℝ → ℝ, Continuous f → Integrable f p ∧ Integrable f q := by
    intro f hf
    have hh := hi (fun u => f (tp10_physical_energy j u)) (hf.comp (tp10_physical_energy_cont j))
    constructor
    · exact (integrable_map_measure hf.aestronglyMeasurable
        (tp10_physical_energy_cont j).measurable.aemeasurable).2 hh.1
    · exact (integrable_map_measure hf.aestronglyMeasurable
        (tp10_physical_energy_cont j).measurable.aemeasurable).2 hh.2
  let σ := fromMeasures p q B hB hp' hq' hi'
  have hb : Balanced σ := equal_mass_balanced p q B hB hp' hq' hi'
    (tp10_energy_defect_balanced P hr n j)
  refine ⟨σ,hb,?_,?_,?_⟩
  · intro f hf
    exact tp10_energy_defect_pairing P hr n j f hf
  · intro t
    exact coset_abs_summable tp10_exp_remainder_proved G (tp10_classical_coset_rules ι) σ j t
  · intro t
    exact coset_summable tp10_exp_remainder_proved G (tp10_classical_coset_rules ι) σ j t

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

-- Proposition 2.1: fixed point, sharp perturbation bound, discrete atoms.
-- The fixed point principle is granted only on the certified domain.
theorem proposition_2_1_fixedpoint
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (schauder : let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) → ∃ f, T f = f) :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
    ∃ (T : region μ → region μ) (f : region μ),
      (∀ v : region μ, (fun z => (T v).val z) =ᵐ[μ] responseFunction μ D K v) ∧
      T f = f ∧
      (∀ j, ∀ᵐ u ∂μh, P.p0 j u - (A.p f j).p u +
        P.W j u * responseFunction μ D K f (j,u) = 0) ∧
      (∀ j, ∀ᵐ u ∂μh, |(A.p f j).p u - P.p0 j u| ≤
        (K.C/8)*(∑' i, budget A i)*P.W j u) ∧
      (∀ z : ℤ × ℕ, 0 < barycenter (A.p f z.1) (A.local_rec f z.1) z.2) ∧
      Function.Injective (fun z : ℤ × ℕ =>
        (z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)) ∧
      (∀ R : ℝ, {z : ℤ × ℕ | rowEnergy (A.p f z.1) (A.local_rec f z.1)
        (z.1 : ℝ) z.2 ≤ R}.Finite) := by
  dsimp only
  let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
  let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
  let D := normalizedInputs μ ha P
  let A := band D
  obtain ⟨T,f,hT,hf,hcancel⟩ := tp10_common_fixedpoint P
    (fun j => |(j : ℝ)|) 1 hw hs K hb schauder
  refine ⟨T,f,hT,hf,hcancel,?_,?_,?_,?_⟩
  · intro j
    filter_upwards [hcancel j, P.positive j,
      exact_budget D K j] with u hc hp he
    have hh := (Wariorge.ResponseContinuityAssembly.signed_sum_abs_bound _ (he f).1).trans (he f).2
    have hr : (A.p f j).p u - P.p0 j u =
      P.W j u * responseFunction μ D K f (j,u) := by linarith
    rw [hr, abs_mul, abs_of_nonneg hp.1.le, mul_comm (P.W j u)]
    exact mul_le_mul_of_nonneg_right hh hp.1.le
  · exact tp10_atom_positive _ f
  · exact tp10_atom_injective _ f
  · exact tp09_integer_spin_bounded_atoms _ f

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

-- Proposition 2.1: fixed point, sharp perturbation bound, discrete atoms.
-- The fixed point principle is granted only on the certified domain.
set_option maxHeartbeats 4000000 in
theorem proposition_2_1_thermal
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hq : ∀ b : ℝ, 0 < b → ∀ j : ℤ, IntegrableOn
      (fun u => (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2))) (Ici 0) volume)
    (ht : ∀ b : ℝ, 0 < b → Summable (fun j : ℤ =>
      ∫ u in Ioi (0 : ℝ), (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2)) ∂volume))
    (schauder : let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) → ∃ f, T f = f) :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
    ∃ (T : region μ → region μ) (f : region μ),
      (∀ v : region μ, (fun z => (T v).val z) =ᵐ[μ] responseFunction μ D K v) ∧
      T f = f ∧
      (∀ j, ∀ᵐ u ∂μh, P.p0 j u - (A.p f j).p u +
        P.W j u * responseFunction μ D K f (j,u) = 0) ∧
      (∀ j, ∀ᵐ u ∂μh, |(A.p f j).p u - P.p0 j u| ≤
        (K.C/8)*(∑' i, budget A i)*P.W j u) ∧
      (∀ z : ℤ × ℕ, 0 < barycenter (A.p f z.1) (A.local_rec f z.1) z.2) ∧
      Function.Injective (fun z : ℤ × ℕ =>
        (z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)) ∧
      (∀ R : ℝ, {z : ℤ × ℕ | rowEnergy (A.p f z.1) (A.local_rec f z.1)
        (z.1 : ℝ) z.2 ≤ R}.Finite) ∧
      (∀ b : ℝ, 0 < b → Summable (fun z : ℤ × ℕ =>
        atomWeight A f (fun j => (j : ℝ)) b z.1 z.2)) := by
  dsimp only
  let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
  let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
  let D := normalizedInputs μ ha P
  let A := band D
  obtain ⟨T,f,hT,hf,hc,hbound,hpos,hinj,hfin⟩ :=
    proposition_2_1_fixedpoint P K hw hs hb schauder
  refine ⟨T,f,hT,hf,hc,hbound,hpos,hinj,hfin,?_⟩
  intro b hbp
  have hhalf : 0 < b/2 := by linarith
  have hq' : ∀ j, IntegrableOn (fun u => A.q j u *
      Real.exp (-(b/2)*(|((j : ℤ) : ℝ)|+u^2))) (Ici 0) volume :=
    hq (b/2) hhalf
  have ht' : Summable (thermalEnvelope A (fun j : ℤ => (j : ℝ)) (b/2)) :=
    ht (b/2) hhalf
  exact (atoms_global_thermal A f (fun j : ℤ => (j : ℝ)) b hbp.le hq' ht').1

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
set_option maxHeartbeats 4000000 in
theorem proposition_2_1_signed
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hq : ∀ b : ℝ, 0 < b → ∀ j : ℤ, IntegrableOn
      (fun u => (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2))) (Ici 0) volume)
    (ht : ∀ b : ℝ, 0 < b → Summable (fun j : ℤ =>
      ∫ u in Ioi (0 : ℝ), (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2)) ∂volume))
    (seed : ℤ → Measure ℝ)
    (schauder : let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) → ∃ f, T f = f) :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
    ∃ (T : region μ → region μ) (f : region μ),
      (∀ v : region μ, (fun z => (T v).val z) =ᵐ[μ] responseFunction μ D K v) ∧
      T f = f ∧
      (∀ j, ∀ᵐ u ∂μh, P.p0 j u - (A.p f j).p u +
        P.W j u * responseFunction μ D K f (j,u) = 0) ∧
      (∀ j, ∀ᵐ u ∂μh, |(A.p f j).p u - P.p0 j u| ≤
        (K.C/8)*(∑' i, budget A i)*P.W j u) ∧
      (∀ z : ℤ × ℕ, 0 < barycenter (A.p f z.1) (A.local_rec f z.1) z.2) ∧
      Function.Injective (fun z : ℤ × ℕ =>
        (z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)) ∧
      (∀ R : ℝ, {z : ℤ × ℕ | rowEnergy (A.p f z.1) (A.local_rec f z.1)
        (z.1 : ℝ) z.2 ≤ R}.Finite) ∧
      (∀ b : ℝ, 0 < b → Summable (fun z : ℤ × ℕ =>
        atomWeight A f (fun j => (j : ℝ)) b z.1 z.2)) ∧
      (∀ (b : ℝ), 0 < b → ∀ (k : ℤ → ℝ → ℝ),
        (∀ j, Measurable (k j)) →
        (∀ j u, 0 ≤ u → |k j u| ≤ Real.exp (-b*(|(j : ℝ)|+u^2))) →
        Summable (fun j => ∫ u, k j u ∂seed j) →
        let F : ℤ → ℝ := fun j => ∫ u, k j u ∂seed j
        let B : ℤ → ℝ := fun j => ∫ u, P.p0 j u * k j u ∂μh
        let a : ℤ × ℕ → ℝ := fun z => k z.1 (barycenter (A.p f z.1) (A.local_rec f z.1) z.2)
        let d : ℤ × ℕ → ℝ := fun z => ∫ u, k z.1 u ∂(quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure
        let C : ℤ × (ℤ × ℕ) → ℝ := fun z => ∫ u, P.W z.1 u * k z.1 u *
          term A (positiveWrapper K) f z.1 u z.2 ∂μh
        (tsum (fun j => F j + tsum (fun n : ℕ => a (j,n)))) =
          tsum (fun j => F j + B j) + tsum (tp10_balanced_contribution a d C)) := by
  dsimp only
  let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
  let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
  let D := normalizedInputs μ ha P
  let A := band D
  obtain ⟨T,f,hT,hf,hc,hbound,hpos,hinj,hfin,hthermal⟩ :=
    proposition_2_1_thermal P K hw hs hb hq ht schauder
  refine ⟨T,f,hT,hf,hc,hbound,hpos,hinj,hfin,hthermal,?_⟩
  intro b hbp k hk hkdom hseed
  have hhalf : 0 < b/2 := by linarith
  have ht' : Summable (thermalEnvelope A (fun j : ℤ => (j : ℝ)) b) := ht b hbp
  have hth : Summable (thermalEnvelope A (fun j : ℤ => (j : ℝ)) (b/2)) := ht (b/2) hhalf
  have hb' : (K.C/8)*(∑' i, budget A i) ≤ 1 := hb
  exact tp10_dominated_global_spectral_expansion μ ha P K T hT f hf seed
    (fun j : ℤ => (j : ℝ)) b hbp.le (hq b hbp) ht' (hq (b/2) hhalf) hth k hk hkdom hseed hb'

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
set_option maxHeartbeats 4000000 in
theorem proposition_2_1_modular_components
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hq : ∀ b : ℝ, 0 < b → ∀ j : ℤ, IntegrableOn
      (fun u => (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2))) (Ici 0) volume)
    (ht : ∀ b : ℝ, 0 < b → Summable (fun j : ℤ =>
      ∫ u in Ioi (0 : ℝ), (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2)) ∂volume))
    (seed : ℤ → Measure ℝ)
    (schauder : let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) → ∃ f, T f = f)

    {U G : Type*} (act : G → U → U)
    (b : U → ℝ) (k : Bool → U → ℤ → ℝ → ℝ)
    (hbp : ∀ t, 0 < b t)
    (hk : ∀ e t j, Measurable (k e t j))
    (hd : ∀ e t j u, 0 ≤ u → |k e t j u| ≤ Real.exp (-b t*(|(j : ℝ)|+u^2)))
    (hseed : ∀ e t, Summable (fun j => ∫ u, k e t j u ∂seed j))
    (hbackground : ∀ e g t,
      tsum (fun j => (∫ u, k e (act g t) j u ∂seed j) + (∫ u, P.p0 j u * k e (act g t) j u ∂μh)) =
      tsum (fun j => (∫ u, k e t j u ∂seed j) + (∫ u, P.p0 j u * k e t j u ∂μh)))
    (hrestore :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
      ∀ (f : region μ) e g t,
        let Q := fun t => tsum (tp10_balanced_contribution
          (fun z : ℤ × ℕ => k e t z.1 (barycenter (A.p f z.1) (A.local_rec f z.1) z.2))
          (fun z : ℤ × ℕ => ∫ u, k e t z.1 u ∂(quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure)
          (fun z : ℤ × (ℤ × ℕ) => ∫ u, P.W z.1 u * k e t z.1 u *
            term A (positiveWrapper K) f z.1 u z.2 ∂μh))
        Q (act g t) = Q t) :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
    ∃ (T : region μ → region μ) (f : region μ),
      (∀ v : region μ, (fun z => (T v).val z) =ᵐ[μ] responseFunction μ D K v) ∧
      T f = f ∧
      (∀ j, ∀ᵐ u ∂μh, P.p0 j u - (A.p f j).p u +
        P.W j u * responseFunction μ D K f (j,u) = 0) ∧
      (∀ j, ∀ᵐ u ∂μh, |(A.p f j).p u - P.p0 j u| ≤
        (K.C/8)*(∑' i, budget A i)*P.W j u) ∧
      (∀ z : ℤ × ℕ, 0 < barycenter (A.p f z.1) (A.local_rec f z.1) z.2) ∧
      Function.Injective (fun z : ℤ × ℕ =>
        (z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)) ∧
      (∀ R : ℝ, {z : ℤ × ℕ | rowEnergy (A.p f z.1) (A.local_rec f z.1)
        (z.1 : ℝ) z.2 ≤ R}.Finite) ∧
      (∀ b : ℝ, 0 < b → Summable (fun z : ℤ × ℕ =>
        atomWeight A f (fun j => (j : ℝ)) b z.1 z.2)) ∧
      (∀ e g t,
        tsum (fun j => (∫ u, k e (act g t) j u ∂seed j) +
          tsum (fun n : ℕ => k e (act g t) j (barycenter (A.p f j) (A.local_rec f j) n))) =
        tsum (fun j => (∫ u, k e t j u ∂seed j) +
          tsum (fun n : ℕ => k e t j (barycenter (A.p f j) (A.local_rec f j) n)))) := by
  dsimp only
  obtain ⟨T,f,hT,hf,hc,hbound,hpos,hinj,hfin,hthermal,hexp⟩ :=
    proposition_2_1_signed P K hw hs hb hq ht seed schauder
  refine ⟨T,f,hT,hf,hc,hbound,hpos,hinj,hfin,hthermal,?_⟩
  intro e g t
  rw [hexp (b (act g t)) (hbp _) (k e (act g t)) (hk _ _) (hd _ _) (hseed _ _),
      hexp (b t) (hbp _) (k e t) (hk _ _) (hd _ _) (hseed _ _)]
  rw [hbackground e g t]
  have hr := hrestore f e g t
  dsimp only at hr
  rw [hr]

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
set_option maxHeartbeats 4000000 in
theorem proposition_2_1_complex_components
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hq : ∀ b : ℝ, 0 < b → ∀ j : ℤ, IntegrableOn
      (fun u => (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2))) (Ici 0) volume)
    (ht : ∀ b : ℝ, 0 < b → Summable (fun j : ℤ =>
      ∫ u in Ioi (0 : ℝ), (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2)) ∂volume))
    (seed : ℤ → Measure ℝ)
    (schauder : let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) → ∃ f, T f = f)

    {U G : Type*} (act : G → U → U)
    (b : U → ℝ) (k : Bool → U → ℤ → ℝ → ℝ)
    (hbp : ∀ t, 0 < b t)
    (hk : ∀ e t j, Measurable (k e t j))
    (hd : ∀ e t j u, 0 ≤ u → |k e t j u| ≤ Real.exp (-b t*(|(j : ℝ)|+u^2)))
    (hseed : ∀ e t, Summable (fun j => ∫ u, k e t j u ∂seed j))
    (hbackground : ∀ e g t,
      tsum (fun j => (∫ u, k e (act g t) j u ∂seed j) + (∫ u, P.p0 j u * k e (act g t) j u ∂μh)) =
      tsum (fun j => (∫ u, k e t j u ∂seed j) + (∫ u, P.p0 j u * k e t j u ∂μh)))
    (hrestore :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
      ∀ (f : region μ) e g t,
        let Q := fun t => tsum (tp10_balanced_contribution
          (fun z : ℤ × ℕ => k e t z.1 (barycenter (A.p f z.1) (A.local_rec f z.1) z.2))
          (fun z : ℤ × ℕ => ∫ u, k e t z.1 u ∂(quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure)
          (fun z : ℤ × (ℤ × ℕ) => ∫ u, P.W z.1 u * k e t z.1 u *
            term A (positiveWrapper K) f z.1 u z.2 ∂μh))
        Q (act g t) = Q t) :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
    ∃ (T : region μ → region μ) (f : region μ),
      (∀ v : region μ, (fun z => (T v).val z) =ᵐ[μ] responseFunction μ D K v) ∧
      T f = f ∧
      (∀ j, ∀ᵐ u ∂μh, P.p0 j u - (A.p f j).p u +
        P.W j u * responseFunction μ D K f (j,u) = 0) ∧
      (∀ j, ∀ᵐ u ∂μh, |(A.p f j).p u - P.p0 j u| ≤
        (K.C/8)*(∑' i, budget A i)*P.W j u) ∧
      (∀ z : ℤ × ℕ, 0 < barycenter (A.p f z.1) (A.local_rec f z.1) z.2) ∧
      Function.Injective (fun z : ℤ × ℕ =>
        (z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)) ∧
      (∀ R : ℝ, {z : ℤ × ℕ | rowEnergy (A.p f z.1) (A.local_rec f z.1)
        (z.1 : ℝ) z.2 ≤ R}.Finite) ∧
      (∀ b : ℝ, 0 < b → Summable (fun z : ℤ × ℕ =>
        atomWeight A f (fun j => (j : ℝ)) b z.1 z.2)) ∧
      (∀ g t,
        let Z := fun t => Complex.mk
          (tsum (fun j => (∫ u, k false t j u ∂seed j) +
            tsum (fun n : ℕ => k false t j (barycenter (A.p f j) (A.local_rec f j) n))))
          (tsum (fun j => (∫ u, k true t j u ∂seed j) +
            tsum (fun n : ℕ => k true t j (barycenter (A.p f j) (A.local_rec f j) n))))
        Z (act g t) = Z t) := by
  dsimp only
  obtain ⟨T,f,hT,hf,hc,hbound,hpos,hinj,hfin,hthermal,hinv⟩ :=
    proposition_2_1_modular_components P K hw hs hb hq ht seed schauder
      act b k hbp hk hd hseed hbackground hrestore
  refine ⟨T,f,hT,hf,hc,hbound,hpos,hinj,hfin,hthermal,?_⟩
  intro g t
  exact congrArg₂ Complex.mk (hinv false g t) (hinv true g t)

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
def tp12_partition_probe (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) (j : ℤ) (u : ℝ) : ℝ :=
  Real.exp (-(2 * Real.pi * t.val.2) * (|(j : ℝ)| + u^2)) *
    (if e then Real.sin (2 * Real.pi * (j : ℝ) * t.val.1)
     else Real.cos (2 * Real.pi * (j : ℝ) * t.val.1))

theorem tp12_partition_probe_measurable (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) (j : ℤ) :
    Measurable (tp12_partition_probe e t j) := by
  unfold tp12_partition_probe
  fun_prop

theorem tp12_partition_probe_bound (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) (j : ℤ) (u : ℝ) :
    |tp12_partition_probe e t j u| ≤ Real.exp (-(2 * Real.pi * t.val.2) * (|(j : ℝ)| + u^2)) := by
  unfold tp12_partition_probe
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hh : |(if e then Real.sin (2 * Real.pi * (j : ℝ) * t.val.1)
     else Real.cos (2 * Real.pi * (j : ℝ) * t.val.1))| ≤ 1 := by
    cases e <;> simp [Real.abs_sin_le_one, Real.abs_cos_le_one]
  nlinarith [Real.exp_pos (-(2 * Real.pi * t.val.2) * (|(j : ℝ)| + u^2))]

set_option maxHeartbeats 4000000 in
theorem proposition_2_1_physical_partition
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hq : ∀ b : ℝ, 0 < b → ∀ j : ℤ, IntegrableOn
      (fun u => (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2))) (Ici 0) volume)
    (ht : ∀ b : ℝ, 0 < b → Summable (fun j : ℤ =>
      ∫ u in Ioi (0 : ℝ), (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2)) ∂volume))
    (seed : ℤ → Measure ℝ)
    (schauder : let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) → ∃ f, T f = f)

    {G : Type*} (act : G → {t : ℝ × ℝ // 0 < t.2} → {t : ℝ × ℝ // 0 < t.2})
    (hseed : ∀ e t, Summable (fun j => ∫ u, tp12_partition_probe e t j u ∂seed j))
    (hbackground : ∀ e g t,
      tsum (fun j => (∫ u, tp12_partition_probe e (act g t) j u ∂seed j) + (∫ u, P.p0 j u * tp12_partition_probe e (act g t) j u ∂μh)) =
      tsum (fun j => (∫ u, tp12_partition_probe e t j u ∂seed j) + (∫ u, P.p0 j u * tp12_partition_probe e t j u ∂μh)))
    (hrestore :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
      ∀ (f : region μ) e g t,
        let Q := fun t => tsum (tp10_balanced_contribution
          (fun z : ℤ × ℕ => tp12_partition_probe e t z.1 (barycenter (A.p f z.1) (A.local_rec f z.1) z.2))
          (fun z : ℤ × ℕ => ∫ u, tp12_partition_probe e t z.1 u ∂(quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure)
          (fun z : ℤ × (ℤ × ℕ) => ∫ u, P.W z.1 u * tp12_partition_probe e t z.1 u *
            term A (positiveWrapper K) f z.1 u z.2 ∂μh))
        Q (act g t) = Q t) :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
    ∃ (T : region μ → region μ) (f : region μ),
      (∀ v : region μ, (fun z => (T v).val z) =ᵐ[μ] responseFunction μ D K v) ∧
      T f = f ∧
      (∀ j, ∀ᵐ u ∂μh, P.p0 j u - (A.p f j).p u +
        P.W j u * responseFunction μ D K f (j,u) = 0) ∧
      (∀ j, ∀ᵐ u ∂μh, |(A.p f j).p u - P.p0 j u| ≤
        (K.C/8)*(∑' i, budget A i)*P.W j u) ∧
      (∀ z : ℤ × ℕ, 0 < barycenter (A.p f z.1) (A.local_rec f z.1) z.2) ∧
      Function.Injective (fun z : ℤ × ℕ =>
        (z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)) ∧
      (∀ R : ℝ, {z : ℤ × ℕ | rowEnergy (A.p f z.1) (A.local_rec f z.1)
        (z.1 : ℝ) z.2 ≤ R}.Finite) ∧
      (∀ b : ℝ, 0 < b → Summable (fun z : ℤ × ℕ =>
        atomWeight A f (fun j => (j : ℝ)) b z.1 z.2)) ∧
      (∀ g t,
        let Z := fun t => Complex.mk
          (tsum (fun j => (∫ u, tp12_partition_probe false t j u ∂seed j) +
            tsum (fun n : ℕ => tp12_partition_probe false t j (barycenter (A.p f j) (A.local_rec f j) n))))
          (tsum (fun j => (∫ u, tp12_partition_probe true t j u ∂seed j) +
            tsum (fun n : ℕ => tp12_partition_probe true t j (barycenter (A.p f j) (A.local_rec f j) n))))
        Z (act g t) = Z t) := by
  exact proposition_2_1_complex_components P K hw hs hb hq ht seed schauder
    act (fun t => 2 * Real.pi * t.val.2) tp12_partition_probe
    (fun t => mul_pos (mul_pos (by norm_num) Real.pi_pos) t.property)
    tp12_partition_probe_measurable
    (fun e t j u _ => tp12_partition_probe_bound e t j u)
    hseed hbackground hrestore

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
set_option maxHeartbeats 4000000 in
theorem proposition_2_1_cellwise_restoration
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hq : ∀ b : ℝ, 0 < b → ∀ j : ℤ, IntegrableOn
      (fun u => (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2))) (Ici 0) volume)
    (ht : ∀ b : ℝ, 0 < b → Summable (fun j : ℤ =>
      ∫ u in Ioi (0 : ℝ), (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2)) ∂volume))
    (seed : ℤ → Measure ℝ)
    (schauder : let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) → ∃ f, T f = f)

    {G : Type*} (act : G → {t : ℝ × ℝ // 0 < t.2} → {t : ℝ × ℝ // 0 < t.2})
    (hseed : ∀ e t, Summable (fun j => ∫ u, tp12_partition_probe e t j u ∂seed j))
    (hbackground : ∀ e g t,
      tsum (fun j => (∫ u, tp12_partition_probe e (act g t) j u ∂seed j) + (∫ u, P.p0 j u * tp12_partition_probe e (act g t) j u ∂μh)) =
      tsum (fun j => (∫ u, tp12_partition_probe e t j u ∂seed j) + (∫ u, P.p0 j u * tp12_partition_probe e t j u ∂μh)))
    (hrestore :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
      ∀ (f : region μ) e g t (z : ℤ × ℕ),
        let Q := fun t => tp10_balanced_contribution
          (fun z : ℤ × ℕ => tp12_partition_probe e t z.1 (barycenter (A.p f z.1) (A.local_rec f z.1) z.2))
          (fun z : ℤ × ℕ => ∫ u, tp12_partition_probe e t z.1 u ∂(quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure)
          (fun z : ℤ × (ℤ × ℕ) => ∫ u, P.W z.1 u * tp12_partition_probe e t z.1 u *
            term A (positiveWrapper K) f z.1 u z.2 ∂μh) z
        Q (act g t) = Q t) :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
    ∃ (T : region μ → region μ) (f : region μ),
      (∀ v : region μ, (fun z => (T v).val z) =ᵐ[μ] responseFunction μ D K v) ∧
      T f = f ∧
      (∀ j, ∀ᵐ u ∂μh, P.p0 j u - (A.p f j).p u +
        P.W j u * responseFunction μ D K f (j,u) = 0) ∧
      (∀ j, ∀ᵐ u ∂μh, |(A.p f j).p u - P.p0 j u| ≤
        (K.C/8)*(∑' i, budget A i)*P.W j u) ∧
      (∀ z : ℤ × ℕ, 0 < barycenter (A.p f z.1) (A.local_rec f z.1) z.2) ∧
      Function.Injective (fun z : ℤ × ℕ =>
        (z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)) ∧
      (∀ R : ℝ, {z : ℤ × ℕ | rowEnergy (A.p f z.1) (A.local_rec f z.1)
        (z.1 : ℝ) z.2 ≤ R}.Finite) ∧
      (∀ b : ℝ, 0 < b → Summable (fun z : ℤ × ℕ =>
        atomWeight A f (fun j => (j : ℝ)) b z.1 z.2)) ∧
      (∀ g t,
        let Z := fun t => Complex.mk
          (tsum (fun j => (∫ u, tp12_partition_probe false t j u ∂seed j) +
            tsum (fun n : ℕ => tp12_partition_probe false t j (barycenter (A.p f j) (A.local_rec f j) n))))
          (tsum (fun j => (∫ u, tp12_partition_probe true t j u ∂seed j) +
            tsum (fun n : ℕ => tp12_partition_probe true t j (barycenter (A.p f j) (A.local_rec f j) n))))
        Z (act g t) = Z t) := by
  apply proposition_2_1_physical_partition P K hw hs hb hq ht seed schauder act hseed hbackground
  try dsimp only
  intro f e g t
  try dsimp only
  apply tsum_congr
  intro z
  exact hrestore f e g t z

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
set_option maxHeartbeats 4000000 in
theorem proposition_2_1_physical_normalized
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hq : ∀ b : ℝ, 0 < b → ∀ j : ℤ, IntegrableOn
      (fun u => (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2))) (Ici 0) volume)
    (ht : ∀ b : ℝ, 0 < b → Summable (fun j : ℤ =>
      ∫ u in Ioi (0 : ℝ), (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2)) ∂volume))
    (seed : ℤ → Measure ℝ)
    (schauder : let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) → ∃ f, T f = f)

    {G : Type*} (act : G → {t : ℝ × ℝ // 0 < t.2} → {t : ℝ × ℝ // 0 < t.2})
    (hseed : ∀ e t, Summable (fun j => ∫ u, tp12_partition_probe e t j u ∂seed j))
    (hbackground : ∀ e g t,
      Real.sqrt (act g t).val.2 * tsum (fun j => (∫ u, tp12_partition_probe e (act g t) j u ∂seed j) + (∫ u, P.p0 j u * tp12_partition_probe e (act g t) j u ∂μh)) =
      Real.sqrt t.val.2 * tsum (fun j => (∫ u, tp12_partition_probe e t j u ∂seed j) + (∫ u, P.p0 j u * tp12_partition_probe e t j u ∂μh)))
    (hrestore :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
      ∀ (f : region μ) e g t,
        let Q := fun t => tsum (tp10_balanced_contribution
          (fun z : ℤ × ℕ => tp12_partition_probe e t z.1 (barycenter (A.p f z.1) (A.local_rec f z.1) z.2))
          (fun z : ℤ × ℕ => ∫ u, tp12_partition_probe e t z.1 u ∂(quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure)
          (fun z : ℤ × (ℤ × ℕ) => ∫ u, P.W z.1 u * tp12_partition_probe e t z.1 u *
            term A (positiveWrapper K) f z.1 u z.2 ∂μh))
        Real.sqrt (act g t).val.2 * Q (act g t) = Real.sqrt t.val.2 * Q t) :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
    ∃ (T : region μ → region μ) (f : region μ),
      (∀ v : region μ, (fun z => (T v).val z) =ᵐ[μ] responseFunction μ D K v) ∧
      T f = f ∧
      (∀ j, ∀ᵐ u ∂μh, P.p0 j u - (A.p f j).p u +
        P.W j u * responseFunction μ D K f (j,u) = 0) ∧
      (∀ j, ∀ᵐ u ∂μh, |(A.p f j).p u - P.p0 j u| ≤
        (K.C/8)*(∑' i, budget A i)*P.W j u) ∧
      (∀ z : ℤ × ℕ, 0 < barycenter (A.p f z.1) (A.local_rec f z.1) z.2) ∧
      Function.Injective (fun z : ℤ × ℕ =>
        (z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)) ∧
      (∀ R : ℝ, {z : ℤ × ℕ | rowEnergy (A.p f z.1) (A.local_rec f z.1)
        (z.1 : ℝ) z.2 ≤ R}.Finite) ∧
      (∀ b : ℝ, 0 < b → Summable (fun z : ℤ × ℕ =>
        atomWeight A f (fun j => (j : ℝ)) b z.1 z.2)) ∧
      (∀ g t,
        let Z := fun t => Complex.mk
          (Real.sqrt t.val.2 * tsum (fun j => (∫ u, tp12_partition_probe false t j u ∂seed j) +
            tsum (fun n : ℕ => tp12_partition_probe false t j (barycenter (A.p f j) (A.local_rec f j) n))))
          (Real.sqrt t.val.2 * tsum (fun j => (∫ u, tp12_partition_probe true t j u ∂seed j) +
            tsum (fun n : ℕ => tp12_partition_probe true t j (barycenter (A.p f j) (A.local_rec f j) n))))
        Z (act g t) = Z t) := by
  dsimp only
  let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
  let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
    tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
  let D := normalizedInputs μ ha P
  let A := band D
  obtain ⟨T,f,hT,hf,hc,hbound,hpos,hinj,hfin,hthermal,hexp⟩ :=
    proposition_2_1_signed P K hw hs hb hq ht seed schauder
  refine ⟨T,f,hT,hf,hc,hbound,hpos,hinj,hfin,hthermal,?_⟩
  have hExp (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) :
      (tsum (fun j => (∫ u, tp12_partition_probe e t j u ∂seed j) +
        tsum (fun n : ℕ => tp12_partition_probe e t j
          (barycenter (A.p f j) (A.local_rec f j) n)))) =
        tsum (fun j => (∫ u, tp12_partition_probe e t j u ∂seed j) +
          (∫ u, P.p0 j u * tp12_partition_probe e t j u ∂μh)) +
        tsum (tp10_balanced_contribution
          (fun z : ℤ × ℕ => tp12_partition_probe e t z.1
            (barycenter (A.p f z.1) (A.local_rec f z.1) z.2))
          (fun z : ℤ × ℕ => ∫ u, tp12_partition_probe e t z.1 u ∂
            (quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure)
          (fun z : ℤ × (ℤ × ℕ) => ∫ u, P.W z.1 u *
            tp12_partition_probe e t z.1 u *
            term A (positiveWrapper K) f z.1 u z.2 ∂μh)) := by
    exact hexp (2 * Real.pi * t.val.2)
      (mul_pos (mul_pos (by norm_num) Real.pi_pos) t.property)
      (tp12_partition_probe e t)
      (tp12_partition_probe_measurable e t)
      (fun j u _ => tp12_partition_probe_bound e t j u)
      (hseed e t)
  have hcomponent (e : Bool) (g : G) (t : {t : ℝ × ℝ // 0 < t.2}) :
      Real.sqrt (act g t).val.2 *
        tsum (fun j => (∫ u, tp12_partition_probe e (act g t) j u ∂seed j) +
          tsum (fun n : ℕ => tp12_partition_probe e (act g t) j
            (barycenter (A.p f j) (A.local_rec f j) n))) =
      Real.sqrt t.val.2 *
        tsum (fun j => (∫ u, tp12_partition_probe e t j u ∂seed j) +
          tsum (fun n : ℕ => tp12_partition_probe e t j
            (barycenter (A.p f j) (A.local_rec f j) n))) := by
    rw [hExp e (act g t), hExp e t]
    rw [mul_add, mul_add, hbackground e g t]
    have hr := hrestore f e g t
    dsimp only at hr
    rw [hr]
  intro g t
  exact congrArg₂ Complex.mk (hcomponent false g t) (hcomponent true g t)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03
theorem tp11_row_spectral_expansion_generic
    {J : Type*} [MeasurableSpace J] [Countable J]
    (μ : Measure (J × ℝ)) (ha : RowAE μ)
    (P : NormalizedInputs J) (K : Kernels J)
    (T : region μ → region μ)
    (hT : ∀ f : region μ, (fun z => (T f).val z) =ᵐ[μ]
      responseFunction μ (normalizedInputs μ ha P) K f)
    (f : region μ) (hf : T f = f) (j : J)
    (F : ℝ) (k e : ℝ → ℝ)
    (hk : Measurable k)
    (he : Integrable e μh) (he0 : ∀ᵐ u ∂μh, 0 ≤ e u)
    (hdom : ∀ᵐ u ∂μh, |P.W j u * k u| ≤ e u)
    (hb : (K.C / 8) * (∑' i, budget (band (normalizedInputs μ ha P)) i) ≤ 1)
    (hp : Integrable (fun u => ((band (normalizedInputs μ ha P)).p f j).p u * k u) μh)
    (hp0 : Integrable (fun u => P.p0 j u * k u) μh) :
    let A := band (normalizedInputs μ ha P)
    let S := ∑' n : ℕ, k (Wariorge.QuantilePopulation.barycenter (A.p f j) (A.local_rec f j) n)
    F + S =
      F + (∫ u, P.p0 j u * k u ∂μh) + S -
      (∑' n : ℕ, ∫ u, k u ∂(quantileCell (A.p f j) (A.local_rec f j) n).measure) +
      (∑' z : J × ℕ, ∫ u, P.W j u * k u *
        term A (positiveWrapper K) f j u z ∂μh) := by
  dsimp only
  rw [tp10_removed_test_sum
    ((band (normalizedInputs μ ha P)).p f j)
    ((band (normalizedInputs μ ha P)).local_rec f j) k hp]
  rw [tp10_signed_compensation_test μ ha P K T hT f hf j k e hk he he0 hdom hb]
  have hsub :
      (∫ u, k u * (((band (normalizedInputs μ ha P)).p f j).p u -
        P.p0 j u) ∂μh) =
      (∫ u, ((band (normalizedInputs μ ha P)).p f j).p u * k u ∂μh) -
      (∫ u, P.p0 j u * k u ∂μh) := by
    calc
      _ = ∫ u, (((band (normalizedInputs μ ha P)).p f j).p u * k u -
        P.p0 j u * k u) ∂μh := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun u => by ring)
      _ = _ := integral_sub hp hp0
  rw [hsub]
  ring
theorem tp11_dominated_global_spectral_expansion_generic
    {J : Type*} [MeasurableSpace J] [Countable J]
    (μ : Measure (J × ℝ)) (ha : RowAE μ)
    (P : NormalizedInputs J) (K : Kernels J)
    (T : region μ → region μ)
    (hT : ∀ f : region μ, (fun z => (T f).val z) =ᵐ[μ]
      responseFunction μ (normalizedInputs μ ha P) K f)
    (f : region μ) (hf : T f = f)
    (F : J → ℝ) (spin : J → ℝ) (β : ℝ)
    (hβ : 0 ≤ β)
    (hq : ∀ j, IntegrableOn (fun u => (P.p0 j u + P.W j u) *
      Real.exp (-β*(|spin j|+u^2))) (Ici 0) volume)
    (hs : Summable (thermalEnvelope (band (normalizedInputs μ ha P)) spin β))
    (hqhalf : ∀ j, IntegrableOn (fun u => (P.p0 j u + P.W j u) *
      Real.exp (-(β/2)*(|spin j|+u^2))) (Ici 0) volume)
    (hshalf : Summable (thermalEnvelope (band (normalizedInputs μ ha P)) spin (β/2)))
    (k : J → ℝ → ℝ) (hk : ∀ j, Measurable (k j))
    (hkdom : ∀ j u, 0 ≤ u → |k j u| ≤ Real.exp (-β*(|spin j|+u^2)))
    (hseed : Summable F)
    (hb : (K.C / 8) * (tsum (fun i => budget (band (normalizedInputs μ ha P)) i)) ≤ 1) :
    let A := band (normalizedInputs μ ha P)
    let B : J → ℝ := fun j => ∫ u, P.p0 j u * k j u ∂μh
    let a : J × ℕ → ℝ := fun z => k z.1 (Wariorge.QuantilePopulation.barycenter
      (A.p f z.1) (A.local_rec f z.1) z.2)
    let d : J × ℕ → ℝ := fun z => ∫ u, k z.1 u ∂(quantileCell
      (A.p f z.1) (A.local_rec f z.1) z.2).measure
    let C : J × (J × ℕ) → ℝ := fun z => ∫ u, P.W z.1 u * k z.1 u *
      term A (positiveWrapper K) f z.1 u z.2 ∂μh
    (tsum (fun j => F j + tsum (fun n : ℕ => a (j,n)))) =
      tsum (fun j => F j + B j) + tsum (tp10_balanced_contribution a d C) := by
  dsimp only
  let D := normalizedInputs μ ha P
  let A := band D
  let e : J → ℝ → ℝ := fun j u => (P.p0 j u + P.W j u) * Real.exp (-β*(|spin j|+u^2))
  have he (j : J) : Integrable (e j) μh := hq j
  have he0 (j : J) : ∀ᵐ u ∂μh, 0 ≤ e j u := by
    filter_upwards [P.positive j] with u hu
    exact mul_nonneg (by linarith [hu.1,hu.2]) (Real.exp_pos _).le
  have hu0 (j : J) : ∀ᵐ u ∂μh, 0 ≤ u := ae_restrict_mem measurableSet_Ici
  have hdom (j : J) : ∀ᵐ u ∂μh, |P.W j u * k j u| ≤ e j u := by
    filter_upwards [P.positive j, hu0 j] with u hu h0
    rw [abs_mul, abs_of_nonneg hu.1.le]
    exact (mul_le_mul_of_nonneg_left (hkdom j u h0) hu.1.le).trans
      (mul_le_mul_of_nonneg_right (by linarith [hu.1,hu.2]) (Real.exp_pos _).le)
  have heq (j : J) : (∫ u, e j u ∂μh) = thermalEnvelope A spin β j := by
    unfold thermalEnvelope
    exact integral_Ici_eq_integral_Ioi
  have hes : Summable (fun j => ∫ u, e j u ∂μh) := by
    simpa only [heq] using hs
  have hp0 (j : J) : Integrable (fun u => P.p0 j u * k j u) μh := by
    apply (he j).mono' ((P.p0meas j).mul (hk j)).aestronglyMeasurable
    filter_upwards [P.positive j, hu0 j] with u hu h0
    have hp : 0 ≤ P.p0 j u := by linarith [hu.1,hu.2]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_left (hkdom j u h0) hp).trans
      (mul_le_mul_of_nonneg_right (by linarith [hu.1]) (Real.exp_pos _).le)
  have hBsabs : Summable (fun j => |∫ u, P.p0 j u * k j u ∂μh|) := by
    apply Summable.of_nonneg_of_le (fun j => abs_nonneg _) _ hes
    intro j
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono_ae (hp0 j).norm (he j)
    filter_upwards [P.positive j, hu0 j] with u hu h0
    have hp : 0 ≤ P.p0 j u := by linarith [hu.1,hu.2]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_left (hkdom j u h0) hp).trans
      (mul_le_mul_of_nonneg_right (by linarith [hu.1]) (Real.exp_pos _).le)
  have hBs : Summable (fun j => ∫ u, P.p0 j u * k j u ∂μh) := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs] using hBsabs
  have hat := tp10_spinful_atomic_test_summability D f spin β hβ hqhalf hshalf k hkdom
  have hdt := tp10_spinful_removed_test_summability D f spin β hq hs k hk hkdom
  have hp (j : J) : Integrable (fun u => (A.p f j).p u * k j u) μh := by
    apply (thermal_density_integrable A f spin β j (hq j)).mono'
      ((A.measurable_p f j).mul (hk j)).aestronglyMeasurable
    filter_upwards [A.upper_envelope f j, hu0 j] with u hu h0
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hu.1]
    exact mul_le_mul_of_nonneg_left (hkdom j u h0) hu.1
  apply tp10_global_spectral_expansion
    F
    (fun j : J => ∫ u, P.p0 j u * k j u ∂μh)
    (fun z : J × ℕ => k z.1 (Wariorge.QuantilePopulation.barycenter
      (A.p f z.1) (A.local_rec f z.1) z.2))
    (fun z : J × ℕ => ∫ u, k z.1 u ∂(quantileCell
      (A.p f z.1) (A.local_rec f z.1) z.2).measure)
    (fun z : J × (J × ℕ) => ∫ u, P.W z.1 u * k z.1 u *
      term A (positiveWrapper K) f z.1 u z.2 ∂μh)
  · exact hseed.add hBs
  · exact hat
  · exact hdt
  · exact tp10_signed_global_compensation_summable D K f P.W k e P.Wmeas hk he he0 hdom hes hb
  · intro j
    exact tp11_row_spectral_expansion_generic μ ha P K T hT f hf j (F j) (k j) (e j)
      (hk j) (he j) (he0 j) (hdom j) hb
      (hp j) (hp0 j)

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

structure TP11SignedDiscrete where
  energy : ℤ × ℕ → ℝ
  mass : ℤ × ℕ → ℝ
  thermal : ∀ b : ℝ, 0 < b →
    Summable (fun z : ℤ × ℕ => |mass z| * Real.exp (-b * energy z))

def tp11_fixed_probe (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2})
    (j : ℤ) (energy : ℝ) : ℝ :=
  Real.exp (-(2 * Real.pi * t.val.2) * energy) *
    (if e then Real.sin (2 * Real.pi * (j : ℝ) * t.val.1)
     else Real.cos (2 * Real.pi * (j : ℝ) * t.val.1))

noncomputable def tp11_fixed_signed_row (S : TP11SignedDiscrete)
    (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) (j : ℤ) : ℝ :=
  ∑' n : ℕ, S.mass (j,n) * tp11_fixed_probe e t j (S.energy (j,n))

theorem tp11_fixed_probe_bound (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2})
    (j : ℤ) (E : ℝ) :
    |tp11_fixed_probe e t j E| ≤ Real.exp (-(2 * Real.pi * t.val.2) * E) := by
  unfold tp11_fixed_probe
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hh : |(if e then Real.sin (2 * Real.pi * (j : ℝ) * t.val.1)
     else Real.cos (2 * Real.pi * (j : ℝ) * t.val.1))| ≤ 1 := by
    cases e <;> simp [Real.abs_sin_le_one, Real.abs_cos_le_one]
  nlinarith [Real.exp_pos (-(2 * Real.pi * t.val.2) * E)]

theorem tp11_fixed_signed_summable (S : TP11SignedDiscrete)
    (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) :
    Summable (fun j : ℤ => tp11_fixed_signed_row S e t j) := by
  have hb : 0 < 2 * Real.pi * t.val.2 :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) t.property
  have habs := S.thermal (2 * Real.pi * t.val.2) hb
  have hfull : Summable (fun z : ℤ × ℕ =>
      S.mass z * tp11_fixed_probe e t z.1 (S.energy z)) := by
    apply Summable.of_norm_bounded _ habs
    intro z
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (tp11_fixed_probe_bound e t z.1 (S.energy z)) (abs_nonneg _)
  simpa only [tp11_fixed_signed_row] using hfull.prod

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
set_option maxHeartbeats 4000000 in
theorem proposition_2_1_signed_discrete_normalized
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hq : ∀ b : ℝ, 0 < b → ∀ j : ℤ, IntegrableOn
      (fun u => (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2))) (Ici 0) volume)
    (ht : ∀ b : ℝ, 0 < b → Summable (fun j : ℤ =>
      ∫ u in Ioi (0 : ℝ), (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2)) ∂volume))
    (S : TP11SignedDiscrete)
    (schauder : let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) → ∃ f, T f = f)

    {G : Type*} (act : G → {t : ℝ × ℝ // 0 < t.2} → {t : ℝ × ℝ // 0 < t.2})
    (hbackground : ∀ e g t,
      Real.sqrt (act g t).val.2 * tsum (fun j => (tp11_fixed_signed_row S e (act g t) j) + (∫ u, P.p0 j u * tp12_partition_probe e (act g t) j u ∂μh)) =
      Real.sqrt t.val.2 * tsum (fun j => (tp11_fixed_signed_row S e t j) + (∫ u, P.p0 j u * tp12_partition_probe e t j u ∂μh)))
    (hrestore :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
      ∀ (f : region μ) e g t,
        let Q := fun t => tsum (tp10_balanced_contribution
          (fun z : ℤ × ℕ => tp12_partition_probe e t z.1 (barycenter (A.p f z.1) (A.local_rec f z.1) z.2))
          (fun z : ℤ × ℕ => ∫ u, tp12_partition_probe e t z.1 u ∂(quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure)
          (fun z : ℤ × (ℤ × ℕ) => ∫ u, P.W z.1 u * tp12_partition_probe e t z.1 u *
            term A (positiveWrapper K) f z.1 u z.2 ∂μh))
        Real.sqrt (act g t).val.2 * Q (act g t) = Real.sqrt t.val.2 * Q t) :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
    ∃ (T : region μ → region μ) (f : region μ),
      (∀ v : region μ, (fun z => (T v).val z) =ᵐ[μ] responseFunction μ D K v) ∧
      T f = f ∧
      (∀ j, ∀ᵐ u ∂μh, P.p0 j u - (A.p f j).p u +
        P.W j u * responseFunction μ D K f (j,u) = 0) ∧
      (∀ j, ∀ᵐ u ∂μh, |(A.p f j).p u - P.p0 j u| ≤
        (K.C/8)*(∑' i, budget A i)*P.W j u) ∧
      (∀ z : ℤ × ℕ, 0 < barycenter (A.p f z.1) (A.local_rec f z.1) z.2) ∧
      Function.Injective (fun z : ℤ × ℕ =>
        (z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)) ∧
      (∀ R : ℝ, {z : ℤ × ℕ | rowEnergy (A.p f z.1) (A.local_rec f z.1)
        (z.1 : ℝ) z.2 ≤ R}.Finite) ∧
      (∀ b : ℝ, 0 < b → Summable (fun z : ℤ × ℕ =>
        atomWeight A f (fun j => (j : ℝ)) b z.1 z.2)) ∧
      (∀ g t,
        let Z := fun t => Complex.mk
          (Real.sqrt t.val.2 * tsum (fun j => (tp11_fixed_signed_row S false t j) +
            tsum (fun n : ℕ => tp12_partition_probe false t j (barycenter (A.p f j) (A.local_rec f j) n))))
          (Real.sqrt t.val.2 * tsum (fun j => (tp11_fixed_signed_row S true t j) +
            tsum (fun n : ℕ => tp12_partition_probe true t j (barycenter (A.p f j) (A.local_rec f j) n))))
        Z (act g t) = Z t) := by
  dsimp only
  let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
  let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
    tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
  let D := normalizedInputs μ ha P
  let A := band D
  obtain ⟨T,f,hT,hf,hc,hbound,hpos,hinj,hfin,hthermal⟩ :=
    proposition_2_1_thermal P K hw hs hb hq ht schauder
  refine ⟨T,f,hT,hf,hc,hbound,hpos,hinj,hfin,hthermal,?_⟩
  have hExp (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) :
      (tsum (fun j => (tp11_fixed_signed_row S e t j) +
        tsum (fun n : ℕ => tp12_partition_probe e t j
          (barycenter (A.p f j) (A.local_rec f j) n)))) =
        tsum (fun j => (tp11_fixed_signed_row S e t j) +
          (∫ u, P.p0 j u * tp12_partition_probe e t j u ∂μh)) +
        tsum (tp10_balanced_contribution
          (fun z : ℤ × ℕ => tp12_partition_probe e t z.1
            (barycenter (A.p f z.1) (A.local_rec f z.1) z.2))
          (fun z : ℤ × ℕ => ∫ u, tp12_partition_probe e t z.1 u ∂
            (quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure)
          (fun z : ℤ × (ℤ × ℕ) => ∫ u, P.W z.1 u *
            tp12_partition_probe e t z.1 u *
            term A (positiveWrapper K) f z.1 u z.2 ∂μh)) := by
    exact tp11_dominated_global_spectral_expansion_generic μ ha P K T hT f hf
      (tp11_fixed_signed_row S e t) (fun j : ℤ => (j : ℝ))
      (2 * Real.pi * t.val.2)
      (mul_pos (mul_pos (by norm_num) Real.pi_pos) t.property).le
      (hq (2 * Real.pi * t.val.2)
        (mul_pos (mul_pos (by norm_num) Real.pi_pos) t.property))
      (ht (2 * Real.pi * t.val.2)
        (mul_pos (mul_pos (by norm_num) Real.pi_pos) t.property))
      (hq ((2 * Real.pi * t.val.2)/2)
        (half_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) t.property)))
      (ht ((2 * Real.pi * t.val.2)/2)
        (half_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) t.property)))
      (tp12_partition_probe e t)
      (tp12_partition_probe_measurable e t)
      (fun j u _ => tp12_partition_probe_bound e t j u)
      (tp11_fixed_signed_summable S e t)
      (show (K.C/8)*(∑' i, budget A i) ≤ 1 from hb)
  have hcomponent (e : Bool) (g : G) (t : {t : ℝ × ℝ // 0 < t.2}) :
      Real.sqrt (act g t).val.2 *
        tsum (fun j => (tp11_fixed_signed_row S e (act g t) j) +
          tsum (fun n : ℕ => tp12_partition_probe e (act g t) j
            (barycenter (A.p f j) (A.local_rec f j) n))) =
      Real.sqrt t.val.2 *
        tsum (fun j => (tp11_fixed_signed_row S e t j) +
          tsum (fun n : ℕ => tp12_partition_probe e t j
            (barycenter (A.p f j) (A.local_rec f j) n))) := by
    rw [hExp e (act g t), hExp e t]
    rw [mul_add, mul_add, hbackground e g t]
    have hr := hrestore f e g t
    dsimp only at hr
    rw [hr]
  intro g t
  exact congrArg₂ Complex.mk (hcomponent false g t) (hcomponent true g t)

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
set_option maxHeartbeats 4000000 in
theorem proposition_2_1_signed_discrete_cellwise_normalized
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hq : ∀ b : ℝ, 0 < b → ∀ j : ℤ, IntegrableOn
      (fun u => (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2))) (Ici 0) volume)
    (ht : ∀ b : ℝ, 0 < b → Summable (fun j : ℤ =>
      ∫ u in Ioi (0 : ℝ), (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2)) ∂volume))
    (S : TP11SignedDiscrete)
    (schauder : let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) → ∃ f, T f = f)

    {G : Type*} (act : G → {t : ℝ × ℝ // 0 < t.2} → {t : ℝ × ℝ // 0 < t.2})
    (hbackground : ∀ e g t,
      Real.sqrt (act g t).val.2 * tsum (fun j => (tp11_fixed_signed_row S e (act g t) j) + (∫ u, P.p0 j u * tp12_partition_probe e (act g t) j u ∂μh)) =
      Real.sqrt t.val.2 * tsum (fun j => (tp11_fixed_signed_row S e t j) + (∫ u, P.p0 j u * tp12_partition_probe e t j u ∂μh)))
    (hrestore :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
      ∀ (f : region μ) e g t (z : ℤ × ℕ),
        let Q := fun t => tp10_balanced_contribution
          (fun z : ℤ × ℕ => tp12_partition_probe e t z.1 (barycenter (A.p f z.1) (A.local_rec f z.1) z.2))
          (fun z : ℤ × ℕ => ∫ u, tp12_partition_probe e t z.1 u ∂(quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure)
          (fun z : ℤ × (ℤ × ℕ) => ∫ u, P.W z.1 u * tp12_partition_probe e t z.1 u *
            term A (positiveWrapper K) f z.1 u z.2 ∂μh) z
        Real.sqrt (act g t).val.2 * Q (act g t) = Real.sqrt t.val.2 * Q t) :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
    ∃ (T : region μ → region μ) (f : region μ),
      (∀ v : region μ, (fun z => (T v).val z) =ᵐ[μ] responseFunction μ D K v) ∧
      T f = f ∧
      (∀ j, ∀ᵐ u ∂μh, P.p0 j u - (A.p f j).p u +
        P.W j u * responseFunction μ D K f (j,u) = 0) ∧
      (∀ j, ∀ᵐ u ∂μh, |(A.p f j).p u - P.p0 j u| ≤
        (K.C/8)*(∑' i, budget A i)*P.W j u) ∧
      (∀ z : ℤ × ℕ, 0 < barycenter (A.p f z.1) (A.local_rec f z.1) z.2) ∧
      Function.Injective (fun z : ℤ × ℕ =>
        (z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)) ∧
      (∀ R : ℝ, {z : ℤ × ℕ | rowEnergy (A.p f z.1) (A.local_rec f z.1)
        (z.1 : ℝ) z.2 ≤ R}.Finite) ∧
      (∀ b : ℝ, 0 < b → Summable (fun z : ℤ × ℕ =>
        atomWeight A f (fun j => (j : ℝ)) b z.1 z.2)) ∧
      (∀ g t,
        let Z := fun t => Complex.mk
          (Real.sqrt t.val.2 * tsum (fun j => (tp11_fixed_signed_row S false t j) +
            tsum (fun n : ℕ => tp12_partition_probe false t j (barycenter (A.p f j) (A.local_rec f j) n))))
          (Real.sqrt t.val.2 * tsum (fun j => (tp11_fixed_signed_row S true t j) +
            tsum (fun n : ℕ => tp12_partition_probe true t j (barycenter (A.p f j) (A.local_rec f j) n))))
        Z (act g t) = Z t) := by
  apply proposition_2_1_signed_discrete_normalized
    P K hw hs hb hq ht S schauder act hbackground
  dsimp only
  intro f e g t
  try dsimp only
  rw [← tsum_mul_left, ← tsum_mul_left]
  apply tsum_congr
  intro z
  exact hrestore f e g t z

end
end WP14.Terminal
