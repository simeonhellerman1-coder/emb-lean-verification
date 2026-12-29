import Mathlib
import EMB.Foundations.Part3

/-! Shared foundations, part 4 of 5. -/

open MeasureTheory Set
open scoped ENNReal

namespace MacM.EMB.C05
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
open Wariorge.CellMeasure Wariorge.CellResponse Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.GlobalCellEstimates Wariorge.InfiniteCellAssembly Wariorge.UniformGlobalResponse
open MacM.EMB.C01

theorem actual_combined_cell_identity {I X : Type*} (A : DensityBand I X)
    (J : I → ℝ) (β : ℝ) (x : X) (i : I) (n : ℕ)
    (hq : IntegrableOn (fun u => A.q i u * Real.exp (-β*(|J i|+u^2))) (Ici 0) volume) :
    combinedCell A J β x i n = reciprocalMass (A.p x i) n + removedWeight A x J β i n := by
  let P := A.p x i
  let c := quantileCell P (A.local_rec x i) n
  have hsub : Icc (boundary P n) (boundary P (n+1)) ⊆ Ici (0 : ℝ) :=
    fun _ h => (boundary_spec P n).1.trans h.1
  have hi := (reciprocal_envelope_integrable P (A.g i) (A.measurable_p x i)
    (A.reciprocal_integrable i) (A.reciprocal_envelope x i)).mono_set hsub
  have ht := (thermal_density_integrable A x J β i hq).mono_set hsub
  unfold combinedCell combinedIntegrand reciprocalMass removedWeight gaussian
  rw [integral_add hi ht]
  congr 1
  exact (density_integral c (fun u => Real.exp (-β*(|J i|+u^2)))).symm

theorem actual_omitted_atomic {I X : Type*} [Nonempty X] [DecidableEq I]
    (A : DensityBand I X) (J : I → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (hq : ∀ i, IntegrableOn (fun u => A.q i u * Real.exp (-β*(|J i|+u^2))) (Ici 0) volume)
    (hs : Summable (thermalEnvelope A J β))
    (hsub : ∀ x i, Substitution (A.p x i))
    (hder : ∀ x i, InverseDerivative (A.p x i))
    (hac : ∀ x i, InverseAC (A.p x i))
    (hp : UnitPoincare) (hg : GaussianCalculus)
    (e : ℝ) (he : 0 < e) :
    ∃ (S : Finset I) (K : I → ℕ), ∀ x : X,
      Summable (fun z : I × ℕ => if z.1 ∈ S ∧ z.2 < K z.1 then 0 else atomWeight A x J β z.1 z.2) ∧
      (∑' z : I × ℕ, if z.1 ∈ S ∧ z.2 < K z.1 then 0 else atomWeight A x J β z.1 z.2) < e := by
  let M := 1+β/Real.pi^2
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨S,K,hSK⟩ := actual_global_retention A J β hq hs (e/M) (div_pos he hM)
  refine ⟨S,K,?_⟩
  intro x
  let a := fun z : I × ℕ => if z.1 ∈ S ∧ z.2 < K z.1 then 0 else atomWeight A x J β z.1 z.2
  let b := fun z : I × ℕ => if z.1 ∈ S ∧ z.2 < K z.1 then 0 else combinedCell A J β x z.1 z.2
  have hb := (hSK x).1
  have ha0 : ∀ z, 0 ≤ a z := by
    intro z
    dsimp [a]
    split
    · exact le_rfl
    · exact (Real.exp_pos _).le
  have hab : ∀ z, a z ≤ M*b z := by
    intro z
    dsimp [a,b]
    split
    · simp
    · rw [actual_combined_cell_identity A J β x z.1 z.2 (hq z.1)]
      have hi := reciprocal_envelope_integrable (A.p x z.1) (A.g z.1)
        (A.measurable_p x z.1) (A.reciprocal_integrable z.1) (A.reciprocal_envelope x z.1)
      have hc := gaussian_cell (A.p x z.1) (A.local_rec x z.1) hi
        (hsub x z.1) (hder x z.1) (hac x z.1) hp hg (J z.1) β hβ z.2
      change |atomWeight A x J β z.1 z.2-removedWeight A x J β z.1 z.2| ≤
        β/Real.pi^2*reciprocalMass (A.p x z.1) z.2 at hc
      have hd := reciprocalMass_nonneg (A.p x z.1) (A.local_rec x z.1) z.2
      have hr : 0 ≤ removedWeight A x J β z.1 z.2 := by
        apply integral_nonneg
        intro u
        positivity
      have hc0 : 0 ≤ β/Real.pi^2 := by positivity
      dsimp [M]
      nlinarith [le_abs_self (atomWeight A x J β z.1 z.2-removedWeight A x J β z.1 z.2),
        mul_nonneg hc0 hr]
  have ha := Summable.of_nonneg_of_le ha0 hab (hb.mul_left M)
  refine ⟨ha,?_⟩
  have hle := tsum_le_tsum hab ha (hb.mul_left M)
  rw [tsum_mul_left] at hle
  exact hle.trans_lt ((mul_lt_mul_of_pos_left (hSK x).2 hM).trans_le
    (by rw [mul_div_cancel₀ _ (ne_of_gt hM)]))

end
end MacM.EMB.C05

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

-- Explicit analytic inputs; no assumed self-map, continuity or compactness.
theorem weighted_certificate {J : Type*} [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
    (P : NormalizedInputs J) (E : J → ℝ → ℝ) (β : ℝ)
    (hw : Measurable (weight P.W E β))
    (hs : (∑' j, ∫⁻ u, weight P.W E β (j,u) ∂μh) < ⊤)
    (K : Kernels J)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hcum : CumulativeTest (weighted P.W E β)
      (weighted_rows P.W E β hw tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))) P)
    (hclosed : AESubsequence (weighted P.W E β))
    (he : WeakExtraction (weighted P.W E β))
    (hc : MetricCompactCriterion (weighted P.W E β))
    (hweak : NormImpliesWeak (weighted P.W E β))
    (hcont : MetricContinuityCriterion (weighted P.W E β)) :
    let μ := weighted P.W E β
    (region μ).Nonempty ∧ IsClosed (region μ) ∧ Convex ℝ (region μ) ∧
    (∃ M : ℝ, ∀ f ∈ region μ, ‖f‖ ≤ M) ∧
    ∃ T : region μ → region μ,
      Continuous (fun f => (T f).val) ∧
      IsCompact (Set.range (fun f => (T f).val)) ∧
      ∀ f : region μ, (fun z => (T f).val z) =ᵐ[μ]
        responseFunction μ (normalizedInputs μ
          (weighted_rows P.W E β hw tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))) P) K f := by
  dsimp only
  let μ := weighted P.W E β
  letI : IsFiniteMeasure μ := finite_from_rows P.W E β tp07_rowTonelli_proved hw hs
  let hr := weighted_rows P.W E β hw tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
  let hm : RowMeas μ := tp07_rowMeas_proved μ hr
  let D := normalizedInputs μ hr P
  have hbudget : (K.C/8)*(∑' j, budget (band D) j) ≤ 1 := hb
  have hinv : ClassicalInverseBridge := classical_inverse_bridge_proved
  obtain ⟨hn,hcl,hcv,hbd,hct,hcp⟩ :=
    normalized_schauder_hypotheses μ hr hm P K hbudget hcum (tp07_uniformToNorm_proved μ)
      hinv tp07_window_support_proved tp07_unit_mean_proved tp07_tangent_lipschitz_proved tp06_inverse_response_proved tp07_unit_integral_proved tp07_inverse_integrable_proved tp07_kernel_local_bound_proved hclosed he hc hweak hcont
  exact ⟨hn,hcl,hcv,hbd,hilbertMap μ hr hm D K hbudget,hct,hcp,
    hilbertMap_ae μ hr hm D K hbudget⟩

theorem physical_weighted_certificate {J : Type*} [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
    (P : NormalizedInputs J) (a : J → ℝ) (β : ℝ)
    (hw : Measurable (weight P.W (fun k v => a k + v^2) β))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => a k + v^2) β (j,u) ∂μh) < ⊤)
    (K : Kernels J)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hclosed : AESubsequence (weighted P.W (fun k v => a k + v^2) β))
    (he : WeakExtraction (weighted P.W (fun k v => a k + v^2) β))
    (hc : MetricCompactCriterion (weighted P.W (fun k v => a k + v^2) β))
    (hweak : NormImpliesWeak (weighted P.W (fun k v => a k + v^2) β))
    (hcont : MetricContinuityCriterion (weighted P.W (fun k v => a k + v^2) β)) :
    let μ := weighted P.W (fun k v => a k + v^2) β
    (region μ).Nonempty ∧ IsClosed (region μ) ∧ Convex ℝ (region μ) ∧
    (∃ M : ℝ, ∀ f ∈ region μ, ‖f‖ ≤ M) ∧
    ∃ T : region μ → region μ,
      Continuous (fun f => (T f).val) ∧
      IsCompact (Set.range (fun f => (T f).val)) ∧
      ∀ f : region μ, (fun z => (T f).val z) =ᵐ[μ]
        responseFunction μ (normalizedInputs μ
          (weighted_rows P.W (fun k v => a k + v^2) β hw tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))) P) K f := by
  exact weighted_certificate P (fun k v => a k + v^2) β hw hs K hb
    (tp08_cumulativeTest_proved P a β hw hs) hclosed he hc hweak hcont

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

-- B01: retain the general-energy cumulative test; discharge five Hilbert interfaces.
theorem tp08_weighted_certificate {J : Type*} [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
    (P : NormalizedInputs J) (E : J → ℝ → ℝ) (β : ℝ)
    (hw : Measurable (weight P.W E β))
    (hs : (∑' j, ∫⁻ u, weight P.W E β (j,u) ∂μh) < ⊤)
    (K : Kernels J)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hcum : CumulativeTest (weighted P.W E β)
      (weighted_rows P.W E β hw tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))) P)
    :
    let μ := weighted P.W E β
    (region μ).Nonempty ∧ IsClosed (region μ) ∧ Convex ℝ (region μ) ∧
    (∃ M : ℝ, ∀ f ∈ region μ, ‖f‖ ≤ M) ∧
    ∃ T : region μ → region μ,
      Continuous (fun f => (T f).val) ∧
      IsCompact (Set.range (fun f => (T f).val)) ∧
      ∀ f : region μ, (fun z => (T f).val z) =ᵐ[μ]
        responseFunction μ (normalizedInputs μ
          (weighted_rows P.W E β hw tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))) P) K f := by
  let μ := weighted P.W E β
  letI : IsFiniteMeasure μ := finite_from_rows P.W E β tp07_rowTonelli_proved hw hs
  exact weighted_certificate P E β hw hs K hb hcum
    (tp08_aeSubsequence_proved μ)
    (tp08_weakExtraction_proved μ)
    (tp08_metricCompactCriterion_proved μ)
    (tp08_normImpliesWeak_proved μ)
    (tp08_metricContinuityCriterion_proved μ)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

-- B02: physical energy, with all external analytical interfaces discharged.
theorem tp08_physical_weighted_certificate {J : Type*} [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
    (P : NormalizedInputs J) (a : J → ℝ) (β : ℝ)
    (hw : Measurable (weight P.W (fun k v => a k + v^2) β))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => a k + v^2) β (j,u) ∂μh) < ⊤)
    (K : Kernels J)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    :
    let μ := weighted P.W (fun k v => a k + v^2) β
    (region μ).Nonempty ∧ IsClosed (region μ) ∧ Convex ℝ (region μ) ∧
    (∃ M : ℝ, ∀ f ∈ region μ, ‖f‖ ≤ M) ∧
    ∃ T : region μ → region μ,
      Continuous (fun f => (T f).val) ∧
      IsCompact (Set.range (fun f => (T f).val)) ∧
      ∀ f : region μ, (fun z => (T f).val z) =ᵐ[μ]
        responseFunction μ (normalizedInputs μ
          (weighted_rows P.W (fun k v => a k + v^2) β hw tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))) P) K f := by
  exact tp08_weighted_certificate P (fun k v => a k + v^2) β hw hs K hb
    (tp08_cumulativeTest_proved P a β hw hs)

end
end WP14.Terminal

namespace WP14.Sperner
open Finset
variable {V : Type*} [DecidableEq V]

theorem face_strict_card {A B : Finset V} (h : A ⊂ B) :
    A.card < B.card := Finset.card_lt_card h

theorem face_one_extension {A B : Finset V} (h : A ⊆ B)
    (hc : B.card = A.card + 1) :
    ∃ x ∈ B, x ∉ A ∧ B = insert x A := by
  obtain ⟨x, hx, hxa⟩ := Finset.exists_mem_not_mem_of_card_lt_card
    (show A.card < B.card by omega)
  refine ⟨x, hx, hxa, ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hx
    · exact h hz
  · rw [Finset.card_insert_of_not_mem hxa, hc]

theorem face_two_difference {A B : Finset V} (h : A ⊆ B)
    (hc : B.card = A.card + 2) :
    ∃ x y : V, x ≠ y ∧ B \ A = {x, y} := by
  apply Finset.card_eq_two.mp
  rw [Finset.card_sdiff h, hc]
  omega

theorem face_two_intermediates {A B : Finset V} (h : A ⊆ B)
    (hc : B.card = A.card + 2) :
    ∃ C D : Finset V, C ≠ D ∧
      ∀ E : Finset V, (A ⊆ E ∧ E ⊆ B ∧ E.card = A.card + 1) ↔
        E = C ∨ E = D := by
  obtain ⟨x, y, hxy, hd⟩ := face_two_difference h hc
  have hx : x ∈ B \ A := by rw [hd]; simp
  have hy : y ∈ B \ A := by rw [hd]; simp
  have hxa := (Finset.mem_sdiff.mp hx).2
  have hya := (Finset.mem_sdiff.mp hy).2
  refine ⟨insert x A, insert y A, ?_, ?_⟩
  · intro he
    have hm : x ∈ insert y A := by rw [← he]; simp
    exact (Finset.mem_insert.mp hm).elim hxy hxa
  · intro E
    constructor
    · rintro ⟨ha, hb, he⟩
      obtain ⟨z, hz, hza, rfl⟩ := face_one_extension ha he
      have hz' : z ∈ B \ A := Finset.mem_sdiff.mpr ⟨hb hz, hza⟩
      rw [hd] at hz'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
      rcases hz' with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · refine ⟨?_, ?_, Finset.card_insert_of_not_mem hxa⟩
        · intro z hz
          exact Finset.mem_insert_of_mem hz
        · intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact (Finset.mem_sdiff.mp hx).1
          · exact h hz
      · refine ⟨?_, ?_, Finset.card_insert_of_not_mem hya⟩
        · intro z hz
          exact Finset.mem_insert_of_mem hz
        · intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact (Finset.mem_sdiff.mp hy).1
          · exact h hz
end WP14.Sperner

namespace WP14.Sperner
open Finset
variable {V : Type*} [DecidableEq V]

theorem chain_rank_injective (C : Finset (Finset V))
    (h : ∀ A ∈ C, ∀ D ∈ C, A ⊆ D ∨ D ⊆ A) :
    Set.InjOn Finset.card (↑C : Set (Finset V)) := by
  intro A ha D hd he
  rcases h A ha D hd with hs | hs
  · exact Finset.eq_of_subset_of_card_le hs (by omega)
  · exact (Finset.eq_of_subset_of_card_le hs (by omega)).symm

theorem chain_rank_bounds (C : Finset (Finset V)) (B : Finset V)
    (h : ∀ A ∈ C, A.Nonempty ∧ A ⊆ B) :
    C.image Finset.card ⊆ Finset.Icc 1 B.card := by
  intro k hk
  obtain ⟨A, ha, rfl⟩ := Finset.mem_image.mp hk
  exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (h A ha).1,
    Finset.card_le_card (h A ha).2⟩

theorem chain_rank_card_le (C : Finset (Finset V)) (B : Finset V)
    (h : ∀ A ∈ C, A ⊆ B ∧ A.Nonempty)
    (hc : ∀ A ∈ C, ∀ D ∈ C, A ⊆ D ∨ D ⊆ A) :
    C.card ≤ B.card := by
  have hi := Finset.card_image_of_injOn (chain_rank_injective C hc)
  have hb := Finset.card_le_card (chain_rank_bounds C B
    (fun A ha => ⟨(h A ha).2, (h A ha).1⟩))
  rw [hi, Nat.card_Icc] at hb
  omega

theorem full_chain_rank_image (C : Finset (Finset V)) (B : Finset V)
    (h : ∀ A ∈ C, A.Nonempty ∧ A ⊆ B)
    (hc : ∀ A ∈ C, ∀ D ∈ C, A ⊆ D ∨ D ⊆ A)
    (hn : C.card = B.card) :
    C.image Finset.card = Finset.Icc 1 B.card := by
  apply Finset.eq_of_subset_of_card_le (chain_rank_bounds C B h)
  rw [Finset.card_image_of_injOn (chain_rank_injective C hc), Nat.card_Icc, hn]
  omega

theorem full_chain_unique_rank (C : Finset (Finset V)) (B : Finset V)
    (h : ∀ A ∈ C, A.Nonempty ∧ A ⊆ B)
    (hc : ∀ A ∈ C, ∀ D ∈ C, A ⊆ D ∨ D ⊆ A)
    (hn : C.card = B.card) (k : ℕ) (hk : k ∈ Finset.Icc 1 B.card) :
    ∃! A : Finset V, A ∈ C ∧ A.card = k := by
  rw [← full_chain_rank_image C B h hc hn] at hk
  obtain ⟨A, ha, he⟩ := Finset.mem_image.mp hk
  refine ⟨A, ⟨ha, he⟩, ?_⟩
  intro D hd
  exact chain_rank_injective C hc hd.1 ha (hd.2.trans he.symm)

theorem chain_missing_rank (C : Finset (Finset V)) (B : Finset V)
    (h : ∀ A ∈ C, A.Nonempty ∧ A ⊆ B)
    (hc : ∀ A ∈ C, ∀ D ∈ C, A ⊆ D ∨ D ⊆ A)
    (hn : C.card + 1 = B.card) :
    ∃! k : ℕ, k ∈ Finset.Icc 1 B.card ∧ k ∉ C.image Finset.card := by
  have he : (Finset.Icc 1 B.card).card = (C.image Finset.card).card + 1 := by
    rw [Nat.card_Icc, Finset.card_image_of_injOn (chain_rank_injective C hc)]
    omega
  obtain ⟨k, hk, hkn, heq⟩ := face_one_extension (chain_rank_bounds C B h) he
  refine ⟨k, ⟨hk, hkn⟩, ?_⟩
  intro j hj
  have hj' := hj.1
  rw [heq] at hj'
  exact (Finset.mem_insert.mp hj').elim id (fun hm => False.elim (hj.2 hm))
end WP14.Sperner

namespace WP14.Sperner
open Finset
variable {V : Type*} [DecidableEq V]

def FaceChain (C : Finset (Finset V)) (B : Finset V) : Prop :=
  (∀ A ∈ C, A.Nonempty ∧ A ⊆ B) ∧
  (∀ A ∈ C, ∀ D ∈ C, A ⊆ D ∨ D ⊆ A)

def MaximalFaceChain (C : Finset (Finset V)) (B : Finset V) : Prop :=
  FaceChain C B ∧ ∀ D : Finset (Finset V), FaceChain D B → C ⊆ D → D = C

theorem face_intermediate_rank {A B : Finset V} (h : A ⊆ B)
    (k : ℕ) (ha : A.card ≤ k) (hb : k ≤ B.card) :
    ∃ E, A ⊆ E ∧ E ⊆ B ∧ E.card = k :=
  Finset.exists_subsuperset_card_eq h ha hb

theorem chain_rank_orders_faces {A D : Finset V}
    (h : A ⊆ D ∨ D ⊆ A) (hc : A.card ≤ D.card) : A ⊆ D := by
  rcases h with h | h
  · exact h
  · have he := Finset.eq_of_subset_of_card_le h hc
    rw [he]

theorem chain_insert_missing_rank (C : Finset (Finset V)) (B : Finset V)
    (h : FaceChain C B) (k : ℕ) (hk : 1 ≤ k) (hkb : k ≤ B.card)
    (hm : k ∉ C.image Finset.card) :
    ∃ E : Finset V, E.card = k ∧ E ∉ C ∧ FaceChain (insert E C) B := by
  classical
  let S := insert (∅ : Finset V) (C.filter fun A => A.card < k)
  have hs : S.Nonempty := ⟨∅, by simp [S]⟩
  let R := S.image Finset.card
  have hr : R.Nonempty := ⟨0, Finset.mem_image.mpr ⟨∅, by simp [S], by simp⟩⟩
  obtain ⟨L, hl, hL⟩ := Finset.mem_image.mp (Finset.max'_mem R hr)
  have hl' : L = ∅ ∨ L ∈ C ∧ L.card < k := by
    simpa [S] using hl
  have hlk : L.card < k := by
    rcases hl' with he | he
    · simp [he]; omega
    · exact he.2
  have hlb : L ⊆ B := by
    rcases hl' with he | he
    · simp [he]
    · exact (h.1 L he.1).2
  let T := insert B (C.filter fun A => k < A.card)
  let Q := T.image Finset.card
  have hq : Q.Nonempty := ⟨B.card, Finset.mem_image.mpr ⟨B, by simp [T], rfl⟩⟩
  obtain ⟨U, hu, hU⟩ := Finset.mem_image.mp (Finset.min'_mem Q hq)
  have hu' : U = B ∨ U ∈ C ∧ k < U.card := by
    simpa [T] using hu
  have huk : k ≤ U.card := by
    rcases hu' with he | he
    · simpa [he] using hkb
    · omega
  have hub : U ⊆ B := by
    rcases hu' with he | he
    · simp [he]
    · exact (h.1 U he.1).2
  have hlu : L ⊆ U := by
    rcases hl' with he | he
    · simp [he]
    · rcases hu' with huB | huC
      · simpa [huB] using hlb
      · exact chain_rank_orders_faces (h.2 L he.1 U huC.1) (by omega)
  obtain ⟨E, hle, heu, hek⟩ := face_intermediate_rank hlu k (by omega) huk
  have hEn : E ∉ C := fun he => hm (Finset.mem_image.mpr ⟨E, he, hek⟩)
  have hcomp : ∀ A ∈ C, A ⊆ E ∨ E ⊆ A := by
    intro A ha
    have hne : A.card ≠ k := fun he => hm (Finset.mem_image.mpr ⟨A, ha, he⟩)
    by_cases hlt : A.card < k
    · left
      have haS : A ∈ S := by simp [S, ha, hlt]
      have hmax := Finset.le_max' R A.card (Finset.mem_image.mpr ⟨A, haS, rfl⟩)
      have haL : A ⊆ L := by
        rcases hl' with he | he
        · apply chain_rank_orders_faces (Or.inr (by simp [he]))
          omega
        · exact chain_rank_orders_faces (h.2 A ha L he.1) (by omega)
      exact haL.trans hle
    · right
      have hgt : k < A.card := by omega
      have haT : A ∈ T := by simp [T, ha, hgt]
      have hmin := Finset.min'_le Q A.card (Finset.mem_image.mpr ⟨A, haT, rfl⟩)
      have hUA : U ⊆ A := by
        rcases hu' with he | he
        · apply chain_rank_orders_faces (Or.inr (by simpa [he] using (h.1 A ha).2))
          omega
        · exact chain_rank_orders_faces (h.2 U he.1 A ha) (by omega)
      exact heu.trans hUA
  refine ⟨E, hek, hEn, ?_, ?_⟩
  · intro A ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact ⟨Finset.card_pos.mp (by omega), heu.trans hub⟩
    · exact h.1 A ha
  · intro A ha D hd
    rcases Finset.mem_insert.mp ha with hAE | haC
    · rcases Finset.mem_insert.mp hd with hDE | hdC
      · rw [hAE, hDE]
        exact Or.inl (fun _ hx => hx)
      · rw [hAE]
        exact (hcomp D hdC).symm
    · rcases Finset.mem_insert.mp hd with hDE | hdC
      · rw [hDE]
        exact hcomp A haC
      · exact h.2 A haC D hdC

theorem full_chain_is_maximal (C : Finset (Finset V)) (B : Finset V)
    (h : FaceChain C B) (hn : C.card = B.card) : MaximalFaceChain C B := by
  refine ⟨h, ?_⟩
  intro D hd hs
  have hb := chain_rank_card_le D B (fun A ha => ⟨(hd.1 A ha).2, (hd.1 A ha).1⟩) hd.2
  exact (Finset.eq_of_subset_of_card_le hs (by omega)).symm

theorem maximal_chain_is_full (C : Finset (Finset V)) (B : Finset V)
    (h : MaximalFaceChain C B) : C.card = B.card := by
  have hb := chain_rank_card_le C B (fun A ha => ⟨(h.1.1 A ha).2, (h.1.1 A ha).1⟩) h.1.2
  by_contra hn
  have hi := Finset.card_image_of_injOn (chain_rank_injective C h.1.2)
  have hc : (C.image Finset.card).card < (Finset.Icc 1 B.card).card := by
    rw [hi, Nat.card_Icc]
    omega
  obtain ⟨k, hk, hm⟩ := Finset.exists_mem_not_mem_of_card_lt_card hc
  obtain ⟨E, _, he, hE⟩ := chain_insert_missing_rank C B h.1 k
    (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 hm
  have heq := h.2 (insert E C) hE (fun _ ha => Finset.mem_insert_of_mem ha)
  exact he (by rw [← heq]; simp)

theorem maximal_chain_iff_full (C : Finset (Finset V)) (B : Finset V)
    (h : FaceChain C B) : MaximalFaceChain C B ↔ C.card = B.card :=
  ⟨maximal_chain_is_full C B, full_chain_is_maximal C B h⟩
end WP14.Sperner

namespace WP14.Sperner
open Finset
variable {V : Type*} [DecidableEq V]

def IsFaceComplex (K : Finset (Finset V)) : Prop :=
  ∀ A ∈ K, ∀ B ⊆ A, B ∈ K

def nonemptyFaces (K : Finset (Finset V)) : Finset (Finset V) :=
  K.filter fun A => A.Nonempty

noncomputable def subdivision (K : Finset (Finset V)) :
    Finset (Finset (Finset V)) := by
  classical
  exact (nonemptyFaces K).powerset.filter
    (fun C => ∀ A ∈ C, ∀ D ∈ C, A ⊆ D ∨ D ⊆ A)

theorem mem_nonemptyFaces (K : Finset (Finset V)) (A : Finset V) :
    A ∈ nonemptyFaces K ↔ A ∈ K ∧ A.Nonempty := by
  unfold nonemptyFaces
  exact Finset.mem_filter

theorem mem_subdivision (K : Finset (Finset V)) (C : Finset (Finset V)) :
    C ∈ subdivision K ↔
      (∀ A ∈ C, A ∈ K ∧ A.Nonempty) ∧
      (∀ A ∈ C, ∀ D ∈ C, A ⊆ D ∨ D ⊆ A) := by
  classical
  unfold subdivision
  rw [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hs, hc⟩
    exact ⟨fun A ha => (mem_nonemptyFaces K A).mp (hs ha), hc⟩
  · rintro ⟨hs, hc⟩
    exact ⟨fun A ha => (mem_nonemptyFaces K A).mpr (hs A ha), hc⟩

theorem subdivision_empty_mem (K : Finset (Finset V)) :
    (∅ : Finset (Finset V)) ∈ subdivision K := by
  apply (mem_subdivision K _).mpr
  simp

theorem subdivision_singleton_mem (K : Finset (Finset V)) (A : Finset V) :
    ({A} : Finset (Finset V)) ∈ subdivision K ↔ A ∈ K ∧ A.Nonempty := by
  rw [mem_subdivision]
  constructor
  · intro h
    exact h.1 A (Finset.mem_singleton_self A)
  · intro h
    refine ⟨?_, ?_⟩
    · intro D hd
      rw [Finset.mem_singleton.mp hd]
      exact h
    · intro D hd E he
      rw [Finset.mem_singleton.mp hd, Finset.mem_singleton.mp he]
      exact Or.inl (fun _ hx => hx)

theorem subdivision_downward_closed (K : Finset (Finset V))
    {C D : Finset (Finset V)} (hc : C ∈ subdivision K) (hd : D ⊆ C) :
    D ∈ subdivision K := by
  have h := (mem_subdivision K C).mp hc
  exact (mem_subdivision K D).mpr
    ⟨fun A ha => h.1 A (hd ha),
      fun A ha E he => h.2 A (hd ha) E (hd he)⟩

theorem subdivision_isFaceComplex (K : Finset (Finset V)) :
    IsFaceComplex (subdivision K) := by
  intro C hc D hd
  exact subdivision_downward_closed K hc hd
end WP14.Sperner

namespace WP14.Sperner
open Finset
variable {V : Type*} [DecidableEq V]

def IsFacet (K : Finset (Finset V)) (A : Finset V) : Prop :=
  A ∈ K ∧ ∀ B ∈ K, A ⊆ B → B = A

def IsPure (K : Finset (Finset V)) (N : ℕ) : Prop :=
  K.Nonempty ∧ ∀ A, IsFacet K A → A.card = N

theorem face_exists_facet (K : Finset (Finset V)) (A : Finset V)
    (ha : A ∈ K) : ∃ B, IsFacet K B ∧ A ⊆ B := by
  classical
  let S := K.filter fun B => A ⊆ B
  let R := S.image Finset.card
  have haS : A ∈ S := by simp [S, ha]
  have hr : R.Nonempty := ⟨A.card, Finset.mem_image.mpr ⟨A, haS, rfl⟩⟩
  obtain ⟨B, hb, hB⟩ := Finset.mem_image.mp (Finset.max'_mem R hr)
  have hb' : B ∈ K ∧ A ⊆ B := Finset.mem_filter.mp hb
  refine ⟨B, ⟨hb'.1, ?_⟩, hb'.2⟩
  intro D hd hbd
  have hdS : D ∈ S := Finset.mem_filter.mpr ⟨hd, hb'.2.trans hbd⟩
  have hm := Finset.le_max' R D.card (Finset.mem_image.mpr ⟨D, hdS, rfl⟩)
  exact (Finset.eq_of_subset_of_card_le hbd (by omega)).symm

theorem subdivision_chain_has_top (K : Finset (Finset V))
    (C : Finset (Finset V)) (hc : C ∈ subdivision K) (hn : C.Nonempty) :
    ∃ B ∈ C, ∀ A ∈ C, A ⊆ B := by
  classical
  let R := C.image Finset.card
  obtain ⟨A, ha⟩ := hn
  have hr : R.Nonempty := ⟨A.card, Finset.mem_image.mpr ⟨A, ha, rfl⟩⟩
  obtain ⟨B, hb, hB⟩ := Finset.mem_image.mp (Finset.max'_mem R hr)
  refine ⟨B, hb, ?_⟩
  intro D hd
  have hm := Finset.le_max' R D.card (Finset.mem_image.mpr ⟨D, hd, rfl⟩)
  exact chain_rank_orders_faces ((mem_subdivision K C).mp hc |>.2 D hd B hb) (by omega)

theorem faceChain_mem_subdivision (K : Finset (Finset V))
    (hK : IsFaceComplex K) {B : Finset V} (hb : B ∈ K)
    {C : Finset (Finset V)} (hc : FaceChain C B) : C ∈ subdivision K :=
  (mem_subdivision K C).mpr
    ⟨fun A ha => ⟨hK B hb A (hc.1 A ha).2, (hc.1 A ha).1⟩, hc.2⟩

theorem subdivision_facet_top_is_facet (K : Finset (Finset V))
    (C : Finset (Finset V)) (hc : IsFacet (subdivision K) C)
    {B : Finset V} (hb : B ∈ C) (ht : ∀ A ∈ C, A ⊆ B) :
    IsFacet K B := by
  have h := (mem_subdivision K C).mp hc.1
  refine ⟨(h.1 B hb).1, ?_⟩
  intro D hd hbd
  have hn : D.Nonempty := by
    obtain ⟨x, hx⟩ := (h.1 B hb).2
    exact ⟨x, hbd hx⟩
  have hi : insert D C ∈ subdivision K := by
    apply (mem_subdivision K _).mpr
    refine ⟨?_, ?_⟩
    · intro A ha
      rcases Finset.mem_insert.mp ha with he | haC
      · rw [he]
        exact ⟨hd, hn⟩
      · exact h.1 A haC
    · intro A ha E he
      rcases Finset.mem_insert.mp ha with haD | haC
      · rcases Finset.mem_insert.mp he with heD | heC
        · rw [haD, heD]
          exact Or.inl (fun _ hx => hx)
        · rw [haD]
          exact Or.inr ((ht E heC).trans hbd)
      · rcases Finset.mem_insert.mp he with heD | heC
        · rw [heD]
          exact Or.inl ((ht A haC).trans hbd)
        · exact h.2 A haC E heC
  have he := hc.2 (insert D C) hi (fun _ ha => Finset.mem_insert_of_mem ha)
  have hdC : D ∈ C := by rw [← he]; exact Finset.mem_insert_self D C
  exact Finset.Subset.antisymm (ht D hdC) hbd

theorem subdivision_facet_iff (K : Finset (Finset V))
    (hK : IsFaceComplex K) (hn : K.Nonempty) (C : Finset (Finset V)) :
    IsFacet (subdivision K) C ↔ ∃ B, IsFacet K B ∧ MaximalFaceChain C B := by
  constructor
  · intro hc
    by_cases hC : C.Nonempty
    · obtain ⟨B, hb, ht⟩ := subdivision_chain_has_top K C hc.1 hC
      have hf := subdivision_facet_top_is_facet K C hc hb ht
      have h := (mem_subdivision K C).mp hc.1
      refine ⟨B, hf, ⟨⟨fun A ha => ⟨(h.1 A ha).2, ht A ha⟩, h.2⟩, ?_⟩⟩
      intro D hd hs
      exact hc.2 D (faceChain_mem_subdivision K hK hf.1 hd) hs
    · have he : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
      obtain ⟨A, ha⟩ := hn
      obtain ⟨B, hb, _⟩ := face_exists_facet K A ha
      have hB : B = ∅ := by
        by_contra hne
        have hbn : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
        have hs := (subdivision_singleton_mem K B).mpr ⟨hb.1, hbn⟩
        have heq := hc.2 {B} hs (by simp [he])
        have hm := Finset.mem_singleton_self B
        rw [heq, he] at hm
        exact Finset.not_mem_empty B hm
      refine ⟨B, hb, (full_chain_is_maximal C B ?_ (by simp [he, hB]))⟩
      simp [FaceChain, he]
  · rintro ⟨B, hb, hc⟩
    refine ⟨faceChain_mem_subdivision K hK hb.1 hc.1, ?_⟩
    intro D hd hs
    by_cases hD : D.Nonempty
    · obtain ⟨E, he, ht⟩ := subdivision_chain_has_top K D hd hD
      have h := (mem_subdivision K D).mp hd
      have hcard := maximal_chain_is_full C B hc
      have hBE : B ⊆ E := by
        by_cases hbn : B.Nonempty
        · have hfull := full_chain_rank_image C B hc.1.1 hc.1.2 hcard
          have hm : B.card ∈ C.image Finset.card := by
            rw [hfull]
            exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hbn, le_rfl⟩
          obtain ⟨A, ha, hA⟩ := Finset.mem_image.mp hm
          have heq := Finset.eq_of_subset_of_card_le (hc.1.1 A ha).2 (by omega)
          rw [← heq]
          exact ht A (hs ha)
        · have heq := Finset.not_nonempty_iff_eq_empty.mp hbn
          simp [heq]
      have heq := hb.2 E (h.1 E he).1 hBE
      exact hc.2 D ⟨fun A ha => ⟨(h.1 A ha).2, by simpa [heq] using ht A ha⟩, h.2⟩ hs
    · have he := Finset.not_nonempty_iff_eq_empty.mp hD
      exact Finset.Subset.antisymm (by simp [he]) hs

theorem subdivision_preserves_purity (K : Finset (Finset V))
    (hK : IsFaceComplex K) (N : ℕ) (hp : IsPure K N) :
    IsPure (subdivision K) N := by
  refine ⟨⟨∅, subdivision_empty_mem K⟩, ?_⟩
  intro C hc
  obtain ⟨B, hb, hchain⟩ := (subdivision_facet_iff K hK hp.1 C).mp hc
  exact (maximal_chain_is_full C B hchain).trans (hp.2 B hb)
end WP14.Sperner

namespace WP14.Sperner
open Finset
variable {V : Type*} [DecidableEq V]

noncomputable def incidentFacets (K : Finset (Finset V)) (A : Finset V) :
    Finset (Finset V) := by
  classical
  exact K.filter fun B => IsFacet K B ∧ A ⊆ B

theorem mem_incidentFacets (K : Finset (Finset V)) (A B : Finset V) :
    B ∈ incidentFacets K A ↔ IsFacet K B ∧ A ⊆ B := by
  classical
  unfold incidentFacets
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.1.1, h⟩⟩

theorem pure_face_card_le (K : Finset (Finset V)) (N : ℕ)
    (hp : IsPure K N) {A : Finset V} (ha : A ∈ K) : A.card ≤ N := by
  obtain ⟨B, hb, hs⟩ := face_exists_facet K A ha
  rw [← hp.2 B hb]
  exact Finset.card_le_card hs

theorem ridge_missing_nonmaximal_rank (C : Finset (Finset V)) (B : Finset V)
    (h : FaceChain C B) (hb : B ∈ C) (hn : C.card + 1 = B.card) :
    ∃ r : ℕ, 1 ≤ r ∧ r < B.card ∧ r ∉ C.image Finset.card ∧
      ∀ k, 1 ≤ k → k ≤ B.card → k ≠ r → k ∈ C.image Finset.card := by
  obtain ⟨r, hr, hu⟩ := chain_missing_rank C B h.1 h.2 hn
  have hrb := Finset.mem_Icc.mp hr.1
  have ht : B.card ∈ C.image Finset.card := Finset.mem_image.mpr ⟨B, hb, rfl⟩
  have hne : r ≠ B.card := fun he => hr.2 (he ▸ ht)
  refine ⟨r, hrb.1, by omega, hr.2, ?_⟩
  intro k hk hkb hkr
  by_contra hm
  exact hkr (hu k ⟨Finset.mem_Icc.mpr ⟨hk, hkb⟩, hm⟩)

theorem ridge_adjacent_faces (C : Finset (Finset V)) (B : Finset V)
    (h : FaceChain C B) (r : ℕ) (hr : 1 ≤ r) (hrb : r < B.card)
    (hall : ∀ k, 1 ≤ k → k ≤ B.card → k ≠ r → k ∈ C.image Finset.card) :
    ∃ L U : Finset V, (L = ∅ ∨ L ∈ C) ∧ U ∈ C ∧
      L.card + 1 = r ∧ U.card = r + 1 ∧ L ⊆ U := by
  obtain ⟨U, hu, huc⟩ := Finset.mem_image.mp (hall (r+1) (by omega) (by omega) (by omega))
  by_cases he : r = 1
  · exact ⟨∅, U, Or.inl rfl, hu, by simp [he], huc, by simp⟩
  · obtain ⟨L, hl, hlc⟩ := Finset.mem_image.mp (hall (r-1) (by omega) (by omega) (by omega))
    exact ⟨L, U, Or.inr hl, hu, by omega, huc,
      chain_rank_orders_faces (h.2 L hl U hu) (by omega)⟩

theorem ridge_intermediate_comparable (C : Finset (Finset V)) (B : Finset V)
    (h : FaceChain C B) (r : ℕ) (hr : 1 ≤ r)
    (hm : r ∉ C.image Finset.card) {L U E : Finset V}
    (hl : L = ∅ ∨ L ∈ C) (hu : U ∈ C)
    (hlc : L.card + 1 = r) (huc : U.card = r + 1)
    (hle : L ⊆ E) (heu : E ⊆ U) (hec : E.card = r) :
    E ∉ C ∧ FaceChain (insert E C) B := by
  have hen : E ∉ C := by
    intro he
    exact hm (Finset.mem_image.mpr ⟨E, he, hec⟩)
  have hcomp : ∀ A ∈ C, A ⊆ E ∨ E ⊆ A := by
    intro A ha
    have hne : A.card ≠ r := fun he => hm (Finset.mem_image.mpr ⟨A, ha, he⟩)
    by_cases ha' : A.card < r
    · left
      apply Finset.Subset.trans _ hle
      rcases hl with he | hl'
      · have hc := Finset.card_pos.mpr (h.1 A ha).1
        rw [he, Finset.card_empty] at hlc
        omega
      · exact chain_rank_orders_faces (h.2 A ha L hl') (by omega)
    · exact Or.inr (heu.trans (chain_rank_orders_faces (h.2 U hu A ha) (by omega)))
  refine ⟨hen, ⟨?_, ?_⟩⟩
  · intro A ha
    rcases Finset.mem_insert.mp ha with he | ha'
    · rw [he]
      exact ⟨Finset.card_pos.mp (by omega), heu.trans (h.1 U hu).2⟩
    · exact h.1 A ha'
  · intro A ha D hd
    rcases Finset.mem_insert.mp ha with he | ha'
    · rcases Finset.mem_insert.mp hd with hd' | hd'
      · rw [he, hd']
        exact Or.inl (fun _ hx => hx)
      · rw [he]
        exact (hcomp D hd').symm
    · rcases Finset.mem_insert.mp hd with he | hd'
      · rw [he]
        exact hcomp A ha'
      · exact h.2 A ha' D hd'

theorem ridge_completion_iff (K : Finset (Finset V)) (hK : IsFaceComplex K)
    (N : ℕ) (hp : IsPure K N) (C : Finset (Finset V)) (B : Finset V)
    (hb : IsFacet K B) (h : FaceChain C B) (ht : B ∈ C)
    (hn : C.card + 1 = N) (r : ℕ) (hr : 1 ≤ r)
    (hm : r ∉ C.image Finset.card) {L U : Finset V}
    (hl : L = ∅ ∨ L ∈ C) (hu : U ∈ C)
    (hlc : L.card + 1 = r) (huc : U.card = r + 1)
    (D : Finset (Finset V)) :
    D ∈ incidentFacets (subdivision K) C ↔
      ∃ E : Finset V, L ⊆ E ∧ E ⊆ U ∧ E.card = r ∧ D = insert E C := by
  have hbc := hp.2 B hb
  constructor
  · intro hd
    obtain ⟨hf, hs⟩ := (mem_incidentFacets _ _ _).mp hd
    have hdc := (subdivision_preserves_purity K hK N hp).2 D hf
    obtain ⟨E, he, hen, heq⟩ := face_one_extension hs (by omega)
    obtain ⟨F, hf', hc⟩ := (subdivision_facet_iff K hK hp.1 D).mp hf
    have hBF := (hc.1.1 B (hs ht)).2
    have hFB := hb.2 F hf'.1 hBF
    have hchain : FaceChain D B := by simpa [hFB] using hc.1
    have hfull := full_chain_rank_image D B hchain.1 hchain.2 (by omega)
    have hrb : r ≤ B.card := by
      have hh := Finset.card_le_card (h.1 U hu).2
      omega
    have hri : r ∈ D.image Finset.card := by
      rw [hfull]
      exact Finset.mem_Icc.mpr ⟨hr, hrb⟩
    obtain ⟨A, ha, hac⟩ := Finset.mem_image.mp hri
    have haE : A = E := by
      rw [heq] at ha
      exact (Finset.mem_insert.mp ha).elim id (fun hh => False.elim (hm (Finset.mem_image.mpr ⟨A, hh, hac⟩)))
    have hec : E.card = r := by simpa [haE] using hac
    refine ⟨E, ?_, ?_, hec, heq⟩
    · rcases hl with hl' | hl'
      · simp [hl']
      · exact chain_rank_orders_faces (hchain.2 L (hs hl') E he) (by omega)
    · exact chain_rank_orders_faces (hchain.2 E he U (hs hu)) (by omega)
  · rintro ⟨E, hle, heu, hec, rfl⟩
    obtain ⟨hen, hc⟩ := ridge_intermediate_comparable C B h r hr hm hl hu hlc huc hle heu hec
    have hcard : (insert E C).card = B.card := by
      rw [Finset.card_insert_of_not_mem hen]
      omega
    exact (mem_incidentFacets _ _ _).mpr
      ⟨(subdivision_facet_iff K hK hp.1 _).mpr ⟨B, hb, full_chain_is_maximal _ _ hc hcard⟩,
        Finset.subset_insert E C⟩

theorem ridge_interior_exactly_two (K : Finset (Finset V)) (hK : IsFaceComplex K)
    (N : ℕ) (hp : IsPure K N) (C : Finset (Finset V)) (B : Finset V)
    (hb : IsFacet K B) (h : FaceChain C B) (ht : B ∈ C)
    (hn : C.card + 1 = N) :
    (incidentFacets (subdivision K) C).card = 2 := by
  classical
  have hbc := hp.2 B hb
  obtain ⟨r, hr, hrb, hm, hall⟩ := ridge_missing_nonmaximal_rank C B h ht (by omega)
  obtain ⟨L, U, hl, hu, hlc, huc, hlu⟩ := ridge_adjacent_faces C B h r hr hrb hall
  obtain ⟨E, F, hef, hiff⟩ := face_two_intermediates hlu (by omega)
  have he := (hiff E).mpr (Or.inl rfl)
  have hf := (hiff F).mpr (Or.inr rfl)
  have hen : E ∉ C := fun hh => hm (Finset.mem_image.mpr ⟨E, hh, by omega⟩)
  have hfn : F ∉ C := fun hh => hm (Finset.mem_image.mpr ⟨F, hh, by omega⟩)
  apply Finset.card_eq_two.mpr
  refine ⟨insert E C, insert F C, ?_, ?_⟩
  · intro heq
    have hh : E ∈ insert F C := by rw [← heq]; exact Finset.mem_insert_self E C
    exact (Finset.mem_insert.mp hh).elim hef hen
  · ext D
    rw [ridge_completion_iff K hK N hp C B hb h ht hn r hr hm hl hu hlc huc]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨G, hlg, hgu, hgc, rfl⟩
      rcases (hiff G).mp ⟨hlg, hgu, by omega⟩ with hg | hg
      · exact Or.inl (by rw [hg])
      · exact Or.inr (by rw [hg])
    · rintro (rfl | rfl)
      · exact ⟨E, he.1, he.2.1, by omega, rfl⟩
      · exact ⟨F, hf.1, hf.2.1, by omega, rfl⟩
end WP14.Sperner

namespace WP14.Sperner
open Finset
variable {V : Type*} [DecidableEq V]

theorem ridge_full_chain_top (C : Finset (Finset V)) (A : Finset V)
    (h : FaceChain C A) (hc : C.card = A.card) (ha : A.Nonempty) :
    A ∈ C := by
  have hi := full_chain_rank_image C A h.1 h.2 hc
  have hm : A.card ∈ C.image Finset.card := by
    rw [hi]
    exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr ha, le_rfl⟩
  obtain ⟨B, hb, hbc⟩ := Finset.mem_image.mp hm
  have he := Finset.eq_of_subset_of_card_le (h.1 B hb).2 (by omega)
  simpa [he] using hb

theorem ridge_top_extension_chain (C : Finset (Finset V)) (A B : Finset V)
    (h : FaceChain C A) (hc : C.card = A.card)
    (hab : A ⊆ B) (hb : A.card + 1 = B.card) :
    B ∉ C ∧ MaximalFaceChain (insert B C) B := by
  have hn : B ∉ C := by
    intro hm
    have hh := Finset.card_le_card (h.1 B hm).2
    omega
  have hbn : B.Nonempty := Finset.card_pos.mp (by omega)
  have hchain : FaceChain (insert B C) B := by
    refine ⟨?_, ?_⟩
    · intro E he
      rcases Finset.mem_insert.mp he with he | he
      · rw [he]
        exact ⟨hbn, fun _ hx => hx⟩
      · exact ⟨(h.1 E he).1, (h.1 E he).2.trans hab⟩
    · intro E he F hf
      rcases Finset.mem_insert.mp he with he | he
      · rcases Finset.mem_insert.mp hf with hf | hf
        · rw [he, hf]
          exact Or.inl (fun _ hx => hx)
        · rw [he]
          exact Or.inr ((h.1 F hf).2.trans hab)
      · rcases Finset.mem_insert.mp hf with hf | hf
        · rw [hf]
          exact Or.inl ((h.1 E he).2.trans hab)
        · exact h.2 E he F hf
  exact ⟨hn, full_chain_is_maximal _ _ hchain (by rw [Finset.card_insert_of_not_mem hn]; omega)⟩

theorem ridge_top_completion_mem (K : Finset (Finset V)) (hK : IsFaceComplex K)
    (N : ℕ) (hp : IsPure K N) (C : Finset (Finset V)) (A B : Finset V)
    (h : FaceChain C A) (hc : C.card = A.card) (ha : A.card + 1 = N)
    (hb : B ∈ incidentFacets K A) :
    insert B C ∈ incidentFacets (subdivision K) C := by
  obtain ⟨hf, hs⟩ := (mem_incidentFacets K A B).mp hb
  have hbc := hp.2 B hf
  obtain ⟨_, hm⟩ := ridge_top_extension_chain C A B h hc hs (by omega)
  exact (mem_incidentFacets _ _ _).mpr
    ⟨(subdivision_facet_iff K hK hp.1 _).mpr ⟨B, hf, hm⟩, Finset.subset_insert B C⟩

theorem ridge_top_completion_iff (K : Finset (Finset V)) (hK : IsFaceComplex K)
    (N : ℕ) (hp : IsPure K N) (C : Finset (Finset V)) (A : Finset V)
    (h : FaceChain C A) (hc : C.card = A.card) (ha : A.card + 1 = N)
    (D : Finset (Finset V)) :
    D ∈ incidentFacets (subdivision K) C ↔
      ∃ B ∈ incidentFacets K A, D = insert B C := by
  constructor
  · intro hd
    obtain ⟨hf, hs⟩ := (mem_incidentFacets _ _ _).mp hd
    obtain ⟨B, hb, hm⟩ := (subdivision_facet_iff K hK hp.1 D).mp hf
    have hbc := hp.2 B hb
    have hab : A ⊆ B := by
      by_cases han : A.Nonempty
      · exact (hm.1.1 A (hs (ridge_full_chain_top C A h hc han))).2
      · have he := Finset.not_nonempty_iff_eq_empty.mp han
        simp [he]
    have hbd : B ∈ D := ridge_full_chain_top D B hm.1
      (maximal_chain_is_full D B hm) (Finset.card_pos.mp (by omega))
    have hbn : B ∉ C := by
      intro hh
      have hle := Finset.card_le_card (h.1 B hh).2
      omega
    have hi : insert B C ⊆ D := by
      intro E he
      rcases Finset.mem_insert.mp he with he | he
      · simpa [he] using hbd
      · exact hs he
    have heq := Finset.eq_of_subset_of_card_le hi (by
      rw [Finset.card_insert_of_not_mem hbn, maximal_chain_is_full D B hm]
      omega)
    exact ⟨B, (mem_incidentFacets K A B).mpr ⟨hb, hab⟩, heq.symm⟩
  · rintro ⟨B, hb, rfl⟩
    exact ridge_top_completion_mem K hK N hp C A B h hc ha hb

theorem ridge_top_completion_injective (K : Finset (Finset V))
    (N : ℕ) (hp : IsPure K N) (C : Finset (Finset V)) (A : Finset V)
    (h : FaceChain C A) (ha : A.card + 1 = N) :
    Set.InjOn (fun B : Finset V => insert B C) (↑(incidentFacets K A) : Set (Finset V)) := by
  intro B hb E he heq
  have hb' := (mem_incidentFacets K A B).mp (Finset.mem_coe.mp hb)
  have hbc := hp.2 B hb'.1
  have hbn : B ∉ C := by
    intro hh
    have hle := Finset.card_le_card (h.1 B hh).2
    omega
  change insert B C = insert E C at heq
  have hh : B ∈ insert E C := by rw [← heq]; exact Finset.mem_insert_self B C
  exact (Finset.mem_insert.mp hh).elim id (fun hh => False.elim (hbn hh))

theorem ridge_inherited_incidence (K : Finset (Finset V)) (hK : IsFaceComplex K)
    (N : ℕ) (hp : IsPure K N) (C : Finset (Finset V)) (A : Finset V)
    (h : FaceChain C A) (hc : C.card = A.card) (ha : A.card + 1 = N) :
    (incidentFacets (subdivision K) C).card = (incidentFacets K A).card := by
  classical
  have heq : incidentFacets (subdivision K) C =
      (incidentFacets K A).image (fun B => insert B C) := by
    ext D
    rw [ridge_top_completion_iff K hK N hp C A h hc ha, Finset.mem_image]
    constructor
    · rintro ⟨B, hb, he⟩
      exact ⟨B, hb, he.symm⟩
    · rintro ⟨B, hb, he⟩
      exact ⟨B, hb, he.symm⟩
  rw [heq]
  exact Finset.card_image_of_injOn (ridge_top_completion_injective K N hp C A h ha)
end WP14.Sperner

namespace WP14.Sperner

open Finset

variable {V : Type*} [DecidableEq V]

theorem subdivision_ridge_classification
    (K : Finset (Finset V))
    (hK : IsFaceComplex K)
    (N : ℕ) (hp : IsPure K N)
    (C : Finset (Finset V))
    (hc : C ∈ subdivision K)
    (hn : C.card + 1 = N) :
    (∃ B, IsFacet K B ∧ FaceChain C B ∧ B ∈ C) ∨
    (∃ A ∈ K, FaceChain C A ∧
      C.card = A.card ∧ A.card + 1 = N) := by
  classical
  obtain ⟨D, hd, hCD⟩ :=
    face_exists_facet (subdivision K) C hc
  obtain ⟨B, hb, hD⟩ :=
    (subdivision_facet_iff K hK hp.1 D).mp hd
  have hbc := hp.2 B hb
  have hCB : FaceChain C B :=
    ⟨fun E he => hD.1.1 E (hCD he),
      fun E he F hf => hD.1.2 E (hCD he) F (hCD hf)⟩
  by_cases ht : B ∈ C
  · exact Or.inl ⟨B, hb, hCB, ht⟩
  · right
    by_cases hne : C.Nonempty
    · obtain ⟨A, ha, htop⟩ :=
        subdivision_chain_has_top K C hc hne
      have hAK := ((mem_subdivision K C).mp hc).1 A ha
      have hAB := (hCB.1 A ha).2
      have hABne : A ≠ B := by
        intro he
        exact ht (he ▸ ha)
      have hlt : A.card < B.card := by
        by_contra h
        exact hABne
          (Finset.eq_of_subset_of_card_le hAB (by omega))
      have hCA : FaceChain C A :=
        ⟨fun E he => ⟨(hCB.1 E he).1, htop E he⟩,
          hCB.2⟩
      have hle := chain_rank_card_le C A
        (fun E he => ⟨(hCA.1 E he).2, (hCA.1 E he).1⟩)
        hCA.2
      exact ⟨A, hAK.1, hCA, by omega, by omega⟩
    · have he : C = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hne
      have hempty : (∅ : Finset V) ∈ K :=
        hK B hb.1 ∅ (by simp)
      refine ⟨∅, hempty, ?_, ?_, ?_⟩
      · simp [FaceChain, he]
      · simp [he]
      · simpa [he] using hn

theorem subdivision_ridge_incidence_one_or_two
    (K : Finset (Finset V))
    (hK : IsFaceComplex K)
    (N : ℕ) (hp : IsPure K N)
    (hinc : ∀ A ∈ K, A.card + 1 = N →
      (incidentFacets K A).card = 1 ∨
      (incidentFacets K A).card = 2)
    (C : Finset (Finset V))
    (hc : C ∈ subdivision K)
    (hn : C.card + 1 = N) :
    (incidentFacets (subdivision K) C).card = 1 ∨
    (incidentFacets (subdivision K) C).card = 2 := by
  rcases subdivision_ridge_classification K hK N hp C hc hn
    with ⟨B, hb, hCB, ht⟩ | ⟨A, ha, hCA, heq, hr⟩
  · exact Or.inr
      (ridge_interior_exactly_two K hK N hp C B hb hCB ht hn)
  · rw [ridge_inherited_incidence K hK N hp C A hCA heq hr]
    exact hinc A ha hr

theorem subdivision_boundary_ridge_iff
    (K : Finset (Finset V))
    (hK : IsFaceComplex K)
    (N : ℕ) (hp : IsPure K N)
    (C : Finset (Finset V))
    (hc : C ∈ subdivision K)
    (hn : C.card + 1 = N) :
    (incidentFacets (subdivision K) C).card = 1 ↔
      ∃ A ∈ K, FaceChain C A ∧
        C.card = A.card ∧ A.card + 1 = N ∧
        (incidentFacets K A).card = 1 := by
  constructor
  · intro hi
    rcases subdivision_ridge_classification K hK N hp C hc hn
      with ⟨B, hb, hCB, ht⟩ | ⟨A, ha, hCA, heq, hr⟩
    · have htwo :=
        ridge_interior_exactly_two K hK N hp C B hb hCB ht hn
      omega
    · refine ⟨A, ha, hCA, heq, hr, ?_⟩
      rw [← ridge_inherited_incidence K hK N hp C A hCA heq hr]
      exact hi
  · rintro ⟨A, ha, hCA, heq, hr, hi⟩
    rw [ridge_inherited_incidence K hK N hp C A hCA heq hr]
    exact hi

end WP14.Sperner

namespace WP14.Sperner

open Finset

variable {V : Type*} [DecidableEq V]

noncomputable def boundaryRidges
    (K : Finset (Finset V)) (N : ℕ) :
    Finset (Finset V) := by
  classical
  exact K.filter fun A =>
    A.card + 1 = N ∧
    (incidentFacets K A).card = 1

noncomputable def boundaryComplex
    (K : Finset (Finset V)) (N : ℕ) :
    Finset (Finset V) := by
  classical
  exact insert ∅
    ((boundaryRidges K N).biUnion
      fun A => A.powerset)

theorem mem_boundaryRidges
    (K : Finset (Finset V)) (N : ℕ)
    (A : Finset V) :
    A ∈ boundaryRidges K N ↔
      A ∈ K ∧ A.card + 1 = N ∧
      (incidentFacets K A).card = 1 := by
  classical
  unfold boundaryRidges
  exact Finset.mem_filter

theorem mem_boundaryComplex
    (K : Finset (Finset V)) (N : ℕ)
    (D : Finset V) :
    D ∈ boundaryComplex K N ↔
      D = ∅ ∨
      ∃ A ∈ K, A.card + 1 = N ∧
        (incidentFacets K A).card = 1 ∧
        D ⊆ A := by
  classical
  unfold boundaryComplex
  rw [Finset.mem_insert]
  constructor
  · rintro (he | h)
    · exact Or.inl he
    · obtain ⟨A, ha, hd⟩ :=
        Finset.mem_biUnion.mp h
      obtain ⟨hk, hr, hi⟩ :=
        (mem_boundaryRidges K N A).mp ha
      exact Or.inr
        ⟨A, hk, hr, hi,
          Finset.mem_powerset.mp hd⟩
  · rintro (he | ⟨A, hk, hr, hi, hd⟩)
    · exact Or.inl he
    · exact Or.inr
        (Finset.mem_biUnion.mpr
          ⟨A,
            (mem_boundaryRidges K N A).mpr
              ⟨hk, hr, hi⟩,
            Finset.mem_powerset.mpr hd⟩)

theorem boundaryComplex_isFaceComplex
    (K : Finset (Finset V)) (N : ℕ) :
    IsFaceComplex (boundaryComplex K N) := by
  intro D hd E he
  apply (mem_boundaryComplex K N E).mpr
  rcases (mem_boundaryComplex K N D).mp hd
    with h | ⟨A, ha, hr, hi, hs⟩
  · left
    subst D
    exact Finset.eq_of_subset_of_card_le
      he (by simp)
  · exact Or.inr
      ⟨A, ha, hr, hi, he.trans hs⟩

theorem boundaryComplex_zero
    (K : Finset (Finset V)) :
    boundaryComplex K 0 = {∅} := by
  classical
  ext D
  rw [mem_boundaryComplex, Finset.mem_singleton]
  constructor
  · rintro (he | ⟨A, ha, hr, hi, hs⟩)
    · exact he
    · omega
  · exact Or.inl

theorem boundaryComplex_one
    (K : Finset (Finset V)) :
    boundaryComplex K 1 = {∅} := by
  classical
  ext D
  rw [mem_boundaryComplex, Finset.mem_singleton]
  constructor
  · rintro (he | ⟨A, ha, hr, hi, hs⟩)
    · exact he
    · have hc := Finset.card_le_card hs
      have hz : D.card = 0 := by omega
      exact Finset.card_eq_zero.mp hz
  · exact Or.inl

theorem faceChain_extend_to_full
    (C : Finset (Finset V))
    (A : Finset V)
    (h : FaceChain C A) :
    ∃ R : Finset (Finset V),
      FaceChain R A ∧
      C ⊆ R ∧ R.card = A.card := by
  classical
  have hK : IsFaceComplex A.powerset := by
    intro B hb D hd
    exact Finset.mem_powerset.mpr
      (hd.trans (Finset.mem_powerset.mp hb))
  have ha : A ∈ A.powerset :=
    Finset.mem_powerset.mpr (fun _ hx => hx)
  have hc : C ∈ subdivision A.powerset :=
    faceChain_mem_subdivision A.powerset hK ha h
  obtain ⟨R, hr, hCR⟩ :=
    face_exists_facet (subdivision A.powerset) C hc
  obtain ⟨B, hb, hm⟩ :=
    (subdivision_facet_iff A.powerset hK
      ⟨A, ha⟩ R).mp hr
  have he : A = B :=
    hb.2 A ha (Finset.mem_powerset.mp hb.1)
  subst B
  exact ⟨R, hm.1, hCR,
    maximal_chain_is_full R A hm⟩

theorem subdivision_boundaryComplex
    (K : Finset (Finset V))
    (hK : IsFaceComplex K)
    (N : ℕ) (hp : IsPure K N) :
    boundaryComplex (subdivision K) N =
      subdivision (boundaryComplex K N) := by
  classical
  ext C
  constructor
  · intro hc
    rcases (mem_boundaryComplex
      (subdivision K) N C).mp hc
      with he | ⟨R, hr, hn, hi, hCR⟩
    · subst C
      exact subdivision_empty_mem _
    · obtain ⟨A, ha, hRA, _, hN, hI⟩ :=
        (subdivision_boundary_ridge_iff
          K hK N hp R hr hn).mp hi
      apply (mem_subdivision
        (boundaryComplex K N) C).mpr
      refine ⟨?_, ?_⟩
      · intro D hd
        have hD := hRA.1 D (hCR hd)
        exact ⟨
          (mem_boundaryComplex K N D).mpr
            (Or.inr ⟨A, ha, hN, hI, hD.2⟩),
          hD.1⟩
      · intro D hd E he
        exact hRA.2 D (hCR hd) E (hCR he)
  · intro hc
    apply (mem_boundaryComplex
      (subdivision K) N C).mpr
    by_cases hne : C.Nonempty
    · right
      obtain ⟨D, hd, ht⟩ :=
        subdivision_chain_has_top
          (boundaryComplex K N) C hc hne
      have hD :=
        ((mem_subdivision
          (boundaryComplex K N) C).mp hc).1 D hd
      rcases (mem_boundaryComplex K N D).mp hD.1
        with he | ⟨A, ha, hN, hI, hDA⟩
      · subst D
        simpa using hD.2
      · have hCA : FaceChain C A :=
          ⟨fun E he =>
            ⟨((mem_subdivision
              (boundaryComplex K N) C).mp hc).1 E he |>.2,
              (ht E he).trans hDA⟩,
            ((mem_subdivision
              (boundaryComplex K N) C).mp hc).2⟩
        obtain ⟨R, hRA, hCR, hcard⟩ :=
          faceChain_extend_to_full C A hCA
        have hr : R ∈ subdivision K :=
          faceChain_mem_subdivision K hK ha hRA
        have hn : R.card + 1 = N := by omega
        have hi :=
          (subdivision_boundary_ridge_iff
            K hK N hp R hr hn).mpr
              ⟨A, ha, hRA, hcard, hN, hI⟩
        exact ⟨R, hr, hn, hi, hCR⟩
    · exact Or.inl
        (Finset.not_nonempty_iff_eq_empty.mp hne)

end WP14.Sperner

namespace WP14.Sperner

universe u

def IterVertex (V : Type u) : ℕ → Type u
  | 0 => V
  | n + 1 => Finset (IterVertex V n)

instance iterVertexDecidableEq
    (V : Type u) [DecidableEq V] (n : ℕ) :
    DecidableEq (IterVertex V n) := by
  induction n with
  | zero =>
      change DecidableEq V
      infer_instance
  | succ n ih =>
      change DecidableEq (Finset (IterVertex V n))
      letI := ih
      infer_instance

variable {V : Type u} [DecidableEq V]

noncomputable def iterSubdivision
    (K : Finset (Finset V)) :
    (n : ℕ) → Finset (Finset (IterVertex V n))
  | 0 => K
  | n + 1 => subdivision (iterSubdivision K n)

theorem iterSubdivision_zero (K : Finset (Finset V)) :
    iterSubdivision K 0 = K := by
  rfl

theorem iterSubdivision_succ (K : Finset (Finset V)) (n : ℕ) :
    iterSubdivision K (n + 1) = subdivision (iterSubdivision K n) := by
  rfl

end WP14.Sperner

namespace WP14.Sperner

universe u
variable {V : Type u} [DecidableEq V]

theorem iterSubdivision_isFaceComplex
    (K : Finset (Finset V))
    (hK : IsFaceComplex K) (n : ℕ) :
    IsFaceComplex (iterSubdivision K n) := by
  cases n with
  | zero =>
      rw [iterSubdivision_zero]
      exact hK
  | succ n =>
      rw [iterSubdivision_succ]
      exact subdivision_isFaceComplex (iterSubdivision K n)

theorem iterSubdivision_preserves_purity
    (K : Finset (Finset V))
    (hK : IsFaceComplex K)
    (N : ℕ) (hp : IsPure K N) (n : ℕ) :
    IsPure (iterSubdivision K n) N := by
  induction n with
  | zero =>
      rw [iterSubdivision_zero]
      exact hp
  | succ n ih =>
      rw [iterSubdivision_succ]
      exact subdivision_preserves_purity (iterSubdivision K n)
        (iterSubdivision_isFaceComplex K hK n) N ih

theorem iterSubdivision_ridge_incidence_one_or_two
    (K : Finset (Finset V))
    (hK : IsFaceComplex K)
    (N : ℕ) (hp : IsPure K N)
    (hinc : ∀ A ∈ K, A.card + 1 = N →
      (incidentFacets K A).card = 1 ∨
      (incidentFacets K A).card = 2)
    (n : ℕ) :
    ∀ C : Finset (IterVertex V n), C ∈ iterSubdivision K n →
      C.card + 1 = N →
      (incidentFacets (iterSubdivision K n) C).card = 1 ∨
      (incidentFacets (iterSubdivision K n) C).card = 2 := by
  induction n with
  | zero =>
      rw [iterSubdivision_zero]
      exact hinc
  | succ n ih =>
      rw [iterSubdivision_succ]
      intro C hc hn
      exact subdivision_ridge_incidence_one_or_two
        (iterSubdivision K n)
        (iterSubdivision_isFaceComplex K hK n) N
        (iterSubdivision_preserves_purity K hK N hp n)
        ih C hc hn

end WP14.Sperner

namespace WP14.Sperner

universe u
variable {V : Type u} [DecidableEq V]

theorem iterSubdivision_boundaryComplex
    (K : Finset (Finset V))
    (hK : IsFaceComplex K)
    (N : ℕ) (hp : IsPure K N)
    (n : ℕ) :
    boundaryComplex (iterSubdivision K n) N =
      iterSubdivision (boundaryComplex K N) n := by
  induction n with
  | zero =>
      simp only [iterSubdivision_zero]
  | succ n ih =>
      simp only [iterSubdivision_succ]
      rw [subdivision_boundaryComplex
        (iterSubdivision K n)
        (iterSubdivision_isFaceComplex K hK n)
        N
        (iterSubdivision_preserves_purity K hK N hp n)]
      rw [ih]

end WP14.Sperner

namespace WP14.Sperner

universe u
variable {V : Type u} [DecidableEq V]

def iterCarrier (V : Type u) [DecidableEq V] :
    (n : ℕ) → IterVertex V n → Finset V
  | 0, v => {v}
  | n + 1, A => A.biUnion (iterCarrier V n)

def faceCarrier (n : ℕ) (F : Finset (IterVertex V n)) : Finset V :=
  F.biUnion (iterCarrier V n)

theorem iterCarrier_zero (v : V) :
    iterCarrier V 0 v = {v} := by
  rfl

theorem iterCarrier_succ (n : ℕ) (A : Finset (IterVertex V n)) :
    iterCarrier V (n + 1) A = A.biUnion (iterCarrier V n) := by
  rfl

theorem faceCarrier_zero (F : Finset V) :
    faceCarrier 0 F = F := by
  ext v
  change v ∈ F.biUnion (iterCarrier V 0) ↔ v ∈ F
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨w, hw, hv⟩
    rw [iterCarrier_zero] at hv
    have he : v = w := Finset.mem_singleton.mp hv
    exact he.symm ▸ hw
  · intro hv
    exact ⟨v, hv, by rw [iterCarrier_zero]; simp⟩

theorem faceCarrier_succ (n : ℕ)
    (C : Finset (IterVertex V (n + 1))) :
    faceCarrier (n + 1) C = C.biUnion (faceCarrier n) := by
  rfl

theorem faceCarrier_mono (n : ℕ)
    {F G : Finset (IterVertex V n)} (h : F ⊆ G) :
    faceCarrier n F ⊆ faceCarrier n G := by
  intro v hv
  unfold faceCarrier at hv ⊢
  obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.mp hv
  exact Finset.mem_biUnion.mpr ⟨w, h hw, hvw⟩

theorem iterCarrier_subset_faceCarrier (n : ℕ)
    {F : Finset (IterVertex V n)} {w : IterVertex V n}
    (hw : w ∈ F) :
    iterCarrier V n w ⊆ faceCarrier n F := by
  intro v hv
  unfold faceCarrier
  exact Finset.mem_biUnion.mpr ⟨w, hw, hv⟩

end WP14.Sperner

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

theorem tp09_fixedpoint_row_cancellation {J : Type*} [MeasurableSpace J]
    (μ : Measure (J × ℝ)) (ha : RowAE μ)
    (P : NormalizedInputs J) (K : Kernels J)
    (T : region μ → region μ)
    (hT : ∀ f : region μ, (fun z => (T f).val z) =ᵐ[μ]
      responseFunction μ (normalizedInputs μ ha P) K f)
    (f : region μ) (hf : T f = f) (j : J) :
    ∀ᵐ u ∂μh, P.p0 j u -
      ((band (normalizedInputs μ ha P)).p f j).p u +
      P.W j u * responseFunction μ (normalizedInputs μ ha P) K f (j,u) = 0 := by
  have hresp := hT f
  rw [hf] at hresp
  have he := (representative_ae μ f).symm.trans hresp
  have hr := (ha (fun z => representative μ f z =
    responseFunction μ (normalizedInputs μ ha P) K f z)).1 he j
  filter_upwards [hr] with u hu
  rw [normalized_formula, hu]
  ring

theorem tp09_physical_fixedpoint_cancellation {J : Type*}
    [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
    (P : NormalizedInputs J) (a : J → ℝ) (β : ℝ)
    (hw : Measurable (weight P.W (fun k v => a k + v^2) β))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => a k + v^2) β (j,u) ∂μh) < ⊤)
    (K : Kernels J)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hfixed : let μ := weighted P.W (fun k v => a k + v^2) β
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) →
        ∃ f, T f = f) :
    let μ := weighted P.W (fun k v => a k + v^2) β
    let ha := weighted_rows P.W (fun k v => a k + v^2) β hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    ∃ f : region μ, ∀ j, ∀ᵐ u ∂μh, P.p0 j u -
      ((band (normalizedInputs μ ha P)).p f j).p u +
      P.W j u * responseFunction μ (normalizedInputs μ ha P) K f (j,u) = 0 := by
  obtain ⟨_, _, _, _, T, hc, hk, hT⟩ :=
    tp08_physical_weighted_certificate P a β hw hs K hb
  obtain ⟨f, hf⟩ := hfixed T hc hk
  exact ⟨f, fun j => tp09_fixedpoint_row_cancellation _ _ P K T hT f hf j⟩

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

-- Global local finiteness of the actual integer-spin discretization.
-- Row finiteness alone does not establish this conclusion.
theorem tp09_integer_spin_bounded_atoms {X : Type*}
    (A : DensityBand ℤ X) (f : X) (R : ℝ) :
    {z : ℤ × ℕ | rowEnergy (A.p f z.1) (A.local_rec f z.1)
      (z.1 : ℝ) z.2 ≤ R}.Finite := by
  classical
  let N : ℤ := ⌈R⌉
  let S : Finset ℤ := Finset.Icc (-N) N
  let B : ℤ → Finset ℕ := fun j =>
    (row_energy_bounded_indices_finite (A.p f j) (A.local_rec f j)
      (j : ℝ) R).toFinset
  let F : Finset (ℤ × ℕ) := S.biUnion (fun j => (B j).image (Prod.mk j))
  apply F.finite_toSet.subset
  intro z hz
  change rowEnergy (A.p f z.1) (A.local_rec f z.1) (z.1 : ℝ) z.2 ≤ R at hz
  have hj : |(z.1 : ℝ)| ≤ R := by
    unfold rowEnergy at hz
    linarith [sq_nonneg (barycenter (A.p f z.1) (A.local_rec f z.1) z.2)]
  have hN : R ≤ (N : ℝ) := Int.le_ceil R
  have hbounds := abs_le.mp (hj.trans hN)
  have hjS : z.1 ∈ S := by
    apply Finset.mem_Icc.mpr
    constructor
    · exact_mod_cast hbounds.1
    · exact_mod_cast hbounds.2
  have hnB : z.2 ∈ B z.1 := by
    exact (Set.Finite.mem_toFinset
      (row_energy_bounded_indices_finite (A.p f z.1) (A.local_rec f z.1)
        (z.1 : ℝ) R)).mpr hz
  change z ∈ F
  exact Finset.mem_biUnion.mpr ⟨z.1, hjS, Finset.mem_image.mpr ⟨z.2, hnB, Prod.eta z⟩⟩

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

-- At the fixed point the residual continuum contributes the zero measure.
theorem tp09_fixedpoint_residual_measure_zero {J : Type*} [MeasurableSpace J]
    (μ : Measure (J × ℝ)) (ha : RowAE μ)
    (P : NormalizedInputs J) (K : Kernels J)
    (T : region μ → region μ)
    (hT : ∀ f : region μ, (fun z => (T f).val z) =ᵐ[μ]
      responseFunction μ (normalizedInputs μ ha P) K f)
    (f : region μ) (hf : T f = f) (j : J) :
    μh.withDensity (fun u => ENNReal.ofReal (|P.p0 j u -
      ((band (normalizedInputs μ ha P)).p f j).p u +
      P.W j u * responseFunction μ (normalizedInputs μ ha P) K f (j,u)|)) = 0 := by
  have he := tp09_fixedpoint_row_cancellation μ ha P K T hT f hf j
  have hz : (fun u => ENNReal.ofReal (|P.p0 j u -
      ((band (normalizedInputs μ ha P)).p f j).p u +
      P.W j u * responseFunction μ (normalizedInputs μ ha P) K f (j,u)|)) =ᵐ[μh]
      (fun _ => (0 : ℝ≥0∞)) := by
    filter_upwards [he] with u hu
    simp [hu]
  rw [withDensity_congr_ae hz]
  simp

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint
open Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert
open MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

theorem tp09_fixedpoint_residual_pairing_zero
    {J : Type*} [MeasurableSpace J]
    (μ : Measure (J × ℝ))
    (ha : RowAE μ)
    (P : NormalizedInputs J)
    (K : Kernels J)
    (T : region μ → region μ)
    (hT : ∀ f : region μ,
      (fun z => (T f).val z) =ᵐ[μ]
        responseFunction μ
          (normalizedInputs μ ha P) K f)
    (f : region μ)
    (hf : T f = f)
    (j : J)
    (g : ℝ → ℝ) :
    (∫ u, g u *
      (P.p0 j u -
        ((band (normalizedInputs μ ha P)).p f j).p u +
        P.W j u *
          responseFunction μ
            (normalizedInputs μ ha P) K f (j,u))
      ∂μh) = 0 := by
  have hr :=
    tp09_fixedpoint_row_cancellation
      μ ha P K T hT f hf j
  calc
    _ = ∫ u, (0 : ℝ) ∂μh := by
      apply integral_congr_ae
      filter_upwards [hr] with u hu
      rw [hu, mul_zero]
    _ = 0 := by simp

end
end WP14.Terminal

namespace Wariorge.ContinuityThermalOutput
open MeasureTheory Set Filter Wariorge.UniformGlobalResponse Wariorge.Quantile Wariorge.QuantilePopulation
open scoped BigOperators Topology
variable {ι α : Type*} (A : DensityBand ι α)
theorem tp10_thermal_assembly {ο : Type*} (v : α) (Jin : ι → ℝ)
    (f d dd : ο → ℝ → ι → ℝ → ℝ) (W : ο → ℝ → ℝ)
    (J : ο → ℝ) (β C : ℝ) (hC : 0 ≤ C)
    (hbudget : (C/8)*(∑' i, budget A i) ≤ 1)
    (hW : ∀ j, IntegrableOn (fun y => W j y*Real.exp (-β*(|J j|+y^2))) (Ici 0) volume)
    (hW0 : ∀ j, ∀ᵐ y ∂((volume : Measure ℝ).restrict (Ici 0)), 0 ≤ W j y)
    (hthermal : Summable (fun j => ∫ y in Ici (0 : ℝ), W j y*Real.exp (-β*(|J j|+y^2)) ∂volume))
    (hm : ∀ j (z : ι × ℕ), AEStronglyMeasurable
      (fun y => response A v z.1 z.2 (f j y z.1)) ((volume : Measure ℝ).restrict (Ici 0)))
    (hreg : ∀ j, ∀ᵐ y ∂((volume : Measure ℝ).restrict (Ici 0)),
      (∀ i, Measurable (f j y i)) ∧ (∀ i x, HasDerivAt (f j y i) (d j y i x) x) ∧
      (∀ i x, HasDerivAt (d j y i) (dd j y i x) x) ∧ (∀ i x, |dd j y i x| ≤ C))
    (hβ : 0 ≤ β)
    (hq : ∀ i, IntegrableOn (fun x => A.q i x * Real.exp (-β*(|Jin i|+x^2))) (Ici 0) volume)
    (hs : Summable (thermalEnvelope A Jin β))
    (hqhalf : ∀ i, IntegrableOn (fun x => A.q i x * Real.exp (-(β/2)*(|Jin i|+x^2))) (Ici 0) volume)
    (hshalf : Summable (thermalEnvelope A Jin (β/2))) :
    Summable (fun z : ι × ℕ => atomWeight A v Jin β z.1 z.2 + removedWeight A v Jin β z.1 z.2) ∧
    Summable (fun z : ο × (ι × ℕ) => ∫ y in Ici (0 : ℝ),
      (W z.1 y*Real.exp (-β*(|J z.1|+y^2)))*
        |response A v z.2.1 z.2.2 (f z.1 y z.2.1)| ∂volume) ∧
      (∑' z : ο × (ι × ℕ), ∫ y in Ici (0 : ℝ),
        (W z.1 y*Real.exp (-β*(|J z.1|+y^2)))*
          |response A v z.2.1 z.2.2 (f z.1 y z.2.1)| ∂volume) ≤
      ∑' j, ∫ y in Ici (0 : ℝ), W j y*Real.exp (-β*(|J j|+y^2)) ∂volume := by
  refine ⟨?_, output_thermal_global A v f d dd W J β C hC hbudget hW hW0 hthermal hm hreg⟩
  exact (atoms_global_thermal A v Jin β hβ hqhalf hshalf).1.add (removed_global_thermal A v Jin β hq hs).1
end Wariorge.ContinuityThermalOutput

namespace Wariorge.ContinuityThermalOutput
open MeasureTheory Set Filter
open scoped BigOperators Topology
theorem tp10_weighted_response_interchange {X I : Type*} [MeasurableSpace X] [Countable I]
    (μ : Measure X)
    (r : I → X → ℝ) (w k : X → ℝ) (e : X → ℝ)
    (hw : Measurable w) (hk : Measurable k)
    (he : Integrable e μ) (he0 : ∀ᵐ x ∂μ, 0 ≤ e x)
    (hdom : ∀ᵐ x ∂μ, |w x*k x| ≤ e x)
    (hr : ∀ i, AEStronglyMeasurable (r i) μ)
    (h : ∀ᵐ x ∂μ, Summable (fun i => |r i x|) ∧ (∑' i, |r i x|) ≤ 1) :
    (∑' i, ∫ x, w x*k x*r i x ∂μ) =
      ∫ x, w x*k x*(∑' i, r i x) ∂μ := by
  obtain ⟨hi,hs,_⟩ := integrated_absolute_budget μ r e 1 zero_le_one he he0 hr h
  let F : I → X → ℝ := fun i x => w x*k x*r i x
  have hb (i : I) : ∀ᵐ x ∂μ, ‖F i x‖ ≤ e x*|r i x| := by
    filter_upwards [hdom] with x hx
    change ‖w x*k x*r i x‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hF (i : I) : Integrable (F i) μ :=
    (hi i).mono' ((hw.mul hk).aestronglyMeasurable.mul (hr i)) (hb i)
  have hn : Summable (fun i => ∫ x, ‖F i x‖ ∂μ) := by
    apply Summable.of_nonneg_of_le (fun i => integral_nonneg (fun _ => norm_nonneg _)) _ hs
    intro i
    exact integral_mono_ae (hF i).norm (hi i) (hb i)
  rw [integral_tsum_of_summable_integral_norm hF hn]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  change (∑' i, w x*k x*r i x) = _
  exact tsum_mul_left

end Wariorge.ContinuityThermalOutput

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

theorem tp10_compensation_interchange
    {J : Type*} [Countable J] {X : Type*}
    (D : Inputs J X) (K : Kernels J) (f : X) (j : J)
    (w k e : ℝ → ℝ) (hw : Measurable w) (hk : Measurable k)
    (he : Integrable e μh) (he0 : ∀ᵐ u ∂μh, 0 ≤ e u)
    (hdom : ∀ᵐ u ∂μh, |w u * k u| ≤ e u)
    (hb : (K.C / 8) * (∑' i, budget (band D) i) ≤ 1) :
    (∑' z : J × ℕ, ∫ u, w u * k u *
      term (band D) (positiveWrapper K) f j u z ∂μh) =
    ∫ u, w u * k u * Phi (band D) (positiveWrapper K) f j u ∂μh := by
  unfold Phi
  apply Wariorge.ContinuityThermalOutput.tp10_weighted_response_interchange
    μh _ w k e hw hk he he0 hdom
  · intro z
    exact (term_measurable (band D) (positiveWrapper K) f j z).aestronglyMeasurable
  · filter_upwards [exact_budget D K j] with u hu
    exact ⟨(hu f).1, (hu f).2.trans hb⟩

theorem tp10_signed_compensation_test
    {J : Type*} [MeasurableSpace J] [Countable J]
    (μ : Measure (J × ℝ)) (ha : RowAE μ)
    (P : NormalizedInputs J) (K : Kernels J)
    (T : region μ → region μ)
    (hT : ∀ f : region μ, (fun z => (T f).val z) =ᵐ[μ]
      responseFunction μ (normalizedInputs μ ha P) K f)
    (f : region μ) (hf : T f = f) (j : J)
    (k e : ℝ → ℝ) (hk : Measurable k)
    (he : Integrable e μh) (he0 : ∀ᵐ u ∂μh, 0 ≤ e u)
    (hdom : ∀ᵐ u ∂μh, |P.W j u * k u| ≤ e u)
    (hb : (K.C / 8) * (∑' i, budget (band (normalizedInputs μ ha P)) i) ≤ 1) :
    (∑' z : J × ℕ, ∫ u, P.W j u * k u *
      term (band (normalizedInputs μ ha P)) (positiveWrapper K) f j u z ∂μh) =
    ∫ u, k u * (((band (normalizedInputs μ ha P)).p f j).p u - P.p0 j u) ∂μh := by
  rw [tp10_compensation_interchange (normalizedInputs μ ha P) K f j
    (P.W j) k e (P.Wmeas j) hk he he0 hdom hb]
  have hr := tp09_fixedpoint_row_cancellation μ ha P K T hT f hf j
  apply integral_congr_ae
  filter_upwards [hr] with u hu
  change P.W j u * k u * responseFunction μ (normalizedInputs μ ha P) K f (j,u) =
    k u * (((band (normalizedInputs μ ha P)).p f j).p u - P.p0 j u)
  linear_combination k u * hu
end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open MacM.ST.M03
theorem tp10_removed_test_sum
    (P : HalfLineDensity)
    (hrec : ∀ R : ℝ, 0 ≤ R → IntegrableOn (fun x => (P.p x)⁻¹) (Icc 0 R) volume)
    (k : ℝ → ℝ)
    (hi : Integrable (fun x => P.p x * k x) Wariorge.WeakStarFixedPoint.μh) :
    (∑' n : ℕ, ∫ x, k x ∂(quantileCell P hrec n).measure) =
      ∫ x, P.p x * k x ∂Wariorge.WeakStarFixedPoint.μh := by
  have hs : Ioi (boundary P 0) ⊆ Ici (0 : ℝ) := by
    rw [boundary_zero]
    exact fun x hx => (show (0 : ℝ) < x from hx).le
  have hi' : IntegrableOn (fun x => P.p x * k x) (Ici 0) volume := by
    simpa only [Wariorge.WeakStarFixedPoint.μh, IntegrableOn] using hi
  have ht := cell_integral_exact P (fun x => P.p x * k x) 0 (hi'.mono_set hs)
  rw [boundary_zero] at ht
  simp only [Nat.zero_add] at ht
  rw [show (∫ x, P.p x * k x ∂Wariorge.WeakStarFixedPoint.μh) =
      ∫ x in Ioi (0 : ℝ), P.p x * k x ∂volume by
        unfold Wariorge.WeakStarFixedPoint.μh
        exact integral_Ici_eq_integral_Ioi]
  rw [← ht]
  apply tsum_congr
  intro n
  rw [density_integral]
  rfl
end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open Wariorge.Quantile Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03
theorem tp10_row_spectral_expansion
    {J : Type*} [MeasurableSpace J] [Countable J]
    (μ : Measure (J × ℝ)) (ha : RowAE μ)
    (P : NormalizedInputs J) (K : Kernels J)
    (T : region μ → region μ)
    (hT : ∀ f : region μ, (fun z => (T f).val z) =ᵐ[μ]
      responseFunction μ (normalizedInputs μ ha P) K f)
    (f : region μ) (hf : T f = f) (j : J)
    (seed : Measure ℝ) (k e : ℝ → ℝ)
    (hk : Measurable k)
    (he : Integrable e μh) (he0 : ∀ᵐ u ∂μh, 0 ≤ e u)
    (hdom : ∀ᵐ u ∂μh, |P.W j u * k u| ≤ e u)
    (hb : (K.C / 8) * (∑' i, budget (band (normalizedInputs μ ha P)) i) ≤ 1)
    (hp : Integrable (fun u => ((band (normalizedInputs μ ha P)).p f j).p u * k u) μh)
    (hp0 : Integrable (fun u => P.p0 j u * k u) μh) :
    let A := band (normalizedInputs μ ha P)
    let F := ∫ u, k u ∂seed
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
end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open scoped BigOperators Topology

def tp10_balanced_contribution {J : Type*}
    (a d : J × ℕ → ℝ) (C : J × (J × ℕ) → ℝ)
    (z : J × ℕ) : ℝ :=
  a z - d z + (tsum (fun j : J => C (j,z)))

theorem tp10_global_spectral_expansion
    {J : Type*} [Countable J]
    (F B : J → ℝ)
    (a d : J × ℕ → ℝ)
    (C : J × (J × ℕ) → ℝ)
    (href : Summable (fun j => F j + B j))
    (ha : Summable (fun z => |a z|))
    (hd : Summable (fun z => |d z|))
    (hC : Summable (fun z => |C z|))
    (hrow : ∀ j : J,
      F j + (tsum (fun n : ℕ => a (j,n))) =
        (F j + B j) + (tsum (fun n : ℕ => a (j,n))) -
        (tsum (fun n : ℕ => d (j,n))) + (tsum (fun z : J × ℕ => C (j,z)))) :
    (tsum (fun j : J => F j + tsum (fun n : ℕ => a (j,n)))) =
      (tsum (fun j : J => F j + B j)) +
      (tsum (tp10_balanced_contribution a d C)) := by
  have ha' : Summable a :=
    Summable.of_norm_bounded _ ha (fun i => by rw [Real.norm_eq_abs])
  have hd' : Summable d :=
    Summable.of_norm_bounded _ hd (fun i => by rw [Real.norm_eq_abs])
  have hC' : Summable C :=
    Summable.of_norm_bounded _ hC (fun i => by rw [Real.norm_eq_abs])
  have hCt : Summable (fun z : J × ℕ => tsum (fun j : J => C (j,z))) :=
    hC'.prod_symm.prod
  have hbalanced :
      (tsum (tp10_balanced_contribution a d C)) =
      (tsum (fun j : J => tsum (fun n : ℕ => a (j,n)))) -
      (tsum (fun j : J => tsum (fun n : ℕ => d (j,n)))) +
      (tsum (fun j : J => tsum (fun z : J × ℕ => C (j,z)))) := by
    unfold tp10_balanced_contribution
    rw [(ha'.sub hd').tsum_add hCt, ha'.tsum_sub hd',
      ha'.tsum_prod, hd'.tsum_prod]
    exact congrArg
      (fun x => (tsum (fun j : J => tsum (fun n : ℕ => a (j,n)))) -
        (tsum (fun j : J => tsum (fun n : ℕ => d (j,n)))) + x)
      hC'.prod_symm.tsum_comm.symm
  have hsum :
      (tsum (fun j : J => F j + tsum (fun n : ℕ => a (j,n)))) =
      (tsum (fun j : J => F j + B j)) +
      (tsum (fun j : J => tsum (fun n : ℕ => a (j,n)))) -
      (tsum (fun j : J => tsum (fun n : ℕ => d (j,n)))) +
      (tsum (fun j : J => tsum (fun z : J × ℕ => C (j,z)))) := by
    calc
      _ = tsum (fun j : J => (F j + B j) + (tsum (fun n : ℕ => a (j,n))) -
          (tsum (fun n : ℕ => d (j,n))) + (tsum (fun z : J × ℕ => C (j,z)))) :=
        tsum_congr hrow
      _ = _ := by
        rw [((href.add ha'.prod).sub hd'.prod).tsum_add hC'.prod,
          (href.add ha'.prod).tsum_sub hd'.prod, href.tsum_add ha'.prod]
  rw [hbalanced, hsum]
  ring
end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

theorem tp10_global_compensation_domination
    {J : Type*} [Countable J] {X : Type*}
    (D : Inputs J X) (K : Kernels J) (f : X)
    (e : J → ℝ → ℝ)
    (he : ∀ j, Integrable (e j) μh)
    (he0 : ∀ j, ∀ᵐ u ∂μh, 0 ≤ e j u)
    (hs : Summable (fun j => ∫ u, e j u ∂μh))
    (hb : (K.C / 8) * (tsum (fun i => budget (band D) i)) ≤ 1) :
    Summable (fun z : J × (J × ℕ) => ∫ u, e z.1 u *
      |term (band D) (positiveWrapper K) f z.1 u z.2| ∂μh) ∧
    (tsum (fun z : J × (J × ℕ) => ∫ u, e z.1 u *
      |term (band D) (positiveWrapper K) f z.1 u z.2| ∂μh)) ≤
      tsum (fun j => ∫ u, e j u ∂μh) := by
  let a : J → (J × ℕ) → ℝ := fun j z => ∫ u, e j u *
    |term (band D) (positiveWrapper K) f j u z| ∂μh
  let B : J → ℝ := fun j => ∫ u, e j u ∂μh
  have ha (j : J) (z : J × ℕ) : 0 ≤ a j z := by
    apply integral_nonneg_of_ae
    filter_upwards [he0 j] with u hu
    exact mul_nonneg hu (abs_nonneg _)
  have hB (j : J) : 0 ≤ B j := integral_nonneg_of_ae (he0 j)
  have hr (j : J) : Summable (a j) ∧ tsum (a j) ≤ B j := by
    obtain ⟨_, hsum, hbound⟩ :=
      Wariorge.ContinuityThermalOutput.integrated_absolute_budget μh
        (fun (z : J × ℕ) u => term (band D) (positiveWrapper K) f j u z)
        (e j) 1 zero_le_one (he j) (he0 j)
        (fun z => (term_measurable (band D) (positiveWrapper K) f j z).aestronglyMeasurable)
        (by
          filter_upwards [exact_budget D K j] with u hu
          exact ⟨(hu f).1, (hu f).2.trans hb⟩)
    exact ⟨hsum, by simpa only [one_mul] using hbound⟩
  apply Wariorge.InfiniteCellAssembly.pair_summable_and_bound a B ha _ hs hB
  intro j S
  exact ((hr j).1.sum_le_tsum S (fun z _ => ha j z)).trans (hr j).2

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

theorem tp10_signed_global_compensation_summable
    {J : Type*} [Countable J] {X : Type*}
    (D : Inputs J X) (K : Kernels J) (f : X)
    (w k e : J → ℝ → ℝ)
    (hw : ∀ j, Measurable (w j)) (hk : ∀ j, Measurable (k j))
    (he : ∀ j, Integrable (e j) μh)
    (he0 : ∀ j, ∀ᵐ u ∂μh, 0 ≤ e j u)
    (hdom : ∀ j, ∀ᵐ u ∂μh, |w j u * k j u| ≤ e j u)
    (hs : Summable (fun j => ∫ u, e j u ∂μh))
    (hb : (K.C / 8) * (tsum (fun i => budget (band D) i)) ≤ 1) :
    Summable (fun z : J × (J × ℕ) => |∫ u, w z.1 u * k z.1 u *
      term (band D) (positiveWrapper K) f z.1 u z.2 ∂μh|) := by
  have hglobal := (tp10_global_compensation_domination D K f e he he0 hs hb).1
  apply Summable.of_nonneg_of_le (fun z => abs_nonneg _) _ hglobal
  intro z
  let R : ℝ → ℝ := fun u => term (band D) (positiveWrapper K) f z.1 u z.2
  let F : ℝ → ℝ := fun u => w z.1 u * k z.1 u * R u
  obtain ⟨hi, _, _⟩ :=
    Wariorge.ContinuityThermalOutput.integrated_absolute_budget μh
      (fun (a : J × ℕ) u => term (band D) (positiveWrapper K) f z.1 u a)
      (e z.1) 1 zero_le_one (he z.1) (he0 z.1)
      (fun a => (term_measurable (band D) (positiveWrapper K) f z.1 a).aestronglyMeasurable)
      (by
        filter_upwards [exact_budget D K z.1] with u hu
        exact ⟨(hu f).1, (hu f).2.trans hb⟩)
  have hbound : ∀ᵐ u ∂μh, ‖F u‖ ≤ e z.1 u * |R u| := by
    filter_upwards [hdom z.1] with u hu
    change ‖w z.1 u * k z.1 u * R u‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)
  have hF : Integrable F μh :=
    (hi z.2).mono' (((hw z.1).mul (hk z.1)).aestronglyMeasurable.mul
      (term_measurable (band D) (positiveWrapper K) f z.1 z.2).aestronglyMeasurable) hbound
  change |∫ u, F u ∂μh| ≤ ∫ u, e z.1 u * |R u| ∂μh
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm F).trans
    (integral_mono_ae hF.norm (hi z.2) hbound)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open Wariorge.Quantile Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

theorem tp10_thermal_cell_summability
    {J : Type*} [Countable J] {X : Type*}
    (D : Inputs J X) (f : X) (spin : J → ℝ) (β : ℝ)
    (hβ : 0 ≤ β)
    (hq : ∀ j, IntegrableOn (fun u => (band D).q j u *
      Real.exp (-β*(|spin j|+u^2))) (Ici 0) volume)
    (hs : Summable (thermalEnvelope (band D) spin β))
    (hqhalf : ∀ j, IntegrableOn (fun u => (band D).q j u *
      Real.exp (-(β/2)*(|spin j|+u^2))) (Ici 0) volume)
    (hshalf : Summable (thermalEnvelope (band D) spin (β/2))) :
    Summable (fun z : J × ℕ =>
      |Real.exp (-β*(|spin z.1|+
        (Wariorge.QuantilePopulation.barycenter ((band D).p f z.1)
          ((band D).local_rec f z.1) z.2)^2))|) ∧
    Summable (fun z : J × ℕ =>
      |∫ u, Real.exp (-β*(|spin z.1|+u^2))
        ∂(quantileCell ((band D).p f z.1) ((band D).local_rec f z.1) z.2).measure|) := by
  constructor
  · have h := (atoms_global_thermal (band D) f spin β hβ hqhalf hshalf).1
    simpa only [atomWeight, Wariorge.QuantilePopulation.rowEnergy,
      abs_of_nonneg (Real.exp_pos _).le] using h
  · have h := (removed_global_thermal (band D) f spin β hq hs).1
    have hn (z : J × ℕ) : 0 ≤ removedWeight (band D) f spin β z.1 z.2 := by
      unfold removedWeight
      exact integral_nonneg (fun u => (Real.exp_pos _).le)
    have hh : Summable (fun z : J × ℕ => |removedWeight (band D) f spin β z.1 z.2|) := by
      simpa only [abs_of_nonneg (hn _)] using h
    simpa only [removedWeight] using hh

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open Wariorge.Quantile Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

theorem tp10_thermal_global_spectral_expansion
    {J : Type*} [MeasurableSpace J] [Countable J]
    (μ : Measure (J × ℝ)) (ha : RowAE μ)
    (P : NormalizedInputs J) (K : Kernels J)
    (T : region μ → region μ)
    (hT : ∀ f : region μ, (fun z => (T f).val z) =ᵐ[μ]
      responseFunction μ (normalizedInputs μ ha P) K f)
    (f : region μ) (hf : T f = f)
    (seed : J → Measure ℝ) (spin : J → ℝ) (β : ℝ)
    (hβ : 0 ≤ β)
    (hq : ∀ j, IntegrableOn (fun u => (P.p0 j u + P.W j u) *
      Real.exp (-β*(|spin j|+u^2))) (Ici 0) volume)
    (hs : Summable (thermalEnvelope (band (normalizedInputs μ ha P)) spin β))
    (hqhalf : ∀ j, IntegrableOn (fun u => (P.p0 j u + P.W j u) *
      Real.exp (-(β/2)*(|spin j|+u^2))) (Ici 0) volume)
    (hshalf : Summable (thermalEnvelope (band (normalizedInputs μ ha P)) spin (β/2)))
    (hseed : Summable (fun j => ∫ u, Real.exp (-β*(|spin j|+u^2)) ∂seed j))
    (hb : (K.C / 8) * (tsum (fun i => budget (band (normalizedInputs μ ha P)) i)) ≤ 1) :
    let A := band (normalizedInputs μ ha P)
    let k : J → ℝ → ℝ := fun j u => Real.exp (-β*(|spin j|+u^2))
    let F : J → ℝ := fun j => ∫ u, k j u ∂seed j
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
  let k : J → ℝ → ℝ := fun j u => Real.exp (-β*(|spin j|+u^2))
  let e : J → ℝ → ℝ := fun j u => (P.p0 j u + P.W j u) * k j u
  have hk (j : J) : Measurable (k j) := by dsimp [k]; fun_prop
  have he (j : J) : Integrable (e j) μh := hq j
  have he0 (j : J) : ∀ᵐ u ∂μh, 0 ≤ e j u := by
    filter_upwards [P.positive j] with u hu
    exact mul_nonneg (by linarith [hu.1,hu.2]) (Real.exp_pos _).le
  have hdom (j : J) : ∀ᵐ u ∂μh, |P.W j u * k j u| ≤ e j u := by
    filter_upwards [P.positive j] with u hu
    rw [abs_of_nonneg (mul_nonneg hu.1.le (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right (by linarith [hu.1,hu.2]) (Real.exp_pos _).le
  have heq (j : J) : (∫ u, e j u ∂μh) = thermalEnvelope A spin β j := by
    unfold thermalEnvelope
    exact integral_Ici_eq_integral_Ioi
  have hes : Summable (fun j => ∫ u, e j u ∂μh) := by
    simpa only [heq] using hs
  have hp0 (j : J) : Integrable (fun u => P.p0 j u * k j u) μh := by
    apply (he j).mono' ((P.p0meas j).mul (hk j)).aestronglyMeasurable
    filter_upwards [P.positive j] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [hu.1,hu.2]) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right (by linarith [hu.1]) (Real.exp_pos _).le
  have hBs : Summable (fun j => ∫ u, P.p0 j u * k j u ∂μh) := by
    apply Summable.of_nonneg_of_le _ _ hes
    · intro j
      apply integral_nonneg_of_ae
      filter_upwards [P.positive j] with u hu
      exact mul_nonneg (by linarith [hu.1,hu.2]) (Real.exp_pos _).le
    · intro j
      apply integral_mono_ae (hp0 j) (he j)
      filter_upwards [P.positive j] with u hu
      exact mul_le_mul_of_nonneg_right (by linarith [hu.1]) (Real.exp_pos _).le
  obtain ⟨hat, hdt⟩ := tp10_thermal_cell_summability D f spin β hβ hq hs hqhalf hshalf
  apply tp10_global_spectral_expansion
    (fun j : J => ∫ u, k j u ∂seed j)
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
    exact tp10_row_spectral_expansion μ ha P K T hT f hf j (seed j) (k j) (e j)
      (hk j) (he j) (he0 j) (hdom j) hb
      (thermal_density_integrable A f spin β j (hq j)) (hp0 j)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open Wariorge.Quantile Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

theorem tp10_spinful_atomic_test_summability
    {J : Type*} [Countable J] {X : Type*}
    (D : Inputs J X) (f : X) (spin : J → ℝ) (β : ℝ)
    (hβ : 0 ≤ β)
    (hqhalf : ∀ j, IntegrableOn (fun u => (band D).q j u *
      Real.exp (-(β/2)*(|spin j|+u^2))) (Ici 0) volume)
    (hshalf : Summable (thermalEnvelope (band D) spin (β/2)))
    (k : J → ℝ → ℝ)
    (hk : ∀ j u, 0 ≤ u → |k j u| ≤ Real.exp (-β*(|spin j|+u^2))) :
    Summable (fun z : J × ℕ => |k z.1
      (Wariorge.QuantilePopulation.barycenter ((band D).p f z.1)
        ((band D).local_rec f z.1) z.2)|) := by
  have h := (atoms_global_thermal (band D) f spin β hβ hqhalf hshalf).1
  apply Summable.of_nonneg_of_le (fun z => abs_nonneg _) _ h
  intro z
  unfold atomWeight Wariorge.QuantilePopulation.rowEnergy
  exact hk z.1 _ (Wariorge.QuantilePopulation.barycenter_positive
    ((band D).p f z.1) ((band D).local_rec f z.1) z.2).le

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open Wariorge.Quantile Wariorge.CellResponse Wariorge.CellMeasure
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

theorem tp10_spinful_removed_test_summability
    {J : Type*} [Countable J] {X : Type*}
    (D : Inputs J X) (f : X) (spin : J → ℝ) (β : ℝ)
    (hq : ∀ j, IntegrableOn (fun u => (band D).q j u *
      Real.exp (-β*(|spin j|+u^2))) (Ici 0) volume)
    (hs : Summable (thermalEnvelope (band D) spin β))
    (k : J → ℝ → ℝ) (hm : ∀ j, Measurable (k j))
    (hk : ∀ j u, 0 ≤ u → |k j u| ≤ Real.exp (-β*(|spin j|+u^2))) :
    Summable (fun z : J × ℕ => |∫ u, k z.1 u ∂(quantileCell
      ((band D).p f z.1) ((band D).local_rec f z.1) z.2).measure|) := by
  have h := (removed_global_thermal (band D) f spin β hq hs).1
  apply Summable.of_nonneg_of_le (fun z => abs_nonneg _) _ h
  intro z
  let P := (band D).p f z.1
  let c := quantileCell P ((band D).local_rec f z.1) z.2
  let g : ℝ → ℝ := fun u => Real.exp (-β*(|spin z.1|+u^2))
  have hg : Integrable g c.measure := by
    apply (density_integrable_iff c g).2
    have hi := thermal_density_integrable (band D) f spin β z.1 (hq z.1)
    exact hi.mono_set (fun x hx => (boundary_spec P z.2).1.trans hx.1)
  have hdom : ∀ᵐ u ∂c.measure, ‖k z.1 u‖ ≤ g u := by
    filter_upwards [density_measure_support c] with u hu
    rw [Real.norm_eq_abs]
    exact hk z.1 u ((boundary_spec P z.2).1.trans hu.1)
  have hi : Integrable (k z.1) c.measure :=
    hg.mono' (hm z.1).aestronglyMeasurable hdom
  change |∫ u, k z.1 u ∂c.measure| ≤ ∫ u, g u ∂c.measure
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm (k z.1)).trans
    (integral_mono_ae hi.norm hg hdom)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open Wariorge.Quantile Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03
theorem tp10_dominated_global_spectral_expansion
    {J : Type*} [MeasurableSpace J] [Countable J]
    (μ : Measure (J × ℝ)) (ha : RowAE μ)
    (P : NormalizedInputs J) (K : Kernels J)
    (T : region μ → region μ)
    (hT : ∀ f : region μ, (fun z => (T f).val z) =ᵐ[μ]
      responseFunction μ (normalizedInputs μ ha P) K f)
    (f : region μ) (hf : T f = f)
    (seed : J → Measure ℝ) (spin : J → ℝ) (β : ℝ)
    (hβ : 0 ≤ β)
    (hq : ∀ j, IntegrableOn (fun u => (P.p0 j u + P.W j u) *
      Real.exp (-β*(|spin j|+u^2))) (Ici 0) volume)
    (hs : Summable (thermalEnvelope (band (normalizedInputs μ ha P)) spin β))
    (hqhalf : ∀ j, IntegrableOn (fun u => (P.p0 j u + P.W j u) *
      Real.exp (-(β/2)*(|spin j|+u^2))) (Ici 0) volume)
    (hshalf : Summable (thermalEnvelope (band (normalizedInputs μ ha P)) spin (β/2)))
    (k : J → ℝ → ℝ) (hk : ∀ j, Measurable (k j))
    (hkdom : ∀ j u, 0 ≤ u → |k j u| ≤ Real.exp (-β*(|spin j|+u^2)))
    (hseed : Summable (fun j => ∫ u, k j u ∂seed j))
    (hb : (K.C / 8) * (tsum (fun i => budget (band (normalizedInputs μ ha P)) i)) ≤ 1) :
    let A := band (normalizedInputs μ ha P)
    let F : J → ℝ := fun j => ∫ u, k j u ∂seed j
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
    (fun j : J => ∫ u, k j u ∂seed j)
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
    exact tp10_row_spectral_expansion μ ha P K T hT f hf j (seed j) (k j) (e j)
      (hk j) (he j) (he0 j) (hdom j) hb
      (hp j) (hp0 j)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open scoped BigOperators

theorem tp10_consistency_transfer {T I : Type*}
    (g : T → T) (Z Zref : T → ℝ) (Q : I → T → ℝ)
    (hexp : ∀ t, Z t = Zref t + tsum (fun z => Q z t))
    (href : ∀ t, Zref (g t) = Zref t)
    (hcell : ∀ z t, Q z (g t) = Q z t) :
    ∀ t, Z (g t) = Z t := by
  intro t
  have hc : tsum (fun z => Q z (g t)) = tsum (fun z => Q z t) :=
    tsum_congr (fun z => hcell z t)
  rw [hexp (g t), hexp t, href t, hc]

theorem tp10_spectral_consistency {T J : Type*} [Countable J]
    (g : T → T) (F B : T → J → ℝ)
    (a d : T → J × ℕ → ℝ) (C : T → J × (J × ℕ) → ℝ)
    (hrefsum : ∀ t, Summable (fun j => F t j + B t j))
    (ha : ∀ t, Summable (fun z => |a t z|))
    (hd : ∀ t, Summable (fun z => |d t z|))
    (hC : ∀ t, Summable (fun z => |C t z|))
    (hrow : ∀ t (j : J),
      F t j + tsum (fun n : ℕ => a t (j,n)) =
        (F t j + B t j) + tsum (fun n : ℕ => a t (j,n)) -
        tsum (fun n : ℕ => d t (j,n)) + tsum (fun z : J × ℕ => C t (j,z)))
    (href : ∀ t, tsum (fun j => F (g t) j + B (g t) j) =
      tsum (fun j => F t j + B t j))
    (hcell : ∀ z t, tp10_balanced_contribution (a (g t)) (d (g t)) (C (g t)) z =
      tp10_balanced_contribution (a t) (d t) (C t) z) :
    ∀ t, tsum (fun j : J => F (g t) j + tsum (fun n : ℕ => a (g t) (j,n))) =
      tsum (fun j : J => F t j + tsum (fun n : ℕ => a t (j,n))) := by
  apply tp10_consistency_transfer g
    (fun t => tsum (fun j : J => F t j + tsum (fun n : ℕ => a t (j,n))))
    (fun t => tsum (fun j : J => F t j + B t j))
    (fun z t => tp10_balanced_contribution (a t) (d t) (C t) z)
  · intro t
    exact tp10_global_spectral_expansion (F t) (B t) (a t) (d t) (C t)
      (hrefsum t) (ha t) (hd t) (hC t) (hrow t)
  · exact href
  · exact hcell

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open scoped BigOperators
theorem tp10_simultaneous_spectral_consistency {Λ T J : Type*} [Countable J]
    (g : Λ → T → T) (F B : T → J → ℝ)
    (a d : T → J × ℕ → ℝ) (C : T → J × (J × ℕ) → ℝ)
    (hrefsum : ∀ t, Summable (fun j => F t j + B t j))
    (ha : ∀ t, Summable (fun z => |a t z|))
    (hd : ∀ t, Summable (fun z => |d t z|))
    (hC : ∀ t, Summable (fun z => |C t z|))
    (hrow : ∀ t (j : J),
      F t j + tsum (fun n : ℕ => a t (j,n)) =
        (F t j + B t j) + tsum (fun n : ℕ => a t (j,n)) -
        tsum (fun n : ℕ => d t (j,n)) + tsum (fun z : J × ℕ => C t (j,z)))
    (href : ∀ ell t, tsum (fun j => F (g ell t) j + B (g ell t) j) =
      tsum (fun j => F t j + B t j))
    (hcell : ∀ ell z t, tp10_balanced_contribution (a (g ell t)) (d (g ell t)) (C (g ell t)) z =
      tp10_balanced_contribution (a t) (d t) (C t) z) :
    ∀ ell t, tsum (fun j : J => F (g ell t) j + tsum (fun n : ℕ => a (g ell t) (j,n))) =
      tsum (fun j : J => F t j + tsum (fun n : ℕ => a t (j,n))) := by
  intro ell
  exact tp10_spectral_consistency (g ell) F B a d C hrefsum ha hd hC hrow
    (href ell) (hcell ell)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03
theorem tp10_common_fixedpoint {J : Type*}
    [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
    (P : NormalizedInputs J) (a : J → ℝ) (β : ℝ)
    (hw : Measurable (weight P.W (fun k v => a k + v^2) β))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => a k + v^2) β (j,u) ∂μh) < ⊤)
    (K : Kernels J)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hfixed : let μ := weighted P.W (fun k v => a k + v^2) β
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) →
        ∃ f, T f = f) :
    let μ := weighted P.W (fun k v => a k + v^2) β
    let ha := weighted_rows P.W (fun k v => a k + v^2) β hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    ∃ (T : region μ → region μ) (f : region μ),
      (∀ v : region μ, (fun z => (T v).val z) =ᵐ[μ]
        responseFunction μ (normalizedInputs μ ha P) K v) ∧
      T f = f ∧
      (∀ j, ∀ᵐ u ∂μh, P.p0 j u -
        ((band (normalizedInputs μ ha P)).p f j).p u +
        P.W j u * responseFunction μ (normalizedInputs μ ha P) K f (j,u) = 0) := by
  obtain ⟨_, _, _, _, T, hc, hk, hT⟩ :=
    tp08_physical_weighted_certificate P a β hw hs K hb
  obtain ⟨f, hf⟩ := hfixed T hc hk
  exact ⟨T, f, hT, hf, fun j => tp09_fixedpoint_row_cancellation _ _ P K T hT f hf j⟩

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

def tp10_spectral_measure {J X : Type*} [MeasurableSpace J]
    (A : DensityBand J X) (f : X) (seed : Measure (J × ℝ)) :
    Measure (J × ℝ) :=
  seed + Measure.sum (fun z : J × ℕ =>
    Measure.dirac (z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2))

theorem tp10_spectral_measure_apply {J X : Type*} [MeasurableSpace J]
    (A : DensityBand J X) (f : X) (seed : Measure (J × ℝ))
    (S : Set (J × ℝ)) (hS : MeasurableSet S) :
    tp10_spectral_measure A f seed S =
      seed S + tsum (fun z : J × ℕ =>
        Measure.dirac (z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2) S) := by
  unfold tp10_spectral_measure
  rw [Measure.add_apply, Measure.sum_apply _ hS]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse

theorem tp10_spectral_seed_le {J X : Type*} [MeasurableSpace J]
    (A : DensityBand J X) (f : X) (seed : Measure (J × ℝ)) :
    seed ≤ tp10_spectral_measure A f seed := by
  apply Measure.le_iff.mpr
  intro S hS
  rw [tp10_spectral_measure_apply A f seed S hS]
  exact le_add_of_nonneg_right (zero_le _)

theorem tp10_atom_positive {J X : Type*} (A : DensityBand J X)
    (f : X) (z : J × ℕ) :
    0 < barycenter (A.p f z.1) (A.local_rec f z.1) z.2 :=
  barycenter_positive _ _ _

theorem tp10_atom_injective {J X : Type*} (A : DensityBand J X) (f : X) :
    Function.Injective (fun z : J × ℕ =>
      (z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)) := by
  rintro ⟨j,n⟩ ⟨k,m⟩ h
  have hj : j = k := congrArg Prod.fst h
  subst k
  have hn : n = m := (barycenter_strictMono (A.p f j) (A.local_rec f j)).injective
    (congrArg Prod.snd h)
  subst m
  rfl

theorem tp10_spectral_bounded_finite {X : Type*} [MeasurableSpace ℤ]
    (A : DensityBand ℤ X) (f : X) (seed : Measure (ℤ × ℝ))
    (R : ℝ) (S : Set (ℤ × ℝ)) (hS : MeasurableSet S)
    (hbound : ∀ z ∈ S, |(z.1 : ℝ)| + z.2^2 ≤ R)
    (hseed : seed S < ∞) :
    tp10_spectral_measure A f seed S < ∞ := by
  classical
  let p := fun z : ℤ × ℕ =>
    (z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)
  let B := (tp09_integer_spin_bounded_atoms A f R).toFinset
  have hz : ∀ z : ℤ × ℕ, z ∉ B → Measure.dirac (p z) S = 0 := by
    intro z hn
    rw [Measure.dirac_apply' _ hS, indicator_of_not_mem]
    intro hm
    apply hn
    exact (Set.Finite.mem_toFinset (tp09_integer_spin_bounded_atoms A f R)).mpr
      (hbound (p z) hm)
  rw [tp10_spectral_measure_apply A f seed S hS]
  change seed S + (∑' z, Measure.dirac (p z) S) < ∞
  rw [tsum_eq_sum hz]
  have hle : (∑ z ∈ B, Measure.dirac (p z) S) ≤ ∑ _z ∈ B, (1 : ℝ≥0∞) := by
    apply Finset.sum_le_sum
    intro z _
    simpa only [measure_univ] using
      (measure_mono (subset_univ S) (μ := Measure.dirac (p z)))
  exact ENNReal.add_lt_top.mpr ⟨hseed, hle.trans_lt (by simp)⟩

end
end WP14.Terminal
