import Mathlib
import EMB.Foundations.Part2

/-! Shared foundations, part 3 of 5. -/

open MeasureTheory Set
open scoped ENNReal

namespace MacM.EMB.C01
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal
open Wariorge.CellMeasure Wariorge.CellTaylor Wariorge.ReciprocalWidth
  Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.CellResponse
  Wariorge.ContinuityThermalOutput Wariorge.WeakStarFixedPoint

theorem thermal_to_local (U : ℝ → ℝ) (a β R : ℝ)
    (h : IntegrableOn (fun x => U x*Real.exp (-β*(a+x^2))) (Ici 0) volume) :
    IntegrableOn U (Icc 0 R) volume := by
  have hi := h.mono_set (show Icc (0:ℝ) R ⊆ Ici 0 from fun _ hx => hx.1)
  have hc : Continuous (fun x : ℝ => Real.exp (β*(a+x^2))) := by fun_prop
  have hh := local_mul_continuous _ _ R hi hc
  apply hh.congr
  filter_upwards [] with x
  rw [mul_assoc,← Real.exp_add]
  simp

-- Standard inverse AC interface, in integral form, for the actual inverse.
def InverseAC (P : HalfLineDensity) : Prop :=
  (∀ n : ℕ, IntegrableOn (deriv (inverse P)) (Icc (n : ℝ) ((n : ℝ)+1)) volume) ∧
  (∀ s t : ℝ, 0 ≤ s → s ≤ t →
    inverse P t-inverse P s = ∫ x in Icc s t, deriv (inverse P) x ∂volume)

theorem squared_jacobian_integrable (P : HalfLineDensity) (hsub : Substitution P)
    (hd : InverseDerivative P)
    (hi : IntegrableOn (fun x => (P.p x)⁻¹) (Ici 0) volume)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    IntegrableOn (fun x => (deriv (inverse P) x)^2) (Icc s t) volume := by
  let I := Icc (inverse P s) (inverse P t)
  have hI : I ⊆ Ici (0 : ℝ) := fun _ hx => (inverse_spec P s hs).1.trans hx.1
  have he : (fun u => P.p u*((P.p u)⁻¹)^2) =ᵐ[(volume : Measure ℝ).restrict I]
      (fun u => (P.p u)⁻¹) := by
    filter_upwards [local_positive_cell P _ _ (inverse_spec P s hs).1
      (inverse_mono P s t hs hst)] with u hu
    field_simp [ne_of_gt hu] <;> ring
  have hg := (hi.mono_set hI).congr he.symm
  apply (hsub s t hs hst (fun u => ((P.p u)⁻¹)^2) hg).1.congr
  filter_upwards [ae_mono (Measure.restrict_mono
    (show Icc s t ⊆ Ici (0 : ℝ) from fun _ hx => hs.trans hx.1) le_rfl) hd] with x hx
  rw [hx]

theorem actual_cell_poincare (P : HalfLineDensity) (hr : ReciprocalLocal P)
    (hi : IntegrableOn (fun x => (P.p x)⁻¹) (Ici 0) volume)
    (hs : Substitution P) (hd : InverseDerivative P) (ha : InverseAC P)
    (hp : UnitPoincare) (n : ℕ) :
    (∫ u, (u-mean (quantileCell P hr n).measure)^2 ∂(quantileCell P hr n).measure)
      ≤ (∫ u in Icc (boundary P n) (boundary P (n+1)), (P.p u)⁻¹ ∂volume)/Real.pi^2 := by
  let c := quantileCell P hr n
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn1 : (n : ℝ) ≤ (n : ℝ)+1 := by linarith
  have hb1 : inverse P ((n : ℝ)+1) = boundary P (n+1) := by
    simpa only [Nat.cast_add,Nat.cast_one] using inverse_boundary P (n+1)
  have hends : Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1)) =
      Icc c.l c.r := by rw [inverse_boundary,hb1]; rfl
  have hfirst : IntegrableOn (fun u => P.p u*u)
      (Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1))) volume := by
    rw [hends]
    exact (density_integrable_iff c (fun u => u)).mp
      (bounded_moments_integrable c.measure c.l c.r (density_measure_support c)).1
  have hm := (hs (n : ℝ) ((n : ℝ)+1) hn hn1 (fun u => u) hfirst).2
  rw [hends] at hm
  have hmean : (∫ x in Icc (n : ℝ) ((n : ℝ)+1), inverse P x ∂volume) = mean c.measure :=
    hm.trans (barycenter_formula c).symm
  have hsecond : IntegrableOn (fun u => P.p u*(u-mean c.measure)^2)
      (Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1))) volume := by
    rw [hends]
    exact (density_integrable_iff c (fun u => (u-mean c.measure)^2)).mp
      (centered_square_integrable c.measure c.l c.r (mean c.measure) (density_measure_support c))
  have hv := (hs (n : ℝ) ((n : ℝ)+1) hn hn1 (fun u => (u-mean c.measure)^2) hsecond).2
  rw [hends] at hv
  have hpi := hp (inverse P) n (ha.1 n)
    (squared_jacobian_integrable P hs hd hi _ _ hn hn1)
    (fun s t hns hst _ => ha.2 s t (hn.trans hns) hst)
  rw [hmean,hv,squared_jacobian P hs hd hi _ _ hn hn1,hends] at hpi
  change (∫ u, (u-mean c.measure)^2 ∂c.measure) ≤ _
  rw [density_integral]
  exact hpi

end
end MacM.EMB.C01

namespace MacM.EMB.C02
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal
open Wariorge.CellMeasure Wariorge.Quantile Wariorge.QuantilePopulation
  Wariorge.UniformGlobalResponse Wariorge.InfiniteCellAssembly
  Wariorge.WeakStarFixedPoint
open MacM.EMB.C01 MacM.ST.M03

variable {J X : Type*}

structure Inputs (J X : Type*) where
  L : J → ℝ → ℝ
  U : J → ℝ → ℝ
  p : X → J → ℝ → ℝ
  Lmeas : ∀ j : J, Measurable (L j)
  pmeas : ∀ (f : X) (j : J), Measurable (p f j)
  lower : ∀ j : J, ∀ᵐ u : ℝ ∂μh, 0 < L j u ∧ L j u ≤ U j u
  bounds : ∀ (f : X) (j : J), ∀ᵐ u : ℝ ∂μh, L j u ≤ p f j u ∧ p f j u ≤ U j u
  upperLocal : ∀ (j : J) (R : ℝ), 0 ≤ R → IntegrableOn (U j) (Icc 0 R) volume
  recInt : ∀ j : J, IntegrableOn (fun u => (L j u)⁻¹) (Ici 0) volume
  recSum : Summable (fun j => ∫ u in Ioi (0 : ℝ), (L j u)⁻¹ ∂volume)

theorem local_of_envelope (p U : ℝ → ℝ) (hm : Measurable p)
    (hU : ∀ R, 0 ≤ R → IntegrableOn U (Icc 0 R) volume)
    (hb : ∀ᵐ u ∂μh, 0 ≤ p u ∧ p u ≤ U u)
    (R : ℝ) (hR : 0 ≤ R) : IntegrableOn p (Icc 0 R) volume := by
  apply (hU R hR).mono' hm.aestronglyMeasurable
  filter_upwards [ae_mono (local_measure_le R) hb] with u hu
  rw [Real.norm_eq_abs,abs_of_nonneg hu.1]
  exact hu.2

def lowerDensity (D : Inputs J X) (j : J) : HalfLineDensity :=
  weakDensity (D.L j)
    (local_of_envelope _ _ (D.Lmeas j) (D.upperLocal j)
      ((D.lower j).mono (fun _ h => ⟨h.1.le,h.2⟩)))
    ((D.lower j).mono (fun _ h => h.1)) (D.recInt j)

theorem pBounds (D : Inputs J X) (f : X) (j : J) :
    ∀ᵐ u ∂μh, 0 < D.p f j u ∧ D.p f j u ≤ D.U j u := by
  filter_upwards [D.lower j,D.bounds f j] with u hl hp
  exact ⟨hl.1.trans_le hp.1,hp.2⟩

theorem pRec (D : Inputs J X) (f : X) (j : J) :
    IntegrableOn (fun u => (D.p f j u)⁻¹) (Ici 0) volume := by
  apply reciprocal_from_lower _ _ (D.pmeas f j) (D.recInt j)
  filter_upwards [D.lower j,D.bounds f j] with u hl hp
  exact ⟨hl.1,hp.1⟩

def provisional (D : Inputs J X) (f : X) (j : J) : HalfLineDensity :=
  weakDensity (D.p f j)
    (local_of_envelope _ _ (D.pmeas f j) (D.upperLocal j)
      ((pBounds D f j).mono (fun _ h => ⟨h.1.le,h.2⟩)))
    ((pBounds D f j).mono (fun _ h => h.1)) (pRec D f j)

def band (D : Inputs J X) : DensityBand J X where
  p := provisional D
  local_rec := fun f j R _ => (pRec D f j).mono_set (fun _ h => h.1)
  ref := lowerDensity D
  g := fun j u => (D.L j u)⁻¹
  q := D.U
  measurable_p := D.pmeas
  reciprocal_integrable := D.recInt
  reciprocal_nonnegative := fun j => (D.lower j).mono (fun _ h => inv_nonneg.mpr h.1.le)
  reciprocal_envelope := fun f j => by
    filter_upwards [D.lower j,D.bounds f j] with u hl hp
    exact ⟨inv_nonneg.mpr (hl.1.trans_le hp.1).le,
      by simpa only [one_div] using one_div_le_one_div_of_le hl.1 hp.1⟩
  upper_local := D.upperLocal
  upper_envelope := fun f j => (pBounds D f j).mono (fun _ h => ⟨h.1.le,h.2⟩)
  budget_summable := D.recSum

-- Use the same kernel with a positive bookkeeping curvature when C=0.
-- The actual response is independent of that bookkeeping constant.
structure Kernels (J : Type*) where
  C : ℝ
  nonneg : 0 ≤ C
  k : J → J → ℝ → ℝ → ℝ
  k1 : J → J → ℝ → ℝ → ℝ
  k2 : J → J → ℝ → ℝ → ℝ
  joint : ∀ i j : J, Measurable (fun z : ℝ × ℝ => k i j z.1 z.2)
  good : ∀ i j : J, ∀ᵐ v : ℝ ∂μh,
    (∀ u : ℝ, 0 < u → HasDerivAt (k i j v) (k1 i j v u) u) ∧
    (∀ u : ℝ, 0 < u → HasDerivAt (k1 i j v) (k2 i j v u) u) ∧
    (∀ u : ℝ, 0 < u → |k2 i j v u| ≤ C)

def positiveWrapper (K : Kernels J) : KernelInputs J where
  C := if K.C = 0 then 1 else K.C
  C_pos := by
    split_ifs with h
    · norm_num
    · exact lt_of_le_of_ne K.nonneg (Ne.symm h)
  k := K.k
  k1 := K.k1
  k2 := K.k2
  joint := K.joint
  slice_good := fun i j => by
    filter_upwards [K.good i j] with v hv
    refine ⟨hv.1,hv.2.1,fun u hu => (hv.2.2 u hu).trans ?_⟩
    split_ifs with h
    · rw [h]; norm_num
    · exact le_rfl

theorem zero_terms [Countable J] (D : Inputs J X) (K : Kernels J)
    (hz : K.C = 0) (i : J) :
    ∀ᵐ v ∂μh, ∀ f : X, ∀ a : J × ℕ,
      term (band D) (positiveWrapper K) f i v a = 0 := by
  filter_upwards [ae_all_iff.2 (K.good i)] with v hv
  intro f a
  have h := positive_cell_taylor (band D) f a.1 a.2 (K.k i a.1 v)
    (K.k1 i a.1 v) (K.k2 i a.1 v) K.C K.nonneg
    (kernel_slice_measurable (positiveWrapper K) i a.1 v)
    (hv a.1).1 (hv a.1).2.1 (hv a.1).2.2
  rw [hz,zero_div,zero_mul] at h
  exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

theorem exact_budget [Countable J] (D : Inputs J X) (K : Kernels J) (i : J) :
    ∀ᵐ v ∂μh, ∀ f : X,
      Summable (fun a => |term (band D) (positiveWrapper K) f i v a|) ∧
      (∑' a, |term (band D) (positiveWrapper K) f i v a|)
        ≤ (K.C/8)*(∑' j, budget (band D) j) := by
  by_cases hz : K.C = 0
  · filter_upwards [zero_terms D K hz i] with v hv
    intro f
    simp [hv f,hz]
    exact summable_zero
  · filter_upwards [absolute_budget (band D) (positiveWrapper K) i] with v hv
    intro f
    simpa [epsilon,positiveWrapper,hz] using hv f

theorem common_tail [Countable J] [DecidableEq J] (D : Inputs J X)
    (K : Kernels J) (η : ℝ) (hη : 0 < η) :
    ∃ S : Finset (J × ℕ), ∀ i : J, ∀ᵐ v ∂μh, ∀ f : X,
      Summable (fun a => if a ∈ S then 0 else |term (band D) (positiveWrapper K) f i v a|) ∧
      (∑' a, if a ∈ S then 0 else |term (band D) (positiveWrapper K) f i v a|) ≤ η/2 :=
  uniform_absolute_tail (band D) (positiveWrapper K) η hη

theorem response_measurable [Countable J] (D : Inputs J X) (K : Kernels J)
    (f : X) (i : J) : AEMeasurable (Phi (band D) (positiveWrapper K) f i) μh :=
  Phi_aemeasurable _ _ _ _

theorem response_bound [Countable J] (D : Inputs J X) (K : Kernels J)
    (hb : (K.C/8)*(∑' j, budget (band D) j) ≤ 1) (i : J) :
    ∀ᵐ v ∂μh, ∀ f : X, |Phi (band D) (positiveWrapper K) f i v| ≤ 1 := by
  filter_upwards [exact_budget D K i] with v hv
  intro f
  exact ((Wariorge.ResponseContinuityAssembly.signed_sum_abs_bound _ (hv f).1).trans (hv f).2).trans hb

end
end MacM.EMB.C02

namespace MacM.EMB.C02.Hilbert
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.ST.M03
variable {J : Type*} [MeasurableSpace J]

def baseMeasure : Measure (J × ℝ) := Measure.count.prod μh

theorem tp07_baseMeasure_rows :
    (baseMeasure : Measure (J × ℝ)) =
      Measure.sum (fun j : J =>
        Measure.map (Prod.mk j) μh) := by
  letI : SFinite μh := by
    unfold μh
    infer_instance
  unfold baseMeasure Measure.count
  rw [Measure.prod_sum_left]
  simp only [Measure.dirac_prod]

def weight (W : J → ℝ → ℝ) (E : J → ℝ → ℝ) (β : ℝ)
    (z : J × ℝ) : ℝ≥0∞ := ENNReal.ofReal (W z.1 z.2 * Real.exp (-β*E z.1 z.2))

def weighted (W E : J → ℝ → ℝ) (β : ℝ) : Measure (J × ℝ) :=
  (baseMeasure : Measure (J × ℝ)).withDensity (weight W E β)

theorem weighted_finite (W E : J → ℝ → ℝ) (β : ℝ)
    (hm : Measurable (weight W E β))
    (hf : (∫⁻ z, weight W E β z ∂(baseMeasure : Measure (J × ℝ))) < ⊤) :
    IsFiniteMeasure (weighted W E β) := by
  constructor
  unfold weighted
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact hf

theorem weighted_ae (W E : J → ℝ → ℝ) (β : ℝ)
    (hm : Measurable (weight W E β))
    (hp : ∀ᵐ z ∂(baseMeasure : Measure (J × ℝ)), 0 < W z.1 z.2)
    (P : J × ℝ → Prop) :
    (∀ᵐ z ∂weighted W E β, P z) ↔ ∀ᵐ z ∂(baseMeasure : Measure (J × ℝ)), P z := by
  unfold weighted
  rw [ae_withDensity_iff hm]
  constructor
  · intro h
    filter_upwards [h,hp] with z hz hw
    apply hz
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (mul_pos hw (Real.exp_pos _)))
  · intro h
    exact h.mono (fun _ hz _ => hz)

variable {Ω : Type*} [MeasurableSpace Ω]
abbrev H (μ : Measure Ω) := Lp ℝ 2 μ

def region (μ : Measure Ω) : Set (H μ) :=
  {f | ∀ᵐ z ∂μ, |f z| ≤ 1}

theorem region_nonempty (μ : Measure Ω) : (region μ).Nonempty := by
  refine ⟨0,?_⟩
  change ∀ᵐ z ∂μ, |(0 : H μ) z| ≤ 1
  filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ)] with z hz
  rw [hz]; norm_num

theorem region_convex (μ : Measure Ω) : Convex ℝ (region μ) := by
  intro f hf g hg a b ha hb hab
  change ∀ᵐ z ∂μ, |(a • f+b • g) z| ≤ 1
  filter_upwards [Lp.coeFn_add (a • f) (b • g), Lp.coeFn_smul a f,
    Lp.coeFn_smul b g,hf,hg] with z hsum hfa hgb h1 h2
  change (a • f+b • g) z = (a • f) z+(b • g) z at hsum
  change (a • f) z = a*f z at hfa
  change (b • g) z = b*g z at hgb
  rw [hsum,hfa,hgb]
  calc
    _ ≤ |a*f z|+|b*g z| := abs_add_le _ _
    _ ≤ a*1+b*1 := by
      rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
      exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    _ = 1 := by linarith

theorem region_norm_bound (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : H μ) (hf : f ∈ region μ) :
    ‖f‖ ≤ measureUnivNNReal μ ^ ((2 : ℝ≥0∞).toReal)⁻¹ * (1 : ℝ) := by
  apply Lp.norm_le_of_ae_bound (by norm_num)
  change ∀ᵐ z ∂μ, |f z| ≤ 1 at hf
  exact hf.mono (fun _ h => by simpa only [Real.norm_eq_abs] using h)

-- Classical L2 subsequence theorem, isolated rather than assuming closedness.
def AESubsequence (μ : Measure Ω) : Prop :=
  ∀ (f : ℕ → H μ) (g : H μ), Tendsto f atTop (𝓝 g) →
    ∃ n : ℕ → ℕ, StrictMono n ∧
      ∀ᵐ z ∂μ, Tendsto (fun k => f (n k) z) atTop (𝓝 (g z))

theorem tp08_aeSubsequence_proved (μ : Measure Ω) : AESubsequence μ := by
  intro f g h
  exact (MeasureTheory.tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae

set_option synthInstance.maxHeartbeats 200000 in
theorem region_closed (μ : Measure Ω) (hs : AESubsequence μ) :
    IsClosed (region μ) := by
  apply IsSeqClosed.isClosed
  intro f g hf ht
  obtain ⟨n,hn,hlim⟩ := hs f g ht
  have hall : ∀ᵐ z ∂μ, ∀ k : ℕ, |f (n k) z| ≤ 1 :=
    ae_all_iff.2 (fun k => hf (n k))
  filter_upwards [hall,hlim] with z hz hlimz
  exact le_of_tendsto hlimz.abs (Eventually.of_forall hz)

def encodeBounded (μ : Measure Ω) [IsFiniteMeasure μ]
    (g : Ω → ℝ) (hm : AEStronglyMeasurable g μ)
    (hb : ∀ᵐ z ∂μ, |g z| ≤ 1) : H μ :=
  (MemLp.of_bound hm 1 (hb.mono (fun _ h => by simpa only [Real.norm_eq_abs] using h))).toLp g

theorem encodeBounded_ae (μ : Measure Ω) [IsFiniteMeasure μ]
    (g : Ω → ℝ) (hm : AEStronglyMeasurable g μ)
    (hb : ∀ᵐ z ∂μ, |g z| ≤ 1) :
    encodeBounded μ g hm hb =ᵐ[μ] g :=
  MemLp.coeFn_toLp _

theorem encodeBounded_mem (μ : Measure Ω) [IsFiniteMeasure μ]
    (g : Ω → ℝ) (hm : AEStronglyMeasurable g μ)
    (hb : ∀ᵐ z ∂μ, |g z| ≤ 1) :
    encodeBounded μ g hm hb ∈ region μ := by
  filter_upwards [encodeBounded_ae μ g hm hb,hb] with z hz h
  rw [hz]; exact h

-- Countable disjoint-union AE and measurability interfaces. These are
-- standard measure-space facts, not response or admissibility assumptions.
def RowAE (μ : Measure (J × ℝ)) : Prop :=
  ∀ P : J × ℝ → Prop, (∀ᵐ z ∂μ, P z) ↔ ∀ j, ∀ᵐ u ∂μh, P (j,u)

theorem tp07_rowAE_proved [Countable J] :
    RowAE (baseMeasure : Measure (J × ℝ)) := by
  intro P
  rw [tp07_baseMeasure_rows, Measure.ae_sum_iff]
  constructor
  · intro h j
    exact ae_of_ae_map measurable_prodMk_left.aemeasurable (h j)
  · intro h
    have hall : ∀ᵐ u ∂μh, ∀ j, P (j,u) := ae_all_iff.mpr h
    let N : Set ℝ := {u | ¬ ∀ j, P (j,u)}
    have hN : μh N = 0 := ae_iff.mp hall
    let M := toMeasurable μh N
    have hM : μh M = 0 := (measure_toMeasurable N).trans hN
    have hm : MeasurableSet M := measurableSet_toMeasurable μh N
    have hsub : N ⊆ M := subset_toMeasurable μh N
    have hae : ∀ᵐ u ∂μh, u ∉ M := by
      rw [ae_iff]
      simpa only [not_not, Set.setOf_mem_eq] using hM
    intro j
    have hc : MeasurableSet {z : J × ℝ | z.2 ∉ M} :=
      measurable_snd hm.compl
    have ht : ∀ᵐ z ∂Measure.map (Prod.mk j) μh, z.2 ∉ M :=
      (ae_map_iff measurable_prodMk_left.aemeasurable hc).2 hae
    filter_upwards [ht] with z hz
    by_contra hn
    apply hz
    apply hsub
    intro hp
    exact hn (hp z.1)

def RowMeas (μ : Measure (J × ℝ)) : Prop :=
  ∀ g : J × ℝ → ℝ, (∀ j, AEMeasurable (fun u => g (j,u)) μh) →
    AEStronglyMeasurable g μ

theorem tp07_rowMeas_proved [Countable J] [MeasurableSingletonClass J]
    (μ : Measure (J × ℝ)) (ha : RowAE μ) : RowMeas μ := by
  classical
  intro g hg
  let G : J × ℝ → ℝ := fun z => (hg z.1).mk (fun u => g (z.1,u)) z.2
  have hG : Measurable G := by
    intro B hB
    have he : G ⁻¹' B = ⋃ j : J, ({j} : Set J) ×ˢ
        ((hg j).mk (fun u => g (j,u)) ⁻¹' B) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
      constructor
      · intro hz
        exact ⟨z.1, rfl, hz⟩
      · rintro ⟨j, hj, hz⟩
        subst j
        exact hz
    rw [he]
    exact MeasurableSet.iUnion (fun j =>
      (measurableSet_singleton j).prod ((hg j).measurable_mk hB))
  have hEq : g =ᵐ[μ] G := (ha _).2 (fun j => (hg j).ae_eq_mk)
  exact hG.stronglyMeasurable.aestronglyMeasurable.congr hEq.symm

def responseFunction (μ : Measure (J × ℝ))
    (D : Inputs J (region μ)) (K : Kernels J) (f : region μ) (z : J × ℝ) : ℝ :=
  Phi (band D) (positiveWrapper K) f z.1 z.2

theorem responseFunction_bound [Countable J] (μ : Measure (J × ℝ))
    (ha : RowAE μ) (D : Inputs J (region μ)) (K : Kernels J)
    (hb : (K.C/8)*(∑' j, budget (band D) j) ≤ 1) (f : region μ) :
    ∀ᵐ z ∂μ, |responseFunction μ D K f z| ≤ 1 := by
  apply (ha _).2
  intro j
  exact (response_bound D K hb j).mono (fun _ h => h f)

theorem responseFunction_meas [Countable J] (μ : Measure (J × ℝ))
    (hm : RowMeas μ) (D : Inputs J (region μ)) (K : Kernels J) (f : region μ) :
    AEStronglyMeasurable (responseFunction μ D K f) μ :=
  hm _ (fun j => response_measurable D K f j)

def hilbertMap [Countable J] (μ : Measure (J × ℝ)) [IsFiniteMeasure μ]
    (ha : RowAE μ) (hm : RowMeas μ) (D : Inputs J (region μ)) (K : Kernels J)
    (hb : (K.C/8)*(∑' j, budget (band D) j) ≤ 1) (f : region μ) : region μ :=
  ⟨encodeBounded μ (responseFunction μ D K f)
    (responseFunction_meas μ hm D K f) (responseFunction_bound μ ha D K hb f),
    encodeBounded_mem μ _ _ _⟩

theorem hilbertMap_ae [Countable J] (μ : Measure (J × ℝ)) [IsFiniteMeasure μ]
    (ha : RowAE μ) (hm : RowMeas μ) (D : Inputs J (region μ)) (K : Kernels J)
    (hb : (K.C/8)*(∑' j, budget (band D) j) ≤ 1) (f : region μ) :
    (fun z => (hilbertMap μ ha hm D K hb f).val z) =ᵐ[μ] responseFunction μ D K f :=
  encodeBounded_ae μ (responseFunction μ D K f)
    (responseFunction_meas μ hm D K f) (responseFunction_bound μ ha D K hb f)

end
end MacM.EMB.C02.Hilbert

namespace MacM.EMB.C02.Hilbert
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.ST.M03
variable {J : Type*} [MeasurableSpace J]

-- Standard counting-measure Tonelli interface, not a finiteness premise.
def RowTonelli : Prop :=
  ∀ g : J × ℝ → ℝ≥0∞, Measurable g →
    (∫⁻ z, g z ∂(baseMeasure : Measure (J × ℝ))) =
      ∑' j, ∫⁻ u, g (j,u) ∂μh

theorem tp07_rowTonelli_proved :
    RowTonelli (J := J) := by
  intro g hg
  rw [tp07_baseMeasure_rows]
  rw [lintegral_sum_measure]
  apply tsum_congr
  intro j
  exact lintegral_map hg measurable_prodMk_left

theorem finite_from_rows (W E : J → ℝ → ℝ) (β : ℝ)
    (ht : RowTonelli (J := J)) (hm : Measurable (weight W E β))
    (hs : (∑' j, ∫⁻ u, weight W E β (j,u) ∂μh) < ⊤) :
    IsFiniteMeasure (weighted W E β) := by
  apply weighted_finite W E β hm
  rw [ht _ hm]
  exact hs

theorem weighted_rows (W E : J → ℝ → ℝ) (β : ℝ)
    (hm : Measurable (weight W E β))
    (ha : RowAE (baseMeasure : Measure (J × ℝ)))
    (hp : ∀ j, ∀ᵐ u ∂μh, 0 < W j u) :
    RowAE (weighted W E β) := by
  intro P
  exact (weighted_ae W E β hm ((ha _).2 hp) P).trans (ha P)

def representative (μ : Measure (J × ℝ)) (f : region μ) : J × ℝ → ℝ :=
  (Lp.aestronglyMeasurable f.val).aemeasurable.mk (fun z => f.val z)

theorem representative_measurable (μ : Measure (J × ℝ)) (f : region μ) :
    Measurable (representative μ f) :=
  (Lp.aestronglyMeasurable f.val).aemeasurable.measurable_mk

theorem representative_ae (μ : Measure (J × ℝ)) (f : region μ) :
    (fun z => f.val z) =ᵐ[μ] representative μ f :=
  (Lp.aestronglyMeasurable f.val).aemeasurable.ae_eq_mk

theorem representative_row_bound (μ : Measure (J × ℝ)) (ha : RowAE μ)
    (f : region μ) (j : J) :
    ∀ᵐ u ∂μh, |representative μ f (j,u)| ≤ 1 := by
  have hglobal : ∀ᵐ z ∂μ, |representative μ f z| ≤ 1 := by
    have hf : ∀ᵐ z ∂μ, |f.val z| ≤ 1 := f.property
    filter_upwards [representative_ae μ f,hf] with z he hb
    rw [← he]
    exact hb
  exact (ha (fun z => |representative μ f z| ≤ 1)).1 hglobal j

structure NormalizedInputs (J : Type*) where
  p0 : J → ℝ → ℝ
  W : J → ℝ → ℝ
  p0meas : ∀ j : J, Measurable (p0 j)
  Wmeas : ∀ j : J, Measurable (W j)
  positive : ∀ j : J, ∀ᵐ u : ℝ ∂μh, 0 < W j u ∧ 0 < p0 j u-W j u
  upperLocal : ∀ (j : J) (R : ℝ), 0 ≤ R → IntegrableOn (fun u => p0 j u+W j u) (Icc 0 R) volume
  recInt : ∀ j : J, IntegrableOn (fun u => (p0 j u-W j u)⁻¹) (Ici 0) volume
  recSum : Summable (fun j => ∫ u in Ioi (0 : ℝ), (p0 j u-W j u)⁻¹ ∂volume)

def normalizedInputs (μ : Measure (J × ℝ)) (ha : RowAE μ)
    (P : NormalizedInputs J) : Inputs J (region μ) where
  L := fun j u => P.p0 j u-P.W j u
  U := fun j u => P.p0 j u+P.W j u
  p := fun f j u => P.p0 j u+P.W j u*representative μ f (j,u)
  Lmeas := fun j => (P.p0meas j).sub (P.Wmeas j)
  pmeas := fun f j => (P.p0meas j).add ((P.Wmeas j).mul
    ((representative_measurable μ f).comp (measurable_const.prodMk measurable_id)))
  lower := fun j => by
    filter_upwards [P.positive j] with u hu
    exact ⟨hu.2,by linarith [hu.1]⟩
  bounds := fun f j => by
    filter_upwards [P.positive j,representative_row_bound μ ha f j] with u hu hb
    obtain ⟨hl,hr⟩ := abs_le.mp hb
    have h1 := mul_le_mul_of_nonneg_left hl hu.1.le
    have h2 := mul_le_mul_of_nonneg_left hr hu.1.le
    exact ⟨by linarith,by linarith⟩
  upperLocal := P.upperLocal
  recInt := P.recInt
  recSum := P.recSum

theorem normalized_formula (μ : Measure (J × ℝ)) (ha : RowAE μ)
    (P : NormalizedInputs J) (f : region μ) (j : J) (u : ℝ) :
    ((band (normalizedInputs μ ha P)).p f j).p u =
      P.p0 j u+P.W j u*representative μ f (j,u) := rfl

theorem normalized_rep_independent (μ : Measure (J × ℝ)) (ha : RowAE μ)
    (P : NormalizedInputs J) (f : region μ) (g : J × ℝ → ℝ)
    (hg : g =ᵐ[μ] (fun z => f.val z)) (j : J) :
    (fun u => P.p0 j u+P.W j u*g (j,u)) =ᵐ[μh]
      (normalizedInputs μ ha P).p f j := by
  have he := (ha _).1 (hg.trans (representative_ae μ f)) j
  filter_upwards [he] with u hu
  change P.p0 j u+P.W j u*g (j,u) =
    P.p0 j u+P.W j u*representative μ f (j,u)
  rw [hu]

-- Terminal C02 assembly on the concrete weighted measure. Standard
-- row interfaces and subsequence theorem remain explicit.
theorem normalized_selfmap [Countable J] (P : NormalizedInputs J)
    (E : J → ℝ → ℝ) (β : ℝ)
    (ht : RowTonelli (J := J)) (hw : Measurable (weight P.W E β))
    (hs : (∑' j, ∫⁻ u, weight P.W E β (j,u) ∂μh) < ⊤)
    (ha : RowAE (baseMeasure : Measure (J × ℝ)))
    (hm : RowMeas (weighted P.W E β))
    (hc : AESubsequence (weighted P.W E β))
    (K : Kernels J)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1) :
    let μ := weighted P.W E β
    (region μ).Nonempty ∧ IsClosed (region μ) ∧ Convex ℝ (region μ) ∧
    (∃ M : ℝ, ∀ f ∈ region μ, ‖f‖ ≤ M) ∧
    ∃ T : region μ → region μ, ∀ f : region μ,
      (fun z => (T f).val z) =ᵐ[μ]
        responseFunction μ (normalizedInputs μ
          (weighted_rows P.W E β hw ha (fun j => (P.positive j).mono (fun _ h => h.1))) P) K f := by
  dsimp only
  let μ := weighted P.W E β
  letI : IsFiniteMeasure μ := finite_from_rows P.W E β ht hw hs
  let hr := weighted_rows P.W E β hw ha (fun j => (P.positive j).mono (fun _ h => h.1))
  let D := normalizedInputs μ hr P
  have hbudget : (K.C/8)*(∑' j, budget (band D) j) ≤ 1 := hb
  refine ⟨region_nonempty μ,region_closed μ hc,region_convex μ,?_,?_⟩
  · exact ⟨_,fun f hf => region_norm_bound μ f hf⟩
  · exact ⟨hilbertMap μ hr hm D K hbudget,hilbertMap_ae μ hr hm D K hbudget⟩

end
end MacM.EMB.C02.Hilbert

namespace MacM.EMB.C03
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.ST.M03

-- Core quantitative cell comparison in inverse coordinates.
-- Standard integration facts are explicit scalar premises, not a
-- premise of cell continuity. The two barycenters are unit means.
theorem inverse_cell_comparison (a b x y L d : ℝ)
    (hL : 0 ≤ L) (hd : 0 ≤ d)
    (hb : |a-b| ≤ d)
    (hk : |x-y| ≤ L*|a-b|)
    (I J : ℝ) (hi : |I-J| ≤ L*d) :
    |(x-I)-(y-J)| ≤ 2*L*d := by
  calc
    _ = |(x-y)-(I-J)| := by congr 1 <;> ring
    _ ≤ |x-y|+|I-J| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (x-y) (-(I-J))
    _ ≤ L*d+L*d := add_le_add (hk.trans (mul_le_mul_of_nonneg_left hb hL)) hi
    _ = _ := by ring

-- Common finite retention is inherited, not assumed. The only new
-- analytic input here is convergence of each individual cell uniformly
-- in the output variables; this must be discharged by inverse coupling.
def CellUniform {J X : Type*} (A : DensityBand J X) (K : KernelInputs J)
    (f : ℕ → X) (g : X) : Prop :=
  ∀ a : J × ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ i : J,
    ∀ᵐ v ∂μh, |term A K (f m) i v a-term A K g i v a| ≤ ε

theorem finite_retention_uniform {J X : Type*} [Countable J]
    (A : DensityBand J X) (K : KernelInputs J)
    (f : ℕ → X) (g : X) (hc : CellUniform A K f g)
    (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ i : J,
      ∀ᵐ v ∂μh, |Phi A K (f m) i v-Phi A K g i v| ≤ ε := by
  classical
  obtain ⟨S,hS⟩ := uniform_retained_error A K (ε/2) (by linarith)
  let δ := ε/(2*((S.card : ℝ)+1))
  have hδ : 0 < δ := div_pos he (by positivity)
  choose N hN using fun a : J × ℕ => hc a δ hδ
  refine ⟨S.sup N,?_⟩
  intro m hm i
  have hall : ∀ᵐ v ∂μh, ∀ a : J × ℕ, a ∈ S →
      |term A K (f m) i v a-term A K g i v a| ≤ δ := by
    apply ae_all_iff.2
    intro a
    by_cases ha : a ∈ S
    · exact (hN a m (le_trans (Finset.le_sup (f := N) ha) hm) i).mono
        (fun _ h _ => h)
    · exact Eventually.of_forall (fun _ h => (ha h).elim)
  filter_upwards [hS i,hall] with v ht hv
  let x := ∑ a ∈ S, term A K (f m) i v a
  let y := ∑ a ∈ S, term A K g i v a
  have hxy : |x-y| ≤ (S.card : ℝ)*δ := by
    dsimp [x,y]
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ a ∈ S, |term A K (f m) i v a-term A K g i v a| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ S, δ := Finset.sum_le_sum (fun a ha => hv a ha)
      _ = _ := by simp
  have hsmall : (S.card : ℝ)*δ ≤ ε/2 := by
    dsimp [δ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < 2*((S.card : ℝ)+1) by positivity)).2
    nlinarith
  calc
    _ = |(Phi A K (f m) i v-x)+(x-y)+(y-Phi A K g i v)| := by congr 1 <;> ring
    _ ≤ |Phi A K (f m) i v-x|+|x-y|+|y-Phi A K g i v| :=
      (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _ ≤ ε/2/2+ε/2+ε/2/2 := by
      apply add_le_add
      · exact add_le_add (ht (f m)) (hxy.trans hsmall)
      · rw [abs_sub_comm]
        exact ht g
    _ = ε := by ring
end
end MacM.EMB.C03

namespace MacM.EMB.C03
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open Wariorge.Quantile Wariorge.QuantilePopulation
open MacM.ST.M03 MacM.EMB.C01

-- Classical inverse bracketing, monotone uniform convergence on compact
-- intervals, substitution, mean-value theorem and unit-mass integral
-- comparison are supplied as explicit standard interfaces.
def InverseUniform (P : ℕ → HalfLineDensity) (Q : HalfLineDensity) : Prop :=
  ∀ n : ℕ, ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ m ≥ N,
    ∀ s ∈ Icc (n : ℝ) ((n : ℝ)+1), |inverse (P m) s-inverse Q s| ≤ e

def ClassicalInverseBridge : Prop :=
  ∀ (P : ℕ → HalfLineDensity) (Q : HalfLineDensity),
    (∀ u : ℝ, 0 ≤ u → Tendsto (fun m => cumulative (P m).p u) atTop
      (𝓝 (cumulative Q.p u))) → InverseUniform P Q

theorem classical_inverse_bridge_proved : ClassicalInverseBridge := by
  intro P Q h
  exact MacM.EMB.C01.inverse_uniform_from_cumulative P Q h

-- Standard unit-interval integral comparison and barycenter identity.
def UnitMeanComparison : Prop :=
  ∀ (P Q : HalfLineDensity) (n : ℕ) (d : ℝ),
    (∀ s ∈ Icc (n : ℝ) ((n : ℝ)+1), |inverse P s-inverse Q s| ≤ d) →
    |MacM.ST.M02.center P n-MacM.ST.M02.center Q n| ≤ d

-- Classical affine normalization: subtract tangent at 1, use MVT
-- twice. The Lipschitz estimate is only on positive input coordinates.
def TangentLipschitz : Prop :=
  ∀ (k k1 k2 : ℝ → ℝ) (C R : ℝ),
    0 ≤ C → 1 ≤ R →
    (∀ u : ℝ, 0 < u → HasDerivAt k (k1 u) u) →
    (∀ u : ℝ, 0 < u → HasDerivAt k1 (k2 u) u) →
    (∀ u : ℝ, 0 < u → |k2 u| ≤ C) →
    ∀ x y : ℝ, 0 < x → x ≤ R → 0 < y → y ≤ R →
      |(k x-k1 1*x)-(k y-k1 1*y)| ≤ C*R*|x-y|

-- Ordinary substitution and affine cancellation, for the actual
-- response; this interface asserts an identity, not convergence.
def InverseResponseIdentity : Prop :=
  ∀ (P : HalfLineDensity) (n : ℕ) (k : ℝ → ℝ) (b : ℝ),
    Measurable k →
    (∀ x : ℝ, 0 < x → ContinuousAt k x) →
    IntegrableOn (fun s => k (inverse P s)-b*inverse P s)
      (Icc (n : ℝ) ((n : ℝ)+1)) volume →
    MacM.ST.M02.directResponse P n k =
      (k (MacM.ST.M02.center P n)-b*MacM.ST.M02.center P n) -
      ∫ s in Icc (n : ℝ) ((n : ℝ)+1),
        (k (inverse P s)-b*inverse P s) ∂volume


-- FV04: exact affine cancellation given a genuine substitution theorem.
-- This is a CONDITIONAL lemma: Substitution P has not been proved.
theorem inverse_response_of_substitution (P : HalfLineDensity) (n : ℕ)
    (k : ℝ → ℝ) (b : ℝ)
    (hsub : Substitution P)
    (hki : IntegrableOn (fun u => P.p u * k u)
      (Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1))) volume)
    (hxi : IntegrableOn (fun u => P.p u * u)
      (Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1))) volume) :
    MacM.ST.M02.directResponse P n k =
      (k (MacM.ST.M02.center P n)-b*MacM.ST.M02.center P n) -
      ∫ s in Icc (n : ℝ) ((n : ℝ)+1),
        (k (inverse P s)-b*inverse P s) ∂volume := by
  have hs : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hst : (n : ℝ) ≤ (n : ℝ)+1 := by linarith
  have hi : IntegrableOn (fun u => P.p u * (k u - b*u))
      (Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1))) volume := by
    have heq : (fun u => P.p u * (k u-b*u)) =
        (fun u => P.p u*k u-b*(P.p u*u)) := by
      funext u
      ring
    rw [heq]
    exact hki.sub (hxi.const_mul b)
  have hSub := (hsub (n : ℝ) ((n : ℝ)+1) hs hst
    (fun u => k u-b*u) hi).2
  have hInt :
      (∫ u in Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1)),
        P.p u*(k u-b*u) ∂volume) =
      (∫ u in Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1)),
        P.p u*k u ∂volume) -
        b*(∫ u in Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1)),
        P.p u*u ∂volume) := by
    have heq : (fun u => P.p u*(k u-b*u)) =
        (fun u => P.p u*k u-b*(P.p u*u)) := by
      funext u
      ring
    rw [heq, integral_sub hki (hxi.const_mul b), integral_const_mul]
  have hr : inverse P ((n : ℝ)+1) = boundary P (n+1) := by
    simpa only [Nat.cast_add,Nat.cast_one] using inverse_boundary P (n+1)
  unfold MacM.ST.M02.directResponse
  rw [hSub, hInt, inverse_boundary, hr,
    integral_Icc_eq_integral_Ico, integral_Icc_eq_integral_Ico]
  unfold MacM.ST.M02.center MacM.ST.M02.cell
  ring

-- R04: exact weighted transport for measurable real functions.
theorem tp06_weighted_integrable (P : HalfLineDensity) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (g : ℝ → ℝ) (hg : Measurable g) :
    IntegrableOn (fun s => g (inverse P s)) (Icc a b) volume ↔
    IntegrableOn (fun u => P.p u*g u) (Icc (inverse P a) (inverse P b)) volume := by
  have hp := local_integrable_cell P _ _ (inverse_spec P a ha).1 (inverse_mono P a b ha hab)
  have ht : ∀ᵐ x ∂(volume.restrict (Icc (inverse P a) (inverse P b))),
      ENNReal.ofReal (P.p x) < ∞ := Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top)
  rw [← tp06_map_integrable_iff P a b g hg, tp06_transport P a b ha hab]
  rw [integrable_withDensity_iff_integrable_smul₀' hp.aemeasurable.ennreal_ofReal ht]
  apply integrable_congr
  filter_upwards [local_positive_cell P _ _ (inverse_spec P a ha).1 (inverse_mono P a b ha hab)] with x hx
  rw [ENNReal.toReal_ofReal hx.le, smul_eq_mul]

theorem tp06_weighted_integral (P : HalfLineDensity) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (g : ℝ → ℝ) (hg : Measurable g) :
    (∫ s in Icc a b, g (inverse P s) ∂volume) =
      ∫ u in Icc (inverse P a) (inverse P b), P.p u*g u ∂volume := by
  have hp := local_integrable_cell P _ _ (inverse_spec P a ha).1 (inverse_mono P a b ha hab)
  have ht : ∀ᵐ x ∂(volume.restrict (Icc (inverse P a) (inverse P b))),
      ENNReal.ofReal (P.p x) < ∞ := Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top)
  rw [← integral_map (tp06_inverse_measurable P).aemeasurable hg.aestronglyMeasurable,
    tp06_transport P a b ha hab,
    integral_withDensity_eq_integral_toReal_smul₀ hp.aemeasurable.ennreal_ofReal ht g]
  apply integral_congr_ae
  filter_upwards [local_positive_cell P _ _ (inverse_spec P a ha).1 (inverse_mono P a b ha hab)] with x hx
  rw [ENNReal.toReal_ofReal hx.le, smul_eq_mul]

theorem tp06_inverse_response_proved : InverseResponseIdentity := by
  intro P n k b hm hcont hp
  have hs : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hst : (n : ℝ) ≤ (n : ℝ)+1 := by linarith
  have hg : Measurable (fun u : ℝ => k u-b*u) := hm.sub (measurable_const.mul measurable_id)
  have hi := (tp06_weighted_integrable P (n : ℝ) ((n : ℝ)+1) hs hst _ hg).mp hp
  have hxi : IntegrableOn (fun u => P.p u*u)
      (Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1))) volume := by
    have hr := (inverse_spec P ((n : ℝ)+1) (hs.trans hst)).1
    apply (Wariorge.ContinuityThermalOutput.local_mul_continuous P.p id _ (P.local_integrable _ hr) continuous_id).mono_set
    intro u hu
    exact ⟨(inverse_spec P (n : ℝ) hs).1.trans hu.1, hu.2⟩
  have hki : IntegrableOn (fun u => P.p u*k u)
      (Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1))) volume := by
    have he : (fun u => P.p u*k u) =
        (fun u => P.p u*(k u-b*u)+b*(P.p u*u)) := by
      funext u
      ring
    rw [he]
    exact hi.add (hxi.const_mul b)
  have hSub := tp06_weighted_integral P (n : ℝ) ((n : ℝ)+1) hs hst _ hg
  have hInt :
      (∫ u in Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1)),
        P.p u*(k u-b*u) ∂volume) =
      (∫ u in Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1)),
        P.p u*k u ∂volume) -
        b*(∫ u in Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1)),
          P.p u*u ∂volume) := by
    have heq : (fun u => P.p u*(k u-b*u)) =
        (fun u => P.p u*k u-b*(P.p u*u)) := by
      funext u
      ring
    rw [heq, integral_sub hki (hxi.const_mul b), integral_const_mul]
  have hr : inverse P ((n : ℝ)+1) = boundary P (n+1) := by
    simpa only [Nat.cast_add,Nat.cast_one] using inverse_boundary P (n+1)
  unfold MacM.ST.M02.directResponse
  rw [hSub, hInt, inverse_boundary, hr,
    integral_Icc_eq_integral_Ico, integral_Icc_eq_integral_Ico]
  unfold MacM.ST.M02.center MacM.ST.M02.cell
  ring

-- Standard integral comparison on a unit interval. Explicit
-- integrability avoids the totalized-integral pitfall.
def UnitIntegralComparison : Prop :=
  ∀ (g h : ℝ → ℝ) (n : ℕ) (D : ℝ),
    IntegrableOn g (Icc (n : ℝ) ((n : ℝ)+1)) volume →
    IntegrableOn h (Icc (n : ℝ) ((n : ℝ)+1)) volume →
    (∀ᵐ s ∂(volume.restrict (Icc (n : ℝ) ((n : ℝ)+1))), |g s-h s| ≤ D) →
    |(∫ s in Icc (n : ℝ) ((n : ℝ)+1), g s ∂volume) -
      (∫ s in Icc (n : ℝ) ((n : ℝ)+1), h s ∂volume)| ≤ D

-- FV05-R01: unit-cell comparison and transported barycenter.
theorem tp07_unit_integral_proved : UnitIntegralComparison := by
  intro g h n D hg hh hp
  let S := Icc (n : ℝ) ((n : ℝ)+1)
  let μ := volume.restrict S
  have hm : μ Set.univ = 1 := by
    simp [μ, S, Measure.restrict_apply, Real.volume_Icc]
  letI : IsFiniteMeasure μ := ⟨by rw [hm]; exact ENNReal.one_lt_top⟩
  have hb := norm_integral_le_of_norm_le (μ := μ)
    (f := fun x => g x-h x)
    (integrable_const D : Integrable (fun _ : ℝ => D) μ) (by
      filter_upwards [hp] with x hx
      simpa only [Real.norm_eq_abs] using hx)
  rw [integral_sub hg hh, integral_const] at hb
  have hreal : μ.real Set.univ = 1 := by
    simp [Measure.real, hm]
  rw [hreal, one_smul] at hb
  simpa only [Real.norm_eq_abs] using hb

theorem tp07_center_transport (P : HalfLineDensity) (n : ℕ) :
    MacM.ST.M02.center P n =
      ∫ s in Icc (n : ℝ) ((n : ℝ)+1), inverse P s ∂volume := by
  have hs : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have ht : (n : ℝ) ≤ (n : ℝ)+1 := by linarith
  have hr : inverse P ((n : ℝ)+1) = boundary P (n+1) := by
    simpa only [Nat.cast_add,Nat.cast_one] using inverse_boundary P (n+1)
  have h := tp06_weighted_integral P (n : ℝ) ((n : ℝ)+1) hs ht id measurable_id
  rw [inverse_boundary, hr] at h
  unfold MacM.ST.M02.center MacM.ST.M02.cell
  rw [← integral_Icc_eq_integral_Ico]
  exact h.symm

theorem tp07_inverse_cell_integrable (P : HalfLineDensity) (n : ℕ) :
    IntegrableOn (inverse P) (Icc (n : ℝ) ((n : ℝ)+1)) volume := by
  have hs : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have ht : (n : ℝ) ≤ (n : ℝ)+1 := by linarith
  apply (tp06_weighted_integrable P (n : ℝ) ((n : ℝ)+1) hs ht id measurable_id).mpr
  apply (Wariorge.ContinuityThermalOutput.local_mul_continuous P.p id _
    (P.local_integrable _ (inverse_spec P _ (hs.trans ht)).1) continuous_id).mono_set
  intro x hx
  exact ⟨(inverse_spec P _ hs).1.trans hx.1,hx.2⟩

theorem tp07_unit_mean_proved : UnitMeanComparison := by
  intro P Q n d h
  rw [tp07_center_transport P n, tp07_center_transport Q n]
  apply tp07_unit_integral_proved _ _ n d
    (tp07_inverse_cell_integrable P n) (tp07_inverse_cell_integrable Q n)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact h x hx

-- Quantitative response comparison using actual inverse representation.
-- Standard integral estimates and tangent Lipschitz bound are separate.
theorem actual_inverse_comparison (P Q : HalfLineDensity) (n : ℕ)
    (k : ℝ → ℝ) (b L d : ℝ) (hL : 0 ≤ L) (hd : 0 ≤ d)
    (hmean : |MacM.ST.M02.center P n-MacM.ST.M02.center Q n| ≤ d)
    (hkernel : |(k (MacM.ST.M02.center P n)-b*MacM.ST.M02.center P n)-
      (k (MacM.ST.M02.center Q n)-b*MacM.ST.M02.center Q n)| ≤ L*|MacM.ST.M02.center P n-MacM.ST.M02.center Q n|)
    (hid : InverseResponseIdentity) (hm : Measurable k)
    (hcont : ∀ x : ℝ, 0 < x → ContinuousAt k x)
    (hint : UnitIntegralComparison)
    (hp : IntegrableOn (fun s => k (inverse P s)-b*inverse P s)
      (Icc (n : ℝ) ((n : ℝ)+1)) volume)
    (hq : IntegrableOn (fun s => k (inverse Q s)-b*inverse Q s)
      (Icc (n : ℝ) ((n : ℝ)+1)) volume)
    (hpoint : ∀ᵐ s ∂(volume.restrict (Icc (n : ℝ) ((n : ℝ)+1))),
      |(k (inverse P s)-b*inverse P s)-(k (inverse Q s)-b*inverse Q s)| ≤ L*d) :
    |MacM.ST.M02.directResponse P n k-MacM.ST.M02.directResponse Q n k| ≤ 2*L*d := by
  rw [hid P n k b hm hcont hp,hid Q n k b hm hcont hq]
  exact inverse_cell_comparison _ _ _ _ L d hL hd hmean hkernel _ _
    (hint _ _ n _ hp hq hpoint)

-- The finite-window geometric inputs to the preceding comparison are
-- recorded explicitly; they must be connected to certified quantiles.
def WindowGeometry (P Q : HalfLineDensity) (n : ℕ) (R : ℝ) : Prop :=
  (0 < MacM.ST.M02.center P n ∧ MacM.ST.M02.center P n ≤ R) ∧
  (0 < MacM.ST.M02.center Q n ∧ MacM.ST.M02.center Q n ≤ R) ∧
  ∀ᵐ s ∂(volume.restrict (Icc (n : ℝ) ((n : ℝ)+1))),
    s ∈ Icc (n : ℝ) ((n : ℝ)+1) ∧
    0 < inverse P s ∧ inverse P s ≤ R ∧
    0 < inverse Q s ∧ inverse Q s ≤ R

theorem window_response_bound (P Q : HalfLineDensity) (n : ℕ)
    (k k1 k2 : ℝ → ℝ) (C R d : ℝ)
    (hC : 0 ≤ C) (hR : 1 ≤ R) (hd : 0 ≤ d)
    (hg : WindowGeometry P Q n R)
    (hclose : ∀ s ∈ Icc (n : ℝ) ((n : ℝ)+1), |inverse P s-inverse Q s| ≤ d)
    (hm : Measurable k)
    (h1 : ∀ u : ℝ, 0 < u → HasDerivAt k (k1 u) u)
    (h2 : ∀ u : ℝ, 0 < u → HasDerivAt k1 (k2 u) u)
    (hc : ∀ u : ℝ, 0 < u → |k2 u| ≤ C)
    (hmean : UnitMeanComparison) (hlip : TangentLipschitz)
    (hid : InverseResponseIdentity) (hint : UnitIntegralComparison)
    (hp : IntegrableOn (fun s => k (inverse P s)-k1 1*inverse P s)
      (Icc (n : ℝ) ((n : ℝ)+1)) volume)
    (hq : IntegrableOn (fun s => k (inverse Q s)-k1 1*inverse Q s)
      (Icc (n : ℝ) ((n : ℝ)+1)) volume) :
    |MacM.ST.M02.directResponse P n k-MacM.ST.M02.directResponse Q n k| ≤ 2*(C*R)*d := by
  have hl := hlip k k1 k2 C R hC hR h1 h2 hc
  apply actual_inverse_comparison P Q n k (k1 1) (C*R) d
    (mul_nonneg hC (by linarith)) hd (hmean P Q n d hclose)
    (hl _ _ hg.1.1 hg.1.2 hg.2.1.1 hg.2.1.2) hid hm
    (fun x hx => (h1 x hx).continuousAt) hint hp hq
  filter_upwards [hg.2.2] with s hs
  exact (hl _ _ hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2).trans
    (mul_le_mul_of_nonneg_left (hclose s hs.1) (mul_nonneg hC (by linarith)))

end
end MacM.EMB.C03

namespace MacM.EMB.C03
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open Wariorge.Quantile Wariorge.QuantilePopulation
open MacM.ST.M03 MacM.EMB.C01

-- Classical support and integrability facts for inverse coordinates.
-- No convergence or response estimate is included in these interfaces.
def WindowSupport : Prop :=
  ∀ (P Q : HalfLineDensity) (n : ℕ) (R : ℝ),
    boundary P (n+1) ≤ R → boundary Q (n+1) ≤ R →
    WindowGeometry P Q n R

def InverseIntegrable : Prop :=
  ∀ (P : HalfLineDensity) (n : ℕ) (k : ℝ → ℝ) (b : ℝ),
    Measurable k → (∀ x : ℝ, 0 < x → ContinuousAt k x) →
    (∀ x : ℝ, 0 < x → ∃ M : ℝ, ∀ y : ℝ, 0 < y → y ≤ x → |k y| ≤ M) →
    IntegrableOn (fun s => k (inverse P s)-b*inverse P s)
      (Icc (n : ℝ) ((n : ℝ)+1)) volume

theorem tp07_inverse_positive (P : HalfLineDensity) (s : ℝ) (hs : 0 < s) :
    0 < inverse P s := by
  obtain ⟨hn,he⟩ := inverse_spec P s hs.le
  by_contra! h
  rw [le_antisymm h hn, cumulative_zero] at he
  linarith

theorem tp07_cell_support (P : HalfLineDensity) (n : ℕ) :
    ∀ᵐ s ∂(volume.restrict (Icc (n : ℝ) ((n : ℝ)+1))),
      s ∈ Icc (n : ℝ) ((n : ℝ)+1) ∧
      0 < inverse P s ∧ inverse P s ≤ boundary P (n+1) := by
  let S := Icc (n : ℝ) ((n : ℝ)+1)
  have hz : (volume.restrict S) {0} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null (inter_subset_left) (by simp)
  have hn : ∀ᵐ s ∂(volume.restrict S), s ≠ 0 := by
    rw [ae_iff]
    simpa using hz
  filter_upwards [ae_restrict_mem (μ := volume) (s := S) measurableSet_Icc, hn] with s hs hne
  have hs0 : 0 ≤ s := (Nat.cast_nonneg n).trans hs.1
  have hb := inverse_mono P s ((n : ℝ)+1) hs0 hs.2
  have hr : inverse P ((n : ℝ)+1) = boundary P (n+1) := by
    simpa only [Nat.cast_add,Nat.cast_one] using inverse_boundary P (n+1)
  exact ⟨hs,tp07_inverse_positive P s (lt_of_le_of_ne hs0 (Ne.symm hne)),hb.trans_eq hr⟩

theorem tp07_center_bounds (P : HalfLineDensity) (n : ℕ) :
    0 < MacM.ST.M02.center P n ∧ MacM.ST.M02.center P n ≤ boundary P (n+1) := by
  let S := Icc (n : ℝ) ((n : ℝ)+1)
  let μ := volume.restrict S
  have hm : μ Set.univ = 1 := by
    simp [μ, S, Measure.restrict_apply, Real.volume_Icc]
  letI : IsProbabilityMeasure μ := ⟨hm⟩
  have hi : Integrable (inverse P) μ := tp07_inverse_cell_integrable P n
  have hp : ∀ᵐ s ∂μ, 0 < inverse P s := by
    filter_upwards [tp07_cell_support P n] with s hs
    exact hs.2.1
  have hb : ∀ᵐ s ∂μ, inverse P s ≤ boundary P (n+1) := by
    filter_upwards [tp07_cell_support P n] with s hs
    exact hs.2.2
  rw [tp07_center_transport]
  constructor
  · have hn : 0 ≤ᵐ[μ] inverse P := hp.mono (fun _ h => h.le)
    have hnn := integral_nonneg_of_ae hn
    by_contra! hle
    have he : (∫ s, inverse P s ∂μ) = 0 := le_antisymm hle hnn
    have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp he
    have hf : ∀ᵐ s ∂μ, False := by
      filter_upwards [hp,hz] with s hs heq
      exact (ne_of_gt hs) heq
    have hzero : μ Set.univ = 0 := by simpa [ae_iff] using hf
    rw [hm] at hzero
    exact one_ne_zero hzero
  · have h := integral_mono_ae hi (integrable_const (boundary P (n+1))) hb
    rw [integral_const] at h
    have hr : μ.real Set.univ = 1 := by simp [Measure.real, hm]
    rwa [hr, one_smul] at h

theorem tp07_window_support_proved : WindowSupport := by
  intro P Q n R hP hQ
  obtain ⟨hp,hp'⟩ := tp07_center_bounds P n
  obtain ⟨hq,hq'⟩ := tp07_center_bounds Q n
  refine ⟨⟨hp,hp'.trans hP⟩,⟨hq,hq'.trans hQ⟩,?_⟩
  filter_upwards [tp07_cell_support P n,tp07_cell_support Q n] with s hs ht
  exact ⟨hs.1,hs.2.1,hs.2.2.trans hP,ht.2.1,ht.2.2.trans hQ⟩

theorem tp07_inverse_integrable_proved : InverseIntegrable := by
  intro P n k b hk hc hb
  let S := Icc (n : ℝ) ((n : ℝ)+1)
  let μ := volume.restrict S
  have hm : μ Set.univ = 1 := by
    simp [μ, S, Measure.restrict_apply, Real.volume_Icc]
  letI : IsFiniteMeasure μ := ⟨by rw [hm]; exact ENNReal.one_lt_top⟩
  have hpos : 0 < boundary P (n+1) :=
    (boundary_spec P n).1.trans_lt (boundary_strictMono P (Nat.lt_succ_self n))
  obtain ⟨M,hM⟩ := hb _ hpos
  have hi : Integrable (fun s => k (inverse P s)) μ := by
    apply (integrable_const M : Integrable (fun _ : ℝ => M) μ).mono'
      (hk.comp (tp06_inverse_measurable P)).aestronglyMeasurable
    filter_upwards [tp07_cell_support P n] with s hs
    rw [Real.norm_eq_abs]
    exact hM _ hs.2.1 hs.2.2
  exact hi.sub ((tp07_inverse_cell_integrable P n).const_mul b)

-- Standard consequence of the mean-value theorem on the positive ray.
def KernelLocalBound : Prop :=
  ∀ (k k1 k2 : ℝ → ℝ) (C : ℝ),
    (∀ u : ℝ, 0 < u → HasDerivAt k (k1 u) u) →
    (∀ u : ℝ, 0 < u → HasDerivAt k1 (k2 u) u) →
    (∀ u : ℝ, 0 < u → |k2 u| ≤ C) →
    ∀ x : ℝ, 0 < x → ∃ M : ℝ, ∀ y : ℝ, 0 < y → y ≤ x → |k y| ≤ M

theorem tp07_ray_slope_bound (f d : ℝ → ℝ) (B R : ℝ)
    (hB : 0 ≤ B) (hd : ∀ z : ℝ, 0 < z → HasDerivAt f (d z) z)
    (hb : ∀ z : ℝ, 0 < z → z ≤ R → |d z| ≤ B)
    (x y : ℝ) (hx : 0 < x) (hxR : x ≤ R) (hy : 0 < y) (hyR : y ≤ R) :
    |f x-f y| ≤ B*|x-y| := by
  have aux : ∀ a b : ℝ, 0 < a → b ≤ R → a < b →
      |f b-f a| ≤ B*|b-a| := by
    intro a b ha hb' hab
    obtain ⟨z,hz,he⟩ := Wariorge.CellTaylor.slope_witness f d a b a b
      ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ hab
      (fun z hz => hd z (ha.trans_le hz.1))
    rw [he,abs_mul]
    exact mul_le_mul_of_nonneg_right (hb z (ha.trans hz.1) (hz.2.le.trans hb')) (abs_nonneg _)
  rcases lt_trichotomy x y with h | h | h
  · simpa only [abs_sub_comm] using aux x y hx hyR h
  · subst y
    simp
  · exact aux y x hy hxR h

theorem tp07_tangent_lipschitz_proved : TangentLipschitz := by
  intro k k1 k2 C R hC hR h1 h2 hc x y hx hxR hy hyR
  apply tp07_ray_slope_bound (fun z => k z-k1 1*z) (fun z => k1 z-k1 1)
    (C*R) R (mul_nonneg hC (by linarith))
  · intro z hz
    simpa only [mul_one] using (h1 z hz).sub ((hasDerivAt_id z).const_mul (k1 1))
  · intro z hz hzR
    have h := tp07_ray_slope_bound k1 k2 C R hC h2 (fun z hz _ => hc z hz)
      z 1 hz hzR (by norm_num) hR
    exact h.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,by linarith⟩) hC)
  · exact hx
  · exact hxR
  · exact hy
  · exact hyR

theorem tp07_kernel_local_bound_proved : KernelLocalBound := by
  intro k k1 k2 C h1 h2 hc x hx
  have hC : 0 ≤ C := (abs_nonneg (k2 1)).trans (hc 1 (by norm_num))
  let R := max 1 x
  have hR : 1 ≤ R := le_max_left _ _
  have hxR : x ≤ R := le_max_right _ _
  refine ⟨C*R*R + |k 1-k1 1| + |k1 1| * R, ?_⟩
  intro y hy hyx
  have hyR := hyx.trans hxR
  have h := tp07_tangent_lipschitz_proved k k1 k2 C R hC hR h1 h2 hc
    y 1 hy hyR (by norm_num) hR
  have hd : |y-1| ≤ R := abs_le.mpr ⟨by linarith,by linarith⟩
  have h' := h.trans (mul_le_mul_of_nonneg_left hd (mul_nonneg hC (by linarith)))
  calc
    |k y| = |((k y-k1 1*y)-(k 1-k1 1*1))+(k 1-k1 1*1)+k1 1*y| := by congr 1 <;> ring
    _ ≤ |(k y-k1 1*y)-(k 1-k1 1*1)|+|k 1-k1 1*1|+|k1 1*y| :=
      (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _ ≤ C*R*R + |k 1-k1 1| + |k1 1| * R := by
      rw [mul_one,abs_mul,abs_of_pos hy]
      simp only [mul_one] at h'
      exact add_le_add (add_le_add_right h' _) (mul_le_mul_of_nonneg_left hyR (abs_nonneg _))

theorem cells_from_cumulative {J X : Type*} [Countable J]
    (A : DensityBand J X) (K : KernelInputs J) (f : ℕ → X) (g : X)
    (hcum : ∀ j u, 0 ≤ u → Tendsto (fun m => cumulative (A.p (f m) j).p u)
      atTop (𝓝 (cumulative (A.p g j).p u)))
    (hinv : ClassicalInverseBridge) (hwin : WindowSupport)
    (hmean : UnitMeanComparison) (hlip : TangentLipschitz)
    (hid : InverseResponseIdentity) (hint : UnitIntegralComparison)
    (hi : InverseIntegrable) (hkb : KernelLocalBound) :
    CellUniform A K f g := by
  intro a e he
  let P := fun m => A.p (f m) a.1
  let Q := A.p g a.1
  let R := max 1 (boundary Q (a.2+1)+1)
  have hR : 1 ≤ R := le_max_left _ _
  have hQ : boundary Q (a.2+1) ≤ R := by
    exact le_trans (by linarith) (le_max_right _ _)
  let d := min 1 (e/(2*(K.C*R)+1))
  have hCR : 0 ≤ K.C*R := mul_nonneg K.C_pos.le (by linarith)
  have hd : 0 < d := lt_min (by norm_num) (div_pos he (by linarith))
  obtain ⟨N,hN⟩ := hinv P Q (hcum a.1) a.2 d hd
  refine ⟨N,?_⟩
  intro m hm i
  have hclose := hN m hm
  have hend := hclose ((a.2 : ℝ)+1) ⟨by linarith,le_rfl⟩
  have heq (p : HalfLineDensity) : inverse p ((a.2 : ℝ)+1) = boundary p (a.2+1) := by
    simpa only [Nat.cast_add,Nat.cast_one] using inverse_boundary p (a.2+1)
  rw [heq,heq] at hend
  have hP : boundary (P m) (a.2+1) ≤ R := by
    have h := (abs_le.mp hend).2
    have hd1 : d ≤ 1 := min_le_left _ _
    have hr := le_max_right (1:ℝ) (boundary Q (a.2+1)+1)
    linarith
  filter_upwards [K.slice_good i a.1] with v hv
  have hk := kernel_slice_measurable K i a.1 v
  have hcont := fun x hx => (hv.1 x hx).continuousAt
  have hbound := hkb _ _ _ K.C hv.1 hv.2.1 hv.2.2
  have hh := window_response_bound (P m) Q a.2 (K.k i a.1 v)
    (K.k1 i a.1 v) (K.k2 i a.1 v) K.C R d K.C_pos.le hR hd.le
    (hwin _ _ _ _ hP hQ) hclose hk hv.1 hv.2.1 hv.2.2
    hmean hlip hid hint (hi _ _ _ _ hk hcont hbound) (hi _ _ _ _ hk hcont hbound)
  change |response A (f m) a.1 a.2 (K.k i a.1 v)-
    response A g a.1 a.2 (K.k i a.1 v)| ≤ e
  rw [MacM.ST.M02.response_formula,MacM.ST.M02.response_formula]
  apply hh.trans
  have hden : 0 < 2*(K.C*R)+1 := by linarith
  have hd2 : d ≤ e/(2*(K.C*R)+1) := min_le_right _ _
  have hh2 := (le_div_iff₀ hden).mp hd2
  nlinarith

theorem full_uniform_from_cumulative {J X : Type*} [Countable J]
    (A : DensityBand J X) (K : KernelInputs J) (f : ℕ → X) (g : X)
    (hcum : ∀ j u, 0 ≤ u → Tendsto (fun m => cumulative (A.p (f m) j).p u)
      atTop (𝓝 (cumulative (A.p g j).p u)))
    (hinv : ClassicalInverseBridge) (hwin : WindowSupport)
    (hmean : UnitMeanComparison) (hlip : TangentLipschitz)
    (hid : InverseResponseIdentity) (hint : UnitIntegralComparison)
    (hi : InverseIntegrable) (hkb : KernelLocalBound)
    (e : ℝ) (he : 0 < e) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ i : J,
      ∀ᵐ v ∂μh, |Phi A K (f m) i v-Phi A K g i v| ≤ e :=
  finite_retention_uniform A K f g
    (cells_from_cumulative A K f g hcum hinv hwin hmean hlip hid hint hi hkb) e he

end
end MacM.EMB.C03

namespace MacM.EMB.C03
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open Wariorge.Quantile MacM.ST.M03
open MacM.EMB.C02 MacM.EMB.C02.Hilbert

-- Classical Hilbert weak convergence is convergence against every
-- continuous real linear functional.
def WeakSeq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℕ → region μ) (g : region μ) : Prop :=
  ∀ l : H μ →L[ℝ] ℝ, Tendsto (fun m => l (f m).val) atTop (𝓝 (l g.val))

-- Standard bounded linear functional represented by the finite-window
-- inverse Boltzmann test. The identity is required on the actual band.
def CumulativeTest {J : Type*} [MeasurableSpace J]
    (μ : Measure (J × ℝ)) (ha : RowAE μ) (P : NormalizedInputs J) : Prop :=
  ∀ j u, 0 ≤ u → ∃ l : H μ →L[ℝ] ℝ, ∃ c : ℝ, ∀ f : region μ,
    cumulative ((band (normalizedInputs μ ha P)).p f j).p u = c+l f.val

def tp07_windowTest {J : Type*} (a : J → ℝ) (β : ℝ) (j : J) (R : ℝ) :
    J × ℝ → ℝ :=
  (({j} : Set J) ×ˢ Icc 0 R).indicator
    (fun z => Real.exp (β * (a j + z.2^2)))

theorem tp07_windowTest_measurable {J : Type*} [MeasurableSpace J]
    [MeasurableSingletonClass J] (a : J → ℝ) (β : ℝ) (j : J) (R : ℝ) :
    Measurable (tp07_windowTest a β j R) := by
  unfold tp07_windowTest
  exact (Real.continuous_exp.measurable.comp
    (measurable_const.mul (measurable_const.add (measurable_snd.pow_const 2)))).indicator
      ((measurableSet_singleton j).prod measurableSet_Icc)

theorem tp07_windowTest_bound {J : Type*} (a : J → ℝ) (β : ℝ)
    (j : J) (R : ℝ) (z : J × ℝ) :
    ‖tp07_windowTest a β j R z‖ ≤ Real.exp (|β| * (|a j| + R^2)) := by
  classical
  unfold tp07_windowTest
  by_cases hz : z ∈ ({j} : Set J) ×ˢ Icc 0 R
  · rw [Set.indicator_of_mem hz, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have h0 : 0 ≤ z.2 := hz.2.1
    have hR : z.2 ≤ R := hz.2.2
    have hs : z.2^2 ≤ R^2 := by nlinarith
    calc
      β * (a j + z.2^2) ≤ |β * (a j + z.2^2)| := le_abs_self _
      _ = |β| * |a j + z.2^2| := abs_mul _ _
      _ ≤ |β| * (|a j| + R^2) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        calc
          |a j + z.2^2| ≤ |a j| + |z.2^2| := abs_add_le _ _
          _ = |a j| + z.2^2 := by rw [abs_of_nonneg (sq_nonneg z.2)]
          _ ≤ |a j| + R^2 := add_le_add_left hs _
  · rw [Set.indicator_of_not_mem hz, norm_zero]
    exact (Real.exp_pos _).le

theorem tp07_windowTest_memLp {J : Type*} [MeasurableSpace J]
    [MeasurableSingletonClass J] (μ : Measure (J × ℝ)) [IsFiniteMeasure μ]
    (a : J → ℝ) (β : ℝ) (j : J) (R : ℝ) :
    MemLp (tp07_windowTest a β j R) 2 μ :=
  MemLp.of_bound (tp07_windowTest_measurable a β j R).stronglyMeasurable.aestronglyMeasurable
    (Real.exp (|β| * (|a j| + R^2)))
    (Filter.Eventually.of_forall (tp07_windowTest_bound a β j R))

def tp07_windowTestLp {J : Type*} [MeasurableSpace J]
    [MeasurableSingletonClass J] (μ : Measure (J × ℝ)) [IsFiniteMeasure μ]
    (a : J → ℝ) (β : ℝ) (j : J) (R : ℝ) : H μ :=
  (tp07_windowTest_memLp μ a β j R).toLp (tp07_windowTest a β j R)

theorem tp07_windowTestLp_ae {J : Type*} [MeasurableSpace J]
    [MeasurableSingletonClass J] (μ : Measure (J × ℝ)) [IsFiniteMeasure μ]
    (a : J → ℝ) (β : ℝ) (j : J) (R : ℝ) :
    tp07_windowTestLp μ a β j R =ᵐ[μ] tp07_windowTest a β j R :=
  MemLp.coeFn_toLp _

theorem tp07_window_cancel_pointwise {J : Type*}
    (W : J → ℝ → ℝ) (a : J → ℝ) (β : ℝ) (j : J) (R : ℝ)
    (g : J × ℝ → ℝ) (z : J × ℝ) (hW : 0 ≤ W z.1 z.2) :
    (weight W (fun k v => a k + v^2) β z).toReal *
        (tp07_windowTest a β j R z * g z) =
      (({j} : Set J) ×ˢ Icc 0 R).indicator
        (fun x => W x.1 x.2 * g x) z := by
  classical
  by_cases hz : z ∈ ({j} : Set J) ×ˢ Icc 0 R
  · have hj : z.1 = j := by
      simpa only [Set.mem_singleton_iff] using hz.1
    unfold tp07_windowTest weight
    rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
    rw [ENNReal.toReal_ofReal (mul_nonneg hW (Real.exp_pos _).le)]
    rw [hj]
    have hexp : Real.exp (-β * (a j + z.2^2)) *
        Real.exp (β * (a j + z.2^2)) = 1 := by
      rw [← Real.exp_add]
      convert Real.exp_zero using 1 <;> ring
    calc
      W j z.2 * Real.exp (-β * (a j + z.2^2)) *
          (Real.exp (β * (a j + z.2^2)) * g z) =
        W j z.2 * (Real.exp (-β * (a j + z.2^2)) *
            Real.exp (β * (a j + z.2^2))) * g z := by ring
      _ = W j z.2 * g z := by rw [hexp, mul_one]
  · unfold tp07_windowTest
    rw [Set.indicator_of_not_mem hz, Set.indicator_of_not_mem hz]
    simp

theorem tp07_window_cancel_integrable {J : Type*} [MeasurableSpace J]
    (W : J → ℝ → ℝ) (a : J → ℝ) (β : ℝ) (j : J) (R : ℝ)
    (g : J × ℝ → ℝ)
    (hw : Measurable (weight W (fun k v => a k + v^2) β))
    (hp : ∀ᵐ z ∂(baseMeasure : Measure (J × ℝ)), 0 < W z.1 z.2)
    (hg : Integrable (fun z => tp07_windowTest a β j R z * g z)
      (weighted W (fun k v => a k + v^2) β)) :
    Integrable ((({j} : Set J) ×ˢ Icc 0 R).indicator
        (fun z => W z.1 z.2 * g z)) (baseMeasure : Measure (J × ℝ)) := by
  have hfin : ∀ᵐ z ∂(baseMeasure : Measure (J × ℝ)),
        weight W (fun k v => a k + v^2) β z < ⊤ :=
    Filter.Eventually.of_forall (fun z => by
        unfold weight
        exact ENNReal.ofReal_lt_top)
  unfold weighted at hg
  have hi := (integrable_withDensity_iff_integrable_smul' hw hfin).mp hg
  apply hi.congr
  filter_upwards [hp] with z hz
  rw [smul_eq_mul]
  exact tp07_window_cancel_pointwise W a β j R g z hz.le

theorem tp07_window_cancel_integral {J : Type*} [MeasurableSpace J]
    (W : J → ℝ → ℝ) (a : J → ℝ) (β : ℝ) (j : J) (R : ℝ)
    (g : J × ℝ → ℝ)
    (hw : Measurable (weight W (fun k v => a k + v^2) β))
    (hp : ∀ᵐ z ∂(baseMeasure : Measure (J × ℝ)), 0 < W z.1 z.2) :
    (∫ z, tp07_windowTest a β j R z * g z
      ∂weighted W (fun k v => a k + v^2) β) =
    ∫ z, (({j} : Set J) ×ˢ Icc 0 R).indicator
      (fun x => W x.1 x.2 * g x) z ∂(baseMeasure : Measure (J × ℝ)) := by
  have hfin : ∀ᵐ z ∂(baseMeasure : Measure (J × ℝ)),
        weight W (fun k v => a k + v^2) β z < ⊤ :=
    Filter.Eventually.of_forall (fun z => by
        unfold weight
        exact ENNReal.ofReal_lt_top)
  unfold weighted
  rw [integral_withDensity_eq_integral_toReal_smul hw hfin]
  apply integral_congr_ae
  filter_upwards [hp] with z hz
  rw [smul_eq_mul]
  exact tp07_window_cancel_pointwise W a β j R g z hz.le

theorem tp07_window_row_isolation {J : Type*} [MeasurableSpace J]
    [MeasurableSingletonClass J] (j : J) (R : ℝ)
    (F : J × ℝ → ℝ) (hF : Measurable F)
    (hi : Integrable ((({j} : Set J) ×ˢ Icc 0 R).indicator F)
      (baseMeasure : Measure (J × ℝ))) :
    (∫ z, (({j} : Set J) ×ˢ Icc 0 R).indicator F z
      ∂(baseMeasure : Measure (J × ℝ))) =
      ∫ u in Icc 0 R, F (j,u) ∂μh := by
  classical
  let G := (({j} : Set J) ×ˢ Icc 0 R).indicator F
  have hG : Measurable G :=
    hF.indicator ((measurableSet_singleton j).prod measurableSet_Icc)
  change (∫ z, G z ∂(baseMeasure : Measure (J × ℝ))) = _
  change Integrable G (baseMeasure : Measure (J × ℝ)) at hi
  rw [tp07_baseMeasure_rows] at hi ⊢
  rw [integral_sum_measure hi]
  have hrow (k : J) :
      (∫ z, G z ∂Measure.map (Prod.mk k) μh) =
        if k = j then (∫ u in Icc 0 R, F (j,u) ∂μh) else 0 := by
    rw [integral_map_of_stronglyMeasurable measurable_prodMk_left
      hG.stronglyMeasurable]
    by_cases hk : k = j
    · subst k
      rw [if_pos rfl, ← integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun u => by
        by_cases hu : u ∈ Icc (0 : ℝ) R <;> simp [G, hu])
    · rw [if_neg hk]
      have hz : (fun u : ℝ => G (k,u)) = fun _ => 0 := by
        funext u
        simp [G, hk]
      rw [hz, integral_zero]
  simp_rw [hrow]
  simp

def tp07_windowFunctional {J : Type*} [MeasurableSpace J]
    [MeasurableSingletonClass J]
    (μ : Measure (J × ℝ)) [IsFiniteMeasure μ]
    (a : J → ℝ) (β : ℝ) (j : J) (R : ℝ) :
    H μ →L[ℝ] ℝ :=
  innerSL ℝ (tp07_windowTestLp μ a β j R)

theorem tp07_windowFunctional_pairing
    {J : Type*} [MeasurableSpace J]
    [MeasurableSingletonClass J]
    (W : J → ℝ → ℝ) (a : J → ℝ) (β : ℝ)
    [IsFiniteMeasure (weighted W (fun k v => a k + v^2) β)]
    (j : J) (R : ℝ)
    (hw : Measurable (weight W (fun k v => a k + v^2) β))
    (hW : Measurable (fun z : J × ℝ => W z.1 z.2))
    (hp : ∀ᵐ z ∂(baseMeasure : Measure (J × ℝ)), 0 < W z.1 z.2)
    (f : region (weighted W (fun k v => a k + v^2) β)) :
    tp07_windowFunctional (weighted W (fun k v => a k + v^2) β)
      a β j R f.val =
    ∫ u in Icc 0 R, W j u *
      representative (weighted W (fun k v => a k + v^2) β) f (j,u) ∂μh := by
  let μ := weighted W (fun k v => a k + v^2) β
  let q := tp07_windowTestLp μ a β j R
  let g := representative μ f
  have hq := tp07_windowTestLp_ae μ a β j R
  have hf := representative_ae μ f
  have hae :
      (fun z => @inner ℝ ℝ _ (q z) (f.val z)) =ᵐ[μ]
      (fun z => tp07_windowTest a β j R z * g z) := by
    filter_upwards [hq, hf] with z hzq hzf
    change q z = _ at hzq
    change f.val z = g z at hzf
    rw [hzq, hzf]
    rw [RCLike.inner_apply', RCLike.conj_to_real]
  have hi :
      Integrable (fun z => tp07_windowTest a β j R z * g z) μ :=
    (MeasureTheory.L2.integrable_inner q f.val).congr hae
  have hib := tp07_window_cancel_integrable W a β j R g hw hp hi
  unfold tp07_windowFunctional
  rw [innerSL_apply, MeasureTheory.L2.inner_def]
  calc
    _ = ∫ z, tp07_windowTest a β j R z * g z ∂μ :=
      integral_congr_ae hae
    _ = ∫ z, (({j} : Set J) ×ˢ Icc 0 R).indicator
          (fun x => W x.1 x.2 * g x) z
          ∂(baseMeasure : Measure (J × ℝ)) :=
      tp07_window_cancel_integral W a β j R g hw hp
    _ = _ :=
      tp07_window_row_isolation j R
        (fun x => W x.1 x.2 * g x)
        (hW.mul (representative_measurable μ f)) hib

theorem tp08_joint_W {J : Type*} [MeasurableSpace J] [Countable J]
    [MeasurableSingletonClass J] (P : NormalizedInputs J) :
    Measurable (fun z : J × ℝ => P.W z.1 z.2) := by
  classical
  intro B hB
  have he : (fun z : J × ℝ => P.W z.1 z.2) ⁻¹' B =
      ⋃ j : J, ({j} : Set J) ×ˢ (P.W j ⁻¹' B) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    constructor
    · intro hz
      exact ⟨z.1, rfl, hz⟩
    · rintro ⟨j, hj, hz⟩
      subst j
      exact hz
  rw [he]
  exact MeasurableSet.iUnion (fun j =>
    (measurableSet_singleton j).prod (P.Wmeas j hB))

theorem tp08_local_inputs {J : Type*} (P : NormalizedInputs J)
    (j : J) (R : ℝ) (hR : 0 ≤ R) :
    IntegrableOn (P.p0 j) (Icc 0 R) volume ∧
    IntegrableOn (P.W j) (Icc 0 R) volume := by
  constructor
  · apply local_of_envelope _ _ (P.p0meas j) (P.upperLocal j) _ R hR
    filter_upwards [P.positive j] with u hu
    constructor <;> linarith [hu.1, hu.2]
  · apply local_of_envelope _ _ (P.Wmeas j) (P.upperLocal j) _ R hR
    filter_upwards [P.positive j] with u hu
    constructor <;> linarith [hu.1, hu.2]

theorem tp08_local_perturbation {J : Type*} [MeasurableSpace J]
    (μ : Measure (J × ℝ)) (ha : RowAE μ) (P : NormalizedInputs J)
    (f : region μ) (j : J) (R : ℝ) (hR : 0 ≤ R) :
    IntegrableOn (fun u => P.W j u * representative μ f (j,u))
      (Icc 0 R) volume := by
  have hm : Measurable (fun u => P.W j u * representative μ f (j,u)) :=
    (P.Wmeas j).mul ((representative_measurable μ f).comp
      (measurable_const.prodMk measurable_id))
  apply (tp08_local_inputs P j R hR).2.mono' hm.aestronglyMeasurable
  filter_upwards [ae_mono (local_measure_le R) (P.positive j),
    ae_mono (local_measure_le R) (representative_row_bound μ ha f j)] with u hp hf
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp.1]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hf hp.1.le

theorem tp08_window_measure (R : ℝ) :
    μh.restrict (Icc 0 R) = (volume : Measure ℝ).restrict (Icc 0 R) := by
  unfold μh
  rw [Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr (fun _ hx => hx.1)]

theorem tp08_cumulative_affine {J : Type*} [MeasurableSpace J]
    [MeasurableSingletonClass J]
    (P : NormalizedInputs J) (a : J → ℝ) (β : ℝ)
    [IsFiniteMeasure (weighted P.W (fun k v => a k + v^2) β)]
    (ha : RowAE (weighted P.W (fun k v => a k + v^2) β))
    (hw : Measurable (weight P.W (fun k v => a k + v^2) β))
    (hW : Measurable (fun z : J × ℝ => P.W z.1 z.2))
    (hp : ∀ᵐ z ∂(baseMeasure : Measure (J × ℝ)), 0 < P.W z.1 z.2)
    (f : region (weighted P.W (fun k v => a k + v^2) β))
    (j : J) (R : ℝ) (hR : 0 ≤ R) :
    cumulative ((band (normalizedInputs (weighted P.W (fun k v => a k + v^2) β)
      ha P)).p f j).p R =
      cumulative (P.p0 j) R +
        tp07_windowFunctional (weighted P.W (fun k v => a k + v^2) β)
          a β j R f.val := by
  rw [cumulative_eq_closed _ _ hR, cumulative_eq_closed _ _ hR]
  simp_rw [normalized_formula]
  rw [integral_add (tp08_local_inputs P j R hR).1
    (tp08_local_perturbation _ ha P f j R hR)]
  rw [tp07_windowFunctional_pairing P.W a β j R hw hW hp f,
    tp08_window_measure R]

theorem tp08_cumulativeTest_proved {J : Type*} [MeasurableSpace J]
    [Countable J] [MeasurableSingletonClass J]
    (P : NormalizedInputs J) (a : J → ℝ) (β : ℝ)
    (hw : Measurable (weight P.W (fun k v => a k + v^2) β))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => a k + v^2) β (j,u) ∂μh) < ⊤) :
    CumulativeTest (weighted P.W (fun k v => a k + v^2) β)
      (weighted_rows P.W (fun k v => a k + v^2) β hw tp07_rowAE_proved
        (fun j => (P.positive j).mono (fun _ h => h.1))) P := by
  letI : IsFiniteMeasure (weighted P.W (fun k v => a k + v^2) β) :=
    finite_from_rows P.W (fun k v => a k + v^2) β tp07_rowTonelli_proved hw hs
  have hp : ∀ᵐ z ∂(baseMeasure : Measure (J × ℝ)), 0 < P.W z.1 z.2 :=
    (tp07_rowAE_proved (J := J) _).2
      (fun j => (P.positive j).mono (fun _ h => h.1))
  intro j R hR
  refine ⟨tp07_windowFunctional (weighted P.W (fun k v => a k + v^2) β)
    a β j R, cumulative (P.p0 j) R, ?_⟩
  intro f
  exact tp08_cumulative_affine P a β _ hw (tp08_joint_W P) hp f j R hR

theorem weak_cumulative {J : Type*} [MeasurableSpace J]
    (μ : Measure (J × ℝ)) (ha : RowAE μ) (P : NormalizedInputs J)
    (ht : CumulativeTest μ ha P) (f : ℕ → region μ) (g : region μ)
    (hw : WeakSeq μ f g) :
    ∀ j u, 0 ≤ u → Tendsto
      (fun m => cumulative ((band (normalizedInputs μ ha P)).p (f m) j).p u)
      atTop (𝓝 (cumulative ((band (normalizedInputs μ ha P)).p g j).p u)) := by
  intro j u hu
  obtain ⟨l,c,hl⟩ := ht j u hu
  simp only [hl]
  exact tendsto_const_nhds.add (hw l)

-- Standard finite-measure L2 bound, expressed as an epsilon modulus.
-- It is independent of the response and of weak convergence.
def UniformToNorm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∀ x y : H μ,
    (∀ᵐ z ∂μ, |x z-y z| ≤ d) → dist x y < e

theorem tp07_uniformToNorm_proved {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] : UniformToNorm μ := by
  intro e he
  let A : ℝ := (measureUnivNNReal μ : ℝ) ^ ((2 : ℝ≥0∞).toReal)⁻¹
  have hA : 0 ≤ A := Real.rpow_nonneg (by positivity) _
  let d : ℝ := e / (1 + A)
  have hd : 0 < d := div_pos he (by linarith)
  refine ⟨d, hd, ?_⟩
  intro x y hxy
  have hb : ∀ᵐ z ∂μ, ‖(x - y) z‖ ≤ d := by
    filter_upwards [Lp.coeFn_sub x y, hxy] with z hz h
    change (x - y) z = x z - y z at hz
    rw [hz, Real.norm_eq_abs]
    exact h
  have hn : ‖x - y‖ ≤ A * d := Lp.norm_le_of_ae_bound hd.le hb
  have hmul : d * (1 + A) = e := div_mul_cancel₀ e (by linarith)
  rw [dist_eq_norm]
  nlinarith

theorem weak_to_strong {J : Type*} [MeasurableSpace J] [Countable J]
    (μ : Measure (J × ℝ)) [IsFiniteMeasure μ]
    (ha : RowAE μ) (hm : RowMeas μ) (P : NormalizedInputs J) (K : Kernels J)
    (hb : (K.C/8)*(∑' j, budget (band (normalizedInputs μ ha P)) j) ≤ 1)
    (ht : CumulativeTest μ ha P) (hnorm : UniformToNorm μ)
    (hinv : ClassicalInverseBridge) (hwin : WindowSupport)
    (hmean : UnitMeanComparison) (hlip : TangentLipschitz)
    (hid : InverseResponseIdentity) (hint : UnitIntegralComparison)
    (hi : InverseIntegrable) (hkb : KernelLocalBound)
    (f : ℕ → region μ) (g : region μ) (hw : WeakSeq μ f g) :
    Tendsto (fun m => (hilbertMap μ ha hm (normalizedInputs μ ha P) K hb (f m)).val)
      atTop (𝓝 (hilbertMap μ ha hm (normalizedInputs μ ha P) K hb g).val) := by
  let D := normalizedInputs μ ha P
  let T := hilbertMap μ ha hm D K hb
  apply Metric.tendsto_nhds.mpr
  intro e he
  obtain ⟨d,hd,hmod⟩ := hnorm e he
  obtain ⟨N,hN⟩ := full_uniform_from_cumulative (band D) (positiveWrapper K)
    f g (weak_cumulative μ ha P ht f g hw) hinv hwin hmean hlip hid hint hi hkb d hd
  filter_upwards [eventually_ge_atTop N] with m hNm
  apply hmod
  have hrows : ∀ᵐ z ∂μ, |responseFunction μ D K (f m) z-responseFunction μ D K g z| ≤ d :=
    (ha _).2 (hN m hNm)
  filter_upwards [hilbertMap_ae μ ha hm D K hb (f m),
    hilbertMap_ae μ ha hm D K hb g,hrows] with z h1 h2 h3
  rw [h1,h2]
  exact h3

end
end MacM.EMB.C03

namespace MacM.EMB.C04
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
open MacM.EMB.C02.Hilbert MacM.EMB.C03
variable {Ω : Type*} [MeasurableSpace Ω]

-- Classical Hilbert weak sequential compactness, restricted to the
-- actual closed bounded convex band.
set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_weakSeq_closed_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} (hc : Convex ℝ S) (hs : IsClosed S)
    (f : ℕ → E) (g : E) (hf : ∀ n, f n ∈ S)
    (hw : ∀ l : E →L[ℝ] ℝ, Tendsto (fun n => l (f n)) atTop (𝓝 (l g))) :
    g ∈ S := by
  by_contra hg
  obtain ⟨l, u, hlu, hug⟩ := geometric_hahn_banach_closed_point hc hs hg
  have hle : l g ≤ u :=
    le_of_tendsto (hw l) (Eventually.of_forall (fun n => (hlu (f n) (hf n)).le))
  exact (not_lt_of_ge hle) hug

set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_region_weakSeq_closed (μ : Measure Ω)
    (f : ℕ → region μ) (g : H μ)
    (hw : ∀ l : H μ →L[ℝ] ℝ,
      Tendsto (fun n => l (f n).val) atTop (𝓝 (l g))) :
    g ∈ region μ := by
  exact tp08_weakSeq_closed_convex (region_convex μ)
    (region_closed μ (tp08_aeSubsequence_proved μ))
    (fun n => (f n).val) g (fun n => (f n).property) hw

-- A11.2: separability of the closed span of a sequence.
set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_isSeparable_subtype {E : Type*} [MetricSpace E]
    {s : Set E} (hs : TopologicalSpace.IsSeparable s) :
    TopologicalSpace.SeparableSpace ↥s := by
  exact hs.separableSpace

set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_countable_closedSpan_separable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℕ → E) :
    TopologicalSpace.SeparableSpace
      ↥((Submodule.span ℝ (Set.range f)).topologicalClosure) := by
  have h₁ : TopologicalSpace.IsSeparable (Set.range f) :=
    (Set.countable_range f).isSeparable
  have h₂ : TopologicalSpace.IsSeparable
      (Submodule.span ℝ (Set.range f) : Set E) := h₁.span
  have h₃ : TopologicalSpace.IsSeparable
      (closure (Submodule.span ℝ (Set.range f) : Set E)) := h₂.closure
  apply tp08_isSeparable_subtype
  change TopologicalSpace.IsSeparable
    (closure (Submodule.span ℝ (Set.range f) : Set E))
  exact h₃

section
open scoped InnerProductSpace

-- A11.3.1: bounded scalar sequences admit convergent subsequences.
theorem tp08_bounded_real_subseq (u : ℕ → ℝ) (B : ℝ)
    (hB : ∀ n, |u n| ≤ B) :
    ∃ L : ℝ, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun n => u (σ n)) atTop (𝓝 L) := by
  have hm : ∀ n, u n ∈ Icc (-B) B := fun n => abs_le.mp (hB n)
  obtain ⟨L, _, σ, hσ, hlim⟩ := isCompact_Icc.tendsto_subseq hm
  exact ⟨L, σ, hσ, hlim⟩


-- A11.3.2-3: pure natural-number refinement machinery.
theorem tp08_subseq_index_ge {f : ℕ → ℕ} (hf : StrictMono f) (k : ℕ) :
    k ≤ f k := by
  have h := hf.add_le_nat k 0
  simp only [Nat.add_zero] at h
  omega

def tp08_refinement (φ : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => id
  | n + 1 => tp08_refinement φ n ∘ φ n

theorem tp08_refinement_strictMono (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ n, StrictMono (φ n)) (n : ℕ) :
    StrictMono (tp08_refinement φ n) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih => exact ih.comp (hφ n)

theorem tp08_refinement_factor (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ n, StrictMono (φ n)) (j n : ℕ) (hjn : j ≤ n) :
    ∀ k : ℕ, ∃ q : ℕ, k ≤ q ∧
      tp08_refinement φ n k = tp08_refinement φ j q := by
  induction n with
  | zero =>
    have hj : j = 0 := by omega
    subst j
    intro k
    exact ⟨k, le_rfl, rfl⟩
  | succ n ih =>
    intro k
    by_cases hj : j ≤ n
    · obtain ⟨q, hq, heq⟩ := ih hj (φ n k)
      exact ⟨q, (tp08_subseq_index_ge (hφ n) k).trans hq, heq⟩
    · have he : j = n + 1 := by omega
      subst j
      exact ⟨k, le_rfl, rfl⟩

def tp08_diagonal (φ : ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  tp08_refinement φ n n

theorem tp08_diagonal_strictMono (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ n, StrictMono (φ n)) : StrictMono (tp08_diagonal φ) := by
  apply strictMono_nat_of_lt_succ
  intro n
  change tp08_refinement φ n n < tp08_refinement φ n (φ n (n + 1))
  apply tp08_refinement_strictMono φ hφ n
  have h := tp08_subseq_index_ge (hφ n) (n + 1)
  omega

theorem tp08_diagonal_factor (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ n, StrictMono (φ n)) (j : ℕ) :
    ∀ᶠ n in atTop, ∃ q : ℕ, n ≤ q ∧
      tp08_diagonal φ n = tp08_refinement φ j q := by
  filter_upwards [eventually_ge_atTop j] with n hn
  exact tp08_refinement_factor φ hφ j n hn n


-- A11.3.4: append after the scalar and nested candidates.
theorem tp08_diagonal_tendsto (a : ℕ → ℝ) (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ n, StrictMono (φ n)) (j : ℕ) (L : ℝ)
    (h : Tendsto (fun n => a (tp08_refinement φ j n)) atTop (𝓝 L)) :
    Tendsto (fun n => a (tp08_diagonal φ n)) atTop (𝓝 L) := by
  intro s hs
  have he : ∀ᶠ n in atTop, a (tp08_refinement φ j n) ∈ s := h hs
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  change ∀ᶠ n in atTop, a (tp08_diagonal φ n) ∈ s
  filter_upwards [eventually_ge_atTop N, tp08_diagonal_factor φ hφ j] with n hn hf
  obtain ⟨q, hq, heq⟩ := hf
  rw [heq]
  exact hN q (hn.trans hq)

theorem tp08_simultaneous_scalar_subseq (a : ℕ → ℕ → ℝ) (B : ℕ → ℝ)
    (hB : ∀ j n, |a j n| ≤ B j) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ j, ∃ L : ℝ, Tendsto (fun n => a j (σ n)) atTop (𝓝 L) := by
  classical
  have hex (j : ℕ) (r : ℕ → ℕ) :
      ∃ L : ℝ, ∃ p : ℕ → ℕ, StrictMono p ∧
        Tendsto (fun n => a j (r (p n))) atTop (𝓝 L) :=
    tp08_bounded_real_subseq (fun n => a j (r n)) (B j) (fun n => hB j (r n))
  choose L p hp ht using hex
  let r : ℕ → ℕ → ℕ := fun j => Nat.rec (motive := fun _ => ℕ → ℕ)
    id (fun k prev => prev ∘ p k prev) j
  let φ : ℕ → ℕ → ℕ := fun j => p j (r j)
  have hφ : ∀ j, StrictMono (φ j) := fun j => hp j (r j)
  have hr : ∀ j, tp08_refinement φ j = r j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      change tp08_refinement φ j ∘ φ j = r j ∘ p j (r j)
      rw [ih]
  refine ⟨tp08_diagonal φ, tp08_diagonal_strictMono φ hφ, ?_⟩
  intro j
  refine ⟨L j (r j), tp08_diagonal_tendsto (a j) φ hφ (j + 1) _ ?_⟩
  change Tendsto (fun n => a j (tp08_refinement φ (j + 1) n)) atTop (𝓝 (L j (r j)))
  rw [hr]
  exact ht j (r j)

-- A11.3.5: dense scalar tests on the separable closed span.
set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_dense_inner_subseq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℕ → E) (M : ℝ) (hM : ∀ n, ‖f n‖ ≤ M) :
    ∃ d : ℕ → ↥((Submodule.span ℝ (Set.range f)).topologicalClosure),
      DenseRange d ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
        ∀ j, ∃ L : ℝ,
          Tendsto (fun n => ⟪(d j : E), f (σ n)⟫_ℝ) atTop (𝓝 L) := by
  let S := (Submodule.span ℝ (Set.range f)).topologicalClosure
  letI : TopologicalSpace.SeparableSpace ↥S :=
    tp08_countable_closedSpan_separable f
  letI : Nonempty ↥S := ⟨0⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq ↥S
  obtain ⟨σ, hσ, hlim⟩ := tp08_simultaneous_scalar_subseq
    (fun j n => ⟪(d j : E), f n⟫_ℝ) (fun j => ‖(d j : E)‖ * M)
    (fun j n => (abs_real_inner_le_norm (d j : E) (f n)).trans
      (mul_le_mul_of_nonneg_left (hM n) (norm_nonneg _)))
  exact ⟨d, hd, σ, hσ, hlim⟩
end

section
open scoped InnerProductSpace

-- A11.4.1: uniform continuity in the test vector.
theorem tp08_inner_test_bound {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v w x : E) (M : ℝ) (hx : ‖x‖ ≤ M) :
    |⟪v, x⟫_ℝ - ⟪w, x⟫_ℝ| ≤ ‖v - w‖ * M := by
  rw [← inner_sub_left]
  exact (abs_real_inner_le_norm (v - w) x).trans
    (mul_le_mul_of_nonneg_left hx (norm_nonneg _))

-- A11.4.2: transfer of scalar Cauchy estimates between tests.
theorem tp08_inner_cauchy_compare {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v w x y : E) (M : ℝ) (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) :
    |⟪v, x⟫_ℝ - ⟪v, y⟫_ℝ| ≤
      2 * M * ‖v - w‖ + |⟪w, x⟫_ℝ - ⟪w, y⟫_ℝ| := by
  have h1 := tp08_inner_test_bound v w x M hx
  have h2 := tp08_inner_test_bound v w y M hy
  have h3 := abs_add (⟪v, x⟫_ℝ - ⟪w, x⟫_ℝ)
    (⟪w, x⟫_ℝ - ⟪w, y⟫_ℝ)
  have h4 := abs_add ((⟪v, x⟫_ℝ - ⟪w, x⟫_ℝ) +
    (⟪w, x⟫_ℝ - ⟪w, y⟫_ℝ)) (-(⟪v, y⟫_ℝ - ⟪w, y⟫_ℝ))
  rw [abs_neg] at h4
  have he : (⟪v, x⟫_ℝ - ⟪w, x⟫_ℝ) +
      (⟪w, x⟫_ℝ - ⟪w, y⟫_ℝ) - (⟪v, y⟫_ℝ - ⟪w, y⟫_ℝ) =
      ⟪v, x⟫_ℝ - ⟪v, y⟫_ℝ := by ring
  rw [← sub_eq_add_neg, he] at h4
  calc
    _ ≤ (‖v - w‖ * M + |⟪w, x⟫_ℝ - ⟪w, y⟫_ℝ|) + ‖v - w‖ * M :=
      h4.trans (add_le_add (h3.trans (add_le_add_right h1 _)) h2)
    _ = _ := by ring

end

section
open scoped InnerProductSpace

-- A11.4.3: extend scalar Cauchy convergence from a dense test family.
set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_dense_inner_cauchy {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) (d : ℕ → S) (hd : DenseRange d)
    (x : ℕ → E) (M : ℝ) (hM : ∀ n, ‖x n‖ ≤ M)
    (hc : ∀ j, CauchySeq (fun n => ⟪(d j : E), x n⟫_ℝ))
    (v : S) : CauchySeq (fun n => ⟪(v : E), x n⟫_ℝ) := by
  have hM0 : 0 ≤ M := (norm_nonneg (x 0)).trans (hM 0)
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hden : 0 < 4 * (M + 1) := by positivity
  obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp hd v
    (ε / (4 * (M + 1))) (div_pos hε hden)
  have hj' : ‖(v : E) - (d j : E)‖ < ε / (4 * (M + 1)) := by
    change dist (v : E) (d j : E) < _ at hj
    simpa only [dist_eq_norm] using hj
  have hb := (lt_div_iff₀ hden).mp hj'
  have hsmall : 2 * M * ‖(v : E) - (d j : E)‖ < ε / 2 := by
    nlinarith [norm_nonneg ((v : E) - (d j : E))]
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hc j) (ε / 2) (by positivity)
  refine ⟨N, ?_⟩
  intro m hm n hn
  have htest := hN m hm n hn
  rw [Real.dist_eq] at htest ⊢
  have hcmp := tp08_inner_cauchy_compare (v : E) (d j : E)
    (x m) (x n) M (hM m) (hM n)
  linarith

-- A11.4.4: completeness of the scalar field supplies the limit.
set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_dense_inner_converges {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) (d : ℕ → S) (hd : DenseRange d)
    (x : ℕ → E) (M : ℝ) (hM : ∀ n, ‖x n‖ ≤ M)
    (hc : ∀ j, CauchySeq (fun n => ⟪(d j : E), x n⟫_ℝ))
    (v : S) : ∃ L : ℝ, Tendsto (fun n => ⟪(v : E), x n⟫_ℝ) atTop (𝓝 L) :=
  cauchySeq_tendsto_of_complete (tp08_dense_inner_cauchy S d hd x M hM hc v)

end

section
open scoped InnerProductSpace

-- A11.4.5: a single subsequence converges against every closed-span test.
set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_closedSpan_inner_subseq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℕ → E) (M : ℝ) (hM : ∀ n, ‖f n‖ ≤ M) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ v : ↥((Submodule.span ℝ (Set.range f)).topologicalClosure),
        ∃ L : ℝ, Tendsto (fun n => ⟪(v : E), f (σ n)⟫_ℝ) atTop (𝓝 L) := by
  obtain ⟨d, hd, σ, hσ, hlim⟩ := tp08_dense_inner_subseq f M hM
  refine ⟨σ, hσ, ?_⟩
  intro v
  apply tp08_dense_inner_converges
    ((Submodule.span ℝ (Set.range f)).topologicalClosure)
    d hd (fun n => f (σ n)) M (fun n => hM (σ n)) _ v
  intro j
  obtain ⟨L, hL⟩ := hlim j
  exact hL.cauchySeq

end

section
open scoped InnerProductSpace

-- A11.5: scalar limits define a bounded real linear functional.
set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_inner_limit_functional {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) (x : ℕ → E) (M : ℝ)
    (hM : ∀ n, ‖x n‖ ≤ M)
    (hlim : ∀ v : S, ∃ L : ℝ,
      Tendsto (fun n => ⟪(v : E), x n⟫_ℝ) atTop (𝓝 L)) :
    ∃ l : S →L[ℝ] ℝ,
      (∀ v : S, Tendsto (fun n => ⟪(v : E), x n⟫_ℝ) atTop (𝓝 (l v))) ∧
      (∀ v : S, ‖l v‖ ≤ M * ‖v‖) := by
  classical
  choose L hL using hlim
  have hadd (v w : S) : L (v + w) = L v + L w := by
    apply tendsto_nhds_unique (hL (v + w))
    simpa only [Submodule.coe_add, inner_add_left] using (hL v).add (hL w)
  have hsmul (r : ℝ) (v : S) : L (r • v) = r * L v := by
    apply tendsto_nhds_unique (hL (r • v))
    simpa only [Submodule.coe_smul, real_inner_smul_left] using
      (tendsto_const_nhds.mul (hL v) :
        Tendsto (fun n => r * ⟪(v : E), x n⟫_ℝ) atTop (𝓝 (r * L v)))
  have hb (v : S) : ‖L v‖ ≤ M * ‖v‖ := by
    apply le_of_tendsto (hL v).norm
    apply Eventually.of_forall
    intro n
    rw [Real.norm_eq_abs]
    calc
      _ ≤ ‖(v : E)‖ * ‖x n‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖(v : E)‖ * M := mul_le_mul_of_nonneg_left (hM n) (norm_nonneg _)
      _ = M * ‖v‖ := by rw [mul_comm]; rfl
  let A : S →ₗ[ℝ] ℝ :=
    { toFun := L
      map_add' := hadd
      map_smul' := by
        intro r v
        exact hsmul r v }
  let l := A.mkContinuous M (fun v => hb v)
  exact ⟨l, fun v => hL v, fun v => hb v⟩

end

section
open scoped InnerProductSpace

-- A11.5.3: Riesz representation of the scalar limit functional.
set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_inner_limit_vector {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) [CompleteSpace S]
    (x : ℕ → E) (M : ℝ) (hM : ∀ n, ‖x n‖ ≤ M)
    (hlim : ∀ v : S, ∃ L : ℝ,
      Tendsto (fun n => ⟪(v : E), x n⟫_ℝ) atTop (𝓝 L)) :
    ∃ g : S, ‖g‖ ≤ M ∧
      ∀ v : S, Tendsto (fun n => ⟪(v : E), x n⟫_ℝ)
        atTop (𝓝 ⟪(v : E), (g : E)⟫_ℝ) := by
  obtain ⟨l, hl, hb⟩ := tp08_inner_limit_functional S x M hM hlim
  let g : S := (InnerProductSpace.toDual ℝ S).symm l
  have hM0 : 0 ≤ M := (norm_nonneg (x 0)).trans (hM 0)
  have hn : ‖g‖ = ‖l‖ := (InnerProductSpace.toDual ℝ S).symm.norm_map l
  refine ⟨g, hn.le.trans (l.opNorm_le_bound hM0 hb), ?_⟩
  intro v
  have he : ⟪g, v⟫_ℝ = l v := InnerProductSpace.toDual_symm_apply
  have he' : ⟪(v : E), (g : E)⟫_ℝ = l v := by
    rw [real_inner_comm]
    exact he
  rw [he']
  exact hl v

-- A11.5.4: integrate extraction and representation on the closed span.
set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_closedSpan_weak_subseq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : ℕ → E) (M : ℝ) (hM : ∀ n, ‖f n‖ ≤ M) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ g : ↥((Submodule.span ℝ (Set.range f)).topologicalClosure),
        ‖g‖ ≤ M ∧
        ∀ v : ↥((Submodule.span ℝ (Set.range f)).topologicalClosure),
          Tendsto (fun n => ⟪(v : E), f (σ n)⟫_ℝ)
            atTop (𝓝 ⟪(v : E), (g : E)⟫_ℝ) := by
  let S := (Submodule.span ℝ (Set.range f)).topologicalClosure
  letI : CompleteSpace S :=
    (Submodule.isClosed_topologicalClosure (Submodule.span ℝ (Set.range f))).completeSpace_coe
  obtain ⟨σ, hσ, hlim⟩ := tp08_closedSpan_inner_subseq f M hM
  obtain ⟨g, hg, hconv⟩ := tp08_inner_limit_vector S
    (fun n => f (σ n)) M (fun n => hM (σ n)) hlim
  exact ⟨σ, hσ, g, hg, hconv⟩

end

section
open scoped InnerProductSpace

-- A11.6.1: projection preserves all pairings with vectors in the span.
theorem tp08_projection_test_pairing {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) [CompleteSpace S] (v : E) (w : S) :
    ⟪(S.orthogonalProjection v : E), (w : E)⟫_ℝ =
      ⟪v, (w : E)⟫_ℝ := by
  exact S.inner_orthogonalProjection_eq_of_mem_right w v

-- A11.6.2: ambient scalar convergence of a bounded subsequence.
set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_ambient_inner_subseq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : ℕ → E) (M : ℝ) (hM : ∀ n, ‖f n‖ ≤ M) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g : E, ‖g‖ ≤ M ∧
      ∀ v : E, Tendsto (fun n => ⟪v, f (σ n)⟫_ℝ)
        atTop (𝓝 ⟪v, g⟫_ℝ) := by
  let S := (Submodule.span ℝ (Set.range f)).topologicalClosure
  letI : CompleteSpace S :=
    (Submodule.isClosed_topologicalClosure (Submodule.span ℝ (Set.range f))).completeSpace_coe
  obtain ⟨σ, hσ, g, hg, hc⟩ := tp08_closedSpan_weak_subseq f M hM
  refine ⟨σ, hσ, (g : E), hg, ?_⟩
  intro v
  have hf (n : ℕ) : f (σ n) ∈ S :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨σ n, rfl⟩)
  have he : (fun n => ⟪(S.orthogonalProjection v : E), f (σ n)⟫_ℝ) =
      (fun n => ⟪v, f (σ n)⟫_ℝ) := by
    funext n
    exact tp08_projection_test_pairing S v ⟨f (σ n), hf n⟩
  have h := hc (S.orthogonalProjection v)
  rw [he, tp08_projection_test_pairing S v g] at h
  exact h

-- A11.6.3: convergence against every ambient continuous linear functional.
set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_ambient_weak_subseq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : ℕ → E) (M : ℝ) (hM : ∀ n, ‖f n‖ ≤ M) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g : E, ‖g‖ ≤ M ∧
      ∀ l : E →L[ℝ] ℝ, Tendsto (fun n => l (f (σ n))) atTop (𝓝 (l g)) := by
  obtain ⟨σ, hσ, g, hg, hc⟩ := tp08_ambient_inner_subseq f M hM
  refine ⟨σ, hσ, g, hg, ?_⟩
  intro l
  let v := (InnerProductSpace.toDual ℝ E).symm l
  have he (w : E) : ⟪v, w⟫_ℝ = l w := InnerProductSpace.toDual_symm_apply
  simpa only [he] using hc v

end

def WeakExtraction (μ : Measure Ω) : Prop :=
  ∀ f : ℕ → region μ, ∃ g : region μ, ∃ n : ℕ → ℕ,
    StrictMono n ∧ WeakSeq μ (fun m => f (n m)) g

-- A11.7: finite-measure weak extraction in the admissible region.
set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_weakExtraction_proved (μ : Measure Ω) [IsFiniteMeasure μ] :
    WeakExtraction μ := by
  intro f
  let M : ℝ := measureUnivNNReal μ ^ ((2 : ℝ≥0∞).toReal)⁻¹ * (1 : ℝ)
  obtain ⟨σ, hσ, g, hg, hw⟩ := tp08_ambient_weak_subseq
    (fun n => (f n).val) M (fun n => region_norm_bound μ (f n).val (f n).property)
  have hmem : g ∈ region μ :=
    tp08_region_weakSeq_closed μ (fun n => f (σ n)) g hw
  exact ⟨⟨g, hmem⟩, σ, hσ, hw⟩

def StrongSequential (μ : Measure Ω) (T : region μ → region μ) : Prop :=
  ∀ f : ℕ → region μ, ∀ g : region μ, WeakSeq μ f g →
    Tendsto (fun m => (T (f m)).val) atTop (𝓝 (T g).val)

-- Standard metric-space criterion, independent of the particular map.
def MetricCompactCriterion (μ : Measure Ω) : Prop :=
  ∀ S : Set (H μ),
    (∀ y : ℕ → H μ, (∀ m, y m ∈ S) →
      ∃ z ∈ S, ∃ n : ℕ → ℕ, StrictMono n ∧
        Tendsto (fun m => y (n m)) atTop (𝓝 z)) → IsCompact S

theorem tp08_metricCompactCriterion_proved (μ : Measure Ω) : MetricCompactCriterion μ := by
  intro S h
  apply IsSeqCompact.isCompact
  intro y hy
  exact h y hy

theorem compact_actual_image (μ : Measure Ω) (T : region μ → region μ)
    (he : WeakExtraction μ) (hs : StrongSequential μ T)
    (hc : MetricCompactCriterion μ) :
    IsCompact (Set.range (fun f : region μ => (T f).val)) := by
  apply hc
  intro y hy
  choose f hf using hy
  obtain ⟨g,n,hn,hw⟩ := he f
  refine ⟨(T g).val,⟨g,rfl⟩,n,hn,?_⟩
  have ht := hs (fun m => f (n m)) g hw
  have hEq : (fun m => y (n m)) = (fun m => (T (f (n m))).val) := by
    funext m
    exact (hf (n m)).symm
  rw [hEq]
  exact ht

-- Standard norm convergence implies weak convergence and the metric
-- sequential criterion for continuity. Neither assumes continuity of T.
def NormImpliesWeak (μ : Measure Ω) : Prop :=
  ∀ f : ℕ → region μ, ∀ g : region μ,
    Tendsto f atTop (𝓝 g) → WeakSeq μ f g

theorem tp08_normImpliesWeak_proved (μ : Measure Ω) : NormImpliesWeak μ := by
  intro f g h l
  exact ((l.continuous.comp continuous_subtype_val).tendsto g).comp h

def MetricContinuityCriterion (μ : Measure Ω) : Prop :=
  ∀ F : region μ → H μ,
    (∀ f : ℕ → region μ, ∀ g : region μ,
      Tendsto f atTop (𝓝 g) →
      Tendsto (fun m => F (f m)) atTop (𝓝 (F g))) → Continuous F

set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_metricContinuityCriterion_proved (μ : Measure Ω) : MetricContinuityCriterion μ := by
  intro F h
  apply SeqContinuous.continuous
  intro f g hf
  exact h f g hf

theorem continuous_actual_map (μ : Measure Ω) (T : region μ → region μ)
    (hw : NormImpliesWeak μ) (hs : StrongSequential μ T)
    (hc : MetricContinuityCriterion μ) :
    Continuous (fun f : region μ => (T f).val) := by
  apply hc
  intro f g hf
  exact hs f g (hw f g hf)

theorem schauder_hypotheses (μ : Measure Ω) [IsFiniteMeasure μ]
    (T : region μ → region μ) (hclosed : AESubsequence μ)
    (he : WeakExtraction μ) (hs : StrongSequential μ T)
    (hc : MetricCompactCriterion μ) (hw : NormImpliesWeak μ)
    (hcont : MetricContinuityCriterion μ) :
    (region μ).Nonempty ∧ IsClosed (region μ) ∧ Convex ℝ (region μ) ∧
    (∃ M : ℝ, ∀ f ∈ region μ, ‖f‖ ≤ M) ∧
    Continuous (fun f : region μ => (T f).val) ∧
    IsCompact (Set.range (fun f : region μ => (T f).val)) := by
  exact ⟨region_nonempty μ,region_closed μ hclosed,region_convex μ,
    ⟨_,fun f hf => region_norm_bound μ f hf⟩,
    continuous_actual_map μ T hw hs hcont,compact_actual_image μ T he hs hc⟩

end
end MacM.EMB.C04

namespace MacM.EMB.C04
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03
open MacM.ST.M03

theorem normalized_schauder_hypotheses {J : Type*} [MeasurableSpace J] [Countable J]
    (μ : Measure (J × ℝ)) [IsFiniteMeasure μ]
    (ha : RowAE μ) (hm : RowMeas μ) (P : NormalizedInputs J) (K : Kernels J)
    (hb : (K.C/8)*(∑' j, budget (band (normalizedInputs μ ha P)) j) ≤ 1)
    (ht : CumulativeTest μ ha P) (hnorm : UniformToNorm μ)
    (hinv : ClassicalInverseBridge) (hwin : WindowSupport)
    (hmean : UnitMeanComparison) (hlip : TangentLipschitz)
    (hid : InverseResponseIdentity) (hint : UnitIntegralComparison)
    (hi : InverseIntegrable) (hkb : KernelLocalBound)
    (hclosed : AESubsequence μ) (he : WeakExtraction μ)
    (hc : MetricCompactCriterion μ) (hw : NormImpliesWeak μ)
    (hcont : MetricContinuityCriterion μ) :
    let T := hilbertMap μ ha hm (normalizedInputs μ ha P) K hb
    (region μ).Nonempty ∧ IsClosed (region μ) ∧ Convex ℝ (region μ) ∧
    (∃ M : ℝ, ∀ f ∈ region μ, ‖f‖ ≤ M) ∧
    Continuous (fun f : region μ => (T f).val) ∧
    IsCompact (Set.range (fun f : region μ => (T f).val)) := by
  dsimp only
  apply schauder_hypotheses μ _ hclosed he _ hc hw hcont
  intro f g hfg
  exact weak_to_strong μ ha hm P K hb ht hnorm hinv hwin hmean hlip hid hint hi hkb f g hfg

end
end MacM.EMB.C04

namespace MacM.EMB.C05
noncomputable section
open scoped BigOperators
-- Summation assembly for the thermal trace and total variation.
-- d is the reciprocal cell cost, a and p the positive atomic and
-- removed thermal weights. The cell inequality is the I.2 Taylor
-- estimate with Gaussian curvature 2 beta and Poincare variance.
theorem thermal_additive {I : Type*} (a p d : I → ℝ)
    (ha : Summable a) (hp : Summable p) (hd : Summable d)
    (β B2 Z : ℝ) (hβ : 0 ≤ β)
    (hc : ∀ i, |a i-p i| ≤ β/Real.pi^2*d i)
    (hD : (∑' i, d i) ≤ B2) (hP : (∑' i, p i) ≤ Z) :
    (∑' i, a i) ≤ Z+β/Real.pi^2*B2 := by
  have h : ∀ i, a i ≤ p i+β/Real.pi^2*d i := by
    intro i
    linarith [le_abs_self (a i-p i),hc i]
  have hh := tsum_le_tsum h ha (hp.add (hd.mul_left (β/Real.pi^2)))
  rw [hp.tsum_add (hd.mul_left (β/Real.pi^2)),tsum_mul_left] at hh
  exact hh.trans (add_le_add hP (mul_le_mul_of_nonneg_left hD (by positivity)))

theorem restored_tv (A P R Z β B2 eps W : ℝ)
    (ha : A ≤ Z+β/Real.pi^2*B2) (hp : P ≤ Z)
    (hr : R ≤ eps*W) (tv : ℝ) (ht : tv ≤ A+P+R) :
    tv ≤ 2*Z+β/Real.pi^2*B2+eps*W := by linarith

-- Same deduction for omitted cells. Common selection of the set
-- comes from simultaneous envelope tails, not from this inequality.
theorem omitted_thermal {I : Type*} [DecidableEq I] (S : Finset I)
    (a p d : I → ℝ) (β D Z : ℝ) (hβ : 0 ≤ β)
    (ha : Summable (fun i => if i ∈ S then 0 else a i))
    (hp : Summable (fun i => if i ∈ S then 0 else p i))
    (hd : Summable (fun i => if i ∈ S then 0 else d i))
    (hc : ∀ i, |a i-p i| ≤ β/Real.pi^2*d i)
    (hD : (∑' i, if i ∈ S then 0 else d i) ≤ D)
    (hP : (∑' i, if i ∈ S then 0 else p i) ≤ Z) :
    (∑' i, if i ∈ S then 0 else a i) ≤ Z+β/Real.pi^2*D := by
  apply thermal_additive _ _ _ ha hp hd β D Z hβ _ hD hP
  intro i
  by_cases h : i ∈ S
  · simp [h]
  · simpa [h] using hc i

end
end MacM.EMB.C05

namespace MacM.EMB.C05
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
open Wariorge.CellMeasure Wariorge.CellTaylor Wariorge.Quantile
  Wariorge.QuantilePopulation Wariorge.UniformGlobalResponse
open MacM.EMB.C01

def gaussian (j β u : ℝ) := Real.exp (-β*(|j|+u^2))
def gaussianD (j β u : ℝ) := -2*β*u*gaussian j β u
def gaussianDD (j β u : ℝ) := 2*β*(2*β*u^2-1)*gaussian j β u

-- Classical elementary calculus interface; no cell estimate assumed.
def GaussianCalculus : Prop :=
  ∀ j β : ℝ, 0 ≤ β →
    (∀ u, HasDerivAt (gaussian j β) (gaussianD j β u) u) ∧
    (∀ u, HasDerivAt (gaussianD j β) (gaussianDD j β u) u) ∧
    (∀ u, |gaussianDD j β u| ≤ 2*β)

theorem gaussian_cell (P : HalfLineDensity) (hr : ReciprocalLocal P)
    (hi : IntegrableOn (fun x => (P.p x)⁻¹) (Ici 0) volume)
    (hs : Substitution P) (hd : InverseDerivative P) (ha : InverseAC P)
    (hp : UnitPoincare) (hg : GaussianCalculus)
    (j β : ℝ) (hβ : 0 ≤ β) (n : ℕ) :
    |cellDefect (quantileCell P hr n).measure (gaussian j β)| ≤
      β/Real.pi^2*(∫ u in Icc (boundary P n) (boundary P (n+1)), (P.p u)⁻¹ ∂volume) := by
  let c := quantileCell P hr n
  obtain ⟨h1,h2,h3⟩ := hg j β hβ
  have hm : Continuous (gaussian j β) := by
    unfold gaussian
    fun_prop
  have ht := (integrated_taylor_bound c.measure c.l c.r (Wariorge.CellResponse.density_measure_support c)
    (gaussian j β) (gaussianD j β) (gaussianDD j β) (2*β)
    hm.aestronglyMeasurable (fun u _ => h1 u) (fun u _ => h2 u)
    (fun u _ => h3 u)).2
  have hv := actual_cell_poincare P hr hi hs hd ha hp n
  calc
    _ ≤ (2*β)/2*(∫ u, (u-mean c.measure)^2 ∂c.measure) := ht
    _ ≤ (2*β)/2*((∫ u in Icc (boundary P n) (boundary P (n+1)), (P.p u)⁻¹ ∂volume)/Real.pi^2) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = _ := by ring

-- A single common retention theorem controls both nonnegative budgets
-- by applying the inherited result to their sum.
theorem simultaneous_retention {I X : Type*} [DecidableEq I]
    (a b : X → I → ℕ → ℝ) (A B : I → ℝ)
    (ha : ∀ x i n, 0 ≤ a x i n) (hb : ∀ x i n, 0 ≤ b x i n)
    (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    (sA : Summable A) (sB : Summable B)
    (sa : ∀ x i, Summable (a x i)) (sb : ∀ x i, Summable (b x i))
    (ra : ∀ x i, (∑' n, a x i n) ≤ A i)
    (rb : ∀ x i, (∑' n, b x i n) ≤ B i)
    (tail : ∀ i δ, 0 < δ → ∃ K : ℕ, ∀ x,
      (∑' n, (a x i (K+n)+b x i (K+n))) ≤ δ)
    (ε : ℝ) (he : 0 < ε) :
    ∃ (S : Finset I) (K : I → ℕ), ∀ x,
      Summable (fun z : I × ℕ => if z.1 ∈ S ∧ z.2 < K z.1 then 0 else a x z.1 z.2+b x z.1 z.2) ∧
      (∑' z : I × ℕ, if z.1 ∈ S ∧ z.2 < K z.1 then 0 else a x z.1 z.2+b x z.1 z.2) < ε := by
  apply uniform_finite_retention (fun x i n => a x i n+b x i n) (fun i => A i+B i)
    (fun x i n => add_nonneg (ha x i n) (hb x i n))
    (fun i => add_nonneg (hA i) (hB i)) (sA.add sB)
    (fun x i => (sa x i).add (sb x i)) _ tail ε he
  intro x i
  rw [(sa x i).tsum_add (sb x i)]
  exact add_le_add (ra x i) (rb x i)

end
end MacM.EMB.C05

namespace MacM.EMB.C05
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
open Wariorge.CellMeasure Wariorge.CellTaylor Wariorge.Quantile
  Wariorge.QuantilePopulation Wariorge.UniformGlobalResponse
open MacM.EMB.C01

-- Actual combined envelope on a provisional density, not an assumed tail.
theorem combined_coordinate_tail (P : HalfLineDensity) (g G : ℝ → ℝ)
    (hg : IntegrableOn g (Ici 0) volume)
    (hG : IntegrableOn G (Ici 0) volume)
    (hb : ∀ᵐ u ∂(volume.restrict (Ici (0 : ℝ))), 0 ≤ g u ∧ g u ≤ G u)
    (R : ℝ) (hR : 0 ≤ R) (K : ℕ) (hK : cumulative P.p R ≤ (K : ℝ)) :
    (∑' n : ℕ, ∫ u in Icc (boundary P (K+n)) (boundary P (K+n+1)), g u ∂volume)
      ≤ ∫ u in Ioi R, G u ∂volume := by
  have hsub : Ioi (boundary P K) ⊆ Ioi R :=
    fun u hu => (Wariorge.GlobalCellEstimates.cutoff_precedes_boundary P R hR K hK).trans_lt hu
  have hRsub : Ioi R ⊆ Ici (0 : ℝ) := fun u hu => hR.trans hu.le
  have hsub' := hsub.trans hRsub
  rw [Wariorge.InfiniteCellAssembly.cell_integral_exact P g K (hg.mono_set hsub')]
  have hle : ∀ᵐ u ∂(volume.restrict (Ioi (boundary P K))), g u ≤ G u := by
    filter_upwards [ae_mono (Measure.restrict_mono hsub' le_rfl) hb] with u hu
    exact hu.2
  have hpos : ∀ᵐ u ∂(volume.restrict (Ioi R)), 0 ≤ G u := by
    filter_upwards [ae_mono (Measure.restrict_mono hRsub le_rfl) hb] with u hu
    exact hu.1.trans hu.2
  have hm := integral_mono_ae (hg.mono_set hsub') (hG.mono_set hsub') hle
  exact hm.trans (Wariorge.InfiniteCellAssembly.integral_subset_nonneg G _ _
    measurableSet_Ioi measurableSet_Ioi hsub (hG.mono_set hRsub) hpos)

end
end MacM.EMB.C05

namespace MacM.EMB.C05
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
open Wariorge.CellResponse Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.InfiniteCellAssembly Wariorge.UniformGlobalResponse

def combinedIntegrand {I X : Type*} (A : DensityBand I X)
    (J : I → ℝ) (β : ℝ) (x : X) (i : I) (u : ℝ) : ℝ :=
  ((A.p x i).p u)⁻¹ + (A.p x i).p u * gaussian (J i) β u

def combinedEnvelope {I X : Type*} (A : DensityBand I X)
    (J : I → ℝ) (β : ℝ) (i : I) (u : ℝ) : ℝ :=
  A.g i u + A.q i u * gaussian (J i) β u

theorem actual_combined_domination {I X : Type*} (A : DensityBand I X)
    (J : I → ℝ) (β : ℝ) (x : X) (i : I) :
    ∀ᵐ u ∂(volume.restrict (Ici (0 : ℝ))),
      0 ≤ combinedIntegrand A J β x i u ∧
      combinedIntegrand A J β x i u ≤ combinedEnvelope A J β i u := by
  filter_upwards [A.reciprocal_envelope x i,A.upper_envelope x i] with u hr ht
  have hpos : 0 ≤ gaussian (J i) β u := (Real.exp_pos _).le
  exact ⟨add_nonneg hr.1 (mul_nonneg ht.1 hpos),
    add_le_add hr.2 (mul_le_mul_of_nonneg_right ht.2 hpos)⟩

theorem actual_common_row_tail {I X : Type*} [Nonempty X] (A : DensityBand I X)
    (J : I → ℝ) (β : ℝ) (i : I)
    (hq : IntegrableOn (fun u => A.q i u * Real.exp (-β*(|J i|+u^2))) (Ici 0) volume)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ x : X,
      (∑' n : ℕ, ∫ u in Icc (boundary (A.p x i) (K+n))
        (boundary (A.p x i) (K+n+1)), combinedIntegrand A J β x i u ∂volume) ≤ δ := by
  have hG : IntegrableOn (combinedEnvelope A J β i) (Ici 0) volume :=
    (A.reciprocal_integrable i).add hq
  have hG0 : ∀ᵐ u ∂(volume.restrict (Ici (0 : ℝ))), 0 ≤ combinedEnvelope A J β i u := by
    filter_upwards [A.reciprocal_nonnegative i,A.upper_envelope (Classical.choice (inferInstance : Nonempty X)) i] with u hr ht
    exact add_nonneg hr (mul_nonneg (ht.1.trans ht.2) (Real.exp_pos _).le)
  obtain ⟨R,hR,hsmall⟩ := envelope_tail_small (A.ref i) _ hG hG0 δ hδ
  obtain ⟨K,hK⟩ := exists_nat_ge (∫ u in Icc 0 R, A.q i u ∂volume)
  refine ⟨K,?_⟩
  intro x
  have hsub : Icc (0 : ℝ) R ⊆ Ici (0 : ℝ) := fun _ h => h.1
  have hu : ∀ᵐ u ∂base 0 R, (A.p x i).p u ≤ A.q i u := by
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) (A.upper_envelope x i)] with u hu
    exact hu.2
  have hc := cumulative_upper_envelope (A.p x i) (A.q i) R hR (A.upper_local i R hR) hu
  have hi := reciprocal_envelope_integrable (A.p x i) (A.g i)
    (A.measurable_p x i) (A.reciprocal_integrable i) (A.reciprocal_envelope x i)
  have hg : IntegrableOn (combinedIntegrand A J β x i) (Ici 0) volume :=
    hi.add (thermal_density_integrable A x J β i hq)
  exact (combined_coordinate_tail (A.p x i) _ _ hg hG
    (actual_combined_domination A J β x i) R hR K (hc.trans hK)).trans hsmall.le

end
end MacM.EMB.C05

namespace MacM.EMB.C05
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.InfiniteCellAssembly
open Wariorge.UniformGlobalResponse

def combinedCell {I X : Type*} (A : DensityBand I X) (J : I → ℝ)
    (β : ℝ) (x : X) (i : I) (n : ℕ) : ℝ :=
  ∫ u in Icc (boundary (A.p x i) n) (boundary (A.p x i) (n+1)),
    combinedIntegrand A J β x i u ∂volume

theorem actual_global_retention {I X : Type*} [Nonempty X] [DecidableEq I]
    (A : DensityBand I X) (J : I → ℝ) (β : ℝ)
    (hq : ∀ i, IntegrableOn (fun u => A.q i u * Real.exp (-β*(|J i|+u^2))) (Ici 0) volume)
    (hs : Summable (thermalEnvelope A J β))
    (e : ℝ) (he : 0 < e) :
    ∃ (S : Finset I) (K : I → ℕ), ∀ x : X,
      Summable (fun z : I × ℕ => if z.1 ∈ S ∧ z.2 < K z.1 then 0 else combinedCell A J β x z.1 z.2) ∧
      (∑' z : I × ℕ, if z.1 ∈ S ∧ z.2 < K z.1 then 0 else combinedCell A J β x z.1 z.2) < e := by
  let B := fun i => budget A i + thermalEnvelope A J β i
  have hG (i : I) : IntegrableOn (combinedEnvelope A J β i) (Ici 0) volume :=
    (A.reciprocal_integrable i).add (hq i)
  have hg (x : X) (i : I) : IntegrableOn (combinedIntegrand A J β x i) (Ici 0) volume :=
    (reciprocal_envelope_integrable (A.p x i) (A.g i) (A.measurable_p x i)
      (A.reciprocal_integrable i) (A.reciprocal_envelope x i)).add
      (thermal_density_integrable A x J β i (hq i))
  have hn (x : X) (i : I) : ∀ᵐ u ∂(volume.restrict (Ici (0 : ℝ))),
      0 ≤ combinedIntegrand A J β x i u :=
    (actual_combined_domination A J β x i).mono (fun _ h => h.1)
  apply uniform_finite_retention (combinedCell A J β) B
  · intro x i n
    apply integral_nonneg_of_ae
    have hsub : Icc (boundary (A.p x i) n) (boundary (A.p x i) (n+1)) ⊆ Ici (0 : ℝ) :=
      fun _ h => (boundary_spec (A.p x i) n).1.trans h.1
    exact ae_mono (Measure.restrict_mono hsub le_rfl) (hn x i)
  · intro i
    exact add_nonneg (budget_nonneg A i) (thermal_envelope_nonneg A (Classical.choice (inferInstance : Nonempty X)) J β i)
  · exact A.budget_summable.add hs
  · intro x i
    simpa [combinedCell] using weighted_cells_summable (A.p x i) _ 0 (hg x i) (hn x i)
  · intro x i
    have hsub : Ioi (0 : ℝ) ⊆ Ici (0 : ℝ) := fun u h => (show 0 < u from h).le
    have ht := combined_coordinate_tail (A.p x i) _ _ (hg x i) (hG i)
      (actual_combined_domination A J β x i) 0 le_rfl 0 (by simp [cumulative_zero])
    have hEq : (∫ u in Ioi (0 : ℝ), combinedEnvelope A J β i u ∂volume) = B i := by
      unfold combinedEnvelope B budget thermalEnvelope gaussian
      exact integral_add ((A.reciprocal_integrable i).mono_set hsub) ((hq i).mono_set hsub)
    rw [hEq] at ht
    simpa [combinedCell] using ht
  · intro i δ hδ
    exact actual_common_row_tail A J β i (hq i) δ hδ
  · exact he

end
end MacM.EMB.C05

namespace MacM.EMB.C05
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
open Wariorge.CellMeasure Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.GlobalCellEstimates Wariorge.InfiniteCellAssembly Wariorge.UniformGlobalResponse
open MacM.EMB.C01

theorem actual_reciprocal_budget {I X : Type*} (A : DensityBand I X) (x : X) :
    Summable (fun z : I × ℕ => reciprocalMass (A.p x z.1) z.2) ∧
    (∑' z : I × ℕ, reciprocalMass (A.p x z.1) z.2) ≤ ∑' i, budget A i := by
  apply pair_summable_and_bound (fun i n => reciprocalMass (A.p x i) n) (budget A)
    (fun i n => reciprocalMass_nonneg (A.p x i) (A.local_rec x i) n)
    _ A.budget_summable (budget_nonneg A)
  intro i S
  have hi := reciprocal_envelope_integrable (A.p x i) (A.g i)
    (A.measurable_p x i) (A.reciprocal_integrable i) (A.reciprocal_envelope x i)
  have hn : ∀ᵐ u ∂(volume.restrict (Ici (0 : ℝ))), 0 ≤ ((A.p x i).p u)⁻¹ := by
    filter_upwards [A.reciprocal_envelope x i] with u hu
    exact hu.1
  have hs := reciprocal_series_summable (A.p x i) 0 hi hn
  have hs' : Summable (reciprocalMass (A.p x i)) := by simpa using hs
  have hb := combined_coordinate_tail (A.p x i) (fun u => ((A.p x i).p u)⁻¹)
    (A.g i) hi (A.reciprocal_integrable i) (A.reciprocal_envelope x i)
    0 le_rfl 0 (by simp [cumulative_zero])
  have hb' : (∑' n, reciprocalMass (A.p x i) n) ≤ budget A i := by
    simpa [reciprocalMass,budget] using hb
  exact (hs'.sum_le_tsum S (fun n _ => reciprocalMass_nonneg (A.p x i) (A.local_rec x i) n)).trans hb'

theorem actual_atomic_additive {I X : Type*} (A : DensityBand I X) (x : X)
    (J : I → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (hq : ∀ i, IntegrableOn (fun u => A.q i u * Real.exp (-β*(|J i|+u^2))) (Ici 0) volume)
    (hs : Summable (thermalEnvelope A J β))
    (hqhalf : ∀ i, IntegrableOn (fun u => A.q i u * Real.exp (-(β/2)*(|J i|+u^2))) (Ici 0) volume)
    (hshalf : Summable (thermalEnvelope A J (β/2)))
    (hsub : ∀ i, Substitution (A.p x i))
    (hder : ∀ i, InverseDerivative (A.p x i))
    (hac : ∀ i, InverseAC (A.p x i))
    (hp : UnitPoincare) (hg : GaussianCalculus) :
    (∑' z : I × ℕ, atomWeight A x J β z.1 z.2) ≤
      (∑' i, thermalEnvelope A J β i)+β/Real.pi^2*(∑' i, budget A i) := by
  obtain ⟨ha,_⟩ := atoms_global_thermal A x J β hβ hqhalf hshalf
  obtain ⟨hr,hrb⟩ := removed_global_thermal A x J β hq hs
  obtain ⟨hd,hdb⟩ := actual_reciprocal_budget A x
  apply thermal_additive _ _ _ ha hr hd β _ _ hβ _ hdb hrb
  intro z
  have hi := reciprocal_envelope_integrable (A.p x z.1) (A.g z.1)
    (A.measurable_p x z.1) (A.reciprocal_integrable z.1) (A.reciprocal_envelope x z.1)
  exact gaussian_cell (A.p x z.1) (A.local_rec x z.1) hi
    (hsub z.1) (hder z.1) (hac z.1) hp hg (J z.1) β hβ z.2

-- TV triangle inequality and weighted compensation integral are
-- separate classical measure inputs, not an atomic thermal estimate.
theorem actual_restored_bound {I X : Type*} (A : DensityBand I X) (x : X)
    (J : I → ℝ) (β eps W tv R : ℝ)
    (hatom : (∑' z : I × ℕ, atomWeight A x J β z.1 z.2) ≤
      (∑' i, thermalEnvelope A J β i)+β/Real.pi^2*(∑' i, budget A i))
    (hq : ∀ i, IntegrableOn (fun u => A.q i u * Real.exp (-β*(|J i|+u^2))) (Ici 0) volume)
    (hs : Summable (thermalEnvelope A J β))
    (hR : R ≤ eps*W)
    (htv : tv ≤ (∑' z : I × ℕ, atomWeight A x J β z.1 z.2)+
      (∑' z : I × ℕ, removedWeight A x J β z.1 z.2)+R) :
    tv ≤ 2*(∑' i, thermalEnvelope A J β i)+
      β/Real.pi^2*(∑' i, budget A i)+eps*W :=
  restored_tv _ _ _ _ _ _ _ _ hatom (removed_global_thermal A x J β hq hs).2 hR tv htv

end
end MacM.EMB.C05
