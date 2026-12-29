import Mathlib
import EMB.Foundations.Part1

/-! Shared foundations, part 2 of 5. -/

open MeasureTheory Set
open scoped ENNReal

namespace Wariorge.ResponseContinuityAssembly
open Filter Wariorge.UniformGlobalResponse
open scoped BigOperators Topology

theorem signed_sum_summable {I : Type*} (a : I → ℝ)
    (ha : Summable (fun i => |a i|)) : Summable a :=
  Summable.of_norm_bounded _ ha (fun i => by rw [Real.norm_eq_abs])

theorem signed_sum_abs_bound {I : Type*} (a : I → ℝ)
    (ha : Summable (fun i => |a i|)) :
    |∑' i, a i| ≤ ∑' i, |a i| := by
  simpa only [Real.norm_eq_abs] using
    (norm_tsum_le_tsum_norm (f := a) (by simpa only [Real.norm_eq_abs] using ha))

theorem retained_sum_approx {I : Type*} [DecidableEq I] (a : I → ℝ)
    (ha : Summable (fun i => |a i|)) (S : Finset I) :
    |(∑' i, a i) - ∑ i ∈ S, a i| ≤
      ∑' i, if i ∈ S then 0 else |a i| := by
  let b : I → ℝ := fun i => if i ∈ S then a i else 0
  let c : I → ℝ := fun i => if i ∈ S then 0 else a i
  have hb : Summable (fun i => |b i|) :=
    Summable.of_nonneg_of_le (fun i => abs_nonneg _) (fun i => by
      by_cases hi : i ∈ S <;> simp [b,hi,abs_nonneg]) ha
  have hc : Summable (fun i => |c i|) :=
    Summable.of_nonneg_of_le (fun i => abs_nonneg _) (fun i => by
      by_cases hi : i ∈ S <;> simp [c,hi,abs_nonneg]) ha
  have he : (∑' i, b i) = ∑ i ∈ S, a i := by
    rw [tsum_eq_sum (s := S) (f := b) (fun i hi => by simp [b,hi])]
    apply Finset.sum_congr rfl
    intro i hi
    simp [b,hi]
  have hsplit : (∑' i, a i) = (∑' i, b i) + (∑' i, c i) := by
    calc
      _ = ∑' i, (b i+c i) := by
        apply tsum_congr
        intro i
        by_cases hi : i ∈ S <;> simp [b,c,hi]
      _ = _ := (signed_sum_summable b hb).tsum_add (signed_sum_summable c hc)
  rw [hsplit,he,add_sub_cancel_left]
  have hh := signed_sum_abs_bound c hc
  apply hh.trans_eq
  apply tsum_congr
  intro i
  by_cases hi : i ∈ S <;> simp [c,hi]

theorem finite_sum_tendsto {I X : Type*} (L : Filter X)
    (a : X → I → ℝ) (b : I → ℝ) (S : Finset I)
    (h : ∀ i ∈ S, Tendsto (fun x => a x i) L (𝓝 (b i))) :
    Tendsto (fun x => ∑ i ∈ S, a x i) L (𝓝 (∑ i ∈ S, b i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (tendsto_const_nhds : Tendsto (fun _ : X => (0 : ℝ)) L (𝓝 0))
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i S)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

-- Uniform truncation in the parameter is sufficient for continuity.
-- Works for arbitrary filters rather than only sequences.
theorem uniform_retention_tsum_tendsto {I X : Type*} [DecidableEq I]
    (L : Filter X) (a : X → I → ℝ) (b : I → ℝ)
    (ha : ∀ x, Summable (fun i => |a x i|))
    (hb : Summable (fun i => |b i|))
    (h : ∀ i, Tendsto (fun x => a x i) L (𝓝 (b i)))
    (ht : ∀ ε : ℝ, 0 < ε → ∃ S : Finset I,
      (∀ x, (∑' i, if i ∈ S then 0 else |a x i|) < ε) ∧
      (∑' i, if i ∈ S then 0 else |b i|) < ε) :
    Tendsto (fun x => ∑' i, a x i) L (𝓝 (∑' i, b i)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hδ : 0 < ε/3 := by linarith
  obtain ⟨S,hS,hSb⟩ := ht (ε/3) hδ
  have hfin := finite_sum_tendsto L a b S (fun i _ => h i)
  filter_upwards [Metric.tendsto_nhds.mp hfin (ε/3) hδ] with x hx
  rw [Real.dist_eq] at hx ⊢
  have h1 := (retained_sum_approx (a x) (ha x) S).trans_lt (hS x)
  have h2 := (retained_sum_approx b hb S).trans_lt hSb
  have h3 : |(∑ i ∈ S, b i)-(∑' i, b i)| < ε/3 := by
    rw [abs_sub_comm]
    exact h2
  calc
    _ = |((∑' i, a x i)-(∑ i ∈ S, a x i)) +
      (((∑ i ∈ S, a x i)-(∑ i ∈ S, b i)) +
       ((∑ i ∈ S, b i)-(∑' i, b i)))| := by congr 1 <;> ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ |(∑' i, a x i)-(∑ i ∈ S, a x i)| +
        (|(∑ i ∈ S, a x i)-(∑ i ∈ S, b i)| +
          |(∑ i ∈ S, b i)-(∑' i, b i)|) :=
      add_le_add_left (abs_add_le _ _) _
    _ < ε := by linarith only [h1,hx,h3]

theorem retained_pairs_mem {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (K : ι → ℕ) (z : ι × ℕ) :
    z ∈ S.biUnion (fun i => (Finset.range (K i)).image (fun n => (i,n))) ↔
      z.1 ∈ S ∧ z.2 < K z.1 := by
  constructor
  · intro h
    obtain ⟨i,hi,hn⟩ := Finset.mem_biUnion.mp h
    obtain ⟨n,hn,he⟩ := Finset.mem_image.mp hn
    have h1 : i = z.1 := congrArg Prod.fst he
    have h2 : n = z.2 := congrArg Prod.snd he
    subst i
    subst n
    exact ⟨hi,Finset.mem_range.mp hn⟩
  · rintro ⟨hi,hn⟩
    exact Finset.mem_biUnion.mpr ⟨z.1,hi,Finset.mem_image.mpr
      ⟨z.2,Finset.mem_range.mpr hn,Prod.ext rfl rfl⟩⟩

variable {ι α ο : Type*} [DecidableEq ι] (A : DensityBand ι α)

noncomputable def fullResponse (f : ο → ι → ℝ → ℝ) (v : α) (y : ο) : ℝ :=
  ∑' z : ι × ℕ, response A v z.1 z.2 (f y z.1)

theorem full_response_bound (f d dd : ο → ι → ℝ → ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ y i, Measurable (f y i))
    (hd : ∀ y i x, HasDerivAt (f y i) (d y i x) x)
    (hdd : ∀ y i x, HasDerivAt (d y i) (dd y i x) x)
    (hc : ∀ y i x, |dd y i x| ≤ C) (v : α) (y : ο) :
    |fullResponse A f v y| ≤ (C/8)*(∑' i, budget A i) := by
  obtain ⟨hs,hb⟩ := response_global A v (f y) (d y) (dd y) C hC (hf y) (hd y) (hdd y) (hc y)
  exact (signed_sum_abs_bound _ hs).trans hb

set_option maxHeartbeats 1600000 in
theorem full_response_tendsto {X : Type*} (L : Filter X)
    (f d dd : ο → ι → ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ y i, Measurable (f y i))
    (hd : ∀ y i x, HasDerivAt (f y i) (d y i x) x)
    (hdd : ∀ y i x, HasDerivAt (d y i) (dd y i x) x)
    (hc : ∀ y i x, |dd y i x| ≤ C)
    (v : X → α) (y : X → ο) (v0 : α) (y0 : ο)
    (hcell : ∀ (z : ι × ℕ), Tendsto
      (fun x => response A (v x) z.1 z.2 (f (y x) z.1)) L
      (𝓝 (response A v0 z.1 z.2 (f y0 z.1)))) :
    Tendsto (fun x => fullResponse A f (v x) (y x)) L
      (𝓝 (fullResponse A f v0 y0)) := by
  let a : X → (ι × ℕ) → ℝ := fun x z => response A (v x) z.1 z.2 (f (y x) z.1)
  let b : (ι × ℕ) → ℝ := fun z => response A v0 z.1 z.2 (f y0 z.1)
  change Tendsto (fun x => ∑' z, a x z) L (𝓝 (∑' z, b z))
  refine uniform_retention_tsum_tendsto (I := ι × ℕ) L a b ?_ ?_ hcell ?_
  · intro x
    exact (response_global A (v x) (f (y x)) (d (y x)) (dd (y x)) C hC
      (hf (y x)) (hd (y x)) (hdd (y x)) (hc (y x))).1
  · exact (response_global A v0 (f y0) (d y0) (dd y0) C hC
      (hf y0) (hd y0) (hdd y0) (hc y0)).1
  · intro ε hε
    obtain ⟨I,K,hIK⟩ := response_uniform_finite A f d dd C hC hf hd hdd hc ε hε
    let S := I.biUnion (fun i => (Finset.range (K i)).image (fun n => (i,n)))
    refine ⟨S,?_,?_⟩
    · intro x
      simpa only [a,S,retained_pairs_mem] using (hIK (v x) (y x)).2
    · simpa only [b,S,retained_pairs_mem] using (hIK v0 y0).2

theorem full_response_continuous [TopologicalSpace α] [TopologicalSpace ο]
    (f d dd : ο → ι → ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ y i, Measurable (f y i))
    (hd : ∀ y i x, HasDerivAt (f y i) (d y i x) x)
    (hdd : ∀ y i x, HasDerivAt (d y i) (dd y i x) x)
    (hc : ∀ y i x, |dd y i x| ≤ C)
    (hcell : ∀ z : ι × ℕ, Continuous (fun q : α × ο =>
      response A q.1 z.1 z.2 (f q.2 z.1))) :
    Continuous (fun q : α × ο => fullResponse A f q.1 q.2) := by
  rw [continuous_iff_continuousAt]
  intro q
  exact full_response_tendsto A (𝓝 q) f d dd C hC hf hd hdd hc
    Prod.fst Prod.snd q.1 q.2 (fun z => (hcell z).continuousAt.tendsto)


end Wariorge.ResponseContinuityAssembly

namespace Wariorge.JointResponseContinuity
open Filter Wariorge.CellMeasure Wariorge.CellResponse Wariorge.Quantile
  Wariorge.QuantilePopulation Wariorge.ContinuityThermalOutput
  Wariorge.UniformGlobalResponse Wariorge.ResponseContinuityAssembly
open scoped Interval BigOperators Topology

theorem boundary_tendsto_filter {X : Type*} (L : Filter X) (P : X → HalfLineDensity) (Q : HalfLineDensity)
    (h : ∀ u : ℝ, 0 ≤ u → Tendsto (fun k => cumulative (P k).p u) L (𝓝 (cumulative Q.p u)))
    (n : ℕ) : Tendsto (fun k => boundary (P k) n) L (𝓝 (boundary Q n)) := by
  classical
  by_cases hn : n = 0
  · subst n
    simpa only [boundary_zero] using (tendsto_const_nhds : Tendsto (fun _ : X => (0 : ℝ)) L (𝓝 0))
  let b := boundary Q n
  have hb : 0 < b := by
    have hh := boundary_strictMono Q (show 0 < n by omega)
    rw [boundary_zero] at hh
    exact hh
  have hbn : cumulative Q.p b = (n : ℝ) := (boundary_spec Q n).2
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let l := max 0 (b-ε/2)
  let r := b+ε/2
  have hl : 0 ≤ l := le_max_left _ _
  have hlb : l < b := max_lt hb (by linarith)
  have hbr : b < r := by dsimp [r]; linarith
  have hr : 0 ≤ r := hb.le.trans hbr.le
  have hlow := cumulative_strictMonoOn Q (show l ∈ Ici (0 : ℝ) from hl)
    (show b ∈ Ici (0 : ℝ) from hb.le) hlb
  have hhigh := cumulative_strictMonoOn Q (show b ∈ Ici (0 : ℝ) from hb.le)
    (show r ∈ Ici (0 : ℝ) from hr) hbr
  rw [hbn] at hlow hhigh
  have hevL := Metric.tendsto_nhds.mp (h l hl) ((n : ℝ)-cumulative Q.p l) (sub_pos.mpr hlow)
  have hevR := Metric.tendsto_nhds.mp (h r hr) (cumulative Q.p r-(n : ℝ)) (sub_pos.mpr hhigh)
  filter_upwards [hevL,hevR] with k hkL hkR
  rw [Real.dist_eq] at hkL hkR
  have hL : cumulative (P k).p l < (n : ℝ) := by linarith [(abs_lt.mp hkL).2]
  have hR : (n : ℝ) < cumulative (P k).p r := by linarith [(abs_lt.mp hkR).1]
  have hs := boundary_spec (P k) n
  have h1 : l < boundary (P k) n := by
    by_contra! hle
    have hh := (cumulative_strictMonoOn (P k)).monotoneOn
      (show boundary (P k) n ∈ Ici (0 : ℝ) from hs.1)
      (show l ∈ Ici (0 : ℝ) from hl) hle
    rw [hs.2] at hh
    exact (not_le_of_gt hL) hh
  have h2 : boundary (P k) n < r := by
    by_contra! hle
    have hh := (cumulative_strictMonoOn (P k)).monotoneOn
      (show r ∈ Ici (0 : ℝ) from hr)
      (show boundary (P k) n ∈ Ici (0 : ℝ) from hs.1) hle
    rw [hs.2] at hh
    exact (not_le_of_gt hR) hh
  have h3 : b-ε/2 ≤ l := le_max_right _ _
  change boundary (P k) n < b+ε/2 at h2
  change dist (boundary (P k) n) b < ε
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem primitive_moving_filter {X : Type*} (L : Filter X) (f : X → ℝ → ℝ) (f0 g : ℝ → ℝ)
    (u : X → ℝ) (u0 R : ℝ) (hu0 : u0 ∈ Icc (0 : ℝ) R)
    (hu : Tendsto u L (𝓝 u0))
    (humem : ∀ᶠ k in L, u k ∈ Icc (0 : ℝ) R)
    (hf : ∀ k, IntegrableOn (f k) (Icc 0 R) volume)
    (hg : IntegrableOn g (Icc 0 R) volume)
    (hdom : ∀ k, ∀ᵐ x ∂(base 0 R), |f k x| ≤ g x)
    (hfixed : Tendsto (fun k => cumulative (f k) u0) L (𝓝 (cumulative f0 u0))) :
    Tendsto (fun k => cumulative (f k) (u k)) L (𝓝 (cumulative f0 u0)) := by
  have hR : 0 ≤ R := hu0.1.trans hu0.2
  have hwithin : Tendsto u L (𝓝[Icc (0 : ℝ) R] u0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu,humem⟩
  have hc := (cumulative_continuous_on g R hR hg u0 hu0).tendsto.comp hwithin
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hhalf : 0 < ε/2 := by linarith
  have ha := Metric.tendsto_nhds.mp hc (ε/2) hhalf
  have hb := Metric.tendsto_nhds.mp hfixed (ε/2) hhalf
  filter_upwards [humem,ha,hb] with k hk ha hb
  rw [Real.dist_eq] at ha hb ⊢
  change |cumulative g (u k)-cumulative g u0| < ε/2 at ha
  have hh := primitive_envelope (f k) g R u0 (u k) hu0 hk (hf k) hg (hdom k)
  calc
    _ = |(cumulative (f k) (u k)-cumulative (f k) u0) +
      (cumulative (f k) u0-cumulative f0 u0)| := by congr 1 <;> ring
    _ ≤ _ := abs_add_le _ _
    _ < ε := by linarith only [hh,ha,hb]

def LocalTestConvergenceFilter {X : Type*} (L : Filter X) (P : X → HalfLineDensity) (Q : HalfLineDensity) : Prop :=
  ∀ (f : ℝ → ℝ), Continuous f → ∀ u : ℝ, 0 ≤ u →
    Tendsto (fun k => cumulative (fun x => (P k).p x*f x) u) L
      (𝓝 (cumulative (fun x => Q.p x*f x) u))

theorem local_tests_cumulative_filter {X : Type*} (L : Filter X) (P : X → HalfLineDensity) (Q : HalfLineDensity)
    (h : LocalTestConvergenceFilter L P Q) (u : ℝ) (hu : 0 ≤ u) :
    Tendsto (fun k => cumulative (P k).p u) L (𝓝 (cumulative Q.p u)) := by
  simpa only [mul_one] using h (fun _ => (1 : ℝ)) continuous_const u hu

theorem moving_test_primitive_filter {X : Type*} (L : Filter X) (P : X → HalfLineDensity) (Q : HalfLineDensity)
    (q : ℝ → ℝ)
    (hq : ∀ R : ℝ, 0 ≤ R → IntegrableOn q (Icc 0 R) volume)
    (hdom : ∀ k R, 0 ≤ R → ∀ᵐ x ∂(base 0 R), 0 ≤ (P k).p x ∧ (P k).p x ≤ q x)
    (h : LocalTestConvergenceFilter L P Q) (f : ℝ → ℝ) (hf : Continuous f)
    (n : ℕ) :
    Tendsto (fun k => cumulative (fun x => (P k).p x*f x) (boundary (P k) n)) L
      (𝓝 (cumulative (fun x => Q.p x*f x) (boundary Q n))) := by
  let u : X → ℝ := fun k => boundary (P k) n
  let u0 := boundary Q n
  let R := u0+1
  have hu0 : 0 ≤ u0 := (boundary_spec Q n).1
  have hR : 0 ≤ R := by dsimp [R]; linarith
  have hu := boundary_tendsto_filter L P Q (local_tests_cumulative_filter L P Q h) n
  have hm : ∀ᶠ k in L, u k ∈ Icc (0 : ℝ) R := by
    have he := Metric.tendsto_nhds.mp hu 1 (by norm_num)
    filter_upwards [he] with k hk
    rw [Real.dist_eq] at hk
    refine ⟨(boundary_spec (P k) n).1,?_⟩
    change boundary (P k) n ≤ boundary Q n+1
    linarith [(abs_lt.mp hk).2]
  apply primitive_moving_filter L (fun k x => (P k).p x*f x) (fun x => Q.p x*f x)
    (fun x => q x*|f x|) u u0 R
    ⟨hu0,by dsimp [R]; linarith⟩ hu hm
    (fun k => local_mul_continuous (P k).p f R ((P k).local_integrable R hR) hf)
    (local_mul_continuous q (fun x => |f x|) R (hq R hR) hf.abs) _ (h f hf u0 hu0)
  intro k
  filter_upwards [hdom k R hR] with x hx
  rw [abs_mul,abs_of_nonneg hx.1]
  exact mul_le_mul_of_nonneg_right hx.2 (abs_nonneg _)

theorem moving_cell_test_filter {X : Type*} (L : Filter X) (P : X → HalfLineDensity) (Q : HalfLineDensity)
    (q : ℝ → ℝ)
    (hq : ∀ R : ℝ, 0 ≤ R → IntegrableOn q (Icc 0 R) volume)
    (hdom : ∀ k R, 0 ≤ R → ∀ᵐ x ∂(base 0 R), 0 ≤ (P k).p x ∧ (P k).p x ≤ q x)
    (h : LocalTestConvergenceFilter L P Q) (f : ℝ → ℝ) (hf : Continuous f) (n : ℕ) :
    Tendsto (fun k => ∫ x in Icc (boundary (P k) n) (boundary (P k) (n+1)), (P k).p x*f x ∂volume)
      L (𝓝 (∫ x in Icc (boundary Q n) (boundary Q (n+1)), Q.p x*f x ∂volume)) := by
  have he (D : HalfLineDensity) :
      (∫ x in Icc (boundary D n) (boundary D (n+1)), D.p x*f x ∂volume) =
      cumulative (fun x => D.p x*f x) (boundary D (n+1)) -
      cumulative (fun x => D.p x*f x) (boundary D n) := by
    symm
    exact primitive_difference (fun x => D.p x*f x) (boundary D (n+1))
      (boundary D n) (boundary D (n+1)) (boundary_spec D n).1
      (boundary_strictMono D (Nat.lt_succ_self n)).le le_rfl
      (local_mul_continuous D.p f _ (D.local_integrable _ (boundary_spec D (n+1)).1) hf)
  simpa only [he] using
    (moving_test_primitive_filter L P Q q hq hdom h f hf (n+1)).sub
      (moving_test_primitive_filter L P Q q hq hdom h f hf n)

theorem barycenter_tendsto_filter {X : Type*} (L : Filter X) (P : X → HalfLineDensity) (Q : HalfLineDensity)
    (hp : ∀ k, ReciprocalLocal (P k)) (hQ : ReciprocalLocal Q) (q : ℝ → ℝ)
    (hq : ∀ R : ℝ, 0 ≤ R → IntegrableOn q (Icc 0 R) volume)
    (hdom : ∀ k R, 0 ≤ R → ∀ᵐ x ∂(base 0 R), 0 ≤ (P k).p x ∧ (P k).p x ≤ q x)
    (h : LocalTestConvergenceFilter L P Q) (n : ℕ) :
    Tendsto (fun k => barycenter (P k) (hp k) n) L (𝓝 (barycenter Q hQ n)) := by
  simpa only [barycenter_eq_integral] using moving_cell_test_filter L P Q q hq hdom h (fun x => x) continuous_id n

theorem signed_cell_tendsto_filter {X : Type*} (L : Filter X) (P : X → HalfLineDensity) (Q : HalfLineDensity)
    (hp : ∀ k, ReciprocalLocal (P k)) (hQ : ReciprocalLocal Q) (q : ℝ → ℝ)
    (hq : ∀ R : ℝ, 0 ≤ R → IntegrableOn q (Icc 0 R) volume)
    (hdom : ∀ k R, 0 ≤ R → ∀ᵐ x ∂(base 0 R), 0 ≤ (P k).p x ∧ (P k).p x ≤ q x)
    (h : LocalTestConvergenceFilter L P Q) (f : ℝ → ℝ) (hf : Continuous f) (n : ℕ) :
    Tendsto (fun k => signedIntegral (cellSigned (quantileCell (P k) (hp k) n)) f)
      L (𝓝 (signedIntegral (cellSigned (quantileCell Q hQ n)) f)) := by
  have ht := barycenter_tendsto_filter L P Q hp hQ q hq hdom h n
  have h1 := (hf.continuousAt : ContinuousAt f (barycenter Q hQ n)).tendsto.comp ht
  have h2 := moving_cell_test_filter L P Q q hq hdom h f hf n
  have he (D : HalfLineDensity) (hD : ReciprocalLocal D) :
      signedIntegral (cellSigned (quantileCell D hD n)) f =
      f (barycenter D hD n) -
      ∫ x in Icc (boundary D n) (boundary D (n+1)), D.p x*f x ∂volume := by
    rw [signed_integral_eq_defect,cellDefect,density_integral]
    rfl
  simpa only [he] using h1.sub h2

-- Compactness converts ordinary joint continuity into uniform control
-- of the kernel perturbation over the relevant bounded cell.
theorem kernel_uniform_near {Y : Type*} [TopologicalSpace Y]
    (f : Y → ℝ → ℝ) (hf : Continuous (fun z : Y × ℝ => f z.1 z.2))
    (y : Y) (R ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ y' in 𝓝 y, ∀ x ∈ Icc (0 : ℝ) R, |f y' x-f y x| < ε := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro x hx
  have hc : Continuous (fun z : Y × ℝ => |f z.1 z.2-f y z.2|) :=
    (hf.sub (hf.comp (continuous_const.prodMk continuous_snd))).abs
  have he := Metric.tendsto_nhds.mp (hc.continuousAt (x := (y,x))).tendsto ε hε
  filter_upwards [he] with z hz
  simpa only [Real.dist_eq,sub_self,abs_zero,sub_zero,abs_abs] using hz

theorem cell_test_integrable (c : DensityCell) (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable f c.measure := by
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image (f := fun x => ‖f x‖)
    (hf.norm.continuousOn : ContinuousOn (fun x => ‖f x‖) (Icc c.l c.r))
  apply (integrable_const M : Integrable (fun _ : ℝ => M) c.measure).mono'
    hf.measurable.aestronglyMeasurable
  filter_upwards [density_measure_support c] with x hx
  exact hM ⟨x,hx,rfl⟩

theorem cell_kernel_perturbation (c : DensityCell) (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) (R δ : ℝ)
    (hl : 0 ≤ c.l) (hr : c.r ≤ R)
    (h : ∀ x ∈ Icc (0 : ℝ) R, |f x-g x| ≤ δ) :
    |signedIntegral (cellSigned c) f-signedIntegral (cellSigned c) g| ≤ 2*δ := by
  have hsub : Icc c.l c.r ⊆ Icc (0 : ℝ) R := fun x hx =>
    ⟨hl.trans hx.1,hx.2.trans hr⟩
  have hm := h (mean c.measure) (hsub (barycenter_in_cell c))
  have hi : |(∫ x, f x ∂c.measure)-(∫ x, g x ∂c.measure)| ≤ δ := by
    rw [← integral_sub (cell_test_integrable c f hf) (cell_test_integrable c g hg)]
    have hh := norm_integral_le_of_norm_le (f := fun x => f x-g x)
      (integrable_const δ : Integrable (fun _ : ℝ => δ) c.measure) (by
        filter_upwards [density_measure_support c] with x hx
        simpa only [Real.norm_eq_abs] using h x (hsub hx))
    rw [prob_integral_const,Real.norm_eq_abs] at hh
    exact hh
  rw [signed_integral_eq_defect,signed_integral_eq_defect,cellDefect,cellDefect]
  calc
    _ = |(f (mean c.measure)-g (mean c.measure))-
      ((∫ x, f x ∂c.measure)-(∫ x, g x ∂c.measure))| := by congr 1 <;> ring
    _ ≤ |f (mean c.measure)-g (mean c.measure)| +
        |(∫ x, f x ∂c.measure)-(∫ x, g x ∂c.measure)| := by
      simpa only [sub_eq_add_neg,abs_neg] using
        (abs_add_le (f (mean c.measure)-g (mean c.measure))
          (-((∫ x, f x ∂c.measure)-(∫ x, g x ∂c.measure))))
    _ ≤ 2*δ := by linarith only [hm,hi]

theorem kernel_slice_continuous {Y : Type*} [TopologicalSpace Y]
    (f : Y → ℝ → ℝ) (hf : Continuous (fun z : Y × ℝ => f z.1 z.2)) (y : Y) :
    Continuous (f y) :=
  hf.comp (continuous_const.prodMk continuous_id)

theorem joint_signed_cell_tendsto {X Y : Type*} [TopologicalSpace Y] (L : Filter X)
    (P : X → HalfLineDensity) (Q : HalfLineDensity)
    (hp : ∀ k, ReciprocalLocal (P k)) (hQ : ReciprocalLocal Q) (q : ℝ → ℝ)
    (hq : ∀ R : ℝ, 0 ≤ R → IntegrableOn q (Icc 0 R) volume)
    (hdom : ∀ k R, 0 ≤ R → ∀ᵐ x ∂(base 0 R), 0 ≤ (P k).p x ∧ (P k).p x ≤ q x)
    (h : LocalTestConvergenceFilter L P Q) (f : Y → ℝ → ℝ)
    (hf : Continuous (fun z : Y × ℝ => f z.1 z.2))
    (y : X → Y) (y0 : Y) (hy : Tendsto y L (𝓝 y0)) (n : ℕ) :
    Tendsto (fun k => signedIntegral (cellSigned (quantileCell (P k) (hp k) n)) (f (y k)))
      L (𝓝 (signedIntegral (cellSigned (quantileCell Q hQ n)) (f y0))) := by
  let R := boundary Q (n+1)+1
  have ht := boundary_tendsto_filter L P Q (local_tests_cumulative_filter L P Q h) (n+1)
  have hr : ∀ᶠ k in L, boundary (P k) (n+1) ≤ R := by
    filter_upwards [Metric.tendsto_nhds.mp ht 1 (by norm_num)] with k hk
    rw [Real.dist_eq] at hk
    change boundary (P k) (n+1) ≤ boundary Q (n+1)+1
    linarith [(abs_lt.mp hk).2]
  have hfixed := signed_cell_tendsto_filter L P Q hp hQ q hq hdom h
    (f y0) (kernel_slice_continuous f hf y0) n
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hnear := hy.eventually (kernel_uniform_near f hf y0 R (ε/4) (by linarith))
  have hfix := Metric.tendsto_nhds.mp hfixed (ε/2) (by linarith)
  filter_upwards [hr,hnear,hfix] with k hk hkn hfk
  let c := quantileCell (P k) (hp k) n
  let c0 := quantileCell Q hQ n
  have hd := cell_kernel_perturbation c (f (y k)) (f y0)
    (kernel_slice_continuous f hf (y k)) (kernel_slice_continuous f hf y0)
    R (ε/4) (boundary_spec (P k) n).1 hk (fun x hx => (hkn x hx).le)
  change dist (signedIntegral (cellSigned c) (f (y k)))
    (signedIntegral (cellSigned c0) (f y0)) < ε
  rw [Real.dist_eq]
  rw [Real.dist_eq] at hfk
  change |signedIntegral (cellSigned c) (f y0) -
    signedIntegral (cellSigned c0) (f y0)| < ε/2 at hfk
  calc
    _ ≤ |signedIntegral (cellSigned c) (f (y k))-signedIntegral (cellSigned c) (f y0)| +
      |signedIntegral (cellSigned c) (f y0)-signedIntegral (cellSigned c0) (f y0)| :=
      abs_sub_le _ _ _
    _ < ε := by linarith only [hd,hfk]

-- Fixed output dependence needs no topology or convergence assumption
-- on the set of provisional densities.
theorem cell_output_continuous {Y : Type*} [TopologicalSpace Y]
    (c : DensityCell) (hl : 0 ≤ c.l) (f : Y → ℝ → ℝ)
    (hf : Continuous (fun z : Y × ℝ => f z.1 z.2)) :
    Continuous (fun y => signedIntegral (cellSigned c) (f y)) := by
  rw [continuous_iff_continuousAt]
  intro y
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [kernel_uniform_near f hf y c.r (ε/3) (by linarith)] with y' hy'
  rw [Real.dist_eq]
  have hh := cell_kernel_perturbation c (f y') (f y)
    (kernel_slice_continuous f hf y') (kernel_slice_continuous f hf y)
    c.r (ε/3) hl le_rfl (fun x hx => (hy' x hx).le)
  linarith only [hh,hε]

variable {ι α : Type*} (A : DensityBand ι α)

theorem band_local_dom (v : α) (i : ι) (R : ℝ) :
    ∀ᵐ x ∂(base 0 R), 0 ≤ (A.p v i).p x ∧ (A.p v i).p x ≤ A.q i x :=
  ae_mono (Measure.restrict_mono (fun _ hx => hx.1) le_rfl) (A.upper_envelope v i)

theorem output_response_continuous {Y : Type*} [TopologicalSpace Y]
    (v : α) (i : ι) (n : ℕ) (f : Y → ℝ → ℝ)
    (hf : Continuous (fun z : Y × ℝ => f z.1 z.2)) :
    Continuous (fun y => response A v i n (f y)) :=
  cell_output_continuous (quantileCell (A.p v i) (A.local_rec v i) n)
    (boundary_spec (A.p v i) n).1 f hf

theorem output_response_aestronglyMeasurable (v : α) (i : ι) (n : ℕ)
    (f : ℝ → ℝ → ℝ) (hf : Continuous (fun z : ℝ × ℝ => f z.1 z.2))
    (μ : Measure ℝ) :
    AEStronglyMeasurable (fun y => response A v i n (f y)) μ :=
  (output_response_continuous A v i n f hf).measurable.aestronglyMeasurable

-- The topology need only make the actual bounded-interval tests continuous.
def BandTestsContinuous [TopologicalSpace α] : Prop :=
  ∀ (i : ι) (f : ℝ → ℝ), Continuous f → ∀ u : ℝ, 0 ≤ u →
    Continuous (fun v => cumulative (fun x => (A.p v i).p x*f x) u)

theorem band_joint_cell_continuous {Y : Type*} [TopologicalSpace α] [TopologicalSpace Y]
    (h : BandTestsContinuous A) (i : ι) (n : ℕ) (f : Y → ℝ → ℝ)
    (hf : Continuous (fun z : Y × ℝ => f z.1 z.2)) :
    Continuous (fun z : α × Y => response A z.1 i n (f z.2)) := by
  rw [continuous_iff_continuousAt]
  intro z
  apply joint_signed_cell_tendsto (𝓝 z) (fun w : α × Y => A.p w.1 i)
    (A.p z.1 i) (fun w => A.local_rec w.1 i) (A.local_rec z.1 i) (A.q i)
    (A.upper_local i) (fun w R _ => band_local_dom A w.1 i R) _ f hf
    Prod.snd z.2 continuous_snd.continuousAt.tendsto n
  intro g hg u hu
  exact ((h i g hg u hu).comp continuous_fst).continuousAt.tendsto

theorem band_joint_full_response {Y : Type*} [DecidableEq ι]
    [TopologicalSpace α] [TopologicalSpace Y] (h : BandTestsContinuous A)
    (f d dd : Y → ι → ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ i, Continuous (fun z : Y × ℝ => f z.1 i z.2))
    (hd : ∀ y i x, HasDerivAt (f y i) (d y i x) x)
    (hdd : ∀ y i x, HasDerivAt (d y i) (dd y i x) x)
    (hc : ∀ y i x, |dd y i x| ≤ C) :
    Continuous (fun z : α × Y => fullResponse A f z.1 z.2) := by
  apply full_response_continuous A f d dd C hC
    (fun y i => (kernel_slice_continuous (fun y x => f y i x) (hf i) y).measurable)
    hd hdd hc
  intro z
  exact band_joint_cell_continuous A h z.1 z.2 (fun y x => f y z.1 x) (hf z.1)

theorem output_thermal_continuous_kernel {ο : Type*} (v : α)
    (f d dd : ο → ℝ → ι → ℝ → ℝ) (W : ο → ℝ → ℝ)
    (J : ο → ℝ) (β C : ℝ) (hC : 0 ≤ C)
    (hbudget : (C/8)*(∑' i, budget A i) ≤ 1)
    (hW : ∀ j, IntegrableOn (fun y => W j y*Real.exp (-β*(|J j|+y^2))) (Ici 0) volume)
    (hW0 : ∀ j, ∀ᵐ y ∂((volume : Measure ℝ).restrict (Ici 0)), 0 ≤ W j y)
    (hthermal : Summable (fun j => ∫ y in Ici (0 : ℝ), W j y*Real.exp (-β*(|J j|+y^2)) ∂volume))
    (hf : ∀ j i, Continuous (fun z : ℝ × ℝ => f j z.1 i z.2))
    (hd : ∀ j y i x, HasDerivAt (f j y i) (d j y i x) x)
    (hdd : ∀ j y i x, HasDerivAt (d j y i) (dd j y i x) x)
    (hc : ∀ j y i x, |dd j y i x| ≤ C) :
    Summable (fun z : ο × (ι × ℕ) => ∫ y in Ici (0 : ℝ),
      (W z.1 y*Real.exp (-β*(|J z.1|+y^2)))*
        |response A v z.2.1 z.2.2 (f z.1 y z.2.1)| ∂volume) ∧
      (∑' z : ο × (ι × ℕ), ∫ y in Ici (0 : ℝ),
        (W z.1 y*Real.exp (-β*(|J z.1|+y^2)))*
          |response A v z.2.1 z.2.2 (f z.1 y z.2.1)| ∂volume) ≤
      ∑' j, ∫ y in Ici (0 : ℝ), W j y*Real.exp (-β*(|J j|+y^2)) ∂volume := by
  apply output_thermal_global A v f d dd W J β C hC hbudget hW hW0 hthermal
  · intro j z
    exact output_response_aestronglyMeasurable A v z.1 z.2
      (fun y x => f j y z.1 x) (hf j z.1) _
  · intro j
    filter_upwards [] with y
    exact ⟨fun i => (kernel_slice_continuous (fun y x => f j y i x) (hf j i) y).measurable,
      hd j y,hdd j y,hc j y⟩


end Wariorge.JointResponseContinuity

namespace Wariorge.WeakStarFixedPoint
noncomputable section
open Filter Wariorge.CellResponse Wariorge.Quantile
  Wariorge.QuantilePopulation Wariorge.ContinuityThermalOutput
  Wariorge.InfiniteCellAssembly Wariorge.UniformGlobalResponse
  Wariorge.ResponseContinuityAssembly Wariorge.JointResponseContinuity
open scoped Interval BigOperators Topology ENNReal

noncomputable def μh : Measure ℝ := (volume : Measure ℝ).restrict (Ici 0)
abbrev Predual := Lp ℝ 1 μh
abbrev WD := WeakDual ℝ Predual

def unitSet : Set WD :=
  WeakDual.toNormedDual ⁻¹' Metric.closedBall (0 : NormedSpace.Dual ℝ Predual) 1

theorem unit_mem (v : WD) :
    v ∈ unitSet ↔ ‖WeakDual.toNormedDual v‖ ≤ 1 := by
  simp [unitSet, Metric.mem_closedBall, dist_zero_right]

theorem unit_compact : IsCompact unitSet :=
  WeakDual.isCompact_closedBall ℝ (0 : NormedSpace.Dual ℝ Predual) 1

theorem unit_convex : Convex ℝ unitSet := by
  intro x hx y hy a b ha hb hab
  apply (unit_mem _).2
  have hx' := (unit_mem x).1 hx
  have hy' := (unit_mem y).1 hy
  rw [map_add,map_smul,map_smul]
  calc
    _ ≤ ‖a • WeakDual.toNormedDual x‖ + ‖b • WeakDual.toNormedDual y‖ := norm_add_le _ _
    _ ≤ a*‖WeakDual.toNormedDual x‖ + b*‖WeakDual.toNormedDual y‖ := by
      have h1 : ‖a • WeakDual.toNormedDual x‖ ≤ ‖a‖ * ‖WeakDual.toNormedDual x‖ :=
        norm_smul_le a (WeakDual.toNormedDual x)
      have h2 : ‖b • WeakDual.toNormedDual y‖ ≤ ‖b‖ * ‖WeakDual.toNormedDual y‖ :=
        norm_smul_le b (WeakDual.toNormedDual y)
      rw [Real.norm_eq_abs,abs_of_nonneg ha] at h1
      rw [Real.norm_eq_abs,abs_of_nonneg hb] at h2
      exact add_le_add h1 h2
    _ ≤ a*1+b*1 := add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
    _ = 1 := by linarith

def domainSet (ι : Type*) : Set (ι → WD) := {v | ∀ i, v i ∈ unitSet}
abbrev Domain (ι : Type*) := ↥(domainSet ι)

theorem domain_compact (ι : Type*) : IsCompact (domainSet ι) :=
  isCompact_pi_infinite (fun _ : ι => unit_compact)

theorem domain_convex (ι : Type*) : Convex ℝ (domainSet ι) := by
  intro x hx y hy a b ha hb hab i
  exact unit_convex (hx i) (hy i) ha hb hab

theorem domain_nonempty (ι : Type*) : (domainSet ι).Nonempty := by
  refine ⟨0,?_⟩
  intro i
  simp [unitSet]

theorem row_eval_continuous {ι : Type*} (i : ι) (g : Predual) :
    Continuous (fun v : Domain ι => v.val i g) :=
  (WeakDual.eval_continuous g).comp ((continuous_apply i).comp continuous_subtype_val)

-- Standard real L1 dual representation on the sigma-finite half-line.
-- The theorem parameter requires measurable representatives with the
-- precise pairing, not merely a bijection of underlying sets.
def L1Representation : Prop :=
  ∀ v : ↥unitSet, ∃ r : ℝ → ℝ, Measurable r ∧
    (∀ᵐ x ∂μh, |r x| ≤ 1) ∧ ∀ g : Predual, v.val g = ∫ x, r x*g x ∂μh

noncomputable def decode (h : L1Representation) (v : ↥unitSet) : ℝ → ℝ :=
  Classical.choose (h v)

theorem decode_spec (h : L1Representation) (v : ↥unitSet) :
    Measurable (decode h v) ∧ (∀ᵐ x ∂μh, |decode h v x| ≤ 1) ∧
      ∀ g : Predual, v.val g = ∫ x, decode h v x*g x ∂μh :=
  Classical.choose_spec (h v)

theorem bounded_mul_integrable (μ : Measure ℝ) (r g : ℝ → ℝ)
    (hr : AEStronglyMeasurable r μ) (hb : ∀ᵐ x ∂μ, |r x| ≤ 1)
    (hg : Integrable g μ) : Integrable (fun x => r x*g x) μ := by
  apply hg.norm.mono' (hr.mul hg.aestronglyMeasurable)
  filter_upwards [hb] with x hx
  change ‖r x*g x‖ ≤ ‖g x‖
  rw [Real.norm_eq_abs,abs_mul,Real.norm_eq_abs]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hx (abs_nonneg (g x))

theorem pairing_bound (r : ℝ → ℝ) (hr : Measurable r)
    (hb : ∀ᵐ x ∂μh, |r x| ≤ 1) (g : Predual) :
    ‖∫ x, r x*g x ∂μh‖ ≤ ‖g‖ := by
  rw [L1.norm_eq_integral_norm]
  apply norm_integral_le_of_norm_le (f := fun x => r x*g x)
    (memLp_one_iff_integrable.mp (Lp.memLp g)).norm
  filter_upwards [hb] with x hx
  rw [Real.norm_eq_abs,abs_mul,Real.norm_eq_abs]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hx (abs_nonneg (g x))

noncomputable def pairingLinear (r : ℝ → ℝ) (hr : Measurable r)
    (hb : ∀ᵐ x ∂μh, |r x| ≤ 1) : Predual →ₗ[ℝ] ℝ where
  toFun g := ∫ x, r x*g x ∂μh
  map_add' g k := by
    calc
      _ = ∫ x, (r x*g x)+(r x*k x) ∂μh := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add g k] with x hx
        change (g+k) x = g x+k x at hx
        rw [hx,mul_add]
      _ = _ := integral_add
        (bounded_mul_integrable μh r g hr.aestronglyMeasurable hb (memLp_one_iff_integrable.mp (Lp.memLp g)))
        (bounded_mul_integrable μh r k hr.aestronglyMeasurable hb (memLp_one_iff_integrable.mp (Lp.memLp k)))
  map_smul' a g := by
    change (∫ x, r x*(a • g) x ∂μh) = a*(∫ x, r x*g x ∂μh)
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul a g] with x hx
    change (a • g) x = a*g x at hx
    rw [hx]
    ring

noncomputable def encode (r : ℝ → ℝ) (hr : Measurable r)
    (hb : ∀ᵐ x ∂μh, |r x| ≤ 1) : WD :=
  NormedSpace.Dual.toWeakDual ((pairingLinear r hr hb).mkContinuous 1
    (fun g => by simpa only [one_mul] using pairing_bound r hr hb g))

theorem encode_eval (r : ℝ → ℝ) (hr : Measurable r)
    (hb : ∀ᵐ x ∂μh, |r x| ≤ 1) (g : Predual) :
    encode r hr hb g = ∫ x, r x*g x ∂μh := rfl

theorem encode_mem (r : ℝ → ℝ) (hr : Measurable r)
    (hb : ∀ᵐ x ∂μh, |r x| ≤ 1) : encode r hr hb ∈ unitSet := by
  apply (unit_mem _).2
  change ‖(pairingLinear r hr hb).mkContinuous 1
    (fun g => by simpa only [one_mul] using pairing_bound r hr hb g)‖ ≤ 1
  exact LinearMap.mkContinuous_norm_le _ (by norm_num) _

-- The actual normalized density is reconstructed from p0 and W.
structure BandInput (ι : Type*) where
  p0 : ι → ℝ → ℝ
  W : ι → ℝ → ℝ
  lower : ι → HalfLineDensity
  p0_meas : ∀ i, Measurable (p0 i)
  W_meas : ∀ i, Measurable (W i)
  p0_local : ∀ i R, 0 ≤ R → IntegrableOn (p0 i) (Icc 0 R) volume
  W_local : ∀ i R, 0 ≤ R → IntegrableOn (W i) (Icc 0 R) volume
  lower_meas : ∀ i, Measurable (lower i).p
  lower_margin : ∀ i, ∀ᵐ x ∂μh,
    0 < (lower i).p x ∧ (lower i).p x ≤ p0 i x-W i x ∧ 0 ≤ W i x
  g : ι → ℝ → ℝ
  g_integrable : ∀ i, IntegrableOn (g i) (Ici 0) volume
  g_bound : ∀ i, ∀ᵐ x ∂μh, 0 ≤ g i x ∧ ((lower i).p x)⁻¹ ≤ g i x
  g_budget : Summable (fun i => ∫ x in Ioi (0 : ℝ), g i x ∂volume)

variable {ι : Type*} (B : BandInput ι) (hrep : L1Representation)

noncomputable def normalized (v : Domain ι) (i : ι) : ℝ → ℝ :=
  decode hrep ⟨v.val i,v.property i⟩

noncomputable def provisional (v : Domain ι) (i : ι) (x : ℝ) : ℝ :=
  B.p0 i x+B.W i x*normalized hrep v i x

theorem normalized_spec (v : Domain ι) (i : ι) :
    Measurable (normalized hrep v i) ∧ (∀ᵐ x ∂μh, |normalized hrep v i x| ≤ 1) ∧
      ∀ g : Predual, v.val i g = ∫ x, normalized hrep v i x*g x ∂μh :=
  decode_spec hrep ⟨v.val i,v.property i⟩

theorem provisional_bounds (v : Domain ι) (i : ι) :
    ∀ᵐ x ∂μh, 0 < (B.lower i).p x ∧
      (B.lower i).p x ≤ provisional B hrep v i x ∧
      provisional B hrep v i x ≤ B.p0 i x+B.W i x := by
  filter_upwards [B.lower_margin i,(normalized_spec hrep v i).2.1] with x hx hr
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hr).1 hx.2.2
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hr).2 hx.2.2
  change 0 < (B.lower i).p x ∧ (B.lower i).p x ≤
    B.p0 i x+B.W i x*normalized hrep v i x ∧
    B.p0 i x+B.W i x*normalized hrep v i x ≤ B.p0 i x+B.W i x
  exact ⟨hx.1,by linarith [hx.2.1],by linarith⟩

theorem local_measure_le (R : ℝ) : base 0 R ≤ μh :=
  Measure.restrict_mono (fun _ hx => hx.1) le_rfl

theorem provisional_local (v : Domain ι) (i : ι) (R : ℝ) (hR : 0 ≤ R) :
    IntegrableOn (provisional B hrep v i) (Icc 0 R) volume := by
  change IntegrableOn (fun x => B.p0 i x+B.W i x*normalized hrep v i x) (Icc 0 R) volume
  apply (B.p0_local i R hR).add
  have hi := bounded_mul_integrable (base 0 R) (normalized hrep v i) (B.W i)
    (normalized_spec hrep v i).1.aestronglyMeasurable
    (ae_mono (local_measure_le R) (normalized_spec hrep v i).2.1) (B.W_local i R hR)
  simpa only [mul_comm] using hi

noncomputable def halfDensity (v : Domain ι) (i : ι) : HalfLineDensity where
  p := provisional B hrep v i
  local_integrable := provisional_local B hrep v i
  local_positive := fun R _ => by
    filter_upwards [ae_mono (local_measure_le R) (provisional_bounds B hrep v i)] with x hx
    exact hx.1.trans_le hx.2.1
  unbounded := by
    intro y
    obtain ⟨R,hR,hy⟩ := (B.lower i).unbounded y
    refine ⟨R,hR,hy.trans ?_⟩
    rw [cumulative_eq_closed _ R hR,cumulative_eq_closed _ R hR]
    apply integral_mono_ae ((B.lower i).local_integrable R hR) (provisional_local B hrep v i R hR)
    filter_upwards [ae_mono (local_measure_le R) (provisional_bounds B hrep v i)] with x hx
    exact hx.2.1

theorem provisional_meas (v : Domain ι) (i : ι) : Measurable (provisional B hrep v i) :=
  (B.p0_meas i).add ((B.W_meas i).mul (normalized_spec hrep v i).1)

theorem provisional_reciprocal (v : Domain ι) (i : ι) :
    ∀ᵐ x ∂μh, 0 ≤ (provisional B hrep v i x)⁻¹ ∧
      (provisional B hrep v i x)⁻¹ ≤ B.g i x := by
  filter_upwards [provisional_bounds B hrep v i,B.g_bound i] with x hx hg
  exact ⟨inv_nonneg.mpr (hx.1.trans_le hx.2.1).le,
    (by simpa only [one_div] using one_div_le_one_div_of_le hx.1 hx.2.1 : 
      (provisional B hrep v i x)⁻¹ ≤ ((B.lower i).p x)⁻¹).trans hg.2⟩

noncomputable def actualBand : DensityBand ι (Domain ι) where
  p := halfDensity B hrep
  local_rec := fun v i R _ => by
    have hi := reciprocal_envelope_integrable (halfDensity B hrep v i) (B.g i)
      (provisional_meas B hrep v i) (B.g_integrable i) (provisional_reciprocal B hrep v i)
    exact hi.mono_set (fun _ hx => hx.1)
  ref := B.lower
  g := B.g
  q := fun i x => B.p0 i x+B.W i x
  measurable_p := provisional_meas B hrep
  reciprocal_integrable := B.g_integrable
  reciprocal_nonnegative := fun i => (B.g_bound i).mono fun _ hx => hx.1
  reciprocal_envelope := provisional_reciprocal B hrep
  upper_local := fun i R hR => (B.p0_local i R hR).add (B.W_local i R hR)
  upper_envelope := fun v i => (provisional_bounds B hrep v i).mono
    fun _ hx => ⟨(hx.1.trans_le hx.2.1).le,hx.2.2⟩
  budget_summable := B.g_budget

-- Test on [0,u]: multiply by W, insert the indicator, and use a
-- genuine L1 predual element. No continuity of representatives assumed.
theorem actual_band_tests : BandTestsContinuous (actualBand B hrep) := by
  intro i f hf u hu
  let k : ℝ → ℝ := (Icc (0 : ℝ) u).indicator (fun x => B.W i x*f x)
  have hk0 : Integrable k volume :=
    (integrable_indicator_iff measurableSet_Icc).2
      (local_mul_continuous (B.W i) f u (B.W_local i u hu) hf)
  have hk : Integrable k μh := hk0.restrict
  let g : Predual := hk.toL1 k
  have he (v : Domain ι) :
      cumulative (fun x => ((actualBand B hrep).p v i).p x*f x) u =
        (∫ x in Icc 0 u, B.p0 i x*f x ∂volume)+v.val i g := by
    rw [cumulative_eq_closed _ u hu,(normalized_spec hrep v i).2.2 g]
    have hg : (∫ x, normalized hrep v i x*g x ∂μh) =
        ∫ x in Icc 0 u, normalized hrep v i x*(B.W i x*f x) ∂volume := by
      calc
        _ = ∫ x, normalized hrep v i x*k x ∂μh := by
          apply integral_congr_ae
          filter_upwards [hk.coeFn_toL1] with x hx
          change g x = k x at hx
          rw [hx]
        _ = ∫ x, (Icc (0 : ℝ) u).indicator (fun x => normalized hrep v i x*(B.W i x*f x)) x ∂μh := by
          apply integral_congr_ae
          filter_upwards [] with x
          by_cases hx : x ∈ Icc (0 : ℝ) u <;> simp [k,hx]
        _ = _ := by
          rw [integral_indicator measurableSet_Icc]
          unfold μh
          rw [Measure.restrict_restrict measurableSet_Icc,inter_eq_left.mpr (fun _ hx => hx.1)]
    rw [hg,← integral_add
      (local_mul_continuous (B.p0 i) f u (B.p0_local i u hu) hf)
      (bounded_mul_integrable (base 0 u) (normalized hrep v i) (fun x => B.W i x*f x)
        (normalized_spec hrep v i).1.aestronglyMeasurable
        (ae_mono (local_measure_le u) (normalized_spec hrep v i).2.1)
        (local_mul_continuous (B.W i) f u (B.W_local i u hu) hf))]
    apply integral_congr_ae
    filter_upwards [] with x
    change (B.p0 i x+B.W i x*normalized hrep v i x)*f x =
      B.p0 i x*f x+normalized hrep v i x*(B.W i x*f x)
    ring
  simp_rw [he]
  exact continuous_const.add (row_eval_continuous i g)

-- Compact tail estimate for integrable predual tests on the output line.
theorem integrable_compact_tail (μ : Measure ℝ) (g : ℝ → ℝ)
    (hg : Integrable g μ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, (∫ x in (Icc (-(N : ℝ)) (N : ℝ))ᶜ, ‖g x‖ ∂μ) < ε := by
  let S : ℕ → Set ℝ := fun n => (Icc (-(n : ℝ)) (n : ℝ))ᶜ
  have hmono : Antitone S := by
    intro n m hnm x hx
    change x ∉ Icc (-(m : ℝ)) (m : ℝ) at hx
    change x ∉ Icc (-(n : ℝ)) (n : ℝ)
    intro h
    apply hx
    have hnm' : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    exact ⟨by linarith [h.1],h.2.trans hnm'⟩
  have hempty : (⋂ n, S n) = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨n,hn⟩ := exists_nat_gt |x|
    have hmem := Set.mem_iInter.mp hx n
    change x ∉ Icc (-(n : ℝ)) (n : ℝ) at hmem
    apply hmem
    exact ⟨by linarith [(abs_lt.mp hn).1],by linarith [(abs_lt.mp hn).2]⟩
  have ht := hmono.tendsto_setIntegral (f := fun x => ‖g x‖) (μ := μ)
    (fun n => measurableSet_Icc.compl) hg.norm.integrableOn
  rw [hempty,setIntegral_empty] at ht
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ht ε hε)
  refine ⟨N,?_⟩
  have hh := hN N le_rfl
  rw [Real.dist_eq,sub_zero] at hh
  exact (le_abs_self _).trans_lt hh

-- Bounded jointly continuous functions can be tested against arbitrary
-- L1 functions, continuously in the parameter, without countability of
-- the parameter neighbourhood filter.
theorem continuous_bounded_pairing {X : Type*} [TopologicalSpace X]
    (μ : Measure ℝ) (r : X → ℝ → ℝ)
    (hr : Continuous (fun z : X × ℝ => r z.1 z.2))
    (hb : ∀ v y, |r v y| ≤ 1) (g : ℝ → ℝ) (hg : Integrable g μ) :
    Continuous (fun v => ∫ y, r v y*g y ∂μ) := by
  have hm (v : X) : Continuous (r v) := kernel_slice_continuous r hr v
  have hi (v : X) : Integrable (fun y => r v y*g y) μ :=
    bounded_mul_integrable μ (r v) g (hm v).measurable.aestronglyMeasurable
      (Eventually.of_forall (hb v)) hg
  rw [continuous_iff_continuousAt]
  intro v
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := integrable_compact_tail μ g hg (ε/4) (by linarith)
  let K : Set ℝ := Icc (-(N : ℝ)) (N : ℝ)
  let M := ∫ y in K, ‖g y‖ ∂μ
  have hM : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
  let δ := ε/(2*(M+1))
  have hden : 0 < 2*(M+1) := by linarith
  have hδ : 0 < δ := div_pos hε hden
  have hδM : δ*M ≤ ε/2 := by
    have he : δ*(2*(M+1)) = ε := div_mul_cancel₀ _ (ne_of_gt hden)
    nlinarith only [he,hδ.le]
  have hnear : ∀ᶠ w in 𝓝 v, ∀ y ∈ K, |r w y-r v y| < δ := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro y _
    have hc : Continuous (fun z : X × ℝ => |r z.1 z.2-r v z.2|) :=
      (hr.sub (hr.comp (continuous_const.prodMk continuous_snd))).abs
    filter_upwards [Metric.tendsto_nhds.mp (hc.continuousAt (x := (v,y))).tendsto δ hδ] with z hz
    simpa only [Real.dist_eq,sub_self,abs_zero,sub_zero,abs_abs] using hz
  filter_upwards [hnear] with w hw
  rw [Real.dist_eq,← integral_sub (hi w) (hi v)]
  let d : ℝ → ℝ := fun y => r w y*g y-r v y*g y
  have hd : Integrable d μ := (hi w).sub (hi v)
  have hsmall : |∫ y in K, d y ∂μ| ≤ δ*M := by
    have hle := norm_integral_le_of_norm_le (f := d) (hg.norm.integrableOn.const_mul δ) (by
      filter_upwards [ae_restrict_mem (show MeasurableSet K from measurableSet_Icc)] with y hy
      change ‖r w y*g y-r v y*g y‖ ≤ δ*‖g y‖
      rw [← sub_mul,Real.norm_eq_abs,abs_mul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hw y hy).le (abs_nonneg _))
    rw [integral_const_mul,Real.norm_eq_abs] at hle
    exact hle
  have hlarge : |∫ y in Kᶜ, d y ∂μ| ≤ 2*(∫ y in Kᶜ, ‖g y‖ ∂μ) := by
    have hle := norm_integral_le_of_norm_le (μ := μ.restrict Kᶜ) (f := d) (hg.norm.integrableOn.const_mul 2) (by
      filter_upwards [] with y
      change ‖r w y*g y-r v y*g y‖ ≤ 2*‖g y‖
      rw [← sub_mul,Real.norm_eq_abs,abs_mul,Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      calc
        _ ≤ |r w y|+|r v y| := by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (r w y) (-r v y)
        _ ≤ 2 := by linarith [hb w y,hb v y])
    rw [integral_const_mul,Real.norm_eq_abs] at hle
    exact hle
  change |∫ y, d y ∂μ| < ε
  rw [← integral_add_compl (show MeasurableSet K from measurableSet_Icc) hd]
  exact (abs_add_le _ _).trans_lt (by linarith only [hsmall,hlarge,hδM,hN])

variable [DecidableEq ι]

-- Actual self-map: take the normalized full response in each output row.
noncomputable def normalizedOutput (f : (ι × ℝ) → ι → ℝ → ℝ)
    (v : Domain ι) (i : ι) (y : ℝ) : ℝ :=
  fullResponse (actualBand B hrep) f v (i,y)

theorem normalized_output_continuous (f d dd : (ι × ℝ) → ι → ℝ → ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ j i, Continuous (fun z : ℝ × ℝ => f (j,z.1) i z.2))
    (hd : ∀ y i x, HasDerivAt (f y i) (d y i x) x)
    (hdd : ∀ y i x, HasDerivAt (d y i) (dd y i x) x)
    (hc : ∀ y i x, |dd y i x| ≤ C) (j : ι) :
    Continuous (fun z : Domain ι × ℝ => normalizedOutput B hrep f z.1 j z.2) :=
  band_joint_full_response (actualBand B hrep) (actual_band_tests B hrep)
    (fun y i x => f (j,y) i x) (fun y i x => d (j,y) i x)
    (fun y i x => dd (j,y) i x) C hC (hf j)
    (fun y => hd (j,y)) (fun y => hdd (j,y)) (fun y => hc (j,y))

theorem normalized_output_bound (f d dd : (ι × ℝ) → ι → ℝ → ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (hbudget : (C/8)*(∑' i, budget (actualBand B hrep) i) ≤ 1)
    (hf : ∀ j i, Continuous (fun z : ℝ × ℝ => f (j,z.1) i z.2))
    (hd : ∀ y i x, HasDerivAt (f y i) (d y i x) x)
    (hdd : ∀ y i x, HasDerivAt (d y i) (dd y i x) x)
    (hc : ∀ y i x, |dd y i x| ≤ C) (v : Domain ι) (j : ι) (y : ℝ) :
    |normalizedOutput B hrep f v j y| ≤ 1 := by
  apply le_trans _ hbudget
  exact full_response_bound (actualBand B hrep) f d dd C hC
    (fun z i => (kernel_slice_continuous (fun y x => f (z.1,y) i x) (hf z.1 i) z.2).measurable)
    hd hdd hc v (j,y)

noncomputable def responseMap (r : Domain ι → ι → ℝ → ℝ)
    (hr : ∀ i, Continuous (fun z : Domain ι × ℝ => r z.1 i z.2))
    (hb : ∀ v i y, |r v i y| ≤ 1) (v : Domain ι) : Domain ι :=
  ⟨fun i => encode (r v i) (by
    exact ( (hr i).comp (continuous_const.prodMk continuous_id)).measurable)
    (Eventually.of_forall (hb v i)),fun i => encode_mem _ _ _⟩

theorem response_map_continuous (r : Domain ι → ι → ℝ → ℝ)
    (hr : ∀ i, Continuous (fun z : Domain ι × ℝ => r z.1 i z.2))
    (hb : ∀ v i y, |r v i y| ≤ 1) :
    Continuous (responseMap r hr hb) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply WeakDual.continuous_of_continuous_eval
  intro g
  change Continuous (fun v : Domain ι => (responseMap r hr hb v).val i g)
  simp only [responseMap,encode_eval]
  exact continuous_bounded_pairing μh (fun v y => r v i y) (hr i)
    (fun v => hb v i) g (memLp_one_iff_integrable.mp (Lp.memLp g))

-- Classical Schauder--Tychonoff in the concrete ambient product of
-- weak duals. This is an explicit parameter, not an added axiom.
def SchauderProduct (ι : Type*) : Prop :=
  ∀ K : Set (ι → WD), IsCompact K → Convex ℝ K → K.Nonempty →
    ∀ T : K → K, Continuous T → ∃ v, T v = v

theorem response_fixed_point (hST : SchauderProduct ι)
    (r : Domain ι → ι → ℝ → ℝ)
    (hr : ∀ i, Continuous (fun z : Domain ι × ℝ => r z.1 i z.2))
    (hb : ∀ v i y, |r v i y| ≤ 1) :
    ∃ v : Domain ι, responseMap r hr hb v = v ∧
      ∀ (i : ι) (g : Predual), v.val i g = ∫ y, r v i y*g y ∂μh := by
  obtain ⟨v,hv⟩ := hST (domainSet ι) (domain_compact ι) (domain_convex ι)
    (domain_nonempty ι) (responseMap r hr hb) (response_map_continuous r hr hb)
  refine ⟨v,hv,?_⟩
  intro i g
  have he := congrArg (fun w : Domain ι => w.val i g) hv
  exact he.symm

theorem actual_response_fixed_point (hST : SchauderProduct ι)
    (f d dd : (ι × ℝ) → ι → ℝ → ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (hbudget : (C/8)*(∑' i, budget (actualBand B hrep) i) ≤ 1)
    (hf : ∀ j i, Continuous (fun z : ℝ × ℝ => f (j,z.1) i z.2))
    (hd : ∀ y i x, HasDerivAt (f y i) (d y i x) x)
    (hdd : ∀ y i x, HasDerivAt (d y i) (dd y i x) x)
    (hc : ∀ y i x, |dd y i x| ≤ C) :
    ∃ v : Domain ι, ∀ (i : ι) (g : Predual),
      (∫ y, normalized hrep v i y*g y ∂μh) =
        ∫ y, normalizedOutput B hrep f v i y*g y ∂μh := by
  obtain ⟨v,_,hv⟩ := response_fixed_point hST (normalizedOutput B hrep f)
    (normalized_output_continuous B hrep f d dd C hC hf hd hdd hc)
    (normalized_output_bound B hrep f d dd C hC hbudget hf hd hdd hc)
  refine ⟨v,?_⟩
  intro i g
  exact ((normalized_spec hrep v i).2.2 g).symm.trans (hv i g)


end
end Wariorge.WeakStarFixedPoint

namespace MacM.ST.M02
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal
open Wariorge.CellMeasure Wariorge.CellResponse Wariorge.ReciprocalWidth
  Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.InfiniteCellAssembly
  Wariorge.UniformGlobalResponse Wariorge.ContinuityThermalOutput
  Wariorge.WeakStarFixedPoint

structure DensityInputs (J : Type*) where
  p0 : J → ℝ → ℝ
  W : J → ℝ → ℝ
  p0_meas : ∀ j, Measurable (p0 j)
  W_meas : ∀ j, Measurable (W j)
  p0_local : ∀ j R, 0 ≤ R → IntegrableOn (p0 j) (Icc 0 R) volume
  W_local : ∀ j R, 0 ≤ R → IntegrableOn (W j) (Icc 0 R) volume
  W_pos : ∀ j, ∀ᵐ x ∂μh, 0 < W j x
  lower_local : ∀ j R, 0 < R → ∃ m : ℝ, 0 < m ∧
    ∀ᵐ x ∂(base 0 R), m ≤ p0 j x-W j x
  reciprocal_integrable : ∀ j,
    IntegrableOn (fun x => (p0 j x-W j x)⁻¹) (Ici 0) volume
  reciprocal_summable :
    Summable (fun j => ∫ x in Ioi (0 : ℝ), (p0 j x-W j x)⁻¹ ∂volume)

def d {J : Type*} (P : DensityInputs J) (j : J) (x : ℝ) : ℝ :=
  P.p0 j x-P.W j x

def rowCost {J : Type*} (P : DensityInputs J) (j : J) : ℝ :=
  ∫ x in Ici (0 : ℝ), (d P j x)⁻¹ ∂volume

def totalCost {J : Type*} (P : DensityInputs J) : ℝ :=
  ∑' j, rowCost P j

-- Countable union of the null exceptions on bounded intervals.
theorem ae_on_halfline_of_intervals {q : ℝ → Prop}
    (h : ∀ n : ℕ, ∀ᵐ x ∂(base 0 (n : ℝ)), q x) :
    ∀ᵐ x ∂μh, q x := by
  have hh (n : ℕ) : ∀ᵐ x ∂(volume : Measure ℝ),
      x ∈ Icc (0 : ℝ) (n : ℝ) → q x :=
    (ae_restrict_iff' measurableSet_Icc).mp (h n)
  unfold μh
  apply (ae_restrict_iff' measurableSet_Ici).mpr
  filter_upwards [ae_all_iff.2 hh] with x hx
  intro hx0
  obtain ⟨n,hn⟩ := exists_nat_gt x
  exact hx n ⟨hx0,hn.le⟩

theorem lower_positive {J : Type*} (P : DensityInputs J) (j : J) :
    ∀ᵐ x ∂μh, 0 < d P j x := by
  apply ae_on_halfline_of_intervals
  intro n
  obtain ⟨m,hm,hl⟩ := P.lower_local j ((n : ℝ)+1) (by positivity)
  have hle : base 0 (n : ℝ) ≤ base 0 ((n : ℝ)+1) := by
    apply Measure.restrict_mono _ le_rfl
    intro x hx
    exact ⟨hx.1,by linarith [hx.2]⟩
  filter_upwards [ae_mono hle hl] with x hx
  exact hm.trans_le hx

theorem rowCost_nonneg {J : Type*} (P : DensityInputs J) (j : J) :
    0 ≤ rowCost P j := by
  unfold rowCost
  apply integral_nonneg_of_ae
  filter_upwards [lower_positive P j] with x hx
  exact inv_nonneg.mpr hx.le

theorem rowCost_summable {J : Type*} (P : DensityInputs J) :
    Summable (rowCost P) := by
  have he : rowCost P = (fun j => ∫ x in Ioi (0 : ℝ), (P.p0 j x-P.W j x)⁻¹ ∂volume) := by
    funext j
    unfold rowCost d
    exact integral_Ici_eq_integral_Ioi
  rw [he]
  exact P.reciprocal_summable

-- The actual Cauchy-Schwarz estimate; in particular no infinite mass
-- hypothesis is hidden in DensityInputs.
theorem population_cost_bound (p : ℝ → ℝ)
    (hp : ∀ R : ℝ, 0 ≤ R → IntegrableOn p (Icc 0 R) volume)
    (hpos : ∀ᵐ x ∂μh, 0 < p x)
    (hi : IntegrableOn (fun x => (p x)⁻¹) (Ici 0) volume)
    (R : ℝ) (hR : 0 ≤ R) :
    R^2 ≤ cumulative p R * (∫ x in Ici (0 : ℝ), (p x)⁻¹ ∂volume) := by
  have hr : IntegrableOn (fun x => (p x)⁻¹) (Icc 0 R) volume :=
    hi.mono_set (fun _ hx => hx.1)
  have hposR : ∀ᵐ x ∂(base 0 R), 0 < p x :=
    ae_mono (local_measure_le R) hpos
  letI : IsFiniteMeasure (base 0 R) := by
    unfold base
    infer_instance
  have hc := reciprocal_cauchy_schwarz (base 0 R) p hposR (hp R hR) hr
  have hmass : (base 0 R).real univ = R := by
    change ((volume : Measure ℝ).restrict (Icc 0 R)).real univ = R
    rw [volume_cell_width 0 R hR,sub_zero]
  rw [hmass] at hc
  change R^2 ≤ (∫ x in Icc 0 R, p x ∂volume) *
    (∫ x in Icc 0 R, (p x)⁻¹ ∂volume) at hc
  rw [← cumulative_eq_closed p R hR] at hc
  have hN : 0 ≤ cumulative p R := by
    rw [cumulative_eq_closed p R hR]
    exact integral_nonneg_of_ae (hposR.mono (fun _ hx => hx.le))
  have hI := integral_subset_nonneg (fun x => (p x)⁻¹)
    (Icc 0 R) (Ici 0) measurableSet_Icc measurableSet_Ici
    (fun _ hx => hx.1) hi (hpos.mono (fun _ hx => inv_nonneg.mpr hx.le))
  exact hc.trans (mul_le_mul_of_nonneg_left hI hN)

theorem unbounded_from_reciprocal (p : ℝ → ℝ)
    (hp : ∀ R : ℝ, 0 ≤ R → IntegrableOn p (Icc 0 R) volume)
    (hpos : ∀ᵐ x ∂μh, 0 < p x)
    (hi : IntegrableOn (fun x => (p x)⁻¹) (Ici 0) volume) :
    ∀ y : ℝ, ∃ R : ℝ, 0 ≤ R ∧ y ≤ cumulative p R := by
  intro y
  let M : ℝ := ∫ x in Ici (0 : ℝ), (p x)⁻¹ ∂volume
  have hM : 0 ≤ M := by
    apply integral_nonneg_of_ae
    filter_upwards [hpos] with x hx
    exact inv_nonneg.mpr hx.le
  let R := max 0 y * M + 1
  have hR1 : 1 ≤ R := by
    dsimp [R]
    linarith [mul_nonneg (le_max_left 0 y) hM]
  have hR : 0 ≤ R := by linarith
  have hc : R^2 ≤ cumulative p R * M :=
    population_cost_bound p hp hpos hi R hR
  refine ⟨R,hR,?_⟩
  by_contra hb
  have hn : cumulative p R ≤ y := (lt_of_not_ge hb).le
  have hnM := mul_le_mul_of_nonneg_right hn hM
  have hyM := mul_le_mul_of_nonneg_right (le_max_right 0 y) hM
  have hsq : R ≤ R^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hR1) hR]
  have hdef : R = max 0 y * M + 1 := rfl
  linarith only [hc,hnM,hyM,hsq,hdef]

def lowerDensity {J : Type*} (P : DensityInputs J) (j : J) : HalfLineDensity where
  p := d P j
  local_integrable := fun R hR => (P.p0_local j R hR).sub (P.W_local j R hR)
  local_positive := fun R _ => ae_mono (local_measure_le R) (lower_positive P j)
  unbounded := unbounded_from_reciprocal (d P j)
    (fun R hR => (P.p0_local j R hR).sub (P.W_local j R hR))
    (lower_positive P j) (P.reciprocal_integrable j)

-- Instantiate the inherited machinery using exactly d and 1/d.
def toBandInput {J : Type*} (P : DensityInputs J) : BandInput J where
  p0 := P.p0
  W := P.W
  lower := lowerDensity P
  p0_meas := P.p0_meas
  W_meas := P.W_meas
  p0_local := P.p0_local
  W_local := P.W_local
  lower_meas := fun j => (P.p0_meas j).sub (P.W_meas j)
  lower_margin := fun j => by
    filter_upwards [lower_positive P j,P.W_pos j] with x hx hw
    exact ⟨hx,le_rfl,hw.le⟩
  g := fun j x => (d P j x)⁻¹
  g_integrable := P.reciprocal_integrable
  g_bound := fun j => by
    filter_upwards [lower_positive P j] with x hx
    exact ⟨inv_nonneg.mpr hx.le,le_rfl⟩
  g_budget := P.reciprocal_summable

def actualDensityBand {J : Type*} (P : DensityInputs J) (hrep : L1Representation) :
    DensityBand J (Domain J) :=
  actualBand (toBandInput P) hrep

theorem exact_budget {J : Type*} (P : DensityInputs J) (hrep : L1Representation) :
    (∑' j, budget (actualDensityBand P hrep) j) = totalCost P := by
  unfold totalCost
  apply tsum_congr
  intro j
  change (∫ x in Ioi (0 : ℝ), (d P j x)⁻¹ ∂volume) =
    ∫ x in Ici (0 : ℝ), (d P j x)⁻¹ ∂volume
  exact integral_Ici_eq_integral_Ioi.symm

theorem actual_population_cost {J : Type*} (P : DensityInputs J)
    (hrep : L1Representation) (f : Domain J) (j : J) (R : ℝ) (hR : 0 ≤ R) :
    R^2 ≤ cumulative ((actualDensityBand P hrep).p f j).p R * totalCost P := by
  classical
  let A := actualDensityBand P hrep
  have hd := population_cost_bound (d P j) (lowerDensity P j).local_integrable
    (lower_positive P j) (P.reciprocal_integrable j) R hR
  have hn : cumulative (d P j) R ≤ cumulative (A.p f j).p R := by
    rw [cumulative_eq_closed _ R hR,cumulative_eq_closed _ R hR]
    apply integral_mono_ae ((lowerDensity P j).local_integrable R hR)
      ((A.p f j).local_integrable R hR)
    filter_upwards [ae_mono (local_measure_le R)
      (provisional_bounds (toBandInput P) hrep f j)] with x hx
    exact hx.2.1
  have hp0 : 0 ≤ cumulative (A.p f j).p R := by
    rw [cumulative_eq_closed _ R hR]
    exact integral_nonneg_of_ae (((A.p f j).local_positive R hR).mono
      (fun _ hx => hx.le))
  have hb : rowCost P j ≤ totalCost P := by
    simpa [totalCost] using
      (rowCost_summable P).sum_le_tsum {j} (fun k _ => rowCost_nonneg P k)
  exact hd.trans ((mul_le_mul_of_nonneg_right hn (rowCost_nonneg P j)).trans
    (mul_le_mul_of_nonneg_left hb hp0))

-- The manuscript uses Ico, not the closed intervals of the old library.
def cell (p : HalfLineDensity) (n : ℕ) : Set ℝ :=
  Ico (boundary p n) (boundary p (n+1))

def center (p : HalfLineDensity) (n : ℕ) : ℝ :=
  ∫ x in cell p n, p.p x*x ∂volume

def directResponse (p : HalfLineDensity) (n : ℕ) (k : ℝ → ℝ) : ℝ :=
  k (center p n) - ∫ x in cell p n, p.p x*k x ∂volume

theorem cell_mass (p : HalfLineDensity) (n : ℕ) :
    (∫ x in cell p n, p.p x ∂volume) = 1 := by
  unfold cell
  rw [← integral_Icc_eq_integral_Ico]
  exact boundary_cell_mass p n

theorem cell_test_integrable (p : HalfLineDensity) (n : ℕ)
    (k : ℝ → ℝ) (hk : Continuous k) :
    IntegrableOn (fun x => p.p x*k x) (cell p n) volume := by
  apply (local_mul_continuous p.p k (boundary p (n+1))
    (p.local_integrable _ (boundary_spec p (n+1)).1) hk).mono_set
  intro x hx
  exact ⟨(boundary_spec p n).1.trans hx.1,hx.2.le⟩

theorem center_eq_barycenter (p : HalfLineDensity) (hrec : ReciprocalLocal p)
    (n : ℕ) : center p n = barycenter p hrec n := by
  rw [barycenter_eq_integral,center,cell,integral_Icc_eq_integral_Ico]

theorem center_in_cell (p : HalfLineDensity) (hrec : ReciprocalLocal p)
    (n : ℕ) : center p n ∈ cell p n := by
  rw [center_eq_barycenter p hrec n]
  have h := barycenter_interlacing p hrec n
  exact ⟨h.1.le,h.2⟩

theorem response_formula {J X : Type*} (A : DensityBand J X)
    (f : X) (j : J) (n : ℕ) (k : ℝ → ℝ) :
    response A f j n k = directResponse (A.p f j) n k := by
  let c := quantileCell (A.p f j) (A.local_rec f j) n
  have hcenter : mean c.measure = center (A.p f j) n :=
    (center_eq_barycenter (A.p f j) (A.local_rec f j) n).symm
  change signedIntegral (cellSigned c) k = _
  rw [signed_integral_eq_defect,cellDefect,hcenter,density_integral c k]
  change k (center (A.p f j) n) -
    (∫ x in Icc (boundary (A.p f j) n) (boundary (A.p f j) (n+1)),
      (A.p f j).p x*k x ∂volume) = directResponse (A.p f j) n k
  rw [integral_Icc_eq_integral_Ico]
  rfl

-- Choice of almost-everywhere representative has no effect on a single
-- quantile, barycenter, or response; hence none on the defining series.
theorem density_rep_ae_eq (p0 W r s : ℝ → ℝ) (h : r =ᵐ[μh] s) :
    (fun x => p0 x+W x*r x) =ᵐ[μh] (fun x => p0 x+W x*s x) := by
  filter_upwards [h] with x hx
  rw [hx]

theorem cumulative_ae_eq (p q : ℝ → ℝ) (h : p =ᵐ[μh] q)
    (x : ℝ) (hx : 0 ≤ x) : cumulative p x = cumulative q x := by
  rw [cumulative_eq_closed p x hx,cumulative_eq_closed q x hx]
  exact integral_congr_ae (ae_mono (local_measure_le x) h)

theorem boundary_ae_eq (p q : HalfLineDensity) (h : p.p =ᵐ[μh] q.p)
    (n : ℕ) : boundary p n = boundary q n := by
  apply (cumulative_strictMonoOn q).injOn (boundary_spec p n).1
    (boundary_spec q n).1
  calc
    cumulative q.p (boundary p n) = cumulative p.p (boundary p n) :=
      (cumulative_ae_eq p.p q.p h _ (boundary_spec p n).1).symm
    _ = (n : ℝ) := (boundary_spec p n).2
    _ = cumulative q.p (boundary q n) := (boundary_spec q n).2.symm

theorem directResponse_ae_eq (p q : HalfLineDensity) (h : p.p =ᵐ[μh] q.p)
    (n : ℕ) (k : ℝ → ℝ) : directResponse p n k = directResponse q n k := by
  have hcell : cell p n = cell q n := by
    unfold cell
    rw [boundary_ae_eq p q h n,boundary_ae_eq p q h (n+1)]
  have hle : (volume : Measure ℝ).restrict (cell q n) ≤ μh := by
    apply Measure.restrict_mono _ le_rfl
    intro x hx
    exact (boundary_spec q n).1.trans hx.1
  have hpq := ae_mono hle h
  have hcenter : center p n = center q n := by
    unfold center
    rw [hcell]
    apply integral_congr_ae
    filter_upwards [hpq] with x hx
    rw [hx]
  unfold directResponse
  rw [hcell,hcenter]
  congr 1
  apply integral_congr_ae
  filter_upwards [hpq] with x hx
  rw [hx]

-- Faithfulness of the integral pairing: representatives of the same
-- weak dual element agree a.e. Test the difference on each compact
-- interval, then use the countable exhaustion. No uniqueness premise.
set_option maxHeartbeats 800000 in
theorem pairing_rep_unique (r s : ℝ → ℝ)
    (hr : Measurable r) (hs : Measurable s)
    (hbr : ∀ᵐ x ∂μh, |r x| ≤ 1) (hbs : ∀ᵐ x ∂μh, |s x| ≤ 1)
    (hpair : ∀ g : Predual,
      (∫ x, r x*g x ∂μh) = ∫ x, s x*g x ∂μh) :
    r =ᵐ[μh] s := by
  apply ae_on_halfline_of_intervals
  intro n
  let I : Set ℝ := Icc 0 (n : ℝ)
  let t : ℝ → ℝ := I.indicator (fun x => r x-s x)
  have hbd : ∀ᵐ x ∂(base 0 (n : ℝ)), r x-s x ∈ Icc (-2 : ℝ) 2 := by
    filter_upwards [ae_mono (local_measure_le (n : ℝ)) hbr,
      ae_mono (local_measure_le (n : ℝ)) hbs] with x hx hy
    obtain ⟨hl,hu⟩ := abs_le.mp hx
    obtain ⟨hl',hu'⟩ := abs_le.mp hy
    exact ⟨by linarith,by linarith⟩
  have hloc : IntegrableOn (fun x => r x-s x) I volume :=
    Integrable.of_mem_Icc (-2) 2 (hr.sub hs).aemeasurable hbd
  have ht0 : Integrable t (volume : Measure ℝ) :=
    (integrable_indicator_iff measurableSet_Icc).2 hloc
  have ht : Integrable t μh := ht0.restrict
  let g : Predual := ht.toL1 t
  have hrg : (∫ x, r x*g x ∂μh) = ∫ x, r x*t x ∂μh := by
    apply integral_congr_ae
    filter_upwards [ht.coeFn_toL1] with x hx
    change g x = t x at hx
    rw [hx]
  have hsg : (∫ x, s x*g x ∂μh) = ∫ x, s x*t x ∂μh := by
    apply integral_congr_ae
    filter_upwards [ht.coeFn_toL1] with x hx
    change g x = t x at hx
    rw [hx]
  have heq := hrg.symm.trans ((hpair g).trans hsg)
  have hrt := bounded_mul_integrable μh r t hr.aestronglyMeasurable hbr ht
  have hst := bounded_mul_integrable μh s t hs.aestronglyMeasurable hbs ht
  have hzero : (∫ x, (r x-s x)*t x ∂μh) = 0 := by
    simp_rw [sub_mul]
    rw [integral_sub hrt hst,heq,sub_self]
  have hsquare : (∫ x, I.indicator (fun x => (r x-s x)^2) x ∂μh) = 0 := by
    rw [← hzero]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ I <;> simp [t,hx,pow_two]
  have hμ : μh.restrict I = base 0 (n : ℝ) := by
    unfold μh I base
    rw [Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr (fun _ hx => hx.1)]
  rw [integral_indicator (show MeasurableSet I from measurableSet_Icc),hμ] at hsquare
  have hsbd : ∀ᵐ x ∂(base 0 (n : ℝ)), (r x-s x)^2 ∈ Icc (0 : ℝ) 4 := by
    filter_upwards [hbd] with x hx
    have hl : 0 ≤ (r x-s x)+2 := by linarith [hx.1]
    have hu : 0 ≤ 2-(r x-s x) := by linarith [hx.2]
    have hp := mul_nonneg hl hu
    exact ⟨sq_nonneg _,by nlinarith only [hp]⟩
  letI : IsFiniteMeasure (base 0 (n : ℝ)) := by
    unfold base
    infer_instance
  have hsi : Integrable (fun x => (r x-s x)^2) (base 0 (n : ℝ)) :=
    Integrable.of_mem_Icc 0 4 ((hr.sub hs).pow_const (2 : ℕ)).aemeasurable hsbd
  have hn : (0 : ℝ → ℝ) ≤ᵐ[base 0 (n : ℝ)] (fun x => (r x-s x)^2) :=
    Filter.Eventually.of_forall (fun x => sq_nonneg _)
  have h := (integral_eq_zero_iff_of_nonneg_ae hn hsi).mp hsquare
  filter_upwards [h] with x hx
  change (r x-s x)^2 = 0 at hx
  have hx' : (r x-s x)*(r x-s x) = 0 := by simpa only [pow_two] using hx
  rcases mul_eq_zero.mp hx' with hx'|hx' <;> exact sub_eq_zero.mp hx'

end
end MacM.ST.M02

namespace MacM.ST.M03
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal
open Wariorge.CellMeasure Wariorge.CellTaylor Wariorge.CellResponse
  Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.GlobalCellEstimates
  Wariorge.UniformGlobalResponse Wariorge.ResponseContinuityAssembly
  Wariorge.WeakStarFixedPoint

structure KernelInputs (J : Type*) where
  C : ℝ
  C_pos : 0 < C
  k : J → J → ℝ → ℝ → ℝ
  k1 : J → J → ℝ → ℝ → ℝ
  k2 : J → J → ℝ → ℝ → ℝ
  joint : ∀ i j, Measurable (fun z : ℝ × ℝ => k i j z.1 z.2)
  slice_good : ∀ i j, ∀ᵐ v ∂μh,
    (∀ u : ℝ, 0 < u → HasDerivAt (k i j v) (k1 i j v u) u) ∧
    (∀ u : ℝ, 0 < u → HasDerivAt (k1 i j v) (k2 i j v u) u) ∧
    (∀ u : ℝ, 0 < u → |k2 i j v u| ≤ C)

variable {J X : Type*}

def Good (K : KernelInputs J) (i : J) (v : ℝ) : Prop :=
  ∀ j,
    (∀ u : ℝ, 0 < u → HasDerivAt (K.k i j v) (K.k1 i j v u) u) ∧
    (∀ u : ℝ, 0 < u → HasDerivAt (K.k1 i j v) (K.k2 i j v u) u) ∧
    (∀ u : ℝ, 0 < u → |K.k2 i j v u| ≤ K.C)

theorem common_good [Countable J] (K : KernelInputs J) (i : J) :
    ∀ᵐ v ∂μh, Good K i v :=
  ae_all_iff.2 (K.slice_good i)

def term (A : DensityBand J X) (K : KernelInputs J) (f : X)
    (i : J) (v : ℝ) (a : J × ℕ) : ℝ :=
  response A f a.1 a.2 (K.k i a.1 v)

def Phi (A : DensityBand J X) (K : KernelInputs J) (f : X)
    (i : J) (v : ℝ) : ℝ :=
  ∑' a : J × ℕ, term A K f i v a

def epsilon (A : DensityBand J X) (K : KernelInputs J) : ℝ :=
  (K.C/8)*(∑' j, budget A j)

theorem kernel_slice_measurable (K : KernelInputs J) (i j : J) (v : ℝ) :
    Measurable (K.k i j v) :=
  (K.joint i j).comp (measurable_const.prodMk measurable_id)

-- A positive barycenter, null endpoint, and local Taylor theorem suffice.
-- This avoids the inherited requirement of differentiability on all R.
theorem positive_cell_taylor (A : DensityBand J X) (f : X) (j : J)
    (n : ℕ) (k k1 k2 : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hk : Measurable k)
    (h1 : ∀ u : ℝ, 0 < u → HasDerivAt k (k1 u) u)
    (h2 : ∀ u : ℝ, 0 < u → HasDerivAt k1 (k2 u) u)
    (hcurv : ∀ u : ℝ, 0 < u → |k2 u| ≤ C) :
    |response A f j n k| ≤ (C/8)*widths A f j n := by
  let c := quantileCell (A.p f j) (A.local_rec f j) n
  have hl : 0 ≤ c.l := (boundary_spec (A.p f j) n).1
  have hm : c.l < mean c.measure :=
    (barycenter_interlacing (A.p f j) (A.local_rec f j) n).1
  have hm0 : 0 < mean c.measure := lt_of_le_of_lt hl hm
  have hs := density_measure_support c
  have hrem : ∀ᵐ x ∂c.measure,
      |k x - (k (mean c.measure) + k1 (mean c.measure)*(x-mean c.measure))|
        ≤ C/2*(x-mean c.measure)^2 := by
    filter_upwards [hs,ae_ne_of_singleton_null c.measure 0 (density_no_atom c 0)] with x hx hne
    have hx0 : 0 < x := lt_of_le_of_ne (hl.trans hx.1) (Ne.symm hne)
    let l := min (mean c.measure) x
    let r := max (mean c.measure) x
    have hl0 : 0 < l := lt_min hm0 hx0
    have hm' : mean c.measure ∈ Icc l r := ⟨min_le_left _ _,le_max_left _ _⟩
    have hx' : x ∈ Icc l r := ⟨min_le_right _ _,le_max_right _ _⟩
    exact pointwise_taylor_bound k k1 k2 l r (mean c.measure) x C hm' hx'
      (fun u hu => h1 u (hl0.trans_le hu.1))
      (fun u hu => h2 u (hl0.trans_le hu.1))
      (fun u hu => hcurv u (hl0.trans_le hu.1))
  have h := (integrated_remainder c.measure c.l c.r hs k (k1 (mean c.measure))
    C hk.aestronglyMeasurable hrem).2
  change |signedIntegral (cellSigned c) k| ≤ _
  rw [signed_integral_eq_defect]
  calc
    _ ≤ C/2*(∫ x, (x-mean c.measure)^2 ∂c.measure) := h
    _ ≤ C/2*((c.r-c.l)^2/4) :=
      mul_le_mul_of_nonneg_left (variance_le_quarter c.measure c.l c.r hs)
        (div_nonneg hC (by norm_num))
    _ = (C/8)*widths A f j n := by
      change C/2*((c.r-c.l)^2/4) = (C/8)*(c.r-c.l)^2
      ring

theorem term_bound (A : DensityBand J X) (K : KernelInputs J)
    (f : X) (i : J) (v : ℝ) (h : Good K i v) (a : J × ℕ) :
    |term A K f i v a| ≤ (K.C/8)*widths A f a.1 a.2 :=
  positive_cell_taylor A f a.1 a.2 (K.k i a.1 v) (K.k1 i a.1 v)
    (K.k2 i a.1 v) K.C K.C_pos.le (kernel_slice_measurable K i a.1 v)
    (h a.1).1 (h a.1).2.1 (h a.1).2.2

theorem absolute_budget_at_good (A : DensityBand J X) (K : KernelInputs J)
    (f : X) (i : J) (v : ℝ) (h : Good K i v) :
    Summable (fun a => |term A K f i v a|) ∧
    (∑' a, |term A K f i v a|) ≤ epsilon A K := by
  obtain ⟨hs,hb⟩ := widths_global A f
  let a : J × ℕ → ℝ := term A K f i v
  let b : J × ℕ → ℝ := fun z => (K.C/8)*widths A f z.1 z.2
  have hbs : Summable b := hs.mul_left _
  have ht : ∀ z, |a z| ≤ b z := term_bound A K f i v h
  refine ⟨response_abs_summable a b hbs ht,?_⟩
  calc
    _ ≤ ∑' z, b z := response_total_bound a b hbs ht
    _ = (K.C/8)*(∑' z : J × ℕ, widths A f z.1 z.2) := by
      simp only [b,tsum_mul_left]
    _ ≤ epsilon A K := mul_le_mul_of_nonneg_left hb (div_nonneg K.C_pos.le (by norm_num))

theorem absolute_budget [Countable J] (A : DensityBand J X)
    (K : KernelInputs J) (i : J) :
    ∀ᵐ v ∂μh, ∀ f : X,
      Summable (fun a => |term A K f i v a|) ∧
      (∑' a, |term A K f i v a|) ≤ epsilon A K := by
  filter_upwards [common_good K i] with v hv
  intro f
  exact absolute_budget_at_good A K f i v hv

theorem Phi_bound [Countable J] (A : DensityBand J X)
    (K : KernelInputs J) (i : J) :
    ∀ᵐ v ∂μh, ∀ f : X, |Phi A K f i v| ≤ epsilon A K := by
  filter_upwards [absolute_budget A K i] with v hv
  intro f
  exact (signed_sum_abs_bound _ (hv f).1).trans (hv f).2

-- One finite retention set works for all f, all i, and a.e. v for each i.
-- The half-tolerance makes the strict essential-supremum assertion valid.
-- The premise of widths_uniform_finite is the reciprocal envelope, not
-- a pre-assumed response tail bound.
theorem uniform_absolute_tail [Countable J] [DecidableEq J] (A : DensityBand J X)
    (K : KernelInputs J) (η : ℝ) (hη : 0 < η) :
    ∃ S : Finset (J × ℕ), ∀ i : J, ∀ᵐ v ∂μh, ∀ f : X,
      Summable (fun a => if a ∈ S then 0 else |term A K f i v a|) ∧
      (∑' a, if a ∈ S then 0 else |term A K f i v a|) ≤ η/2 := by
  classical
  have hC : 0 < K.C/8 := div_pos K.C_pos (by norm_num)
  let δ := (η/2)/(K.C/8)
  have hδ : 0 < δ := div_pos (div_pos hη (by norm_num)) hC
  obtain ⟨I,N,hIN⟩ := widths_uniform_finite A δ hδ
  let S : Finset (J × ℕ) :=
    I.biUnion (fun j => (Finset.range (N j)).image (fun n => (j,n)))
  refine ⟨S,?_⟩
  intro i
  filter_upwards [common_good K i] with v hv
  intro f
  obtain ⟨hs,hb⟩ := hIN f
  let a : J × ℕ → ℝ := fun z => if z ∈ S then 0 else |term A K f i v z|
  let b : J × ℕ → ℝ := fun z =>
    if z.1 ∈ I ∧ z.2 < N z.1 then 0 else widths A f z.1 z.2
  have ha : ∀ z, 0 ≤ a z := by
    intro z
    by_cases h : z ∈ S <;> simp [a,h,abs_nonneg]
  have hle : ∀ z, a z ≤ (K.C/8)*b z := by
    intro z
    have he : z ∈ S ↔ z.1 ∈ I ∧ z.2 < N z.1 := retained_pairs_mem I N z
    by_cases h : z ∈ S
    · simp [a,b,h,he.mp h]
    · have h' : ¬(z.1 ∈ I ∧ z.2 < N z.1) := fun hz => h (he.mpr hz)
      simpa only [a,b,if_neg h,if_neg h'] using term_bound A K f i v hv z
  have hbs : Summable (fun z => (K.C/8)*b z) := hs.mul_left _
  have has := Summable.of_nonneg_of_le ha hle hbs
  refine ⟨has,?_⟩
  have ht := has.tsum_le_tsum hle hbs
  rw [tsum_mul_left] at ht
  change (∑' z, b z) < δ at hb
  have hm := mul_le_mul_of_nonneg_left hb.le hC.le
  have heq : (K.C/8)*δ = η/2 := by
    dsimp [δ]
    rw [mul_comm,div_mul_cancel₀ _ (ne_of_gt hC)]
  change (∑' z, a z) ≤ η/2
  exact ht.trans (hm.trans_eq heq)

theorem uniform_retained_error [Countable J] (A : DensityBand J X)
    (K : KernelInputs J) (η : ℝ) (hη : 0 < η) :
    ∃ S : Finset (J × ℕ), ∀ i : J, ∀ᵐ v ∂μh, ∀ f : X,
      |Phi A K f i v - ∑ a ∈ S, term A K f i v a| ≤ η/2 := by
  classical
  obtain ⟨S,hS⟩ := uniform_absolute_tail A K η hη
  refine ⟨S,?_⟩
  intro i
  filter_upwards [hS i,absolute_budget A K i] with v ht hb
  intro f
  exact (retained_sum_approx (term A K f i v) (hb f).1 S).trans (ht f).2

-- Measurable parameter integrals, using the inherited unit-mass cell.
-- This needs no continuity in the output coordinate.
theorem term_measurable (A : DensityBand J X) (K : KernelInputs J)
    (f : X) (i : J) (a : J × ℕ) :
    Measurable (fun v => term A K f i v a) := by
  let c := quantileCell (A.p f a.1) (A.local_rec f a.1) a.2
  have hk : Measurable (fun v => K.k i a.1 v (mean c.measure)) :=
    (K.joint i a.1).comp (measurable_id.prodMk measurable_const)
  have hi : Measurable (fun v => ∫ u, K.k i a.1 v u ∂c.measure) :=
    ((K.joint i a.1).stronglyMeasurable.integral_prod_right' (ν := c.measure)).measurable
  change Measurable (fun v => signedIntegral (cellSigned c) (K.k i a.1 v))
  simp only [signed_integral_eq_defect,cellDefect]
  exact hk.sub hi

-- A.e. absolute summability gives an a.e. limit along finite subsets.
-- Countability makes this filter countably generated; this is NOT
-- metrizability of the weak-star band.
theorem Phi_aemeasurable [Countable J] (A : DensityBand J X)
    (K : KernelInputs J) (f : X) (i : J) :
    AEMeasurable (Phi A K f i) μh := by
  classical
  apply aemeasurable_of_tendsto_metrizable_ae (atTop : Filter (Finset (J × ℕ)))
    (f := fun S v => ∑ a ∈ S, term A K f i v a)
  · intro S
    exact (Finset.measurable_sum S (fun a _ => term_measurable A K f i a)).aemeasurable
  · filter_upwards [absolute_budget A K i] with v hv
    exact (signed_sum_summable _ (hv f).1).hasSum

def PhiRep [Countable J] (A : DensityBand J X) (K : KernelInputs J)
    (f : X) (i : J) : ℝ → ℝ :=
  (Phi_aemeasurable A K f i).mk (Phi A K f i)

theorem PhiRep_measurable [Countable J] (A : DensityBand J X)
    (K : KernelInputs J) (f : X) (i : J) : Measurable (PhiRep A K f i) :=
  (Phi_aemeasurable A K f i).measurable_mk

theorem PhiRep_eq [Countable J] (A : DensityBand J X) (K : KernelInputs J)
    (f : X) (i : J) : PhiRep A K f i =ᵐ[μh] Phi A K f i :=
  (Phi_aemeasurable A K f i).ae_eq_mk.symm

theorem PhiRep_bound [Countable J] (A : DensityBand J X) (K : KernelInputs J)
    (f : X) (i : J) (hb : epsilon A K ≤ 1) :
    ∀ᵐ v ∂μh, |PhiRep A K f i v| ≤ 1 := by
  filter_upwards [PhiRep_eq A K f i,Phi_bound A K i] with v he hv
  rw [he]
  exact (hv f).trans hb

-- The codomain is the genuine weak-dual ball; the scalar pairing identity
-- guarantees that this is the actual normalized response, not an
-- arbitrary map into that ball.
def barycentricMap [Countable J] (A : DensityBand J (Domain J))
    (K : KernelInputs J) (hb : epsilon A K ≤ 1) (f : Domain J) : Domain J :=
  ⟨fun i => encode (PhiRep A K f i) (PhiRep_measurable A K f i)
    (PhiRep_bound A K f i hb),fun i => encode_mem _ _ _⟩

theorem barycentricMap_eval [Countable J] (A : DensityBand J (Domain J))
    (K : KernelInputs J) (hb : epsilon A K ≤ 1) (f : Domain J)
    (i : J) (h : Predual) :
    (barycentricMap A K hb f).val i h = ∫ v, Phi A K f i v*h v ∂μh := by
  change encode (PhiRep A K f i) (PhiRep_measurable A K f i)
    (PhiRep_bound A K f i hb) h = _
  rw [encode_eval]
  apply integral_congr_ae
  filter_upwards [PhiRep_eq A K f i] with v hv
  rw [hv]

end
end MacM.ST.M03

namespace MacM.ST.M04
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal
open Wariorge.CellMeasure Wariorge.CellTaylor Wariorge.CellResponse
  Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.UniformGlobalResponse
  Wariorge.ContinuityThermalOutput Wariorge.JointResponseContinuity
  Wariorge.ResponseContinuityAssembly Wariorge.WeakStarFixedPoint
open MacM.ST.M03

def affinePart (k : ℝ → ℝ) (u : ℝ) : ℝ :=
  k 1+(u-1)*(k 2-k 1)

def affineFree (k : ℝ → ℝ) (u : ℝ) : ℝ := k u-affinePart k u

theorem affineFree_bound (k k1 k2 : ℝ → ℝ) (C : ℝ)
    (hd : ∀ u : ℝ, 0 < u → HasDerivAt k (k1 u) u)
    (hdd : ∀ u : ℝ, 0 < u → HasDerivAt k1 (k2 u) u)
    (hc : ∀ u : ℝ, 0 < u → |k2 u| ≤ C)
    (u : ℝ) (hu : 0 < u) :
    |affineFree k u| ≤ C/2*((u-1)^2+|u-1|) := by
  let e : ℝ → ℝ := fun x => k x-(k 1+k1 1*(x-1))
  have ht (x : ℝ) (hx : 0 < x) : |e x| ≤ C/2*(x-1)^2 := by
    let l := min (1:ℝ) x
    let r := max (1:ℝ) x
    have hl : 0 < l := lt_min (by norm_num) hx
    have h1 : (1:ℝ) ∈ Icc l r := ⟨min_le_left _ _,le_max_left _ _⟩
    have h2 : x ∈ Icc l r := ⟨min_le_right _ _,le_max_right _ _⟩
    exact pointwise_taylor_bound k k1 k2 l r 1 x C h1 h2
      (fun t ht => hd t (hl.trans_le ht.1))
      (fun t ht => hdd t (hl.trans_le ht.1))
      (fun t ht => hc t (hl.trans_le ht.1))
  have he2 : |e 2| ≤ C/2 := by
    simpa only [show (2:ℝ)-1=1 by norm_num,one_pow,mul_one] using ht 2 (by norm_num)
  calc
    |affineFree k u| = |e u-(u-1)*e 2| := by
      congr 1
      unfold affineFree affinePart e
      ring
    _ ≤ |e u|+|(u-1)*e 2| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (e u) (-((u-1)*e 2))
    _ ≤ C/2*(u-1)^2 + |u-1| * (C/2) := by
      rw [abs_mul]
      exact add_le_add (ht u hu) (mul_le_mul_of_nonneg_left he2 (abs_nonneg _))
    _ = C/2*((u-1)^2+|u-1|) := by ring

def windowBound (C R : ℝ) : ℝ := C/2*((R+1)^2+(R+1))

theorem affineFree_window_bound (k k1 k2 : ℝ → ℝ) (C R : ℝ)
    (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hd : ∀ u : ℝ, 0 < u → HasDerivAt k (k1 u) u)
    (hdd : ∀ u : ℝ, 0 < u → HasDerivAt k1 (k2 u) u)
    (hc : ∀ u : ℝ, 0 < u → |k2 u| ≤ C)
    (u : ℝ) (hu : 0 < u) (huR : u ≤ R) :
    |affineFree k u| ≤ windowBound C R := by
  have habs : |u-1| ≤ R+1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hp : 0 ≤ (R+1-(u-1))*(R+1+(u-1)) :=
    mul_nonneg (by linarith) (by linarith)
  have hs : (u-1)^2 ≤ (R+1)^2 := by nlinarith only [hp]
  exact (affineFree_bound k k1 k2 C hd hdd hc u hu).trans
    (mul_le_mul_of_nonneg_left (add_le_add hs habs) (by positivity))

def clampCoord (R u : ℝ) : ℝ := min R (max 0 u)
def clipValue (M x : ℝ) : ℝ := max (-M) (min M x)

theorem clampCoord_continuous (R : ℝ) : Continuous (clampCoord R) :=
  continuous_const.min (continuous_const.max continuous_id)

theorem clipValue_continuous (M : ℝ) : Continuous (clipValue M) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem clipValue_bound (M x : ℝ) (hM : 0 ≤ M) : |clipValue M x| ≤ M := by
  apply abs_le.mpr
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem clipValue_eq (M x : ℝ) (h : |x| ≤ M) : clipValue M x = x := by
  unfold clipValue
  rw [min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]

def cutKernel (k : ℝ → ℝ → ℝ) (R M v u : ℝ) : ℝ :=
  clipValue M (affineFree (k v) (clampCoord R u))

theorem cutKernel_measurable (k : ℝ → ℝ → ℝ) (R M : ℝ)
    (hk : Measurable (fun z : ℝ × ℝ => k z.1 z.2)) :
    Measurable (fun z : ℝ × ℝ => cutKernel k R M z.1 z.2) := by
  have ht : Measurable (fun z : ℝ × ℝ => clampCoord R z.2) :=
    (clampCoord_continuous R).measurable.comp measurable_snd
  have h0 : Measurable (fun z : ℝ × ℝ => k z.1 (clampCoord R z.2)) :=
    hk.comp (measurable_fst.prodMk ht)
  have h1 : Measurable (fun z : ℝ × ℝ => k z.1 1) :=
    hk.comp (measurable_fst.prodMk measurable_const)
  have h2 : Measurable (fun z : ℝ × ℝ => k z.1 2) :=
    hk.comp (measurable_fst.prodMk measurable_const)
  exact (clipValue_continuous M).measurable.comp
    (h0.sub (h1.add ((ht.sub measurable_const).mul (h2.sub h1))))

theorem cutKernel_slice_continuous (k : ℝ → ℝ → ℝ) (R M v : ℝ)
    (hR : 0 ≤ R) (hk : ContinuousOn (k v) (Ici (0:ℝ))) :
    Continuous (cutKernel k R M v) := by
  have hc := clampCoord_continuous R
  have hf : Continuous (fun u => k v (clampCoord R u)) :=
    hk.comp_continuous hc (fun u => show 0 ≤ clampCoord R u from le_min hR (le_max_left _ _))
  exact (clipValue_continuous M).comp
    (hf.sub (continuous_const.add ((hc.sub continuous_const).mul continuous_const)))

theorem cutKernel_bound (k : ℝ → ℝ → ℝ) (R M v u : ℝ) (hM : 0 ≤ M) :
    |cutKernel k R M v u| ≤ M :=
  clipValue_bound _ _ hM

theorem cutKernel_eq (k k1 k2 : ℝ → ℝ → ℝ) (C R v u : ℝ)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hu : 0 < u) (huR : u ≤ R)
    (hd : ∀ x : ℝ, 0 < x → HasDerivAt (k v) (k1 v x) x)
    (hdd : ∀ x : ℝ, 0 < x → HasDerivAt (k1 v) (k2 v x) x)
    (hc : ∀ x : ℝ, 0 < x → |k2 v x| ≤ C) :
    cutKernel k R (windowBound C R) v u = affineFree (k v) u := by
  unfold cutKernel clampCoord
  rw [max_eq_right hu.le,min_eq_right huR]
  exact clipValue_eq _ _ (affineFree_window_bound (k v) (k1 v) (k2 v)
    C R hC hR hd hdd hc u hu huR)

-- Barycentric affine cancellation on the actual probability cell. No
-- bound on k(v,1) or k(v,2) as functions of v is needed.
theorem cellDefect_eq_cut (c : DensityCell) (k k1 k2 : ℝ → ℝ → ℝ)
    (C R v : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R) (hl : 0 ≤ c.l) (hr : c.r ≤ R)
    (hk : Measurable (fun z : ℝ × ℝ => k z.1 z.2))
    (hd : ∀ x : ℝ, 0 < x → HasDerivAt (k v) (k1 v x) x)
    (hdd : ∀ x : ℝ, 0 < x → HasDerivAt (k1 v) (k2 v x) x)
    (hc : ∀ x : ℝ, 0 < x → |k2 v x| ≤ C) :
    cellDefect c.measure (k v) =
      cellDefect c.measure (cutKernel k R (windowBound C R) v) := by
  let M := windowBound C R
  let t := cutKernel k R M v
  let a := affinePart (k v)
  have hM : 0 ≤ M := by dsimp [M,windowBound]; positivity
  have he (x : ℝ) (hx : 0 < x) (hxR : x ≤ R) : k v x = t x+a x := by
    rw [show t x = affineFree (k v) x from cutKernel_eq k k1 k2 C R v x hC hR hx hxR hd hdd hc]
    unfold affineFree a
    ring
  have hs := density_measure_support c
  have hm := density_barycenter_strict c
  have hem := he (mean c.measure) (hl.trans_lt hm.1) (hm.2.le.trans hr)
  have htmeas : Measurable t :=
    (cutKernel_measurable k R M hk).comp (measurable_const.prodMk measurable_id)
  have hti : Integrable t c.measure := by
    apply (integrable_const M : Integrable (fun _ : ℝ => M) c.measure).mono'
      htmeas.aestronglyMeasurable
    exact Eventually.of_forall (fun x => by
      simpa only [Real.norm_eq_abs] using cutKernel_bound k R M v x hM)
  have hx := (bounded_moments_integrable c.measure c.l c.r hs).1
  have hshift : Integrable (fun x : ℝ => x-1) c.measure := hx.sub (integrable_const _)
  have hai : Integrable a c.measure :=
    (integrable_const (k v 1)).add (hshift.mul_const (k v 2-k v 1))
  have haint : (∫ x, a x ∂c.measure) = a (mean c.measure) := by
    change (∫ x, k v 1+(x-1)*(k v 2-k v 1) ∂c.measure) = _
    rw [integral_add (integrable_const _) (hshift.mul_const _),
      integral_mul_const,integral_sub hx (integrable_const _),
      prob_integral_const,prob_integral_const]
    rfl
  have hei : (∫ x, k v x ∂c.measure) =
      (∫ x, t x ∂c.measure)+(∫ x, a x ∂c.measure) := by
    rw [← integral_add hti hai]
    apply integral_congr_ae
    filter_upwards [hs,ae_ne_of_singleton_null c.measure 0 (density_no_atom c 0)] with x hx0 hn
    exact he x (lt_of_le_of_ne (hl.trans hx0.1) (Ne.symm hn)) (hx0.2.trans hr)
  change k v (mean c.measure)-(∫ x, k v x ∂c.measure) =
    t (mean c.measure)-(∫ x, t x ∂c.measure)
  rw [hem,hei,haint]
  ring

def integratedKernel (k : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ v, k v u*h v ∂μh

theorem integratedKernel_continuous (k : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (M : ℝ)
    (hk : Measurable (fun z : ℝ × ℝ => k z.1 z.2))
    (hcont : ∀ᵐ v ∂μh, Continuous (k v))
    (hb : ∀ v u, |k v u| ≤ M)
    (hm : Measurable h) (hi : Integrable h μh) :
    Continuous (integratedKernel k h) := by
  rw [continuous_iff_continuousAt]
  intro u
  show Tendsto (fun t => ∫ v, k v t*h v ∂μh) (𝓝 u)
    (𝓝 (∫ v, k v u*h v ∂μh))
  apply tendsto_integral_filter_of_dominated_convergence (fun v => M*‖h v‖)
  · exact Eventually.of_forall (fun t =>
      ((hk.comp (measurable_id.prodMk measurable_const)).mul hm).aestronglyMeasurable)
  · exact Eventually.of_forall (fun t => Eventually.of_forall (fun v => by
      rw [norm_mul,Real.norm_eq_abs (k v t)]
      exact mul_le_mul_of_nonneg_right (hb v t) (norm_nonneg _)))
  · exact hi.norm.const_mul M
  · filter_upwards [hcont] with v hv
    exact hv.continuousAt.tendsto.mul tendsto_const_nhds

-- Standard Fubini on a probability cell. Clipping provides an everywhere
-- bound, including at exceptional output points. The original response
-- is recovered almost everywhere by cellDefect_eq_cut.
theorem bounded_kernel_pairing (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (k : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (M : ℝ)
    (hk : Measurable (fun z : ℝ × ℝ => k z.1 z.2))
    (hb : ∀ v u, |k v u| ≤ M)
    (hm : Measurable h) (hi : Integrable h μh) :
    (∫ v, cellDefect ν (k v)*h v ∂μh) =
      cellDefect ν (integratedKernel k h) := by
  letI : SigmaFinite μh := by
    unfold μh
    infer_instance
  have hprod : Integrable (fun z : ℝ × ℝ => k z.1 z.2*h z.1) (μh.prod ν) := by
    apply (hi.norm.mul_prod (integrable_const M : Integrable (fun _ : ℝ => M) ν)).mono'
      (hk.mul (hm.comp measurable_fst)).aestronglyMeasurable
    filter_upwards [] with z
    rw [norm_mul,Real.norm_eq_abs (k z.1 z.2)]
    calc
      _ ≤ M*‖h z.1‖ := mul_le_mul_of_nonneg_right (hb _ _) (norm_nonneg _)
      _ = ‖h z.1‖*M := mul_comm _ _
  have hfirst : Integrable (fun v => k v (mean ν)*h v) μh := by
    apply (hi.norm.const_mul M).mono'
      ((hk.comp (measurable_id.prodMk measurable_const)).mul hm).aestronglyMeasurable
    exact Eventually.of_forall (fun v => by
      change ‖k v (mean ν)*h v‖ ≤ M*‖h v‖
      rw [norm_mul,Real.norm_eq_abs (k v (mean ν))]
      exact mul_le_mul_of_nonneg_right (hb _ _) (norm_nonneg _))
  have hsecond : Integrable (fun v => (∫ u, k v u ∂ν)*h v) μh := by
    simpa only [integral_mul_const] using hprod.integral_prod_left
  have hswap : (∫ v, (∫ u, k v u ∂ν)*h v ∂μh) =
      ∫ u, (∫ v, k v u*h v ∂μh) ∂ν := by
    simpa only [integral_mul_const] using
      (integral_integral_swap (f := fun v u => k v u*h v) hprod)
  simp only [cellDefect,integratedKernel,sub_mul]
  rw [integral_sub hfirst hsecond,hswap]

variable {J X : Type*}

-- The endpoint-continuity input is precisely the stated continuity of
-- the kernel in its input coordinate on the half-line.
def InputContinuous (K : KernelInputs J) : Prop :=
  ∀ i j, ∀ᵐ v ∂μh, ContinuousOn (K.k i j v) (Ici (0:ℝ))

theorem cell_pairing_identity (A : DensityBand J X) (K : KernelInputs J)
    (f : X) (i j : J) (n : ℕ) (h : ℝ → ℝ) (hm : Measurable h)
    (hi : Integrable h μh) (R : ℝ) (hR : 0 ≤ R)
    (hr : boundary (A.p f j) (n+1) ≤ R) :
    (∫ v, term A K f i v (j,n)*h v ∂μh) =
      response A f j n
        (integratedKernel (cutKernel (K.k i j) R (windowBound K.C R)) h) := by
  let c := quantileCell (A.p f j) (A.local_rec f j) n
  let k := cutKernel (K.k i j) R (windowBound K.C R)
  have hCp : 0 ≤ K.C := K.C_pos.le
  have hM : 0 ≤ windowBound K.C R := by unfold windowBound; positivity
  calc
    _ = ∫ v, cellDefect c.measure (k v)*h v ∂μh := by
      apply integral_congr_ae
      filter_upwards [K.slice_good i j] with v hv
      have he := cellDefect_eq_cut c (K.k i j) (K.k1 i j) (K.k2 i j)
        K.C R v K.C_pos.le hR (boundary_spec (A.p f j) n).1 hr
        (K.joint i j) hv.1 hv.2.1 hv.2.2
      change signedIntegral (cellSigned c) (K.k i j v)*h v =
        cellDefect c.measure (k v)*h v
      rw [signed_integral_eq_defect,he]
    _ = cellDefect c.measure (integratedKernel k h) :=
      bounded_kernel_pairing c.measure k h (windowBound K.C R)
        (cutKernel_measurable _ _ _ (K.joint i j))
        (fun v u => cutKernel_bound _ _ _ _ _ hM) hm hi
    _ = _ := (signed_integral_eq_defect c (integratedKernel k h)).symm

set_option maxHeartbeats 1200000 in
theorem cell_pairing_continuous [TopologicalSpace X]
    (A : DensityBand J X) (K : KernelInputs J)
    (hA : BandTestsContinuous A) (hK : InputContinuous K)
    (i j : J) (n : ℕ) (h : ℝ → ℝ) (hm : Measurable h)
    (hi : Integrable h μh) :
    Continuous (fun f : X => ∫ v, term A K f i v (j,n)*h v ∂μh) := by
  rw [continuous_iff_continuousAt]
  intro f0
  let R := boundary (A.p f0 j) (n+1)+1
  have hR : 0 ≤ R := by dsimp [R]; linarith [(boundary_spec (A.p f0 j) (n+1)).1]
  let k := cutKernel (K.k i j) R (windowBound K.C R)
  let G := integratedKernel k h
  have hCp : 0 ≤ K.C := K.C_pos.le
  have hM : 0 ≤ windowBound K.C R := by unfold windowBound; positivity
  have hGc : Continuous G := by
    apply integratedKernel_continuous k h (windowBound K.C R)
      (cutKernel_measurable _ _ _ (K.joint i j)) _ (fun v u => cutKernel_bound _ _ _ _ _ hM) hm hi
    filter_upwards [hK i j] with v hv
    exact cutKernel_slice_continuous _ _ _ _ hR hv
  have ht : LocalTestConvergenceFilter (𝓝 f0) (fun f => A.p f j) (A.p f0 j) :=
    fun g hg u hu => (hA j g hg u hu).continuousAt.tendsto
  have hq := boundary_tendsto_filter (𝓝 f0) (fun f => A.p f j) (A.p f0 j)
    (fun u hu => local_tests_cumulative_filter (𝓝 f0) (fun f => A.p f j)
      (A.p f0 j) ht u hu) (n+1)
  have hnear : ∀ᶠ f in 𝓝 f0, boundary (A.p f j) (n+1) ≤ R := by
    filter_upwards [Metric.tendsto_nhds.mp hq 1 (by norm_num)] with f hf
    rw [Real.dist_eq] at hf
    dsimp [R]
    linarith [(abs_lt.mp hf).2]
  have hresp : Tendsto (fun f => response A f j n G) (𝓝 f0)
      (𝓝 (response A f0 j n G)) :=
    signed_cell_tendsto_filter (𝓝 f0) (fun f => A.p f j) (A.p f0 j)
      (fun f => A.local_rec f j) (A.local_rec f0 j) (A.q j) (A.upper_local j)
      (fun f L _ => band_local_dom A f j L) ht G hGc n
  have he0 : (∫ v, term A K f0 i v (j,n)*h v ∂μh) = response A f0 j n G :=
    cell_pairing_identity A K f0 i j n h hm hi R hR (by dsimp [R]; linarith)
  have he : (fun f => ∫ v, term A K f i v (j,n)*h v ∂μh) =ᶠ[𝓝 f0]
      (fun f => response A f j n G) := by
    filter_upwards [hnear] with f hf
    exact cell_pairing_identity A K f i j n h hm hi R hR hf
  change Tendsto (fun f => ∫ v, term A K f i v (j,n)*h v ∂μh) (𝓝 f0)
    (𝓝 (∫ v, term A K f0 i v (j,n)*h v ∂μh))
  rw [he0]
  exact (tendsto_congr' he).mpr hresp

theorem term_pair_integrable [Countable J] (A : DensityBand J X)
    (K : KernelInputs J) (f : X) (i : J) (a : J × ℕ)
    (h : ℝ → ℝ) (hi : Integrable h μh) :
    Integrable (fun v => term A K f i v a*h v) μh := by
  apply (hi.norm.const_mul ((K.C/8)*widths A f a.1 a.2)).mono'
    ((term_measurable A K f i a).aestronglyMeasurable.mul hi.aestronglyMeasurable)
  filter_upwards [common_good K i] with v hv
  change ‖term A K f i v a*h v‖ ≤ (K.C/8)*widths A f a.1 a.2*‖h v‖
  rw [norm_mul,Real.norm_eq_abs (term A K f i v a)]
  exact mul_le_mul_of_nonneg_right (term_bound A K f i v hv a) (norm_nonneg _)

def fullPairing (A : DensityBand J X) (K : KernelInputs J)
    (i : J) (h : ℝ → ℝ) (f : X) : ℝ :=
  ∫ v, Phi A K f i v*h v ∂μh

def finitePairing (A : DensityBand J X) (K : KernelInputs J)
    (i : J) (h : ℝ → ℝ) (S : Finset (J × ℕ)) (f : X) : ℝ :=
  ∑ a ∈ S, ∫ v, term A K f i v a*h v ∂μh

-- Uniform approximation of scalar pairings is a consequence of the
-- proved response tail theorem, not an independent continuity premise.
theorem uniform_pairing_approx [Countable J] (A : DensityBand J X)
    (K : KernelInputs J) (hb : epsilon A K ≤ 1)
    (i : J) (h : ℝ → ℝ) (hi : Integrable h μh) (η : ℝ) (hη : 0 < η) :
    ∃ S : Finset (J × ℕ), ∀ f : X,
      |fullPairing A K i h f-finitePairing A K i h S f|
        ≤ (η/2)*(∫ v, ‖h v‖ ∂μh) := by
  classical
  obtain ⟨S,hS⟩ := uniform_retained_error A K η hη
  refine ⟨S,?_⟩
  intro f
  have hp : Integrable (fun v => Phi A K f i v*h v) μh :=
    bounded_mul_integrable μh (Phi A K f i) h
      (Phi_aemeasurable A K f i).aestronglyMeasurable
      ((Phi_bound A K i).mono (fun v hv => (hv f).trans hb)) hi
  have hfin : Integrable (fun v => (∑ a ∈ S, term A K f i v a)*h v) μh := by
    simp_rw [Finset.sum_mul]
    exact integrable_finset_sum S (fun a _ => term_pair_integrable A K f i a h hi)
  have he : (∫ v, (∑ a ∈ S, term A K f i v a)*h v ∂μh) =
      finitePairing A K i h S f := by
    simp_rw [Finset.sum_mul]
    exact integral_finset_sum S (fun a _ => term_pair_integrable A K f i a h hi)
  unfold fullPairing
  rw [← he,← integral_sub hp hfin]
  have hnorm := norm_integral_le_of_norm_le
    (f := fun v => Phi A K f i v*h v-(∑ a ∈ S, term A K f i v a)*h v)
    (hi.norm.const_mul (η/2)) (by
      filter_upwards [hS i] with v hv
      rw [← sub_mul,norm_mul,Real.norm_eq_abs (Phi A K f i v-∑ a ∈ S, term A K f i v a)]
      exact mul_le_mul_of_nonneg_right (hv f) (norm_nonneg _))
  rw [Real.norm_eq_abs,integral_const_mul] at hnorm
  exact hnorm

set_option maxHeartbeats 1200000 in
theorem fullPairing_continuous [Countable J] [TopologicalSpace X]
    (A : DensityBand J X) (K : KernelInputs J) (hb : epsilon A K ≤ 1)
    (hA : BandTestsContinuous A) (hK : InputContinuous K)
    (i : J) (h : ℝ → ℝ) (hm : Measurable h) (hi : Integrable h μh) :
    Continuous (fullPairing A K i h) := by
  classical
  rw [continuous_iff_continuousAt]
  intro f0
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let H := ∫ v, ‖h v‖ ∂μh
  have hH : 0 ≤ H := integral_nonneg (fun _ => norm_nonneg _)
  let η := ε/(3*(H+1))
  have hden : 0 < 3*(H+1) := by linarith
  have hη : 0 < η := div_pos hε hden
  have hprod : η*(3*(H+1)) = ε := div_mul_cancel₀ _ (ne_of_gt hden)
  have hsmall : (η/2)*H ≤ ε/6 := by nlinarith only [hprod,hη.le]
  obtain ⟨S,hS⟩ := uniform_pairing_approx A K hb i h hi η hη
  let P := finitePairing A K i h S
  have ht : Tendsto P (𝓝 f0) (𝓝 (P f0)) := by
    apply finite_sum_tendsto (𝓝 f0)
      (fun f a => ∫ v, term A K f i v a*h v ∂μh)
      (fun a => ∫ v, term A K f0 i v a*h v ∂μh) S
    intro a _
    exact (cell_pairing_continuous A K hA hK i a.1 a.2 h hm hi).continuousAt.tendsto
  filter_upwards [Metric.tendsto_nhds.mp ht (ε/3) (by linarith)] with f hf
  rw [Real.dist_eq] at hf ⊢
  have h1 : |fullPairing A K i h f-P f| ≤ ε/6 := (hS f).trans hsmall
  have h2 : |P f0-fullPairing A K i h f0| ≤ ε/6 := by
    rw [abs_sub_comm]
    exact (hS f0).trans hsmall
  calc
    _ = |(fullPairing A K i h f-P f)+
        ((P f-P f0)+(P f0-fullPairing A K i h f0))| := by congr 1; ring
    _ ≤ |fullPairing A K i h f-P f|+
        |(P f-P f0)+(P f0-fullPairing A K i h f0)| := abs_add_le _ _
    _ ≤ |fullPairing A K i h f-P f|+
        (|P f-P f0|+|P f0-fullPairing A K i h f0|) :=
      add_le_add_left (abs_add_le _ _) _
    _ < ε := by linarith only [h1,h2,hf,hε]

-- The actual M03 weak-dual map, with only the inherited density tests.
theorem barycentricMap_continuous [Countable J] (A : DensityBand J (Domain J))
    (K : KernelInputs J) (hb : epsilon A K ≤ 1)
    (hA : BandTestsContinuous A) (hK : InputContinuous K) :
    Continuous (barycentricMap A K hb) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply WeakDual.continuous_of_continuous_eval
  intro g
  have hg : Integrable (fun v => g v) μh :=
    memLp_one_iff_integrable.mp (Lp.memLp g)
  let h := hg.aemeasurable.mk (fun v => g v)
  have hm : Measurable h := hg.aemeasurable.measurable_mk
  have he : (fun v => g v) =ᵐ[μh] h := hg.aemeasurable.ae_eq_mk
  have hi : Integrable h μh := hg.congr he
  have hc := fullPairing_continuous A K hb hA hK i h hm hi
  have hEq (f : Domain J) : (barycentricMap A K hb f).val i g =
      fullPairing A K i h f := by
    rw [barycentricMap_eval]
    unfold fullPairing
    apply integral_congr_ae
    filter_upwards [he] with v hv
    rw [hv]
  change Continuous (fun f : Domain J => (barycentricMap A K hb f).val i g)
  simp_rw [hEq]
  exact hc

theorem actual_barycentricMap_continuous [Countable J]
    (B : BandInput J) (hrep : L1Representation) (K : KernelInputs J)
    (hb : epsilon (actualBand B hrep) K ≤ 1) (hK : InputContinuous K) :
    Continuous (barycentricMap (actualBand B hrep) K hb) :=
  barycentricMap_continuous _ K hb (actual_band_tests B hrep) hK

end
end MacM.ST.M04

namespace MacM.ST.M05
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal
open Wariorge.CellResponse Wariorge.Quantile Wariorge.QuantilePopulation
  Wariorge.UniformGlobalResponse Wariorge.WeakStarFixedPoint
open MacM.ST.M02 MacM.ST.M03 MacM.ST.M04

variable {J : Type*}

theorem weakDual_locallyConvex : LocallyConvexSpace ℝ WD := by
  change LocallyConvexSpace ℝ (WeakBilin (topDualPairing ℝ Predual))
  exact WeakBilin.locallyConvexSpace

theorem ambient_conditions (J : Type*) :
    T2Space (J → WD) ∧ IsTopologicalAddGroup (J → WD) ∧
      ContinuousSMul ℝ (J → WD) ∧ LocallyConvexSpace ℝ (J → WD) := by
  letI : LocallyConvexSpace ℝ WD := weakDual_locallyConvex
  exact ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩

-- The selected representative of each weak dual functional is faithful.
-- The representation existence theorem remains explicit, not an axiom.
theorem normalized_rep_unique (hrep : L1Representation) (f : Domain J)
    (j : J) (r : ℝ → ℝ) (hm : Measurable r)
    (hb : ∀ᵐ u ∂μh, |r u| ≤ 1)
    (hp : ∀ h : Predual, f.val j h = ∫ u, r u*h u ∂μh) :
    r =ᵐ[μh] normalized hrep f j := by
  have hn := normalized_spec hrep f j
  exact pairing_rep_unique r (normalized hrep f j) hm hn.1 hb hn.2.1
    (fun h => (hp h).symm.trans (hn.2.2 h))

def p (P : DensityInputs J) (hrep : L1Representation)
    (f : Domain J) (j : J) : HalfLineDensity :=
  (actualDensityBand P hrep).p f j

theorem actual_density_formula (P : DensityInputs J) (hrep : L1Representation)
    (f : Domain J) (j : J) (u : ℝ) :
    (p P hrep f j).p u = P.p0 j u+P.W j u*normalized hrep f j u := rfl

theorem actual_cells (P : DensityInputs J) (hrep : L1Representation)
    (f : Domain J) (j : J) (n : ℕ) :
    (∃! u : ℝ, 0 ≤ u ∧ cumulative (p P hrep f j).p u = (n : ℝ)) ∧
    (∫ u in cell (p P hrep f j) n, (p P hrep f j).p u ∂volume) = 1 ∧
    center (p P hrep f j) n ∈ cell (p P hrep f j) n := by
  exact ⟨quantile_exists_unique _ (n : ℝ) (Nat.cast_nonneg n),
    cell_mass _ n,center_in_cell _ ((actualDensityBand P hrep).local_rec f j) n⟩

-- Actual manuscript definition, with half-open cells and no abstract
-- response operator in its statement.
def actualTerm (P : DensityInputs J) (hrep : L1Representation)
    (K : KernelInputs J) (f : Domain J) (i : J) (v : ℝ) (a : J × ℕ) : ℝ :=
  directResponse (p P hrep f a.1) a.2 (K.k i a.1 v)

def actualPhi (P : DensityInputs J) (hrep : L1Representation)
    (K : KernelInputs J) (f : Domain J) (i : J) (v : ℝ) : ℝ :=
  ∑' a : J × ℕ, actualTerm P hrep K f i v a

theorem actualTerm_eq (P : DensityInputs J) (hrep : L1Representation)
    (K : KernelInputs J) (f : Domain J) (i : J) (v : ℝ) (a : J × ℕ) :
    actualTerm P hrep K f i v a = term (actualDensityBand P hrep) K f i v a :=
  (response_formula (actualDensityBand P hrep) f a.1 a.2 (K.k i a.1 v)).symm

theorem actualPhi_eq (P : DensityInputs J) (hrep : L1Representation)
    (K : KernelInputs J) (f : Domain J) (i : J) (v : ℝ) :
    actualPhi P hrep K f i v = Phi (actualDensityBand P hrep) K f i v := by
  apply tsum_congr
  intro a
  exact actualTerm_eq P hrep K f i v a

theorem exact_epsilon (P : DensityInputs J) (hrep : L1Representation)
    (K : KernelInputs J) :
    epsilon (actualDensityBand P hrep) K = (K.C/8)*totalCost P := by
  unfold epsilon
  rw [exact_budget]

def actualMap [Countable J] (P : DensityInputs J) (hrep : L1Representation)
    (K : KernelInputs J) (hb : (K.C/8)*totalCost P ≤ 1) : Domain J → Domain J :=
  barycentricMap (actualDensityBand P hrep) K
    ((exact_epsilon P hrep K).trans_le hb)

theorem actualMap_eval [Countable J] (P : DensityInputs J) (hrep : L1Representation)
    (K : KernelInputs J) (hb : (K.C/8)*totalCost P ≤ 1)
    (f : Domain J) (i : J) (h : Predual) :
    (actualMap P hrep K hb f).val i h = ∫ v, actualPhi P hrep K f i v*h v ∂μh := by
  change (barycentricMap (actualDensityBand P hrep) K
    ((exact_epsilon P hrep K).trans_le hb) f).val i h = _
  rw [barycentricMap_eval]
  apply integral_congr_ae
  filter_upwards [] with v
  rw [actualPhi_eq]

theorem actual_absolute_budget [Countable J] (P : DensityInputs J)
    (hrep : L1Representation) (K : KernelInputs J) (i : J) :
    ∀ᵐ v ∂μh, ∀ f : Domain J,
      Summable (fun a => |actualTerm P hrep K f i v a|) ∧
      (∑' a, |actualTerm P hrep K f i v a|) ≤ (K.C/8)*totalCost P := by
  filter_upwards [absolute_budget (actualDensityBand P hrep) K i] with v hv
  intro f
  simp only [actualTerm_eq]
  exact ⟨(hv f).1,(hv f).2.trans (le_of_eq (exact_epsilon P hrep K))⟩

theorem actualPhi_aemeasurable [Countable J] (P : DensityInputs J)
    (hrep : L1Representation) (K : KernelInputs J) (f : Domain J) (i : J) :
    AEMeasurable (actualPhi P hrep K f i) μh := by
  have he : actualPhi P hrep K f i = Phi (actualDensityBand P hrep) K f i :=
    funext (actualPhi_eq P hrep K f i)
  rw [he]
  exact Phi_aemeasurable _ K f i

theorem actualPhi_bound [Countable J] (P : DensityInputs J)
    (hrep : L1Representation) (K : KernelInputs J) (i : J) :
    ∀ᵐ v ∂μh, ∀ f : Domain J,
      |actualPhi P hrep K f i v| ≤ (K.C/8)*totalCost P := by
  filter_upwards [Phi_bound (actualDensityBand P hrep) K i] with v hv
  intro f
  rw [actualPhi_eq,← exact_epsilon P hrep K]
  exact hv f

theorem actual_uniform_tail [Countable J] [DecidableEq J] (P : DensityInputs J)
    (hrep : L1Representation) (K : KernelInputs J) (η : ℝ) (hη : 0 < η) :
    ∃ S : Finset (J × ℕ), ∀ i : J, ∀ᵐ v ∂μh, ∀ f : Domain J,
      Summable (fun a => if a ∈ S then 0 else |actualTerm P hrep K f i v a|) ∧
      (∑' a, if a ∈ S then 0 else |actualTerm P hrep K f i v a|) ≤ η/2 := by
  simpa only [actualTerm_eq] using
    uniform_absolute_tail (actualDensityBand P hrep) K η hη

theorem actualMap_continuous [Countable J] (P : DensityInputs J)
    (hrep : L1Representation) (K : KernelInputs J)
    (hb : (K.C/8)*totalCost P ≤ 1) (hK : InputContinuous K) :
    Continuous (actualMap P hrep K hb) :=
  actual_barycentricMap_continuous (toBandInput P) hrep K
    ((exact_epsilon P hrep K).trans_le hb) hK

-- TERMINAL STATEMENT. No fixed-point invocation or conclusion.
-- The subtype-valued map is a self-map by construction. Its displayed
-- pairing identity determines the manuscript map, and the a.e. bounds
-- explicitly certify well-definedness and the unit-band inequality.
theorem barycentric_ST_conditions [Countable J] [Nonempty J]
    (P : DensityInputs J) (K : KernelInputs J) (hrep : L1Representation)
    (hb : (K.C/8)*totalCost P ≤ 1) (hK : InputContinuous K) :
    (T2Space (J → WD) ∧ IsTopologicalAddGroup (J → WD) ∧
      ContinuousSMul ℝ (J → WD) ∧ LocallyConvexSpace ℝ (J → WD)) ∧
    (domainSet J).Nonempty ∧ IsCompact (domainSet J) ∧ Convex ℝ (domainSet J) ∧
    Continuous (actualMap P hrep K hb) ∧
    (∀ f : Domain J, ∀ j : J, ∀ n : ℕ,
      (∃! u : ℝ, 0 ≤ u ∧ cumulative (p P hrep f j).p u = (n : ℝ)) ∧
      (∫ u in cell (p P hrep f j) n, (p P hrep f j).p u ∂volume) = 1 ∧
      center (p P hrep f j) n ∈ cell (p P hrep f j) n) ∧
    (∀ i : J, ∀ᵐ v ∂μh, ∀ f : Domain J,
      Summable (fun a => |actualTerm P hrep K f i v a|) ∧
      (∑' a, |actualTerm P hrep K f i v a|) ≤ (K.C/8)*totalCost P) ∧
    (∀ f : Domain J, ∀ i : J, AEMeasurable (actualPhi P hrep K f i) μh) ∧
    (∀ i : J, ∀ᵐ v ∂μh, ∀ f : Domain J, |actualPhi P hrep K f i v| ≤ 1) ∧
    (∀ f : Domain J, ∀ i : J, ∀ h : Predual,
      (actualMap P hrep K hb f).val i h = ∫ v, actualPhi P hrep K f i v*h v ∂μh) := by
  refine ⟨ambient_conditions J,domain_nonempty J,domain_compact J,domain_convex J,
    actualMap_continuous P hrep K hb hK,actual_cells P hrep,
    actual_absolute_budget P hrep K,actualPhi_aemeasurable P hrep K,?_,
    actualMap_eval P hrep K hb⟩
  intro i
  filter_upwards [actualPhi_bound P hrep K i] with v hv
  intro f
  exact (hv f).trans hb

end
end MacM.ST.M05

namespace MacM.EMB.C01
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal
open Wariorge.CellMeasure Wariorge.CellTaylor Wariorge.ReciprocalWidth
  Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.InfiniteCellAssembly
  Wariorge.WeakStarFixedPoint

-- I.1: no positive essential lower bound on compact intervals.
def weakDensity (p : ℝ → ℝ)
    (hp : ∀ R : ℝ, 0 ≤ R → IntegrableOn p (Icc 0 R) volume)
    (hpos : ∀ᵐ x ∂μh, 0 < p x)
    (hi : IntegrableOn (fun x => (p x)⁻¹) (Ici 0) volume) : HalfLineDensity where
  p := p
  local_integrable := hp
  local_positive := fun R _ => ae_mono (local_measure_le R) hpos
  unbounded := MacM.ST.M02.unbounded_from_reciprocal p hp hpos hi

theorem reciprocal_from_lower (p L : ℝ → ℝ) (hp : Measurable p)
    (hL : IntegrableOn (fun x => (L x)⁻¹) (Ici 0) volume)
    (hb : ∀ᵐ x ∂μh, 0 < L x ∧ L x ≤ p x) :
    IntegrableOn (fun x => (p x)⁻¹) (Ici 0) volume := by
  apply hL.mono' hp.inv.aestronglyMeasurable
  filter_upwards [hb] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (hx.1.trans_le hx.2).le)]
  simpa only [one_div] using one_div_le_one_div_of_le hx.1 hx.2

def inverse (P : HalfLineDensity) (s : ℝ) : ℝ :=
  if hs : 0 ≤ s then Classical.choose (quantile_exists_unique P s hs).exists else 0

theorem inverse_spec (P : HalfLineDensity) (s : ℝ) (hs : 0 ≤ s) :
    0 ≤ inverse P s ∧ cumulative P.p (inverse P s) = s := by
  unfold inverse
  rw [dif_pos hs]
  exact Classical.choose_spec (quantile_exists_unique P s hs).exists

theorem inverse_boundary (P : HalfLineDensity) (n : ℕ) :
    inverse P (n : ℝ) = boundary P n := by
  apply (cumulative_strictMonoOn P).injOn
    (inverse_spec P _ (Nat.cast_nonneg n)).1 (boundary_spec P n).1
  rw [(inverse_spec P _ (Nat.cast_nonneg n)).2,(boundary_spec P n).2]

theorem inverse_mono (P : HalfLineDensity) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    inverse P s ≤ inverse P t := by
  have ht := hs.trans hst
  by_contra! h
  have hh := cumulative_strictMonoOn P (inverse_spec P t ht).1
    (inverse_spec P s hs).1 h
  rw [(inverse_spec P t ht).2,(inverse_spec P s hs).2] at hh
  exact (not_lt_of_ge hst) hh


-- Tower P. VI: transport geometry, first experimental checkpoint.
-- Inherits Tower V's inverse construction and Ruixiang Xu's corrected P20 scope.
theorem tp06_inverse_le_iff (P : HalfLineDensity) (s u : ℝ)
    (hs : 0 ≤ s) (hu : 0 ≤ u) :
    inverse P s ≤ u ↔ s ≤ cumulative P.p u := by
  constructor
  · intro h
    have hm := (cumulative_strictMonoOn P).monotoneOn
      (show inverse P s ∈ Ici (0 : ℝ) from (inverse_spec P s hs).1)
      (show u ∈ Ici (0 : ℝ) from hu) h
    simpa only [(inverse_spec P s hs).2] using hm
  · intro h
    by_contra! hn
    have hm := cumulative_strictMonoOn P
      (show u ∈ Ici (0 : ℝ) from hu)
      (show inverse P s ∈ Ici (0 : ℝ) from (inverse_spec P s hs).1) hn
    rw [(inverse_spec P s hs).2] at hm
    exact (not_lt_of_ge h) hm

theorem tp06_inverse_monotone (P : HalfLineDensity) : Monotone (inverse P) := by
  intro s t hst
  by_cases hs : 0 ≤ s
  · exact inverse_mono P s t hs hst
  · rw [inverse, dif_neg hs]
    by_cases ht : 0 ≤ t
    · exact (inverse_spec P t ht).1
    · rw [inverse, dif_neg ht]

theorem tp06_inverse_measurable (P : HalfLineDensity) : Measurable (inverse P) :=
  (tp06_inverse_monotone P).measurable

theorem tp06_preimage_Iic (P : HalfLineDensity) (a b u : ℝ)
    (ha : 0 ≤ a) (hu : 0 ≤ u) :
    Icc a b ∩ inverse P ⁻¹' Iic u =
      Icc a (min b (cumulative P.p u)) := by
  ext s
  constructor
  · rintro ⟨⟨has, hsb⟩, hsu⟩
    exact ⟨has, le_min hsb ((tp06_inverse_le_iff P s u (ha.trans has) hu).mp hsu)⟩
  · intro h
    exact ⟨⟨h.1, (le_min_iff.mp h.2).1⟩,
      (tp06_inverse_le_iff P s u (ha.trans h.1) hu).mpr (le_min_iff.mp h.2).2⟩

-- TP06 R02: finite transport distribution and integrability under the map.
theorem tp06_map_Iic (P : HalfLineDensity) (a b u : ℝ)
    (ha : 0 ≤ a) (hu : 0 ≤ u) :
    Measure.map (inverse P) (volume.restrict (Icc a b)) (Iic u) =
      ENNReal.ofReal (min b (cumulative P.p u) - a) := by
  rw [Measure.map_apply (tp06_inverse_measurable P) measurableSet_Iic,
    Measure.restrict_apply ((tp06_inverse_measurable P) measurableSet_Iic),
    inter_comm, tp06_preimage_Iic P a b u ha hu, Real.volume_Icc]

theorem tp06_map_integrable_iff (P : HalfLineDensity) (a b : ℝ)
    (g : ℝ → ℝ) (hg : Measurable g) :
    Integrable g (Measure.map (inverse P) (volume.restrict (Icc a b))) ↔
      IntegrableOn (fun s => g (inverse P s)) (Icc a b) volume := by
  exact integrable_map_measure hg.aestronglyMeasurable
    (tp06_inverse_measurable P).aemeasurable

-- R03: density-weighted distribution, including the zero-mass cases.
theorem tp06_density_Iic (P : HalfLineDensity) (l r u : ℝ)
    (hl : 0 ≤ l) (hlr : l ≤ r) :
    ((volume.restrict (Icc l r)).withDensity
      (fun x => ENNReal.ofReal (P.p x))) (Iic u) =
      ENNReal.ofReal (cumulative P.p (max l (min r u)) - cumulative P.p l) := by
  rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  by_cases h : u < l
  · have he : Iic u ∩ Icc l r = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false]
      intro hx
      exact (not_le_of_gt h) (hx.2.1.trans hx.1)
    rw [he]
    simp [max_eq_left (le_trans (min_le_right r u) h.le)]
  · have hlu : l ≤ u := le_of_not_gt h
    have hm : l ≤ min r u := le_min hlr hlu
    have he : Iic u ∩ Icc l r = Icc l (min r u) := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]
      tauto
    rw [he, max_eq_right hm, cumulative_difference P l (min r u) hl hm]
    exact (ofReal_integral_eq_lintegral_ofReal
      (local_integrable_cell P l (min r u) hl hm)
      (by
        filter_upwards [local_positive_cell P l (min r u) hl hm] with x hx
        exact hx.le)).symm

theorem tp06_transport (P : HalfLineDensity) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    Measure.map (inverse P) (volume.restrict (Icc a b)) =
      (volume.restrict (Icc (inverse P a) (inverse P b))).withDensity
        (fun x => ENNReal.ofReal (P.p x)) := by
  have hb := ha.trans hab
  have hl := (inverse_spec P a ha).1
  have hr := (inverse_spec P b hb).1
  have hlr := inverse_mono P a b ha hab
  apply Measure.ext_of_Iic
  intro u
  rw [tp06_density_Iic P _ _ u hl hlr]
  by_cases hu : 0 ≤ u
  · rw [tp06_map_Iic P a b u ha hu]
    have hmono := (cumulative_strictMonoOn P).monotoneOn
    have hmin : cumulative P.p (min (inverse P b) u) =
        min b (cumulative P.p u) := by
      rcases le_total (inverse P b) u with h | h
      · rw [min_eq_left h, (inverse_spec P b hb).2,
          min_eq_left (by simpa only [(inverse_spec P b hb).2] using hmono hr hu h)]
      · rw [min_eq_right h, min_eq_right (by simpa only [(inverse_spec P b hb).2] using hmono hu hr h)]
    have hmax : cumulative P.p (max (inverse P a) (min (inverse P b) u)) =
        max a (min b (cumulative P.p u)) := by
      rcases le_total (inverse P a) (min (inverse P b) u) with h | h
      · rw [max_eq_right h, hmin, max_eq_right (by
          simpa only [(inverse_spec P a ha).2, hmin] using hmono hl (le_min hr hu) h)]
      · rw [max_eq_left h, (inverse_spec P a ha).2, max_eq_left (by
          simpa only [(inverse_spec P a ha).2, hmin] using hmono (le_min hr hu) hl h)]
    rw [hmax, (inverse_spec P a ha).2]
    rcases le_total a (min b (cumulative P.p u)) with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, sub_self, ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr h)]
  · have hneg : u < 0 := lt_of_not_ge hu
    have he : inverse P ⁻¹' Iic u ∩ Icc a b = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false]
      intro hx
      exact (not_le_of_gt hneg) ((inverse_spec P x (ha.trans hx.2.1)).1.trans hx.1)
    rw [Measure.map_apply (tp06_inverse_measurable P) measurableSet_Iic,
      Measure.restrict_apply ((tp06_inverse_measurable P) measurableSet_Iic), he]
    simp [max_eq_left ((min_le_right (inverse P b) u).trans (hneg.le.trans hl))]

private theorem inverse_lower_of_cumulative_le (P : HalfLineDensity)
    (t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hh : cumulative P.p u ≤ t) :
    u ≤ inverse P t := by
  by_contra! hbad
  have hstrict := cumulative_strictMonoOn P
    (show inverse P t ∈ Ici (0 : ℝ) from (inverse_spec P t ht).1)
    (show u ∈ Ici (0 : ℝ) from hu) hbad
  rw [(inverse_spec P t ht).2] at hstrict
  exact (not_lt_of_ge hh) hstrict

private theorem inverse_upper_of_le_cumulative (P : HalfLineDensity)
    (t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hh : t ≤ cumulative P.p u) :
    inverse P t ≤ u := by
  by_contra! hbad
  have hstrict := cumulative_strictMonoOn P
    (show u ∈ Ici (0 : ℝ) from hu)
    (show inverse P t ∈ Ici (0 : ℝ) from (inverse_spec P t ht).1) hbad
  rw [(inverse_spec P t ht).2] at hstrict
  exact (not_lt_of_ge hh) hstrict

private theorem inverse_error_of_brackets (P Q : HalfLineDensity)
    (t l r : ℝ) (ht : 0 ≤ t) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hpl : cumulative P.p l ≤ t) (hpr : t ≤ cumulative P.p r)
    (hql : cumulative Q.p l ≤ t) (hqr : t ≤ cumulative Q.p r) :
    |inverse P t - inverse Q t| ≤ r - l := by
  have hPlo := inverse_lower_of_cumulative_le P t l ht hl hpl
  have hPhi := inverse_upper_of_le_cumulative P t r ht hr hpr
  have hQlo := inverse_lower_of_cumulative_le Q t l ht hl hql
  have hQhi := inverse_upper_of_le_cumulative Q t r ht hr hqr
  rw [abs_le]
  constructor <;> linarith

private theorem inverse_eventually_local (P : ℕ → HalfLineDensity)
    (Q : HalfLineDensity)
    (h : ∀ u : ℝ, 0 ≤ u → Tendsto (fun m => cumulative (P m).p u)
      atTop (𝓝 (cumulative Q.p u)))
    (s e : ℝ) (hs : 0 ≤ s) (he : 0 < e) :
    ∃ U : Set ℝ, IsOpen U ∧ s ∈ U ∧
      (∀ᶠ m in atTop, ∀ t ∈ U, 0 ≤ t →
        |inverse (P m) t - inverse Q t| ≤ e) := by
  classical
  by_cases hs0 : s = 0
  · subst s
    let r : ℝ := e / 2
    have hr : 0 < r := by dsimp [r]; linarith
    have hQr : 0 < cumulative Q.p r := by
      have hh := cumulative_strictMonoOn Q
        (show (0 : ℝ) ∈ Ici 0 by simp)
        (show r ∈ Ici (0 : ℝ) from hr.le) hr
      rw [cumulative_zero] at hh
      exact hh
    let U : Set ℝ := Iio (cumulative Q.p r / 2)
    refine ⟨U, isOpen_Iio, ?_, ?_⟩
    · change (0 : ℝ) < cumulative Q.p r / 2
      linarith
    have hevent := Metric.tendsto_nhds.mp (h r hr.le)
      (cumulative Q.p r / 2) (by linarith)
    filter_upwards [hevent] with m hm
    intro t ht htn
    rw [Real.dist_eq] at hm
    have hPm : cumulative Q.p r / 2 < cumulative (P m).p r := by
      linarith [(abs_lt.mp hm).1]
    have hP0 : cumulative (P m).p 0 ≤ t := by
      rw [cumulative_zero]
      exact htn
    have hQ0 : cumulative Q.p 0 ≤ t := by
      rw [cumulative_zero]
      exact htn
    have hPr : t ≤ cumulative (P m).p r := by
      dsimp [U] at ht
      exact (le_of_lt ht).trans (le_of_lt hPm)
    have hQr' : t ≤ cumulative Q.p r := by
      change t < cumulative Q.p r / 2 at ht
      linarith
    have hb := inverse_error_of_brackets (P m) Q t 0 r
      htn (le_refl 0) hr.le hP0 hPr hQ0 hQr'
    dsimp [r] at hb
    linarith
  · have hsp : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    let x := inverse Q s
    have hx : 0 < x := by
      have hx0 := (inverse_spec Q s hs).1
      by_contra hbad
      have hle : x ≤ 0 := le_of_not_gt hbad
      have hxz : x = 0 := le_antisymm hle hx0
      have heq := (inverse_spec Q s hs).2
      change cumulative Q.p x = s at heq
      rw [hxz, cumulative_zero] at heq
      linarith
    let l := max 0 (x - e/2)
    let r := x + e/2
    have hl : 0 ≤ l := le_max_left _ _
    have hlx : l < x := max_lt hx (by linarith)
    have hxr : x < r := by dsimp [r]; linarith
    have hr : 0 ≤ r := hx.le.trans hxr.le
    have hwidth : r - l ≤ e := by
      have hh : x-e/2 ≤ l := le_max_right _ _
      dsimp [r]
      linarith
    have hxs : cumulative Q.p x = s := (inverse_spec Q s hs).2
    have hQl : cumulative Q.p l < s := by
      have hh := cumulative_strictMonoOn Q
        (show l ∈ Ici (0 : ℝ) from hl)
        (show x ∈ Ici (0 : ℝ) from hx.le) hlx
      rw [hxs] at hh
      exact hh
    have hQr : s < cumulative Q.p r := by
      have hh := cumulative_strictMonoOn Q
        (show x ∈ Ici (0 : ℝ) from hx.le)
        (show r ∈ Ici (0 : ℝ) from hr) hxr
      rw [hxs] at hh
      exact hh
    let a := (cumulative Q.p l + s) / 2
    let b := (cumulative Q.p r + s) / 2
    have hQla : cumulative Q.p l < a := by dsimp [a]; linarith
    have has : a < s := by dsimp [a]; linarith
    have hsb : s < b := by dsimp [b]; linarith
    have hbQr : b < cumulative Q.p r := by dsimp [b]; linarith
    let U : Set ℝ := Ioo a b
    refine ⟨U, isOpen_Ioo, ⟨has, hsb⟩, ?_⟩
    have heventL := Metric.tendsto_nhds.mp (h l hl)
      (a - cumulative Q.p l) (sub_pos.mpr hQla)
    have heventR := Metric.tendsto_nhds.mp (h r hr)
      (cumulative Q.p r - b) (sub_pos.mpr hbQr)
    filter_upwards [heventL, heventR] with m hmL hmR
    intro t ht htn
    rw [Real.dist_eq] at hmL hmR
    have hPl : cumulative (P m).p l < a := by
      linarith [(abs_lt.mp hmL).2]
    have hPr : b < cumulative (P m).p r := by
      linarith [(abs_lt.mp hmR).1]
    have hptl : cumulative (P m).p l ≤ t := (le_of_lt hPl).trans ht.1.le
    have hptr : t ≤ cumulative (P m).p r := ht.2.le.trans hPr.le
    have hqtl : cumulative Q.p l ≤ t := hQla.le.trans ht.1.le
    have hqtr : t ≤ cumulative Q.p r := ht.2.le.trans hbQr.le
    exact (inverse_error_of_brackets (P m) Q t l r
      htn hl hr hptl hptr hqtl hqtr).trans hwidth

theorem inverse_uniform_from_cumulative (P : ℕ → HalfLineDensity)
    (Q : HalfLineDensity)
    (h : ∀ u : ℝ, 0 ≤ u → Tendsto (fun m => cumulative (P m).p u)
      atTop (𝓝 (cumulative Q.p u))) :
    ∀ n : ℕ, ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ m ≥ N,
      ∀ s ∈ Icc (n : ℝ) ((n : ℝ)+1),
        |inverse (P m) s - inverse Q s| ≤ e := by
  classical
  intro n e he
  let K : Set ℝ := Icc (n : ℝ) ((n : ℝ)+1)
  have hK : IsCompact K := isCompact_Icc
  let V : K → Set ℝ := fun z =>
    Classical.choose (inverse_eventually_local P Q h z.1 e
      (le_trans (Nat.cast_nonneg n) z.2.1) he)
  have hV : ∀ z : K, IsOpen (V z) ∧ z.1 ∈ V z ∧
      (∀ᶠ m in atTop, ∀ t ∈ V z, 0 ≤ t →
        |inverse (P m) t - inverse Q t| ≤ e) := by
    intro z
    exact Classical.choose_spec (inverse_eventually_local P Q h z.1 e
      (le_trans (Nat.cast_nonneg n) z.2.1) he)
  obtain ⟨S,hS⟩ := hK.elim_finite_subcover V (fun z => (hV z).1) (by
    intro s hs
    exact Set.mem_iUnion.mpr ⟨⟨s,hs⟩,(hV ⟨s,hs⟩).2.1⟩)
  have hpoint : ∀ z : K, ∃ N : ℕ, ∀ m ≥ N, ∀ t ∈ V z,
      0 ≤ t → |inverse (P m) t - inverse Q t| ≤ e := by
    intro z
    exact Filter.eventually_atTop.mp (hV z).2.2
  choose N hN using hpoint
  refine ⟨S.sup N, ?_⟩
  intro m hm t ht
  obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (hS ht)
  obtain ⟨hzS,htV⟩ := Set.mem_iUnion.mp hz
  exact hN z m ((Finset.le_sup (f := N) hzS).trans hm) t htV
    (le_trans (Nat.cast_nonneg n) ht.1)

theorem inverse_holder_sq (P : HalfLineDensity)
    (hi : IntegrableOn (fun x => (P.p x)⁻¹) (Ici 0) volume)
    (hpos : ∀ᵐ x ∂μh, 0 < P.p x)
    (B2 : ℝ) (hB : (∫ x in Ici (0 : ℝ), (P.p x)⁻¹ ∂volume) ≤ B2)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    (inverse P t-inverse P s)^2 ≤ (t-s)*B2 := by
  let l := inverse P s
  let r := inverse P t
  have hl : 0 ≤ l := (inverse_spec P s hs).1
  have hlr : l ≤ r := inverse_mono P s t hs hst
  have hsub : Icc l r ⊆ Ici (0 : ℝ) := fun _ hx => hl.trans hx.1
  have hc := reciprocal_cauchy_schwarz ((volume : Measure ℝ).restrict (Icc l r))
    P.p (local_positive_cell P l r hl hlr) (local_integrable_cell P l r hl hlr)
    (hi.mono_set hsub)
  rw [volume_cell_width l r hlr] at hc
  change (r-l)^2 ≤ (∫ x in Icc l r, P.p x ∂volume)*
    (∫ x in Icc l r, (P.p x)⁻¹ ∂volume) at hc
  have hm := cumulative_difference P l r hl hlr
  change cumulative P.p (inverse P t)-cumulative P.p (inverse P s) = _ at hm
  rw [(inverse_spec P t (hs.trans hst)).2,(inverse_spec P s hs).2] at hm
  rw [← hm] at hc
  have hcost := integral_subset_nonneg (fun x => (P.p x)⁻¹)
    (Icc l r) (Ici 0) measurableSet_Icc measurableSet_Ici hsub hi
    (hpos.mono (fun _ hx => inv_nonneg.mpr hx.le))
  exact hc.trans (mul_le_mul_of_nonneg_left (hcost.trans hB) (sub_nonneg.mpr hst))

-- Supporting classical interfaces, not assumptions of the desired variance bound.
-- Substitution for integrable functions against p du, and inverse derivative a.e.
def Substitution (P : HalfLineDensity) : Prop :=
  ∀ (s t : ℝ), 0 ≤ s → s ≤ t → ∀ g : ℝ → ℝ,
    IntegrableOn (fun u => P.p u*g u) (Icc (inverse P s) (inverse P t)) volume →
    IntegrableOn (fun x => g (inverse P x)) (Icc s t) volume ∧
    (∫ x in Icc s t, g (inverse P x) ∂volume) =
      ∫ u in Icc (inverse P s) (inverse P t), P.p u*g u ∂volume

def InverseDerivative (P : HalfLineDensity) : Prop :=
  ∀ᵐ x ∂μh, deriv (inverse P) x = (P.p (inverse P x))⁻¹

-- AC represented by the fundamental theorem on every subinterval.
def UnitPoincare : Prop :=
  ∀ (q : ℝ → ℝ) (n : ℕ),
    IntegrableOn (deriv q) (Icc (n : ℝ) ((n : ℝ)+1)) volume →
    IntegrableOn (fun x => (deriv q x)^2) (Icc (n : ℝ) ((n : ℝ)+1)) volume →
    (∀ s t : ℝ, (n : ℝ) ≤ s → s ≤ t → t ≤ (n : ℝ)+1 →
      q t-q s = ∫ x in Icc s t, deriv q x ∂volume) →
    (∫ x in Icc (n : ℝ) ((n : ℝ)+1),
      (q x-(∫ y in Icc (n : ℝ) ((n : ℝ)+1), q y ∂volume))^2 ∂volume)
      ≤ (∫ x in Icc (n : ℝ) ((n : ℝ)+1), (deriv q x)^2 ∂volume)/Real.pi^2

theorem squared_jacobian (P : HalfLineDensity) (hsub : Substitution P)
    (hd : InverseDerivative P)
    (hi : IntegrableOn (fun x => (P.p x)⁻¹) (Ici 0) volume)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    (∫ x in Icc s t, (deriv (inverse P) x)^2 ∂volume) =
      ∫ u in Icc (inverse P s) (inverse P t), (P.p u)⁻¹ ∂volume := by
  let I := Icc (inverse P s) (inverse P t)
  have hI : I ⊆ Ici (0 : ℝ) := fun _ hx => (inverse_spec P s hs).1.trans hx.1
  have he : (fun u => P.p u*((P.p u)⁻¹)^2) =ᵐ[(volume : Measure ℝ).restrict I]
      (fun u => (P.p u)⁻¹) := by
    filter_upwards [local_positive_cell P _ _ (inverse_spec P s hs).1
      (inverse_mono P s t hs hst)] with u hu
    field_simp [ne_of_gt hu] <;> ring
  have hg := (hi.mono_set hI).congr he.symm
  have hchange := (hsub s t hs hst (fun u => ((P.p u)⁻¹)^2) hg).2
  calc
    _ = ∫ x in Icc s t, ((P.p (inverse P x))⁻¹)^2 ∂volume := by
      apply integral_congr_ae
      filter_upwards [ae_mono (Measure.restrict_mono
        (show Icc s t ⊆ Ici (0 : ℝ) from fun _ hx => hs.trans hx.1) le_rfl) hd] with x hx
      rw [hx]
    _ = ∫ u in I, P.p u*((P.p u)⁻¹)^2 ∂volume := hchange
    _ = _ := integral_congr_ae he

-- Algebraic assembly of both compensation constants from the inherited
-- Taylor and variance estimates and the separately supplied Poincare theorem.
theorem both_constants (a V D ell C : ℝ) (hC : 0 ≤ C)
    (ht : |a| ≤ C/2*V) (hv : V ≤ ell^2/4)
    (hp : V ≤ D/Real.pi^2) :
    |a| ≤ min (C/8*ell^2) (C/(2*Real.pi^2)*D) := by
  apply le_min
  · calc
      _ ≤ C/2*(ell^2/4) := ht.trans (mul_le_mul_of_nonneg_left hv (by positivity))
      _ = _ := by ring
  · calc
      _ ≤ C/2*(D/Real.pi^2) := ht.trans (mul_le_mul_of_nonneg_left hp (by positivity))
      _ = _ := by ring

end
end MacM.EMB.C01
