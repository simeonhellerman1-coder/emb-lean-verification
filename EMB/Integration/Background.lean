import Mathlib
import EMB.Integration.Restoration

/-! The background distribution of the paper is invariant under `τ ↦ -1/τ`:
prescribed seed, vacuum terms, balancing densities, their modular images, and
the filler with its threshold scalars. -/

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open Wariorge.WeakStarFixedPoint
open scoped Topology BigOperators ENNReal NNReal

/-! ### The balancing distribution -/

def embChi : Measure ℝ :=
  (volume.restrict (Icc (1:ℝ) 2)).withDensity
    (fun u => ((Real.toNNReal (tp12b_balancingDensity u) : ℝ≥0) : ℝ≥0∞))

theorem embChi_measurable_density :
    Measurable (fun u => Real.toNNReal (tp12b_balancingDensity u)) := by
  have h : Measurable tp12b_balancingDensity := by
    unfold tp12b_balancingDensity
    fun_prop
  exact h.real_toNNReal

theorem embChi_integral (f : ℝ → ℝ) :
    (∫ w, f w ∂embChi) = ∫ w in (1:ℝ)..2, tp12b_balancingDensity w * f w := by
  unfold embChi
  rw [integral_withDensity_eq_integral_smul embChi_measurable_density,
    intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro w hw
  dsimp only
  rw [NNReal.smul_def, Real.coe_toNNReal _ (tp12b_balancingDensity_nonneg w hw),
    smul_eq_mul]

instance embChi_probability : IsProbabilityMeasure embChi := by
  constructor
  have hi : Integrable tp12b_balancingDensity (volume.restrict (Icc (1:ℝ) 2)) := by
    have h : Continuous tp12b_balancingDensity := by
      unfold tp12b_balancingDensity
      fun_prop
    exact h.integrableOn_Icc
  unfold embChi
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change (∫⁻ u in Icc (1:ℝ) 2, ENNReal.ofReal (tp12b_balancingDensity u)) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal hi]
  · rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2),
      tp12b_balancingDensity_integral, ENNReal.ofReal_one]
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with u hu
    exact tp12b_balancingDensity_nonneg u hu

theorem embChi_support : ∀ᵐ w ∂embChi, w ∈ Icc (0:ℝ) 2 := by
  have h : ∀ᵐ w ∂(volume.restrict (Icc (1:ℝ) 2)), w ∈ Icc (0:ℝ) 2 := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with w hw
    exact ⟨by linarith [hw.1], hw.2⟩
  exact (withDensity_absolutelyContinuous _ _).ae_le h

theorem embChi_ray (j J : ℤ) (v : ℝ) :
    (∫ w, embImageRay (|(j : ℝ)| + w^2) j J v ∂embChi) = embBalanceRay j J v := by
  rw [embChi_integral]
  unfold embImageRay embBalanceRay tp12b_balancingImage
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_div]
  congr 1
  funext w
  ring

theorem embChi_probe (e : Bool) (t : EmbTau) (J : ℤ) :
    (∫ w, tp12_partition_probe e t J w ∂embChi) =
      ∫ v in Ioi (0:ℝ), tp12c_directBalance v * tp12_partition_probe e t J v := by
  rw [embChi_integral, intervalIntegral.integral_of_le (by norm_num),
    ← integral_Icc_eq_integral_Ioc]
  have h : (fun v => tp12c_directBalance v * tp12_partition_probe e t J v) =
      (Icc (1:ℝ) 2).indicator
        (fun v => tp12b_balancingDensity v * tp12_partition_probe e t J v) := by
    funext v
    unfold tp12c_directBalance
    by_cases hv : v ∈ Icc (1:ℝ) 2
    · rw [if_pos hv, Set.indicator_of_mem hv]
    · rw [if_neg hv, Set.indicator_of_not_mem hv, zero_mul]
  rw [h, setIntegral_indicator measurableSet_Icc]
  congr 2
  ext v
  constructor
  · intro hv
    exact ⟨show (0:ℝ) < v by linarith [hv.1], hv⟩
  · intro hv
    exact hv.2

/-! ### Integrals against the partition function probe -/

theorem EmbGrowth.probe_integrable {f : ℤ → ℝ → ℝ} (hf : EmbGrowth f)
    (hm : ∀ J, Measurable (f J)) (e : Bool) (t : EmbTau) (J : ℤ) :
    IntegrableOn (fun v => f J v * tp12_partition_probe e t J v) (Ioi 0) volume := by
  have hb : 0 < 2*Real.pi*t.val.2 := mul_pos (by positivity) t.property
  refine (hf.row_integrable hm _ hb J).norm.mono'
    ((hm J).mul (tp12_partition_probe_measurable e t J)).aestronglyMeasurable
    (Eventually.of_forall fun v => ?_)
  rw [norm_mul, norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (tp12_partition_probe_bound e t J v) (norm_nonneg _)

theorem EmbGrowth.probe_summable {f : ℤ → ℝ → ℝ} (hf : EmbGrowth f)
    (e : Bool) (t : EmbTau) :
    Summable (fun J : ℤ => ∫ v in Ioi (0:ℝ), f J v * tp12_partition_probe e t J v) := by
  have hb : 0 < 2*Real.pi*t.val.2 := mul_pos (by positivity) t.property
  obtain ⟨A, c, hA, hc, h⟩ := hf
  let g : ℤ → ℝ → ℝ := fun J v => A * Real.exp (c * Real.sqrt (|(J : ℝ)| + v^2))
  have hg : EmbGrowth g := ⟨A, c, hA, hc, fun J u _ => by
    dsimp only [g]
    rw [abs_of_nonneg (by positivity)]⟩
  have hgm : ∀ J, Measurable (g J) := fun J => by
    dsimp only [g]
    fun_prop
  refine Summable.of_norm_bounded _ (hg.row_summable _ hb) (fun J => ?_)
  apply norm_integral_le_of_norm_le (hg.row_integrable hgm _ hb J)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (h J v (le_of_lt hv)) (tp12_partition_probe_bound e t J v)
    (abs_nonneg _) (by positivity)

/-- `f` is integrable on the ray with integral `a`. -/
def EmbInt (f : ℝ → ℝ) (a : ℝ) : Prop :=
  IntegrableOn f (Ioi 0) volume ∧ (∫ v in Ioi (0:ℝ), f v) = a

theorem EmbInt.add {f g : ℝ → ℝ} {a b : ℝ} (hf : EmbInt f a) (hg : EmbInt g b) :
    EmbInt (fun v => f v + g v) (a + b) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

theorem EmbInt.const_mul {f : ℝ → ℝ} {a : ℝ} (r : ℝ) (hf : EmbInt f a) :
    EmbInt (fun v => r * f v) (r * a) :=
  ⟨hf.1.const_mul r, by rw [integral_const_mul, hf.2]⟩

theorem EmbInt.sum (I : Finset ℕ) {f : ℕ → ℝ → ℝ} {a : ℕ → ℝ}
    (h : ∀ i, EmbInt (f i) (a i)) :
    EmbInt (fun v => ∑ i ∈ I, f i v) (∑ i ∈ I, a i) :=
  ⟨integrable_finset_sum I (fun i _ => (h i).1), by
    rw [integral_finset_sum I (fun i _ => (h i).1)]
    exact Finset.sum_congr rfl (fun i _ => (h i).2)⟩

/-! ### One balanced unit, channel by channel -/

/-- Continuum left by one unit at `(E, j)` and its balancing density. -/
def embBalRay (E : ℝ) (j J : ℤ) (v : ℝ) : ℝ := embImageRay E j J v - embBalanceRay j J v

theorem embBalanceRay_measurable (j J : ℤ) : Measurable (embBalanceRay j J) := by
  have hd : Measurable (fun u : ℝ => Real.sqrt (2*|(J : ℝ)| + u^2)) := by fun_prop
  exact (measurable_const.mul (tp12c_balancing_ray_measurable j J)).div hd

theorem embBalRay_growth (E : ℝ) (j : ℤ) : EmbGrowth (fun J v => embBalRay E j J v) := by
  have h := (embImageRay_growth E j).add ((embBalanceRay_growth j).const_mul (-1))
  have he : (fun (J : ℤ) (v : ℝ) => embBalRay E j J v) =
      fun J v => embImageRay E j J v + (-1) * embBalanceRay j J v := by
    funext J v
    unfold embBalRay
    ring
  rw [he]
  exact h

theorem embBalRay_measurable (E : ℝ) (j J : ℤ) : Measurable (embBalRay E j J) :=
  (embImageRay_measurable E j J).sub (embBalanceRay_measurable j J)

/-- Spin `J` channel of `embTheta embChi j E`, without the factor `√y`. -/
def embChannel (E : ℝ) (j : ℤ) (e : Bool) (t : EmbTau) (J : ℤ) : ℝ :=
  (if J = j then tp11_fixed_probe e t j E - ∫ w, tp12_partition_probe e t j w ∂embChi
    else 0) +
  ∫ v in Ioi (0:ℝ), embBalRay E j J v * tp12_partition_probe e t J v

theorem embChannel_summable (E : ℝ) (j : ℤ) (e : Bool) (t : EmbTau) :
    Summable (embChannel E j e t) :=
  (hasSum_ite_eq j _).summable.add ((embBalRay_growth E j).probe_summable e t)

theorem embChannel_tsum (E : ℝ) (j : ℤ) (e : Bool) (t : EmbTau) :
    Real.sqrt t.val.2 * ∑' J, embChannel E j e t J = embTheta embChi j E e t := by
  unfold embChannel embTheta
  rw [(hasSum_ite_eq j _).summable.tsum_add ((embBalRay_growth E j).probe_summable e t),
    tsum_ite_eq, mul_add, ← tsum_mul_left]
  simp only [embChi_ray]
  rfl

/-- Spin `J` channel of one unit of filler with its threshold scalar. -/
def embFillerChannel (e : Bool) (t : EmbTau) (J : ℤ) : ℝ :=
  (if J = 0 then tp11_fixed_probe e t 0 0 else 0) +
  ∫ v in Ioi (0:ℝ), tp12e_filler J v * tp12_partition_probe e t J v

theorem embFillerChannel_summable (e : Bool) (t : EmbTau) :
    Summable (embFillerChannel e t) :=
  (hasSum_ite_eq 0 _).summable.add (emb_filler_growth.probe_summable e t)

theorem emb_zero_probe (e : Bool) (t : EmbTau) :
    tp11_fixed_probe e t 0 0 = if e then 0 else 1 := by
  cases e <;> simp [tp11_fixed_probe]

theorem embFillerChannel_tsum (e : Bool) (t : EmbTau) :
    Real.sqrt t.val.2 * ∑' J, embFillerChannel e t J = tp12e_fullFiller e t := by
  unfold embFillerChannel tp12e_fullFiller tp12e_fillerPartition
  rw [(hasSum_ite_eq 0 _).summable.tsum_add (emb_filler_growth.probe_summable e t),
    tsum_ite_eq, mul_add, emb_zero_probe]
  cases e <;> simp [add_comm]

/-! ### The discrete part -/

theorem emb_seed_row (I : Finset ℕ) (a : ℝ) (z n : ℕ → ℝ) (j : ℕ → ℤ) (K : ℕ)
    (e : Bool) (t : EmbTau) (J : ℤ) :
    tp11_fixed_signed_row
      (tp12e_combinedDiscrete (tp12c_physicalSeedDiscrete I a z n j) K) e t J =
    (if J = 0 then (K : ℝ) * tp11_fixed_probe e t 0 0 else 0) +
    (if J = 0 then tp11_fixed_probe e t 0 (-a) else 0) +
    (if J = 1 then -tp11_fixed_probe e t 1 (1-a) else 0) +
    (if J = -1 then -tp11_fixed_probe e t (-1) (1-a) else 0) +
    (if J = 0 then tp11_fixed_probe e t 0 (2-a) else 0) +
    ∑ i ∈ I, (if J = j i then n i * tp11_fixed_probe e t (j i) (z i) else 0) := by
  let S := tp12e_combinedDiscrete (tp12c_physicalSeedDiscrete I a z n j) K
  let F : ℕ → ℝ := fun k => S.mass (J,k) * tp11_fixed_probe e t J (S.energy (J,k))
  have hzero : ∀ k ∉ (Finset.range 5 ∪ I.image (fun i => i + 5)), F k = 0 := by
    intro k hk
    rw [Finset.mem_union, not_or, Finset.mem_range, not_lt] at hk
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hk.1
    have hi : i ∉ I := fun h => hk.2 (Finset.mem_image_of_mem _ h)
    have hm : S.mass (J, i+5) = 0 := by
      change (if i ∈ I ∧ J = j i then n i else 0) = 0
      rw [if_neg (fun h => hi h.1)]
    dsimp only [F]
    rw [hm, zero_mul]
  have hs : Summable F := summable_of_ne_finset_zero hzero
  have hsh (m : ℕ) : Summable (fun k => F (k + m)) := (summable_nat_add_iff m).2 hs
  have h5 : (∑' k, F k) = F 0 + F 1 + F 2 + F 3 + F 4 + ∑' k, F (k + 5) := by
    have h := (hs.sum_add_tsum_nat_add 5).symm
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have ht : (∑' k, F (k + 5)) =
      ∑ i ∈ I, (if J = j i then n i * tp11_fixed_probe e t (j i) (z i) else 0) := by
    rw [tsum_eq_sum (s := I)]
    · apply Finset.sum_congr rfl
      intro i hi
      change (if i ∈ I ∧ J = j i then n i else 0) * tp11_fixed_probe e t J (z i) = _
      by_cases h : J = j i
      · rw [if_pos ⟨hi, h⟩, if_pos h, h]
      · rw [if_neg (fun hh => h hh.2), if_neg h, zero_mul]
    · intro i hi
      change (if i ∈ I ∧ J = j i then n i else 0) * tp11_fixed_probe e t J (z i) = 0
      rw [if_neg (fun h => hi h.1), zero_mul]
  change (∑' k, F k) = _
  rw [h5, ht]
  have f0 : F 0 = if J = 0 then (K : ℝ) * tp11_fixed_probe e t 0 0 else 0 := by
    change (if (J,0) = ((0:ℤ),(0:ℕ)) then (K : ℝ) else 0) * tp11_fixed_probe e t J 0 = _
    by_cases h : J = 0 <;> simp [h]
  have f1 : F 1 = if J = 0 then tp11_fixed_probe e t 0 (-a) else 0 := by
    change (if J = 0 then (1:ℝ) else 0) * tp11_fixed_probe e t J (-a) = _
    by_cases h : J = 0 <;> simp [h]
  have f2 : F 2 = if J = 1 then -tp11_fixed_probe e t 1 (1-a) else 0 := by
    change (if J = 1 then (-1:ℝ) else 0) * tp11_fixed_probe e t J (1-a) = _
    by_cases h : J = 1 <;> simp [h]
  have f3 : F 3 = if J = -1 then -tp11_fixed_probe e t (-1) (1-a) else 0 := by
    change (if J = -1 then (-1:ℝ) else 0) * tp11_fixed_probe e t J (1-a) = _
    by_cases h : J = -1 <;> simp [h]
  have f4 : F 4 = if J = 0 then tp11_fixed_probe e t 0 (2-a) else 0 := by
    change (if J = 0 then (1:ℝ) else 0) * tp11_fixed_probe e t J (2-a) = _
    by_cases h : J = 0 <;> simp [h]
  rw [f0, f1, f2, f3, f4]

theorem embImageRay_zero (J : ℤ) (v : ℝ) : embImageRay 0 0 J v = 0 := by
  have h : tp12b_allImages 0 (|(J : ℝ)| + v^2) 0 J = 0 := by
    unfold tp12b_allImages
    simp [tp12b_physicalBalanced, tp12b_physicalChiral, tp12b_chiralFactor]
  unfold embImageRay
  rw [h]
  simp

/-! ### The background, channel by channel -/

theorem emb_background_channel (I : Finset ℕ) (a : ℝ) (z n : ℕ → ℝ) (j : ℕ → ℤ) (K : ℕ)
    (e : Bool) (t : EmbTau) (J : ℤ) :
    tp11_fixed_signed_row
        (tp12e_combinedDiscrete (tp12c_physicalSeedDiscrete I a z n j) K) e t J +
      (∫ u, embBackground I n z j a (K+2) J u * tp12_partition_probe e t J u ∂μh) =
    (∑ i ∈ I, n i * embChannel (z i) (j i) e t J) + embChannel (-a) 0 e t J +
      (-1) * embChannel (1-a) 1 e t J + (-1) * embChannel (1-a) (-1) e t J +
      embChannel (2-a) 0 e t J + (-2) * embChannel 0 0 e t J +
      ((K : ℝ) + 2) * embFillerChannel e t J := by
  have hR (E : ℝ) (j : ℤ) : EmbInt
      (fun v => embBalRay E j J v * tp12_partition_probe e t J v)
      (∫ v in Ioi (0:ℝ), embBalRay E j J v * tp12_partition_probe e t J v) :=
    ⟨(embBalRay_growth E j).probe_integrable (embBalRay_measurable E j) e t J, rfl⟩
  have hF : EmbInt (fun v => tp12e_filler J v * tp12_partition_probe e t J v)
      (∫ v in Ioi (0:ℝ), tp12e_filler J v * tp12_partition_probe e t J v) :=
    ⟨emb_filler_growth.probe_integrable tp12e_filler_measurable e t J, rfl⟩
  have hdg : EmbGrowth (fun (_ : ℤ) v => tp12c_directBalance v) :=
    ⟨6, 0, by norm_num, le_rfl, fun J u _ => by
      rw [zero_mul, Real.exp_zero, mul_one, abs_of_nonneg (tp12c_directBalance_bound u).1]
      exact (tp12c_directBalance_bound u).2⟩
  have hD : EmbInt (fun v => tp12c_directBalance v * tp12_partition_probe e t J v)
      (∫ w, tp12_partition_probe e t J w ∂embChi) :=
    ⟨hdg.probe_integrable (fun _ => tp12c_directBalance_measurable) e t J,
      (embChi_probe e t J).symm⟩
  have h := ((((((((EmbInt.sum I (fun i => (hR (z i) (j i)).const_mul (n i))).add
    (hR (-a) 0)).add ((hR (1-a) 1).const_mul (-1))).add
    ((hR (1-a) (-1)).const_mul (-1))).add (hR (2-a) 0)).add
    ((hR 0 0).const_mul (-2))).add (hF.const_mul ((K : ℝ) + 2))).add
    (hD.const_mul (-tp12c_signedSpinMass I n j J)))
  have he : (fun v => embBackground I n z j a (K+2) J v * tp12_partition_probe e t J v) =
      fun v => (∑ i ∈ I, n i * (embBalRay (z i) (j i) J v * tp12_partition_probe e t J v)) +
        embBalRay (-a) 0 J v * tp12_partition_probe e t J v +
        (-1) * (embBalRay (1-a) 1 J v * tp12_partition_probe e t J v) +
        (-1) * (embBalRay (1-a) (-1) J v * tp12_partition_probe e t J v) +
        embBalRay (2-a) 0 J v * tp12_partition_probe e t J v +
        (-2) * (embBalRay 0 0 J v * tp12_partition_probe e t J v) +
        ((K : ℝ) + 2) * (tp12e_filler J v * tp12_partition_probe e t J v) +
        (-tp12c_signedSpinMass I n j J) *
          (tp12c_directBalance v * tp12_partition_probe e t J v) := by
    funext v
    have hsum : (∑ i ∈ I, n i *
        (embBalRay (z i) (j i) J v * tp12_partition_probe e t J v)) =
        (∑ i ∈ I, n i * (embImageRay (z i) (j i) J v +
          (-1) * embBalanceRay (j i) J v)) * tp12_partition_probe e t J v := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      unfold embBalRay
      ring
    rw [hsum]
    unfold embBackground tp12e_background
    rw [emb_correctedSeed_expand]
    unfold embBalRay
    rw [embImageRay_zero]
    push_cast
    ring
  rw [tp12e_halfline_measure]
  change _ + (∫ v in Ioi (0:ℝ),
    embBackground I n z j a (K+2) J v * tp12_partition_probe e t J v) = _
  rw [he, h.2, emb_seed_row]
  let q := ∫ w, tp12_partition_probe e t J w ∂embChi
  have hc (E : ℝ) (k : ℤ) : embChannel E k e t J =
      (if J = k then tp11_fixed_probe e t k E else 0) - (if J = k then q else 0) +
      ∫ v in Ioi (0:ℝ), embBalRay E k J v * tp12_partition_probe e t J v := by
    unfold embChannel
    by_cases hk : J = k
    · subst hk
      rw [if_pos rfl, if_pos rfl, if_pos rfl]
    · rw [if_neg hk, if_neg hk, if_neg hk, sub_zero]
  simp only [hc]
  have hmass : tp12c_signedSpinMass I n j J * q =
      (∑ i ∈ I, n i * (if J = j i then q else 0)) -
        (if J = 1 then q else 0) - (if J = -1 then q else 0) := by
    unfold tp12c_signedSpinMass
    rw [sub_mul, sub_mul, Finset.sum_mul]
    congr 1
    · congr 1
      · apply Finset.sum_congr rfl
        intro i _
        by_cases hk : J = j i
        · rw [if_pos hk.symm, if_pos hk]
        · rw [if_neg (Ne.symm hk), if_neg hk, zero_mul, mul_zero]
      · split_ifs <;> simp
    · split_ifs <;> simp
  have hatoms : (∑ i ∈ I, n i * ((if J = j i then tp11_fixed_probe e t (j i) (z i) else 0) -
        (if J = j i then q else 0) +
        ∫ v in Ioi (0:ℝ), embBalRay (z i) (j i) J v * tp12_partition_probe e t J v)) =
      (∑ i ∈ I, (if J = j i then n i * tp11_fixed_probe e t (j i) (z i) else 0)) -
      (∑ i ∈ I, n i * (if J = j i then q else 0)) +
      ∑ i ∈ I, n i *
        ∫ v in Ioi (0:ℝ), embBalRay (z i) (j i) J v * tp12_partition_probe e t J v := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> ring
  have hmass' : -tp12c_signedSpinMass I n j J *
      (∫ w, tp12_partition_probe e t J w ∂embChi) =
      -((∑ i ∈ I, n i * (if J = j i then q else 0)) -
        (if J = 1 then q else 0) - (if J = -1 then q else 0)) := by
    rw [← hmass, neg_mul]
  rw [hatoms, hmass']
  unfold embFillerChannel
  by_cases h0 : J = 0
  · subst h0
    simp only [if_true, show ¬((0:ℤ) = 1) by decide, show ¬((0:ℤ) = -1) by decide, if_false]
    ring
  · by_cases h1 : J = 1
    · subst h1
      simp only [if_true, show ¬((1:ℤ) = 0) by decide, show ¬((1:ℤ) = -1) by decide, if_false]
      ring
    · by_cases h2 : J = -1
      · subst h2
        simp only [if_true, show ¬((-1:ℤ) = 0) by decide, show ¬((-1:ℤ) = 1) by decide,
          if_false]
        ring
      · simp only [h0, h1, h2, if_false]
        ring

/-- The background of the paper is invariant under `τ ↦ -1/τ`. -/
theorem emb_background_S (I : Finset ℕ) (a : ℝ) (z n : ℕ → ℝ) (j : ℕ → ℤ) (K : ℕ)
    (e : Bool) (t : EmbTau) :
    let S := tp12e_combinedDiscrete (tp12c_physicalSeedDiscrete I a z n j) K
    Real.sqrt (tp12e_Spoint t).val.2 *
      tsum (fun J : ℤ => tp11_fixed_signed_row S e (tp12e_Spoint t) J +
        (∫ u, embBackground I n z j a (K+2) J u *
          tp12_partition_probe e (tp12e_Spoint t) J u ∂μh)) =
    Real.sqrt t.val.2 *
      tsum (fun J : ℤ => tp11_fixed_signed_row S e t J +
        (∫ u, embBackground I n z j a (K+2) J u * tp12_partition_probe e t J u ∂μh)) := by
  dsimp only
  have hval (t : EmbTau) : Real.sqrt t.val.2 *
      tsum (fun J : ℤ => tp11_fixed_signed_row
        (tp12e_combinedDiscrete (tp12c_physicalSeedDiscrete I a z n j) K) e t J +
        (∫ u, embBackground I n z j a (K+2) J u * tp12_partition_probe e t J u ∂μh)) =
      (∑ i ∈ I, n i * embTheta embChi (j i) (z i) e t) + embTheta embChi 0 (-a) e t +
        (-1) * embTheta embChi 1 (1-a) e t + (-1) * embTheta embChi (-1) (1-a) e t +
        embTheta embChi 0 (2-a) e t + (-2) * embTheta embChi 0 0 e t +
        ((K : ℝ) + 2) * tp12e_fullFiller e t := by
    simp only [emb_background_channel]
    have hC (E : ℝ) (k : ℤ) := (embChannel_summable E k e t).hasSum
    have h := (((((((hasSum_sum (s := I) (fun i _ => (hC (z i) (j i)).mul_left (n i))).add
      (hC (-a) 0)).add ((hC (1-a) 1).mul_left (-1))).add
      ((hC (1-a) (-1)).mul_left (-1))).add (hC (2-a) 0)).add
      ((hC 0 0).mul_left (-2))).add
      ((embFillerChannel_summable e t).hasSum.mul_left ((K : ℝ) + 2)))
    rw [h.tsum_eq]
    simp only [← embChannel_tsum, ← embFillerChannel_tsum]
    have hd : (∑ i ∈ I, n i * (Real.sqrt t.val.2 * ∑' J, embChannel (z i) (j i) e t J)) =
        Real.sqrt t.val.2 * ∑ i ∈ I, n i * ∑' J, embChannel (z i) (j i) e t J := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hd]
    ring
  rw [hval, hval]
  have hS (E : ℝ) (k : ℤ) : embTheta embChi k E e (tp12e_Spoint t) =
      embTheta embChi k E e t :=
    embTheta_S embChi 2 (by norm_num) embChi_support k E e t
  simp only [hS, tp12e_fullFiller_S]

end
end WP14.Terminal
