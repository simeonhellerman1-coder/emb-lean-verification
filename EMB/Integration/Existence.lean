import Mathlib
import EMB.Integration.Kernel
import EMB.GateD
import EMB.GateE.Filler
import EMB.SchauderApply

/-! Proposition 2.1 applied to the actual kernel and the actual background.
The only hypotheses left are the inequalities on the prescribed seed. -/

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

/-- Bounded on every compact piece of the closed half-line. -/
def EmbRayBounded (f : ℝ → ℝ) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, ∀ u : ℝ, 0 ≤ u → u ≤ R → |f u| ≤ M

theorem EmbRayBounded.add {f g : ℝ → ℝ} (hf : EmbRayBounded f) (hg : EmbRayBounded g) :
    EmbRayBounded (fun u => f u + g u) := by
  intro R hR
  obtain ⟨A, hA⟩ := hf R hR
  obtain ⟨B, hB⟩ := hg R hR
  exact ⟨A + B, fun u h0 h1 => (abs_add_le _ _).trans (add_le_add (hA u h0 h1) (hB u h0 h1))⟩

theorem EmbRayBounded.const_mul {f : ℝ → ℝ} (c : ℝ) (hf : EmbRayBounded f) :
    EmbRayBounded (fun u => c * f u) := by
  intro R hR
  obtain ⟨A, hA⟩ := hf R hR
  refine ⟨|c| * A, fun u h0 h1 => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hA u h0 h1) (abs_nonneg c)

theorem EmbRayBounded.sum {ι : Type*} (I : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i, EmbRayBounded (f i)) : EmbRayBounded (fun u => ∑ i ∈ I, f i u) := by
  intro R hR
  choose A hA using fun i => hf i R hR
  refine ⟨∑ i ∈ I, A i, fun u h0 h1 => ?_⟩
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun i _ => hA i u h0 h1))

def embImageRay (z : ℝ) (j J : ℤ) (u : ℝ) : ℝ :=
  2 * tp12b_allImages z (|(J : ℝ)| + u^2) j J / Real.sqrt (2*|(J : ℝ)| + u^2)

def embBalanceRay (j J : ℤ) (u : ℝ) : ℝ :=
  2 * tp12b_balancingImage (|(J : ℝ)| + u^2) j J / Real.sqrt (2*|(J : ℝ)| + u^2)

theorem embImageRay_bounded (z : ℝ) (j J : ℤ) : EmbRayBounded (embImageRay z j J) := by
  intro R hR
  by_cases hJ : J = 0
  · subst hJ
    obtain ⟨M, hM, h⟩ := tp12c_scalar_atom_quadratic z R j hR
    refine ⟨2*M*R, fun u hu huR => ?_⟩
    have e1 : Real.sqrt (2*|((0 : ℤ) : ℝ)| + u^2) = u := by
      simp [Real.sqrt_sq hu]
    have e2 : |((0 : ℤ) : ℝ)| + u^2 = u^2 := by simp
    unfold embImageRay
    rw [e1, e2]
    rcases hu.eq_or_lt with h0 | h0
    · rw [← h0, div_zero, abs_zero]
      positivity
    · rw [abs_div, abs_of_pos h0, div_le_iff₀ h0, abs_mul, abs_two]
      have hh := h u hu huR
      nlinarith [mul_le_mul_of_nonneg_left huR (mul_nonneg hM hu)]
  · obtain ⟨M, hM, h⟩ := tp12c_physical_atom_compact_bound z (|(J : ℝ)| + R^2) j (by positivity)
    refine ⟨2*M, fun u hu huR => ?_⟩
    have hj : (1 : ℝ) ≤ |(J : ℝ)| := by exact_mod_cast Int.one_le_abs hJ
    have hs : 1 ≤ Real.sqrt (2*|(J : ℝ)| + u^2) :=
      (Real.le_sqrt' one_pos).2 (by nlinarith [sq_nonneg u])
    have hs0 : 0 < Real.sqrt (2*|(J : ℝ)| + u^2) := lt_of_lt_of_le one_pos hs
    have hh := h (|(J : ℝ)| + u^2) J (by nlinarith [sq_nonneg u])
      (by nlinarith [mul_self_le_mul_self hu huR])
    unfold embImageRay
    rw [abs_div, abs_of_pos hs0, div_le_iff₀ hs0, abs_mul, abs_two]
    nlinarith [mul_le_mul_of_nonneg_left hs hM]

theorem embBalanceRay_bounded (j J : ℤ) : EmbRayBounded (embBalanceRay j J) := by
  intro R hR
  let Q : ℝ := 8*Real.pi^2*(2*|(j : ℝ)|+4) * ∑' n : ℕ, 1 / ((n : ℝ)+1)^2
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨2*Q*Real.sqrt (2*|(J : ℝ)| + R^2), fun u hu huR => ?_⟩
  have hb : |tp12b_balancingImage (|(J : ℝ)| + u^2) j J| ≤ Q * (|(J : ℝ)| + u^2) := by
    have h := tp12b_balancing_integrated_physical (|(J : ℝ)| + u^2) j J
      (emb_energy_plus J u) (emb_energy_minus J u)
    calc
      _ ≤ _ := h
      _ = _ := by dsimp [Q]; ring
  have hsq : Real.sqrt (2*|(J : ℝ)| + u^2) * Real.sqrt (2*|(J : ℝ)| + u^2) =
      2*|(J : ℝ)| + u^2 := Real.mul_self_sqrt (by positivity)
  have hmono : Real.sqrt (2*|(J : ℝ)| + u^2) ≤ Real.sqrt (2*|(J : ℝ)| + R^2) :=
    Real.sqrt_le_sqrt (by nlinarith [mul_self_le_mul_self hu huR])
  unfold embBalanceRay
  rcases (Real.sqrt_nonneg (2*|(J : ℝ)| + u^2)).eq_or_lt with h0 | h0
  · rw [← h0, div_zero, abs_zero]
    positivity
  · rw [abs_div, abs_of_pos h0, div_le_iff₀ h0, abs_mul, abs_two]
    have h1 : Q * (|(J : ℝ)| + u^2) ≤ Q * (Real.sqrt (2*|(J : ℝ)| + u^2) *
        Real.sqrt (2*|(J : ℝ)| + u^2)) := by
      rw [hsq]
      exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (J : ℝ)]) hQ
    have h2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hmono h0.le) hQ
    nlinarith

theorem emb_correctedSeed_expand (I : Finset ℕ) (n z : ℕ → ℝ) (j : ℕ → ℤ)
    (a : ℝ) (J : ℤ) (u : ℝ) :
    tp12c_correctedSeed I n z j a J u =
      embImageRay (-a) 0 J u + (-1) * embImageRay (1-a) 1 J u +
      (-1) * embImageRay (1-a) (-1) J u + embImageRay (2-a) 0 J u +
      (∑ i ∈ I, n i * (embImageRay (z i) (j i) J u + (-1) * embBalanceRay (j i) J u)) +
      embBalanceRay 1 J u + embBalanceRay (-1) J u + (-2) * embBalanceRay 0 J u +
      (-tp12c_signedSpinMass I n j J) * tp12c_directBalance u := by
  have hs : 2 * (∑ i ∈ I, n i *
      (tp12b_allImages (z i) (|(J : ℝ)|+u^2) (j i) J -
        tp12b_balancingImage (|(J : ℝ)|+u^2) (j i) J)) /
      Real.sqrt (2*|(J : ℝ)|+u^2) =
      ∑ i ∈ I, n i * (embImageRay (z i) (j i) J u + (-1) * embBalanceRay (j i) J u) := by
    rw [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    unfold embImageRay embBalanceRay
    ring
  unfold tp12c_correctedSeed tp12c_fullSeed tp12c_vacuumNumerator tp12c_normalizedSeed
  rw [hs]
  generalize (∑ i ∈ I, n i *
    (embImageRay (z i) (j i) J u + (-1) * embBalanceRay (j i) J u)) = S
  unfold embImageRay embBalanceRay
  ring

theorem emb_correctedSeed_bounded (I : Finset ℕ) (n z : ℕ → ℝ) (j : ℕ → ℤ)
    (a : ℝ) (J : ℤ) : EmbRayBounded (tp12c_correctedSeed I n z j a J) := by
  have hd : EmbRayBounded tp12c_directBalance := fun R _ =>
    ⟨6, fun u _ _ => by
      rw [abs_of_nonneg (tp12c_directBalance_bound u).1]
      exact (tp12c_directBalance_bound u).2⟩
  have hsum := EmbRayBounded.sum I
    (fun i u => n i * (embImageRay (z i) (j i) J u + (-1) * embBalanceRay (j i) J u))
    (fun i => ((embImageRay_bounded (z i) (j i) J).add
      ((embBalanceRay_bounded (j i) J).const_mul (-1))).const_mul (n i))
  have h := (((((((((embImageRay_bounded (-a) 0 J).add
    ((embImageRay_bounded (1-a) 1 J).const_mul (-1))).add
    ((embImageRay_bounded (1-a) (-1) J).const_mul (-1))).add
    (embImageRay_bounded (2-a) 0 J)).add hsum).add
    (embBalanceRay_bounded 1 J)).add (embBalanceRay_bounded (-1) J)).add
    ((embBalanceRay_bounded 0 J).const_mul (-2))).add
    (hd.const_mul (-tp12c_signedSpinMass I n j J)))
  intro R hR
  obtain ⟨M, hM⟩ := h R hR
  refine ⟨M, fun u h0 h1 => ?_⟩
  rw [emb_correctedSeed_expand]
  exact hM u h0 h1

theorem emb_filler_bounded (J : ℤ) : EmbRayBounded (tp12e_filler J) := by
  obtain ⟨D, hD, h⟩ := tp12e_filler_polynomial_bound
  intro R hR
  refine ⟨D * (1 + |(J : ℝ)| + R^2), fun u h0 h1 => ?_⟩
  rw [abs_of_pos (tp12e_filler_pos J u h0)]
  refine (h J u h0).trans (mul_le_mul_of_nonneg_left ?_ hD.le)
  nlinarith [mul_self_le_mul_self h0 h1]

theorem emb_W_bounded (J : ℤ) : EmbRayBounded (tp12e_W J) := by
  intro R hR
  refine ⟨2 * Real.sqrt (|(J : ℝ)| + R^2), fun u h0 h1 => ?_⟩
  have hn : 0 ≤ tp12e_W J u := by unfold tp12e_W; positivity
  rw [abs_of_nonneg hn]
  refine (tp12c_physical_envelope_closed_bound J u h0).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by nlinarith [mul_self_le_mul_self h0 h1])) (by norm_num)

/-- The background of the paper: corrected seed plus `K` fillers. -/
def embBackground (I : Finset ℕ) (n z : ℕ → ℝ) (j : ℕ → ℤ) (a : ℝ) (K : ℕ) :
    ℤ → ℝ → ℝ :=
  tp12e_background (tp12c_correctedSeed I n z j a) tp12e_filler K

theorem embBackground_measurable (I : Finset ℕ) (n z : ℕ → ℝ) (j : ℕ → ℤ)
    (a : ℝ) (K : ℕ) (J : ℤ) : Measurable (embBackground I n z j a K J) :=
  tp12e_background_measurable _ _ K
    (fun J => tp12c_correctedSeed_measurable I n z j a J) tp12e_filler_measurable J

theorem embUpper_local (I : Finset ℕ) (n z : ℕ → ℝ) (j : ℕ → ℤ)
    (a : ℝ) (K : ℕ) (J : ℤ) (R : ℝ) (hR : 0 ≤ R) :
    IntegrableOn (fun u => embBackground I n z j a K J u + tp12e_W J u)
      (Icc 0 R) volume := by
  obtain ⟨M, hM⟩ := (((emb_correctedSeed_bounded I n z j a J).add
    ((emb_filler_bounded J).const_mul (K : ℝ))).add (emb_W_bounded J)) R hR
  have hc : IntegrableOn (fun _ : ℝ => M) (Icc 0 R) volume :=
    continuousOn_const.integrableOn_Icc
  refine Integrable.mono' hc
    ((embBackground_measurable I n z j a K J).add
      (tp12e_W_measurable J)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with u hu
  exact hM u hu.1 hu.2

/-- The `NormalizedInputs` built from the actual background and envelope. -/
def embInputs (I : Finset ℕ) (n z : ℕ → ℝ) (j : ℕ → ℤ) (a : ℝ) (K : ℕ)
    (hpos : ∀ J u, 0 ≤ u → 0 < embBackground I n z j a K J u - tp12e_W J u)
    (hrec : ∀ J, IntegrableOn
      (fun u => (embBackground I n z j a K J u - tp12e_W J u)⁻¹) (Ioi 0))
    (hsum : Summable (fun J => ∫ u : ℝ in Ioi 0,
      (embBackground I n z j a K J u - tp12e_W J u)⁻¹)) :
    NormalizedInputs ℤ where
  p0 := embBackground I n z j a K
  W := tp12e_W
  p0meas := embBackground_measurable I n z j a K
  Wmeas := tp12e_W_measurable
  positive := by
    intro J
    rw [tp12e_halfline_measure]
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    have hu' : (0 : ℝ) < u := hu
    exact ⟨tp12e_W_positive J u hu', hpos J u hu'.le⟩
  upperLocal := fun J R hR => embUpper_local I n z j a K J R hR
  recInt := fun J => integrableOn_Ici_iff_integrableOn_Ioi.mpr (hrec J)
  recSum := hsum

/-- The conclusion of Proposition 2.1 for given inputs and kernel: a fixed
point of the discretization map, with cancellation of the continuum, the
density bound, and a positive, injective, locally finite set of atoms. -/
def EmbDiscretization (P : NormalizedInputs ℤ) (K : Kernels ℤ) : Prop :=
  ∃ hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1),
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
        (z.1 : ℝ) z.2 ≤ R}.Finite)

/-- Proposition 2.1 for the actual modular kernel and background, for every
sufficiently large number of fillers. No kernel, Schauder, positivity or
budget hypothesis remains. Modular invariance is not claimed here. -/
theorem emb_discretization_exists (I : Finset ℕ)
    (z n : ℕ → ℝ) (j : ℕ → ℤ) (a : ℝ)
    (ha : 0 < a)
    (hn : ∀ i ∈ I, 0 ≤ n i)
    (hp : ∀ i ∈ I, -a < z i + (j i : ℝ))
    (hm : ∀ i ∈ I, -a < z i - (j i : ℝ))
    (hl : ∃ i ∈ I, 1 ≤ n i ∧ z i + (j i : ℝ) < -a/4)
    (hh : ∃ i ∈ I, 1 ≤ n i ∧ z i - (j i : ℝ) < -a/4) :
    ∃ N : ℕ, ∀ K : ℕ, N ≤ K → ∃ P : NormalizedInputs ℤ,
      P.p0 = embBackground I n z j a K ∧ P.W = tp12e_W ∧
      EmbDiscretization P embKernels := by
  obtain ⟨N, hN⟩ := tp12c_gateD_manuscript_certificate I z n j a ha hn hp hm hl hh
  refine ⟨N, fun K hK => ?_⟩
  obtain ⟨hpos, hrec, hsum, hbudget, -⟩ := hN K hK
  refine ⟨embInputs I n z j a K hpos hrec hsum, rfl, rfl, tp12e_weight_measurable, ?_⟩
  exact proposition_2_1_fixedpoint_schauder_discharged
    (embInputs I n z j a K hpos hrec hsum) embKernels
    tp12e_weight_measurable tp12e_thermal_weight_finite hbudget

end
end WP14.Terminal
