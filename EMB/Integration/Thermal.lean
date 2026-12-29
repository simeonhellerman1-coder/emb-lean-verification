import Mathlib
import EMB.Integration.Existence

/-! Thermal convergence for the actual background, and the resulting spectrum
with its reduced partition function.

Bookkeeping of the threshold scalars. `tp12c_correctedSeed` balances the seed
primaries and the two spin `±1` vacuum terms, but not the spin 0 vacuum terms,
whose total mass is 2. Relative to the seed density of the paper it therefore
contains twice the balancing density together with its modular images, whose
reduced partition function is an invariant plus `2 √y`. This is the reading of
two scalars at threshold. Hence `K + 2` units of filler go with `K` threshold
scalars, and that is the pairing used below. -/

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

/-- Growth at most exponential in the square root of the energy, uniformly in spin. -/
def EmbGrowth (f : ℤ → ℝ → ℝ) : Prop :=
  ∃ A c : ℝ, 0 ≤ A ∧ 0 ≤ c ∧ ∀ (J : ℤ) (u : ℝ), 0 ≤ u →
    |f J u| ≤ A * Real.exp (c * Real.sqrt (|(J : ℝ)| + u^2))

theorem EmbGrowth.add {f g : ℤ → ℝ → ℝ} (hf : EmbGrowth f) (hg : EmbGrowth g) :
    EmbGrowth (fun J u => f J u + g J u) := by
  obtain ⟨A, c, hA, hc, h⟩ := hf
  obtain ⟨B, d, hB, hd, k⟩ := hg
  refine ⟨A + B, c + d, add_nonneg hA hB, add_nonneg hc hd, fun J u hu => ?_⟩
  have hx := Real.sqrt_nonneg (|(J : ℝ)| + u^2)
  have e1 : Real.exp (c * Real.sqrt (|(J : ℝ)| + u^2)) ≤
      Real.exp ((c + d) * Real.sqrt (|(J : ℝ)| + u^2)) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hd hx])
  have e2 : Real.exp (d * Real.sqrt (|(J : ℝ)| + u^2)) ≤
      Real.exp ((c + d) * Real.sqrt (|(J : ℝ)| + u^2)) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hc hx])
  have h1 := (h J u hu).trans (mul_le_mul_of_nonneg_left e1 hA)
  have h2 := (k J u hu).trans (mul_le_mul_of_nonneg_left e2 hB)
  calc
    _ ≤ |f J u| + |g J u| := abs_add_le _ _
    _ ≤ _ := by rw [add_mul]; exact add_le_add h1 h2

theorem EmbGrowth.const_mul {f : ℤ → ℝ → ℝ} (r : ℝ) (hf : EmbGrowth f) :
    EmbGrowth (fun J u => r * f J u) := by
  obtain ⟨A, c, hA, hc, h⟩ := hf
  refine ⟨|r| * A, c, mul_nonneg (abs_nonneg r) hA, hc, fun J u hu => ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h J u hu) (abs_nonneg r)

theorem embGrowth_zero : EmbGrowth (fun _ _ => 0) :=
  ⟨0, 0, le_rfl, le_rfl, fun J u _ => by simp⟩

theorem EmbGrowth.sum (I : Finset ℕ) (f : ℕ → ℤ → ℝ → ℝ)
    (hf : ∀ i, EmbGrowth (f i)) : EmbGrowth (fun J u => ∑ i ∈ I, f i J u) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using embGrowth_zero
  | insert i s hi ih =>
    have h := (hf i).add ih
    simpa only [Finset.sum_insert hi] using h

theorem emb_le_exp (x : ℝ) : x ≤ Real.exp x := by
  linarith [Real.add_one_le_exp x]

/-- Division by the ray Jacobian preserves the growth bound, with constants. -/
theorem emb_ray_bound (N : ℤ → ℝ → ℝ) (D d : ℝ) (hD : 0 ≤ D) (hd : 0 ≤ d)
    (h : ∀ (J : ℤ) (u : ℝ), 0 ≤ u → |N J u| ≤
      D * (|(J : ℝ)| + u^2) * Real.exp (d * Real.sqrt (|(J : ℝ)| + u^2))) :
    ∀ (J : ℤ) (u : ℝ), 0 ≤ u →
      |2 * N J u / Real.sqrt (2*|(J : ℝ)| + u^2)| ≤
        2*D * Real.exp ((d + 1) * Real.sqrt (|(J : ℝ)| + u^2)) := by
  intro J u hu
  have hE : 0 ≤ |(J : ℝ)| + u^2 := by positivity
  have hx := Real.sqrt_nonneg (|(J : ℝ)| + u^2)
  have hxx := Real.mul_self_sqrt hE
  have hxs : Real.sqrt (|(J : ℝ)| + u^2) ≤ Real.sqrt (2*|(J : ℝ)| + u^2) :=
    Real.sqrt_le_sqrt (by linarith [abs_nonneg (J : ℝ)])
  have hN := h J u hu
  rw [add_mul, one_mul, Real.exp_add]
  generalize Real.sqrt (|(J : ℝ)| + u^2) = x at *
  rcases (Real.sqrt_nonneg (2*|(J : ℝ)| + u^2)).eq_or_lt with h0 | h0
  · rw [← h0, div_zero, abs_zero]
    positivity
  · rw [abs_div, abs_of_pos h0, div_le_iff₀ h0, abs_mul, abs_two]
    have h1 : |(J : ℝ)| + u^2 ≤ Real.exp x * Real.sqrt (2*|(J : ℝ)| + u^2) := by
      rw [← hxx]
      exact mul_le_mul (emb_le_exp x) hxs hx (Real.exp_pos x).le
    have h2 : 0 ≤ D * Real.exp (d * x) := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    calc
      2 * |N J u| ≤ 2 * (D * (|(J : ℝ)| + u^2) * Real.exp (d * x)) := by linarith
      _ = 2 * (D * Real.exp (d * x) * (|(J : ℝ)| + u^2)) := by ring
      _ ≤ 2 * (D * Real.exp (d * x) *
          (Real.exp x * Real.sqrt (2*|(J : ℝ)| + u^2))) := by linarith
      _ = _ := by ring

theorem emb_ray_growth (N : ℤ → ℝ → ℝ) (D d : ℝ) (hD : 0 ≤ D) (hd : 0 ≤ d)
    (h : ∀ (J : ℤ) (u : ℝ), 0 ≤ u → |N J u| ≤
      D * (|(J : ℝ)| + u^2) * Real.exp (d * Real.sqrt (|(J : ℝ)| + u^2))) :
    EmbGrowth (fun J u => 2 * N J u / Real.sqrt (2*|(J : ℝ)| + u^2)) :=
  ⟨2*D, d + 1, by positivity, by positivity, emb_ray_bound N D d hD hd h⟩

theorem emb_sqrt_two_bound (E t : ℝ) (hE : 0 ≤ E) (ht : t ≤ E) :
    Real.sqrt (E + t) ≤ 2 * Real.sqrt E := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt hE]

/-- The growth constants of an image density depend only on a bound for `|z|`. -/
theorem embImageRay_growth_uniform (Z : ℝ) (hZ : 0 ≤ Z) (j : ℤ) :
    ∃ A c : ℝ, 0 ≤ A ∧ 0 ≤ c ∧ ∀ z : ℝ, |z| ≤ Z → ∀ (J : ℤ) (u : ℝ), 0 ≤ u →
      |embImageRay z j J u| ≤ A * Real.exp (c * Real.sqrt (|(J : ℝ)| + u^2)) := by
  let C := Z + |(j : ℝ)|
  have hc : 0 ≤ C := by dsimp [C]; positivity
  let Q := ∑' n : ℕ, 1 / ((n : ℝ)+1)^2
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨2*(8*Real.pi^2*C*Q), 2*Real.pi*Real.sqrt C*4 + 1, by positivity,
    by positivity, fun z hz => ?_⟩
  have hc1 : |z+(j : ℝ)| ≤ C := (abs_add_le _ _).trans (by dsimp [C]; linarith)
  have hc2 : |z-(j : ℝ)| ≤ C := (abs_sub _ _).trans (by dsimp [C]; linarith)
  refine emb_ray_bound
    (fun J u => tp12b_allImages z (|(J : ℝ)| + u^2) j J)
    (8*Real.pi^2*C*Q) (2*Real.pi*Real.sqrt C*4) (by positivity) (by positivity) ?_
  intro J u hu
  have hE : 0 ≤ |(J : ℝ)| + u^2 := by positivity
  have h := (tp12b_concrete_tail_bound z (|(J : ℝ)| + u^2) C C j J 0
    (emb_energy_plus J u) (emb_energy_minus J u) hc1 hc2 hc
    ((neg_le_abs _).trans hc1) ((neg_le_abs _).trans hc2)).2.2
  have hbound : |tp12b_allImages z (|(J : ℝ)| + u^2) j J| ≤
      (8*Real.pi^2*C*(|(J : ℝ)| + u^2) *
        Real.exp (2*Real.pi*Real.sqrt C *
          (Real.sqrt (|(J : ℝ)| + u^2+(J : ℝ))+
            Real.sqrt (|(J : ℝ)| + u^2-(J : ℝ))))) *
        (∑' n : ℕ, 1 / ((n : ℝ)+1)^2) := by
    simpa [tp12b_allImages] using h
  have h1 := emb_sqrt_two_bound (|(J : ℝ)| + u^2) (J : ℝ) hE
    (by linarith [emb_energy_minus J u])
  have h2 := emb_sqrt_two_bound (|(J : ℝ)| + u^2) (-(J : ℝ)) hE
    (by linarith [emb_energy_plus J u])
  rw [← sub_eq_add_neg] at h2
  have h3 : Real.exp (2*Real.pi*Real.sqrt C *
      (Real.sqrt (|(J : ℝ)| + u^2+(J : ℝ))+Real.sqrt (|(J : ℝ)| + u^2-(J : ℝ)))) ≤
      Real.exp (2*Real.pi*Real.sqrt C*4 * Real.sqrt (|(J : ℝ)| + u^2)) := by
    apply Real.exp_le_exp.mpr
    have hp : 0 ≤ 2*Real.pi*Real.sqrt C := by positivity
    have := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hp
    nlinarith
  have h4 : 0 ≤ 8*Real.pi^2*C*(|(J : ℝ)| + u^2) := by positivity
  have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 h4) hQ
  refine hbound.trans (h5.trans (le_of_eq ?_))
  dsimp [Q]
  ring

theorem embImageRay_growth (z : ℝ) (j : ℤ) :
    EmbGrowth (fun J u => embImageRay z j J u) := by
  obtain ⟨A, c, hA, hc, h⟩ := embImageRay_growth_uniform |z| (abs_nonneg z) j
  exact ⟨A, c, hA, hc, h z le_rfl⟩

theorem embBalanceRay_growth (j : ℤ) :
    EmbGrowth (fun J u => embBalanceRay j J u) := by
  let Q : ℝ := 8*Real.pi^2*(2*|(j : ℝ)|+4) * ∑' n : ℕ, 1 / ((n : ℝ)+1)^2
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine emb_ray_growth
    (fun J u => tp12b_balancingImage (|(J : ℝ)| + u^2) j J) Q 0 hQ le_rfl ?_
  intro J u _
  rw [zero_mul, Real.exp_zero, mul_one]
  have h := tp12b_balancing_integrated_physical (|(J : ℝ)| + u^2) j J
    (emb_energy_plus J u) (emb_energy_minus J u)
  calc
    _ ≤ _ := h
    _ = _ := by dsimp [Q]; ring

theorem emb_signedSpinMass_abs (I : Finset ℕ) (n : ℕ → ℝ) (j : ℕ → ℤ) (J : ℤ) :
    |tp12c_signedSpinMass I n j J| ≤ (∑ i ∈ I, |n i|) + 2 := by
  have h0 : |∑ i ∈ I, if j i = J then n i else 0| ≤ ∑ i ∈ I, |n i| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    split_ifs
    · exact le_rfl
    · simp
  have h1 : |(if J = 1 then (1:ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
  have h2 : |(if J = -1 then (1:ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
  rw [abs_le] at *
  unfold tp12c_signedSpinMass
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

theorem emb_correctedSeed_growth (I : Finset ℕ) (n z : ℕ → ℝ) (j : ℕ → ℤ) (a : ℝ) :
    EmbGrowth (tp12c_correctedSeed I n z j a) := by
  have hd : EmbGrowth (fun J u =>
      (-tp12c_signedSpinMass I n j J) * tp12c_directBalance u) := by
    have hs : 0 ≤ (∑ i ∈ I, |n i|) + 2 := by
      have := Finset.sum_nonneg (fun i (_ : i ∈ I) => abs_nonneg (n i))
      linarith
    refine ⟨((∑ i ∈ I, |n i|) + 2) * 6, 0, by positivity, le_rfl, fun J u _ => ?_⟩
    rw [zero_mul, Real.exp_zero, mul_one, abs_mul, abs_neg]
    apply mul_le_mul (emb_signedSpinMass_abs I n j J) _ (abs_nonneg _) hs
    rw [abs_of_nonneg (tp12c_directBalance_bound u).1]
    exact (tp12c_directBalance_bound u).2
  have hsum := EmbGrowth.sum I
    (fun i J u => n i * (embImageRay (z i) (j i) J u + (-1) * embBalanceRay (j i) J u))
    (fun i => ((embImageRay_growth (z i) (j i)).add
      ((embBalanceRay_growth (j i)).const_mul (-1))).const_mul (n i))
  have h := ((((((((embImageRay_growth (-a) 0).add
    ((embImageRay_growth (1-a) 1).const_mul (-1))).add
    ((embImageRay_growth (1-a) (-1)).const_mul (-1))).add
    (embImageRay_growth (2-a) 0)).add hsum).add
    (embBalanceRay_growth 1)).add (embBalanceRay_growth (-1))).add hd)
  obtain ⟨A, c, hA, hc, hb⟩ := h
  refine ⟨A, c, hA, hc, fun J u hu => ?_⟩
  rw [emb_correctedSeed_expand]
  exact hb J u hu

theorem emb_filler_growth : EmbGrowth tp12e_filler := by
  obtain ⟨D, hD, h⟩ := tp12e_filler_polynomial_bound
  refine ⟨D*2, 1, by positivity, zero_le_one, fun J u hu => ?_⟩
  have hE : 0 ≤ |(J : ℝ)| + u^2 := by positivity
  have hq := Real.quadratic_le_exp_of_nonneg (Real.sqrt_nonneg (|(J : ℝ)| + u^2))
  have hsq := Real.sq_sqrt hE
  have hx := Real.sqrt_nonneg (|(J : ℝ)| + u^2)
  rw [abs_of_pos (tp12e_filler_pos J u hu), one_mul, mul_assoc]
  exact (h J u hu).trans (mul_le_mul_of_nonneg_left (by nlinarith) hD.le)

theorem emb_W_growth : EmbGrowth tp12e_W := by
  refine ⟨2, 1, by norm_num, zero_le_one, fun J u hu => ?_⟩
  have hn : 0 ≤ tp12e_W J u := by unfold tp12e_W; positivity
  rw [abs_of_nonneg hn, one_mul]
  exact (tp12c_physical_envelope_closed_bound J u hu).trans
    (mul_le_mul_of_nonneg_left (emb_le_exp _) (by norm_num))

theorem embUpper_growth (I : Finset ℕ) (n z : ℕ → ℝ) (j : ℕ → ℤ) (a : ℝ) (K : ℕ) :
    EmbGrowth (fun J u => embBackground I n z j a K J u + tp12e_W J u) :=
  ((emb_correctedSeed_growth I n z j a).add
    (emb_filler_growth.const_mul (K : ℝ))).add emb_W_growth

/-- The Boltzmann factor beats the growth at every positive temperature. -/
theorem EmbGrowth.thermal {f : ℤ → ℝ → ℝ} (hf : EmbGrowth f) (b : ℝ) (hb : 0 < b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (J : ℤ) (u : ℝ), 0 ≤ u →
      |f J u| * Real.exp (-b * (|(J : ℝ)| + u^2)) ≤
        M * Real.exp (-(b/2) * Real.sqrt |(J : ℝ)|) * Real.exp (-(b/2) * u) := by
  obtain ⟨A, c, hA, hc, h⟩ := hf
  refine ⟨A * Real.exp (c^2/(2*b) + b/2), by positivity, fun J u hu => ?_⟩
  have hE : 0 ≤ |(J : ℝ)| + u^2 := by positivity
  have hx := Real.sq_sqrt hE
  have hs := Real.sq_sqrt (abs_nonneg (J : ℝ))
  have key : c * Real.sqrt (|(J : ℝ)| + u^2) + -b * (|(J : ℝ)| + u^2) ≤
      (c^2/(2*b) + b/2) + -(b/2) * Real.sqrt |(J : ℝ)| + -(b/2) * u := by
    have h1 : 0 ≤ (b/2) * (Real.sqrt (|(J : ℝ)| + u^2) - c/b)^2 := by positivity
    have h2 : ∀ x : ℝ, (b/2) * (x - c/b)^2 =
        (b/2) * x^2 - c * x + c^2/(2*b) := by
      intro x
      field_simp
      ring
    have h3 : Real.sqrt |(J : ℝ)| + u ≤ (|(J : ℝ)| + u^2) + 1 := by
      nlinarith [sq_nonneg (Real.sqrt |(J : ℝ)| - 1/2), sq_nonneg (u - 1/2)]
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ b/2)
    rw [h2, hx] at h1
    nlinarith
  calc
    _ ≤ (A * Real.exp (c * Real.sqrt (|(J : ℝ)| + u^2))) *
        Real.exp (-b * (|(J : ℝ)| + u^2)) :=
      mul_le_mul_of_nonneg_right (h J u hu) (Real.exp_pos _).le
    _ = A * Real.exp (c * Real.sqrt (|(J : ℝ)| + u^2) + -b * (|(J : ℝ)| + u^2)) := by
      rw [Real.exp_add]; ring
    _ ≤ A * Real.exp ((c^2/(2*b) + b/2) + -(b/2) * Real.sqrt |(J : ℝ)| + -(b/2) * u) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr key) hA
    _ = _ := by rw [Real.exp_add, Real.exp_add]; ring

theorem EmbGrowth.row_integrable {f : ℤ → ℝ → ℝ} (hf : EmbGrowth f)
    (hm : ∀ J, Measurable (f J)) (b : ℝ) (hb : 0 < b) (J : ℤ) :
    IntegrableOn (fun u => f J u * Real.exp (-b * (|(J : ℝ)| + u^2))) (Ioi 0) volume := by
  obtain ⟨M, _, h⟩ := hf.thermal b hb
  have hi := (tp12c_radial_exp_integrable (b/2) (by positivity)).const_mul
    (M * Real.exp (-(b/2) * Real.sqrt |(J : ℝ)|))
  have he : Measurable (fun u : ℝ => Real.exp (-b * (|(J : ℝ)| + u^2))) := by fun_prop
  refine Integrable.mono' hi ((hm J).mul he).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact h J u (le_of_lt hu)

theorem EmbGrowth.row_summable {f : ℤ → ℝ → ℝ} (hf : EmbGrowth f)
    (b : ℝ) (hb : 0 < b) :
    Summable (fun J : ℤ => ∫ u in Ioi (0 : ℝ),
      f J u * Real.exp (-b * (|(J : ℝ)| + u^2)) ∂volume) := by
  obtain ⟨M, hM, h⟩ := hf.thermal b hb
  have ha : 0 < b/2 := by positivity
  refine Summable.of_norm_bounded _
    ((tp12c_radial_spin_summable (b/2) ha).mul_left (M * (b/2))) ?_
  intro J
  have hi := (tp12c_radial_exp_integrable (b/2) ha).const_mul
    (M * Real.exp (-(b/2) * Real.sqrt |(J : ℝ)|))
  have h1 : ‖∫ u in Ioi (0 : ℝ),
      f J u * Real.exp (-b * (|(J : ℝ)| + u^2)) ∂volume‖ ≤
      ∫ u in Ioi (0 : ℝ), M * Real.exp (-(b/2) * Real.sqrt |(J : ℝ)|) *
        Real.exp (-(b/2) * u) ∂volume := by
    apply norm_integral_le_of_norm_le hi
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact h J u (le_of_lt hu)
  refine h1.trans ?_
  rw [integral_const_mul, tp12c_radial_exp_integral (b/2) ha]
  have h2 : M * (b/2) * (Real.exp (-(b/2) * Real.sqrt |(J : ℝ)|) *
      (Real.sqrt |(J : ℝ)| / (b/2) + 1 / (b/2)^2)) =
      M * Real.exp (-(b/2) * Real.sqrt |(J : ℝ)|) * Real.sqrt |(J : ℝ)| +
      M * Real.exp (-(b/2) * Real.sqrt |(J : ℝ)|) * (1/(b/2)) := by
    field_simp
    ring
  rw [h2]
  have h3 : 0 ≤ M * Real.exp (-(b/2) * Real.sqrt |(J : ℝ)|) * Real.sqrt |(J : ℝ)| := by
    positivity
  linarith

/-- Reduced partition function (real and imaginary parts) of a fixed signed
discrete spectrum together with the atoms produced by discretization. -/
def embZ {X : Type*} (A : DensityBand ℤ X) (f : X) (S : TP11SignedDiscrete)
    (t : {t : ℝ × ℝ // 0 < t.2}) : ℂ :=
  Complex.mk
    (Real.sqrt t.val.2 * tsum (fun j => (tp11_fixed_signed_row S false t j) +
      tsum (fun n : ℕ => tp12_partition_probe false t j
        (barycenter (A.p f j) (A.local_rec f j) n))))
    (Real.sqrt t.val.2 * tsum (fun j => (tp11_fixed_signed_row S true t j) +
      tsum (fun n : ℕ => tp12_partition_probe true t j
        (barycenter (A.p f j) (A.local_rec f j) n))))

/-- Everything in Proposition 2.1, with thermal convergence at every positive
temperature and invariance of the partition function under one map `g`. -/
def EmbSpectrum (P : NormalizedInputs ℤ) (K : Kernels ℤ) (S : TP11SignedDiscrete)
    (g : {t : ℝ × ℝ // 0 < t.2} → {t : ℝ × ℝ // 0 < t.2}) : Prop :=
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
        (z.1 : ℝ) z.2 ≤ R}.Finite) ∧
      (∀ b : ℝ, 0 < b → Summable (fun z : ℤ × ℕ =>
        atomWeight A f (fun j => (j : ℝ)) b z.1 z.2)) ∧
      (∀ t, embZ A f S (g t) = embZ A f S t)

/-- For every sufficiently large number `K` of threshold scalars: a discrete
spectrum containing the prescribed seed, the vacuum and the `K` scalars, with
convergent partition function invariant under `τ ↦ τ + 1`. Invariance under
`τ ↦ -1/τ` is not claimed here. -/
theorem emb_spectrum_exists (I : Finset ℕ)
    (z n : ℕ → ℝ) (j : ℕ → ℤ) (a : ℝ)
    (ha : 0 < a)
    (hn : ∀ i ∈ I, 0 ≤ n i)
    (hp : ∀ i ∈ I, -a < z i + (j i : ℝ))
    (hm : ∀ i ∈ I, -a < z i - (j i : ℝ))
    (hl : ∃ i ∈ I, 1 ≤ n i ∧ z i + (j i : ℝ) < -a/4)
    (hh : ∃ i ∈ I, 1 ≤ n i ∧ z i - (j i : ℝ) < -a/4) :
    ∃ N : ℕ, ∀ K : ℕ, N ≤ K → ∃ P : NormalizedInputs ℤ,
      P.p0 = embBackground I n z j a (K + 2) ∧ P.W = tp12e_W ∧
      EmbSpectrum P embKernels
        (tp12e_combinedDiscrete (tp12c_physicalSeedDiscrete I a z n j) K)
        tp11_translation := by
  obtain ⟨N, hN⟩ := tp12c_gateD_manuscript_certificate I z n j a ha hn hp hm hl hh
  refine ⟨N, fun K hK => ?_⟩
  obtain ⟨hpos, hrec, hsum, hbudget, -⟩ := hN (K + 2) (by omega)
  let P := embInputs I n z j a (K + 2) hpos hrec hsum
  have hg : EmbGrowth (fun J u => P.p0 J u + P.W J u) :=
    embUpper_growth I n z j a (K + 2)
  have hmeas : ∀ J, Measurable (fun u => P.p0 J u + P.W J u) :=
    fun J => (P.p0meas J).add (P.Wmeas J)
  have h := proposition_2_1_final_without_granted_schauder P embKernels
    tp12e_weight_measurable tp12e_thermal_weight_finite hbudget
    (fun b hb J => integrableOn_Ici_iff_integrableOn_Ioi.mpr
      (hg.row_integrable hmeas b hb J))
    (fun b hb => hg.row_summable b hb)
    (tp12e_combinedDiscrete (tp12c_physicalSeedDiscrete I a z n j) K)
    (fun _ : Unit => tp11_translation)
    (by
      intro e g t
      exact tp11_T_background_invariant P _ e t)
    (by
      dsimp only
      intro f e g t z
      exact tp11_T_cellwise_invariant P embKernels tp12e_weight_measurable f e t z)
  dsimp only at h
  obtain ⟨T, f, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨P, rfl, rfl, tp12e_weight_measurable, T, f, h1, h2, h3, h4, h5, h6, h7, h8,
    fun t => h9 () t⟩

end
end WP14.Terminal
