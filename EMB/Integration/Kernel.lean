import Mathlib
import EMB.GateB.Kernel
import EMB.GateDE

/-! The actual modular (Kloosterman) kernel, packaged as the `Kernels ℤ`
input that Proposition 2.1 takes. Output coordinate `v` in spin `J` has
energy `E = |J| + v^2`. -/

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal BigOperators
open Wariorge.WeakStarFixedPoint MacM.EMB.C02

theorem emb_energy_plus (J : ℤ) (v : ℝ) : 0 ≤ |(J : ℝ)| + v^2 + (J : ℝ) := by
  linarith [neg_abs_le (J : ℝ), sq_nonneg v]

theorem emb_energy_minus (J : ℤ) (v : ℝ) : 0 ≤ |(J : ℝ)| + v^2 - (J : ℝ) := by
  linarith [le_abs_self (J : ℝ), sq_nonneg v]

theorem emb_kernel_summable (J j : ℤ) (v u : ℝ) :
    Summable (fun n : ℕ => tp12a_physical_coefficient J j n *
      tp12a_summand (tp12a_kr (|(J : ℝ)| + v^2) J j n)
        (tp12a_ku (|(J : ℝ)| + v^2) J j n) (j : ℝ) u) := by
  have h := (tp12a_physical_weighted_summability
    (tp12a_kr (|(J : ℝ)| + v^2) J j) (tp12a_ku (|(J : ℝ)| + v^2) J j)
    (tp12a_physical_coefficient J j) (|(J : ℝ)| + v^2) (by positivity)
    (tp12a_spin_frequency_identity _ J j (emb_energy_plus J v) (emb_energy_minus J v))
    (tp12a_physical_coefficient_bound J j)).mul_right (u^2 + 2*|(j : ℝ)|)
  refine Summable.of_norm_bounded _ h ?_
  intro n
  generalize tp12a_kr (|(J : ℝ)| + v^2) J j n = a
  generalize tp12a_ku (|(J : ℝ)| + v^2) J j n = b
  have hz := tp12a_summand_zero_majorant a b (j : ℝ) u
  rw [Real.norm_eq_abs, abs_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine hz.trans ?_
  nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg u),
    mul_nonneg (sq_nonneg a) (abs_nonneg (j : ℝ)),
    mul_nonneg (sq_nonneg b) (sq_nonneg u),
    mul_nonneg (sq_nonneg b) (abs_nonneg (j : ℝ))]

theorem emb_kernel_measurable (J j : ℤ) :
    Measurable (fun p : ℝ × ℝ =>
      tp12a_normalized_kernel (|(J : ℝ)| + p.1^2) J j p.2) := by
  have hF (n : ℕ) : Measurable (fun p : ℝ × ℝ => tp12a_physical_coefficient J j n *
      tp12a_summand (tp12a_kr (|(J : ℝ)| + p.1^2) J j n)
        (tp12a_ku (|(J : ℝ)| + p.1^2) J j n) (j : ℝ) p.2) := by
    apply Continuous.measurable
    unfold tp12a_summand tp12a_radial tp12a_kr tp12a_ku
    split_ifs <;> fun_prop
  have ht : Measurable (fun p : ℝ × ℝ => ∑' n : ℕ, tp12a_physical_coefficient J j n *
      tp12a_summand (tp12a_kr (|(J : ℝ)| + p.1^2) J j n)
        (tp12a_ku (|(J : ℝ)| + p.1^2) J j n) (j : ℝ) p.2) :=
    measurable_of_tendsto_metrizable
      (fun N => Finset.measurable_sum (Finset.range N) (fun n _ => hF n))
      (tendsto_pi_nhds.2 (fun p =>
        (emb_kernel_summable J j p.1 p.2).hasSum.tendsto_sum_nat))
  have hE : Measurable (fun p : ℝ × ℝ => |(J : ℝ)| + p.1^2) := by fun_prop
  exact ht.div hE

/-- The normalized modular kernel, with the sharp curvature constant. -/
def embKernels : Kernels ℤ where
  C := 8*Real.pi^4/(3*(riemannZeta 3).re)
  nonneg := (abs_nonneg _).trans
    (tp12a_closed_ray_curvature 1 0 0 0 one_pos le_rfl (by norm_num) (by norm_num))
  k := fun J j v u => tp12a_normalized_kernel (|(J : ℝ)| + v^2) J j u
  k1 := fun J j v u => tp12a_normalized_kernel_d (|(J : ℝ)| + v^2) J j u
  k2 := fun J j v u => tp12a_normalized_kernel_dd (|(J : ℝ)| + v^2) J j u
  joint := fun J j => emb_kernel_measurable J j
  good := by
    intro J j
    rw [tp12e_halfline_measure]
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    have hv' : (0 : ℝ) < v := hv
    have hE : 0 < |(J : ℝ)| + v^2 := by positivity
    obtain ⟨h1, h2, h3, -, -⟩ := tp12a_physical_compensation_certificate
      (|(J : ℝ)| + v^2) J j hE (emb_energy_plus J v) (emb_energy_minus J v)
    exact ⟨h1, h2, fun u hu => h3 u hu.le⟩

end
end WP14.Terminal
