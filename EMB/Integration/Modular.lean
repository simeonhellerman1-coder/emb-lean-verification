import Mathlib
import EMB.Integration.Background

/-! Exact discretization with full modular invariance (Step E). -/

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

/-- Invariance under the two generators is invariance under `SL(2,ℤ)`. -/
theorem emb_modular_of_generators (F : EmbTau → ℂ)
    (hS : ∀ t, F (tp12e_Spoint t) = F t) (hT : ∀ t, F (tp11_translation t) = F t)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : UpperHalfPlane) :
    F (tp12e_upperPoint (g • z)) = F (tp12e_upperPoint z) := by
  let H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
    { carrier := {g | ∀ z : UpperHalfPlane,
        F (tp12e_upperPoint (g • z)) = F (tp12e_upperPoint z)}
      one_mem' := fun z => by rw [one_smul]
      mul_mem' := fun {a b} ha hb z => by
        rw [MulAction.mul_smul, ha (b • z), hb z]
      inv_mem' := fun {a} ha z => by
        have h := ha (a⁻¹ • z)
        rw [smul_inv_smul] at h
        exact h.symm }
  have hle : Subgroup.closure {ModularGroup.S, ModularGroup.T} ≤ H := by
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · intro z
      rw [tp12e_upperPoint_S]
      exact hS _
    · intro z
      have h : tp12e_upperPoint (ModularGroup.T • z) =
          tp11_translation (tp12e_upperPoint z) := by
        apply Subtype.ext
        apply Prod.ext
        · exact ModularGroup.re_T_smul z
        · exact ModularGroup.im_T_smul z
      rw [h]
      exact hT _
  have hg : g ∈ H := hle (by
    rw [Matrix.SpecialLinearGroup.SL2Z_generators]
    exact Subgroup.mem_top g)
  exact hg z

/-- A purely discrete spectrum obtained from the inputs `P` and the kernel `K`:
fixed point of the discretization map, no residual continuum, positive distinct
locally finite new primaries, thermal convergence at every temperature, and a
reduced partition function invariant under all of `SL(2,ℤ)`. -/
def EmbModularSpectrum (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (S : TP11SignedDiscrete) : Prop :=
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
      (∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : UpperHalfPlane),
        embZ A f S (tp12e_upperPoint (g • z)) = embZ A f S (tp12e_upperPoint z))

/-- Proposition 3.1 of the paper in shifted variables `z = E`, `j = J`: the
hypotheses say `h, h̄ > 0` for every seed primary and that both chiral minima
are below `3a/8`. For every sufficiently large number `K` of threshold scalars
there is a discrete modular invariant completion. -/
theorem emb_modular_completion (I : Finset ℕ)
    (z n : ℕ → ℝ) (j : ℕ → ℤ) (a : ℝ)
    (ha : 0 < a)
    (hn : ∀ i ∈ I, 0 ≤ n i)
    (hp : ∀ i ∈ I, -a < z i + (j i : ℝ))
    (hm : ∀ i ∈ I, -a < z i - (j i : ℝ))
    (hl : ∃ i ∈ I, 1 ≤ n i ∧ z i + (j i : ℝ) < -a/4)
    (hh : ∃ i ∈ I, 1 ≤ n i ∧ z i - (j i : ℝ) < -a/4) :
    ∃ N : ℕ, ∀ K : ℕ, N ≤ K → ∃ P : NormalizedInputs ℤ,
      P.p0 = embBackground I n z j a (K + 2) ∧ P.W = tp12e_W ∧
      EmbModularSpectrum P embKernels
        (tp12e_combinedDiscrete (tp12c_physicalSeedDiscrete I a z n j) K) := by
  obtain ⟨N, hN⟩ := tp12c_gateD_manuscript_certificate I z n j a ha hn hp hm hl hh
  refine ⟨N, fun K hK => ?_⟩
  obtain ⟨hpos, hrec, hsum, hbudget, -⟩ := hN (K + 2) (by omega)
  let P := embInputs I n z j a (K + 2) hpos hrec hsum
  have hg : EmbGrowth (fun J u => P.p0 J u + P.W J u) :=
    embUpper_growth I n z j a (K + 2)
  have hmeas : ∀ J, Measurable (fun u => P.p0 J u + P.W J u) :=
    fun J => (P.p0meas J).add (P.Wmeas J)
  let act : Bool → EmbTau → EmbTau := fun b => if b then tp12e_Spoint else tp11_translation
  have h := proposition_2_1_final_without_granted_schauder P embKernels
    tp12e_weight_measurable tp12e_thermal_weight_finite hbudget
    (fun b hb J => integrableOn_Ici_iff_integrableOn_Ioi.mpr
      (hg.row_integrable hmeas b hb J))
    (fun b hb => hg.row_summable b hb)
    (tp12e_combinedDiscrete (tp12c_physicalSeedDiscrete I a z n j) K)
    act
    (by
      intro e g t
      cases g
      · exact tp11_T_background_invariant P _ e t
      · exact emb_background_S I a z n j K e t)
    (by
      dsimp only
      intro f e g t z
      cases g
      · exact tp11_T_cellwise_invariant P embKernels tp12e_weight_measurable f e t z
      · exact emb_cell_S _ f e t z)
  dsimp only at h
  obtain ⟨T, f, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨P, rfl, rfl, tp12e_weight_measurable, T, f, h1, h2, h3, h4, h5, h6, h7, h8,
    emb_modular_of_generators _ (fun t => h9 true t) (fun t => h9 false t)⟩

end
end WP14.Terminal
