import Mathlib
import EMB.Common

/-! Gate C material reused by Gates D and E. -/

open MeasureTheory Set
open scoped ENNReal

namespace WP14.Terminal
noncomputable section

/-!
Gate C (Tower P. XII-B), revision R01.
The scalar part of the physical modular-invariant filler is exactly
K times the constant reduced partition function.  This is a direct
specialization of the already compiler-certified Gaussian identity,
not a new analytic assumption.  The full radius-average and seed
domination remain separate obligations.
-/

theorem tp12b_scalar_filler_gaussian_K (K : ℕ) (y : ℝ) (hy : 0 < y) :
    (K : ℝ) * (2 * Real.sqrt (2 * y) *
      (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(2 * Real.pi * y) * u ^ 2)
        ∂MeasureTheory.volume)) = (K : ℝ) := by
  rw [tp11_emb02_scalar_constant_gaussian y hy]
  ring

theorem tp12b_scalar_filler_density_pos (K : ℕ) (hK : 0 < K) :
    0 < (K : ℝ) * (2 * Real.sqrt 2) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  exact mul_pos hKr (by positivity)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

/-!
Gate C (Tower P. XII-B), revision R02.
Quantitative preliminary components of the manuscript's exterior positivity
argument (3.22)--(3.26). The first theorem proves that the chosen
light-seed growth lies strictly between the leading half-vacuum rate and
the full vacuum rate. The second gives an explicit finite cutoff beyond
which a slower exponential cannot cancel more than half the leading
positive exponential. Neither statement assumes physical positivity of
the full balanced relative density; the remaining strip/vacuum-image
and uniform tail estimates are separate Gate C obligations.
-/

theorem tp12b_growth_rate_hierarchy (a bmin bmax : ℝ)
    (ha : 0 < a) (hmin : a / 4 < bmin)
    (horder : bmin ≤ bmax) (hmax : bmax < a) :
    (2 * Real.pi * Real.sqrt a) / 2 <
        2 * Real.pi * Real.sqrt bmin ∧
      2 * Real.pi * Real.sqrt bmin ≤
        2 * Real.pi * Real.sqrt bmax ∧
      2 * Real.pi * Real.sqrt bmax <
        2 * Real.pi * Real.sqrt a := by
  have hbmin : 0 < bmin := by linarith
  have hbmax : 0 < bmax := lt_of_lt_of_le hbmin horder
  have hra : 0 ≤ Real.sqrt a := Real.sqrt_nonneg _
  have hrmin : 0 ≤ Real.sqrt bmin := Real.sqrt_nonneg _
  have hrmax : 0 ≤ Real.sqrt bmax := Real.sqrt_nonneg _
  have hsa : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha.le
  have hsmin : (Real.sqrt bmin) ^ 2 = bmin := Real.sq_sqrt hbmin.le
  have hsmax : (Real.sqrt bmax) ^ 2 = bmax := Real.sq_sqrt hbmax.le
  have hhalf : Real.sqrt a / 2 < Real.sqrt bmin := by nlinarith
  have hupper : Real.sqrt bmax < Real.sqrt a := by nlinarith
  have hpi : 0 < 2 * Real.pi := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have h := mul_lt_mul_of_pos_left hhalf hpi
    nlinarith
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt horder) hpi.le
  · exact mul_lt_mul_of_pos_left hupper hpi

theorem tp12b_eventual_exponential_margin
    (C D α β L : ℝ) (hC : 0 < C) (hD : 0 < D)
    (hgap : β < α)
    (hL : max 0 (Real.log (2 * D / C) / (α - β)) ≤ L) :
    C / 2 * Real.exp (α * L) ≤
      C * Real.exp (α * L) - D * Real.exp (β * L) := by
  have hrate : 0 < α - β := sub_pos.mpr hgap
  have hratio : 0 < 2 * D / C := by positivity
  have hcut : Real.log (2 * D / C) / (α - β) ≤ L :=
    le_trans (le_max_right _ _) hL
  have hlog : Real.log (2 * D / C) ≤ (α - β) * L := by
    have h := (div_le_iff₀ hrate).mp hcut
    nlinarith
  have hbound : 2 * D / C ≤ Real.exp ((α - β) * L) := by
    calc
      2 * D / C = Real.exp (Real.log (2 * D / C)) :=
        (Real.exp_log hratio).symm
      _ ≤ Real.exp ((α - β) * L) := (Real.exp_le_exp).mpr hlog
  have hscaled : 2 * D ≤ C * Real.exp ((α - β) * L) := by
    have h := (div_le_iff₀ hC).mp hbound
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right hscaled
    (le_of_lt (Real.exp_pos (β * L)))
  have hexp : Real.exp (α * L) =
      Real.exp ((α - β) * L) * Real.exp (β * L) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  nlinarith

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

-- Appendix G (G.4): exact factorization of the vacuum chiral difference.
theorem tp12b_vacuum_chiral_factor (A B x : ℝ) :
    (Real.exp (A*x) + Real.exp (-A*x))/2 -
      (Real.exp (B*x) + Real.exp (-B*x))/2 =
    (1-Real.exp (-(A-B)*x)) *
      (1-Real.exp (-(A+B)*x)) * Real.exp (A*x)/2 := by
  have h1 : Real.exp (-(A-B)*x) * Real.exp (A*x) =
      Real.exp (B*x) := by rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-(A+B)*x) * Real.exp (A*x) =
      Real.exp (-B*x) := by rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (-(A-B)*x) * Real.exp (-(A+B)*x) *
      Real.exp (A*x) = Real.exp (-A*x) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc
    _ = (Real.exp (A*x) + Real.exp (-A*x) -
        Real.exp (B*x) - Real.exp (-B*x)) / 2 := by ring
    _ = (Real.exp (A*x) + Real.exp (-(A-B)*x) *
          Real.exp (-(A+B)*x) * Real.exp (A*x) -
        Real.exp (-(A-B)*x) * Real.exp (A*x) -
        Real.exp (-(A+B)*x) * Real.exp (A*x)) / 2 := by
          rw [h1, h2, h3]
    _ = (1-Real.exp (-(A-B)*x)) *
        (1-Real.exp (-(A+B)*x)) * Real.exp (A*x)/2 := by ring

def tp12b_vacuumCoefficient (A B δ : ℝ) : ℝ :=
  (1-Real.exp (-(A-B)*δ)) * (1-Real.exp (-(A+B)*δ))/2

theorem tp12b_vacuumCoefficient_pos (A B δ : ℝ)
    (hB : 0 ≤ B) (hAB : B < A) (hδ : 0 < δ) :
    0 < tp12b_vacuumCoefficient A B δ := by
  have h1 : Real.exp (-(A-B)*δ) < 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_lt_exp.mpr
    exact mul_neg_of_neg_of_pos (by linarith) hδ
  have h2 : Real.exp (-(A+B)*δ) < 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_lt_exp.mpr
    exact mul_neg_of_neg_of_pos (by linarith) hδ
  unfold tp12b_vacuumCoefficient
  exact div_pos (mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)) (by norm_num)

theorem tp12b_vacuum_chiral_lower (A B δ x : ℝ)
    (hB : 0 ≤ B) (hAB : B < A) (hδ : 0 < δ) (hx : δ ≤ x) :
    tp12b_vacuumCoefficient A B δ * Real.exp (A*x) ≤
    (Real.exp (A*x) + Real.exp (-A*x))/2 -
      (Real.exp (B*x) + Real.exp (-B*x))/2 := by
  have h1 : Real.exp (-(A-B)*x) ≤ Real.exp (-(A-B)*δ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx (by linarith))
  have h2 : Real.exp (-(A+B)*x) ≤ Real.exp (-(A+B)*δ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx (by linarith))
  have h3 : 0 ≤ 1-Real.exp (-(A-B)*δ) := by
    have h : Real.exp (-(A-B)*δ) ≤ Real.exp 0 :=
      Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
    rw [Real.exp_zero] at h
    linarith
  have h4 : 0 ≤ 1-Real.exp (-(A+B)*x) := by
    have h : Real.exp (-(A+B)*x) ≤ Real.exp 0 :=
      Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hδ.le.trans hx))
    rw [Real.exp_zero] at h
    linarith
  have hleft : 1-Real.exp (-(A-B)*δ) ≤
      1-Real.exp (-(A-B)*x) := sub_le_sub_left h1 1
  have hright : 1-Real.exp (-(A+B)*δ) ≤
      1-Real.exp (-(A+B)*x) := sub_le_sub_left h2 1
  have hright_nonneg : 0 ≤ 1-Real.exp (-(A+B)*δ) := by
    have hp := tp12b_vacuumCoefficient_pos A B δ hB hAB hδ
    have hexp : Real.exp (-(A+B)*δ) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (mul_neg_of_neg_of_pos (by linarith) hδ)
    linarith
  have hprod :
      (1-Real.exp (-(A-B)*δ)) * (1-Real.exp (-(A+B)*δ)) ≤
      (1-Real.exp (-(A-B)*x)) * (1-Real.exp (-(A+B)*x)) := by
    calc
      _ ≤ (1-Real.exp (-(A-B)*x)) * (1-Real.exp (-(A+B)*δ)) :=
        mul_le_mul_of_nonneg_right hleft hright_nonneg
      _ ≤ (1-Real.exp (-(A-B)*x)) * (1-Real.exp (-(A+B)*x)) := by
        apply mul_le_mul_of_nonneg_left hright
        have hh : Real.exp (-(A-B)*x) ≤ 1 := by
          rw [← Real.exp_zero]
          apply Real.exp_le_exp.mpr
          have hx0 : 0 ≤ x := le_trans hδ.le hx
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hx0
        linarith
  have hh := mul_le_mul_of_nonneg_right hprod (Real.exp_pos (A*x)).le
  rw [tp12b_vacuum_chiral_factor]
  unfold tp12b_vacuumCoefficient
  linarith

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

-- Appendix G: first light-primary image, with the opposite chiral factor
-- bounded below by one half in the threshold strip.
theorem tp12b_light_first_image_lower (r X q : ℝ) (hq : 1/2 ≤ q) :
    Real.exp (r*X)/2 - 2 ≤
      2 * ((Real.exp (r*X) + Real.exp (-(r*X)))/2 * q - 1) := by
  have hp : 0 ≤ (Real.exp (r*X) + Real.exp (-(r*X)))/2 := by positivity
  have h := mul_le_mul_of_nonneg_left hq hp
  have he := Real.exp_pos (-(r*X))
  linarith

theorem tp12b_strip_cos_lower (θ : ℝ) (hθ : |θ| ≤ Real.pi/3) :
    1/2 ≤ Real.cos θ := by
  have hp := Real.pi_pos
  have h := Real.strictAntiOn_cos.antitoneOn
    (show |θ| ∈ Set.Icc (0 : ℝ) Real.pi from ⟨abs_nonneg _, by linarith⟩)
    (show Real.pi/3 ∈ Set.Icc (0 : ℝ) Real.pi from ⟨by linarith, by linarith⟩) hθ
  rw [Real.cos_pi_div_three, Real.cos_abs] at h
  exact h

theorem tp12b_strip_light_uniform (r r0 X v δ q : ℝ)
    (hr0 : 0 ≤ r0) (hr : r0 ≤ r) (hX : 0 ≤ X)
    (hv : v ≤ δ) (hq : 1/2 ≤ q) :
    Real.exp (-r0*δ)/2 * Real.exp (r0*(X+v)) - 2 ≤
      2 * ((Real.exp (r*X) + Real.exp (-(r*X)))/2 * q - 1) := by
  have harg : -r0*δ + r0*(X+v) ≤ r*X := by
    have h1 := mul_le_mul_of_nonneg_left hv hr0
    have h2 := mul_le_mul_of_nonneg_right hr hX
    linarith
  have he := Real.exp_le_exp.mpr harg
  rw [Real.exp_add] at he
  have h := tp12b_light_first_image_lower r X q hq
  calc
    _ ≤ Real.exp (r*X)/2 - 2 := by linarith
    _ ≤ _ := h

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

-- Appendix G (G.5), the full first vacuum image outside the strip.
theorem tp12b_vacuum_first_image_lower (A B δ X v : ℝ)
    (hB : 0 ≤ B) (hAB : B < A) (hδ : 0 < δ)
    (hX : δ ≤ X) (hv : δ ≤ v) :
    2 * (tp12b_vacuumCoefficient A B δ)^2 * Real.exp (A*(X+v)) ≤
    2 * (((Real.exp (A*X)+Real.exp (-A*X))/2) -
         ((Real.exp (B*X)+Real.exp (-B*X))/2)) *
        (((Real.exp (A*v)+Real.exp (-A*v))/2) -
         ((Real.exp (B*v)+Real.exp (-B*v))/2)) := by
  have hc := tp12b_vacuumCoefficient_pos A B δ hB hAB hδ
  have hx := tp12b_vacuum_chiral_lower A B δ X hB hAB hδ hX
  have hy := tp12b_vacuum_chiral_lower A B δ v hB hAB hδ hv
  have hp : 0 ≤ tp12b_vacuumCoefficient A B δ * Real.exp (A*X) :=
    mul_nonneg hc.le (Real.exp_pos _).le
  have hq : 0 ≤ tp12b_vacuumCoefficient A B δ * Real.exp (A*v) :=
    mul_nonneg hc.le (Real.exp_pos _).le
  have hh := mul_le_mul hx hy hq (hp.trans hx)
  have he : Real.exp (A*(X+v)) = Real.exp (A*X)*Real.exp (A*v) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  nlinarith only [hh]

-- Common coefficient in (G.8), with both region estimates retained.
theorem tp12b_exterior_common_bound (C δ r L v ρ : ℝ)
    (hC : 0 < C)
    (hout : δ ≤ v → C^2 * Real.exp (r*L) ≤ ρ)
    (hin : v ≤ δ → Real.exp (-r*δ)/4 * Real.exp (r*L) ≤ ρ) :
    0 < min (C^2) (Real.exp (-r*δ)/4) ∧
    min (C^2) (Real.exp (-r*δ)/4) * Real.exp (r*L) ≤ ρ := by
  constructor
  · exact lt_min (by positivity) (by positivity)
  · rcases le_total δ v with h | h
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le).trans (hout h)
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le).trans (hin h)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

-- The real cosine branch of the balanced chiral kernel.
theorem tp12b_cos_sub_one_bound (x : ℝ) :
    |Real.cos x - 1| ≤ x^2/2 := by
  have hc := Real.cos_le_one x
  have hs : |Real.sin (x/2)| ≤ |x/2| := Real.abs_sin_le_abs
  have hs2 : (Real.sin (x/2))^2 ≤ (x/2)^2 := by
    calc
      _ = |Real.sin (x/2)|^2 := (sq_abs _).symm
      _ ≤ |x/2|^2 := by gcongr
      _ = _ := sq_abs _
  have hd := Real.cos_two_mul (x/2)
  rw [show 2*(x/2)=x by ring] at hd
  have hpy := Real.sin_sq_add_cos_sq (x/2)
  rw [abs_of_nonpos (sub_nonpos.mpr hc)]
  linarith

-- Exact product subtraction used for the two chiral factors in (3.6).
theorem tp12b_balanced_product_bound (p q A B U : ℝ)
    (hp : |p-1| ≤ A) (hq : |q-1| ≤ B) (hu : |q| ≤ U) :
    |p*q-1| ≤ A*U+B := by
  have ha : 0 ≤ A := (abs_nonneg _).trans hp
  calc
    |p*q-1| = |(p-1)*q+(q-1)| := by congr 1; ring
    _ ≤ |(p-1)*q|+|q-1| := abs_add_le _ _
    _ = |p-1| * |q| + |q-1| := by rw [abs_mul]
    _ ≤ A*U+B := add_le_add (mul_le_mul hp hu (abs_nonneg _) ha) hq

-- Both above-threshold chiral inputs: no exponential loss.
theorem tp12b_balanced_cosine_bound (x y : ℝ) :
    |Real.cos x * Real.cos y - 1| ≤ (x^2+y^2)/2 := by
  have h := tp12b_balanced_product_bound (Real.cos x) (Real.cos y)
    (x^2/2) (y^2/2) 1 (tp12b_cos_sub_one_bound x)
    (tp12b_cos_sub_one_bound y) (abs_le.mpr ⟨Real.neg_one_le_cos y, Real.cos_le_one y⟩)
  linarith

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

-- Hyperbolic chiral factor, written in its exact exponential form.
theorem tp12b_hyperbolic_sub_one_bound (x : ℝ) (hx : 0 ≤ x) :
    |(Real.exp x + Real.exp (-x))/2 - 1| ≤ x^2/2 * Real.exp x := by
  have h₁ : 1 ≤ Real.exp x := by
    simpa using Real.exp_le_exp.mpr hx
  have h₂ : 1 - Real.exp (-x) ≤ x := by
    linarith [Real.add_one_le_exp (-x)]
  have h₃ : 0 ≤ 1 - Real.exp (-x) := by
    have h : Real.exp (-x) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    simpa using sub_nonneg.mpr h
  have h₄ : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h₅ : (1 - Real.exp (-x))^2 ≤ x^2 := by
    nlinarith [mul_nonneg h₃ (sub_nonneg.mpr h₂), mul_nonneg hx (sub_nonneg.mpr h₂)]
  have he : (Real.exp x + Real.exp (-x))/2 - 1 =
      (1 - Real.exp (-x))^2 / 2 * Real.exp x := by
    nlinarith [h₄, congrArg (fun z : ℝ => z * Real.exp (-x)) h₄]
  rw [he, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos x).le

theorem tp12b_hyperbolic_abs_bound (x : ℝ) (hx : 0 ≤ x) :
    |(Real.exp x + Real.exp (-x))/2| ≤ Real.exp x := by
  rw [abs_of_nonneg (by positivity)]
  have h := Real.exp_le_exp.mpr (show -x ≤ x by linarith)
  linarith

theorem tp12b_balanced_hyperbolic_bound (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |((Real.exp x + Real.exp (-x))/2) *
      ((Real.exp y + Real.exp (-y))/2) - 1| ≤
      (x^2+y^2)/2 * Real.exp (x+y) := by
  have h := tp12b_balanced_product_bound _ _ _ _ _
    (tp12b_hyperbolic_sub_one_bound x hx)
    (tp12b_hyperbolic_sub_one_bound y hy)
    (tp12b_hyperbolic_abs_bound y hy)
  have he : 1 ≤ Real.exp x := by simpa using Real.exp_le_exp.mpr hx
  have hh := mul_le_mul_of_nonneg_right he (show 0 ≤ y^2/2 * Real.exp y by positivity)
  rw [Real.exp_add]
  nlinarith only [h, hh]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12b_balanced_mixed_bound (x y : ℝ) (hy : 0 ≤ y) :
    |Real.cos x * ((Real.exp y + Real.exp (-y))/2) - 1| ≤
      (x^2+y^2)/2 * Real.exp y := by
  have h := tp12b_balanced_product_bound _ _ _ _ _
    (tp12b_cos_sub_one_bound x)
    (tp12b_hyperbolic_sub_one_bound y hy)
    (tp12b_hyperbolic_abs_bound y hy)
  linarith only [h, show x^2/2 * Real.exp y + y^2/2 * Real.exp y =
    (x^2+y^2)/2 * Real.exp y by ring]

-- The two branches of the entire cosine in (3.6).
def tp12b_chiralFactor (b : Bool) (x : ℝ) : ℝ :=
  if b then (Real.exp x + Real.exp (-x))/2 else Real.cos x

theorem tp12b_balanced_all_branches (b c : Bool) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |tp12b_chiralFactor b x * tp12b_chiralFactor c y - 1| ≤
      (x^2+y^2)/2 * Real.exp ((if b then x else 0)+(if c then y else 0)) := by
  cases b <;> cases c
  · simpa [tp12b_chiralFactor] using tp12b_balanced_cosine_bound x y
  · simpa [tp12b_chiralFactor] using tp12b_balanced_mixed_bound x y hy
  · simpa [tp12b_chiralFactor, mul_comm, add_comm] using tp12b_balanced_mixed_bound y x hx
  · simpa [tp12b_chiralFactor] using tp12b_balanced_hyperbolic_bound x y hx hy

-- Physical squared frequencies: z±j and E±J in (3.6).
theorem tp12b_physical_frequency_budget (z j E J m C : ℝ)
    (hm : 0 < m) (hp : 0 ≤ E+J) (hn : 0 ≤ E-J)
    (h₁ : |z+j| ≤ C) (h₂ : |z-j| ≤ C) :
    ((2*Real.pi/m * Real.sqrt (|z+j| * (E+J)))^2 +
     (2*Real.pi/m * Real.sqrt (|z-j| * (E-J)))^2)/2 ≤
      4*Real.pi^2*C*E/m^2 := by
  have ha := Real.sq_sqrt (mul_nonneg (abs_nonneg (z+j)) hp)
  have hb := Real.sq_sqrt (mul_nonneg (abs_nonneg (z-j)) hn)
  have h := add_le_add (mul_le_mul_of_nonneg_right h₁ hp)
    (mul_le_mul_of_nonneg_right h₂ hn)
  rw [mul_pow, mul_pow, ha, hb]
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ (2*Real.pi/m)^2 by positivity)
  calc
    _ ≤ (2*Real.pi/m)^2 * (C*(E+J)+C*(E-J))/2 := by linarith only [hh]
    _ = _ := by field_simp; ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

def tp12b_physicalChiral (z e m : ℝ) : ℝ :=
  tp12b_chiralFactor (decide (z < 0))
    (2*Real.pi/m * Real.sqrt (|z| * e))

def tp12b_physicalBalanced (z j E J m : ℝ) : ℝ :=
  tp12b_physicalChiral (z+j) (E+J) m *
  tp12b_physicalChiral (z-j) (E-J) m - 1

theorem tp12b_chiral_growth_budget (z e m B : ℝ)
    (hm : 0 < m) (he : 0 ≤ e) (hB : 0 ≤ B) (hz : -z ≤ B) :
    (if decide (z < 0) then 2*Real.pi/m * Real.sqrt (|z| * e) else 0) ≤
      2*Real.pi/m * Real.sqrt B * Real.sqrt e := by
  by_cases h : z < 0
  · simp only [h, decide_true, Bool.true_eq, if_true]
    rw [abs_of_neg h, Real.sqrt_mul (by linarith : 0 ≤ -z)]
    have hh := Real.sqrt_le_sqrt hz
    calc
      _ = (2*Real.pi/m * Real.sqrt (-z)) * Real.sqrt e := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hh (by positivity)) (Real.sqrt_nonneg _)
  · simp [h]
    positivity

-- Appendix D (D.10), with the actual signed chiral inputs.
theorem tp12b_physical_balanced_bound (z j E J m C B : ℝ)
    (hm : 0 < m) (hp : 0 ≤ E+J) (hn : 0 ≤ E-J)
    (hc₁ : |z+j| ≤ C) (hc₂ : |z-j| ≤ C)
    (hB : 0 ≤ B) (hb₁ : -(z+j) ≤ B) (hb₂ : -(z-j) ≤ B) :
    |tp12b_physicalBalanced z j E J m| ≤
      (4*Real.pi^2*C*E/m^2) *
        Real.exp (2*Real.pi/m * Real.sqrt B *
          (Real.sqrt (E+J)+Real.sqrt (E-J))) := by
  let x := 2*Real.pi/m * Real.sqrt (|z+j| * (E+J))
  let y := 2*Real.pi/m * Real.sqrt (|z-j| * (E-J))
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have h := tp12b_balanced_all_branches (decide (z+j < 0))
    (decide (z-j < 0)) x y hx hy
  have hq : (x^2+y^2)/2 ≤ 4*Real.pi^2*C*E/m^2 :=
    tp12b_physical_frequency_budget z j E J m C hm hp hn hc₁ hc₂
  have h₁ := tp12b_chiral_growth_budget (z+j) (E+J) m B hm hp hB hb₁
  have h₂ := tp12b_chiral_growth_budget (z-j) (E-J) m B hm hn hB hb₂
  have hg : (if decide (z+j < 0) then x else 0) +
      (if decide (z-j < 0) then y else 0) ≤
      2*Real.pi/m * Real.sqrt B * (Real.sqrt (E+J)+Real.sqrt (E-J)) := by
    dsimp [x,y]
    linarith only [h₁,h₂, show 2*Real.pi/m * Real.sqrt B * (Real.sqrt (E+J)+Real.sqrt (E-J)) =
      2*Real.pi/m * Real.sqrt B * Real.sqrt (E+J) +
      2*Real.pi/m * Real.sqrt B * Real.sqrt (E-J) by ring]
  exact h.trans (mul_le_mul hq (Real.exp_le_exp.mpr hg) (Real.exp_pos _).le
    ((show 0 ≤ (x^2+y^2)/2 by positivity).trans hq))

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12b_inverse_square_summable :
    Summable (fun n : ℕ => 1 / ((n : ℝ)+1)^2) := by
  have h := (Real.summable_one_div_nat_add_rpow 1 2).2 (by norm_num)
  simpa [Real.rpow_natCast] using h

theorem tp12b_weighted_image_bound (z j E J m m0 C B S : ℝ)
    (hm0 : 0 < m0) (hm : m0 ≤ m)
    (hp : 0 ≤ E+J) (hn : 0 ≤ E-J)
    (hc₁ : |z+j| ≤ C) (hc₂ : |z-j| ≤ C)
    (hB : 0 ≤ B) (hb₁ : -(z+j) ≤ B) (hb₂ : -(z-j) ≤ B)
    (hS : |S| ≤ m) :
    |2*S/m * tp12b_physicalBalanced z j E J m| ≤
      (8*Real.pi^2*C*E *
        Real.exp (2*Real.pi/m0 * Real.sqrt B *
          (Real.sqrt (E+J)+Real.sqrt (E-J)))) / m^2 := by
  have hm' : 0 < m := lt_of_lt_of_le hm0 hm
  have hC : 0 ≤ C := (abs_nonneg _).trans hc₁
  have hE : 0 ≤ E := by linarith
  have h := tp12b_physical_balanced_bound z j E J m C B hm' hp hn hc₁ hc₂ hB hb₁ hb₂
  have hd : 2*Real.pi/m ≤ 2*Real.pi/m0 :=
    div_le_div_of_nonneg_left (by positivity) hm0 hm
  have hg := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg B))
    (add_nonneg (Real.sqrt_nonneg (E+J)) (Real.sqrt_nonneg (E-J)))
  have hw : |2*S/m| ≤ 2 := by
    rw [abs_div, abs_mul, abs_of_pos hm', abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    apply (div_le_iff₀ hm').2
    linarith
  rw [abs_mul]
  calc
    _ ≤ 2 * |tp12b_physicalBalanced z j E J m| :=
      mul_le_mul_of_nonneg_right hw (abs_nonneg _)
    _ ≤ 2 * ((4*Real.pi^2*C*E/m^2) *
      Real.exp (2*Real.pi/m * Real.sqrt B *
        (Real.sqrt (E+J)+Real.sqrt (E-J)))) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ ≤ 2 * ((4*Real.pi^2*C*E/m^2) *
      Real.exp (2*Real.pi/m0 * Real.sqrt B *
        (Real.sqrt (E+J)+Real.sqrt (E-J)))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hg) (by positivity)) (by norm_num)
    _ = _ := by ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12b_tail_inverse_square_summable (k : ℕ) :
    Summable (fun n : ℕ => 1 / ((n : ℝ)+ (k : ℝ)+1)^2) := by
  apply Summable.of_nonneg_of_le (fun n => by positivity)
    (fun n => ?_) tp12b_inverse_square_summable
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  have hk : 0 ≤ (k : ℝ) := by positivity
  have hn : 0 ≤ (n : ℝ) := by positivity
  nlinarith

theorem tp12b_physical_tail_bound (z j E J C B : ℝ) (k : ℕ)
    (S : ℕ → ℝ)
    (hp : 0 ≤ E+J) (hn : 0 ≤ E-J)
    (hc₁ : |z+j| ≤ C) (hc₂ : |z-j| ≤ C)
    (hB : 0 ≤ B) (hb₁ : -(z+j) ≤ B) (hb₂ : -(z-j) ≤ B)
    (hS : ∀ n : ℕ, |S n| ≤ (n : ℝ)+(k : ℝ)+1) :
    let m0 := (k : ℝ)+1
    let A := 8*Real.pi^2*C*E *
      Real.exp (2*Real.pi/m0 * Real.sqrt B *
        (Real.sqrt (E+J)+Real.sqrt (E-J)))
    let f := fun n : ℕ => 2*S n/((n : ℝ)+(k : ℝ)+1) *
      tp12b_physicalBalanced z j E J ((n : ℝ)+(k : ℝ)+1)
    Summable (fun n => |f n|) ∧ Summable f ∧
      |∑' n, f n| ≤ A * ∑' n : ℕ, 1 / ((n : ℝ)+(k : ℝ)+1)^2 := by
  dsimp only
  let A := 8*Real.pi^2*C*E *
      Real.exp (2*Real.pi/((k : ℝ)+1) * Real.sqrt B *
        (Real.sqrt (E+J)+Real.sqrt (E-J)))
  let f := fun n : ℕ => 2*S n/((n : ℝ)+(k : ℝ)+1) *
      tp12b_physicalBalanced z j E J ((n : ℝ)+(k : ℝ)+1)
  have hC : 0 ≤ C := (abs_nonneg _).trans hc₁
  have hE : 0 ≤ E := by linarith
  have hmaj : ∀ n : ℕ, |f n| ≤ A * (1 / ((n : ℝ)+(k : ℝ)+1)^2) := by
    intro n
    have h := tp12b_weighted_image_bound z j E J
      ((n : ℝ)+(k : ℝ)+1) ((k : ℝ)+1) C B (S n)
      (by positivity) (by
        have hh : 0 ≤ (n : ℝ) := by positivity
        linarith)
      hp hn hc₁ hc₂ hB hb₁ hb₂ (hS n)
    simpa only [f,A,div_eq_mul_inv,one_mul] using h
  have hs := (tp12b_tail_inverse_square_summable k).mul_left A
  have ha : Summable (fun n => |f n|) :=
    Summable.of_nonneg_of_le (fun n => abs_nonneg _) hmaj hs
  have hf : Summable f :=
    Summable.of_norm_bounded _ ha (fun n => by rw [Real.norm_eq_abs])
  refine ⟨ha,hf,?_⟩
  change |∑' n, f n| ≤ A * ∑' n : ℕ, 1 / ((n : ℝ)+(k : ℝ)+1)^2
  calc
    _ ≤ ∑' n, |f n| := by
      simpa only [Real.norm_eq_abs] using
        (norm_tsum_le_tsum_norm (f := f) (by simpa only [Real.norm_eq_abs] using ha))
    _ ≤ ∑' n : ℕ, A * (1 / ((n : ℝ)+(k : ℝ)+1)^2) :=
      ha.tsum_le_tsum hmaj hs
    _ = _ := tsum_mul_left

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

-- Real part of the Kloosterman sum, indexed by invertible residues.
def tp12b_kloosterman (J j : ℤ) (m : ℕ) : ℝ :=
  ∑ d ∈ (Finset.range m).filter (fun d => Nat.Coprime d m),
    Real.cos (2*Real.pi *
      ((J : ℝ)*(d : ℝ)+(j : ℝ)*((Nat.findGreatest
        (fun r => (d*r)%m = 1%m) m : ℕ) : ℝ))/(m : ℝ))

theorem tp12b_kloosterman_bound (J j : ℤ) (m : ℕ) :
    |tp12b_kloosterman J j m| ≤ (m : ℝ) := by
  unfold tp12b_kloosterman
  calc
    _ ≤ ∑ d ∈ (Finset.range m).filter (fun d => Nat.Coprime d m),
      |Real.cos (2*Real.pi *
      ((J : ℝ)*(d : ℝ)+(j : ℝ)*((Nat.findGreatest
        (fun r => (d*r)%m = 1%m) m : ℕ) : ℝ))/(m : ℝ))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ (Finset.range m).filter (fun d => Nat.Coprime d m), (1:ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      exact abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (Finset.card_filter_le (Finset.range m) (fun d => Nat.Coprime d m)).trans_eq (Finset.card_range m)

theorem tp12b_kloosterman_one (J j : ℤ) :
    tp12b_kloosterman J j 1 = 1 := by
  simp [tp12b_kloosterman, Nat.findGreatest, Real.cos_int_mul_two_pi, mul_comm]
  <;> rw [show (j : ℝ) * (Real.pi * 2) = (j : ℝ) * (2 * Real.pi) by ring]
  <;> simp [Real.cos_int_mul_two_pi]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12b_concrete_tail_bound (z E C B : ℝ) (j J : ℤ) (k : ℕ)
    (hp : 0 ≤ E+(J : ℝ)) (hn : 0 ≤ E-(J : ℝ))
    (hc₁ : |z+(j : ℝ)| ≤ C) (hc₂ : |z-(j : ℝ)| ≤ C)
    (hB : 0 ≤ B) (hb₁ : -(z+(j : ℝ)) ≤ B) (hb₂ : -(z-(j : ℝ)) ≤ B) :
    let f := fun n : ℕ =>
      2*tp12b_kloosterman J j (n+k+1)/((n : ℝ)+(k : ℝ)+1) *
      tp12b_physicalBalanced z (j : ℝ) E (J : ℝ) ((n : ℝ)+(k : ℝ)+1)
    Summable (fun n => |f n|) ∧ Summable f ∧
      |∑' n, f n| ≤
        (8*Real.pi^2*C*E *
          Real.exp (2*Real.pi/((k : ℝ)+1) * Real.sqrt B *
            (Real.sqrt (E+(J : ℝ))+Real.sqrt (E-(J : ℝ))))) *
        ∑' n : ℕ, 1 / ((n : ℝ)+(k : ℝ)+1)^2 := by
  exact tp12b_physical_tail_bound z (j : ℝ) E (J : ℝ) C B k
    (fun n => tp12b_kloosterman J j (n+k+1))
    hp hn hc₁ hc₂ hB hb₁ hb₂ (fun n => by
      simpa only [Nat.cast_add, Nat.cast_one] using
        tp12b_kloosterman_bound J j (n+k+1))

theorem tp12b_concrete_first_image (z E : ℝ) (j J : ℤ) :
    2*tp12b_kloosterman J j 1 / 1 *
      tp12b_physicalBalanced z (j : ℝ) E (J : ℝ) 1 =
    2*tp12b_physicalBalanced z (j : ℝ) E (J : ℝ) 1 := by
  rw [tp12b_kloosterman_one]
  ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

def tp12b_higherImage (z E : ℝ) (j J : ℤ) : ℝ :=
  ∑' n : ℕ, 2*tp12b_kloosterman J j (n+1+1)/((n : ℝ)+1+1) *
    tp12b_physicalBalanced z (j : ℝ) E (J : ℝ) ((n : ℝ)+1+1)

theorem tp12b_higherImage_bound (z E C a : ℝ) (j J : ℤ)
    (hp : 0 ≤ E+(J : ℝ)) (hn : 0 ≤ E-(J : ℝ))
    (hc₁ : |z+(j : ℝ)| ≤ C) (hc₂ : |z-(j : ℝ)| ≤ C)
    (ha : 0 ≤ a) (hb₁ : -(z+(j : ℝ)) ≤ a) (hb₂ : -(z-(j : ℝ)) ≤ a) :
    |tp12b_higherImage z E j J| ≤
      (8*Real.pi^2*C*E *
        Real.exp (Real.pi * Real.sqrt a *
          (Real.sqrt (E+(J : ℝ))+Real.sqrt (E-(J : ℝ))))) *
      ∑' n : ℕ, 1 / ((n : ℝ)+1+1)^2 := by
  have h := (tp12b_concrete_tail_bound z E C a j J 1 hp hn hc₁ hc₂ ha hb₁ hb₂).2.2
  simpa [tp12b_higherImage, show 2*Real.pi/((1:ℝ)+1) = Real.pi by ring] using h

-- Finite signed prescribed inputs, including the four vacuum terms.
theorem tp12b_signed_higherImage_bound {ι : Type*} (I : Finset ι)
    (z w : ι → ℝ) (j : ι → ℤ) (J : ℤ) (E C a : ℝ)
    (hp : 0 ≤ E+(J : ℝ)) (hn : 0 ≤ E-(J : ℝ))
    (ha : 0 ≤ a)
    (hc₁ : ∀ i ∈ I, |z i+(j i : ℝ)| ≤ C)
    (hc₂ : ∀ i ∈ I, |z i-(j i : ℝ)| ≤ C)
    (hb₁ : ∀ i ∈ I, -(z i+(j i : ℝ)) ≤ a)
    (hb₂ : ∀ i ∈ I, -(z i-(j i : ℝ)) ≤ a) :
    |∑ i ∈ I, w i * tp12b_higherImage (z i) E (j i) J| ≤
      (∑ i ∈ I, |w i|) *
      ((8*Real.pi^2*C*E *
        Real.exp (Real.pi * Real.sqrt a *
          (Real.sqrt (E+(J : ℝ))+Real.sqrt (E-(J : ℝ))))) *
      ∑' n : ℕ, 1 / ((n : ℝ)+1+1)^2) := by
  let M := (8*Real.pi^2*C*E *
        Real.exp (Real.pi * Real.sqrt a *
          (Real.sqrt (E+(J : ℝ))+Real.sqrt (E-(J : ℝ))))) *
      ∑' n : ℕ, 1 / ((n : ℝ)+1+1)^2
  change |∑ i ∈ I, w i * tp12b_higherImage (z i) E (j i) J| ≤
    (∑ i ∈ I, |w i|) * M
  calc
    _ ≤ ∑ i ∈ I, |w i * tp12b_higherImage (z i) E (j i) J| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ I, |w i| * M := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (tp12b_higherImage_bound (z i) E C a (j i) J hp hn
          (hc₁ i hi) (hc₂ i hi) ha (hb₁ i hi) (hb₂ i hi)) (abs_nonneg _)
    _ = _ := (Finset.sum_mul I (fun i => |w i|) M).symm

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

def tp12b_allImages (z E : ℝ) (j J : ℤ) : ℝ :=
  ∑' n : ℕ, 2*tp12b_kloosterman J j (n+0+1)/((n : ℝ)+0+1) *
    tp12b_physicalBalanced z (j : ℝ) E (J : ℝ) ((n : ℝ)+0+1)

theorem tp12b_balancing_input_budget (j : ℤ) (u : ℝ)
    (hu : 1 ≤ u) (hu' : u ≤ 2) :
    let z := |(j : ℝ)| + u^2
    0 ≤ z+(j : ℝ) ∧ 0 ≤ z-(j : ℝ) ∧
    |z+(j : ℝ)| ≤ 2*|(j : ℝ)|+4 ∧
    |z-(j : ℝ)| ≤ 2*|(j : ℝ)|+4 := by
  dsimp
  have h₁ := le_abs_self (j : ℝ)
  have h₂ := neg_abs_le (j : ℝ)
  have h₃ : 0 ≤ u^2 := sq_nonneg _
  have h₄ : u^2 ≤ 4 := by nlinarith
  have hp : 0 ≤ |(j : ℝ)|+u^2+(j : ℝ) := by linarith
  have hn : 0 ≤ |(j : ℝ)|+u^2-(j : ℝ) := by linarith
  refine ⟨hp, hn, ?_, ?_⟩
  · rw [abs_of_nonneg hp]
    linarith
  · rw [abs_of_nonneg hn]
    linarith

theorem tp12b_balancing_allImages_bound (u E : ℝ) (j J : ℤ)
    (hu : 1 ≤ u) (hu' : u ≤ 2)
    (hp : 0 ≤ E+(J : ℝ)) (hn : 0 ≤ E-(J : ℝ)) :
    |tp12b_allImages (|(j : ℝ)|+u^2) E j J| ≤
      (8*Real.pi^2*(2*|(j : ℝ)|+4)*E) *
      ∑' n : ℕ, 1 / ((n : ℝ)+1)^2 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := tp12b_balancing_input_budget j u hu hu'
  have h := (tp12b_concrete_tail_bound (|(j : ℝ)|+u^2) E
    (2*|(j : ℝ)|+4) 0 j J 0 hp hn h₃ h₄ (le_refl 0)
    (by linarith) (by linarith)).2.2
  simpa [tp12b_allImages] using h

end
end WP14.Terminal
