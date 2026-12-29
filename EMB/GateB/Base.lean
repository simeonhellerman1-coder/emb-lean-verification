import Mathlib
import EMB.Common

/-! Gate B material reused by Gates D and E. -/

open MeasureTheory Set
open scoped ENNReal

namespace WP14.Terminal

theorem tp12a_physical_envelope_positive (j u : ℝ) (hu : 0 < u) :
    0 < 2 * (|j| + u^2) / Real.sqrt (2 * |j| + u^2) := by
  have he : 0 < |j| + u^2 := by positivity
  have hd : 0 < 2 * |j| + u^2 := by positivity
  exact div_pos (by positivity) (Real.sqrt_pos.2 hd)

theorem tp12a_physical_envelope_growth (j u : ℝ) (hu : 0 < u) :
    2 * (|j| + u^2) / Real.sqrt (2 * |j| + u^2)
      ≤ 2 * Real.sqrt (|j| + u^2) := by
  have he : 0 ≤ |j| + u^2 := by positivity
  have hd : 0 < 2 * |j| + u^2 := by positivity
  have hsd : 0 < Real.sqrt (2 * |j| + u^2) := Real.sqrt_pos.2 hd
  have hse : 0 ≤ Real.sqrt (|j| + u^2) := Real.sqrt_nonneg _
  have hsqe : (Real.sqrt (|j| + u^2))^2 = |j| + u^2 := Real.sq_sqrt he
  have hbase : |j| + u^2 ≤ 2 * |j| + u^2 := by nlinarith [abs_nonneg j]
  have hsqrt : Real.sqrt (|j| + u^2) ≤ Real.sqrt (2 * |j| + u^2) :=
    Real.sqrt_le_sqrt hbase
  have hmul : Real.sqrt (|j| + u^2) * Real.sqrt (|j| + u^2)
      ≤ Real.sqrt (|j| + u^2) * Real.sqrt (2 * |j| + u^2) :=
    mul_le_mul_of_nonneg_left hsqrt hse
  apply (div_le_iff₀ hsd).2
  nlinarith [hmul]

end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12a_radial_curvature_identity (j u : ℝ) (hu : 0 < u) :
    (u / Real.sqrt (u^2 + 2 * |j|))^2 +
      Real.sqrt (u^2 + 2 * |j|) *
        (2 * |j| / (Real.sqrt (u^2 + 2 * |j|))^3) = 1 := by
  have hp : 0 < u^2 + 2 * |j| := by positivity
  have hr : 0 < Real.sqrt (u^2 + 2 * |j|) := Real.sqrt_pos.2 hp
  have hs := Real.sq_sqrt hp.le
  let r := Real.sqrt (u^2 + 2 * |j|)
  change (u / r)^2 + r * (2 * |j| / r^3) = 1
  have hn : r ≠ 0 := ne_of_gt hr
  have hsq : r^2 = u^2 + 2 * |j| := hs
  calc
    _ = (u^2 + 2 * |j|) / r^2 := by field_simp [hn] <;> ring
    _ = 1 := by rw [← hsq]; exact div_self (pow_ne_zero _ hn)

theorem tp12a_radial_slope_bound (j u : ℝ) (hu : 0 < u) :
    |u / Real.sqrt (u^2 + 2 * |j|)| ≤ 1 := by
  have hp : 0 < u^2 + 2 * |j| := by positivity
  have hr : 0 < Real.sqrt (u^2 + 2 * |j|) := Real.sqrt_pos.2 hp
  rw [abs_div, abs_of_pos hu, abs_of_pos hr]
  apply (div_le_iff₀ hr).2
  rw [one_mul]
  have hs := Real.sq_sqrt hp.le
  nlinarith [abs_nonneg j]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12a_cosine_pair_abs (x y : ℝ) :
    |Real.cos x * Real.cos y| + |Real.sin x * Real.sin y| ≤ 1 := by
  rw [abs_mul, abs_mul]
  have hx := Real.sin_sq_add_cos_sq x
  have hy := Real.sin_sq_add_cos_sq y
  have h1 := sq_abs (Real.cos x)
  have h2 := sq_abs (Real.cos y)
  have h3 := sq_abs (Real.sin x)
  have h4 := sq_abs (Real.sin y)
  nlinarith [sq_nonneg (|Real.cos x| - |Real.cos y|),
    sq_nonneg (|Real.sin x| - |Real.sin y|)]

theorem tp12a_cosine_product_curvature_bound
    (a b r p q u : ℝ) (hr : 0 ≤ r) (hq : 0 ≤ q)
    (hc : p^2 + r*q = 1) :
    |-(a^2*p^2+b^2)*Real.cos (a*r)*Real.cos (b*u) +
      2*a*b*p*Real.sin (a*r)*Real.sin (b*u) -
      a*q*Real.sin (a*r)*Real.cos (b*u)| ≤ a^2+b^2 := by
  have hA : 0 ≤ a^2*p^2+b^2 := by positivity
  have hB : |2*a*b*p| ≤ a^2*p^2+b^2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (a*p+b), sq_nonneg (a*p-b)]
  have hC := tp12a_cosine_pair_abs (a*r) (b*u)
  have hD : |a*q*Real.sin (a*r)*Real.cos (b*u)| ≤ a^2*(r*q) := by
    have hs : |Real.sin (a*r)| ≤ |a| * r := by
      simpa [abs_mul, abs_of_nonneg hr] using (Real.abs_sin_le_abs : |Real.sin (a*r)| ≤ |a*r|)
    have ht : |Real.cos (b*u)| ≤ 1 := Real.abs_cos_le_one _
    have haq : 0 ≤ |a| * q := mul_nonneg (abs_nonneg _) hq
    have har : 0 ≤ |a| * r := mul_nonneg (abs_nonneg _) hr
    calc
      |a*q*Real.sin (a*r)*Real.cos (b*u)| =
          |a| * q * |Real.sin (a*r)| * |Real.cos (b*u)| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hq]
      _ ≤ |a| * q * (|a| * r) * |Real.cos (b*u)| := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        exact mul_le_mul_of_nonneg_left hs haq
      _ ≤ |a| * q * (|a| * r) * 1 := by
        exact mul_le_mul_of_nonneg_left ht (mul_nonneg haq har)
      _ = a^2*(r*q) := by rw [← sq_abs a]; ring
  calc
    _ ≤ |-(a^2*p^2+b^2)*Real.cos (a*r)*Real.cos (b*u)| +
        |2*a*b*p*Real.sin (a*r)*Real.sin (b*u)| +
        |a*q*Real.sin (a*r)*Real.cos (b*u)| := by
          calc
            _ ≤ |-(a^2*p^2+b^2)*Real.cos (a*r)*Real.cos (b*u) +
                2*a*b*p*Real.sin (a*r)*Real.sin (b*u)| +
                |a*q*Real.sin (a*r)*Real.cos (b*u)| :=
                  abs_sub _ _
            _ ≤ _ := add_le_add_right (abs_add_le _ _) _
    _ ≤ (a^2*p^2+b^2) *
        (|Real.cos (a*r)*Real.cos (b*u)| + |Real.sin (a*r)*Real.sin (b*u)|)
        + a^2*(r*q) := by
          apply add_le_add _ hD
          rw [mul_add]
          apply add_le_add
          · calc
              |-(a^2*p^2+b^2)*Real.cos (a*r)*Real.cos (b*u)| =
                  |-(a^2*p^2+b^2)| * |Real.cos (a*r)*Real.cos (b*u)| := by
                    simp only [abs_mul, mul_assoc]
              _ = (a^2*p^2+b^2) * |Real.cos (a*r)*Real.cos (b*u)| := by
                    rw [abs_neg, abs_of_nonneg hA]
              _ ≤ _ := le_rfl
          · calc
              |2*a*b*p*Real.sin (a*r)*Real.sin (b*u)| =
                  |2*a*b*p| * |Real.sin (a*r)*Real.sin (b*u)| := by
                    simp only [abs_mul, mul_assoc]
              _ ≤ (a^2*p^2+b^2) * |Real.sin (a*r)*Real.sin (b*u)| :=
                    mul_le_mul_of_nonneg_right hB (abs_nonneg _)
    _ ≤ (a^2*p^2+b^2)*1 + a^2*(r*q) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hC hA) _
    _ = a^2+b^2 := by
      calc
        _ = a^2*(p^2+r*q)+b^2 := by ring
        _ = _ := by rw [hc]; ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12a_cosine_product_first_derivative
    (a b r p u : ℝ) (R : ℝ → ℝ)
    (hR : HasDerivAt R p u) (hv : R u = r) :
    HasDerivAt (fun x => Real.cos (a * R x) * Real.cos (b*x))
      (-Real.sin (a*r)*(a*p)*Real.cos (b*u) +
        Real.cos (a*r)*(-Real.sin (b*u)*b)) u := by
  have h1 := (hR.const_mul a).cos
  have h2 := ((hasDerivAt_id u).const_mul b).cos
  simpa [hv] using h1.mul h2

theorem tp12a_cosine_product_second_derivative
    (a b r p q u : ℝ) (R P : ℝ → ℝ)
    (hR : HasDerivAt R p u) (hP : HasDerivAt P q u)
    (hv : R u = r) (hp : P u = p) :
    HasDerivAt
      (fun x => -Real.sin (a*R x)*(a*P x)*Real.cos (b*x) +
        Real.cos (a*R x)*(-Real.sin (b*x)*b))
      (-(a^2*p^2+b^2)*Real.cos (a*r)*Real.cos (b*u) +
        2*a*b*p*Real.sin (a*r)*Real.sin (b*u) -
        a*q*Real.sin (a*r)*Real.cos (b*u)) u := by
  have h1 := (hR.const_mul a).sin.neg
  have h2 := hP.const_mul a
  have h3 := ((hasDerivAt_id u).const_mul b).cos
  have h4 := (hR.const_mul a).cos
  have h5 := (((hasDerivAt_id u).const_mul b).sin.neg).mul_const b
  have h := ((h1.mul h2).mul h3).add (h4.mul h5)
  rw [hv, hp] at h
  simp only [id_eq] at h
  convert h using 1 <;> ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12a_radial_first_derivative (j u : ℝ) (hu : 0 < u) :
    HasDerivAt (fun x : ℝ => Real.sqrt (x^2 + 2*|j|))
      (u / Real.sqrt (u^2 + 2*|j|)) u := by
  have hp : 0 < u^2 + 2*|j| := by positivity
  have h := ((hasDerivAt_id u).pow 2).add_const (2*|j|)
  have hs := h.sqrt (ne_of_gt hp)
  convert hs using 1 <;> simp only [id_eq] <;>
    field_simp [ne_of_gt (Real.sqrt_pos.2 hp)] <;> ring

theorem tp12a_radial_second_derivative (j u : ℝ) (hu : 0 < u) :
    HasDerivAt (fun x : ℝ => x / Real.sqrt (x^2 + 2*|j|))
      (2*|j| / (Real.sqrt (u^2 + 2*|j|))^3) u := by
  have hp : 0 < u^2 + 2*|j| := by positivity
  have hr : 0 < Real.sqrt (u^2 + 2*|j|) := Real.sqrt_pos.2 hp
  have h := (hasDerivAt_id u).div (tp12a_radial_first_derivative j u hu) (ne_of_gt hr)
  let r := Real.sqrt (u^2 + 2*|j|)
  have hsq : r^2 = u^2 + 2*|j| := Real.sq_sqrt hp.le
  have hn : r ≠ 0 := ne_of_gt hr
  convert h using 1
  change 2*|j| / r^3 = (1*r-u*(u/r))/r^2
  calc
    _ = (r^2-u^2)/r^3 := by rw [hsq]; ring
    _ = _ := by field_simp [hn] <;> ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

def tp12a_radial (j u : ℝ) : ℝ := Real.sqrt (u^2+2*|j|)
def tp12a_summand (a b j u : ℝ) : ℝ :=
  Real.cos (a*tp12a_radial j u)*Real.cos (b*u)-1
def tp12a_summand_d (a b j u : ℝ) : ℝ :=
  -Real.sin (a*tp12a_radial j u)*(a*(u/tp12a_radial j u))*Real.cos (b*u) +
    Real.cos (a*tp12a_radial j u)*(-Real.sin (b*u)*b)
def tp12a_summand_dd (a b j u : ℝ) : ℝ :=
  -(a^2*(u/tp12a_radial j u)^2+b^2)*Real.cos (a*tp12a_radial j u)*Real.cos (b*u) +
    2*a*b*(u/tp12a_radial j u)*Real.sin (a*tp12a_radial j u)*Real.sin (b*u) -
    a*(2*|j|/(tp12a_radial j u)^3)*Real.sin (a*tp12a_radial j u)*Real.cos (b*u)

theorem tp12a_summand_derivative (a b j u : ℝ) (hu : 0 < u) :
    HasDerivAt (tp12a_summand a b j) (tp12a_summand_d a b j u) u := by
  exact (tp12a_cosine_product_first_derivative a b (tp12a_radial j u)
    (u/tp12a_radial j u) u (tp12a_radial j)
    (tp12a_radial_first_derivative j u hu) rfl).sub_const 1

theorem tp12a_summand_second_derivative (a b j u : ℝ) (hu : 0 < u) :
    HasDerivAt (tp12a_summand_d a b j) (tp12a_summand_dd a b j u) u := by
  exact tp12a_cosine_product_second_derivative a b (tp12a_radial j u)
    (u/tp12a_radial j u) (2*|j|/(tp12a_radial j u)^3) u
    (tp12a_radial j) (fun x => x/tp12a_radial j x)
    (tp12a_radial_first_derivative j u hu)
    (tp12a_radial_second_derivative j u hu) rfl rfl

theorem tp12a_summand_curvature (a b j u : ℝ) (hu : 0 < u) :
    |tp12a_summand_dd a b j u| ≤ a^2+b^2 := by
  unfold tp12a_summand_dd
  apply tp12a_cosine_product_curvature_bound
  · exact Real.sqrt_nonneg _
  · unfold tp12a_radial
    positivity
  · exact tp12a_radial_curvature_identity j u hu

theorem tp12a_frequency_square_sum (E J m : ℝ) (hm : m ≠ 0)
    (h₁ : 0 ≤ E+J) (h₂ : 0 ≤ E-J) :
    ((2*Real.pi/m)*Real.sqrt (E+J))^2 +
      ((2*Real.pi/m)*Real.sqrt (E-J))^2 = 8*Real.pi^2*E/m^2 := by
  rw [mul_pow, mul_pow, Real.sq_sqrt h₁, Real.sq_sqrt h₂]
  field_simp [hm] <;> ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12a_summand_first_majorant (a b j u : ℝ) (hu : 0 < u) :
    (abs (tp12a_summand_d a b j u)) ≤ (a^2+b^2)*u := by
  have hr : 0 < tp12a_radial j u := by
    unfold tp12a_radial
    exact Real.sqrt_pos.2 (by positivity)
  have hs : (abs (Real.sin (a*tp12a_radial j u))) ≤ (abs (a)) * tp12a_radial j u := by
    simpa [abs_mul, abs_of_pos hr] using
      (Real.abs_sin_le_abs : (abs (Real.sin (a*tp12a_radial j u))) ≤ (abs (a*tp12a_radial j u)))
  have ht : (abs (Real.sin (b*u))) ≤ (abs (b)) * u := by
    simpa [abs_mul, abs_of_pos hu] using
      (Real.abs_sin_le_abs : (abs (Real.sin (b*u))) ≤ (abs (b*u)))
  have hA : (abs (-Real.sin (a*tp12a_radial j u)*(a*(u/tp12a_radial j u))*Real.cos (b*u))) ≤ a^2*u := by
    rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_div, abs_of_pos hu, abs_of_pos hr]
    calc
      _ ≤ ((abs (a)) * tp12a_radial j u)*((abs (a)) * (u/tp12a_radial j u))*1 := by
        gcongr
        exact Real.abs_cos_le_one _
      _ = a^2*u := by
        field_simp [ne_of_gt hr]
        nlinarith only [congrArg (fun z : ℝ => z * tp12a_radial j u * u) (sq_abs a)]
  have hB : (abs (Real.cos (a*tp12a_radial j u)*(-Real.sin (b*u)*b))) ≤ b^2*u := by
    rw [abs_mul, abs_mul, abs_neg]
    calc
      _ ≤ 1*((abs (b)) * u*(abs (b))) := by
        gcongr
        exact Real.abs_cos_le_one _
      _ = b^2*u := by rw [← sq_abs b]; ring
  unfold tp12a_summand_d
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ a^2*u+b^2*u := add_le_add hA hB
    _ = _ := by ring

theorem tp12a_weighted_curvature_majorant (a b j u c M : ℝ)
    (hu : 0 < u) (hc : (abs (c)) ≤ M) :
    (abs (c*tp12a_summand_dd a b j u)) ≤ M*(a^2+b^2) := by
  rw [abs_mul]
  exact mul_le_mul hc (tp12a_summand_curvature a b j u hu)
    (abs_nonneg _) (le_trans (abs_nonneg _) hc)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12a_cos_sub_one_majorant (x : ℝ) :
    (abs (Real.cos x - 1)) ≤ x^2/2 := by
  have hc : Real.cos x ≤ 1 := Real.cos_le_one x
  have hs : (abs (Real.sin (x/2))) ≤ (abs (x/2)) := Real.abs_sin_le_abs
  have hsq : (Real.sin (x/2))^2 ≤ (x/2)^2 := by
    rw [← sq_abs (Real.sin (x/2)), ← sq_abs (x/2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  have hd := Real.cos_two_mul (x/2)
  have he : 2*(x/2) = x := by ring
  rw [he] at hd
  have ht := Real.sin_sq_add_cos_sq (x/2)
  rw [abs_of_nonpos (sub_nonpos.mpr hc)]
  nlinarith

theorem tp12a_summand_zero_majorant (a b j u : ℝ) :
    (abs (tp12a_summand a b j u)) ≤
      (a^2*(u^2+2*(abs (j)))+b^2*u^2)/2 := by
  let r := tp12a_radial j u
  have hr : r^2 = u^2+2*(abs (j)) := Real.sq_sqrt (by positivity)
  have h1 := tp12a_cos_sub_one_majorant (a*r)
  have h2 := tp12a_cos_sub_one_majorant (b*u)
  change (abs (Real.cos (a*r)*Real.cos (b*u)-1)) ≤ _
  calc
    _ = (abs ((Real.cos (a*r)-1)*Real.cos (b*u)+(Real.cos (b*u)-1))) := by
      congr 1 <;> ring
    _ ≤ (abs ((Real.cos (a*r)-1)*Real.cos (b*u)))+(abs (Real.cos (b*u)-1)) := abs_add_le _ _
    _ ≤ (a*r)^2/2+(b*u)^2/2 := by
      apply add_le_add _ h2
      rw [abs_mul]
      calc
        _ ≤ (abs (Real.cos (a*r)-1)) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
        _ ≤ _ := by simpa using h1
    _ = _ := by rw [mul_pow, hr]; ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

set_option maxHeartbeats 2000000 in
theorem tp12a_totient_majorant_summable :
    Summable (fun n : ℕ => (Nat.totient n : ℝ) / (n : ℝ)^3) := by
  have hsum : Summable (fun n : ℕ => 1 / (n : ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))
  refine Summable.of_nonneg_of_le ?_ ?_ hsum
  · intro n
    positivity
  · intro n
    by_cases hn : n = 0
    · simp [hn]
    · have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have ht : (Nat.totient n : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.totient_le n
      calc
        _ ≤ (n : ℝ) / (n : ℝ)^3 := div_le_div_of_nonneg_right ht (by positivity)
        _ = 1 / (n : ℝ)^2 := by field_simp [ne_of_gt hp] <;> ring

theorem tp12a_series_two_derivatives (a b c : ℕ → ℝ) (j R u : ℝ)
    (hu : u ∈ Ioo (0 : ℝ) R)
    (hs : Summable (fun n => abs (c n) * (a n ^ 2 + b n ^ 2))) :
    HasDerivAt (fun x => ∑' n, c n * tp12a_summand (a n) (b n) j x)
      (∑' n, c n * tp12a_summand_d (a n) (b n) j u) u ∧
    HasDerivAt (fun x => ∑' n, c n * tp12a_summand_d (a n) (b n) j x)
      (∑' n, c n * tp12a_summand_dd (a n) (b n) j u) u := by
  have hfirst (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) R) (n : ℕ) :
      abs (c n * tp12a_summand_d (a n) (b n) j x) ≤
        (abs (c n) * (a n ^ 2 + b n ^ 2)) * R := by
    rw [abs_mul]
    calc
      _ ≤ abs (c n) * ((a n ^ 2 + b n ^ 2) * x) :=
        mul_le_mul_of_nonneg_left (tp12a_summand_first_majorant _ _ _ _ hx.1) (abs_nonneg _)
      _ = (abs (c n) * (a n ^ 2 + b n ^ 2)) * x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hx.2.le (by positivity)
  have hz : Summable (fun n => c n * tp12a_summand (a n) (b n) j u) := by
    apply Summable.of_norm_bounded (fun n => (abs (c n) * (a n ^ 2 + b n ^ 2)) * ((u^2+2*abs j)/2)) (hs.mul_right _)
    intro n
    rw [Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ abs (c n) * ((a n ^ 2 + b n ^ 2) * ((u^2+2*abs j)/2)) :=
        mul_le_mul_of_nonneg_left ((tp12a_summand_zero_majorant (a n) (b n) j u).trans (by
          nlinarith [mul_nonneg (sq_nonneg (b n)) (abs_nonneg j)])) (abs_nonneg _)
      _ = _ := by ring
  have hd : Summable (fun n => c n * tp12a_summand_d (a n) (b n) j u) :=
    Summable.of_norm_bounded _ (hs.mul_right R) (fun n => by simpa [Real.norm_eq_abs, abs_mul] using hfirst u hu n)
  constructor
  · apply hasDerivAt_tsum_of_isPreconnected (hs.mul_right R) isOpen_Ioo (convex_Ioo _ _).isPreconnected
      (fun n x hx => (tp12a_summand_derivative (a n) (b n) j x hx.1).const_mul (c n))
      (fun n x hx => by simpa [Real.norm_eq_abs, abs_mul] using hfirst x hx n) hu hz hu
  · apply hasDerivAt_tsum_of_isPreconnected hs isOpen_Ioo (convex_Ioo _ _).isPreconnected
      (fun n x hx => (tp12a_summand_second_derivative (a n) (b n) j x hx.1).const_mul (c n))
      (fun n x hx => by
        rw [Real.norm_eq_abs]
        exact tp12a_weighted_curvature_majorant _ _ _ _ _ _ hx.1 (le_refl _)) hu hd hu

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12a_physical_weighted_summability (a b c : ℕ → ℝ) (E : ℝ)
    (hE : 0 ≤ E)
    (hf : ∀ n, a n ^ 2 + b n ^ 2 = 8*Real.pi^2*E/(n : ℝ)^2)
    (hc : ∀ n, abs (c n) ≤ 2*(Nat.totient n : ℝ)/(n : ℝ)) :
    Summable (fun n => abs (c n) * (a n ^ 2 + b n ^ 2)) := by
  have hs := tp12a_totient_majorant_summable.mul_left (16*Real.pi^2*E)
  refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ hs
  intro n
  rw [hf n]
  calc
    _ ≤ (2*(Nat.totient n : ℝ)/(n : ℝ)) *
        (8*Real.pi^2*E/(n : ℝ)^2) :=
      mul_le_mul_of_nonneg_right (hc n) (by positivity)
    _ = 16*Real.pi^2*E*((Nat.totient n : ℝ)/(n : ℝ)^3) := by
      by_cases hn : n = 0
      · simp [hn]
      · have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn
        field_simp [hnr] <;> ring

set_option maxHeartbeats 2000000 in
theorem tp12a_physical_series_curvature (a b c : ℕ → ℝ) (E j u : ℝ)
    (hE : 0 ≤ E) (hu : 0 < u)
    (hf : ∀ n, a n ^ 2 + b n ^ 2 = 8*Real.pi^2*E/(n : ℝ)^2)
    (hc : ∀ n, abs (c n) ≤ 2*(Nat.totient n : ℝ)/(n : ℝ)) :
    abs (∑' n, c n * tp12a_summand_dd (a n) (b n) j u) ≤
      16*Real.pi^2*E*(∑' n : ℕ, (Nat.totient n : ℝ)/(n : ℝ)^3) := by
  have hs := tp12a_totient_majorant_summable.mul_left (16*Real.pi^2*E)
  have hb (n : ℕ) : abs (c n * tp12a_summand_dd (a n) (b n) j u) ≤
      16*Real.pi^2*E*((Nat.totient n : ℝ)/(n : ℝ)^3) := by
    calc
      _ ≤ (2*(Nat.totient n : ℝ)/(n : ℝ)) * (a n ^ 2 + b n ^ 2) :=
        tp12a_weighted_curvature_majorant _ _ _ _ _ _ hu (hc n)
      _ = _ := by
        rw [hf n]
        by_cases hn : n = 0
        · simp [hn]
        · have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn
          field_simp [hnr] <;> ring
  have habs : Summable (fun n => abs (c n * tp12a_summand_dd (a n) (b n) j u)) :=
    Summable.of_nonneg_of_le (fun n => abs_nonneg _) hb hs
  have hsum : Summable (fun n => c n * tp12a_summand_dd (a n) (b n) j u) :=
    Summable.of_norm_bounded _ hs (fun n => by simpa only [Real.norm_eq_abs] using hb n)
  calc
    _ ≤ ∑' n, abs (c n * tp12a_summand_dd (a n) (b n) j u) := by
      have hn : Summable (fun n : ℕ => ‖c n * tp12a_summand_dd (a n) (b n) j u‖) := by
        simpa only [Real.norm_eq_abs] using habs
      have hnorm := norm_tsum_le_tsum_norm hn
      simpa only [Real.norm_eq_abs] using hnorm
    _ ≤ ∑' n : ℕ, 16*Real.pi^2*E*((Nat.totient n : ℝ)/(n : ℝ)^3) :=
      tsum_le_tsum hb habs hs
    _ = _ := tsum_mul_left

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12a_physical_frequency_identity (E J : ℝ)
    (h₁ : 0 ≤ E+J) (h₂ : 0 ≤ E-J) (n : ℕ) :
    ((2*Real.pi/(n : ℝ))*Real.sqrt (E+J))^2 +
    ((2*Real.pi/(n : ℝ))*Real.sqrt (E-J))^2 =
      8*Real.pi^2*E/(n : ℝ)^2 := by
  by_cases hn : n = 0
  · simp [hn]
  · exact tp12a_frequency_square_sum E J (n : ℝ) (by exact_mod_cast hn) h₁ h₂

theorem tp12a_normalized_series_certificate (a b c : ℕ → ℝ) (E j u : ℝ)
    (hE : 0 < E) (hu : 0 < u)
    (hf : ∀ n, a n ^ 2 + b n ^ 2 = 8*Real.pi^2*E/(n : ℝ)^2)
    (hc : ∀ n, abs (c n) ≤ 2*(Nat.totient n : ℝ)/(n : ℝ)) :
    HasDerivAt (fun x => (∑' n, c n * tp12a_summand (a n) (b n) j x)/E)
      ((∑' n, c n * tp12a_summand_d (a n) (b n) j u)/E) u ∧
    HasDerivAt (fun x => (∑' n, c n * tp12a_summand_d (a n) (b n) j x)/E)
      ((∑' n, c n * tp12a_summand_dd (a n) (b n) j u)/E) u ∧
    abs ((∑' n, c n * tp12a_summand_dd (a n) (b n) j u)/E) ≤
      16*Real.pi^2*(∑' n : ℕ, (Nat.totient n : ℝ)/(n : ℝ)^3) := by
  have hs := tp12a_physical_weighted_summability a b c E hE.le hf hc
  have hd := tp12a_series_two_derivatives a b c j (u+1) u
    (show u ∈ Ioo (0 : ℝ) (u+1) from ⟨hu, by linarith⟩) hs
  refine ⟨hd.1.div_const E, hd.2.div_const E, ?_⟩
  rw [abs_div, abs_of_pos hE]
  apply (div_le_iff₀ hE).2
  have hb := tp12a_physical_series_curvature a b c E j u hE.le hu hf hc
  calc
    _ ≤ 16*Real.pi^2*E*(∑' n : ℕ, (Nat.totient n : ℝ)/(n : ℝ)^3) := hb
    _ = _ := by ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open scoped LSeries.notation

theorem tp12a_totient_convolution :
    LSeries.convolution (fun n : ℕ => (Nat.totient n : ℂ)) (fun _ => (1 : ℂ)) =
      (fun n : ℕ => (n : ℂ)) := by
  rw [LSeries.convolution_def]
  funext n
  rw [← Nat.map_div_right_divisors, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, mul_one]
  exact_mod_cast Nat.sum_totient n

theorem tp12a_totient_LSeries_product
    (h : LSeriesSummable (fun n : ℕ => (Nat.totient n : ℂ)) 3) :
    LSeries (fun n : ℕ => (n : ℂ)) 3 =
      LSeries (fun n : ℕ => (Nat.totient n : ℂ)) 3 * riemannZeta 3 := by
  have h3 : 1 < (3 : ℂ).re := by norm_num
  have hone : LSeriesSummable (1 : ℕ → ℂ) 3 :=
    LSeriesSummable_one_iff.mpr h3
  have hp := LSeries_convolution' h hone
  change LSeries (LSeries.convolution (fun n : ℕ => (Nat.totient n : ℂ))
    (fun _ => (1 : ℂ))) 3 = _ at hp
  rw [tp12a_totient_convolution, LSeries_one_eq_riemannZeta h3] at hp
  exact hp

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12a_totient_complex_term (n : ℕ) :
    LSeries.term (fun k : ℕ => (Nat.totient k : ℂ)) 3 n =
      (( (Nat.totient n : ℝ)/(n : ℝ)^3 : ℝ) : ℂ) := by
  by_cases hn : n = 0
  · simp [hn, LSeries.term]
  · rw [LSeries.term_of_ne_zero hn]
    change (Nat.totient n : ℂ)/(n : ℂ)^(3 : ℂ) = _
    rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    push_cast
    rfl

theorem tp12a_totient_complex_summable :
    LSeriesSummable (fun n : ℕ => (Nat.totient n : ℂ)) 3 := by
  unfold LSeriesSummable
  apply Summable.of_norm_bounded _ tp12a_totient_majorant_summable
  intro n
  rw [tp12a_totient_complex_term, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]

theorem tp12a_identity_LSeries_three :
    LSeries (fun n : ℕ => (n : ℂ)) 3 = riemannZeta 2 := by
  rw [← LSeries_one_eq_riemannZeta (show 1 < (2 : ℂ).re by norm_num)]
  unfold LSeries
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · simp [hn, LSeries.term]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
    change (n : ℂ)/(n : ℂ)^(3 : ℂ) = 1/(n : ℂ)^(2 : ℂ)
    rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
      show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    field_simp [hnc] <;> ring

theorem tp12a_totient_LSeries_exact :
    LSeries (fun n : ℕ => (Nat.totient n : ℂ)) 3 =
      riemannZeta 2 / riemannZeta 3 := by
  apply (eq_div_iff (riemannZeta_ne_zero_of_one_lt_re
    (show 1 < (3 : ℂ).re by norm_num))).2
  rw [← tp12a_identity_LSeries_three]
  exact (tp12a_totient_LSeries_product tp12a_totient_complex_summable).symm

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

theorem tp12a_zeta_nat_real (k : ℕ) (hk : 1 < k) :
    riemannZeta (k : ℂ) =
      ((∑' n : ℕ, 1 / (n : ℝ)^k : ℝ) : ℂ) := by
  rw [zeta_nat_eq_tsum_of_gt_one hk, Complex.ofReal_tsum]
  push_cast
  rfl

theorem tp12a_totient_real_exact :
    (∑' n : ℕ, (Nat.totient n : ℝ)/(n : ℝ)^3) =
      Real.pi^2 / (6 * (riemannZeta 3).re) := by
  have h := tp12a_totient_LSeries_exact
  unfold LSeries at h
  simp_rw [tp12a_totient_complex_term] at h
  rw [← Complex.ofReal_tsum] at h
  have h2 := tp12a_zeta_nat_real 2 (by decide)
  have h3 := tp12a_zeta_nat_real 3 (by decide)
  norm_num only [Nat.cast_ofNat] at h2 h3
  rw [hasSum_zeta_two.tsum_eq] at h2
  rw [h2, h3] at h
  rw [h3, Complex.ofReal_re]
  have hr := congrArg Complex.re h
  rw [← Complex.ofReal_div, Complex.ofReal_re, Complex.ofReal_re] at hr
  rw [hr]
  ring

theorem tp12a_exact_normalized_curvature (a b c : ℕ → ℝ) (E j u : ℝ)
    (hE : 0 < E) (hu : 0 < u)
    (hf : ∀ n, a n ^ 2 + b n ^ 2 = 8*Real.pi^2*E/(n : ℝ)^2)
    (hc : ∀ n, abs (c n) ≤ 2*(Nat.totient n : ℝ)/(n : ℝ)) :
    abs ((∑' n, c n * tp12a_summand_dd (a n) (b n) j u)/E) ≤
      8*Real.pi^4/(3*(riemannZeta 3).re) := by
  have h := (tp12a_normalized_series_certificate a b c E j u hE hu hf hc).2.2
  rw [tp12a_totient_real_exact] at h
  calc
    _ ≤ _ := h
    _ = _ := by ring

end
end WP14.Terminal
