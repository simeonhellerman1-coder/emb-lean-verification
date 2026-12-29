import Mathlib
import EMB.Integration.Modular

/-! # The principal result

For every central charge `c > 1` and every finite set of primaries in the open
box `0 < h, h̄ < (c-1)/24`, with integer spins and positive integer
multiplicities, there is a discrete, locally finite, thermally convergent
spectrum with a unique vacuum, positive integer multiplicities and a positive
twist gap, containing exactly the prescribed primaries in the box, whose
reduced partition function is invariant under `SL(2,ℤ)`. -/

namespace EMB
noncomputable section
open MeasureTheory Set Filter WP14.Terminal
open scoped Topology BigOperators

/-- `|q^(h - a/2)| ...`: the contribution `q^(h-a/2) q̄^(h̄-a/2)` of one primary
of weights `w = (h, h̄)`, where `a = (c-1)/12` and `q = exp (2πiτ)`, written as
`exp (-2π Im τ (h + h̄ - a)) · exp (2πi Re τ (h - h̄))`. -/
def term (a : ℝ) (τ : UpperHalfPlane) (w : ℝ × ℝ) : ℂ :=
  ((Real.exp (-(2 * Real.pi * τ.im) * (w.1 + w.2 - a)) : ℝ) : ℂ) *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (τ.re : ℂ) * ((w.1 - w.2 : ℝ) : ℂ))

/-- The vacuum numerator `|q^(-a/2) (1 - q)|^2`. -/
def vacuum (a : ℝ) (τ : UpperHalfPlane) : ℂ :=
  term a τ (0,0) - term a τ (1,0) - term a τ (0,1) + term a τ (1,1)

/-- Reduced partition function `√(Im τ) |η(τ)|² Z(τ, τ̄)` of the vacuum together
with primaries of weights `w i` and multiplicities `m i`. -/
def reducedZ (a : ℝ) {ι : Type} (w : ι → ℝ × ℝ) (m : ι → ℕ) (τ : UpperHalfPlane) : ℂ :=
  (Real.sqrt τ.im : ℂ) * (vacuum a τ + ∑' i, (m i : ℂ) * term a τ (w i))

theorem part_term (e : Bool) (a r : ℝ) (τ : UpperHalfPlane) (w : ℝ × ℝ) (J : ℤ)
    (hJ : w.1 - w.2 = (J : ℝ)) :
    embPart e ((r : ℂ) * term a τ w) =
      r * tp11_fixed_probe e (tp12e_upperPoint τ) J (w.1 + w.2 - a) := by
  unfold term
  rw [hJ, ← mul_assoc, ← Complex.ofReal_mul]
  have h := embPart_real_mul e
    (r * Real.exp (-(2 * Real.pi * τ.im) * (w.1 + w.2 - a))) τ.re J
  unfold tp12_spinPhase at h
  rw [h, mul_assoc]
  rfl

theorem part_term_one (e : Bool) (a : ℝ) (τ : UpperHalfPlane) (w : ℝ × ℝ) (J : ℤ)
    (hJ : w.1 - w.2 = (J : ℝ)) :
    embPart e (term a τ w) =
      tp11_fixed_probe e (tp12e_upperPoint τ) J (w.1 + w.2 - a) := by
  have h := part_term e a 1 τ w J hJ
  rwa [Complex.ofReal_one, one_mul, one_mul] at h

/-- `embZ` as a function of the positions of the new primaries only. -/
def Zb (S : TP11SignedDiscrete) (b : ℤ × ℕ → ℝ) (t : EmbTau) : ℂ :=
  Complex.mk
    (Real.sqrt t.val.2 * tsum (fun j : ℤ => tp11_fixed_signed_row S false t j +
      tsum (fun n : ℕ => tp12_partition_probe false t j (b (j,n)))))
    (Real.sqrt t.val.2 * tsum (fun j : ℤ => tp11_fixed_signed_row S true t j +
      tsum (fun n : ℕ => tp12_partition_probe true t j (b (j,n)))))

theorem completion_positions (I : Finset ℕ) (z n : ℕ → ℝ) (j : ℕ → ℤ) (a : ℝ)
    (ha : 0 < a) (hn : ∀ i ∈ I, 0 ≤ n i)
    (hp : ∀ i ∈ I, -a < z i + (j i : ℝ)) (hm : ∀ i ∈ I, -a < z i - (j i : ℝ))
    (hl : ∃ i ∈ I, 1 ≤ n i ∧ z i + (j i : ℝ) < -a/4)
    (hh : ∃ i ∈ I, 1 ≤ n i ∧ z i - (j i : ℝ) < -a/4) :
    ∃ N : ℕ, ∀ K : ℕ, N ≤ K → ∃ b : ℤ × ℕ → ℝ,
      (∀ q, 0 < b q) ∧
      Function.Injective (fun q : ℤ × ℕ => (q.1, b q)) ∧
      (∀ R : ℝ, {q : ℤ × ℕ | |(q.1 : ℝ)| + (b q)^2 ≤ R}.Finite) ∧
      (∀ β : ℝ, 0 < β → Summable (fun q : ℤ × ℕ =>
        Real.exp (-β * (|(q.1 : ℝ)| + (b q)^2)))) ∧
      (∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : UpperHalfPlane),
        Zb (tp12e_combinedDiscrete (tp12c_physicalSeedDiscrete I a z n j) K) b
            (tp12e_upperPoint (g • τ)) =
          Zb (tp12e_combinedDiscrete (tp12c_physicalSeedDiscrete I a z n j) K) b
            (tp12e_upperPoint τ)) := by
  obtain ⟨N, hN⟩ := emb_modular_completion I z n j a ha hn hp hm hl hh
  refine ⟨N, fun K hK => ?_⟩
  obtain ⟨P, _, _, hw, h⟩ := hN K hK
  dsimp only at h
  obtain ⟨T, f, _, _, _, _, h5, h6, h7, h8, h9⟩ := h
  exact ⟨_, h5, h6, h7, h8, h9⟩

/-- Weights of the new primary at spin `j` and ray coordinate `b`. -/
def atomWeight (a : ℝ) (j : ℤ) (b : ℝ) : ℝ × ℝ :=
  ((a + |(j : ℝ)| + b^2 + (j : ℝ))/2, (a + |(j : ℝ)| + b^2 - (j : ℝ))/2)

theorem atomWeight_spin (a : ℝ) (j : ℤ) (b : ℝ) :
    (atomWeight a j b).1 - (atomWeight a j b).2 = (j : ℝ) := by
  unfold atomWeight; ring

theorem atomWeight_energy (a : ℝ) (j : ℤ) (b : ℝ) :
    (atomWeight a j b).1 + (atomWeight a j b).2 - a = |(j : ℝ)| + b^2 := by
  unfold atomWeight; ring

theorem atomWeight_above (a : ℝ) (j : ℤ) (b : ℝ) (hb : 0 < b) :
    a/2 < (atomWeight a j b).1 ∧ a/2 < (atomWeight a j b).2 := by
  have h1 := neg_abs_le (j : ℝ)
  have h2 := le_abs_self (j : ℝ)
  have h3 : 0 < b^2 := by positivity
  unfold atomWeight
  constructor <;> dsimp only <;> linarith

theorem reducedZ_eq (a : ℝ) (F : Finset (ℝ × ℝ)) (M : ℝ × ℝ → ℕ) (K : ℕ)
    (b : ℤ × ℕ → ℝ)
    (hF : ∀ q ∈ F, q.1 - q.2 = ((⌊q.1 - q.2⌋ : ℤ) : ℝ))
    (hb : ∀ β : ℝ, 0 < β → Summable (fun q : ℤ × ℕ =>
        Real.exp (-β * (|(q.1 : ℝ)| + (b q)^2))))
    (I : Finset ℕ) (z n : ℕ → ℝ) (j : ℕ → ℤ)
    (hI : ∀ G : (ℤ → ℝ → ℝ), (∑ i ∈ I, n i * G (j i) (z i)) =
      ∑ q : F, (M q.val : ℝ) * G ⌊q.val.1 - q.val.2⌋ (q.val.1 + q.val.2 - a))
    (τ : UpperHalfPlane) :
    reducedZ a (Sum.elim (fun q : F => q.val)
        (Sum.elim (fun _ : Unit => (a/2, a/2)) (fun q : ℤ × ℕ => atomWeight a q.1 (b q))))
      (Sum.elim (fun q : F => M q.val)
        (Sum.elim (fun _ : Unit => K) (fun _ : ℤ × ℕ => 1))) τ =
    Zb (tp12e_combinedDiscrete (tp12c_physicalSeedDiscrete I a z n j) K) b
      (tp12e_upperPoint τ) := by
  let t := tp12e_upperPoint τ
  have hy : 0 < 2 * Real.pi * τ.im := mul_pos (by positivity) τ.im_pos
  have hsb := hb _ hy
  have hpb (e : Bool) (q : ℤ × ℕ) : |tp12_partition_probe e t q.1 (b q)| ≤
      Real.exp (-(2 * Real.pi * τ.im) * (|(q.1 : ℝ)| + (b q)^2)) :=
    tp12_partition_probe_bound e t q.1 (b q)
  have hatom : Summable (fun q : ℤ × ℕ => ((1 : ℕ) : ℂ) * term a τ (atomWeight a q.1 (b q))) := by
    refine Summable.of_norm_bounded _ hsb (fun q => ?_)
    rw [Nat.cast_one, one_mul]
    unfold term
    rw [atomWeight_energy, atomWeight_spin, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    have h := tp13_spinPhase_norm τ.re (q.1 : ℝ)
    unfold tp12_spinPhase at h
    rw [h, mul_one]
  have hV := HasSum.sum
    (f := fun i : F ⊕ (Unit ⊕ (ℤ × ℕ)) =>
      ((Sum.elim (fun q : F => M q.val)
        (Sum.elim (fun _ : Unit => K) (fun _ : ℤ × ℕ => 1)) i : ℕ) : ℂ) *
      term a τ (Sum.elim (fun q : F => q.val)
        (Sum.elim (fun _ : Unit => (a/2, a/2)) (fun q : ℤ × ℕ => atomWeight a q.1 (b q))) i))
    (hasSum_fintype (fun q : F => (M q.val : ℂ) * term a τ q.val))
    (HasSum.sum
      (f := fun i : Unit ⊕ (ℤ × ℕ) =>
        ((Sum.elim (fun _ : Unit => K) (fun _ : ℤ × ℕ => 1) i : ℕ) : ℂ) *
        term a τ (Sum.elim (fun _ : Unit => (a/2, a/2))
          (fun q : ℤ × ℕ => atomWeight a q.1 (b q)) i))
      (hasSum_fintype (fun _ : Unit => (K : ℂ) * term a τ (a/2, a/2))) hatom.hasSum)
  have hparts (e : Bool) : embPart e (vacuum a τ + ∑' i : F ⊕ (Unit ⊕ (ℤ × ℕ)),
      ((Sum.elim (fun q : F => M q.val)
        (Sum.elim (fun _ : Unit => K) (fun _ : ℤ × ℕ => 1)) i : ℕ) : ℂ) *
      term a τ (Sum.elim (fun q : F => q.val)
        (Sum.elim (fun _ : Unit => (a/2, a/2)) (fun q : ℤ × ℕ => atomWeight a q.1 (b q))) i)) =
      tsum (fun j' : ℤ => tp11_fixed_signed_row
        (tp12e_combinedDiscrete (tp12c_physicalSeedDiscrete I a z n j) K) e t j' +
        tsum (fun k : ℕ => tp12_partition_probe e t j' (b (j',k)))) := by
    have hreal : Summable (fun q : ℤ × ℕ => tp12_partition_probe e t q.1 (b q)) :=
      Summable.of_norm_bounded _ hsb (fun q => hpb e q)
    rw [(tp11_fixed_signed_summable _ e t).tsum_add hreal.prod, ← hreal.tsum_prod]
    have hrow : (∑' j' : ℤ, tp11_fixed_signed_row
        (tp12e_combinedDiscrete (tp12c_physicalSeedDiscrete I a z n j) K) e t j') =
        (K : ℝ) * tp11_fixed_probe e t 0 0 + tp11_fixed_probe e t 0 (-a) +
        -tp11_fixed_probe e t 1 (1-a) + -tp11_fixed_probe e t (-1) (1-a) +
        tp11_fixed_probe e t 0 (2-a) +
        ∑ i ∈ I, n i * tp11_fixed_probe e t (j i) (z i) := by
      simp only [emb_seed_row]
      exact (((((hasSum_ite_eq (0:ℤ) _).add (hasSum_ite_eq (0:ℤ) _)).add
        (hasSum_ite_eq (1:ℤ) _)).add (hasSum_ite_eq (-1:ℤ) _)).add
        (hasSum_ite_eq (0:ℤ) _)).add
        (hasSum_sum (fun i _ => hasSum_ite_eq (j i) _)) |>.tsum_eq
    rw [hrow, hI (fun J E => tp11_fixed_probe e t J E), hV.tsum_eq]
    have hseed : embPart e (∑ q : F, (M q.val : ℂ) * term a τ q.val) =
        ∑ q : F, (M q.val : ℝ) *
          tp11_fixed_probe e t ⌊q.val.1 - q.val.2⌋ (q.val.1 + q.val.2 - a) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro q _
      have h := part_term e a (M q.val : ℝ) τ q.val _ (hF q.val q.property)
      rwa [Complex.ofReal_natCast] at h
    have hK : embPart e (∑ _q : Unit, (K : ℂ) * term a τ (a/2, a/2)) =
        (K : ℝ) * tp11_fixed_probe e t 0 0 := by
      rw [Fintype.sum_unique]
      have h := part_term e a (K : ℝ) τ (a/2, a/2) 0 (by simp)
      rw [Complex.ofReal_natCast] at h
      rw [h]
      congr 2
      dsimp only
      ring
    have hA : embPart e (∑' q : ℤ × ℕ, ((1 : ℕ) : ℂ) * term a τ (atomWeight a q.1 (b q))) =
        ∑' q : ℤ × ℕ, tp12_partition_probe e t q.1 (b q) := by
      rw [(embPart e).map_tsum hatom]
      apply tsum_congr
      intro q
      rw [Nat.cast_one, one_mul, part_term_one e a τ _ q.1 (atomWeight_spin a q.1 (b q)),
        atomWeight_energy]
      rfl
    have hvac : embPart e (vacuum a τ) = tp11_fixed_probe e t 0 (-a) -
        tp11_fixed_probe e t 1 (1-a) - tp11_fixed_probe e t (-1) (1-a) +
        tp11_fixed_probe e t 0 (2-a) := by
      unfold vacuum
      rw [map_add, map_sub, map_sub,
        part_term_one e a τ (0,0) 0 (by simp), part_term_one e a τ (1,0) 1 (by simp),
        part_term_one e a τ (0,1) (-1) (by simp), part_term_one e a τ (1,1) 0 (by simp)]
      dsimp only
      rw [show (0:ℝ) + 0 - a = -a by ring, show (1:ℝ) + 0 - a = 1 - a by ring,
        show (0:ℝ) + 1 - a = 1 - a by ring, show (1:ℝ) + 1 - a = 2 - a by ring]
    rw [map_add, map_add, map_add, hseed, hK, hA, hvac]
    ring
  unfold reducedZ Zb
  apply Complex.ext
  · rw [Complex.re_ofReal_mul]
    exact congrArg (fun x => Real.sqrt τ.im * x) (hparts false)
  · rw [Complex.im_ofReal_mul]
    exact congrArg (fun x => Real.sqrt τ.im * x) (hparts true)

theorem summable_three {α β γ : Type} [Fintype α] [Fintype β] (f : α ⊕ (β ⊕ γ) → ℝ)
    (h : Summable (fun q => f (Sum.inr (Sum.inr q)))) : Summable f :=
  (HasSum.sum (f := f) (hasSum_fintype _)
    (HasSum.sum (f := f ∘ Sum.inr) (hasSum_fintype _) h.hasSum)).summable

set_option maxHeartbeats 4000000 in
/-- **Principal result.** -/
theorem principal_result (c : ℝ) (hc : 1 < c)
    (B : Finset (ℝ × ℝ)) (mult : ℝ × ℝ → ℕ)
    (hB : ∀ p ∈ B, 0 < p.1 ∧ p.1 < (c-1)/24 ∧ 0 < p.2 ∧ p.2 < (c-1)/24)
    (hspin : ∀ p ∈ B, ∃ J : ℤ, p.1 - p.2 = (J : ℝ))
    (hmult : ∀ p ∈ B, 1 ≤ mult p) :
    ∃ (ι : Type) (_ : Countable ι) (w : ι → ℝ × ℝ) (m : ι → ℕ),
      -- distinct weights, integer spins, positive integer multiplicities
      Function.Injective w ∧
      (∀ i, ∃ J : ℤ, (w i).1 - (w i).2 = (J : ℝ)) ∧
      (∀ i, 1 ≤ m i) ∧
      -- positive twist gap; in particular no further chiral primaries
      (∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ (w i).1 ∧ δ ≤ (w i).2) ∧
      -- the box contains exactly the prescribed primaries
      (∀ p ∈ B, ∃ i, w i = p ∧ m i = mult p) ∧
      (∀ i, (w i).1 < (c-1)/24 → (w i).2 < (c-1)/24 → w i ∈ B) ∧
      -- discrete and locally finite
      (∀ R : ℝ, {i | (w i).1 + (w i).2 ≤ R}.Finite) ∧
      -- thermally finite at every positive temperature
      (∀ β : ℝ, 0 < β → Summable (fun i =>
        (m i : ℝ) * Real.exp (-β * ((w i).1 + (w i).2)))) ∧
      -- exactly modular invariant
      (∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : UpperHalfPlane),
        reducedZ ((c-1)/12) w m (g • τ) = reducedZ ((c-1)/12) w m τ) := by
  classical
  set a := (c-1)/12 with hadef
  have ha : 0 < a := by rw [hadef]; linarith
  have ha2 : (c-1)/24 = a/2 := by rw [hadef]; ring
  rw [ha2] at hB ⊢
  -- the auxiliary wing pair
  obtain ⟨L, hL⟩ := exists_nat_gt (a/4)
  have hL0 : (0:ℝ) < L := lt_trans (by positivity) hL
  let w1 : ℝ × ℝ := (a/4, a/4 + L)
  let w2 : ℝ × ℝ := (a/4 + L, a/4)
  let F : Finset (ℝ × ℝ) := insert w1 (insert w2 B)
  let M : ℝ × ℝ → ℕ := fun p => if p ∈ B then mult p else 1
  have hcases : ∀ q ∈ F, q = w1 ∨ q = w2 ∨ q ∈ B := fun q hq => by
    simpa only [F, Finset.mem_insert] using hq
  have hw1 : w1 ∈ F := Finset.mem_insert_self _ _
  have hw2 : w2 ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hBF : ∀ p ∈ B, p ∈ F := fun p hp =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp)
  have hFpos : ∀ q ∈ F, 0 < q.1 ∧ 0 < q.2 := by
    intro q hq
    rcases hcases q hq with rfl | rfl | h
    · exact ⟨by positivity, by positivity⟩
    · exact ⟨by positivity, by positivity⟩
    · exact ⟨(hB q h).1, (hB q h).2.2.1⟩
  have hFspin : ∀ q ∈ F, ∃ J : ℤ, q.1 - q.2 = (J : ℝ) := by
    intro q hq
    rcases hcases q hq with rfl | rfl | h
    · exact ⟨-(L:ℤ), by dsimp only [w1]; push_cast; ring⟩
    · exact ⟨(L:ℤ), by dsimp only [w2]; push_cast; ring⟩
    · exact hspin q h
  have hFfloor : ∀ q ∈ F, q.1 - q.2 = ((⌊q.1 - q.2⌋ : ℤ) : ℝ) := by
    intro q hq
    obtain ⟨J, hJ⟩ := hFspin q hq
    rw [hJ, Int.floor_intCast]
  have hFlow : ∀ q ∈ F, q.1 < a/2 ∨ q.2 < a/2 := by
    intro q hq
    rcases hcases q hq with rfl | rfl | h
    · exact Or.inl (by dsimp only [w1]; linarith)
    · exact Or.inr (by dsimp only [w2]; linarith)
    · exact Or.inl (hB q h).2.1
  have hMpos : ∀ q ∈ F, 1 ≤ M q := by
    intro q _
    dsimp only [M]
    split_ifs with h
    · exact hmult q h
    · exact le_rfl
  -- enumerate the seed
  let idx : ℕ → ℝ × ℝ := fun k =>
    if h : k < F.card then (F.equivFin.symm ⟨k, h⟩).val else 0
  let z : ℕ → ℝ := fun k => (idx k).1 + (idx k).2 - a
  let n : ℕ → ℝ := fun k => (M (idx k) : ℝ)
  let j : ℕ → ℤ := fun k => ⌊(idx k).1 - (idx k).2⌋
  let I := Finset.range F.card
  have hidx : ∀ k ∈ I, idx k ∈ F := by
    intro k hk
    have h : k < F.card := Finset.mem_range.1 hk
    dsimp only [idx]
    rw [dif_pos h]
    exact (F.equivFin.symm ⟨k, h⟩).property
  have hsurj : ∀ q ∈ F, ∃ k ∈ I, idx k = q := by
    intro q hq
    refine ⟨(F.equivFin ⟨q, hq⟩).val, Finset.mem_range.2 (F.equivFin ⟨q, hq⟩).isLt, ?_⟩
    dsimp only [idx]
    rw [dif_pos (F.equivFin ⟨q, hq⟩).isLt]
    simp
  have hzp : ∀ k ∈ I, z k + (j k : ℝ) = 2 * (idx k).1 - a := by
    intro k hk
    dsimp only [z, j]
    rw [← hFfloor _ (hidx k hk)]
    ring
  have hzm : ∀ k ∈ I, z k - (j k : ℝ) = 2 * (idx k).2 - a := by
    intro k hk
    dsimp only [z, j]
    rw [← hFfloor _ (hidx k hk)]
    ring
  have hn1 : ∀ k ∈ I, (1:ℝ) ≤ n k := by
    intro k hk
    dsimp only [n]
    exact_mod_cast hMpos _ (hidx k hk)
  obtain ⟨N, hN⟩ := completion_positions I z n j a ha
    (fun k _ => by dsimp only [n]; positivity)
    (fun k hk => by rw [hzp k hk]; linarith [(hFpos _ (hidx k hk)).1])
    (fun k hk => by rw [hzm k hk]; linarith [(hFpos _ (hidx k hk)).2])
    (by
      obtain ⟨k, hk, hq⟩ := hsurj w1 hw1
      refine ⟨k, hk, hn1 k hk, ?_⟩
      rw [hzp k hk, hq]
      dsimp only [w1]
      linarith)
    (by
      obtain ⟨k, hk, hq⟩ := hsurj w2 hw2
      refine ⟨k, hk, hn1 k hk, ?_⟩
      rw [hzm k hk, hq]
      dsimp only [w2]
      linarith)
  obtain ⟨b, hbpos, hbinj, hbfin, hbsum, hbmod⟩ := hN (max N 1) (le_max_left _ _)
  let K := max N 1
  have hK : 1 ≤ K := le_max_right _ _
  have hI : ∀ G : (ℤ → ℝ → ℝ), (∑ i ∈ I, n i * G (j i) (z i)) =
      ∑ q : F, (M q.val : ℝ) * G ⌊q.val.1 - q.val.2⌋ (q.val.1 + q.val.2 - a) := by
    intro G
    rw [Finset.sum_range (fun i => n i * G (j i) (z i)),
      ← F.equivFin.symm.sum_comp]
    apply Finset.sum_congr rfl
    intro k _
    have h : idx k.val = (F.equivFin.symm k).val := by
      dsimp only [idx]
      rw [dif_pos k.isLt]
    dsimp only [n, j, z]
    rw [h]
  have hZ := reducedZ_eq a F M K b hFfloor hbsum I z n j hI
  have hseedne : ∀ q ∈ F, ∀ p : ℝ × ℝ, a/2 ≤ p.1 → a/2 ≤ p.2 → q ≠ p := by
    rintro q hq p h1 h2 rfl
    rcases hFlow q hq with h | h <;> linarith
  refine ⟨F ⊕ (Unit ⊕ (ℤ × ℕ)), inferInstance,
    Sum.elim (fun q : F => q.val)
      (Sum.elim (fun _ : Unit => (a/2, a/2)) (fun q : ℤ × ℕ => atomWeight a q.1 (b q))),
    Sum.elim (fun q : F => M q.val)
      (Sum.elim (fun _ : Unit => K) (fun _ : ℤ × ℕ => 1)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (q | u | q) (q' | u' | q') h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact absurd h (hseedne _ q.property _ le_rfl le_rfl)
    · have hq := atomWeight_above a q'.1 (b q') (hbpos q')
      exact absurd h (hseedne _ q.property _ hq.1.le hq.2.le)
    · exact absurd h.symm (hseedne _ q'.property _ le_rfl le_rfl)
    · rfl
    · have hq := (atomWeight_above a q'.1 (b q') (hbpos q')).1
      have h1 : a/2 = (atomWeight a q'.1 (b q')).1 := congrArg Prod.fst h
      linarith
    · have hq := atomWeight_above a q.1 (b q) (hbpos q)
      exact absurd h.symm (hseedne _ q'.property _ hq.1.le hq.2.le)
    · have hq := (atomWeight_above a q.1 (b q) (hbpos q)).1
      have h1 : (atomWeight a q.1 (b q)).1 = a/2 := congrArg Prod.fst h
      linarith
    · have h0 : atomWeight a q.1 (b q) = atomWeight a q'.1 (b q') := h
      have h1 : (q.1 : ℝ) = (q'.1 : ℝ) := by
        rw [← atomWeight_spin a q.1 (b q), ← atomWeight_spin a q'.1 (b q'), h0]
      have h2 : |(q.1 : ℝ)| + (b q)^2 = |(q'.1 : ℝ)| + (b q')^2 := by
        rw [← atomWeight_energy a q.1 (b q), ← atomWeight_energy a q'.1 (b q'), h0]
      rw [h1] at h2
      have h3 : b q = b q' := by nlinarith [hbpos q, hbpos q']
      have h4 : q = q' := hbinj (Prod.ext (by exact_mod_cast h1) h3)
      rw [h4]
  · rintro (q | u | q)
    · exact hFspin q.val q.property
    · exact ⟨0, by simp⟩
    · exact ⟨q.1, atomWeight_spin a q.1 (b q)⟩
  · rintro (q | u | q)
    · exact hMpos q.val q.property
    · exact hK
    · exact le_rfl
  · obtain ⟨q0, hq0, hmin⟩ := F.exists_min_image (fun q => min q.1 q.2) ⟨w1, hw1⟩
    refine ⟨min (min q0.1 q0.2) (a/2),
      lt_min (lt_min (hFpos q0 hq0).1 (hFpos q0 hq0).2) (by positivity), ?_⟩
    rintro (q | u | q)
    · have h := hmin q.val q.property
      exact ⟨((min_le_left _ _).trans h).trans (min_le_left _ _),
        ((min_le_left _ _).trans h).trans (min_le_right _ _)⟩
    · exact ⟨min_le_right _ _, min_le_right _ _⟩
    · have hq := atomWeight_above a q.1 (b q) (hbpos q)
      exact ⟨(min_le_right _ _).trans hq.1.le, (min_le_right _ _).trans hq.2.le⟩
  · intro p hp
    refine ⟨Sum.inl ⟨p, hBF p hp⟩, rfl, ?_⟩
    change M p = mult p
    dsimp only [M]
    rw [if_pos hp]
  · rintro (q | u | q) h1 h2
    · change q.val.1 < a/2 at h1
      change q.val.2 < a/2 at h2
      rcases hcases q.val q.property with h | h | h
      · rw [h] at h2
        dsimp only [w1] at h2
        linarith
      · rw [h] at h1
        dsimp only [w2] at h1
        linarith
      · exact h
    · exact absurd h1 (lt_irrefl _)
    · have hq := (atomWeight_above a q.1 (b q) (hbpos q)).1
      exact absurd h1 (not_lt.2 hq.le)
  · intro R
    have hfin := ((Set.finite_range (Sum.inl : F → F ⊕ (Unit ⊕ (ℤ × ℕ)))).union
      (Set.finite_range (fun u : Unit => (Sum.inr (Sum.inl u) : F ⊕ (Unit ⊕ (ℤ × ℕ)))))).union
      ((hbfin (R - a)).image (fun q => (Sum.inr (Sum.inr q) : F ⊕ (Unit ⊕ (ℤ × ℕ)))))
    refine hfin.subset ?_
    rintro (q | u | q) h
    · exact Or.inl (Or.inl ⟨q, rfl⟩)
    · exact Or.inl (Or.inr ⟨u, rfl⟩)
    · refine Or.inr ⟨q, ?_, rfl⟩
      have h1 : (atomWeight a q.1 (b q)).1 + (atomWeight a q.1 (b q)).2 ≤ R := h
      change |(q.1 : ℝ)| + (b q)^2 ≤ R - a
      rw [← atomWeight_energy a q.1 (b q)]
      linarith
  · intro β hβ
    have hat : Summable (fun q : ℤ × ℕ => ((1:ℕ) : ℝ) * Real.exp (-β *
        ((atomWeight a q.1 (b q)).1 + (atomWeight a q.1 (b q)).2))) := by
      refine ((hbsum β hβ).mul_left (Real.exp (-β * a))).congr (fun q => ?_)
      rw [← Real.exp_add, Nat.cast_one, one_mul, ← atomWeight_energy a q.1 (b q)]
      congr 1
      ring
    apply summable_three
    exact hat
  · intro g τ
    rw [hZ, hZ]
    exact hbmod g τ

end
end EMB
