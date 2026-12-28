import Mathlib
/-! P2-R01 standalone proof extraction. Source Mini-Jules A R14 and
Mini-Jules B R16. Upstream MIT license preserved below. -/
section CertifiedScarfAndBrouwer
/-
MIT License

Copyright (c) 2025 Math_XMUM

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Upstream Scarf.lean blob: e202d7a8c1d0f3f31e5d8565d3c59a8442dfac3d
Initial compatibility probe for Mathlib v4.19.0.
-/

--import LLMlean

section fiberlemma

open Finset


variable {α : Type u} {β : Type v} [DecidableEq α] [DecidableEq β]

lemma injOn_sdiff (s : Finset α) (f : α → β) (h : s.card = (Finset.image f s).card + 1) : ∃ a b, a ∈ s ∧ b ∈ s ∧ f a = f b ∧ a ≠ b ∧ Set.InjOn f (s \ ({a, b} : Finset α)) := by
  have of_card_domain_eq_card_image_succ  (s : Finset α) (f : α → β) (h : s.card = (Finset.image f s).card + 1) :
  ∃ a b, a ∈ s ∧ b ∈ s ∧ f a = f b ∧ a ≠ b := by
    suffices ¬ Set.InjOn f s by
      contrapose! this
      tauto
    by_contra h1
    linarith [Finset.card_image_of_injOn h1]
  obtain ⟨a, b, as, bs, h1, h2⟩ := of_card_domain_eq_card_image_succ s f h
  have absub : {a, b} ⊆ s :=  Finset.insert_subset as (Finset.singleton_subset_iff.mpr bs)
  use a, b
  repeat apply And.intro;assumption
  rw [←Finset.coe_sdiff]
  apply Finset.injOn_of_card_image_eq
  rw [Finset.card_sdiff absub]
  · have : (Finset.image f (s \ {a, b})).card = (Finset.image f s).card - 1 := by
      have aux1 : ∀ c, c ∈ s → c ≠ a → c ≠ b → f c ≠ f a := by
        intro c cs ca cb fcfa
        have cardabc : ({a, b, c} : Finset α).card = 3 := by
          rw [Finset.card_eq_three]
          use a, b, c
          tauto
        have abcss : {a, b, c} ⊆ s := by
          apply Finset.insert_subset as
          apply Finset.insert_subset bs (by simp [cs])
        have : (image f s).card < s.card - 1 :=
          calc
            _ = (image f ((s \ {a, b, c}) ∪ {a, b, c})).card :=
              congrArg _ (congrArg _ (Eq.symm (sdiff_union_of_subset abcss)))
            _ = (image f (s \ {a, b, c}) ∪ image f {a, b, c}).card :=
              congrArg _ (Finset.image_union _ _)
            _ ≤ (image f (s \ {a, b, c})).card + (image f {a, b, c}).card :=
              Finset.card_union_le _ _
            _ = (image f (s \ {a, b, c})).card + 1 := by
              simp [Finset.card_eq_one]
              exact ⟨f a, by simp [←h1, fcfa]⟩
            _ ≤ (s \ {a, b, c}).card + 1 := by
              simp [Finset.card_image_le]
            _ = s.card - 3 + 1 := by
              rw [Finset.card_sdiff abcss, cardabc]
            _ < _ := by
              have : 2 < s.card := by
                have := Finset.card_le_card abcss
                omega
              omega
        omega
      have aux2 : Finset.image f (s \ {a, b}) = Finset.image f s \ {f a} := by
        ext x
        constructor <;> intro h1'
        · obtain ⟨c, csdiff, fcx⟩ := Finset.mem_image.1 h1'
          obtain ⟨cs, cneab⟩ := Finset.mem_sdiff.1 csdiff
          simp at cneab
          simp
          exact ⟨⟨c, cs, fcx⟩, by simp [← fcx]; exact aux1 c cs cneab.1 cneab.2⟩
        · simp at h1'
          obtain ⟨c, cs, fcx⟩ := h1'.1
          simp [←fcx]
          use c
          simp [cs]
          by_contra! hf
          by_cases ceqa : c = a
          · rw [ceqa] at fcx; rw [fcx] at h1'; tauto
          · rw [hf ceqa, ←h1] at fcx; rw [fcx] at h1; tauto
      rw [aux2, Finset.card_sdiff (by
        simpa using Finset.singleton_subset_iff.mpr (Finset.mem_image.mpr ⟨a, as, rfl⟩)),
        card_singleton]
    rw [this,Finset.card_pair h2, h]
    simp

end fiberlemma


open Classical
open Finset

variable {T : Type*} [Inhabited T]
variable {I : Type*}

class IndexedLOrder (I T :Type*) where
  IST : I → LinearOrder T

instance : FunLike (IndexedLOrder I T) I (LinearOrder T) where
  coe := fun a => a.IST
  coe_injective' := fun f g h => by cases f; cases g; congr


variable [IST : IndexedLOrder I T]

set_option quotPrecheck false

local notation  lhs "<[" i "]" rhs => (IST i).lt lhs rhs
local notation  lhs "≤[" i "]" rhs => (IST i).le lhs rhs

namespace IndexedLOrder
variable (σ : Finset T) (C : Finset I)

/- Definition of Dominant -/
def isDominant  :=
  ∀ y, ∃ i ∈ C, ∀ x ∈ σ,  y ≤[i] x

variable {σ C} in
lemma Nonempty_of_Dominant (h : IST.isDominant σ C) : C.Nonempty := by
  obtain ⟨j,hj⟩ := h default
  exact ⟨j, hj.1⟩

/- Lemma 1 -/
omit [Inhabited T] in
lemma Dominant_of_subset (σ τ : Finset T) (C : Finset I) :
  τ ⊆ σ → isDominant σ C  → isDominant τ C := by
    intro h1 h2 y
    obtain ⟨j,hj⟩:= h2 y
    use j,hj.1
    intro x hx
    exact hj.2 x (h1 hx)

omit [Inhabited T] in
lemma Dominant_of_supset (σ : Finset T) (C D: Finset I) :
  C ⊆ D → isDominant σ C  → isDominant σ D := by
    intro h1 h2 y
    obtain ⟨j,hj⟩:= h2 y
    use j,(h1 hj.1)
    intro x hx
    exact hj.2 x hx

abbrev mini {σ : Finset T} (h2 : σ.Nonempty) (i : I) : T := @Finset.min' _ (IST i) _ h2

omit [Inhabited T] in
lemma keylemma_of_dominant {σ : Finset T} {C: Finset I} (h1 : IST.isDominant σ C) (h2: σ.Nonempty): σ  = C.image (mini h2)  :=
  by
    ext a
    constructor
    · intro ha
      rw [mem_image]
      by_contra  hm
      push_neg at hm
      obtain ⟨i,hi1,hi2⟩ := h1 a
      replace hm := hm i hi1
      rw [mini] at hm
      have ha1 := @Finset.le_min' _ (IST i) _ h2 a hi2
      have ha2 := @Finset.min'_le _ (IST i) _ _ ha
      apply hm
      refine @le_antisymm _ (IST i).toPartialOrder _ _ ha2 ha1
    · suffices h: ∀ x ∈ C, mini h2 x = a → a ∈ σ from
      by simp;exact h
      intro _ _ ha
      simp [mini,<-ha,Finset.min'_mem]

omit [Inhabited T] in
lemma card_le_of_isDominant {σ : Finset T} {C: Finset I} (h1 : IST.isDominant σ C) : σ.card  ≤  C.card  := by
  by_cases h2 : σ.Nonempty
  · rw [keylemma_of_dominant h1 h2]
    apply Finset.card_image_le
  · rw [not_nonempty_iff_eq_empty] at h2
    simp only [h2, card_empty, zero_le]

omit [Inhabited T] in
lemma empty_Dominant (h : D.Nonempty) : IST.isDominant Finset.empty D := by
  intro y
  obtain ⟨j,hj⟩ := h
  use j
  constructor
  · exact hj
  · intro x hx
    contradiction

abbrev isCell  := isDominant σ C

abbrev isRoom :=  isCell σ C ∧ C.card = σ.card

lemma sigma_nonempty_of_room {σ : Finset T} {C : Finset I} (h : isRoom σ C) : σ.Nonempty  := by
  have hC : C.Nonempty := Nonempty_of_Dominant h.1
  have hCpos : 0 < C.card := Finset.card_pos.2 hC
  have h_card : σ.card = C.card := h.2.symm
  have hpos : 0 < σ.card := by rwa [h_card]
  exact Finset.card_pos.1 hpos

abbrev isDoor  :=  isCell σ C ∧ C.card = σ.card + 1


variable [DecidableEq T] [DecidableEq I]

inductive isDoorof (τ : Finset T) (D : Finset I) (σ : Finset T) (C : Finset I) : Prop
  | idoor (h0 : isCell σ C) (h1 : isDoor τ D) (x :T) (h1 : x ∉ τ) (h2 : insert x τ = σ) (h3 : D = C)
  | odoor (h0 : isCell σ C) (h1 : isDoor τ D) (j :I) (h1 : j ∉ C) (h2 : τ = σ) (h3 : D = insert j C)

omit [Inhabited T] in
lemma isCell_of_door (h1 : isDoorof τ D σ C) : IST.isCell τ D := by
  cases h1
  · rename_i h0 _ j h1 h3 h4
    rw [h4]
    exact IST.Dominant_of_subset _ _ C (by simp [<-h3]) h0
  · rename_i h0 _ j h1 h2' h3
    rw [h2', h3]
    exact IST.Dominant_of_supset _ _ _ (Finset.subset_insert j C) h0

variable {σ C} in
omit [Inhabited T] in
lemma isRoom_of_Door (h1 : isDoorof τ D σ C) : IST.isRoom σ C := by
  cases h1
  · rename_i h0 h2 x h3 h4 h5
    constructor
    · exact h0
    · simp only [<-h5, h2.2, <-h4, h3, not_false_eq_true, Finset.card_insert_of_not_mem]
  · rename_i h0 h2 x h3 h4 h5
    constructor
    · exact h0
    · have h6 := Finset.card_insert_of_not_mem h3
      subst h4
      replace h5 : D.card = (insert x C).card := by rw [h5]
      rw [h6] at h5
      rw [h2.2] at h5
      exact Eq.symm $ (add_left_inj _).1 h5

omit [Inhabited T] in
lemma room_is_not_door (h1 : IST.isRoom σ C) : ∀ τ D,  ¬ (isDoorof σ C τ D) := by
  intro τ D hd
  unfold isRoom at h1
  cases hd with
  | idoor h0 hd  x h2 h3 h4 =>
    unfold isDoor at hd
    obtain ⟨_,hd⟩ := hd
    have cond : #σ = #σ +1 := by rwa [h1.2] at hd
    simp at cond
  | odoor h0 hd j h2 h3 h4 =>
    unfold isDoor at hd
    obtain ⟨_,hd⟩ := hd
    have cond : #σ = #σ +1 := by rwa [h1.2] at hd
    simp at cond

variable (τ D) in
abbrev isOutsideDoor := IST.isDoor τ D ∧ τ = Finset.empty

variable (τ D) in
abbrev isInternalDoor := IST.isDoor τ D ∧ τ.Nonempty

/- Lemma 2-/
omit [Inhabited T] [DecidableEq T] [DecidableEq I] in
lemma outsidedoor_singleton (i : I) : IST.isOutsideDoor Finset.empty {i} := by
  constructor
  · rw [isDoor,isCell,isDominant]
    constructor
    · intro y; use i
      constructor
      · exact Finset.mem_singleton.2 (rfl)
      · intro x hx
        contradiction
    · simp only [Finset.card_singleton]
      rfl
  · rfl


--variable (τ D) in
omit [Inhabited T] [DecidableEq T] [DecidableEq I] in
lemma outsidedoor_is_singleton (h : IST.isOutsideDoor τ  D) :  τ = Finset.empty ∧  ∃ i, D = {i} := by
  obtain ⟨h1, h2⟩ := h
  subst h2
  obtain ⟨_,h3⟩ := h1
  replace h4 : D.card = 1 := by
    simp_all
    rfl
  exact ⟨rfl, Finset.card_eq_one.1 h4⟩



section KeyLemma

-- Definition of the sets M_i used in the proof
def M_set (τ : Finset T) (D : Finset I) (i : I) (h_nonempty : τ.Nonempty) : Set T :=
  {y : T | ∀ k ∈ D, k ≠ i → mini h_nonempty k <[k] y}

-- Predicate for being the maximal element of M_i with respect to <_i
def is_maximal_in_M_set (τ : Finset T) (D : Finset I) (i : I) (h_nonempty : τ.Nonempty) (x : T) : Prop :=
  x ∈ M_set τ D i h_nonempty ∧ ∀ y ∈ M_set τ D i h_nonempty, y ≤[i] x

-- The maximal element m_i when M_i is nonempty
noncomputable def m_element [Fintype T] (τ : Finset T) (D : Finset I) (i : I) (h_nonempty : τ.Nonempty)
    (h : (M_set τ D i h_nonempty).Nonempty) : T :=
  @Finset.max' _ (IST i) (M_set τ D i h_nonempty).toFinset (Set.toFinset_nonempty.mpr h)

-- Theorem: m_element is indeed the maximal element
omit[Inhabited T][DecidableEq T][DecidableEq I] in
theorem m_element_is_maximal [Fintype T] (τ : Finset T) (D : Finset I) (i : I) (h_nonempty : τ.Nonempty)
    (h : (M_set τ D i h_nonempty).Nonempty) :
    is_maximal_in_M_set τ D i h_nonempty (m_element τ D i h_nonempty h) := by
  unfold is_maximal_in_M_set m_element
  let s_finset := (M_set τ D i h_nonempty).toFinset
  have h_nonempty_finset: s_finset.Nonempty := Set.toFinset_nonempty.mpr h
  constructor
  · rw [←Set.mem_toFinset]
    exact @Finset.max'_mem _ (IST i) s_finset h_nonempty_finset
  · intros y hy
    rw [←Set.mem_toFinset] at hy
    apply @Finset.le_max' _ (IST i)
    exact hy

-- Sublemma 3.1: τ is dominant with respect to D - i iff i ∈ {a,b} and M_i = ∅
omit [Inhabited T] in
lemma isDominant_erase_iff_M_set_empty [Fintype T] (τ : Finset T) (D : Finset I)
    (h_door : IST.isDoor τ D) (h_nonempty : τ.Nonempty) :
    ∀ i ∈ D, (IST.isDominant τ (D.erase i) ↔
      (∃ a b, a ∈ D ∧ b ∈ D ∧ a ≠ b ∧
       mini h_nonempty a = mini h_nonempty b ∧
       (i = a ∨ i = b) ∧
       M_set τ D i h_nonempty = ∅)) := by
  intro i hi
  constructor
  · intro h_dom
    have h_card : D.card = τ.card + 1 := h_door.2
    have h_image_card : D.card = (D.image (mini h_nonempty)).card + 1 := by
      have h_dominant : IST.isDominant τ D := h_door.1
      have h_image_sub : D.image (mini h_nonempty) ⊆ τ := by
        intro x hx
        simp at hx
        obtain ⟨j, _, hj_eq⟩ := hx
        rw [←hj_eq, mini]
        exact @Finset.min'_mem _ (IST j) τ h_nonempty
      have h_image_eq : D.image (mini h_nonempty) = τ := by
        convert (keylemma_of_dominant h_dominant h_nonempty).symm
      rw [h_card, h_image_eq]
    obtain ⟨a, b, ha_mem, hb_mem, h_eq_mini, h_ne, _⟩ := injOn_sdiff D (mini h_nonempty) h_image_card
    use a, b, ha_mem, hb_mem, h_ne, h_eq_mini
    by_cases h_case : i = a ∨ i = b
    · constructor
      · exact h_case
      · ext y
        simp [M_set]
        obtain ⟨k, hk_in_erase, hk_dom⟩ := h_dom y
        have hk_in_D : k ∈ D := (Finset.mem_erase.mp hk_in_erase).2
        have hk_ne_i : k ≠ i := (Finset.mem_erase.mp hk_in_erase).1
        use k, hk_in_D, hk_ne_i
    · push_neg at h_case
      obtain ⟨h_i_ne_a, h_i_ne_b⟩ := h_case

      have h_a_in_erase : a ∈ D.erase i := Finset.mem_erase.mpr ⟨h_i_ne_a.symm, ha_mem⟩
      have h_b_in_erase : b ∈ D.erase i := Finset.mem_erase.mpr ⟨h_i_ne_b.symm, hb_mem⟩

      have h_not_inj : ¬Set.InjOn (mini h_nonempty) (D.erase i : Set I) := by
        intro h_inj
        exact h_ne (h_inj h_a_in_erase h_b_in_erase h_eq_mini)

      have h_image_lt : ((D.erase i).image (mini h_nonempty)).card < (D.erase i).card := by
        by_contra h_not_lt
        push_neg at h_not_lt
        have h_eq : ((D.erase i).image (mini h_nonempty)).card = (D.erase i).card :=
          le_antisymm Finset.card_image_le h_not_lt
        have h_inj : Set.InjOn (mini h_nonempty) (D.erase i : Set I) :=
          Finset.injOn_of_card_image_eq h_eq
        exact h_not_inj h_inj
      exfalso
      have h_dom_image := keylemma_of_dominant h_dom h_nonempty
      have h_tau_eq_image : τ.card = ((D.erase i).image (mini h_nonempty)).card := by
        congr; ext; simp [h_dom_image]
      have h_tau_eq_erase : τ.card = (D.erase i).card := by
        rw [Finset.card_erase_of_mem hi, h_door.2]; simp
      rw [h_tau_eq_erase] at h_tau_eq_image
      rw [h_tau_eq_image] at h_image_lt
      exact not_lt.mpr (le_refl _) h_image_lt
  · rintro ⟨a, b, ha_mem, hb_mem, h_ne, h_eq_mini, h_i_case, h_Mi_empty⟩
    intro y
    unfold M_set at h_Mi_empty
    simp only [Set.eq_empty_iff_forall_not_mem, Set.mem_setOf_eq] at h_Mi_empty
    specialize h_Mi_empty y
    push_neg at h_Mi_empty
    obtain ⟨k, hk_mem, hk_ne_i, hk_not_lt⟩ := h_Mi_empty
    use k
    constructor
    · exact Finset.mem_erase.mpr ⟨hk_ne_i, hk_mem⟩
    · intro x hx
      letI : LinearOrder T := IST k
      have h_y_le_mini : y ≤[k] mini h_nonempty k := not_lt.mp hk_not_lt
      have h_mini_le_x : mini h_nonempty k ≤[k] x := Finset.min'_le τ x hx
      exact @le_trans _ (IST k).toPreorder _ _ _ h_y_le_mini h_mini_le_x

/- Equations (1) and (2) in Sublemma 3.2 of the paper. -/
omit [Inhabited T] [DecidableEq I] in
lemma mini_insert_eq_old_or_new (τ : Finset T) (h_nonempty : τ.Nonempty)
    (x : T) (i : I) :
    mini (Finset.insert_nonempty x τ) i = mini h_nonempty i ∨
      mini (Finset.insert_nonempty x τ) i = x := by
  letI := IST i
  change (insert x τ).min' _ = τ.min' h_nonempty ∨ (insert x τ).min' _ = x
  have hm := @Finset.min'_mem T (IST i) (insert x τ) (Finset.insert_nonempty x τ)
  rcases Finset.mem_insert.mp hm with hx | ht
  · exact Or.inr hx
  · left
    apply le_antisymm
    · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.min'_mem τ h_nonempty))
    · exact Finset.min'_le _ _ ht

-- Sublemma 3.2: inserting x preserves dominance exactly when x is maximal in M_i.
omit [Inhabited T] in
lemma isDominant_insert_iff_maximal_in_M_set [Fintype T]
    (τ : Finset T) (D : Finset I) (x : T)
    (h_door : IST.isDoor τ D) (h_nonempty : τ.Nonempty) (h_not_mem : x ∉ τ)
    (a b : I) (ha : a ∈ D) (hb : b ∈ D) (hab : a ≠ b)
    (h_eq : mini h_nonempty a = mini h_nonempty b) :
    IST.isDominant (insert x τ) D ↔
    (∃ i ∈ ({a, b} : Finset I), (M_set τ D i h_nonempty).Nonempty ∧
     is_maximal_in_M_set τ D i h_nonempty x) := by
  constructor
  · intro h_dominant
    have h_insert_nonempty : (insert x τ).Nonempty := Finset.insert_nonempty x τ
    have h_min_eq_image : D.image (mini h_insert_nonempty) = insert x τ := by
      convert (keylemma_of_dominant h_dominant h_insert_nonempty).symm
    have h_x_is_min : ∃ i ∈ D, mini h_insert_nonempty i = x := by
      have h_x_in_image : x ∈ D.image (mini h_insert_nonempty) := by
        rw [h_min_eq_image]
        exact Finset.mem_insert_self x τ
      exact Finset.mem_image.mp h_x_in_image
    obtain ⟨i, hi_mem, hi_eq⟩ := h_x_is_min
    have h_is_room : isRoom (insert x τ) D := by
      unfold isRoom
      constructor
      · exact h_dominant
      · rw [Finset.card_insert_of_not_mem h_not_mem, h_door.2]
    have h_inj_insert : Set.InjOn (mini h_insert_nonempty) (D : Set I) := by
      apply Finset.injOn_of_card_image_eq
      rw [h_min_eq_image, h_is_room.2]
    have h_mini_lt_x : ∀ k ∈ D, k ≠ i → mini h_nonempty k <[k] x := by
      intros k hk_mem hk_ne_i
      have h_mini_cases :
          mini h_insert_nonempty k = mini h_nonempty k ∨ mini h_insert_nonempty k = x := by
        simpa only using mini_insert_eq_old_or_new τ h_nonempty x k

      have h_mini_neq_x : mini h_insert_nonempty k ≠ x := by
        intro h_eq
        have h_inj : Set.InjOn (mini h_insert_nonempty) (D : Set I) := h_inj_insert
        have hi_mem_D : i ∈ D := hi_mem
        have hk_mem_D : k ∈ D := hk_mem
        have h_mini_i_eq_x : mini h_insert_nonempty i = x := hi_eq
        exact hk_ne_i (h_inj hi_mem_D hk_mem_D (h_mini_i_eq_x.trans h_eq.symm)).symm
      letI := IST k
      have h_mini_eq_k : mini h_insert_nonempty k = mini h_nonempty k := by
        cases h_mini_cases with
        | inl h => exact h
        | inr h => exact absurd h h_mini_neq_x
      apply lt_of_le_of_ne
      · have h_le : mini h_insert_nonempty k ≤[k] x := by
          apply @Finset.min'_le _ (IST k)
          exact Finset.mem_insert_self x τ
        rw [h_mini_eq_k] at h_le
        exact h_le
      · exact fun h_eq_x => h_not_mem (h_eq_x ▸ Finset.min'_mem τ h_nonempty)
    have h_x_le_mini_i : x ≤[i] mini h_nonempty i := by
      letI := IST i
      rw [← hi_eq]
      unfold mini
      apply Finset.min'_le
      · exact Finset.mem_insert_of_mem (Finset.min'_mem _ h_nonempty)
    have h_i_in_ab : i ∈ ({a, b} : Finset I) := by
      by_cases hik : i = a ∨ i = b
      · simp [hik]
      · push_neg at hik
        obtain ⟨hia, hib⟩ := hik
        have h_mini_eq_for_ne_i : ∀ k ∈ D, k ≠ i → mini h_insert_nonempty k = mini h_nonempty k := by
          intros k hk_mem hk_ne_i
          have h_cases :
              mini h_insert_nonempty k = mini h_nonempty k ∨ mini h_insert_nonempty k = x := by
            simpa only using mini_insert_eq_old_or_new τ h_nonempty x k

          have h_mini_neq_x : mini h_insert_nonempty k ≠ x := by
            intro h_eq_k_x
            exact hk_ne_i (h_inj_insert hk_mem hi_mem (h_eq_k_x.trans hi_eq.symm))
          cases h_cases with
          | inl h => exact h
          | inr h => exact absurd h h_mini_neq_x
        have h_mini_a_eq : mini h_insert_nonempty a = mini h_nonempty a := h_mini_eq_for_ne_i a ha (Ne.symm hia)
        have h_mini_b_eq : mini h_insert_nonempty b = mini h_nonempty b := h_mini_eq_for_ne_i b hb (Ne.symm hib)
        have h_contr : mini h_insert_nonempty a = mini h_insert_nonempty b := by
          rw [h_mini_a_eq, h_mini_b_eq, h_eq]
        exact (hab (h_inj_insert ha hb h_contr)).elim
    use i, h_i_in_ab
    constructor
    · have h_nonempty_M : (M_set τ D i h_nonempty).Nonempty := by
        use x
        unfold M_set
        intro k hk_mem hk_ne_i
        exact h_mini_lt_x k hk_mem hk_ne_i
      exact h_nonempty_M
    · unfold is_maximal_in_M_set
      constructor
      · unfold M_set
        intro k hk_mem hk_ne_i
        exact h_mini_lt_x k hk_mem hk_ne_i
      · intros y hy
        letI := IST i
        unfold M_set at hy
        simp at hy
        obtain ⟨k, hk_in_D, h_y_le_all⟩ := h_dominant y
        by_cases hik : k = i
        · subst hik
          exact h_y_le_all x (Finset.mem_insert_self x τ)
        · have h_lt_y : mini h_nonempty k <[k] y := hy k hk_in_D hik
          have h_mini_mem : mini h_nonempty k ∈ τ := by
            unfold mini
            exact @Finset.min'_mem _ (IST k) _ h_nonempty
          have h_mini_mem_insert : mini h_nonempty k ∈ insert x τ := Finset.mem_insert_of_mem h_mini_mem
          have h_le_m : y ≤[k] mini h_nonempty k := h_y_le_all (mini h_nonempty k) h_mini_mem_insert
          letI := IST k
          exact absurd (lt_of_lt_of_le h_lt_y h_le_m) (lt_irrefl _)

  · rintro ⟨i, hi_mem_ab, h_M_nonempty, h_x_is_max⟩
    have h_x_in_M : x ∈ M_set τ D i h_nonempty := h_x_is_max.1
    unfold isDominant
    intro y
    have h_dom_tau := h_door.1
    obtain ⟨k, hk_in_D, hk_dom⟩ := h_dom_tau y
    by_cases h_k_eq_i : k = i
    · subst h_k_eq_i
      have hk_in_D : k ∈ D := by
        cases Finset.mem_insert.mp hi_mem_ab with
        | inl hk_eq_a => rwa [hk_eq_a]
        | inr hk_eq_b => have : k = b := Finset.mem_singleton.mp hk_eq_b; rw [this]; exact hb
      letI := IST k
      by_cases h_y_le_x : y ≤[k] x
      · use k, hk_in_D
        intro z hz
        cases Finset.mem_insert.mp hz with
        | inl h_z_eq_x => rw [h_z_eq_x]; exact h_y_le_x
        | inr h_z_in_tau => exact hk_dom z h_z_in_tau
      · have h_x_lt_y : x <[k] y := lt_of_not_ge h_y_le_x
        have h_y_not_in_M : y ∉ M_set τ D k h_nonempty := by
          intro h_y_in_M
          have h_y_le_x : y ≤[k] x := h_x_is_max.2 y h_y_in_M
          exact not_le.mpr h_x_lt_y h_y_le_x
        simp [M_set] at h_y_not_in_M
        push_neg at h_y_not_in_M
        obtain ⟨j, hj_in_D, hj_ne_k, hj_not_lt⟩ := h_y_not_in_M
        use j, hj_in_D
        intro z hz
        cases Finset.mem_insert.mp hz with
        | inl h_z_eq_x =>
          rw [h_z_eq_x]
          letI := IST j
          have h_mini_lt_x : mini h_nonempty j <[j] x := h_x_in_M j hj_in_D hj_ne_k
          have h_y_le_mini : y ≤[j] mini h_nonempty j := le_of_not_gt hj_not_lt
          exact le_of_lt (lt_of_le_of_lt h_y_le_mini h_mini_lt_x)
        | inr h_z_in_tau =>
          letI := IST j
          have h_y_le_mini : y ≤[j] mini h_nonempty j := le_of_not_gt hj_not_lt
          have h_mini_le_z : mini h_nonempty j ≤[j] z := Finset.min'_le τ z h_z_in_tau
          exact le_trans h_y_le_mini h_mini_le_z
    · use k, hk_in_D
      intro z hz
      cases Finset.mem_insert.mp hz with
      | inl h_z_eq_x =>
        rw [h_z_eq_x]
        letI := IST k
        have h_y_le_mini : y ≤[k] mini h_nonempty k := hk_dom (mini h_nonempty k) (Finset.min'_mem τ h_nonempty)
        have h_mini_lt_x : mini h_nonempty k <[k] x := h_x_in_M k hk_in_D h_k_eq_i
        exact le_of_lt (lt_of_le_of_lt h_y_le_mini h_mini_lt_x)
      | inr h_z_in_tau =>
        exact hk_dom z h_z_in_tau


-- Key lemma: M_a and M_b are disjoint
omit [Inhabited T][DecidableEq T] in
lemma M_sets_disjoint [Fintype T] (τ : Finset T) (D : Finset I) (a b : I)
    (h_nonempty : τ.Nonempty) (h_door : IST.isDoor τ D)
    (ha : a ∈ D) (hb : b ∈ D) (hab : a ≠ b)
    (h_eq : mini h_nonempty a = mini h_nonempty b) :
    M_set τ D a h_nonempty ∩ M_set τ D b h_nonempty = ∅ := by
  ext y
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false]
  constructor
  · intro ⟨h_in_a, h_in_b⟩
    unfold M_set at h_in_a h_in_b
    have h_b_ne_a : b ≠ a := hab.symm
    have h_mini_b_lt_y : mini h_nonempty b <[b] y := h_in_a b hb h_b_ne_a
    have h_mini_a_lt_y : mini h_nonempty a <[a] y := h_in_b a ha hab
    rw [h_eq] at h_mini_a_lt_y
    obtain ⟨k, hk_in_D, hk_dom⟩ := h_door.1 y
    have h_mini_b_mem : mini h_nonempty b ∈ τ := by
      unfold mini
      exact @Finset.min'_mem _ (IST b) _ h_nonempty
    have h_y_le_mini_b : y ≤[k] mini h_nonempty b := hk_dom (mini h_nonempty b) h_mini_b_mem
    by_cases hk_eq_a : k = a
    · subst hk_eq_a
      letI := IST k
      exact not_le.mpr h_mini_a_lt_y h_y_le_mini_b
    · by_cases hk_eq_b : k = b
      · subst hk_eq_b
        letI := IST k
        exact not_le.mpr h_mini_b_lt_y h_y_le_mini_b
      · have h_mini_k_lt_y : mini h_nonempty k <[k] y := h_in_a k hk_in_D hk_eq_a
        have h_mini_k_mem : mini h_nonempty k ∈ τ := by
          unfold mini
          exact @Finset.min'_mem _ (IST k) _ h_nonempty
        have h_y_le_mini_k : y ≤[k] mini h_nonempty k := hk_dom (mini h_nonempty k) h_mini_k_mem
        letI := IST k
        exact not_le.mpr h_mini_k_lt_y h_y_le_mini_k
  · intro h
    exact False.elim h

omit [Inhabited T][DecidableEq T] in
lemma m_element_not_in_tau [Fintype T] (τ : Finset T) (D : Finset I) (i a b : I)
    (h_door : IST.isDoor τ D) (h_nonempty : τ.Nonempty)
    (ha_mem : a ∈ D) (hb_mem : b ∈ D) (hab : a ≠ b)
    (h_eq_mini : mini h_nonempty a = mini h_nonempty b)
    (h_M_nonempty : (M_set τ D i h_nonempty).Nonempty)
    (h_i_is : i = a ∨ i = b) :
    m_element τ D i h_nonempty h_M_nonempty ∉ τ := by
  let m_i := m_element τ D i h_nonempty h_M_nonempty
  have h_max : is_maximal_in_M_set τ D i h_nonempty m_i :=
    m_element_is_maximal τ D i h_nonempty h_M_nonempty
  intro h_m_in_tau
  obtain ⟨k, hk_mem, hk_dom⟩ := h_door.1 m_i
  by_cases hk_eq_i : k = i
  · subst hk_eq_i
    have h_m_le_mini : m_i ≤[k] mini h_nonempty k := hk_dom (mini h_nonempty k) (by
      unfold mini
      exact @Finset.min'_mem _ (IST k) _ h_nonempty)
    have h_m_eq_mini : m_i = mini h_nonempty k := by
      letI := IST k
      have h_mini_le_m : mini h_nonempty k ≤[k] m_i := Finset.min'_le τ m_i h_m_in_tau
      exact le_antisymm h_m_le_mini h_mini_le_m
    have h_m_in_M : m_i ∈ M_set τ D k h_nonempty := h_max.1
    unfold M_set at h_m_in_M
    cases h_i_is with
    | inl hi_eq_a =>
      subst hi_eq_a
      have h_mini_b_lt_m : mini h_nonempty b <[b] m_i := h_m_in_M b hb_mem hab.symm
      rw [h_m_eq_mini, h_eq_mini] at h_mini_b_lt_m
      letI := IST b
      exact lt_irrefl (mini h_nonempty b) h_mini_b_lt_m
    | inr hi_eq_b =>
      subst hi_eq_b
      have h_mini_a_lt_m : mini h_nonempty a <[a] m_i := h_m_in_M a ha_mem hab
      rw [h_m_eq_mini, ← h_eq_mini] at h_mini_a_lt_m
      letI := IST a
      exact lt_irrefl (mini h_nonempty a) h_mini_a_lt_m
  · have h_m_in_M : m_i ∈ M_set τ D i h_nonempty := h_max.1
    unfold M_set at h_m_in_M
    have h_mini_k_lt_m : mini h_nonempty k <[k] m_i := h_m_in_M k hk_mem hk_eq_i
    have h_m_le_mini_k : m_i ≤[k] mini h_nonempty k := hk_dom (mini h_nonempty k) (by
      unfold mini
      exact @Finset.min'_mem _ (IST k) _ h_nonempty)
    letI := IST k
    exact not_le.mpr h_mini_k_lt_m h_m_le_mini_k

omit [Inhabited T] in
lemma odoor_index_in_pair [Fintype T] (τ : Finset T) (D : Finset I) (C : Finset I)
    (a b j : I) (_h_door : IST.isDoor τ D) (h_nonempty : τ.Nonempty)
    (ha_mem : a ∈ D) (hb_mem : b ∈ D) (hab : a ≠ b)
    (h_eq_mini : mini h_nonempty a = mini h_nonempty b)
    (h_dom : IST.isDominant τ C) (h_room_card : C.card = τ.card)
    (_hj_not_mem : j ∉ C) (hc_eq : D = insert j C) :
    j ∈ ({a, b} : Finset I) := by
  by_contra h_not_in
  simp only [Finset.mem_insert, Finset.mem_singleton] at h_not_in
  push_neg at h_not_in
  obtain ⟨hj_ne_a, hj_ne_b⟩ := h_not_in
  have ha_in_C : a ∈ C := by
    have ha_in_D : a ∈ D := ha_mem
    rw [hc_eq] at ha_in_D
    cases Finset.mem_insert.mp ha_in_D with
    | inl h_eq => exact absurd h_eq (Ne.symm hj_ne_a)
    | inr h_mem => exact h_mem
  have hb_in_C : b ∈ C := by
    have hb_in_D : b ∈ D := hb_mem
    rw [hc_eq] at hb_in_D
    cases Finset.mem_insert.mp hb_in_D with
    | inl h_eq => exact absurd h_eq (Ne.symm hj_ne_b)
    | inr h_mem => exact h_mem
  have h_inj_C : Set.InjOn (mini h_nonempty) (C : Set I) := by
    apply Finset.injOn_of_card_image_eq
    have h_tau_eq_C_image : τ = C.image (mini h_nonempty) := by
      convert keylemma_of_dominant h_dom h_nonempty
    rw [←h_tau_eq_C_image]
    exact h_room_card.symm
  exact hab (h_inj_C ha_in_C hb_in_C h_eq_mini)

omit [Inhabited T] [DecidableEq T] [DecidableEq I] in
lemma maximal_element_unique [Fintype T] (τ : Finset T) (D : Finset I) (i : I)
    (h_nonempty : τ.Nonempty) (h_M_nonempty : (M_set τ D i h_nonempty).Nonempty)
    (x : T) (h_x_max : is_maximal_in_M_set τ D i h_nonempty x) :
    x = m_element τ D i h_nonempty h_M_nonempty := by
  let m_i := m_element τ D i h_nonempty h_M_nonempty
  have h_mi_max : is_maximal_in_M_set τ D i h_nonempty m_i :=
    m_element_is_maximal τ D i h_nonempty h_M_nonempty
  letI := IST i
  have h_x_in_M : x ∈ M_set τ D i h_nonempty := h_x_max.1
  have h_mi_in_M : m_i ∈ M_set τ D i h_nonempty := h_mi_max.1
  have h_x_le_mi : x ≤[i] m_i := h_mi_max.2 x h_x_in_M
  have h_mi_le_x : m_i ≤[i] x := h_x_max.2 m_i h_mi_in_M
  exact le_antisymm h_x_le_mi h_mi_le_x

omit [Inhabited T] in
lemma idoor_determines_element [Fintype T] (τ : Finset T) (D : Finset I)
    (a b : I) (h_door : IST.isDoor τ D) (h_nonempty : τ.Nonempty)
    (ha_mem : a ∈ D) (hb_mem : b ∈ D) (hab : a ≠ b)
    (h_eq_mini : mini h_nonempty a = mini h_nonempty b)
    (h_Ma_nonempty : (M_set τ D a h_nonempty).Nonempty)
    (h_Mb_nonempty : (M_set τ D b h_nonempty).Nonempty)
    (x : T) (h_room : IST.isRoom (insert x τ) D)
    (hx_not_mem : x ∉ τ) :
    x = m_element τ D a h_nonempty h_Ma_nonempty ∨
    x = m_element τ D b h_nonempty h_Mb_nonempty := by
  have h_dom : IST.isDominant (insert x τ) D := h_room.1
  have h_exists_max : ∃ i ∈ ({a, b} : Finset I), (M_set τ D i h_nonempty).Nonempty ∧
      is_maximal_in_M_set τ D i h_nonempty x := by
    apply (isDominant_insert_iff_maximal_in_M_set τ D x h_door h_nonempty hx_not_mem
      a b ha_mem hb_mem hab h_eq_mini).mp
    exact h_dom
  obtain ⟨i, hi_mem, hi_nonempty, hi_max⟩ := h_exists_max
  have h_x_eq_mi : x = m_element τ D i h_nonempty hi_nonempty :=
    maximal_element_unique τ D i h_nonempty hi_nonempty x hi_max
  cases Finset.mem_insert.mp hi_mem with
  | inl hi_eq_a =>
    left
    subst hi_eq_a
    exact h_x_eq_mi
  | inr hi_eq_b =>
    right
    have heq : i = b := Finset.mem_singleton.mp hi_eq_b
    subst heq
    exact h_x_eq_mi

/- The two constructions used in Lemma 3 of Ivanov's paper.  Keeping them as
ordinary lemmas makes the four empty/nonempty cases in the incidence proof
read exactly like the paper, without changing the room/door definitions. -/
omit [Inhabited T] in
lemma room_and_door_of_M_nonempty [Fintype T]
    (τ : Finset T) (D : Finset I) (a b i : I)
    (h_door : IST.isDoor τ D) (h_nonempty : τ.Nonempty)
    (ha_mem : a ∈ D) (hb_mem : b ∈ D) (hab : a ≠ b)
    (h_eq_mini : mini h_nonempty a = mini h_nonempty b)
    (hi : i = a ∨ i = b) (hMi : (M_set τ D i h_nonempty).Nonempty) :
    IST.isRoom (insert (m_element τ D i h_nonempty hMi) τ) D ∧
      isDoorof τ D (insert (m_element τ D i h_nonempty hMi) τ) D := by
  have hmi_not_mem : m_element τ D i h_nonempty hMi ∉ τ :=
    m_element_not_in_tau τ D i a b h_door h_nonempty ha_mem hb_mem hab
      h_eq_mini hMi hi
  have hi_pair : i ∈ ({a, b} : Finset I) := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hi
  have hdom :
      IST.isDominant (insert (m_element τ D i h_nonempty hMi) τ) D :=
    (isDominant_insert_iff_maximal_in_M_set τ D (m_element τ D i h_nonempty hMi)
      h_door h_nonempty
      hmi_not_mem a b ha_mem hb_mem hab h_eq_mini).2
      ⟨i, hi_pair, hMi, m_element_is_maximal τ D i h_nonempty hMi⟩
  have hroom : IST.isRoom (insert (m_element τ D i h_nonempty hMi) τ) D := by
    refine ⟨hdom, ?_⟩
    rw [Finset.card_insert_of_not_mem hmi_not_mem, h_door.2]
  exact ⟨hroom, isDoorof.idoor hdom h_door _ hmi_not_mem rfl rfl⟩

omit [Inhabited T] in
lemma room_and_door_of_M_empty [Fintype T]
    (τ : Finset T) (D : Finset I) (a b i : I)
    (h_door : IST.isDoor τ D) (h_nonempty : τ.Nonempty)
    (ha_mem : a ∈ D) (hb_mem : b ∈ D) (hab : a ≠ b)
    (h_eq_mini : mini h_nonempty a = mini h_nonempty b)
    (hi_mem : i ∈ D) (hi : i = a ∨ i = b)
    (hMi : M_set τ D i h_nonempty = ∅) :
    IST.isRoom τ (D.erase i) ∧ isDoorof τ D τ (D.erase i) := by
  have hdom : IST.isDominant τ (D.erase i) :=
    (isDominant_erase_iff_M_set_empty τ D h_door h_nonempty i hi_mem).2
      ⟨a, b, ha_mem, hb_mem, hab, h_eq_mini, hi, hMi⟩
  have hroom : IST.isRoom τ (D.erase i) := by
    refine ⟨hdom, ?_⟩
    rw [Finset.card_erase_of_mem hi_mem, h_door.2]
    omega
  exact ⟨hroom, isDoorof.odoor hdom h_door i (Finset.not_mem_erase i D) rfl
    (Finset.insert_erase hi_mem).symm⟩

omit [Inhabited T] in
lemma incident_room_classification [Fintype T]
    (τ : Finset T) (D : Finset I) (a b : I)
    (h_door : IST.isDoor τ D) (h_nonempty : τ.Nonempty)
    (ha_mem : a ∈ D) (hb_mem : b ∈ D) (hab : a ≠ b)
    (h_eq_mini : mini h_nonempty a = mini h_nonempty b)
    (σ : Finset T) (C : Finset I) (h_room : IST.isRoom σ C)
    (h_door_rel : isDoorof τ D σ C) :
    (∃ x i, x ∉ τ ∧ i ∈ ({a, b} : Finset I) ∧
      (M_set τ D i h_nonempty).Nonempty ∧
      is_maximal_in_M_set τ D i h_nonempty x ∧
      σ = insert x τ ∧ C = D) ∨
    (∃ i, i ∈ ({a, b} : Finset I) ∧ M_set τ D i h_nonempty = ∅ ∧
      σ = τ ∧ C = D.erase i) := by
  cases h_door_rel with
  | idoor hdom _ x hx_not_mem h_insert h_colors =>
      have hdom' : IST.isDominant (insert x τ) D := by
        simpa only [h_insert, h_colors] using hdom
      obtain ⟨i, hi_pair, hMi, hmax⟩ :=
        (isDominant_insert_iff_maximal_in_M_set τ D x h_door h_nonempty hx_not_mem
          a b ha_mem hb_mem hab
          h_eq_mini).1 hdom'
      exact Or.inl ⟨x, i, hx_not_mem, hi_pair, hMi, hmax, h_insert.symm, h_colors.symm⟩
  | odoor hdom _ i hi_not_mem h_tau h_insert =>
      have hdom' : IST.isDominant τ C := by
        simpa only [h_tau] using hdom
      have hcard : C.card = τ.card := by
        simpa only [h_tau] using h_room.2
      have hi_mem : i ∈ D := by
        rw [h_insert]
        exact Finset.mem_insert_self i C
      have hi_pair : i ∈ ({a, b} : Finset I) :=
        odoor_index_in_pair τ D C a b i h_door h_nonempty ha_mem hb_mem hab
          h_eq_mini hdom' hcard hi_not_mem h_insert
      have hC : C = D.erase i := by
        rw [h_insert]
        exact (Finset.erase_insert hi_not_mem).symm
      have hdom_erase : IST.isDominant τ (D.erase i) := by
        simpa only [← hC] using hdom'
      obtain ⟨_, _, _, _, _, _, _, hMi⟩ :=
        (isDominant_erase_iff_M_set_empty τ D h_door h_nonempty i hi_mem).1 hdom_erase
      exact Or.inr ⟨i, hi_pair, hMi, h_tau.symm, hC⟩

omit [Inhabited T] in
lemma incident_room_eq_of_both_M_nonempty [Fintype T]
    (τ : Finset T) (D : Finset I) (a b : I)
    (h_door : IST.isDoor τ D) (h_nonempty : τ.Nonempty)
    (ha_mem : a ∈ D) (hb_mem : b ∈ D) (hab : a ≠ b)
    (h_eq_mini : mini h_nonempty a = mini h_nonempty b)
    (hMa : (M_set τ D a h_nonempty).Nonempty)
    (hMb : (M_set τ D b h_nonempty).Nonempty)
    (σ : Finset T) (C : Finset I) (h_room : IST.isRoom σ C)
    (h_door_rel : isDoorof τ D σ C) :
    (σ = insert (m_element τ D a h_nonempty hMa) τ ∧ C = D) ∨
      (σ = insert (m_element τ D b h_nonempty hMb) τ ∧ C = D) := by
  rcases incident_room_classification τ D a b h_door h_nonempty ha_mem hb_mem hab
      h_eq_mini σ C h_room h_door_rel with hInner | hOuter
  · obtain ⟨x, i, _, hi, _, hmax, hσ, hC⟩ := hInner
    rcases Finset.mem_insert.mp hi with hi | hi
    · subst i
      left
      exact ⟨by simpa only [maximal_element_unique τ D a h_nonempty hMa x hmax] using hσ, hC⟩
    · have hi : i = b := Finset.mem_singleton.mp hi
      subst i
      right
      exact ⟨by simpa only [maximal_element_unique τ D b h_nonempty hMb x hmax] using hσ, hC⟩
  · obtain ⟨i, hi, hMi, _, _⟩ := hOuter
    rcases Finset.mem_insert.mp hi with hi | hi
    · subst i
      exact ((Set.not_nonempty_iff_eq_empty.mpr hMi) hMa).elim
    · have hi : i = b := Finset.mem_singleton.mp hi
      subst i
      exact ((Set.not_nonempty_iff_eq_empty.mpr hMi) hMb).elim

omit [Inhabited T] in
lemma incident_room_eq_of_left_M_nonempty [Fintype T]
    (τ : Finset T) (D : Finset I) (a b : I)
    (h_door : IST.isDoor τ D) (h_nonempty : τ.Nonempty)
    (ha_mem : a ∈ D) (hb_mem : b ∈ D) (hab : a ≠ b)
    (h_eq_mini : mini h_nonempty a = mini h_nonempty b)
    (hMa : (M_set τ D a h_nonempty).Nonempty)
    (hMb : M_set τ D b h_nonempty = ∅)
    (σ : Finset T) (C : Finset I) (h_room : IST.isRoom σ C)
    (h_door_rel : isDoorof τ D σ C) :
    (σ = insert (m_element τ D a h_nonempty hMa) τ ∧ C = D) ∨
      (σ = τ ∧ C = D.erase b) := by
  rcases incident_room_classification τ D a b h_door h_nonempty ha_mem hb_mem hab
      h_eq_mini σ C h_room h_door_rel with hInner | hOuter
  · obtain ⟨x, i, _, hi, hMi, hmax, hσ, hC⟩ := hInner
    rcases Finset.mem_insert.mp hi with hi | hi
    · subst i
      left
      exact ⟨by simpa only [maximal_element_unique τ D a h_nonempty hMa x hmax] using hσ, hC⟩
    · have hi : i = b := Finset.mem_singleton.mp hi
      subst i
      exact ((Set.not_nonempty_iff_eq_empty.mpr hMb) hMi).elim
  · obtain ⟨i, hi, hMi, hσ, hC⟩ := hOuter
    rcases Finset.mem_insert.mp hi with hi | hi
    · subst i
      exact ((Set.not_nonempty_iff_eq_empty.mpr hMi) hMa).elim
    · have hi : i = b := Finset.mem_singleton.mp hi
      subst i
      exact Or.inr ⟨hσ, hC⟩

omit [Inhabited T] in
lemma incident_room_eq_of_right_M_nonempty [Fintype T]
    (τ : Finset T) (D : Finset I) (a b : I)
    (h_door : IST.isDoor τ D) (h_nonempty : τ.Nonempty)
    (ha_mem : a ∈ D) (hb_mem : b ∈ D) (hab : a ≠ b)
    (h_eq_mini : mini h_nonempty a = mini h_nonempty b)
    (hMa : M_set τ D a h_nonempty = ∅)
    (hMb : (M_set τ D b h_nonempty).Nonempty)
    (σ : Finset T) (C : Finset I) (h_room : IST.isRoom σ C)
    (h_door_rel : isDoorof τ D σ C) :
    (σ = insert (m_element τ D b h_nonempty hMb) τ ∧ C = D) ∨
      (σ = τ ∧ C = D.erase a) := by
  rcases incident_room_classification τ D a b h_door h_nonempty ha_mem hb_mem hab
      h_eq_mini σ C h_room h_door_rel with hInner | hOuter
  · obtain ⟨x, i, _, hi, hMi, hmax, hσ, hC⟩ := hInner
    rcases Finset.mem_insert.mp hi with hi | hi
    · subst i
      exact ((Set.not_nonempty_iff_eq_empty.mpr hMa) hMi).elim
    · have hi : i = b := Finset.mem_singleton.mp hi
      subst i
      left
      exact ⟨by simpa only [maximal_element_unique τ D b h_nonempty hMb x hmax] using hσ, hC⟩
  · obtain ⟨i, hi, hMi, hσ, hC⟩ := hOuter
    rcases Finset.mem_insert.mp hi with hi | hi
    · subst i
      exact Or.inr ⟨hσ, hC⟩
    · have hi : i = b := Finset.mem_singleton.mp hi
      subst i
      exact ((Set.not_nonempty_iff_eq_empty.mpr hMi) hMb).elim

omit [Inhabited T] in
lemma incident_room_eq_of_both_M_empty [Fintype T]
    (τ : Finset T) (D : Finset I) (a b : I)
    (h_door : IST.isDoor τ D) (h_nonempty : τ.Nonempty)
    (ha_mem : a ∈ D) (hb_mem : b ∈ D) (hab : a ≠ b)
    (h_eq_mini : mini h_nonempty a = mini h_nonempty b)
    (hMa : M_set τ D a h_nonempty = ∅)
    (hMb : M_set τ D b h_nonempty = ∅)
    (σ : Finset T) (C : Finset I) (h_room : IST.isRoom σ C)
    (h_door_rel : isDoorof τ D σ C) :
    (σ = τ ∧ C = D.erase a) ∨ (σ = τ ∧ C = D.erase b) := by
  rcases incident_room_classification τ D a b h_door h_nonempty ha_mem hb_mem hab
      h_eq_mini σ C h_room h_door_rel with hInner | hOuter
  · obtain ⟨_, i, _, hi, hMi, _, _, _⟩ := hInner
    rcases Finset.mem_insert.mp hi with hi | hi
    · subst i
      exact ((Set.not_nonempty_iff_eq_empty.mpr hMa) hMi).elim
    · have hi : i = b := Finset.mem_singleton.mp hi
      subst i
      exact ((Set.not_nonempty_iff_eq_empty.mpr hMb) hMi).elim
  · obtain ⟨i, hi, _, hσ, hC⟩ := hOuter
    rcases Finset.mem_insert.mp hi with hi | hi
    · subst i
      exact Or.inl ⟨hσ, hC⟩
    · have hi : i = b := Finset.mem_singleton.mp hi
      subst i
      exact Or.inr ⟨hσ, hC⟩

/- Lemma 3-/
omit [Inhabited T] in
theorem internal_door_two_rooms [Fintype T] (τ : Finset T) (D : Finset I)
    (h_int_door : IST.isInternalDoor τ D) :
    ∃ (σ₁ σ₂ : Finset T) (C₁ C₂ : Finset I),
      (σ₁, C₁) ≠ (σ₂, C₂) ∧
      IST.isRoom σ₁ C₁ ∧
      IST.isRoom σ₂ C₂ ∧
      isDoorof τ D σ₁ C₁ ∧
      isDoorof τ D σ₂ C₂ ∧
      (∀ σ C, IST.isRoom σ C → isDoorof τ D σ C →
       (σ = σ₁ ∧ C = C₁) ∨ (σ = σ₂ ∧ C = C₂)) := by
  obtain ⟨h_door, h_nonempty⟩ := h_int_door
  have h_card : D.card = τ.card + 1 := h_door.2
  have h_image_card : D.card = (D.image (mini h_nonempty)).card + 1 := by
    have h_dominant : IST.isDominant τ D := h_door.1
    have h_image_eq : D.image (mini h_nonempty) = τ := by
      convert (keylemma_of_dominant h_dominant h_nonempty).symm
    rw [h_card, h_image_eq]
  obtain ⟨a, b, ha_mem, hb_mem, h_eq_mini, hab, _⟩ := injOn_sdiff D (mini h_nonempty) h_image_card
  have h_disjoint : M_set τ D a h_nonempty ∩ M_set τ D b h_nonempty = ∅ :=
    M_sets_disjoint τ D a b h_nonempty h_door ha_mem hb_mem hab h_eq_mini
  by_cases h_Ma_nonempty : (M_set τ D a h_nonempty).Nonempty
  · by_cases h_Mb_nonempty : (M_set τ D b h_nonempty).Nonempty
    · let m_a := m_element τ D a h_nonempty h_Ma_nonempty
      let m_b := m_element τ D b h_nonempty h_Mb_nonempty
      have h_ma_max : is_maximal_in_M_set τ D a h_nonempty m_a :=
        m_element_is_maximal τ D a h_nonempty h_Ma_nonempty
      have h_mb_max : is_maximal_in_M_set τ D b h_nonempty m_b :=
        m_element_is_maximal τ D b h_nonempty h_Mb_nonempty
      have h_ma_ne_mb : m_a ≠ m_b := by
        intro h_eq
        have h_ma_in_Ma : m_a ∈ M_set τ D a h_nonempty := h_ma_max.1
        have h_mb_in_Mb : m_b ∈ M_set τ D b h_nonempty := h_mb_max.1
        rw [h_eq] at h_ma_in_Ma
        have h_in_inter : m_b ∈ M_set τ D a h_nonempty ∩ M_set τ D b h_nonempty :=
          ⟨h_ma_in_Ma, h_mb_in_Mb⟩
        rw [h_disjoint] at h_in_inter
        exact Set.not_mem_empty m_b h_in_inter
      have h_ma_not_mem : m_a ∉ τ :=
        m_element_not_in_tau τ D a a b h_door h_nonempty ha_mem hb_mem hab h_eq_mini h_Ma_nonempty (Or.inl rfl)
      have h_mb_not_mem : m_b ∉ τ :=
        m_element_not_in_tau τ D b a b h_door h_nonempty ha_mem hb_mem hab h_eq_mini h_Mb_nonempty (Or.inr rfl)
      obtain ⟨h_room_a, h_door_a⟩ :=
        room_and_door_of_M_nonempty τ D a b a h_door h_nonempty ha_mem hb_mem hab
          h_eq_mini (Or.inl rfl) h_Ma_nonempty
      obtain ⟨h_room_b, h_door_b⟩ :=
        room_and_door_of_M_nonempty τ D a b b h_door h_nonempty ha_mem hb_mem hab
          h_eq_mini (Or.inr rfl) h_Mb_nonempty
      use insert m_a τ, insert m_b τ, D, D
      constructor
      · intro h_pair_eq
        have h_eq : insert m_a τ = insert m_b τ := congr_arg Prod.fst h_pair_eq
        have : m_a = m_b := by
          have h_ma_in : m_a ∈ insert m_a τ := Finset.mem_insert_self m_a τ
          rw [h_eq] at h_ma_in
          cases Finset.mem_insert.mp h_ma_in with
          | inl h => exact h
          | inr h => exact absurd h h_ma_not_mem
        exact h_ma_ne_mb this
      constructor
      · exact h_room_a
      constructor
      · exact h_room_b
      constructor
      · exact h_door_a
      constructor
      · exact h_door_b
      · intros σ C h_room h_door_rel
        simpa only [m_a, m_b] using
          incident_room_eq_of_both_M_nonempty τ D a b h_door h_nonempty ha_mem hb_mem
            hab h_eq_mini h_Ma_nonempty h_Mb_nonempty σ C h_room h_door_rel

    · let m_a := m_element τ D a h_nonempty h_Ma_nonempty
      have h_ma_max : is_maximal_in_M_set τ D a h_nonempty m_a :=
        m_element_is_maximal τ D a h_nonempty h_Ma_nonempty
      have h_ma_not_mem : m_a ∉ τ :=
        m_element_not_in_tau τ D a a b h_door h_nonempty ha_mem hb_mem hab h_eq_mini h_Ma_nonempty (Or.inl rfl)
      have h_Mb_empty : M_set τ D b h_nonempty = ∅ := Set.not_nonempty_iff_eq_empty.mp h_Mb_nonempty
      obtain ⟨h_room_a, h_door_a⟩ :=
        room_and_door_of_M_nonempty τ D a b a h_door h_nonempty ha_mem hb_mem hab
          h_eq_mini (Or.inl rfl) h_Ma_nonempty
      obtain ⟨h_room_b, h_door_b⟩ :=
        room_and_door_of_M_empty τ D a b b h_door h_nonempty ha_mem hb_mem hab
          h_eq_mini hb_mem (Or.inr rfl) h_Mb_empty
      use insert m_a τ, τ, D, D.erase b
      constructor
      · intro h_pair_eq
        have h_eq : insert m_a τ = τ := congr_arg Prod.fst h_pair_eq
        have h_ma_in : m_a ∈ insert m_a τ := Finset.mem_insert_self m_a τ
        rw [h_eq] at h_ma_in
        exact h_ma_not_mem h_ma_in
      constructor
      · exact h_room_a
      constructor
      · exact h_room_b
      constructor
      · exact h_door_a
      constructor
      · exact h_door_b
      · intros σ C h_room h_door_rel
        simpa only [m_a] using
          incident_room_eq_of_left_M_nonempty τ D a b h_door h_nonempty ha_mem hb_mem
            hab h_eq_mini h_Ma_nonempty h_Mb_empty σ C h_room h_door_rel

  · have h_Ma_empty : M_set τ D a h_nonempty = ∅ := Set.not_nonempty_iff_eq_empty.mp h_Ma_nonempty
    by_cases h_Mb_nonempty : (M_set τ D b h_nonempty).Nonempty
    · let m_b := m_element τ D b h_nonempty h_Mb_nonempty
      have h_mb_max : is_maximal_in_M_set τ D b h_nonempty m_b :=
        m_element_is_maximal τ D b h_nonempty h_Mb_nonempty
      have h_mb_not_mem : m_b ∉ τ :=
        m_element_not_in_tau τ D b a b h_door h_nonempty ha_mem hb_mem hab h_eq_mini h_Mb_nonempty (Or.inr rfl)
      obtain ⟨h_room_b, h_door_b⟩ :=
        room_and_door_of_M_nonempty τ D a b b h_door h_nonempty ha_mem hb_mem hab
          h_eq_mini (Or.inr rfl) h_Mb_nonempty
      obtain ⟨h_room_a, h_door_a⟩ :=
        room_and_door_of_M_empty τ D a b a h_door h_nonempty ha_mem hb_mem hab
          h_eq_mini ha_mem (Or.inl rfl) h_Ma_empty
      use insert m_b τ, τ, D, D.erase a
      constructor
      · intro h_pair_eq
        have h_eq : insert m_b τ = τ := congr_arg Prod.fst h_pair_eq
        have h_mb_in : m_b ∈ insert m_b τ := Finset.mem_insert_self m_b τ
        rw [h_eq] at h_mb_in
        exact h_mb_not_mem h_mb_in
      constructor
      · exact h_room_b
      constructor
      · exact h_room_a
      constructor
      · exact h_door_b
      constructor
      · exact h_door_a
      · intros σ C h_room h_door_rel
        simpa only [m_b] using
          incident_room_eq_of_right_M_nonempty τ D a b h_door h_nonempty ha_mem hb_mem
            hab h_eq_mini h_Ma_empty h_Mb_nonempty σ C h_room h_door_rel

    · have h_Mb_empty : M_set τ D b h_nonempty = ∅ := Set.not_nonempty_iff_eq_empty.mp h_Mb_nonempty
      obtain ⟨h_room_b, h_door_b⟩ :=
        room_and_door_of_M_empty τ D a b b h_door h_nonempty ha_mem hb_mem hab
          h_eq_mini hb_mem (Or.inr rfl) h_Mb_empty
      obtain ⟨h_room_a, h_door_a⟩ :=
        room_and_door_of_M_empty τ D a b a h_door h_nonempty ha_mem hb_mem hab
          h_eq_mini ha_mem (Or.inl rfl) h_Ma_empty
      use τ, τ, D.erase b, D.erase a
      constructor
      · intro h_pair_eq
        have h_erasure_eq : D.erase b = D.erase a := congr_arg Prod.snd h_pair_eq
        have h_a_in_erase_b : a ∈ D.erase b := Finset.mem_erase.mpr ⟨hab, ha_mem⟩
        rw [h_erasure_eq] at h_a_in_erase_b
        exact (Finset.not_mem_erase a D) h_a_in_erase_b
      constructor
      · exact h_room_b
      constructor
      · exact h_room_a
      constructor
      · exact h_door_b
      constructor
      · exact h_door_a
      · intros σ C h_room h_door_rel
        rcases incident_room_eq_of_both_M_empty τ D a b h_door h_nonempty ha_mem
            hb_mem hab h_eq_mini h_Ma_empty h_Mb_empty σ C h_room h_door_rel with
          hA | hB
        · exact Or.inr hA
        · exact Or.inl hB


end KeyLemma


noncomputable section Scarf

open Classical


--variable [IST : IndexedLOrder I T]

variable (c : T → I) (σ : Finset T) (C : Finset I)

def isColorful : Prop := IST.isCell σ C ∧ σ.image c   = C

def isNearlyColorful : Prop := IST.isCell σ C ∧ (C \ σ.image c).card = 1

def isTypedNC (i : I) (σ : Finset T) (C : Finset I): Prop := IST.isCell σ C ∧ (C \ (σ.image c)) = {i}


variable {c σ C}


omit [Inhabited T] [DecidableEq T] in
lemma not_colorful_of_TypedNC (h1 : isTypedNC c i σ C) : ¬ IST.isColorful c σ C := by
  intro h
  unfold isTypedNC at h1
  unfold isColorful at h
  have h_diff := h1.2
  have h_ne : σ.image c ≠ C := by
    intro h_eq
    rw [←h_eq, Finset.sdiff_self] at h_diff
    have h_singleton_nonempty : ({i} : Finset I).Nonempty := Finset.singleton_nonempty i
    rw [←h_diff] at h_singleton_nonempty
    exact Finset.not_nonempty_empty h_singleton_nonempty
  exact h_ne h.2

omit [Inhabited T] [DecidableEq T] in
lemma NC_of_TNC (h1 : isTypedNC c i σ C) : isNearlyColorful c σ C := by
  have hcell := h1.1
  have heq := h1.2
  constructor
  · exact hcell
  · rw [heq]
    have h_eq : C \ image c σ = {i} := by
      rw [heq]
    rw [←heq, h_eq]
    exact Finset.card_singleton i


lemma Finset.eq_of_mem_of_card_one {α : Type*} [DecidableEq α] {s : Finset α} {a : α} (h_mem : a ∈ s) (h_card : s.card = 1) : s = {a} :=
  Finset.eq_singleton_iff_unique_mem.mpr ⟨h_mem, fun y hy =>
    let ⟨b, hb⟩ := Finset.card_eq_one.mp h_card
    have h_a_eq_b : a = b := Finset.eq_of_mem_singleton (hb ▸ h_mem)
    have h_y_eq_b : y = b := Finset.eq_of_mem_singleton (hb ▸ hy)
    h_y_eq_b.trans h_a_eq_b.symm⟩

omit [Inhabited T] [DecidableEq T] in
lemma room_of_colorful (h : IST.isColorful c σ C) : IST.isRoom σ C := by
  unfold isRoom
  unfold isColorful at h
  constructor
  · exact h.1
  · have h1 : C.card = (σ.image c).card := by rw [h.2]
    have h2 : (σ.image c).card ≤ σ.card := Finset.card_image_le
    have h3 : σ.card ≤ C.card := card_le_of_isDominant h.1
    linarith



def pick_colorful_point (h : IST.isColorful c σ C): σ := Classical.choice (sigma_nonempty_of_room (room_of_colorful h)).to_subtype


-- Easy
/- Lemma 4 -/
omit [Inhabited T] [DecidableEq T] in
lemma NC_of_outsidedoor (h : isOutsideDoor σ C) : isNearlyColorful c σ C  := by
  cases h with
  | intro hd he =>
    unfold isNearlyColorful
    unfold isCell
    constructor
    · exact hd.1
    · rw [he]
      have h_img : Finset.image c Finset.empty = Finset.empty := Finset.image_empty c
      rw [h_img]
      have h_disj : Disjoint C Finset.empty := Finset.disjoint_empty_right C
      have h_sdiff : C \ Finset.empty = C := Finset.sdiff_eq_self_of_disjoint h_disj
      rw [h_sdiff]
      unfold isDoor at hd
      have h1 := hd.2
      rw [he] at h1
      exact h1

/-Lemma 5-/
omit [Inhabited T] in
lemma NC_or_C_of_door (h1 : isTypedNC c i τ D) (h2 : isDoorof τ D σ C) : isTypedNC c i σ C ∨ isColorful c σ C := by
  unfold isTypedNC at h1 ⊢
  unfold isColorful
  have h1_cell := h1.left
  have h1_eq := h1.right

  have h_sigma_cell : isCell σ C := by
    cases h2 with
    | idoor h0 _ _ _ _ _ => exact h0
    | odoor h0 _ _ _ _ _ => exact h0

  have step1_subset : C \ (σ.image c) ⊆ D \ (τ.image c) := by
    intro y hy
    simp only [Finset.mem_sdiff] at hy ⊢
    obtain ⟨y_in_C, y_notin_img_sigma⟩ := hy
    constructor
    · cases h2
      · rename_i h_D_eq; rw [h_D_eq]; exact y_in_C
      · rename_i h_D_eq; rw [h_D_eq]; exact Finset.mem_insert_of_mem y_in_C
    · cases h2 with
      | idoor h0 hdoor x h_x_notin h_sigma_eq h_D_eq =>
        rw [← h_sigma_eq, Finset.image_insert] at y_notin_img_sigma
        simp only [Finset.mem_insert, not_or] at y_notin_img_sigma
        exact y_notin_img_sigma.2
      | odoor h0 hdoor j h_j_notin h_sigma_eq h_D_eq =>
        rw [← h_sigma_eq] at y_notin_img_sigma
        exact y_notin_img_sigma

  have step2_D_card : (D \ (τ.image c)).card = 1 := by
    have D_sdiff_eq_i : D \ (τ.image c) = {i} := by
      rw [h1_eq]
    rw [D_sdiff_eq_i, Finset.card_singleton]

  have step3_C_card_le : (C \ σ.image c).card ≤ 1 := by
    rw [← step2_D_card]
    exact Finset.card_le_card step1_subset

  by_cases h : (C \ σ.image c).card = 0
  · right
    constructor
    · exact h_sigma_cell
    · have h_C_subset_img : C ⊆ σ.image c := by
        rw [Finset.subset_iff]
        intro x hx
        by_contra hxn
        have : x ∈ C \ σ.image c := by simp [hx, hxn]
        have : (C \ σ.image c).Nonempty := ⟨x, this⟩
        have : 0 < (C \ σ.image c).card := Finset.card_pos.2 this
        linarith [h]

      have h_room: isRoom σ C := isRoom_of_Door h2
      have h_card_eq : C.card = σ.card := h_room.2
      have h_img_le_C_card : (σ.image c).card ≤ C.card := by
        calc (σ.image c).card
          ≤ σ.card := Finset.card_image_le
          _ = C.card := h_card_eq.symm
      exact (Finset.eq_of_subset_of_card_le h_C_subset_img h_img_le_C_card).symm

  · left
    constructor
    · exact h_sigma_cell
    · have h_card_one : (C \ σ.image c).card = 1 := by omega

      have h_subset_singleton : C \ σ.image c ⊆ {i} := by
        have D_sdiff_eq_i : D \ (τ.image c) = {i} := by
          rw [h1_eq]
        rw [← D_sdiff_eq_i]
        exact step1_subset

      have C_sdiff_eq_i : C \ σ.image c = {i} :=
        Finset.eq_of_subset_of_card_le h_subset_singleton (by rw [h_card_one, Finset.card_singleton])

      have h_i_notin_img : i ∉ σ.image c := by
        have h_i_in_sdiff : i ∈ C \ σ.image c := by rw [C_sdiff_eq_i]; simp
        exact (Finset.mem_sdiff.mp h_i_in_sdiff).2

      exact C_sdiff_eq_i

omit [Inhabited T] in
lemma isTypedNC_of_isNearlyColorful_of_isDoorof_isTypedNC (h_nc : isNearlyColorful c τ D) (h_door : isDoorof τ D σ C) (h_room_typed : isTypedNC c i σ C) : isTypedNC c i τ D := by
  constructor
  · exact h_nc.1
  · have h_subset : C \ image c σ ⊆ D \ image c τ := by
      intro y hy
      simp only [Finset.mem_sdiff] at hy ⊢
      obtain ⟨y_in_C, y_notin_img_sigma⟩ := hy
      constructor
      · cases h_door with
        | idoor h0 _ _ _ _ h_D_eq => rw [h_D_eq]; exact y_in_C
        | odoor h0 _ _ _ _ h_D_eq => rw [h_D_eq]; exact Finset.mem_insert_of_mem y_in_C
      · cases h_door with
        | idoor h0 _ x _ h_sigma_eq _ =>
          rw [← h_sigma_eq, Finset.image_insert] at y_notin_img_sigma
          simp only [Finset.mem_insert, not_or] at y_notin_img_sigma
          exact y_notin_img_sigma.2
        | odoor h0 _ _ _ h_sigma_eq _ =>
          rw [← h_sigma_eq] at y_notin_img_sigma
          exact y_notin_img_sigma
    have h_i_in_diff : i ∈ D \ image c τ := h_subset (h_room_typed.2 ▸ Finset.mem_singleton_self i)
    have h_card_one : (D \ image c τ).card = 1 := h_nc.2
    exact Finset.eq_of_mem_of_card_one h_i_in_diff h_card_one

/- Lemma 6 -/
omit [Inhabited T] [DecidableEq T] in
lemma card_of_NCcell (h : isNearlyColorful c σ D) : #σ = #(image c σ)  ∨  #σ = #(image c σ) + 1 := by
  unfold isNearlyColorful at h
  rcases h with ⟨h_cell, h_nc_card⟩
  let img := image c σ
  have h_card_le_D : σ.card ≤ D.card := card_le_of_isDominant h_cell
  have h_D_card_eq := (Finset.card_sdiff_add_card_inter D img).symm
  rw [h_nc_card] at h_D_card_eq
  have h_inter_le_img : (D ∩ img).card ≤ img.card := card_le_card (Finset.inter_subset_right)
  have h_D_le : D.card ≤ 1 + img.card := by
    linarith [h_D_card_eq, h_inter_le_img]
  have h_img_le_sigma : img.card ≤ σ.card := card_image_le
  have h_sigma_le_plus_one : σ.card ≤ img.card + 1 := by
    linarith [h_card_le_D, h_D_le]
  have h_or : σ.card ≤ img.card ∨ σ.card = img.card + 1 := by
    apply Nat.le_or_eq_of_le_succ
    exact h_sigma_le_plus_one
  cases h_or with
  | inl h_le =>
    left
    exact le_antisymm h_le h_img_le_sigma
  | inr h_eq =>
    right
    exact h_eq

omit [Inhabited T] [DecidableEq T] in
lemma image_subset_of_NCdoor (h1 : isNearlyColorful c σ C) (h2 : isDoor σ C) : image c σ ⊆ C := by
  unfold isNearlyColorful at h1
  unfold isDoor at h2
  rcases h1 with ⟨h_cell, h_nc_card⟩
  rcases h2 with ⟨_, h_door_card⟩
  let img := image c σ
  have h_img_le_sigma : img.card ≤ σ.card := card_image_le
  have h_sigma_le_C : σ.card ≤ C.card := card_le_of_isDominant h_cell
  have h_inter_card : (C ∩ img).card = σ.card := by
    have h_C_card_eq := (Finset.card_sdiff_add_card_inter C img).symm
    rw [h_nc_card] at h_C_card_eq
    have h_C_eq : C.card = 1 + (C ∩ img).card := by linarith [h_C_card_eq]
    rw [h_door_card] at h_C_eq
    linarith [h_C_eq]
  have h_img_eq_inter : img.card = (C ∩ img).card := by
    have h_le1 : (C ∩ img).card ≤ img.card := card_le_card (Finset.inter_subset_right)
    have h_le2 : img.card ≤ (C ∩ img).card := by
      calc img.card
        ≤ σ.card := h_img_le_sigma
        _ = (C ∩ img).card := h_inter_card.symm
    exact le_antisymm h_le2 h_le1
  have h_inter_eq_img : C ∩ img = img :=
    Finset.eq_of_subset_of_card_le (Finset.inter_subset_right) (by rw [h_img_eq_inter])
  rwa [Finset.inter_eq_right] at h_inter_eq_img

section ImageErase

variable {T I : Type*} [DecidableEq T] [DecidableEq I]

lemma image_erase_eq_erase_image_of_unique
  (σ : Finset T) (c : T → I) {z : T}
  (_ : z ∈ σ)
  (uniq : ∀ ⦃w⦄, w ∈ σ → c w = c z → w = z) :
  (σ.erase z).image c = (σ.image c).erase (c z) := by
  ext i
  constructor
  · intro hi
    rcases Finset.mem_image.mp hi with ⟨w, hw_in_erase, rfl⟩
    rcases Finset.mem_erase.mp hw_in_erase with ⟨hw_ne_z, hw_in_σ⟩
    have h_ne_color : c w ≠ c z := by
      intro h_eq
      have := uniq hw_in_σ h_eq
      exact hw_ne_z this
    exact Finset.mem_erase.mpr ⟨h_ne_color, Finset.mem_image.mpr ⟨w, hw_in_σ, rfl⟩⟩
  · intro hi
    rcases Finset.mem_erase.mp hi with ⟨h_i_ne, hi_img⟩
    rcases Finset.mem_image.mp hi_img with ⟨w, hw_in_σ, rfl⟩
    have hw_ne_z : w ≠ z := by
      intro h_eq
      apply h_i_ne
      simp [h_eq]
    exact Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨hw_ne_z, hw_in_σ⟩, rfl⟩

end ImageErase
variable (c σ C) in
abbrev NCdoors := {(τ,D) | isNearlyColorful c τ D ∧ isDoorof τ D σ C }


omit [DecidableEq T] [Inhabited T] IST in
lemma three_collision_card_bound [DecidableEq T] (σ : Finset T) (c : T → I)
    (a b z : T) (ha_in_σ : a ∈ σ) (hb_in_σ : b ∈ σ) (hz_in_σ : z ∈ σ)
    (hab_ne : a ≠ b) (haz_ne : a ≠ z) (hbz_ne : b ≠ z)
    (hc_eq : c a = c b) (hcz_eq : c b = c z) :
    σ.card ≥ (σ.image c).card + 2 := by
  let σ_rest := σ \ {a, b, z}
  have h_three_subset_sigma : {a, b, z} ⊆ σ := by
    intro w hw; simp at hw; rcases hw with (rfl | rfl | rfl);
    · exact ha_in_σ
    · exact hb_in_σ
    · exact hz_in_σ

  have h_partition : σ = {a, b, z} ∪ σ_rest :=
    (Finset.union_sdiff_of_subset h_three_subset_sigma).symm

  have h_disjoint : Disjoint ({a, b, z} : Finset T) σ_rest :=
    Finset.disjoint_sdiff

  have h_card_partition : σ.card = ({a, b, z} : Finset T).card + σ_rest.card := by
    rw [h_partition, Finset.card_union_of_disjoint h_disjoint]

  have h_triple_card : ({a, b, z} : Finset T).card = 3 := by
    rw [Finset.card_eq_three]
    exact ⟨a, b, z, hab_ne, haz_ne, hbz_ne, rfl⟩

  have h_image_bound : (σ.image c).card ≤ σ_rest.card + 1 := by
    have h_image_union : σ.image c = insert (c a) (σ_rest.image c) := by
      ext i; simp only [Finset.mem_image, Finset.mem_insert]
      constructor
      · rintro ⟨t, ht_in_σ, rfl⟩
        by_cases h_t_abz : t ∈ ({a, b, z} : Finset T)
        · simp at h_t_abz; rcases h_t_abz with (rfl | rfl | rfl)
          · left; rfl
          · left; exact hc_eq.symm
          · left; exact (hc_eq.trans hcz_eq).symm
        · right; use t; simp [σ_rest, ht_in_σ, h_t_abz]
      · rintro (rfl | ⟨t, ht_in_rest, rfl⟩)
        · use a
        · use t; exact ⟨(Finset.mem_sdiff.mp ht_in_rest).1, rfl⟩
    rw [h_image_union]
    linarith [Finset.card_insert_le (c a) (σ_rest.image c), Finset.card_image_le (f := c) (s := σ_rest)]

  calc σ.card
      = 3 + σ_rest.card           := by rw [h_card_partition, h_triple_card]
    _ = σ_rest.card + 3           := by ring
    _ = (σ_rest.card + 1) + 2     := by ring
    _ ≥ (σ.image c).card + 2      := by omega


omit [DecidableEq T] [Inhabited T] IST in
lemma image_erase_eq_of_exists_other [DecidableEq T] (σ : Finset T) (c : T → I)
    (x y : T) (_hx_in_σ : x ∈ σ) (hy_in_σ : y ∈ σ) (hxy_ne : x ≠ y)
    (hcxy_eq : c x = c y) :
    (σ.erase x).image c = σ.image c := by
  ext z
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨w, hw_in_erased, rfl⟩
    exact ⟨w, (Finset.mem_erase.mp hw_in_erased).2, rfl⟩
  · rintro ⟨w, hw_in_σ, rfl⟩
    by_cases hwx : w = x
    · subst w
      exact ⟨y, Finset.mem_erase.mpr ⟨hxy_ne.symm, hy_in_σ⟩, hcxy_eq.symm⟩
    · exact ⟨w, Finset.mem_erase.mpr ⟨hwx, hw_in_σ⟩, rfl⟩

omit [DecidableEq T] [Inhabited T] IST in
lemma image_erase_collision_preserves [DecidableEq T] (σ : Finset T) (c : T → I)
    (x y : T) (hx_in_σ : x ∈ σ) (hy_in_σ : y ∈ σ) (hxy_ne : x ≠ y) (hcxy_eq : c x = c y) :
    (σ.erase x).image c = σ.image c ∧ (σ.erase y).image c = σ.image c := by
  exact ⟨
    image_erase_eq_of_exists_other σ c x y hx_in_σ hy_in_σ hxy_ne hcxy_eq,
    image_erase_eq_of_exists_other σ c y x hy_in_σ hx_in_σ hxy_ne.symm hcxy_eq.symm⟩


omit [DecidableEq T] [Inhabited T] in
lemma isDoorof_erase_of_isRoom [DecidableEq T] (σ : Finset T) (C : Finset I)
    (x : T) (h_room : isRoom σ C) (hx_in_σ : x ∈ σ) :
    isDoorof (σ.erase x) C σ C := by
  apply isDoorof.idoor h_room.1
  · constructor
    · exact Dominant_of_subset σ (σ.erase x) C (Finset.erase_subset x σ) h_room.1
    · rw [h_room.2]
      rw [Finset.card_erase_of_mem hx_in_σ]
      exact (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨x, hx_in_σ⟩)).symm
  · exact Finset.not_mem_erase x σ
  · exact Finset.insert_erase hx_in_σ
  · rfl

omit [DecidableEq T] [Inhabited T] in
lemma image_subset_of_NCroom_of_card_image_add_one [DecidableEq T]
    (h_room : isRoom σ C) (h_nc : isNearlyColorful c σ C)
    (h_card : σ.card = (σ.image c).card + 1) :
    σ.image c ⊆ C := by
  have h_C_card_img : C.card = (σ.image c).card + 1 := by
    rw [h_room.2, h_card]
  have h_C_card_form :
      C.card = (C \ σ.image c).card + (C ∩ σ.image c).card :=
    (Finset.card_sdiff_add_card_inter C (σ.image c)).symm
  rw [h_nc.2] at h_C_card_form
  have h_img_eq_inter_card : (σ.image c).card = (C ∩ σ.image c).card := by
    omega
  have h_inter_eq_img : C ∩ σ.image c = σ.image c :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h_img_eq_inter_card])
  rwa [Finset.inter_eq_right] at h_inter_eq_img

-- Lemma 7
omit [DecidableEq T] [Inhabited T] in
lemma doors_of_NCroom [DecidableEq T] (h_room : isRoom σ C) (h_nc : isNearlyColorful c σ C) :
  ∃ door1 door2, door1 ≠ door2 ∧ NCdoors c σ C = {door1, door2} := by
  have h_cases := card_of_NCcell h_nc
  have h_card_eq : C.card = σ.card := h_room.2
  have h_cell : isCell σ C := h_room.1
  let img := image c σ

  cases h_cases with
  | inl h_eq =>
    have h_inj_on_σ : Set.InjOn c ↑σ := (Finset.card_image_iff).mp h_eq.symm
    have h_img_C_card_1 : (img \ C).card = 1 := by
      have h_card_eq' : C.card = img.card := by linarith [h_card_eq, h_eq]
      have h_C_sdiff := Finset.card_sdiff_add_card_inter C img
      rw [h_nc.2, h_card_eq'] at h_C_sdiff
      have h_img_sdiff := Finset.card_sdiff_add_card_inter img C
      rw [Finset.inter_comm] at h_C_sdiff
      linarith [h_C_sdiff, h_img_sdiff]
    obtain ⟨c_y, h_img_C_eq⟩ := Finset.card_eq_one.mp h_img_C_card_1
    have h_c_y_in_img : c_y ∈ img := by
      have : c_y ∈ img \ C := by rw [h_img_C_eq]; simp
      exact (Finset.mem_sdiff.mp this).1
    have h_c_y_notin_C : c_y ∉ C := by
      have : c_y ∈ img \ C := by rw [h_img_C_eq]; simp
      exact (Finset.mem_sdiff.mp this).2
    obtain ⟨y, h_y_in_σ, h_c_y_eq⟩ := Finset.mem_image.mp h_c_y_in_img
    subst h_c_y_eq
    have h_y_unique : ∀ ⦃z⦄, z ∈ σ → c z = c y → z = y :=
      λ z hz hcz => h_inj_on_σ hz h_y_in_σ hcz
    let door1 := (σ.erase y, C)
    let door2 := (σ, insert (c y) C)
    use door1, door2
    constructor
    · intro h_eq_doors; simp [Prod.ext_iff] at h_eq_doors;
      have this := h_eq_doors.1
      have : y ∉ σ := Finset.erase_eq_self.mp this
      exact this h_y_in_σ
    · ext ⟨τ, D⟩; constructor
      · intro h
        rcases h with ⟨h_nc_door, h_is_door⟩
        cases h_is_door with
        | idoor h0 h_door x hx_notin_τ h_insert_x h_D_eq_C =>
          subst h_D_eq_C
          have h_nc_card := h_nc_door.2
          have h_x_in_σ : x ∈ σ := by rw [←h_insert_x]; exact Finset.mem_insert_self x τ
          have h_τ_eq_erase : τ = σ.erase x := by rw [←Finset.erase_insert hx_notin_τ, h_insert_x]
          have h_x_unique : ∀ ⦃w⦄, w ∈ σ → c w = c x → w = x := by
            intro w hw hcw
            exact h_inj_on_σ hw h_x_in_σ hcw
          have h_img_erase : (τ.image c) = img.erase (c x) := by
            rw [h_τ_eq_erase]
            exact image_erase_eq_erase_image_of_unique σ c h_x_in_σ h_x_unique
          rw [h_img_erase] at h_nc_card
          by_cases h_x_eq_y : x = y
          · subst h_x_eq_y
            simp [h_τ_eq_erase, door1]
          · have h_cx_in_D : c x ∈ D := by
              by_contra h_cx_notin_C
              have h_cx_in_img_diff_D : c x ∈ img \ D := Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c h_x_in_σ, h_cx_notin_C⟩
              rw [h_img_C_eq, Finset.mem_singleton] at h_cx_in_img_diff_D
              have h_c_eq : c x = c y := by rw [h_cx_in_img_diff_D]
              have x_in_sigma : x ∈ σ := by
                have : x ∈ insert x τ := Finset.mem_insert_self x τ
                have : x ∈ σ := by
                  rw [←h_insert_x]
                  exact Finset.mem_insert_self x τ
                exact this
              have := h_y_unique x_in_sigma h_c_eq
              exact h_x_eq_y this
            exfalso
            have h_card_2 : (D \ (img.erase (c x))).card = 2 := by
              have h_cx_not_in_diff : c x ∉ D \ img := by
                intro h
                exact (Finset.mem_sdiff.mp h).2 (Finset.mem_image_of_mem c h_x_in_σ)
              rw [Finset.sdiff_erase h_cx_in_D,
                Finset.card_insert_of_not_mem h_cx_not_in_diff, h_nc.2]
            rw [h_card_2] at h_nc_card; linarith
           | odoor h0 h_door j hj_notin_C h_τ_eq_σ h_D_eq_insert =>
            subst h_τ_eq_σ; subst h_D_eq_insert
            have h_nc_card := h_nc_door.2
            by_cases h_j_eq_cy : j = c y
            · subst h_j_eq_cy; simp; right; rfl
            · exfalso
              have h_j_notin_img : j ∉ img := by
                intro h_j_in_img
                have h_j_in_img_diff_C : j ∈ img \ C := Finset.mem_sdiff.mpr ⟨h_j_in_img, hj_notin_C⟩
                rw [h_img_C_eq, Finset.mem_singleton] at h_j_in_img_diff_C
                exact h_j_eq_cy h_j_in_img_diff_C
              have h_card_2 : ((insert j C) \ img).card = 2 := by
                have h_j_notin_diff : j ∉ C \ img := fun h =>
                  hj_notin_C (Finset.mem_sdiff.mp h).1
                rw [Finset.insert_sdiff_of_not_mem C h_j_notin_img,
                  Finset.card_insert_of_not_mem h_j_notin_diff, h_nc.2]
              rw [h_card_2] at h_nc_card; linarith
      · intro h
        simp at h
        rcases h with (h_eq1 | h_eq2)
        · have ⟨h_τ_eq, h_D_eq⟩ : τ = σ.erase y ∧ D = C := Prod.mk.inj h_eq1
          subst h_τ_eq h_D_eq
          constructor
          · unfold isNearlyColorful
            constructor
            · unfold isCell
              exact Dominant_of_subset _ _ D (Finset.erase_subset y σ) h_cell
            · rw [image_erase_eq_erase_image_of_unique σ c h_y_in_σ h_y_unique]
              have h_eq_diff : D \ (image c σ).erase (c y) = D \ image c σ := by
                ext z
                constructor
                · intro h
                  simp only [Finset.mem_sdiff, Finset.mem_erase] at h ⊢
                  exact ⟨h.1, fun h_in => h.2 ⟨fun h_eq => h_c_y_notin_C (h_eq ▸ h.1), h_in⟩⟩
                · intro h
                  simp only [Finset.mem_sdiff, Finset.mem_erase] at h ⊢
                  exact ⟨h.1, fun ⟨_, h_in⟩ => h.2 h_in⟩
              rw [h_eq_diff, h_nc.2]
          · apply isDoorof.idoor
            · exact h_cell
            · constructor
              · unfold isCell
                exact Dominant_of_subset _ _ D (Finset.erase_subset y σ) h_cell
              · rw [Finset.card_erase_of_mem h_y_in_σ, h_card_eq]
                exact (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨y, h_y_in_σ⟩)).symm
            · exact Finset.not_mem_erase y σ
            · exact Finset.insert_erase h_y_in_σ
            · rfl

        · have ⟨h_τ_eq, h_D_eq⟩ : τ = σ ∧ D = insert (c y) C := Prod.mk.inj h_eq2
          subst h_τ_eq h_D_eq
          constructor
          · unfold isNearlyColorful
            constructor
            · unfold isCell
              unfold isDominant
              intro z
              obtain ⟨i, hi_in_C, hi_dom⟩ := h_cell z
              use i, Finset.mem_insert_of_mem hi_in_C
            · have h_j_in_img : c y ∈ img := Finset.mem_image_of_mem c h_y_in_σ
              have h_sdiff_insert : (insert (c y) C) \ img = C \ img := by
                rw [Finset.insert_sdiff_of_mem _ h_j_in_img]
              rw [h_sdiff_insert, h_nc.2]
          · apply isDoorof.odoor
            · exact h_cell
            · constructor
              · apply Dominant_of_supset τ C (insert (c y) C)
                · exact Finset.subset_insert (c y) C
                · exact h_cell
              · rw [Finset.card_insert_of_not_mem h_c_y_notin_C, h_card_eq]
            · exact h_c_y_notin_C
            · rfl
            · rfl
  | inr h_inj =>
    have h_img_subset_C : image c σ ⊆ C :=
      image_subset_of_NCroom_of_card_image_add_one h_room h_nc h_inj
    unfold isNearlyColorful at h_nc
    obtain ⟨h_cell, h_missing_card⟩ := h_nc
    obtain ⟨x, y, h_x_in_σ, h_y_in_σ, h_cxy_eq, h_xy_ne, h_inj_outside⟩ :=
      injOn_sdiff σ c h_inj

    let τ₁ := σ.erase x
    let τ₂ := σ.erase y
    let door1 := (τ₁, C)
    let door2 := (τ₂, C)

    have h_door1_valid : isDoorof τ₁ C σ C :=
      isDoorof_erase_of_isRoom σ C x h_room h_x_in_σ

    have h_door2_valid : isDoorof τ₂ C σ C :=
      isDoorof_erase_of_isRoom σ C y h_room h_y_in_σ

    have h_imgs_preserved := image_erase_collision_preserves σ c x y h_x_in_σ h_y_in_σ h_xy_ne h_cxy_eq

    have h_door1_nc : isNearlyColorful c τ₁ C := by
      unfold isNearlyColorful
      constructor
      · exact Dominant_of_subset σ τ₁ C (Finset.erase_subset x σ) h_cell
      · rw [h_imgs_preserved.1, h_missing_card]

    have h_door2_nc : isNearlyColorful c τ₂ C := by
      unfold isNearlyColorful
      constructor
      · exact Dominant_of_subset σ τ₂ C (Finset.erase_subset y σ) h_cell
      · rw [h_imgs_preserved.2, h_missing_card]

    have h_doors_distinct : door1 ≠ door2 := by
      simp [door1, door2, τ₁, τ₂]
      intro h_eq
      have h_y_mem : y ∈ σ.erase x := by
        rw [Finset.mem_erase]
        exact ⟨h_xy_ne.symm, h_y_in_σ⟩
      rw [h_eq] at h_y_mem
      have h_y_not_mem : y ∉ σ.erase y := by
        rw [Finset.mem_erase]
        simp
      exact h_y_not_mem h_y_mem

    have h_exactly_two : NCdoors c σ C = {door1, door2} := by
      ext ⟨τ, D⟩
      simp [NCdoors]
      constructor
      · intro ⟨h_nc_τD, h_door_τD⟩
        cases h_door_τD with
        | idoor h_cell_σC h_door_τD z h_z_notin_τ h_insert_eq h_D_eq_C =>
          rw [h_D_eq_C]
          have h_τ_eq : τ = σ.erase z := by
            rw [←Finset.erase_insert h_z_notin_τ, h_insert_eq]
          rw [h_τ_eq]
          have h_z_in_σ : z ∈ σ := by
            rw [←h_insert_eq]
            exact Finset.mem_insert_self z τ
          by_cases h_z_cases : z = x ∨ z = y
          · rcases h_z_cases with h_z_eq_x | h_z_eq_y
            · left; simp [door1, τ₁, h_z_eq_x]
            · right; simp [door2, τ₂, h_z_eq_y]
          · exfalso
            push_neg at h_z_cases
            have h_card_is_one : (C \ (σ.erase z).image c).card = 1 := by rw [←h_D_eq_C, ←h_τ_eq]; exact h_nc_τD.2
            have h_card_is_two : (C \ (σ.erase z).image c).card = 2 := by
              have h_uniq_z : ∀ w ∈ σ, c w = c z → w = z := by
                intro w hw hcw
                have hw_not_pair : w ∉ ({x, y} : Finset T) := by
                  intro hw_pair
                  have hcyz : c y = c z := by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_pair
                    rcases hw_pair with rfl | rfl
                    · exact h_cxy_eq.symm.trans hcw
                    · exact hcw
                  have h_card_ge_img_add_2 :
                      σ.card ≥ (σ.image c).card + 2 :=
                    three_collision_card_bound σ c x y z h_x_in_σ h_y_in_σ h_z_in_σ
                      h_xy_ne h_z_cases.1.symm h_z_cases.2.symm h_cxy_eq hcyz
                  omega
                have hw_sdiff : w ∈ σ \ {x, y} :=
                  Finset.mem_sdiff.mpr ⟨hw, hw_not_pair⟩
                have hz_sdiff : z ∈ σ \ {x, y} :=
                  Finset.mem_sdiff.mpr ⟨h_z_in_σ, by simpa using h_z_cases⟩
                exact h_inj_outside (by simpa using hw_sdiff) (by simpa using hz_sdiff) hcw

              have h_img_erase : (σ.erase z).image c = (σ.image c).erase (c z) :=
                image_erase_eq_erase_image_of_unique σ c h_z_in_σ h_uniq_z

              have h_cz_in_C : c z ∈ C := h_img_subset_C (mem_image_of_mem c h_z_in_σ)
              have h_cz_not_in_diff : c z ∉ C \ image c σ := by simp [mem_image_of_mem c h_z_in_σ]
              rw [h_img_erase, Finset.sdiff_erase h_cz_in_C,
                Finset.card_insert_of_not_mem h_cz_not_in_diff, h_missing_card]

            rw [h_card_is_two] at h_card_is_one
            norm_num at h_card_is_one

        | odoor h_cell_σC h_door_τD j h_j_notin_C h_τ_eq_σ h_D_eq =>
          exfalso
          have h_card_is_one : ((insert j C) \ σ.image c).card = 1 := by
            rw [← h_D_eq, ← h_τ_eq_σ]
            exact h_nc_τD.2
          have h_j_notin_img : j ∉ image c σ := fun h => h_j_notin_C (h_img_subset_C h)
          have h_card_is_two : ((insert j C) \ σ.image c).card = 2 := by
            have h_j_notin_diff : j ∉ C \ σ.image c := fun h =>
              h_j_notin_C (Finset.mem_sdiff.mp h).1
            rw [Finset.insert_sdiff_of_not_mem C h_j_notin_img,
              Finset.card_insert_of_not_mem h_j_notin_diff, h_missing_card]
          rw [h_card_is_two] at h_card_is_one
          norm_num at h_card_is_one
      · intro h_or
        cases h_or with
        | inl h_eq =>
          have : τ = τ₁ ∧ D = C := Prod.mk.inj h_eq
          rw [this.1, this.2]
          exact ⟨h_door1_nc, h_door1_valid⟩
        | inr h_eq =>
          have : τ = τ₂ ∧ D = C := Prod.mk.inj h_eq
          rw [this.1, this.2]
          exact ⟨h_door2_nc, h_door2_valid⟩

    use door1, door2


variable [Fintype T] [Fintype I]

variable (c) in
abbrev colorful := Finset.filter (fun (x : Finset T× Finset I) =>  IST.isColorful c x.1 x.2) univ

variable (c) in
abbrev doubleCountingSet (i : I) :=
  Finset.filter (fun x : (Finset T × Finset I) × (Finset T × Finset I) =>
    isTypedNC c i x.1.1 x.1.2 ∧ isDoorof x.1.1 x.1.2 x.2.1 x.2.2) univ


variable (c) in
lemma exists_filter_isOutsideDoor_eq_singleton (i : I) :
    ∃ x, filter (fun x => isOutsideDoor x.1.1 x.1.2) (doubleCountingSet c i) = {x} := by
  classical

  have h_T_nonempty : Nonempty T := ⟨(default : T)⟩
  have h_T_univ_nonempty : (Finset.univ : Finset T).Nonempty := Finset.univ_nonempty_iff.mpr h_T_nonempty
  let x_max_i : T := @Finset.max' T (IST i) Finset.univ h_T_univ_nonempty
  let σ_u : Finset T := {x_max_i}
  let C_u : Finset I := {i}
  let τ_u : Finset T := Finset.empty
  let D_u : Finset I := {i}
  let x_unique : (Finset T × Finset I) × (Finset T × Finset I) := ((τ_u, D_u), (σ_u, C_u))

  have h_outside_door_τu_Du : isOutsideDoor τ_u D_u := outsidedoor_singleton i
  have h_typed_nc : isTypedNC c i τ_u D_u := by
    constructor
    · exact (NC_of_outsidedoor (c := c) h_outside_door_τu_Du).1
    · simp only [τ_u]
      constructor

  have h_door_relation : isDoorof τ_u D_u σ_u C_u := by
    apply isDoorof.idoor
    · intro y
      use i
      constructor
      · simp only [C_u, Finset.mem_singleton]
      · intro x hx
        simp only [σ_u] at hx
        simp only [Finset.mem_singleton] at hx
        rw [hx]
        exact @Finset.le_max' T (IST i) Finset.univ y (Finset.mem_univ y)
    · exact h_outside_door_τu_Du.1
    · simp only [τ_u]
      exact Finset.not_mem_empty x_max_i
    · simp only [τ_u, σ_u]
      rfl
    · rfl

  use x_unique
  ext x_gen
  simp only [mem_filter, mem_univ, mem_singleton]

  constructor
  · intro h_in_filter
    simp at h_in_filter
    obtain ⟨h_in_db, h_outside⟩ := h_in_filter
    obtain ⟨h_typed, h_door⟩ := h_in_db
    obtain ⟨h_is_door, h_empty⟩ := h_outside
    have h_empty_image : (x_gen.1.1).image c = ∅ := by
      rw [h_empty]
      exact Finset.image_empty c
    have h_x_gen_1_2_eq : x_gen.1.2 = {i} := by
      have h_eq := h_typed.2
      rw [h_empty_image] at h_eq
      simp at h_eq
      exact h_eq
    obtain ⟨_, h_D_singleton⟩ := outsidedoor_is_singleton ⟨h_is_door, h_empty⟩
    obtain ⟨j, h_D_eq⟩ := h_D_singleton

    have h_j_eq_i : j = i := by
      have h_eq_j : x_gen.1.2 = {j} := h_D_eq
      rw [h_x_gen_1_2_eq] at h_eq_j
      have : j ∈ {j} := Finset.mem_singleton_self j
      rw [←h_eq_j] at this
      exact Finset.eq_of_mem_singleton this

    cases h_door with
    | idoor h_cell_σC h_door_τD x h_x_notin h_insert_eq h_D_eq_C =>
      have h_σ_eq : x_gen.2.1 = {x} := by
        rw [←h_insert_eq, h_empty]
        rfl
      have h_x_eq_max : x = x_max_i := by
        have h_dom : ∀ y, y ≤[i] x := by
          intro y
          obtain ⟨j_dom, hj_in, hj_dom⟩ := h_cell_σC y
          rw [←h_D_eq_C, h_x_gen_1_2_eq] at hj_in
          simp at hj_in
          subst hj_in
          apply hj_dom
          rw [h_σ_eq]
          simp
        have h1 : x ≤[i] x_max_i := @Finset.le_max' T (IST i) Finset.univ x (Finset.mem_univ x)
        have h2 : x_max_i ≤[i] x := h_dom x_max_i
        exact @le_antisymm T (IST i).toPartialOrder x x_max_i h1 h2
      apply Prod.ext
      · apply Prod.ext
        · exact h_empty
        · rw [h_x_gen_1_2_eq]
      · apply Prod.ext
        · rw [h_σ_eq, h_x_eq_max]
        · rw [←h_D_eq_C, h_x_gen_1_2_eq]

    | odoor h_cell_σC h_door_τD j h_j_notin h_τ_eq h_D_insert =>
      exfalso
      have h_σ_empty : x_gen.2.1 = ∅ := by
        rw [←h_τ_eq, h_empty]
        rfl
      let h_door_constructed : isDoorof x_gen.1.1 x_gen.1.2 x_gen.2.1 x_gen.2.2 :=
        isDoorof.odoor h_cell_σC ⟨h_is_door.1, h_is_door.2⟩ j h_j_notin h_τ_eq h_D_insert
      have h_room : IST.isRoom x_gen.2.1 x_gen.2.2 := isRoom_of_Door h_door_constructed
      have h_σ_nonempty : x_gen.2.1.Nonempty := sigma_nonempty_of_room h_room
      rw [h_σ_empty] at h_σ_nonempty
      exact Finset.not_nonempty_empty h_σ_nonempty

  · intro h_eq
    rw [h_eq]
    simp only [true_and]
    constructor
    · constructor
      · exact h_typed_nc
      · exact h_door_relation
    · exact h_outside_door_τu_Du

variable (c)

-- Lemma 2
lemma odd_card_filter_isOutsideDoor (i : I) :
    Odd (filter (fun x => isOutsideDoor x.1.1 x.1.2) (doubleCountingSet c i)).card := by
  have h_card_one :
      (filter (fun x => isOutsideDoor x.1.1 x.1.2) (doubleCountingSet c i)).card = 1 := by
    obtain ⟨x, hx⟩ := exists_filter_isOutsideDoor_eq_singleton c i
    simp [hx]
  rw [h_card_one]
  exact odd_one

omit [Inhabited T] in
lemma card_internalDoor_fiber_eq_two (c : T → I) (i : I) (y : Finset T × Finset I)
    (hy_internal : IST.isInternalDoor y.1 y.2) (hy_typed : isTypedNC c i y.1 y.2) :
    let s := filter (fun x => ¬ isOutsideDoor x.1.1 x.1.2) (doubleCountingSet c i)
    let f := fun (x : (Finset T × Finset I) × Finset T × Finset I) => x.1
    (filter (fun a => f a = y) s).card = 2 := by
  obtain ⟨σ₁, σ₂, C₁, C₂, h_ne, h_room₁, h_room₂, h_door₁, h_door₂, h_unique⟩ :=
    internal_door_two_rooms y.1 y.2 hy_internal
  let s := filter (fun x => ¬ isOutsideDoor x.1.1 x.1.2) (doubleCountingSet c i)
  let f := fun (x : (Finset T × Finset I) × Finset T × Finset I) => x.1
  let elem1 : (Finset T × Finset I) × Finset T × Finset I := (y, (σ₁, C₁))
  let elem2 : (Finset T × Finset I) × Finset T × Finset I := (y, (σ₂, C₂))
  have elem1_in_s : elem1 ∈ s := by
    simp only [elem1, s, mem_filter]
    constructor
    · simp only [mem_univ, true_and]
      exact ⟨hy_typed, h_door₁⟩
    · intro h_outside
      exact (Finset.nonempty_iff_ne_empty.mp hy_internal.2) h_outside.2
  have elem2_in_s : elem2 ∈ s := by
    simp only [elem2, s, mem_filter]
    constructor
    · simp only [mem_univ, true_and]
      exact ⟨hy_typed, h_door₂⟩
    · intro h_outside
      exact (Finset.nonempty_iff_ne_empty.mp hy_internal.2) h_outside.2
  have elems_distinct : elem1 ≠ elem2 := by
    intro h_eq
    injection h_eq with _ h_pair_eq
    exact h_ne h_pair_eq
  have fiber_eq : filter (fun a => f a = y) s = {elem1, elem2} := by
    ext x
    constructor
    · intro hx
      rw [mem_filter] at hx
      obtain ⟨hx_s, hx_eq⟩ := hx
      rw [mem_filter] at hx_s
      obtain ⟨hx_db, _⟩ := hx_s
      rw [mem_filter] at hx_db
      obtain ⟨_, hx_typed_x, hx_door_x⟩ := hx_db
      have h_x_form : x = (y, x.2) := Prod.ext_iff.mpr ⟨hx_eq, rfl⟩
      have h_room_x2 : IST.isRoom x.2.1 x.2.2 := isRoom_of_Door hx_door_x
      have hx_door_y : isDoorof y.1 y.2 x.2.1 x.2.2 :=
        hx_eq ▸ hx_door_x
      obtain h_case1 | h_case2 := h_unique x.2.1 x.2.2 h_room_x2 hx_door_y
      · simp only [mem_insert, mem_singleton]
        left
        rw [h_x_form]
        apply Prod.ext
        · rfl
        · apply Prod.ext
          · exact h_case1.1
          · exact h_case1.2
      · simp only [mem_insert, mem_singleton]
        right
        rw [h_x_form]
        apply Prod.ext
        · rfl
        · apply Prod.ext
          · exact h_case2.1
          · exact h_case2.2
    · intro hx
      simp only [mem_insert, mem_singleton] at hx
      cases hx with
      | inl h =>
        rw [h, mem_filter]
        exact ⟨elem1_in_s, by simp [f, elem1]⟩
      | inr h =>
        rw [h, mem_filter]
        exact ⟨elem2_in_s, by simp [f, elem2]⟩
  apply Eq.trans (congrArg Finset.card fiber_eq)
  exact Finset.card_pair elems_distinct

omit [Inhabited T] in
lemma even_card_filter_not_isOutsideDoor (i : I) :
    Even (filter (fun x => ¬ isOutsideDoor x.1.1 x.1.2) (doubleCountingSet c i)).card := by
  let s := filter (fun x => ¬ isOutsideDoor x.1.1 x.1.2) (doubleCountingSet c i)
  let t := filter (fun (x : Finset T × Finset I) => IST.isInternalDoor x.1 x.2 ∧ isTypedNC c i x.1 x.2) univ
  let f := fun (x : (Finset T × Finset I) × Finset T × Finset I) => x.1
  have fs_in_t : ∀ x ∈ s, f x ∈ t := by
    intro x hx
    rw [mem_filter] at hx
    obtain ⟨hx_db, hx_not_outside⟩ := hx
    rw [mem_filter] at hx_db
    obtain ⟨_, hx_typed, hx_door⟩ := hx_db
    rw [mem_filter]
    simp only [mem_univ, true_and]
    constructor
    · unfold isInternalDoor
      constructor
      · cases hx_door with
        | idoor h0 h1 y h_notin h_eq h_D_eq_C => exact h1
        | odoor h0 h1 j h_notin h_eq h_D_eq => exact h1
      · by_contra h_empty
        have h_outside : isOutsideDoor x.1.1 x.1.2 := by
          constructor
          · cases hx_door with
            | idoor h0 h1 y h_notin h_eq h_D_eq_C => exact h1
            | odoor h0 h1 j h_notin h_eq h_D_eq => exact h1
          · exact Finset.not_nonempty_iff_eq_empty.mp h_empty
        exact hx_not_outside h_outside
    · exact hx_typed

  have fiber_size_two : ∀ y ∈ t, (filter (fun a=> f a = y) s).card = 2 := by
    intro y hy
    rw [mem_filter] at hy
    obtain ⟨_, hy_internal, hy_typed⟩ := hy
    exact card_internalDoor_fiber_eq_two c i y hy_internal hy_typed

  have counteq := Finset.card_eq_sum_card_fiberwise fs_in_t
  have sumeq := Finset.sum_const_nat fiber_size_two
  rw [sumeq] at counteq
  rw [counteq]
  simp only [even_two, Even.mul_left]

/- Easy -/
omit [Fintype T] [Fintype I] [Inhabited T] in
variable {c} in
lemma isTypedNC_of_isDoorof_of_not_isColorful (h1 : isTypedNC c i τ D)
    (h2 : isDoorof τ D σ C) :
    ¬ isColorful c σ C → isTypedNC c i σ C := by
  intro h_not_colorful
  obtain h_typed | h_colorful := NC_or_C_of_door h1 h2
  · exact h_typed
  · contradiction

omit [Inhabited T] in
variable {c} in
lemma card_doubleCountingSet_fiber_eq_two (h0 : isRoom σ C) (h1 : isTypedNC c i σ C) :
  (filter (fun (x : (Finset T× Finset I)× Finset T × Finset I) => x.2 = (σ,C)) (doubleCountingSet c i)).card = 2 := by
    obtain ⟨door1, door2, h_ne, h_doors_eq⟩ := doors_of_NCroom h0 (NC_of_TNC h1)
    have h_filter_eq : filter (fun (x : (Finset T× Finset I)× Finset T × Finset I) => x.2 = (σ,C)) (doubleCountingSet c i) =
                       {(door1, (σ,C)), (door2, (σ,C))} := by
      ext x
      constructor
      · intro hx
        rw [mem_filter] at hx
        obtain ⟨h_db, h_eq⟩ := hx
        rw [mem_filter] at h_db
        obtain ⟨_, h_typed, h_door⟩ := h_db
        have h_x_form : x = (x.1, (σ,C)) := by
          rw [Prod.ext_iff]
          exact ⟨rfl, h_eq⟩
        rw [h_x_form]
        simp
        have h_x1_in_doors : x.1 ∈ NCdoors c σ C := by
          simp [NCdoors]
          have h_sigma : x.2.1 = σ := by rw [h_eq]
          have h_C : x.2.2 = C := by rw [h_eq]
          rw [h_sigma, h_C] at h_door
          exact ⟨NC_of_TNC h_typed, h_door⟩
        rw [h_doors_eq] at h_x1_in_doors
        simp at h_x1_in_doors
        exact h_x1_in_doors
      · intro hx
        simp at hx
        cases hx with
        | inl h =>
          rw [h, mem_filter]
          constructor
          · rw [mem_filter]
            have h_door1_in_doors : door1 ∈ NCdoors c σ C := by
              rw [h_doors_eq]
              exact Set.mem_insert door1 {door2}
            simp [NCdoors] at h_door1_in_doors
            exact ⟨by simp, isTypedNC_of_isNearlyColorful_of_isDoorof_isTypedNC h_door1_in_doors.1 h_door1_in_doors.2 h1, h_door1_in_doors.2⟩
          · rfl
        | inr h =>
          rw [h, mem_filter]
          constructor
          · rw [mem_filter]
            have h_door2_in_doors : door2 ∈ NCdoors c σ C := by
              rw [h_doors_eq]
              exact Set.mem_insert_of_mem door1 (Set.mem_singleton door2)
            simp [NCdoors] at h_door2_in_doors
            exact ⟨by simp, isTypedNC_of_isNearlyColorful_of_isDoorof_isTypedNC h_door2_in_doors.1 h_door2_in_doors.2 h1, h_door2_in_doors.2⟩
          · rfl
    rw [h_filter_eq]
    simp [h_ne]

omit [Inhabited T] in
lemma even_card_filter_not_isColorful (i : I) :
    Even (filter (fun x => ¬isColorful c x.2.1 x.2.2) (doubleCountingSet c i)).card := by
  let s := filter (fun x => ¬isColorful c x.2.1 x.2.2) (doubleCountingSet c i)
  let t := filter (fun (x : Finset T × Finset I) => IST.isRoom x.1 x.2 ∧ isTypedNC c i x.1 x.2 ) univ
  let f := fun (x : (Finset T × Finset I)× Finset T × Finset I) => x.2
  have fs_in_t : ∀ x ∈ s, f x ∈ t := by
    intro x hx;
    show x.2 ∈ t
    rw [mem_filter] at hx
    obtain ⟨hx1,hx2⟩ := hx
    rw [mem_filter] at hx1
    rw [mem_filter]
    refine ⟨by simp, isRoom_of_Door hx1.2.2,?_⟩
    apply isTypedNC_of_isDoorof_of_not_isColorful hx1.2.1 hx1.2.2 hx2
  have counteq := Finset.card_eq_sum_card_fiberwise fs_in_t
  have fiber_sizetwo :∀ y ∈ t, #(filter (fun a=> f a = y) s) = 2  :=
    by
      intro y hy
      rw [Finset.mem_filter] at hy
      obtain ⟨_,hy1,hy2⟩ := hy
      unfold s
      rw [filter_filter]
      have f2 := card_doubleCountingSet_fiber_eq_two hy1 hy2
      rw [<-f2]
      congr 1
      apply filter_congr
      intro x hx
      rw [mem_filter] at hx
      obtain ⟨hx1,hx2,hx3⟩ := hx
      unfold f
      constructor
      · simp
      · intro h
        simp_rw [h,and_true]
        exact not_colorful_of_TypedNC hy2
  have sumeq := Finset.sum_const_nat fiber_sizetwo
  rw [sumeq] at counteq
  rw [counteq]
  simp only [even_two, Even.mul_left]

lemma odd_of_odd_add_even_eq_add_even {a b c d : ℕ}
    (h1 : Odd a) (h2 : Even b) (h3 : Even d) (h4 : a + b = c + d) : Odd c := by
  by_contra h0
  replace h0 := Nat.not_odd_iff_even.1 h0
  have oddab := Even.odd_add h2 h1
  rw [h4] at oddab
  have evencd := Even.add h0 h3
  exact Nat.not_odd_iff_even.2 evencd oddab


lemma odd_card_filter_isColorful (i : I) : Odd (Finset.filter (fun (x: (Finset T× Finset I) × Finset T × Finset I) =>  isColorful c x.2.1 x.2.2) (doubleCountingSet c i)).card
:= by
  let s := doubleCountingSet c i
  have cardeq' :=
    (Finset.filter_card_add_filter_neg_card_eq_card (s := s)
      (fun x => isOutsideDoor x.1.1 x.1.2)).symm
  have cardeq :=
    (Finset.filter_card_add_filter_neg_card_eq_card (s := s)
      (fun x => isColorful c x.2.1 x.2.2)).symm
  apply odd_of_odd_add_even_eq_add_even (odd_card_filter_isOutsideDoor c i)
    (even_card_filter_not_isOutsideDoor c i) (even_card_filter_not_isColorful c i)
  rw [<-cardeq',<-cardeq]

variable [Inhabited I]

theorem Scarf : (IST.colorful c).Nonempty := by
  have cardpos := Odd.pos $ odd_card_filter_isColorful c default
  replace nonempty:= Finset.card_pos.1 cardpos
  obtain ⟨x,hx⟩ := nonempty
  replace hx := (Finset.mem_filter.1 hx).2
  use x.2
  simp only [mem_filter, mem_univ, hx, and_self]


end Scarf

end IndexedLOrder


/-!
Juliusz S. (I), independent Schauder Division B, R01.

Pinned EMB Mathlib: v4.19.0. The accepted R51 source is not modified.
This initial increment proves three elementary compact-image facts.
No fixed-point theorem is granted, claimed, or assumed.
-/

open Set

namespace JuliuszS.Schauder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem image_subset_domain (C : Set E) (T : C → C) :
    Set.range (fun x : C => (T x).val) ⊆ C := by
  rintro y ⟨x, rfl⟩
  exact (T x).property

theorem image_nonempty (C : Set E) (hne : C.Nonempty) (T : C → C) :
    (Set.range (fun x : C => (T x).val)).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  refine ⟨(T ⟨x, hx⟩).val, ?_⟩
  exact ⟨⟨x, hx⟩, rfl⟩

theorem compact_image_closed (C : Set E) (T : C → C)
    (hk : IsCompact (Set.range (fun x : C => (T x).val))) :
    IsClosed (Set.range (fun x : C => (T x).val)) :=
  hk.isClosed

end JuliuszS.Schauder

-- R03: resubmission after restoration of historical pair.


-- Rational grid adapted from math-xmum/Brouwer, Gametheory/Brouwer.lean
-- MIT license and copyright notice retained above. Upstream blob: b294d4a85de8a9f5b1e108b412d6e0800da3ed90
namespace MiniJulesA
section
/-- A dependent product of finite, indexed by finite, is a finite. -/
instance Pi.Lex.finite {α : Type*} {β : α → Type*} [DecidableEq α] [Finite α]
    [∀ a, Finite (β a)] : Finite (Πₗ a, β a) :=
        (Equiv.finite_iff toLex).1 Pi.finite

end

noncomputable section
open IndexedLOrder

variable (n l : ℕ+) (i : Fin n)

abbrev TT := {x : Πₗ (_ : Fin n), Fin (l+1) | ∑ i, (x i : ℕ)  = l}

instance TT.finite : Finite (TT n l) := by
  rw [Set.coe_eq_subtype]
  exact Subtype.finite

instance TT.inhabited : Inhabited (TT n l) where
  default :=
    ⟨ fun i => if i = 0 then Fin.last l else 0,  by
      change ∑ i, ((if i = 0 then Fin.last l else 0 : Fin (l + 1)) : ℕ) = l
      rw [Finset.sum_eq_single (0 : Fin n)]
      · simp
      · intro b _ hb; simp [hb]
      · simp [Fin.val_last] ⟩

instance TT.funlike : FunLike (TT n l) (Fin n) (Fin (l+1)) where
  coe := fun a => a.1
  coe_injective' := Subtype.val_injective

variable {n l} in
def TTtostdSimplex (x : TT n l) : stdSimplex ℝ (Fin n) := ⟨fun i => x i / l, by
  rw [stdSimplex]
  constructor
  · intro
    apply div_nonneg <;> simp
  ·
    rw [<-Finset.sum_div, div_eq_one_iff_eq]
    · exact_mod_cast x.2
    · exact Iff.mpr Nat.cast_ne_zero (PNat.ne_zero l)
  ⟩

instance TT.CoestdSimplex : CoeOut (TT n l) (stdSimplex ℝ (Fin n)) where
  coe := TTtostdSimplex


variable {n l} in
abbrev TT.Ilt ( x y : TT n l) :=
  toLex (x i, x)  < toLex (y i, y)

instance TT.strictOrder : IsStrictTotalOrder (TT n l) (TT.Ilt i) where
  trichotomous := by
    intro a b
    rcases lt_trichotomy (toLex (a i, a)) (toLex (b i, b)) with h | h | h
    · exact Or.inl h
    · right
      left
      exact congrArg Prod.snd ((Equiv.injective (toLex : (Fin (l + 1) × TT n l) ≃
        Lex (Fin (l + 1) × TT n l))) h)
    · exact Or.inr (Or.inr h)
  irrefl := by
    intro a
    unfold TT.Ilt
    exact lt_irrefl _
  trans := by
    intro a b c h_ab h_bc
    unfold TT.Ilt at *
    exact lt_trans h_ab h_bc


variable {n l} in
instance TT.ILO : IndexedLOrder (Fin n) (TT n l) where
  IST := fun i => linearOrderOfSTO (TT.Ilt i)

set_option quotPrecheck false
local notation  lhs "<[" i "]" rhs => (IndexedLOrder.IST i).lt lhs rhs
local notation  lhs "≤[" i "]" rhs => (IndexedLOrder.IST i).le lhs rhs

lemma TT.Ilt_def (a b : TT n l) :
  (a <[i] b) ↔ TT.Ilt i a b := by
  rfl

lemma TT.Ilt_keyprop (a b : TT n l) :
  a i < b i → a <[i] b := by
  intro h
  change toLex (a i, a) < toLex (b i, b)
  change Prod.Lex (· < ·) (· < ·) (a i, a) (b i, b)
  exact Prod.Lex.left a b h


lemma size_bound_key (σ : Finset (TT n l)) (C : Finset (Fin n)) (h : TT.ILO.isDominant σ C)
(h2 : σ.Nonempty):
  l < ∑ k ∈ C, (σ.image (fun x => (x k : ℕ))).min' (h2.image _) + C.card := by
  by_contra h_not
  push_neg at h_not
  let m := fun k => (σ.image (fun x => (x k : ℕ))).min' (h2.image _)
  have h_sum_bound : ∑ k ∈ C, m k + C.card ≤ l := h_not
  have h_sum_plus_one : ∑ k ∈ C, (m k + 1) ≤ l := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_one]
    exact h_sum_bound
  have h_exists_point : ∃ M : TT n l, ∀ k ∈ C, m k + 1 ≤ M k := by
    let M' : Fin n → ℕ := fun k => if k ∈ C then m k + 1 else 0
    let S := ∑ k, M' k
    have h_S_le_l : S ≤ l := by
      simp [S, M', h_sum_plus_one]
    let R := l - S
    let M_coords : Fin n → ℕ := fun k => if k = (0 : Fin n) then M' 0 + R else M' k
    have h_M_coords_sum : ∑ k, M_coords k = l := by
      have h1 : S = M' 0 + ∑ k ∈ (Finset.univ : Finset (Fin n)).erase 0, M' k := by
        simp [S]
        rw [← Finset.sum_insert (Finset.not_mem_erase 0 Finset.univ)]
        rw [Finset.insert_erase (Finset.mem_univ 0)]
      have : ∑ k, M_coords k = M_coords 0 + ∑ k ∈ (Finset.univ : Finset (Fin n)).erase 0, M_coords k := by
        rw [← Finset.sum_insert (Finset.not_mem_erase 0 Finset.univ)]
        rw [Finset.insert_erase (Finset.mem_univ 0)]
      rw [this]
      simp only [M_coords, ite_true]
      have sum_eq : ∑ x ∈ Finset.univ.erase 0, (if x = 0 then M' 0 + R else M' x) = ∑ x ∈ Finset.univ.erase 0, M' x := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [if_neg (Finset.ne_of_mem_erase hk)]
      rw [sum_eq, add_comm (M' 0) R, add_assoc, ← h1]
      simp only [R]
      have hM'0_le_S : M' 0 ≤ S := by
        have : M' 0 ≤ ∑ k, M' k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
        exact this
      omega

    have h_M_coords_bound : ∀ k, M_coords k ≤ l := by
      intro k
      by_cases h_is_zero : k = 0
      · simp [h_is_zero, M_coords, R]
        have hM'0_le_S : M' 0 ≤ S := by
          have : M' 0 ≤ ∑ k, M' k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
          exact this
        omega
      · simp [h_is_zero, M_coords]
        by_cases hk_in_C : k ∈ C
        · simp [M', hk_in_C]; exact Nat.le_trans (Finset.single_le_sum (fun k _ => Nat.zero_le (m k + 1)) hk_in_C) h_sum_plus_one
        · simp [M', hk_in_C]
    let M_val : Fin n → Fin (l + 1) := fun k => ⟨M_coords k, Nat.lt_succ_of_le (h_M_coords_bound k)⟩
    have h_M_val_sum : ∑ k, (M_val k : ℕ) = l := by
      simpa [M_val] using h_M_coords_sum
    use ⟨M_val, h_M_val_sum⟩
    intro k hk_in_C
    change m k + 1 ≤ (M_val k : ℕ)
    by_cases h_is_zero : k = 0
    · rw [h_is_zero] at hk_in_C ⊢
      simp [M_val, M_coords, M', hk_in_C]
    · simp [M_val, M_coords, h_is_zero, M', hk_in_C]
  obtain ⟨M, hM⟩ := h_exists_point
  have h_min_less : ∀ k ∈ C, ∃ x_min ∈ σ, ∀ x ∈ σ, x_min ≤[k] x := by
    intro k _
    letI : LinearOrder (TT n l) := IndexedLOrder.IST k
    let x_min := σ.min' h2
    use x_min
    constructor
    · exact Finset.min'_mem σ h2
    · intro x hx
      exact Finset.min'_le σ x hx
  have h_contradiction : ∀ k ∈ C, ∃ x_min ∈ σ, x_min <[k] M := by
    intro k hk_in_C
    letI : LinearOrder (TT n l) := IndexedLOrder.IST k
    let x_min := σ.min' h2
    use x_min
    constructor
    · exact Finset.min'_mem σ h2
    · apply TT.Ilt_keyprop
      have h_min_coord : (x_min k : ℕ) = (σ.image (fun x => (x k : ℕ))).min' (h2.image _) := by
        symm
        apply le_antisymm
        · apply Finset.min'_le
          apply Finset.mem_image_of_mem
          exact Finset.min'_mem σ h2
        · apply Finset.le_min'
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          have h_x_min_le_x : x_min ≤[k] x := Finset.min'_le σ x hx
          by_cases h_case : (x_min k : ℕ) ≤ (x k : ℕ)
          · exact h_case
          · exfalso
            push_neg at h_case
            have h_x_lt_min : x <[k] x_min := by
              apply TT.Ilt_keyprop
              exact h_case
            exact not_lt.mpr h_x_min_le_x h_x_lt_min
      have h_nat_lt : (x_min k : ℕ) < (M k : ℕ) := by
        rw [h_min_coord]
        exact Nat.lt_of_succ_le (hM k hk_in_C)
      exact h_nat_lt
  have h_not_dominant : ¬ TT.ILO.isDominant σ C := by
    intro h_dom
    rcases h_dom M with ⟨k, hk, h_all⟩
    rcases h_contradiction k hk with ⟨x, hx, hlt⟩
    letI : LinearOrder (TT n l) := IndexedLOrder.IST k
    exact not_lt.mpr (h_all x hx) hlt
  exact h_not_dominant h



theorem size_bound_in (σ : Finset (TT n l)) (C : Finset (Fin n)) (h : TT.ILO.isDominant σ C):
    ∀ x ∈ σ, ∀ y ∈ σ, ∀ i : Fin n, abs ((x i : ℤ) - (y i : ℤ)) < 2 * (n + 1)
    := by
  by_cases hσ : σ.Nonempty
  · intro x hx y hy i
    let m k := (σ.image (fun z => (z k : ℕ))).min' (hσ.image _)
    let m' i := if h_i : i ∈ C then m i else 0
    have h_le_l_sub_sum : (l : ℕ) - ∑ k ∈ C, m k < C.card := by
      have h_key : l < ∑ k ∈ C, m k + C.card := size_bound_key n l σ C h hσ
      have h_sum_le_l : ∑ k ∈ C, m k ≤ l := by
        rcases hσ with ⟨x, hx⟩
        have h_m_le : ∀ k ∈ C, m k ≤ (x k : ℕ) := fun k _ =>
          Finset.min'_le (σ.image (fun z => (z k : ℕ))) (x k : ℕ) (Finset.mem_image_of_mem (fun z => (z k : ℕ)) hx)
        calc
          ∑ k ∈ C, m k ≤ ∑ k ∈ C, (x k : ℕ) := Finset.sum_le_sum h_m_le
          _ ≤ ∑ k, (x k : ℕ) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C) (by simp)
          _ = l := x.2
      rw [Nat.sub_lt_iff_lt_add h_sum_le_l, add_comm]
      exact h_key
    have h_bound : ∀ z ∈ σ, (z i : ℕ) - m' i < C.card := by
      intro z hz
      by_cases hi_in_C : i ∈ C
      · simp [m', hi_in_C]
        have h_mi_le_zi : m i ≤ (z i : ℕ) := by
          apply Finset.min'_le
          apply Finset.mem_image_of_mem
          exact hz
        have h_zi_le_sum : (z i : ℕ) ≤ ∑ k ∈ C, (z k : ℕ) :=
          Finset.single_le_sum (fun k _ => Nat.zero_le (z k : ℕ)) hi_in_C
        have h_sum_z_le_l : ∑ k ∈ C, (z k : ℕ) ≤ l := by
          calc ∑ k ∈ C, (z k : ℕ) ≤ ∑ k, (z k : ℕ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C) (by simp)
          _ = l := z.2
        have h_diff_bound : (z i : ℕ) - m i ≤ l - ∑ k ∈ C, m k := by
          calc
          (z i : ℕ) - m i ≤ ∑ k ∈ C, ((z k : ℕ) - m k) :=
            Finset.single_le_sum (fun k _ => Nat.zero_le ((z k : ℕ) - m k)) hi_in_C
          _ = (∑ k ∈ C, (z k : ℕ)) - (∑ k ∈ C, m k) := by
            rw [Finset.sum_tsub_distrib]
            intro k hk
            apply Finset.min'_le
            apply Finset.mem_image_of_mem
            exact hz
          _ ≤ l - ∑ k ∈ C, m k := by
            apply Nat.sub_le_sub_right
            calc
              ∑ k ∈ C, (z k : ℕ) ≤ ∑ k, (z k : ℕ) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C) (by simp)
              _ = l := z.2
        exact lt_of_le_of_lt h_diff_bound h_le_l_sub_sum

      · simp [m', hi_in_C]
        have h_sum_le : (z i : ℕ) + ∑ k ∈ C, (z k : ℕ) ≤ l := by
          calc
            (z i : ℕ) + ∑ k ∈ C, (z k : ℕ) = ∑ k ∈ insert i C, (z k : ℕ) := by
              rw [Finset.sum_insert hi_in_C]
            _ ≤ ∑ k, (z k : ℕ) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by simp)
            _ = l := z.2
        have h_le_sub : (z i : ℕ) ≤ l - ∑ k ∈ C, (z k : ℕ) := Nat.le_sub_of_add_le h_sum_le
        have h_m_le_z : ∑ k ∈ C, m k ≤ ∑ k ∈ C, (z k : ℕ) := by
          apply Finset.sum_le_sum
          intro k hk
          apply Finset.min'_le
          apply Finset.mem_image_of_mem
          exact hz
        have h_sub_le_sub : l - ∑ k ∈ C, (z k : ℕ) ≤ l - ∑ k ∈ C, m k :=
          Nat.sub_le_sub_left h_m_le_z l
        exact lt_of_le_of_lt (h_le_sub.trans h_sub_le_sub) h_le_l_sub_sum
    have h_nonneg : ∀ z ∈ σ, 0 ≤ (z i : ℤ) - (m' i : ℤ) := by
      intro z hz
      by_cases hi_in_C : i ∈ C
      · simp [m', hi_in_C]
        have h_min_le : m i ≤ ↑(z i) := by
          apply Finset.min'_le
          apply Finset.mem_image_of_mem
          exact hz
        exact_mod_cast h_min_le
      · simp [m', hi_in_C]

    have h_abs_lt_2_card : abs ((x i : ℤ) - (y i : ℤ)) < 2 * (C.card : ℤ) := by
      have h_bound_int : ∀ z ∈ σ, (z i : ℤ) - (m' i : ℤ) < C.card := by
        intro z hz
        have := h_bound z hz
        simp only [m'] at this ⊢
        split_ifs at this ⊢ with h_case
        · have : (z i : ℕ) - m i < C.card := this
          simp
          have h_le : m i ≤ (z i : ℕ) := by
            apply Finset.min'_le
            apply Finset.mem_image_of_mem
            exact hz
          omega
        · simp only [Int.ofNat_zero, sub_zero]
          exact Int.ofNat_lt.mpr this
      calc
        abs ((x i : ℤ) - (y i : ℤ)) = abs (((x i : ℤ) - (m' i : ℤ)) - ((y i : ℤ) - (m' i : ℤ))) := by rw [sub_sub_sub_cancel_right]
        _ ≤ abs ((x i : ℤ) - (m' i : ℤ)) + abs ((y i : ℤ) - (m' i : ℤ)) := abs_sub _ _
        _ = ((x i : ℤ) - (m' i : ℤ)) + ((y i : ℤ) - (m' i : ℤ)) := by
          rw [abs_of_nonneg (h_nonneg x hx), abs_of_nonneg (h_nonneg y hy)]
        _ < (C.card : ℤ) + (C.card : ℤ) := by
          apply add_lt_add (h_bound_int x hx) (h_bound_int y hy)
        _ = 2 * (C.card : ℤ) := by rw [two_mul]
    have h_card_le_n : C.card ≤ n :=
      calc
        C.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ C)
        _ = n := by simp
    apply lt_trans h_abs_lt_2_card
    have : (2 * (C.card : ℤ)) < 2 * (n + 1 : ℤ) := by
      linarith [Int.ofNat_le.mpr h_card_le_n]
    exact this
  · intro x hx y hy i
    exfalso
    exact hσ ⟨x, hx⟩

theorem size_bound_out (σ : Finset (TT n l)) (C : Finset (Fin n)) (h : TT.ILO.isDominant σ C):
    ∀ x ∈ σ, ∀ i ∉ C, (x i : ℤ) < n + 1
    := by
  by_cases hσ : σ.Nonempty
  · intro x hx i hi_not_C
    let m k := (σ.image (fun z => (z k : ℕ))).min' (hσ.image _)
    have h_le_l_sub_sum : l - ∑ k ∈ C, m k < C.card := by
      have h_sum_le_l : ∑ k ∈ C, m k ≤ l := by
        rcases hσ with ⟨x, hx⟩
        have h_m_le : ∀ k ∈ C, m k ≤ (x k : ℕ) := fun k _ =>
          Finset.min'_le (σ.image (fun z => (z k : ℕ))) (x k : ℕ) (Finset.mem_image_of_mem (fun z => (z k : ℕ)) hx)
        calc
          ∑ k ∈ C, m k ≤ ∑ k ∈ C, (x k : ℕ) := Finset.sum_le_sum h_m_le
          _ ≤ ∑ k, (x k : ℕ) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C) (by simp)
          _ = l := x.2
      rw [Nat.sub_lt_iff_lt_add h_sum_le_l, add_comm]
      exact size_bound_key n l σ C h hσ
    have h_bound : (x i : ℕ) < C.card := by
      have h_sum_le : (x i : ℕ) + ∑ k ∈ C, (x k : ℕ) ≤ l := by
        calc
          (x i : ℕ) + ∑ k ∈ C, (x k : ℕ) = ∑ k ∈ insert i C, (x k : ℕ) := by
            rw [Finset.sum_insert hi_not_C]
          _ ≤ ∑ k, (x k : ℕ) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by simp)
          _ = l := x.2
      have h_le_sub : (x i : ℕ) ≤ l - ∑ k ∈ C, (x k : ℕ) := Nat.le_sub_of_add_le h_sum_le
      have h_m_le_x : ∑ k ∈ C, m k ≤ ∑ k ∈ C, (x k : ℕ) := by
        apply Finset.sum_le_sum
        intro k _
        apply Finset.min'_le
        apply Finset.mem_image_of_mem
        exact hx
      have h_sub_le_sub : l - ∑ k ∈ C, (x k : ℕ) ≤ l - ∑ k ∈ C, m k :=
        Nat.sub_le_sub_left h_m_le_x l
      exact lt_of_le_of_lt (h_le_sub.trans h_sub_le_sub) h_le_l_sub_sum
    have h_card_le_n : C.card ≤ n := by
      calc
        C.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ C)
        _ = n := by simp [Fintype.card_fin]
    have h_lt_n : (x i : ℤ) < ↑n := by
      apply lt_of_lt_of_le
      · exact Int.ofNat_lt.mpr h_bound
      · exact Int.ofNat_le.mpr h_card_le_n
    linarith
  · intro x hx
    exfalso
    exact hσ ⟨x, hx⟩


section Brouwer

--instance stdSimplex.cpt : CompactSpace ↑(stdSimplex ℝ (Fin n)) := inferInstance

variable (f : stdSimplex ℝ (Fin n) → stdSimplex ℝ (Fin n))

variable {n l}

instance simplex_upidx (x y : stdSimplex ℝ (Fin n)) : Nonempty { i | x.1 i ≤ y.1 i} := by
  by_contra h
  have sum_x_eq_1 := x.2.2
  have sum_y_eq_1 := y.2.2
  have sum_lt : Finset.sum Finset.univ y.1 < Finset.sum Finset.univ x.1 := by
    apply Finset.sum_lt_sum
    · intro i _
      have : ¬ (x.1 i ≤ y.1 i) := by
        intro hle
        exact h ⟨i, hle⟩
      exact le_of_lt (lt_of_not_ge this)
    · refine ⟨(0 : Fin n), Finset.mem_univ _, ?_⟩
      exact lt_of_not_ge (fun hle => h ⟨0, hle⟩)
  rw [sum_y_eq_1, sum_x_eq_1] at sum_lt
  exact (lt_irrefl 1 sum_lt).elim


noncomputable def simplex_pick (x  y : stdSimplex ℝ (Fin n)) := Classical.choice $ simplex_upidx x y



def Fcolor (x : TT n l) : Fin n := simplex_pick (TTtostdSimplex x) (f (TTtostdSimplex x))

def room_seq (l' : ℕ) :=
  let l : PNat := ⟨l'+1,Nat.zero_lt_succ _⟩
  Classical.choice (TT.ILO.Scarf (@Fcolor n l f)).to_subtype

def room_point_seq (l' : ℕ) :=
  let l : PNat := ⟨l' + 1, Nat.zero_lt_succ _⟩
  letI : Inhabited (TT n l) := TT.inhabited n l
  letI : IndexedLOrder (Fin n) (TT n l) := TT.ILO
  (pick_colorful_point (Finset.mem_filter.1 (room_seq f l').2).2).1

def room_point_std_seq (l' : ℕ) : stdSimplex ℝ (Fin n) :=
  TTtostdSimplex (room_point_seq f l')

lemma room_point_seq_mem (l' : ℕ) :
    room_point_seq f l' ∈ (room_seq f l').1.1 := by
  let l : PNat := ⟨l' + 1, Nat.zero_lt_succ _⟩
  letI : Inhabited (TT n l) := TT.inhabited n l
  letI : IndexedLOrder (Fin n) (TT n l) := TT.ILO
  exact (pick_colorful_point (Finset.mem_filter.1 (room_seq f l').2).2).2




lemma Fcolor_le (x : TT n l) :
    (TTtostdSimplex x).1 (Fcolor f x) ≤ (f (TTtostdSimplex x)).1 (Fcolor f x) :=
  (Classical.choice (simplex_upidx (TTtostdSimplex x) (f (TTtostdSimplex x)))).2

section finiteness

-- Define subsequence function
def mk_subseq (f : ℕ → ℕ) (h : ∀ n, n < f n) : ℕ → ℕ
  | 0 => f 0
  | n+1 => f (mk_subseq f h n)

theorem exists_subseq_constant_of_finite_image {s : Finset α} (e : ℕ → α) (he : ∀ n, e n ∈ s ) :
  ∃ a ∈ s, ∃ g : ℕ ↪o ℕ,  (∀ n, e (g n) = a) := by

  have range_subset : Set.range e ⊆ (s : Set α) := Set.range_subset_iff.mpr he
  have range_finite : (Set.range e).Finite := (Finset.finite_toSet s).subset range_subset
  let imgs : Finset α := Finset.filter (fun a => ¬(Set.Finite (e ⁻¹' {a}))) s
  have imgs_nonempty : imgs.Nonempty := by
    by_contra h
    simp only [Finset.not_nonempty_iff_eq_empty] at h
    have preimages_all_finite : ∀ a ∈ s, Set.Finite (e ⁻¹' {a}) := by
      intro a ha
      by_contra hnf
      have a_in_imgs : a ∈ imgs := by
        simp [imgs, ha]
        exact hnf
      have : imgs ≠ ∅ := Finset.ne_empty_of_mem a_in_imgs
      contradiction
    have nat_finite : Set.Finite (Set.univ : Set ℕ) := by
      have univ_eq : Set.univ = e ⁻¹' (s : Set α) := by ext n; simp [he]
      rw [univ_eq]
      have : e ⁻¹' (s : Set α) = ⋃ a ∈ s, e ⁻¹' {a} := by
        ext n; simp [ Set.mem_preimage]
      rw [this]
      exact Set.Finite.biUnion s.finite_toSet preimages_all_finite
    exact Set.infinite_univ nat_finite

  obtain ⟨a, a_in_imgs⟩ := imgs_nonempty
  have a_in_s : a ∈ s := (Finset.mem_filter.1 a_in_imgs).1
  have a_infinite_preimage : ¬Set.Finite (e ⁻¹' {a}) := (Finset.mem_filter.1 a_in_imgs).2

  use a, a_in_s
  let preimage := e ⁻¹' {a}
  have preimage_infinite : Set.Infinite preimage := a_infinite_preimage

  have h_nonempty : preimage.Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    rw [h_empty] at preimage_infinite
    exact Set.finite_empty.not_infinite preimage_infinite
  obtain ⟨m₀, hm₀⟩ := h_nonempty
  have h_exists_larger : ∀ k : ℕ, ∃ m ∈ preimage, k < m := by
    intro k
    by_contra h_not
    push_neg at h_not
    have : preimage ⊆ {n | n ≤ k} := fun n hn => h_not n hn
    have h_finite : Set.Finite preimage := (Set.finite_le_nat k).subset this
    exact preimage_infinite h_finite
  choose f hf using h_exists_larger
  have f_lt : ∀ n : ℕ, n < f n := fun n => (hf n).2
  have f_in : ∀ n : ℕ, f n ∈ preimage := fun n => (hf n).1
  let g := mk_subseq f f_lt
  have hg_in : ∀ n, g n ∈ preimage := by
    intro n
    induction' n with n ih
    · simp [g, mk_subseq]; exact f_in 0
    · simp [g, mk_subseq]; exact f_in (g n)
  have hg_strict : StrictMono g := by
    intro m n hmn
    induction' hmn with n hmn ih
    · simp [g, mk_subseq]
      exact f_lt (g m)
    · simp [g, mk_subseq]
      exact lt_trans ih (f_lt (g n))
  use OrderEmbedding.ofStrictMono g hg_strict
  intro n
  exact hg_in n

end finiteness

lemma constant_index_set_nonempty : Nonempty {(a, g) :(Finset (Fin n)) × (ℕ ↪o ℕ) | ∀ l', (room_seq f (g l')).1.2 = a } := by
  obtain ⟨a, ha,g,hg⟩ := exists_subseq_constant_of_finite_image (s := Finset.univ)
    (fun x => (room_seq f x).1.2) (by simp)
  use ⟨a,g⟩; simp [hg]


/- room_seq ∘ gpkg.1.2 has constant value equal to gpkg.1.1-/
def gpkg :=  Classical.choice $ constant_index_set_nonempty f

abbrev g1 := gpkg f |>.1.2


open Topology
open Filter

/- room_seq ∘ g1 ∘ hpkg.1.2 converge to a point in finiteSimplex-/

lemma dominant_coords_tend_to_zero (f : stdSimplex ℝ (Fin n) → stdSimplex ℝ (Fin n)) (C : Finset (Fin n)) (g : ℕ ↪o ℕ) (h_const : ∀ l', (room_seq f (g l')).1.2 = C) :
  ∀ i ∉ C, Filter.Tendsto (fun l' => (room_point_std_seq f (g l')).1 i) Filter.atTop (𝓝 0) := by
  intro i hiC
  have h_tendsto_bound : Filter.Tendsto (fun l' => ((n : ℝ) + 1) / ((g l' : ℝ) + 1)) Filter.atTop (𝓝 0) := by
    have h_denom_tendsto : Filter.Tendsto (fun l' => (g l' : ℝ) + 1) Filter.atTop Filter.atTop := by
      have g_tendsto : Filter.Tendsto (fun l' => g l') Filter.atTop Filter.atTop := by
        apply Filter.tendsto_atTop_atTop.mpr
        intro b
        use b
        intro l' hl'
        exact le_trans hl' (StrictMono.id_le g.strictMono l')
      have cast_tendsto : Filter.Tendsto (fun l' => (g l' : ℝ)) Filter.atTop Filter.atTop :=
        Filter.Tendsto.comp tendsto_natCast_atTop_atTop g_tendsto
      exact Tendsto.atTop_add cast_tendsto (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
    have : Tendsto (fun l' => ((n : ℝ) + 1) / ((g l' : ℝ) + 1)) atTop (𝓝 0) :=
      Tendsto.div_atTop tendsto_const_nhds h_denom_tendsto
    exact this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)) h_tendsto_bound
  · intro l'
    exact (room_point_std_seq f (g l')).2.1 i
  · intro l'
    let l_pnat : PNat := ⟨g l' + 1, Nat.succ_pos _⟩
    let rs := room_seq f (g l')
    let σ := rs.1.1
    let C_l := rs.1.2
    have h_C_l : C_l = C := h_const l'
    have hiC_l : i ∉ C_l := h_C_l ▸ hiC
    let x := room_point_seq f (g l')
    let colorful_proof := (Finset.mem_filter.mp rs.2).2
    have hx_mem : x ∈ σ := room_point_seq_mem f (g l')
    have h_dom : TT.ILO.isDominant σ C_l := colorful_proof.1
    have h_bound := size_bound_out n l_pnat σ C_l h_dom x hx_mem i hiC_l
    simp only [room_point_std_seq, TTtostdSimplex, Subtype.coe_mk]
    have h_eq : (↑l_pnat : ℝ) = ↑(g l') + 1 := by simp [l_pnat, PNat.mk_coe]
    rw [h_eq]
    rw [div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < ↑(g l') + 1)]
    have h_bound_real : ((x.1 i : ℕ) : ℝ) < (↑n + 1 : ℝ) := by
      exact_mod_cast Nat.lt_succ_of_le (Int.ofNat_le.mp (Int.le_of_lt_add_one h_bound))
    exact le_of_lt h_bound_real

private theorem simplex_compact : IsCompact (stdSimplex ℝ (Fin n)) := by
  have hc : IsClosed (stdSimplex ℝ (Fin n)) := by
    change IsClosed {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}
    have he : {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} =
        (⋂ i : Fin n, {x : Fin n → ℝ | 0 ≤ x i}) ∩ {x : Fin n → ℝ | ∑ i, x i = 1} := by
      ext x
      simp
    rw [he]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const)
  apply (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := (1 : Fin n → ℝ))).of_isClosed_subset hc
  intro x hx
  constructor
  · exact hx.1
  · intro i
    have h := Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
    rw [hx.2] at h
    exact h

theorem hpkg_aux:
  Nonempty {(z , h) : (stdSimplex ℝ  (Fin n)) × (ℕ → ℕ) | StrictMono h ∧ Filter.Tendsto
    (room_point_std_seq f ∘ g1 f ∘ h)
    Filter.atTop (𝓝 z) } := by
  letI : CompactSpace (stdSimplex ℝ (Fin n)) := isCompact_iff_compactSpace.mp (simplex_compact (n := n))
  let u := room_point_std_seq f ∘ g1 f
  have h_compact : IsCompact (Set.univ : Set (stdSimplex ℝ (Fin n))) := isCompact_univ
  have h_in_univ : ∀ n, u n ∈ Set.univ := fun _ => Set.mem_univ _
  obtain ⟨z, hz, φ, φ_mono, h_tendsto⟩ := h_compact.tendsto_subseq h_in_univ
  use ⟨z, φ⟩
  exact ⟨φ_mono, h_tendsto⟩

def hpkg := Classical.choice  (hpkg_aux f)

/-
Use
-- StrictMono.id_le : ∀ {φ : ℕ → ℕ}, StrictMono φ → ∀ (n : ℕ), n ≤ φ n
-- OrderEmbedding.strictMono: (f : α ↪o β), StrictMono ⇑f
-/

theorem tendsto_diam_to_zero (f : stdSimplex ℝ (Fin n) → stdSimplex ℝ (Fin n)) :
  Tendsto
    (fun k =>
      Metric.diam
        ((((room_seq f (g1 f ((hpkg f).1.2 k))).1.1.image (fun x => TTtostdSimplex x)) :
          Set (stdSimplex ℝ (Fin n)))))
    atTop (𝓝 0) := by
  let l k := g1 f ((hpkg f).1.2 k)
  let σ k := (room_seq f (l k)).1.1
  let projected_σ k := (σ k).image (fun x => TTtostdSimplex x)
  have h_diam_bounded : ∃ (C : ℝ), ∀ k, Metric.diam ((projected_σ k : Set (stdSimplex ℝ (Fin n)))) ≤ C / (l k + 1) := by
    use 2 * Real.sqrt (n : ℝ) * ((n : ℝ) + 1)
    intro k
    let l_pnat : PNat := ⟨l k + 1, Nat.succ_pos _⟩
    let rs := room_seq f (l k)
    let C_k := rs.1.2
    have h_dom : TT.ILO.isDominant (σ k) C_k := (Finset.mem_filter.mp rs.2).2.1
    have h_coord_bound : ∀ x ∈ (σ k), ∀ y ∈ (σ k), ∀ i : Fin n,
        abs (((TTtostdSimplex x).1 i : ℝ) - ((TTtostdSimplex y).1 i : ℝ)) < 2 * ((n : ℝ) + 1) / (l k + 1) := by
      intro x hx y hy i
      have h_bound_int := size_bound_in n l_pnat (σ k) C_k h_dom x hx y hy i
      simp only [TTtostdSimplex]
      rw [← sub_div]
      rw [abs_div]
      have h_pos : (0 : ℝ) < l_pnat := by positivity
      rw [abs_of_pos h_pos]
      have h_eq : (l_pnat : ℝ) = l k + 1 := by simp [l_pnat, PNat.mk_coe]
      rw [h_eq]
      rw [div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < l k + 1)]
      exact_mod_cast h_bound_int
    have h_dist_bound : ∀ x ∈ (σ k), ∀ y ∈ (σ k),
        dist (TTtostdSimplex x) (TTtostdSimplex y) ≤ 2 * Real.sqrt (n : ℝ) * ((n : ℝ) + 1) / (l k + 1) := by
      intro x hx y hy
      have h_coord_diff_le : ∀ i, |(TTtostdSimplex x).1 i - (TTtostdSimplex y).1 i| ≤ 2 * (↑n + 1) / (↑(l k) + 1) :=
        fun i => le_of_lt (h_coord_bound x hx y hy i)
      calc dist (TTtostdSimplex x) (TTtostdSimplex y)
        = ‖(TTtostdSimplex x).1 - (TTtostdSimplex y).1‖ := rfl
      _ ≤ 2 * (↑n + 1) / (l k + 1) := by
          rw [pi_norm_le_iff_of_nonneg (by positivity)]
          exact h_coord_diff_le
      _ ≤ 2 * Real.sqrt (n : ℝ) * ((n : ℝ) + 1) / (l k + 1) := by
          rw [div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < l k + 1)]
          have hsqrt : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
            apply Real.one_le_sqrt.mpr
            norm_cast
            exact Nat.succ_le_of_lt n.2
          calc
            2 * ((n : ℝ) + 1) = 1 * (2 * ((n : ℝ) + 1)) := by ring
            _ ≤ Real.sqrt (n : ℝ) * (2 * ((n : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right hsqrt (by positivity)
            _ = 2 * Real.sqrt (n : ℝ) * ((n : ℝ) + 1) := by ring
    apply Metric.diam_le_of_forall_dist_le (by positivity)
    intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
    rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
    exact h_dist_bound x' hx' y' hy'
  rcases h_diam_bounded with ⟨C, hC_bound⟩
  have h_l_tends_to_inf : Tendsto (fun k => (l k : ℝ) + 1) atTop atTop := by
    have h_l_mono : StrictMono l := (g1 f).strictMono.comp (hpkg f).2.1
    have h_l_tends_nat : Tendsto l atTop atTop := h_l_mono.tendsto_atTop
    have h_l_tends_real : Tendsto (fun k => (l k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp h_l_tends_nat
    exact Tendsto.atTop_add h_l_tends_real tendsto_const_nhds
  have h_C_div_l_tends_to_zero : Tendsto (fun k => C / (l k + 1)) atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop h_l_tends_to_inf
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds : Tendsto (fun _ => (0:ℝ)) atTop (𝓝 0)) h_C_div_l_tends_to_zero (fun _ => Metric.diam_nonneg) hC_bound


theorem f_coords_ge_z_coords (f : stdSimplex ℝ (Fin n) → stdSimplex ℝ (Fin n)) (hf : Continuous f) :
  ∀ i ∈ (gpkg f).1.1, (f (hpkg f).1.1).1 i ≥ ((hpkg f).1.1).1 i := by
      let z := (hpkg f).1.1
      let C := (gpkg f).1.1
      let φ := (hpkg f).1.2
      have convergence_to_z : Filter.Tendsto (room_point_std_seq f ∘ g1 f ∘ φ) Filter.atTop (𝓝 z) := by
        exact (hpkg f).2.2
      have constant_color_set : ∀ l', (room_seq f (g1 f l')).1.2 = C := by
        exact (gpkg f).2
      intro idx h_idx_C
      have h_exists_point : ∀ l', ∃ y,
        y ∈ (room_seq f (g1 f l')).1.1 ∧
        (let l_pnat : PNat := ⟨(g1 f) l' + 1, by simp⟩; @Fcolor n l_pnat f y) = idx := by
        intro l'
        let l_pnat : PNat := ⟨(g1 f) l' + 1, by simp⟩
        let rs := room_seq f (g1 f l')
        let σ := rs.1.1
        let C_l := rs.1.2
        have h_C_l : C_l = C := constant_color_set l'
        let colorful_proof := (Finset.mem_filter.mp rs.2).2
        have h_image_eq : σ.image (@Fcolor n l_pnat f) = C_l := colorful_proof.2
        have h_idx_in_C_l : idx ∈ C_l := h_C_l ▸ h_idx_C
        have h_idx_in_image : idx ∈ σ.image (@Fcolor n l_pnat f) := by
          rw [h_image_eq]; exact h_idx_in_C_l
        rw [Finset.mem_image] at h_idx_in_image
        obtain ⟨y, hy_in_σ, hy_color⟩ := h_idx_in_image
        use y

      let y_seq := fun l' => TTtostdSimplex (h_exists_point l').choose
      have y_seq_spec : ∀ l',
        (h_exists_point l').choose ∈ (room_seq f (g1 f l')).1.1 ∧
        (let l_pnat : PNat := ⟨(g1 f) l' + 1, by simp⟩; @Fcolor n l_pnat f (h_exists_point l').choose) = idx := by
        intro l'
        exact (h_exists_point l').choose_spec

      have h_ineq : ∀ l', (f (y_seq l')).1 idx ≥ (y_seq l').1 idx := by
        intro l'
        let chosen_point := (h_exists_point l').choose
        let chosen_std_point := TTtostdSimplex chosen_point
        change chosen_std_point.1 idx ≤ (f chosen_std_point).1 idx
        have h_spec := y_seq_spec l'
        have h_color : (let l_pnat : PNat := ⟨(g1 f) l' + 1, by simp⟩; @Fcolor n l_pnat f chosen_point) = idx := h_spec.2
        let l_pnat : PNat := ⟨(g1 f) l' + 1, by simp⟩
        have h := Fcolor_le f chosen_point
        rw [h_color] at h
        exact h

      have y_seq_φ_converges_to_z : Filter.Tendsto (y_seq ∘ φ) Filter.atTop (𝓝 z) := by
        have h_dist_tends_to_zero : Filter.Tendsto (fun k => dist (y_seq (φ k)) (room_point_std_seq f (g1 f (φ k)))) Filter.atTop (𝓝 0) := by
          have h_bound : ∀ k, dist (y_seq (φ k)) (room_point_std_seq f (g1 f (φ k))) ≤
                Metric.diam ((((room_seq f (g1 f (φ k))).1.1.image (fun x => TTtostdSimplex x)) : Set (stdSimplex ℝ (Fin n)))) := by
            intro k
            apply Metric.dist_le_diam_of_mem
            · exact Set.Finite.isBounded (Finset.finite_toSet _)
            · exact Finset.mem_image_of_mem TTtostdSimplex (y_seq_spec (φ k)).1
            · exact Finset.mem_image_of_mem TTtostdSimplex (room_point_seq_mem f (g1 f (φ k)))
          have h_diam_tendsto : Tendsto (fun k => Metric.diam ((((room_seq f (g1 f (φ k))).1.1.image TTtostdSimplex) : Set (stdSimplex ℝ (Fin n))))) atTop (𝓝 0) := by
            exact tendsto_diam_to_zero f
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_diam_tendsto
            (Eventually.of_forall (fun _ => dist_nonneg)) (Eventually.of_forall h_bound)
        rw [Metric.tendsto_nhds]
        intro ε hε
        have h1 := (Metric.tendsto_nhds.1 convergence_to_z) (ε / 2) (half_pos hε)
        have h2 := (Metric.tendsto_nhds.1 h_dist_tends_to_zero) (ε / 2) (half_pos hε)
        apply (h1.and h2).mono
        intro k ⟨hk1, hk2⟩
        calc dist (y_seq (φ k)) z
          ≤ dist (y_seq (φ k)) (room_point_std_seq f (g1 f (φ k)))
            + dist (room_point_std_seq f (g1 f (φ k))) z := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (by simp at hk2; exact hk2) hk1
        _ = ε := add_halves ε

      have f_y_seq_φ_converges_to_f_z : Filter.Tendsto (f ∘ y_seq ∘ φ) Filter.atTop (𝓝 (f z)) := by
        exact hf.continuousAt.tendsto.comp y_seq_φ_converges_to_z
      have f_y_seq_φ_coord_converges : Filter.Tendsto (fun l' => (f (y_seq (φ l'))).1 idx) Filter.atTop (𝓝 ((f z).1 idx)) := by
        have h_continuous : Continuous (fun x : stdSimplex ℝ (Fin n) => x.1 idx) :=
          Continuous.comp (continuous_apply idx) continuous_subtype_val
        exact h_continuous.continuousAt.tendsto.comp f_y_seq_φ_converges_to_f_z
      have y_seq_φ_coord_converges : Filter.Tendsto (fun l' => (y_seq (φ l')).1 idx) Filter.atTop (𝓝 (z.1 idx)) := by
        have h_continuous : Continuous (fun x : stdSimplex ℝ (Fin n) => x.1 idx) :=
          Continuous.comp (continuous_apply idx) continuous_subtype_val
        exact h_continuous.continuousAt.tendsto.comp y_seq_φ_converges_to_z

      exact le_of_tendsto_of_tendsto y_seq_φ_coord_converges f_y_seq_φ_coord_converges (Eventually.of_forall (fun l' => h_ineq (φ l')))

theorem Brouwer (hf : Continuous f): ∃ x , f x = x := by
  let z := (hpkg f).1.1
  let C := (gpkg f).1.1
  let φ := (hpkg f).1.2

  use z

  have tendsto_diam_to_zero := tendsto_diam_to_zero f

  have convergence_to_z : Filter.Tendsto (room_point_std_seq f ∘ g1 f ∘ φ) Filter.atTop (𝓝 z) :=
    (hpkg f).2.2

  have constant_color_set : ∀ l', (room_seq f (g1 f l')).1.2 = C :=
    (gpkg f).2

  have coords_outside_C_zero : ∀ i_1 ∉ C, z.1 i_1 = 0 := by
    intro i_1 hi_not_C
    have tendsto_zero : Filter.Tendsto (fun l' => (room_point_std_seq f (g1 f l')).1 i_1) Filter.atTop (𝓝 0) :=
      dominant_coords_tend_to_zero f C (g1 f) constant_color_set i_1 hi_not_C
    have h_tendsto_coord_z : Tendsto (fun k => (room_point_std_seq f (g1 f (φ k))).1 i_1) atTop (𝓝 (z.1 i_1)) := by
      have h_continuous : Continuous (fun x : stdSimplex ℝ (Fin n) => x.1 i_1) :=
        Continuous.comp (continuous_apply i_1) continuous_subtype_val
      exact h_continuous.continuousAt.tendsto.comp convergence_to_z
    have tendsto_zero_subseq : Tendsto (fun k => (room_point_std_seq f (g1 f (φ k))).1 i_1) atTop (𝓝 0) :=
      (dominant_coords_tend_to_zero f C (g1 f) constant_color_set i_1 hi_not_C).comp (hpkg f).2.1.tendsto_atTop
    exact tendsto_nhds_unique h_tendsto_coord_z tendsto_zero_subseq

  have hle : ∀ i : Fin n, z.1 i ≤ (f z).1 i := by
    intro i
    by_cases hi : i ∈ C
    · exact f_coords_ge_z_coords f hf i hi
    · rw [coords_outside_C_zero i hi]
      exact (f z).2.1 i
  apply Subtype.ext
  funext i
  apply le_antisymm
  · by_contra hn
    have hs : ∑ j, z.1 j < ∑ j, (f z).1 j := by
      apply Finset.sum_lt_sum
      · intro j _
        exact hle j
      · exact ⟨i, Finset.mem_univ i, lt_of_not_ge hn⟩
    rw [z.2.2, (f z).2.2] at hs
    exact (lt_irrefl _ hs)
  · exact hle i

end Brouwer

end
end MiniJulesA

end CertifiedScarfAndBrouwer

/-! Certified compact approximation and Schauder proof. -/
/-!
Mini-Jules B, Division B2, R16: continuous finite weights.
Pinned Mathlib v4.19.0. No fixed-point theorem or approximation
axiom is introduced. This is a standalone module.
-/

open Set
open scoped BigOperators

namespace MiniJulesB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ}

noncomputable def score (y : Fin n → E) (ε : ℝ) (i : Fin n) (x : E) : ℝ :=
  max 0 (ε - ‖x - y i‖)

theorem score_nonneg (y : Fin n → E) (ε : ℝ) (i : Fin n) (x : E) :
    0 ≤ score y ε i x := by
  unfold score
  exact le_max_left _ _

theorem score_pos (y : Fin n → E) (ε : ℝ) (i : Fin n) (x : E)
    (h : ‖x - y i‖ < ε) : 0 < score y ε i x := by
  unfold score
  exact lt_of_lt_of_le (sub_pos.mpr h) (le_max_right _ _)

theorem continuous_score (y : Fin n → E) (ε : ℝ) (i : Fin n) :
    Continuous (score y ε i) := by
  unfold score
  fun_prop

noncomputable def denominator (y : Fin n → E) (ε : ℝ) (x : E) : ℝ :=
  ∑ i : Fin n, score y ε i x

theorem denominator_nonneg (y : Fin n → E) (ε : ℝ) (x : E) :
    0 ≤ denominator y ε x := by
  unfold denominator
  exact Finset.sum_nonneg (fun i hi => score_nonneg y ε i x)

theorem continuous_denominator (y : Fin n → E) (ε : ℝ) :
    Continuous (denominator y ε) := by
  unfold denominator
  exact continuous_finset_sum _ (fun i _ => continuous_score y ε i)

theorem denominator_pos (y : Fin n → E) (ε : ℝ) (x : E)
    (hcover : ∃ i : Fin n, ‖x - y i‖ < ε) :
    0 < denominator y ε x := by
  obtain ⟨i, hi⟩ := hcover
  unfold denominator
  exact Finset.sum_pos' (fun j hj => score_nonneg y ε j x)
    ⟨i, Finset.mem_univ i, score_pos y ε i x hi⟩

noncomputable def coefficient (y : Fin n → E) (ε : ℝ)
    (i : Fin n) (x : E) : ℝ :=
  score y ε i x / denominator y ε x

theorem coefficient_nonneg (y : Fin n → E) (ε : ℝ)
    (i : Fin n) (x : E) :
    0 ≤ coefficient y ε i x := by
  unfold coefficient
  exact div_nonneg (score_nonneg y ε i x) (denominator_nonneg y ε x)

theorem continuous_coefficient (y : Fin n → E) (ε : ℝ) (i : Fin n)
    (hcover : ∀ x : E, ∃ j : Fin n, ‖x - y j‖ < ε) :
    Continuous (coefficient y ε i) := by
  unfold coefficient
  apply Continuous.div (continuous_score y ε i) (continuous_denominator y ε)
  intro x
  exact ne_of_gt (denominator_pos y ε x (hcover x))

theorem coefficient_sum_one (y : Fin n → E) (ε : ℝ) (x : E)
    (hcover : ∃ i : Fin n, ‖x - y i‖ < ε) :
    (∑ i : Fin n, coefficient y ε i x) = 1 := by
  have hpos := denominator_pos y ε x hcover
  simp only [coefficient, ← Finset.sum_div, denominator]
  exact div_self (ne_of_gt hpos)

theorem continuous_coefficient_on_compact (K : Set E)
    (y : Fin n → E) (ε : ℝ) (i : Fin n)
    (hcover : ∀ x : K, ∃ j : Fin n, ‖(x : E) - y j‖ < ε) :
    Continuous (fun x : K => coefficient y ε i (x : E)) := by
  change Continuous (fun x : K => score y ε i (x : E) /
    denominator y ε (x : E))
  exact ((continuous_score y ε i).comp continuous_subtype_val).div
    ((continuous_denominator y ε).comp continuous_subtype_val)
    (fun x => ne_of_gt (denominator_pos y ε x (hcover x)))

theorem continuous_coefficient_vector (K : Set E)
    (y : Fin n → E) (ε : ℝ)
    (hcover : ∀ x : K, ∃ j : Fin n, ‖(x : E) - y j‖ < ε) :
    Continuous (fun x : K => fun i : Fin n => coefficient y ε i (x : E)) := by
  exact continuous_pi (fun i => continuous_coefficient_on_compact K y ε i hcover)

theorem compact_finite_strict_cover (K : Set E) (hK : IsCompact K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, ∃ y : Fin m → E,
      (∀ i, y i ∈ K) ∧
      (∀ x : K, ∃ i, ‖(x : E) - y i‖ < ε) := by
  classical
  obtain ⟨t, htK, htf, hcover⟩ := hK.finite_cover_balls hε
  letI : Fintype t := htf.fintype
  let e := Fintype.equivFin t
  let y : Fin (Fintype.card t) → E := fun i => (e.symm i : E)
  refine ⟨Fintype.card t, y, fun i => htK (e.symm i).property, ?_⟩
  intro x
  obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hcover x.property)
  obtain ⟨hzt, hball⟩ := Set.mem_iUnion.mp hz
  refine ⟨e ⟨z, hzt⟩, ?_⟩
  simpa [y, Metric.mem_ball, dist_eq_norm] using hball

theorem coefficient_zero_of_radius_le (y : Fin n → E) (ε : ℝ)
    (i : Fin n) (x : E) (h : ε ≤ ‖x - y i‖) :
    coefficient y ε i x = 0 := by
  unfold coefficient score
  rw [max_eq_left (sub_nonpos.mpr h), zero_div]

noncomputable def barycenter (y : Fin n → E) (ε : ℝ) (x : E) : E :=
  ∑ i : Fin n, coefficient y ε i x • y i

theorem barycenter_mem (C : Set E) (hC : Convex ℝ C)
    (y : Fin n → E) (hy : ∀ i, y i ∈ C) (ε : ℝ) (x : E)
    (hcover : ∃ i, ‖x - y i‖ < ε) :
    barycenter y ε x ∈ C := by
  unfold barycenter
  exact hC.sum_mem (fun i _ => coefficient_nonneg y ε i x)
    (coefficient_sum_one y ε x hcover) (fun i _ => hy i)

theorem continuous_barycenter (K : Set E) (y : Fin n → E) (ε : ℝ)
    (hcover : ∀ x : K, ∃ i, ‖(x : E) - y i‖ < ε) :
    Continuous (fun x : K => barycenter y ε (x : E)) := by
  unfold barycenter
  exact continuous_finset_sum _ (fun i _ =>
    (continuous_coefficient_on_compact K y ε i hcover).smul continuous_const)

theorem weighted_distance_le (y : Fin n → E) (ε : ℝ) (x : E)
    (i : Fin n) :
    coefficient y ε i x * ‖x - y i‖ ≤ coefficient y ε i x * ε := by
  by_cases h : ‖x - y i‖ < ε
  · exact mul_le_mul_of_nonneg_left h.le (coefficient_nonneg y ε i x)
  · rw [coefficient_zero_of_radius_le y ε i x (le_of_not_gt h)]
    simp

theorem barycenter_error_le (y : Fin n → E) (ε : ℝ) (x : E)
    (hcover : ∃ i, ‖x - y i‖ < ε) :
    ‖x - barycenter y ε x‖ ≤ ε := by
  have hs := coefficient_sum_one y ε x hcover
  have hx : x = ∑ i : Fin n, coefficient y ε i x • x := by
    rw [← Finset.sum_smul, hs, one_smul]
  have he : x - barycenter y ε x =
      ∑ i : Fin n, coefficient y ε i x • (x - y i) := by
    simp only [smul_sub, Finset.sum_sub_distrib, barycenter]
    rw [← hx]
  rw [he]
  calc
    _ ≤ ∑ i : Fin n, ‖coefficient y ε i x • (x - y i)‖ :=
      norm_sum_le _ _
    _ = ∑ i : Fin n, coefficient y ε i x * ‖x - y i‖ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (coefficient_nonneg y ε i x)]
    _ ≤ ∑ i : Fin n, coefficient y ε i x * ε :=
      Finset.sum_le_sum (fun i _ => weighted_distance_le y ε x i)
    _ = ε := by rw [← Finset.sum_mul, hs, one_mul]

noncomputable def simplexCoefficients (K : Set E) (y : Fin n → E) (ε : ℝ)
    (hcover : ∀ x : K, ∃ i, ‖(x : E) - y i‖ < ε)
    (x : K) : stdSimplex ℝ (Fin n) :=
  ⟨fun i => coefficient y ε i (x : E),
    ⟨fun i => coefficient_nonneg y ε i x,
      coefficient_sum_one y ε x (hcover x)⟩⟩

theorem continuous_simplexCoefficients (K : Set E) (y : Fin n → E) (ε : ℝ)
    (hcover : ∀ x : K, ∃ i, ‖(x : E) - y i‖ < ε) :
    Continuous (simplexCoefficients K y ε hcover) := by
  exact (continuous_coefficient_vector K y ε hcover).subtype_mk _

noncomputable def simplexBarycenter (C : Set E) (hC : Convex ℝ C)
    (y : Fin n → E) (hy : ∀ i, y i ∈ C)
    (a : stdSimplex ℝ (Fin n)) : C :=
  ⟨∑ i : Fin n, (a : Fin n → ℝ) i • y i,
    hC.sum_mem (fun i _ => a.property.1 i) a.property.2 (fun i _ => hy i)⟩

theorem continuous_simplexBarycenter (C : Set E) (hC : Convex ℝ C)
    (y : Fin n → E) (hy : ∀ i, y i ∈ C) :
    Continuous (simplexBarycenter C hC y hy) := by
  apply Continuous.subtype_mk
  exact continuous_finset_sum _ (fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const)

theorem simplex_factorization (C K : Set E) (hC : Convex ℝ C)
    (y : Fin n → E) (hy : ∀ i, y i ∈ C) (ε : ℝ)
    (hcover : ∀ x : K, ∃ i, ‖(x : E) - y i‖ < ε) (x : K) :
    (simplexBarycenter C hC y hy (simplexCoefficients K y ε hcover x) : E)
      = barycenter y ε (x : E) := rfl

theorem compact_image_simplex_approximation (C K : Set E)
    (hC : Convex ℝ C) (hK : IsCompact K) (hKC : K ⊆ C)
    (hne : K.Nonempty) (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧
      ∃ a : K → stdSimplex ℝ (Fin m),
      ∃ b : stdSimplex ℝ (Fin m) → C,
        Continuous a ∧ Continuous b ∧
        ∀ x : K, ‖(x : E) - (b (a x) : E)‖ < ε := by
  have hr : 0 < ε / 2 := by linarith
  obtain ⟨m, y, hy, hc⟩ := compact_finite_strict_cover K hK (ε / 2) hr
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hi⟩ := hc ⟨x, hx⟩
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  have hyC : ∀ i, y i ∈ C := fun i => hKC (hy i)
  refine ⟨m, hm, simplexCoefficients K y (ε / 2) hc,
    simplexBarycenter C hC y hyC,
    continuous_simplexCoefficients K y (ε / 2) hc,
    continuous_simplexBarycenter C hC y hyC, ?_⟩
  intro z
  rw [simplex_factorization C K hC y hyC (ε / 2) hc z]
  exact lt_of_le_of_lt (barycenter_error_le y (ε / 2) z (hc z)) (by linarith)

/-- Explicit finite centers and continuous normalized weights, with strict error. -/
theorem compact_image_explicit_approximation (C K : Set E)
    (hC : Convex ℝ C) (hK : IsCompact K) (hKC : K ⊆ C)
    (hne : K.Nonempty) (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧
      ∃ y : Fin m → E, (∀ i, y i ∈ K) ∧
      ∃ w : K → Fin m → ℝ,
        Continuous w ∧
        (∀ i, Continuous (fun x : K => w x i)) ∧
        (∀ x i, 0 ≤ w x i) ∧
        (∀ x, ∑ i, w x i = 1) ∧
        (∀ x : K, (∑ i, w x i • y i) ∈ C) ∧
        (∀ x : K, ‖(x : E) - ∑ i, w x i • y i‖ < ε) := by
  have hr : 0 < ε / 2 := by linarith
  obtain ⟨m, y, hy, hc⟩ := compact_finite_strict_cover K hK (ε / 2) hr
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hi⟩ := hc ⟨x, hx⟩
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  refine ⟨m, hm, y, hy, (fun x j => coefficient y (ε / 2) j (x : E)),
    continuous_coefficient_vector K y (ε / 2) hc,
    (fun j => continuous_coefficient_on_compact K y (ε / 2) j hc),
    (fun z j => coefficient_nonneg y (ε / 2) j z),
    (fun z => coefficient_sum_one y (ε / 2) z (hc z)), ?_, ?_⟩
  · intro z
    exact barycenter_mem C hC y (fun j => hKC (hy j)) (ε / 2) z (hc z)
  · intro z
    exact lt_of_le_of_lt (barycenter_error_le y (ε / 2) z (hc z)) (by linarith)

/-- Integration bridge: Brouwer on standard simplices gives approximate fixed
points for continuous maps with compact image. Brouwer is an explicit input,
not an axiom or a claimed discharge of Division B1. -/
theorem approximate_fixed_point_of_simplex_brouwer (C : Set E)
    (hC : Convex ℝ C) (hne : C.Nonempty)
    (T : C → C) (hT : Continuous (fun x => (T x : E)))
    (hK : IsCompact (Set.range (fun x => (T x : E))))
    (hB : ∀ m : ℕ, 0 < m →
      ∀ F : stdSimplex ℝ (Fin m) → stdSimplex ℝ (Fin m),
        Continuous F → ∃ a, F a = a)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ x : C, ‖(T x : E) - (x : E)‖ < ε := by
  let K : Set E := Set.range (fun x => (T x : E))
  have hKC : K ⊆ C := by
    rintro z ⟨x, rfl⟩
    exact (T x).property
  have hnK : K.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨(T ⟨x, hx⟩ : E), ⟨⟨x, hx⟩, rfl⟩⟩
  obtain ⟨m, hm, a, b, ha, hb, herr⟩ :=
    compact_image_simplex_approximation C K hC hK hKC hnK ε hε
  let t : C → K := fun x => ⟨(T x : E), ⟨x, rfl⟩⟩
  have ht : Continuous t := hT.subtype_mk _
  let F : stdSimplex ℝ (Fin m) → stdSimplex ℝ (Fin m) :=
    fun z => a (t (b z))
  have hF : Continuous F := ha.comp (ht.comp hb)
  obtain ⟨z, hz⟩ := hB m hm F hF
  refine ⟨b z, ?_⟩
  have he := herr (t (b z))
  change ‖(T (b z) : E) - (b (F z) : E)‖ < ε at he
  rwa [hz] at he

open Filter Topology in
theorem exact_fixed_point_of_approximate (C : Set E)
    (T : C → C) (hT : Continuous (fun x => (T x : E)))
    (hK : IsCompact (Set.range (fun x => (T x : E))))
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ x : C, ‖(T x : E) - (x : E)‖ < ε) :
    ∃ x : C, T x = x := by
  classical
  have hp (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity
  choose u hu using fun n : ℕ => happrox _ (hp n)
  obtain ⟨p, hpK, φ, hφ, hlim⟩ :=
    hK.tendsto_subseq (x := fun n => (T (u n) : E)) (fun n => ⟨u n, rfl⟩)
  obtain ⟨v, hv⟩ := hpK
  have hpC : p ∈ C := hv ▸ (T v).property
  let q : C := ⟨p, hpC⟩
  have hr : Tendsto (fun n : ℕ => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hlimU : Tendsto (fun n => (u (φ n) : E)) atTop (𝓝 p) := by
    rw [Metric.tendsto_nhds] at hlim ⊢
    intro ε hε
    have hhalf : 0 < ε / 2 := by linarith
    have h1 := hlim (ε / 2) hhalf
    have h2 := (Metric.tendsto_nhds.mp hr) (ε / 2) hhalf
    filter_upwards [h1, h2] with n hn1 hn2
    have hn3 : dist (u (φ n) : E) (T (u (φ n)) : E) < ε / 2 := by
      rw [dist_comm, dist_eq_norm]
      have hh := hu (φ n)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hp (φ n)).le] at hn2
      exact lt_trans hh hn2
    have hn4 := dist_triangle (u (φ n) : E) (T (u (φ n)) : E) p
    change dist (T (u (φ n)) : E) p < ε / 2 at hn1
    linarith
  have hsub : Tendsto (fun n => u (φ n)) atTop (𝓝 q) :=
    tendsto_subtype_rng.mpr hlimU
  have hlimT : Tendsto (fun n => (T (u (φ n)) : E)) atTop (𝓝 (T q : E)) :=
    hT.continuousAt.tendsto.comp hsub
  have heq : (T q : E) = p := tendsto_nhds_unique hlimT hlim
  exact ⟨q, Subtype.ext heq⟩

theorem schauder_of_simplex_brouwer (C : Set E)
    (hC : Convex ℝ C) (hne : C.Nonempty)
    (T : C → C) (hT : Continuous (fun x => (T x : E)))
    (hK : IsCompact (Set.range (fun x => (T x : E))))
    (hB : ∀ m : ℕ, 0 < m →
      ∀ F : stdSimplex ℝ (Fin m) → stdSimplex ℝ (Fin m),
        Continuous F → ∃ a, F a = a) :
    ∃ x : C, T x = x := by
  exact exact_fixed_point_of_approximate C T hT hK
    (fun ε hε => approximate_fixed_point_of_simplex_brouwer C hC hne T hT hK hB ε hε)

/-- Universally quantified interface for the EMB fixed-point assembly.
The only fixed-point input is finite-dimensional Brouwer. -/
theorem schauder_interface_of_simplex_brouwer (C : Set E)
    (hC : Convex ℝ C) (hne : C.Nonempty)
    (hB : ∀ m : ℕ, 0 < m →
      ∀ F : stdSimplex ℝ (Fin m) → stdSimplex ℝ (Fin m),
        Continuous F → ∃ a, F a = a) :
    ∀ T : C → C, Continuous (fun x => (T x : E)) →
      IsCompact (Set.range (fun x => (T x : E))) →
      ∃ x : C, T x = x := by
  intro T hT hK
  exact schauder_of_simplex_brouwer C hC hne T hT hK hB

/-- Adapter for Brouwer stated on the n-dimensional simplex with n+1 vertices. -/
theorem schauder_interface_of_successor_simplex_brouwer (C : Set E)
    (hC : Convex ℝ C) (hne : C.Nonempty)
    (hB : ∀ n : ℕ,
      ∀ F : stdSimplex ℝ (Fin (n + 1)) → stdSimplex ℝ (Fin (n + 1)),
        Continuous F → ∃ a, F a = a) :
    ∀ T : C → C, Continuous (fun x => (T x : E)) →
      IsCompact (Set.range (fun x => (T x : E))) →
      ∃ x : C, T x = x := by
  apply schauder_interface_of_simplex_brouwer C hC hne
  intro m hm
  cases m with
  | zero => omega
  | succ n => exact hB n

/-- Fixed point with explicit membership in the compact image, for downstream
integration that tracks the image as a separate set. -/
theorem schauder_fixed_point_in_image (C : Set E)
    (hC : Convex ℝ C) (hne : C.Nonempty)
    (T : C → C) (hT : Continuous (fun x => (T x : E)))
    (hK : IsCompact (Set.range (fun x => (T x : E))))
    (hB : ∀ m : ℕ, 0 < m →
      ∀ F : stdSimplex ℝ (Fin m) → stdSimplex ℝ (Fin m),
        Continuous F → ∃ a, F a = a) :
    ∃ x : C, T x = x ∧ (x : E) ∈ Set.range (fun z => (T z : E)) := by
  obtain ⟨x, hx⟩ := schauder_of_simplex_brouwer C hC hne T hT hK hB
  exact ⟨x, hx, ⟨x, congrArg Subtype.val hx⟩⟩

/-- Adapter for the usual subtype-valued continuity hypothesis. -/
theorem schauder_of_continuous_selfmap (C : Set E)
    (hC : Convex ℝ C) (hne : C.Nonempty)
    (T : C → C) (hT : Continuous T)
    (hK : IsCompact (Set.range (fun x => (T x : E))))
    (hB : ∀ m : ℕ, 0 < m →
      ∀ F : stdSimplex ℝ (Fin m) → stdSimplex ℝ (Fin m),
        Continuous F → ∃ a, F a = a) :
    ∃ x : C, T x = x := by
  exact schauder_of_simplex_brouwer C hC hne T
    (continuous_subtype_val.comp hT) hK hB

/-- Compactness of the range in the subtype topology also suffices. -/
theorem schauder_of_compact_subtype_range (C : Set E)
    (hC : Convex ℝ C) (hne : C.Nonempty)
    (T : C → C) (hT : Continuous T)
    (hK : IsCompact (Set.range T))
    (hB : ∀ m : ℕ, 0 < m →
      ∀ F : stdSimplex ℝ (Fin m) → stdSimplex ℝ (Fin m),
        Continuous F → ∃ a, F a = a) :
    ∃ x : C, T x = x := by
  have hc : IsCompact ((fun x : C => (x : E)) '' Set.range T) :=
    hK.image continuous_subtype_val
  have he : (fun x : C => (x : E)) '' Set.range T =
      Set.range (fun x => (T x : E)) := by
    ext z
    constructor
    · rintro ⟨w, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨T x, ⟨x, rfl⟩, rfl⟩
  rw [he] at hc
  exact schauder_of_continuous_selfmap C hC hne T hT hc hB

/-- Classical compact convex domain specialization. -/
theorem schauder_of_compact_convex_domain (C : Set E)
    (hC : Convex ℝ C) (hne : C.Nonempty) (hc : IsCompact C)
    (T : C → C) (hT : Continuous T)
    (hB : ∀ m : ℕ, 0 < m →
      ∀ F : stdSimplex ℝ (Fin m) → stdSimplex ℝ (Fin m),
        Continuous F → ∃ a, F a = a) :
    ∃ x : C, T x = x := by
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hc
  exact schauder_of_compact_subtype_range C hC hne T hT
    (isCompact_range hT) hB

/-- Nonemptiness can equivalently be supplied as an inhabited subtype. -/
theorem schauder_of_nonempty_subtype (C : Set E)
    (hC : Convex ℝ C) [Nonempty C]
    (T : C → C) (hT : Continuous (fun x => (T x : E)))
    (hK : IsCompact (Set.range (fun x => (T x : E))))
    (hB : ∀ m : ℕ, 0 < m →
      ∀ F : stdSimplex ℝ (Fin m) → stdSimplex ℝ (Fin m),
        Continuous F → ∃ a, F a = a) :
    ∃ x : C, T x = x := by
  obtain ⟨x⟩ := (inferInstance : Nonempty C)
  exact schauder_of_simplex_brouwer C hC ⟨x.val, x.property⟩ T hT hK hB

end MiniJulesB

/- Final Division B2 handover. All mathematical declarations preserved from R15.
Integration entry point: MiniJulesB.schauder_interface_of_simplex_brouwer.
The independent Brouwer theorem must supply its explicit hB argument.
No additional mathematical obligations are assigned to Division B2. -/


/-! Standalone public entrypoints; no EMB dependencies. -/
namespace Schauder.Public

theorem compact_image_fixed_point
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (hC : Convex ℝ C) (hne : C.Nonempty)
    (T : C → C) (hT : Continuous T)
    (hcompact : IsCompact (Set.range (fun x : C => (T x : E)))) :
    ∃ x : C, T x = x := by
  have hB : ∀ m : ℕ, 0 < m →
      ∀ F : stdSimplex ℝ (Fin m) → stdSimplex ℝ (Fin m),
        Continuous F → ∃ a, F a = a := by
    intro m hm F hF
    let N : ℕ+ := ⟨m, hm⟩
    change ∃ a : stdSimplex ℝ (Fin N), F a = a
    exact MiniJulesA.Brouwer (n := N) (f := F) hF
  exact MiniJulesB.schauder_of_continuous_selfmap C hC hne T hT hcompact hB

theorem compact_domain_fixed_point
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (hcompact : IsCompact K)
    (hconvex : Convex ℝ K) (hne : K.Nonempty)
    (T : K → K) (hT : Continuous T) :
    ∃ x : K, T x = x := by
  have hB : ∀ m : ℕ, 0 < m →
      ∀ F : stdSimplex ℝ (Fin m) → stdSimplex ℝ (Fin m),
        Continuous F → ∃ a, F a = a := by
    intro m hm F hF
    let N : ℕ+ := ⟨m, hm⟩
    change ∃ a : stdSimplex ℝ (Fin N), F a = a
    exact MiniJulesA.Brouwer (n := N) (f := F) hF
  exact MiniJulesB.schauder_of_compact_convex_domain K hconvex hne hcompact T hT hB

end Schauder.Public

/-- Exact challenge statement from lean-eval, without completeness dependency in proof. -/
theorem schauder_fixed_point {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set E}
    (_hK_compact : IsCompact K) (_hK_convex : Convex ℝ K)
    (_hK_nonempty : K.Nonempty)
    (f : E → E)
    (_hf_cont : ContinuousOn f K) (_hf_maps : Set.MapsTo f K K) :
    ∃ x ∈ K, f x = x := by
  let T : K → K := fun x => ⟨f x.val, _hf_maps x.property⟩
  have hf_restrict : Continuous (fun x : K => f x.val) :=
    continuousOn_iff_continuous_restrict.mp _hf_cont
  have hT : Continuous T := hf_restrict.subtype_mk (fun x => _hf_maps x.property)
  obtain ⟨x, hx⟩ := Schauder.Public.compact_domain_fixed_point
    K _hK_compact _hK_convex _hK_nonempty T hT
  exact ⟨x.val, x.property, congrArg Subtype.val hx⟩

/-!
Publication P2-R02: certified-interface candidate additions.
Retain all 57 P2-R01 audit targets; add three natural, public-facing
compact-image and compact-domain adapters. No new hypothesis about
EMB, no axiom or fixed-point grant.
-/

namespace Schauder.Public

/-- Schauder with compact image measured in the domain's subtype topology. -/
theorem compact_subtype_image_fixed_point
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (hC : Convex ℝ C) (hne : C.Nonempty)
    (T : C → C) (hT : Continuous T)
    (hcompact : IsCompact (Set.range T)) :
    ∃ x : C, T x = x := by
  have hB : ∀ m : ℕ, 0 < m →
      ∀ F : stdSimplex ℝ (Fin m) → stdSimplex ℝ (Fin m),
        Continuous F → ∃ a, F a = a := by
    intro m hm F hF
    let N : ℕ+ := ⟨m, hm⟩
    change ∃ a : stdSimplex ℝ (Fin N), F a = a
    exact MiniJulesA.Brouwer (n := N) (f := F) hF
  exact MiniJulesB.schauder_of_compact_subtype_range
    C hC hne T hT hcompact hB

/-- Ambient map formulation, retaining only compactness of the image on C. -/
theorem ambient_compact_image_fixed_point
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (hC : Convex ℝ C) (hne : C.Nonempty)
    (f : E → E) (hf : ContinuousOn f C) (hmap : Set.MapsTo f C C)
    (hcompact : IsCompact (Set.range (fun x : C => f x.val))) :
    ∃ x ∈ C, f x = x := by
  let T : C → C := fun x => ⟨f x.val, hmap x.property⟩
  have hT : Continuous T := by
    have hf_restrict : Continuous (fun x : C => f x.val) :=
      continuousOn_iff_continuous_restrict.mp hf
    exact hf_restrict.subtype_mk (fun x => hmap x.property)
  obtain ⟨x, hx⟩ :=
    compact_image_fixed_point C hC hne T hT hcompact
  exact ⟨x.val, x.property, congrArg Subtype.val hx⟩

/-- The same compact-convex-domain theorem for an ambient self-map, with
no completeness requirement on the normed space. -/
theorem ambient_compact_domain_fixed_point
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (hcompact : IsCompact K)
    (hconvex : Convex ℝ K) (hne : K.Nonempty)
    (f : E → E) (hf : ContinuousOn f K) (hmap : Set.MapsTo f K K) :
    ∃ x ∈ K, f x = x := by
  have hcompact_image : IsCompact (Set.range (fun x : K => f x.val)) := by
    let T : K → K := fun x => ⟨f x.val, hmap x.property⟩
    have hf_restrict : Continuous (fun x : K => f x.val) :=
      continuousOn_iff_continuous_restrict.mp hf
    have hT : Continuous T :=
      hf_restrict.subtype_mk (fun x => hmap x.property)
    haveI : CompactSpace K := isCompact_iff_compactSpace.mp hcompact
    exact isCompact_range hf_restrict
  exact ambient_compact_image_fixed_point K hconvex hne f hf hmap hcompact_image

end Schauder.Public

/-!
Publication P2-R03: finite-range interfaces for the complete Schauder theorem.
The historical proofs, interfaces, and cumulative 60-target R02 audit
manifest are preserved unchanged. These are mathematical corollaries, not
new assumptions or alternative fixed-point principles.
-/

namespace Schauder.Public

/-- A self-map with finite ambient image on a nonempty convex domain
has a fixed point. Compactness of the image is inferred from finiteness. -/
theorem finite_image_fixed_point
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (hconvex : Convex ℝ C) (hne : C.Nonempty)
    (T : C → C) (hcontinuous : Continuous T)
    (hfinite : (Set.range (fun x : C => (T x : E))).Finite) :
    ∃ x : C, T x = x := by
  exact compact_image_fixed_point C hconvex hne T hcontinuous
    hfinite.isCompact

/-- The same finite-image corollary with the range finite in the
subtype topology of the domain itself. -/
theorem finite_subtype_image_fixed_point
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (hconvex : Convex ℝ C) (hne : C.Nonempty)
    (T : C → C) (hcontinuous : Continuous T)
    (hfinite : (Set.range T).Finite) :
    ∃ x : C, T x = x := by
  exact compact_subtype_image_fixed_point C hconvex hne T
    hcontinuous hfinite.isCompact

/-- Ambient-map form of the finite-image fixed-point corollary.
No completeness, domain closedness, or domain compactness is assumed. -/
theorem ambient_finite_image_fixed_point
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (hconvex : Convex ℝ C) (hne : C.Nonempty)
    (f : E → E) (hcontinuous : ContinuousOn f C)
    (hmaps : Set.MapsTo f C C)
    (hfinite : (Set.range (fun x : C => f x.val)).Finite) :
    ∃ x ∈ C, f x = x := by
  exact ambient_compact_image_fixed_point C hconvex hne f
    hcontinuous hmaps hfinite.isCompact

end Schauder.Public

/-!
Publication P2-R04: public set-image fixed point statements and a concrete
interval application. All R03 declarations and 63 audits remain intact.
No new axioms, theorem grants, or additional mathematical assumptions.
-/

namespace Schauder.Public

/-- Compactness of the ordinary image set `f '' C` suffices for
a fixed point on a nonempty convex invariant domain. This formulation
does not require the domain to be closed or the ambient space complete. -/
theorem ambient_compact_set_image_fixed_point
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (hconvex : Convex ℝ C) (hne : C.Nonempty)
    (f : E → E) (hcontinuous : ContinuousOn f C)
    (hmaps : Set.MapsTo f C C) (hcompact : IsCompact (f '' C)) :
    ∃ x ∈ C, f x = x := by
  have hrange : Set.range (fun x : C => f x.val) = f '' C := by
    ext y
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have himage : IsCompact (Set.range (fun x : C => f x.val)) := by
    rw [hrange]
    exact hcompact
  exact ambient_compact_image_fixed_point
    C hconvex hne f hcontinuous hmaps himage

/-- The finite-image version using the ordinary image set `f '' C`. -/
theorem ambient_finite_set_image_fixed_point
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (hconvex : Convex ℝ C) (hne : C.Nonempty)
    (f : E → E) (hcontinuous : ContinuousOn f C)
    (hmaps : Set.MapsTo f C C) (hfinite : (f '' C).Finite) :
    ∃ x ∈ C, f x = x := by
  exact ambient_compact_set_image_fixed_point
    C hconvex hne f hcontinuous hmaps hfinite.isCompact

/-- A concrete application: every continuous self-map of the real
unit interval has a fixed point, obtained from the Schauder interface. -/
theorem unit_interval_fixed_point
    (f : ℝ → ℝ)
    (hcontinuous : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hmaps : Set.MapsTo f (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, f x = x := by
  exact ambient_compact_domain_fixed_point
    (Set.Icc (0 : ℝ) 1) isCompact_Icc
    (convex_Icc (0 : ℝ) 1) ⟨0, by norm_num⟩
    f hcontinuous hmaps

end Schauder.Public

/-!
Publication P2-R05: two convenience corollaries of the certified
compact-image theorem, with all 66 preceding audit targets preserved.
No additional fixed-point grant, ambient completeness, or closedness
assumption is introduced into the general compact-image interface.
-/

namespace Schauder.Public

/-- Continuous globally defined maps preserving a nonempty convex set have
a fixed point as soon as their image of that set is compact. Unlike a
compact-domain specialization, no compactness of the domain is required. -/
theorem continuous_ambient_compact_set_image_fixed_point
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (hconvex : Convex ℝ C) (hne : C.Nonempty)
    (f : E → E) (hcontinuous : Continuous f)
    (hmaps : Set.MapsTo f C C) (hcompact : IsCompact (f '' C)) :
    ∃ x ∈ C, f x = x := by
  exact ambient_compact_set_image_fixed_point C hconvex hne f
    (hcontinuous.continuousOn) hmaps hcompact

/-- A continuous self-map of any nonempty closed real interval has a
fixed point. This is a concrete corollary of the certified Schauder
compact-domain theorem, with no completeness hypothesis in the interface. -/
theorem closed_interval_fixed_point
    (a b : ℝ) (hab : a ≤ b)
    (f : ℝ → ℝ)
    (hcontinuous : ContinuousOn f (Set.Icc a b))
    (hmaps : Set.MapsTo f (Set.Icc a b) (Set.Icc a b)) :
    ∃ x ∈ Set.Icc a b, f x = x := by
  have hne : (Set.Icc a b).Nonempty := ⟨a, ⟨le_refl a, hab⟩⟩
  exact ambient_compact_domain_fixed_point
    (Set.Icc a b) isCompact_Icc (convex_Icc a b)
    hne f hcontinuous hmaps

end Schauder.Public

/-!
Publication P2-R06: a globally continuous interval corollary and a
specific affine-map application of the independently certified theorem.
All 68 cumulative prior audit targets are preserved verbatim.
-/

namespace Schauder.Public

/-- The closed-interval Schauder theorem for a map globally continuous
on the real line. Only invariance of the interval is additionally needed. -/
theorem continuous_closed_interval_fixed_point
    (a b : ℝ) (hab : a ≤ b)
    (f : ℝ → ℝ) (hcontinuous : Continuous f)
    (hmaps : Set.MapsTo f (Set.Icc a b) (Set.Icc a b)) :
    ∃ x ∈ Set.Icc a b, f x = x := by
  exact closed_interval_fixed_point a b hab f
    hcontinuous.continuousOn hmaps

/-- A checked concrete application of the Schauder public API:
the affine averaging map x ↦ (x + 1) / 2 preserves [0,1] and hence
has a fixed point. This proof explicitly invokes the certified
fixed-point theorem, rather than merely guessing its fixed point. -/
theorem unit_interval_affine_average_fixed_point :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, (x + 1) / 2 = x := by
  have hcontinuous : Continuous (fun x : ℝ => (x + 1) / 2) := by
    fun_prop
  have hmaps : Set.MapsTo (fun x : ℝ => (x + 1) / 2)
      (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) := by
    intro x hx
    rcases hx with ⟨hx0, hx1⟩
    constructor <;> dsimp <;> linarith
  exact continuous_closed_interval_fixed_point
    0 1 (by norm_num) (fun x : ℝ => (x + 1) / 2)
    hcontinuous hmaps

end Schauder.Public

/-!
Publication P2-R07: reflected-interval examples derived from the
certified real-interval Schauder interface.
The cumulative 70 R06 audit targets remain unchanged.
-/

namespace Schauder.Public

/-- The reflection x ↦ a + b - x preserves the closed interval [a,b].
Its fixed point is certified here by the public Schauder interface,
rather than by directly inserting the midpoint. -/
theorem closed_interval_reflection_fixed_point
    (a b : ℝ) (hab : a ≤ b) :
    ∃ x ∈ Set.Icc a b, a + b - x = x := by
  have hcontinuous : Continuous (fun x : ℝ => a + b - x) := by
    fun_prop
  have hmaps : Set.MapsTo (fun x : ℝ => a + b - x)
      (Set.Icc a b) (Set.Icc a b) := by
    intro x hx
    rcases hx with ⟨hxa, hxb⟩
    constructor <;> dsimp <;> linarith
  exact continuous_closed_interval_fixed_point
    a b hab (fun x : ℝ => a + b - x) hcontinuous hmaps

/-- Unit-interval reflection as a separate executable library example.
This is a specialization of the certified general reflection theorem. -/
theorem unit_interval_reflection_fixed_point :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, 1 - x = x := by
  simpa only [zero_add] using
    closed_interval_reflection_fixed_point (0 : ℝ) 1 (by norm_num)

end Schauder.Public

/-!
Publication P2-R08: affine and nonlinear examples using the Schauder
public API. The cumulative R07 source and all 72 audit obligations
are preserved verbatim; no new fixed-point hypothesis is introduced.
-/

namespace Schauder.Public

/-- The affine averaging map x ↦ (x+b)/2 preserves any nonempty
closed interval [a,b]. Its fixed point is supplied by Schauder,
not by direct midpoint substitution. -/
theorem closed_interval_affine_average_fixed_point
    (a b : ℝ) (hab : a ≤ b) :
    ∃ x ∈ Set.Icc a b, (x + b) / 2 = x := by
  have hcontinuous : Continuous (fun x : ℝ => (x + b) / 2) := by
    fun_prop
  have hmaps : Set.MapsTo (fun x : ℝ => (x + b) / 2)
      (Set.Icc a b) (Set.Icc a b) := by
    intro x hx
    rcases hx with ⟨hxa, hxb⟩
    constructor <;> dsimp <;> linarith
  exact continuous_closed_interval_fixed_point
    a b hab (fun x : ℝ => (x + b) / 2) hcontinuous hmaps

/-- A nonlinear checked example: the map x ↦ x² preserves the unit
interval, hence admits a fixed point by the Schauder library theorem. -/
theorem unit_interval_quadratic_fixed_point :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, x * x = x := by
  have hcontinuous : Continuous (fun x : ℝ => x * x) := by
    fun_prop
  have hmaps : Set.MapsTo (fun x : ℝ => x * x)
      (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) := by
    intro x hx
    rcases hx with ⟨hx0, hx1⟩
    constructor <;> dsimp <;> nlinarith
  exact continuous_closed_interval_fixed_point
    0 1 (by norm_num) (fun x : ℝ => x * x)
    hcontinuous hmaps

end Schauder.Public

/-!
Publication P2-R09: constant-map applications on arbitrary convex
domains, including an explicitly noncompact-domain interface.
All prior R08 declarations and 74 cumulative audit obligations retained.
-/

namespace Schauder.Public

/-- The constant map with value c has a fixed point on every convex
domain containing c. This theorem deliberately uses the compact-image
Schauder API: the image is finite even if the domain is noncompact. -/
theorem convex_domain_constant_map_fixed_point
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (hconvex : Convex ℝ C) (c : E) (hc : c ∈ C) :
    ∃ x ∈ C, (fun _ : E => c) x = x := by
  have hfinite : ((fun _ : E => c) '' C).Finite := by
    apply (Set.finite_singleton c).subset
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    simp
  exact ambient_finite_set_image_fixed_point
    C hconvex ⟨c, hc⟩ (fun _ : E => c) (continuous_const.continuousOn)
    (by intro x hx; exact hc) hfinite

/-- In particular, compactness of the domain is unnecessary:
the constant map on an entire real normed vector space has a fixed
point as an application of compact-image Schauder. -/
theorem whole_space_constant_map_fixed_point
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) : ∃ x : E, (fun _ : E => c) x = x := by
  obtain ⟨x, hx, hfix⟩ :=
    convex_domain_constant_map_fixed_point
      (Set.univ : Set E) convex_univ c (Set.mem_univ c)
  exact ⟨x, hfix⟩

end Schauder.Public

/-!
Publication P2-R11: refine the existential conclusion to locate the
fixed point in the image of the self-map. The original compact-image
Schauder statements are not weakened or modified. All 76 R10 audit
targets are retained in their original order.
-/

namespace Schauder.Public

/-- A compact-image continuous self-map of a nonempty convex domain
has a fixed point which itself belongs to the image of the map.
The domain need not be compact or closed; the ambient normed space
need not be complete. -/
theorem compact_image_fixed_point_in_range
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (hconvex : Convex ℝ C) (hne : C.Nonempty)
    (T : C → C) (hcontinuous : Continuous T)
    (hcompact : IsCompact (Set.range (fun x : C => (T x : E)))) :
    ∃ x : C, x ∈ Set.range T ∧ T x = x := by
  obtain ⟨x, hx⟩ :=
    compact_image_fixed_point C hconvex hne T hcontinuous hcompact
  exact ⟨x, ⟨x, hx⟩, hx⟩

/-- Ambient-map form: a fixed point can be selected from the
compact image `f '' C`, not merely from the original convex domain C. -/
theorem ambient_compact_set_image_fixed_point_in_image
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (hconvex : Convex ℝ C) (hne : C.Nonempty)
    (f : E → E) (hcontinuous : ContinuousOn f C)
    (hmaps : Set.MapsTo f C C) (hcompact : IsCompact (f '' C)) :
    ∃ x ∈ f '' C, f x = x := by
  obtain ⟨x, hxC, hfix⟩ :=
    ambient_compact_set_image_fixed_point
      C hconvex hne f hcontinuous hmaps hcompact
  exact ⟨x, ⟨x, hxC, hfix⟩, hfix⟩

end Schauder.Public

/-!
Publication P2-R12: compact/finite-image fixed-point location interfaces
for ambient self-maps. All R11b proofs and cumulative 78 audit targets
are retained verbatim.
-/

namespace Schauder.Public

/-- For a globally continuous ambient self-map with compact image on a
nonempty convex invariant domain, the fixed point belongs to that
compact image. Neither domain compactness nor ambient completeness
is required. -/
theorem continuous_ambient_compact_set_image_fixed_point_in_image
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (hconvex : Convex ℝ C) (hne : C.Nonempty)
    (f : E → E) (hcontinuous : Continuous f)
    (hmaps : Set.MapsTo f C C) (hcompact : IsCompact (f '' C)) :
    ∃ x ∈ f '' C, f x = x := by
  exact ambient_compact_set_image_fixed_point_in_image
    C hconvex hne f hcontinuous.continuousOn hmaps hcompact

/-- If the image of a continuous ambient self-map on a convex invariant
domain is finite, a fixed point can be selected from the finite image
itself. This follows from compact-image Schauder. -/
theorem ambient_finite_set_image_fixed_point_in_image
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (hconvex : Convex ℝ C) (hne : C.Nonempty)
    (f : E → E) (hcontinuous : ContinuousOn f C)
    (hmaps : Set.MapsTo f C C) (hfinite : (f '' C).Finite) :
    ∃ x ∈ f '' C, f x = x := by
  exact ambient_compact_set_image_fixed_point_in_image
    C hconvex hne f hcontinuous hmaps hfinite.isCompact

end Schauder.Public

/-!
Publication P2-R13: image-localized fixed-point conclusions for compact
convex domains and finite-range subtype self-maps. Every R12 theorem
and all 80 cumulative certified audit targets remain unchanged.
-/

namespace Schauder.Public

/-- A continuous self-map of a nonempty compact convex set has a
fixed point in its own range. No completeness assumption on the
ambient normed space is needed. -/
theorem compact_domain_fixed_point_in_range
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (hcompact : IsCompact K)
    (hconvex : Convex ℝ K) (hne : K.Nonempty)
    (T : K → K) (hcontinuous : Continuous T) :
    ∃ x : K, x ∈ Set.range T ∧ T x = x := by
  obtain ⟨x, hx⟩ :=
    compact_domain_fixed_point K hcompact hconvex hne T hcontinuous
  exact ⟨x, ⟨x, hx⟩, hx⟩

/-- If a continuous self-map of a nonempty convex domain has finite
subtype range, one can locate the fixed point inside that finite
range. No compactness of the entire domain is required. -/
theorem finite_subtype_image_fixed_point_in_range
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (hconvex : Convex ℝ C) (hne : C.Nonempty)
    (T : C → C) (hcontinuous : Continuous T)
    (hfinite : (Set.range T).Finite) :
    ∃ x : C, x ∈ Set.range T ∧ T x = x := by
  obtain ⟨x, hx⟩ :=
    finite_subtype_image_fixed_point C hconvex hne T hcontinuous hfinite
  exact ⟨x, ⟨x, hx⟩, hx⟩

end Schauder.Public

namespace Schauder.Public

/-- A continuous ambient self-map of a nonempty compact convex set
has a fixed point in the image of that set. -/
theorem ambient_compact_domain_fixed_point_in_image
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (hcompact : IsCompact K)
    (hconvex : Convex ℝ K) (hne : K.Nonempty)
    (f : E → E) (hf : ContinuousOn f K) (hmap : Set.MapsTo f K K) :
    ∃ x ∈ f '' K, f x = x := by
  obtain ⟨x, hx, hfix⟩ :=
    ambient_compact_domain_fixed_point K hcompact hconvex hne f hf hmap
  exact ⟨x, ⟨x, hx, hfix⟩, hfix⟩

/-- Globally continuous ambient-map specialization of the compact-domain
image-localized fixed-point theorem. -/
theorem continuous_ambient_compact_domain_fixed_point_in_image
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (hcompact : IsCompact K)
    (hconvex : Convex ℝ K) (hne : K.Nonempty)
    (f : E → E) (hf : Continuous f) (hmap : Set.MapsTo f K K) :
    ∃ x ∈ f '' K, f x = x := by
  exact ambient_compact_domain_fixed_point_in_image
    K hcompact hconvex hne f hf.continuousOn hmap

end Schauder.Public
