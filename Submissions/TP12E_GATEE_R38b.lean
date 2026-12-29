import Mathlib

section IntegratedMiniJulesA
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

end IntegratedMiniJulesA

/-!
F02-B, R03: continuous probability-cell moments. The measure can be the
unit-mass restriction of an ordinary density to a bounded interval.
No integrated inequality, moment finiteness, or custom axiom is assumed.
Strict interiority and density-specific Cauchy-Schwarz belong to later modules.
-/
open MeasureTheory Set
open scoped ENNReal

namespace Wariorge.CellMeasure

noncomputable def mean (μ : Measure ℝ) : ℝ := ∫ x, x ∂μ

noncomputable def cellDefect (μ : Measure ℝ) (f : ℝ → ℝ) : ℝ :=
  f (mean μ) - ∫ x, f x ∂μ

theorem prob_integral_const (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ) :
    (∫ _ : ℝ, c ∂μ) = c := by
  simp [integral_const, measureReal_def]

theorem bounded_moments_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (l r : ℝ) (h : ∀ᵐ x ∂μ, x ∈ Icc l r) :
    Integrable (fun x : ℝ => x) μ ∧ Integrable (fun x : ℝ => x ^ 2) μ := by
  have h1 : Integrable (fun x : ℝ => x) μ :=
    Integrable.of_mem_Icc l r continuous_id.aemeasurable h
  have hc : Integrable (fun x : ℝ => (l + r) * x - l * r) μ :=
    (h1.const_mul (l+r)).sub (integrable_const (l*r))
  refine ⟨h1, hc.mono' (continuous_id.pow 2).aestronglyMeasurable ?_⟩
  filter_upwards [h] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]
  have hp := mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
  nlinarith only [hp]

theorem mean_mem_Icc (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (l r : ℝ) (h : ∀ᵐ x ∂μ, x ∈ Icc l r) : mean μ ∈ Icc l r := by
  have hi := (bounded_moments_integrable μ l r h).1
  have hl := integral_mono_ae (integrable_const l) hi (by
    filter_upwards [h] with x hx
    exact hx.1)
  have hr := integral_mono_ae hi (integrable_const r) (by
    filter_upwards [h] with x hx
    exact hx.2)
  rw [prob_integral_const] at hl hr
  exact ⟨hl, hr⟩

theorem cell_defect_const (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ) :
    cellDefect μ (fun _ => c) = 0 := by
  simp [cellDefect, prob_integral_const]

theorem cell_defect_linear (μ : Measure ℝ) :
    cellDefect μ (fun x => x) = 0 := by
  simp [cellDefect, mean]

theorem centered_first_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (l r : ℝ) (h : ∀ᵐ x ∂μ, x ∈ Icc l r) :
    (∫ x, x - mean μ ∂μ) = 0 := by
  rw [integral_sub (bounded_moments_integrable μ l r h).1 (integrable_const _),
    prob_integral_const]
  simp [mean]

theorem centered_square_identity (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (l r : ℝ) (h : ∀ᵐ x ∂μ, x ∈ Icc l r) (q : ℝ) :
    (∫ x, (x - q)^2 ∂μ) = (∫ x, x^2 ∂μ) - 2*q*mean μ + q^2 := by
  obtain ⟨h1,h2⟩ := bounded_moments_integrable μ l r h
  calc
    (∫ x, (x-q)^2 ∂μ) = ∫ x, (x^2 - (2*q)*x) + q^2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      ring
    _ = (∫ x, x^2 - (2*q)*x ∂μ) + (∫ _ : ℝ, q^2 ∂μ) := by
      exact integral_add (f := fun x : ℝ => x^2 - (2*q)*x)
        (g := fun _ : ℝ => q^2)
        (h2.sub (h1.const_mul (2*q))) (integrable_const _)
    _ = ((∫ x, x^2 ∂μ) - (∫ x, (2*q)*x ∂μ)) +
        (∫ _ : ℝ, q^2 ∂μ) := by
      have he : (∫ x, x^2 - (2*q)*x ∂μ) =
          (∫ x, x^2 ∂μ) - (∫ x, (2*q)*x ∂μ) :=
        integral_sub h2 (h1.const_mul (2*q))
      rw [he]
    _ = (∫ x, x^2 ∂μ) - 2*q*mean μ + q^2 := by
      have hm : (∫ x : ℝ, (2*q)*x ∂μ) = 2*q*(∫ x : ℝ, x ∂μ) :=
        integral_const_mul (μ := μ) (2*q) (fun x : ℝ => x)
      have he := congrArg (fun z : ℝ => (∫ x : ℝ, x^2 ∂μ) - z + q^2) hm
      simpa only [prob_integral_const, mean] using he

theorem variance_nonneg (μ : Measure ℝ) :
    0 ≤ ∫ x, (x - mean μ)^2 ∂μ := by
  exact integral_nonneg (fun x => sq_nonneg _)

theorem variance_le_quarter (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (l r : ℝ) (h : ∀ᵐ x ∂μ, x ∈ Icc l r) :
    (∫ x, (x-mean μ)^2 ∂μ) ≤ (r-l)^2/4 := by
  obtain ⟨h1,h2⟩ := bounded_moments_integrable μ l r h
  have hc : Integrable (fun x : ℝ => (l+r)*x-l*r) μ :=
    (h1.const_mul (l+r)).sub (integrable_const (l*r))
  have hle := integral_mono_ae h2 hc (by
    filter_upwards [h] with x hx
    have hp := mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
    show x^2 ≤ (l+r)*x-l*r
    nlinarith only [hp])
  rw [integral_sub (h1.const_mul (l+r)) (integrable_const (l*r)),
    integral_const_mul, prob_integral_const] at hle
  change (∫ x, x^2 ∂μ) ≤ (l+r)*mean μ-l*r at hle
  rw [centered_square_identity μ l r h (mean μ)]
  have hs := sq_nonneg (mean μ-(l+r)/2)
  nlinarith only [hle, hs]

#print axioms prob_integral_const
#print axioms bounded_moments_integrable
#print axioms mean_mem_Icc
#print axioms cell_defect_const
#print axioms cell_defect_linear
#print axioms centered_first_zero
#print axioms centered_square_identity
#print axioms variance_nonneg
#print axioms variance_le_quarter

end Wariorge.CellMeasure

/-!
F02-C R02: the exact Taylor factor 1/2 and integrated defect estimate.
The preceding F02-B R03 text is retained verbatim because the current
verifier compiles each standalone file in an isolated temporary module.
The derivative hypotheses certify ordinary derivatives on the closed cell,
and AE strong measurability of f is explicit. No Taylor remainder inequality
is assumed in the final curvature theorem.
-/
namespace Wariorge.CellTaylor
open Wariorge.CellMeasure

theorem slope_witness (f d : ℝ → ℝ) (l r a b : ℝ)
    (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) (hab : a < b)
    (hd : ∀ z ∈ Icc l r, HasDerivAt f (d z) z) :
    ∃ z ∈ Ioo a b, f b - f a = d z * (b-a) := by
  have hsub : Icc a b ⊆ Icc l r :=
    fun z hz => ⟨ha.1.trans hz.1, hz.2.trans hb.2⟩
  have hc : ContinuousOn f (Icc a b) :=
    fun z hz => (hd z (hsub hz)).continuousAt.continuousWithinAt
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f d hab hc
    (fun z hz => hd z (hsub (Ioo_subset_Icc_self hz)))
  exact ⟨z,hz,((eq_div_iff (sub_ne_zero.mpr (ne_of_gt hab))).mp he).symm⟩

theorem derivative_monotone_on (d dd : ℝ → ℝ) (l r : ℝ)
    (hd : ∀ z ∈ Icc l r, HasDerivAt d (dd z) z)
    (hn : ∀ z ∈ Icc l r, 0 ≤ dd z) : MonotoneOn d (Icc l r) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with he | hlt
  · simp [he]
  obtain ⟨z,hz,he⟩ := slope_witness d dd l r a b ha hb hlt hd
  have hz' : z ∈ Icc l r := ⟨ha.1.trans hz.1.le, hz.2.le.trans hb.2⟩
  have hp := mul_nonneg (hn z hz') (sub_nonneg.mpr hab)
  linarith only [he,hp]

theorem tangent_of_nonneg_second (f d dd : ℝ → ℝ) (l r m x : ℝ)
    (hm : m ∈ Icc l r) (hx : x ∈ Icc l r)
    (hd : ∀ z ∈ Icc l r, HasDerivAt f (d z) z)
    (hdd : ∀ z ∈ Icc l r, HasDerivAt d (dd z) z)
    (hn : ∀ z ∈ Icc l r, 0 ≤ dd z) :
    0 ≤ f x - f m - d m*(x-m) := by
  have hmon := derivative_monotone_on d dd l r hdd hn
  rcases lt_trichotomy m x with hlt | heq | hgt
  · obtain ⟨z,hz,he⟩ := slope_witness f d l r m x hm hx hlt hd
    have hz' : z ∈ Icc l r := ⟨hm.1.trans hz.1.le, hz.2.le.trans hx.2⟩
    have hp := mul_le_mul_of_nonneg_right (hmon hm hz' hz.1.le)
      (sub_nonneg.mpr hlt.le)
    linarith only [he,hp]
  · subst x
    simp
  · obtain ⟨z,hz,he⟩ := slope_witness f d l r x m hx hm hgt hd
    have hz' : z ∈ Icc l r := ⟨hx.1.trans hz.1.le, hz.2.le.trans hm.2⟩
    have hp := mul_le_mul_of_nonneg_right (hmon hz' hm hz.2.le)
      (sub_nonneg.mpr hgt.le)
    nlinarith only [he,hp]

theorem quadratic_derivative (M z : ℝ) :
    HasDerivAt (fun y : ℝ => M/2*y^2) (M*z) z := by
  convert ((hasDerivAt_id z).pow 2).const_mul (M/2) using 1 <;>
    simp only [id_eq] <;> ring

theorem pointwise_taylor_bound (f d dd : ℝ → ℝ) (l r m x M : ℝ)
    (hm : m ∈ Icc l r) (hx : x ∈ Icc l r)
    (hd : ∀ z ∈ Icc l r, HasDerivAt f (d z) z)
    (hdd : ∀ z ∈ Icc l r, HasDerivAt d (dd z) z)
    (hcurv : ∀ z ∈ Icc l r, |dd z| ≤ M) :
    |f x - (f m + d m*(x-m))| ≤ M/2*(x-m)^2 := by
  have hlin (z : ℝ) : HasDerivAt (fun y : ℝ => M*y) M z := by
    simpa only [mul_one] using (hasDerivAt_id z).const_mul M
  have hu := tangent_of_nonneg_second
    (fun y => M/2*y^2 - f y) (fun y => M*y - d y) (fun y => M-dd y)
    l r m x hm hx
    (fun z hz => (quadratic_derivative M z).sub (hd z hz))
    (fun z hz => (hlin z).sub (hdd z hz))
    (fun z hz => sub_nonneg.mpr (abs_le.mp (hcurv z hz)).2)
  have hl := tangent_of_nonneg_second
    (fun y => M/2*y^2 + f y) (fun y => M*y + d y) (fun y => M+dd y)
    l r m x hm hx
    (fun z hz => (quadratic_derivative M z).add (hd z hz))
    (fun z hz => (hlin z).add (hdd z hz))
    (fun z hz => by
      change 0 ≤ M + dd z
      have hlow : -M ≤ dd z := (abs_le.mp (hcurv z hz)).1
      linarith only [hlow])
  change 0 ≤ (M/2*x^2 - f x) - (M/2*m^2 - f m) -
    (M*m - d m)*(x-m) at hu
  change 0 ≤ (M/2*x^2 + f x) - (M/2*m^2 + f m) -
    (M*m + d m)*(x-m) at hl
  apply abs_le.mpr
  constructor <;> nlinarith only [hu,hl]

theorem centered_square_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (l r q : ℝ) (h : ∀ᵐ x ∂μ, x ∈ Icc l r) :
    Integrable (fun x : ℝ => (x-q)^2) μ := by
  obtain ⟨h1,h2⟩ := bounded_moments_integrable μ l r h
  have hp : Integrable (fun x : ℝ => (x^2 - (2*q)*x) + q^2) μ :=
    (h2.sub (h1.const_mul (2*q))).add (integrable_const _)
  apply hp.congr
  filter_upwards [] with x
  ring

-- The integration step in isolation, from an AE pointwise remainder.
-- In the next theorem the bound is proved from actual derivatives.
theorem integrated_remainder (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (l r : ℝ) (h : ∀ᵐ x ∂μ, x ∈ Icc l r)
    (f : ℝ → ℝ) (A M : ℝ) (hfmeas : AEStronglyMeasurable f μ)
    (hrem : ∀ᵐ x ∂μ, |f x - (f (mean μ) + A*(x-mean μ))| ≤
      M/2*(x-mean μ)^2) :
    Integrable f μ ∧
    |cellDefect μ f| ≤ M/2*(∫ x, (x-mean μ)^2 ∂μ) := by
  let m := mean μ
  let P : ℝ → ℝ := fun x => f m + A*(x-m)
  let R : ℝ → ℝ := fun x => f x - P x
  have hc : Integrable (fun x : ℝ => x-m) μ :=
    (bounded_moments_integrable μ l r h).1.sub (integrable_const _)
  have hp : Integrable P μ :=
    (integrable_const (f m)).add (hc.const_mul A)
  have hs := centered_square_integrable μ l r m h
  have hmajor : Integrable (fun x : ℝ => M/2*(x-m)^2) μ := hs.const_mul (M/2)
  have hdom : ∀ᵐ x ∂μ, ‖R x‖ ≤ M/2*(x-m)^2 := by
    simpa only [R,P,m,Real.norm_eq_abs] using hrem
  have hR : Integrable R μ :=
    hmajor.mono' (hfmeas.sub hp.aestronglyMeasurable) hdom
  have hf : Integrable f μ := by
    apply (hR.add hp).congr
    filter_upwards [] with x
    change f x - P x + P x = f x
    ring
  have hlin : (∫ x : ℝ, A*(x-m) ∂μ) = 0 := by
    calc
      (∫ x : ℝ, A*(x-m) ∂μ) = A*(∫ x : ℝ, x-m ∂μ) :=
        integral_const_mul (μ := μ) A (fun x : ℝ => x-m)
      _ = 0 := by
        rw [show (∫ x : ℝ, x-m ∂μ) = 0 from centered_first_zero μ l r h, mul_zero]
  have hpint : (∫ x, P x ∂μ) = f m := by
    calc
      (∫ x, P x ∂μ) = (∫ _ : ℝ, f m ∂μ) + (∫ x : ℝ, A*(x-m) ∂μ) :=
        integral_add (f := fun _ : ℝ => f m) (g := fun x : ℝ => A*(x-m))
          (integrable_const _) (hc.const_mul A)
      _ = f m := by rw [prob_integral_const,hlin,add_zero]
  have hRint : (∫ x, R x ∂μ) = (∫ x, f x ∂μ) - f m := by
    calc
      (∫ x, R x ∂μ) = (∫ x, f x ∂μ) - (∫ x, P x ∂μ) :=
        integral_sub hf hp
      _ = (∫ x, f x ∂μ) - f m := by rw [hpint]
  have hscale : (∫ x : ℝ, M/2*(x-m)^2 ∂μ) =
      M/2*(∫ x : ℝ, (x-m)^2 ∂μ) :=
    integral_const_mul (μ := μ) (M/2) (fun x : ℝ => (x-m)^2)
  have hbnd : ‖∫ x, R x ∂μ‖ ≤ ∫ x : ℝ, M/2*(x-m)^2 ∂μ :=
    norm_integral_le_of_norm_le hmajor hdom
  rw [Real.norm_eq_abs,hRint,hscale] at hbnd
  refine ⟨hf, ?_⟩
  calc
    |cellDefect μ f| = |(∫ x, f x ∂μ) - f m| := by
      change |f m - (∫ x, f x ∂μ)| = |(∫ x, f x ∂μ) - f m|
      exact abs_sub_comm _ _
    _ ≤ M/2*(∫ x, (x-mean μ)^2 ∂μ) := hbnd

theorem integrated_taylor_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (l r : ℝ) (h : ∀ᵐ x ∂μ, x ∈ Icc l r)
    (f d dd : ℝ → ℝ) (M : ℝ) (hfmeas : AEStronglyMeasurable f μ)
    (hd : ∀ z ∈ Icc l r, HasDerivAt f (d z) z)
    (hdd : ∀ z ∈ Icc l r, HasDerivAt d (dd z) z)
    (hcurv : ∀ z ∈ Icc l r, |dd z| ≤ M) :
    Integrable f μ ∧
    |cellDefect μ f| ≤ M/2*(∫ x, (x-mean μ)^2 ∂μ) := by
  apply integrated_remainder μ l r h f (d (mean μ)) M hfmeas
  filter_upwards [h] with x hx
  exact pointwise_taylor_bound f d dd l r (mean μ) x M
    (mean_mem_Icc μ l r h) hx hd hdd hcurv

theorem cell_response_le_eighth (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (l r : ℝ) (h : ∀ᵐ x ∂μ, x ∈ Icc l r)
    (f d dd : ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hfmeas : AEStronglyMeasurable f μ)
    (hd : ∀ z ∈ Icc l r, HasDerivAt f (d z) z)
    (hdd : ∀ z ∈ Icc l r, HasDerivAt d (dd z) z)
    (hcurv : ∀ z ∈ Icc l r, |dd z| ≤ M) :
    Integrable f μ ∧ |cellDefect μ f| ≤ M*(r-l)^2/8 := by
  obtain ⟨hf,hb⟩ := integrated_taylor_bound μ l r h f d dd M hfmeas hd hdd hcurv
  refine ⟨hf, ?_⟩
  calc
    |cellDefect μ f| ≤ M/2*(∫ x, (x-mean μ)^2 ∂μ) := hb
    _ ≤ M/2*((r-l)^2/4) :=
      mul_le_mul_of_nonneg_left (variance_le_quarter μ l r h) (div_nonneg hM (by norm_num))
    _ = M*(r-l)^2/8 := by ring

#print axioms slope_witness
#print axioms derivative_monotone_on
#print axioms tangent_of_nonneg_second
#print axioms quadratic_derivative
#print axioms pointwise_taylor_bound
#print axioms centered_square_integrable
#print axioms integrated_remainder
#print axioms integrated_taylor_bound
#print axioms cell_response_le_eighth

end Wariorge.CellTaylor


/-!
F02-D R02. Integral Cauchy-Schwarz and the reciprocal-density width bound.
The product integrability, square-root factorization, integrated quadratic
nonnegativity, Lebesgue cell length, and bounded-density integrability are
proved, not assumed. The general reciprocal estimate requires finite
integrals of p and its inverse; the final bounded-density version proves
these obligations from measurability and positive lower and finite upper
bounds. No custom axioms.
-/
open MeasureTheory Set
open scoped ENNReal

namespace Wariorge.ReciprocalWidth

variable {α : Type*} [MeasurableSpace α]

theorem product_integrable (μ : Measure α) (f g : α → ℝ)
    (hfm : AEMeasurable f μ) (hgm : AEMeasurable g μ)
    (hf : Integrable (fun x => (f x)^2) μ)
    (hg : Integrable (fun x => (g x)^2) μ) :
    Integrable (fun x => f x*g x) μ := by
  have hsum : Integrable (fun x => (f x)^2 + (g x)^2) μ := hf.add hg
  refine hsum.mono' (hfm.mul hgm).aestronglyMeasurable ?_
  filter_upwards [] with x
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · nlinarith only [sq_nonneg (f x+g x), sq_nonneg (f x), sq_nonneg (g x)]
  · nlinarith only [sq_nonneg (f x-g x), sq_nonneg (f x), sq_nonneg (g x)]

theorem integral_cauchy_schwarz (μ : Measure α) (f g : α → ℝ)
    (hfm : AEMeasurable f μ) (hgm : AEMeasurable g μ)
    (hf : Integrable (fun x => (f x)^2) μ)
    (hg : Integrable (fun x => (g x)^2) μ) :
    (∫ x, f x*g x ∂μ)^2 ≤ (∫ x, (f x)^2 ∂μ)*(∫ x, (g x)^2 ∂μ) := by
  have hfg := product_integrable μ f g hfm hgm hf hg
  have hquad : ∀ t : ℝ, 0 ≤ (∫ x, (f x)^2 ∂μ)*(t*t) +
      (-2*(∫ x, f x*g x ∂μ))*t + (∫ x, (g x)^2 ∂μ) := by
    intro t
    have hft : Integrable (fun x => (t*t)*(f x)^2) μ :=
      hf.const_mul (t*t)
    have hct : Integrable (fun x => (-2*t)*(f x*g x)) μ :=
      hfg.const_mul (-2*t)
    have hsum : Integrable (fun x => (t*t)*(f x)^2 + (-2*t)*(f x*g x)) μ :=
      hft.add hct
    have hn : 0 ≤ ∫ x, ((t*t)*(f x)^2 + (-2*t)*(f x*g x)) + (g x)^2 ∂μ := by
      apply integral_nonneg_of_ae
      filter_upwards [] with x
      change 0 ≤ ((t*t)*(f x)^2 + (-2*t)*(f x*g x)) + (g x)^2
      nlinarith only [sq_nonneg (t*f x-g x)]
    have he1 :
        (∫ x, ((t*t)*(f x)^2 + (-2*t)*(f x*g x)) + (g x)^2 ∂μ) =
        (∫ x, (t*t)*(f x)^2 + (-2*t)*(f x*g x) ∂μ) +
        (∫ x, (g x)^2 ∂μ) :=
      integral_add hsum hg
    have he2 :
        (∫ x, (t*t)*(f x)^2 + (-2*t)*(f x*g x) ∂μ) =
        (∫ x, (t*t)*(f x)^2 ∂μ) + (∫ x, (-2*t)*(f x*g x) ∂μ) :=
      integral_add hft hct
    have he3 : (∫ x, (t*t)*(f x)^2 ∂μ) = (t*t)*(∫ x, (f x)^2 ∂μ) :=
      integral_const_mul (μ := μ) (t*t) (fun x => (f x)^2)
    have he4 : (∫ x, (-2*t)*(f x*g x) ∂μ) = (-2*t)*(∫ x, f x*g x ∂μ) :=
      integral_const_mul (μ := μ) (-2*t) (fun x => f x*g x)
    rw [he1,he2,he3,he4] at hn
    nlinarith only [hn]
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  nlinarith only [hd]

theorem sqrt_factors (μ : Measure α) (p : α → ℝ)
    (hpos : ∀ᵐ x ∂μ, 0 < p x) :
    (∀ᵐ x ∂μ, (Real.sqrt (p x))^2 = p x) ∧
    (∀ᵐ x ∂μ, ((Real.sqrt (p x))⁻¹)^2 = (p x)⁻¹) ∧
    (∀ᵐ x ∂μ, Real.sqrt (p x)*(Real.sqrt (p x))⁻¹ = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hpos] with x hx
    exact Real.sq_sqrt hx.le
  · filter_upwards [hpos] with x hx
    rw [inv_pow, Real.sq_sqrt hx.le]
  · filter_upwards [hpos] with x hx
    exact mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hx))

theorem reciprocal_cauchy_schwarz (μ : Measure α) [IsFiniteMeasure μ]
    (p : α → ℝ) (hpos : ∀ᵐ x ∂μ, 0 < p x)
    (hp : Integrable p μ) (hi : Integrable (fun x => (p x)⁻¹) μ) :
    (μ.real univ)^2 ≤ (∫ x, p x ∂μ)*(∫ x, (p x)⁻¹ ∂μ) := by
  let f : α → ℝ := fun x => Real.sqrt (p x)
  let g : α → ℝ := fun x => (Real.sqrt (p x))⁻¹
  have hfm : AEMeasurable f μ :=
    Real.continuous_sqrt.measurable.comp_aemeasurable hp.aemeasurable
  have hgm : AEMeasurable g μ := hfm.inv
  obtain ⟨hf_eq,hg_eq,hfg_eq⟩ := sqrt_factors μ p hpos
  have hf : Integrable (fun x => (f x)^2) μ := by
    apply hp.congr
    filter_upwards [hf_eq] with x hx
    exact hx.symm
  have hg : Integrable (fun x => (g x)^2) μ := by
    apply hi.congr
    filter_upwards [hg_eq] with x hx
    exact hx.symm
  have hcs := integral_cauchy_schwarz μ f g hfm hgm hf hg
  have he1 : (∫ x, (f x)^2 ∂μ) = ∫ x, p x ∂μ :=
    integral_congr_ae hf_eq
  have he2 : (∫ x, (g x)^2 ∂μ) = ∫ x, (p x)⁻¹ ∂μ :=
    integral_congr_ae hg_eq
  have he3 : (∫ x, f x*g x ∂μ) = μ.real univ := by
    calc
      (∫ x, f x*g x ∂μ) = ∫ _ : α, (1 : ℝ) ∂μ :=
        integral_congr_ae hfg_eq
      _ = μ.real univ := by simp [integral_const]
  rw [he1,he2,he3] at hcs
  exact hcs

theorem volume_cell_width (l r : ℝ) (hlr : l ≤ r) :
    ((volume : Measure ℝ).restrict (Icc l r)).real univ = r-l := by
  rw [measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le hlr]

theorem reciprocal_width_le (l r : ℝ) (hlr : l ≤ r) (p : ℝ → ℝ)
    (hpos : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Icc l r)), 0 < p x)
    (hp : IntegrableOn p (Icc l r) volume)
    (hi : IntegrableOn (fun x => (p x)⁻¹) (Icc l r) volume)
    (hmass : (∫ x in Icc l r, p x ∂volume) = 1) :
    (r-l)^2 ≤ ∫ x in Icc l r, (p x)⁻¹ ∂volume := by
  have hcs := reciprocal_cauchy_schwarz
    ((volume : Measure ℝ).restrict (Icc l r)) p hpos hp hi
  rw [volume_cell_width l r hlr] at hcs
  change (r-l)^2 ≤ (∫ x in Icc l r, p x ∂volume)*
    (∫ x in Icc l r, (p x)⁻¹ ∂volume) at hcs
  rw [hmass,one_mul] at hcs
  exact hcs

theorem bounded_density_integrable (μ : Measure α) [IsFiniteMeasure μ]
    (p : α → ℝ) (a b : ℝ) (ha : 0 < a)
    (hm : AEMeasurable p μ) (h : ∀ᵐ x ∂μ, p x ∈ Icc a b) :
    Integrable p μ ∧ Integrable (fun x => (p x)⁻¹) μ := by
  refine ⟨Integrable.of_mem_Icc a b hm h, ?_⟩
  refine Integrable.of_mem_Icc 0 a⁻¹ hm.inv ?_
  filter_upwards [h] with x hx
  have hxpos : 0 < p x := ha.trans_le hx.1
  refine ⟨inv_nonneg.mpr hxpos.le, ?_⟩
  simpa only [one_div] using
    (div_le_div_of_nonneg_left (show 0 ≤ (1 : ℝ) by norm_num) ha hx.1)

theorem reciprocal_width_of_bounds (l r : ℝ) (hlr : l ≤ r)
    (p : ℝ → ℝ) (a b : ℝ) (ha : 0 < a)
    (hm : AEMeasurable p ((volume : Measure ℝ).restrict (Icc l r)))
    (h : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Icc l r)), p x ∈ Icc a b)
    (hmass : (∫ x in Icc l r, p x ∂volume) = 1) :
    (r-l)^2 ≤ ∫ x in Icc l r, (p x)⁻¹ ∂volume := by
  obtain ⟨hp,hi⟩ := bounded_density_integrable
    ((volume : Measure ℝ).restrict (Icc l r)) p a b ha hm h
  apply reciprocal_width_le l r hlr p _ hp hi hmass
  filter_upwards [h] with x hx
  exact ha.trans_le hx.1

#print axioms product_integrable
#print axioms integral_cauchy_schwarz
#print axioms sqrt_factors
#print axioms reciprocal_cauchy_schwarz
#print axioms volume_cell_width
#print axioms reciprocal_width_le
#print axioms bounded_density_integrable
#print axioms reciprocal_width_of_bounds

end Wariorge.ReciprocalWidth

/-!
F02-E R02: actual density measure and canonical Jordan signed integration.
The preceding verified F02-C and F02-D proofs are retained (only the second
import command is omitted, as imports must occur at the beginning).
A DensityCell packages exactly the local analytic hypotheses. Signed
integration is explicitly defined using Mathlib's canonical Jordan parts;
integrability with respect to total variation is separately established.
-/
namespace Wariorge.CellResponse
open Wariorge.CellMeasure Wariorge.CellTaylor Wariorge.ReciprocalWidth

noncomputable def base (l r : ℝ) : Measure ℝ :=
  (volume : Measure ℝ).restrict (Icc l r)

structure DensityCell where
  l : ℝ
  r : ℝ
  ordered : l ≤ r
  p : ℝ → ℝ
  positive : ∀ᵐ x ∂(base l r), 0 < p x
  density_integrable : Integrable p (base l r)
  reciprocal_integrable : Integrable (fun x => (p x)⁻¹) (base l r)
  mass_one : (∫ x, p x ∂(base l r)) = 1

noncomputable def DensityCell.measure (c : DensityCell) : Measure ℝ :=
  (base c.l c.r).withDensity (fun x => ENNReal.ofReal (c.p x))

theorem density_measure_probability (c : DensityCell) :
    IsProbabilityMeasure c.measure := by
  constructor
  change (base c.l c.r).withDensity (fun x => ENNReal.ofReal (c.p x)) univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal c.density_integrable]
  · rw [c.mass_one]
    simp
  · filter_upwards [c.positive] with x hx
    exact hx.le

instance (c : DensityCell) : IsProbabilityMeasure c.measure :=
  density_measure_probability c

theorem density_measure_support (c : DensityCell) :
    ∀ᵐ x ∂c.measure, x ∈ Icc c.l c.r := by
  change ∀ᵐ x ∂((base c.l c.r).withDensity (fun x => ENNReal.ofReal (c.p x))),
    x ∈ Icc c.l c.r
  rw [ae_withDensity_iff' c.density_integrable.aemeasurable.ennreal_ofReal]
  have hs : ∀ᵐ x ∂(base c.l c.r), x ∈ Icc c.l c.r :=
    ae_restrict_mem measurableSet_Icc
  filter_upwards [hs] with x hx
  exact fun _ => hx

theorem density_integral (c : DensityCell) (f : ℝ → ℝ) :
    (∫ x, f x ∂c.measure) = ∫ x, c.p x * f x ∂(base c.l c.r) := by
  change (∫ x, f x ∂((base c.l c.r).withDensity (fun x => ENNReal.ofReal (c.p x)))) =
    ∫ x, c.p x * f x ∂(base c.l c.r)
  have ht : ∀ᵐ x ∂(base c.l c.r), ENNReal.ofReal (c.p x) < ∞ :=
    Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top)
  rw [integral_withDensity_eq_integral_toReal_smul₀
    c.density_integrable.aemeasurable.ennreal_ofReal ht f]
  apply integral_congr_ae
  filter_upwards [c.positive] with x hx
  rw [ENNReal.toReal_ofReal hx.le, smul_eq_mul]

theorem density_integrable_iff (c : DensityCell) (f : ℝ → ℝ) :
    Integrable f c.measure ↔ Integrable (fun x => c.p x*f x) (base c.l c.r) := by
  change Integrable f ((base c.l c.r).withDensity (fun x => ENNReal.ofReal (c.p x))) ↔
    Integrable (fun x => c.p x*f x) (base c.l c.r)
  have ht : ∀ᵐ x ∂(base c.l c.r), ENNReal.ofReal (c.p x) < ∞ :=
    Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top)
  rw [integrable_withDensity_iff_integrable_smul₀'
    c.density_integrable.aemeasurable.ennreal_ofReal ht]
  apply integrable_congr
  filter_upwards [c.positive] with x hx
  rw [ENNReal.toReal_ofReal hx.le, smul_eq_mul]

theorem density_no_atom (c : DensityCell) (q : ℝ) :
    c.measure {q} = 0 := by
  have hbase : base c.l c.r ≪ (volume : Measure ℝ) :=
    Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hden : c.measure ≪ base c.l c.r :=
    withDensity_absolutelyContinuous _ _
  exact (hden.trans hbase) (by simp : (volume : Measure ℝ) {q} = 0)

theorem barycenter_formula (c : DensityCell) :
    mean c.measure = ∫ x in Icc c.l c.r, c.p x*x ∂volume := by
  exact density_integral c (fun x => x)

theorem barycenter_in_cell (c : DensityCell) :
    mean c.measure ∈ Icc c.l c.r :=
  mean_mem_Icc c.measure c.l c.r (density_measure_support c)

noncomputable def cellSigned (c : DensityCell) : SignedMeasure ℝ :=
  (Measure.dirac (mean c.measure)).toSignedMeasure - c.measure.toSignedMeasure

noncomputable def cellJordan (c : DensityCell) : JordanDecomposition ℝ where
  posPart := Measure.dirac (mean c.measure)
  negPart := c.measure
  posPart_finite := inferInstance
  negPart_finite := inferInstance
  mutuallySingular := by
    refine ⟨({mean c.measure} : Set ℝ)ᶜ, (measurableSet_singleton (mean c.measure)).compl, ?_, ?_⟩
    · simp [Measure.dirac_apply]
    · simpa only [compl_compl] using density_no_atom c (mean c.measure)

theorem cell_jordan_exact (c : DensityCell) :
    (cellSigned c).toJordanDecomposition = cellJordan c := by
  apply SignedMeasure.toJordanDecomposition_eq
  rfl

-- Standard signed integral, defined on Mathlib's actual SignedMeasure type
-- using its unique Jordan decomposition. Use only with total-variation
-- integrable functions for the mathematical signed integral.
noncomputable def signedIntegral (s : SignedMeasure ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ x, f x ∂s.toJordanDecomposition.posPart) -
  (∫ x, f x ∂s.toJordanDecomposition.negPart)

theorem signed_integral_eq_defect (c : DensityCell) (f : ℝ → ℝ) :
    signedIntegral (cellSigned c) f = cellDefect c.measure f := by
  unfold signedIntegral
  rw [cell_jordan_exact]
  change (∫ x, f x ∂Measure.dirac (mean c.measure)) -
    (∫ x, f x ∂c.measure) = cellDefect c.measure f
  rw [integral_dirac]
  rfl

theorem signed_integrable_of_density_integrable (c : DensityCell) (f : ℝ → ℝ)
    (hf : Integrable f c.measure) :
    Integrable f (cellSigned c).totalVariation := by
  rw [SignedMeasure.totalVariation, cell_jordan_exact]
  change Integrable f (Measure.dirac (mean c.measure) + c.measure)
  exact integrable_dirac.add_measure hf

theorem signed_defect_zero_mass (c : DensityCell) :
    cellSigned c univ = 0 := by
  unfold cellSigned
  rw [Measure.toSignedMeasure_sub_apply MeasurableSet.univ]
  simp [measureReal_def]

theorem signed_defect_zero_first_moment (c : DensityCell) :
    Integrable (fun x : ℝ => x) (cellSigned c).totalVariation ∧
    signedIntegral (cellSigned c) (fun x => x) = 0 := by
  refine ⟨signed_integrable_of_density_integrable c _ ?_, ?_⟩
  · exact (bounded_moments_integrable c.measure c.l c.r (density_measure_support c)).1
  · rw [signed_integral_eq_defect]
    exact cell_defect_linear c.measure

theorem single_cell_response (c : DensityCell) (f d dd : ℝ → ℝ)
    (C W : ℝ) (hC : 0 ≤ C) (hW : 0 ≤ W) (hf : Measurable f)
    (hd : ∀ z ∈ Icc c.l c.r, HasDerivAt f (d z) z)
    (hdd : ∀ z ∈ Icc c.l c.r, HasDerivAt d (dd z) z)
    (hcurv : ∀ z ∈ Icc c.l c.r, |dd z| ≤ C*W) :
    Integrable f (cellSigned c).totalVariation ∧
    Integrable (fun x => c.p x*f x) (base c.l c.r) ∧
    signedIntegral (cellSigned c) f =
      f (mean c.measure) - (∫ x in Icc c.l c.r, c.p x*f x ∂volume) ∧
    |signedIntegral (cellSigned c) f| ≤
      (C*W/8)*(∫ x in Icc c.l c.r, (c.p x)⁻¹ ∂volume) := by
  have hM := mul_nonneg hC hW
  obtain ⟨hfi,hbound⟩ := cell_response_le_eighth c.measure c.l c.r
    (density_measure_support c) f d dd (C*W) hM
    hf.aestronglyMeasurable hd hdd hcurv
  have hw := reciprocal_width_le c.l c.r c.ordered c.p c.positive
    c.density_integrable c.reciprocal_integrable c.mass_one
  refine ⟨signed_integrable_of_density_integrable c f hfi,
    (density_integrable_iff c f).mp hfi, ?_, ?_⟩
  · rw [signed_integral_eq_defect, cellDefect, density_integral]
    rfl
  · rw [signed_integral_eq_defect]
    calc
      |cellDefect c.measure f| ≤ C*W*(c.r-c.l)^2/8 := hbound
      _ = (C*W/8)*(c.r-c.l)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hw (div_nonneg hM (by norm_num))

noncomputable def boundedCell (l r : ℝ) (hlr : l ≤ r) (p : ℝ → ℝ)
    (a b : ℝ) (ha : 0 < a)
    (hm : AEMeasurable p (base l r))
    (hb : ∀ᵐ x ∂(base l r), p x ∈ Icc a b)
    (hmass : (∫ x, p x ∂(base l r)) = 1) : DensityCell where
  l := l
  r := r
  ordered := hlr
  p := p
  positive := by
    filter_upwards [hb] with x hx
    exact ha.trans_le hx.1
  density_integrable := by
    haveI : IsFiniteMeasure (base l r) := by unfold base; infer_instance
    exact (bounded_density_integrable (base l r) p a b ha hm hb).1
  reciprocal_integrable := by
    haveI : IsFiniteMeasure (base l r) := by unfold base; infer_instance
    exact (bounded_density_integrable (base l r) p a b ha hm hb).2
  mass_one := hmass

theorem single_cell_response_bounded (l r : ℝ) (hlr : l ≤ r) (p : ℝ → ℝ)
    (a b : ℝ) (ha : 0 < a)
    (hm : AEMeasurable p (base l r))
    (hb : ∀ᵐ x ∂(base l r), p x ∈ Icc a b)
    (hmass : (∫ x, p x ∂(base l r)) = 1)
    (f d dd : ℝ → ℝ) (C W : ℝ) (hC : 0 ≤ C) (hW : 0 ≤ W)
    (hf : Measurable f)
    (hd : ∀ z ∈ Icc l r, HasDerivAt f (d z) z)
    (hdd : ∀ z ∈ Icc l r, HasDerivAt d (dd z) z)
    (hcurv : ∀ z ∈ Icc l r, |dd z| ≤ C*W) :
    let c := boundedCell l r hlr p a b ha hm hb hmass
    Integrable f (cellSigned c).totalVariation ∧
    |signedIntegral (cellSigned c) f| ≤ (C*W/8)*(∫ x in Icc l r, (p x)⁻¹ ∂volume) := by
  let c := boundedCell l r hlr p a b ha hm hb hmass
  have h := single_cell_response c f d dd C W hC hW hf hd hdd hcurv
  exact ⟨h.1,h.2.2.2⟩

#print axioms density_measure_probability
#print axioms density_measure_support
#print axioms density_integral
#print axioms density_integrable_iff
#print axioms density_no_atom
#print axioms barycenter_formula
#print axioms barycenter_in_cell
#print axioms cell_jordan_exact
#print axioms signed_integral_eq_defect
#print axioms signed_integrable_of_density_integrable
#print axioms signed_defect_zero_mass
#print axioms signed_defect_zero_first_moment
#print axioms single_cell_response
#print axioms single_cell_response_bounded

end Wariorge.CellResponse


/-!
F03-A R02: quantile endpoints on the nonnegative half-line.
Locally integrable densities may be merely measurable and positive almost
everywhere. Unbounded cumulative mass is explicit; a uniform positive
lower bound is independently shown sufficient. The construction uses
the intermediate value theorem, not an assumed inverse function.
The preceding verified F02-E R02 module is preserved verbatim.
-/
namespace Wariorge.Quantile
open Filter Wariorge.CellResponse
open scoped Interval

noncomputable def cumulative (p : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..t, p x

structure HalfLineDensity where
  p : ℝ → ℝ
  local_integrable : ∀ R : ℝ, 0 ≤ R → IntegrableOn p (Icc 0 R) volume
  local_positive : ∀ R : ℝ, 0 ≤ R → ∀ᵐ x ∂(base 0 R), 0 < p x
  unbounded : ∀ y : ℝ, ∃ t : ℝ, 0 ≤ t ∧ y ≤ cumulative p t

theorem cumulative_zero (p : ℝ → ℝ) : cumulative p 0 = 0 := by
  simp [cumulative]

theorem cumulative_eq_closed (p : ℝ → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    cumulative p t = ∫ x in Icc 0 t, p x ∂volume := by
  rw [cumulative, intervalIntegral.integral_of_le ht, integral_Icc_eq_integral_Ioc]

theorem cumulative_continuous_on (p : ℝ → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hp : IntegrableOn p (Icc 0 R) volume) :
    ContinuousOn (cumulative p) (Icc 0 R) := by
  have hi : IntegrableOn p (uIcc 0 R) volume := by
    rw [uIcc_of_le hR]
    exact hp
  have hc := intervalIntegral.continuousOn_primitive_interval hi
  rw [uIcc_of_le hR] at hc
  exact hc

theorem local_integrable_cell (P : HalfLineDensity) (l r : ℝ)
    (hl : 0 ≤ l) (hlr : l ≤ r) :
    IntegrableOn P.p (Icc l r) volume := by
  apply (P.local_integrable r (hl.trans hlr)).mono_set
  intro x hx
  exact ⟨hl.trans hx.1, hx.2⟩

theorem local_positive_cell (P : HalfLineDensity) (l r : ℝ)
    (hl : 0 ≤ l) (hlr : l ≤ r) :
    ∀ᵐ x ∂(base l r), 0 < P.p x := by
  have hsub : Icc l r ⊆ Icc 0 r := fun x hx => ⟨hl.trans hx.1,hx.2⟩
  have hle : base l r ≤ base 0 r := Measure.restrict_mono hsub le_rfl
  exact ae_mono hle (P.local_positive r (hl.trans hlr))

theorem positive_cell_integral (p : ℝ → ℝ) (l r : ℝ) (hlr : l < r)
    (hp : IntegrableOn p (Icc l r) volume)
    (hpos : ∀ᵐ x ∂(base l r), 0 < p x) :
    0 < ∫ x in Icc l r, p x ∂volume := by
  have hn : 0 ≤ᵐ[base l r] p := by
    filter_upwards [hpos] with x hx
    exact hx.le
  have hnonneg : 0 ≤ ∫ x, p x ∂(base l r) := integral_nonneg_of_ae hn
  change 0 < ∫ x, p x ∂(base l r)
  by_contra! hle
  have he : (∫ x, p x ∂(base l r)) = 0 := le_antisymm hle hnonneg
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hp).mp he
  have hfalse : ∀ᵐ x ∂(base l r), False := by
    filter_upwards [hpos,hz] with x hx heq
    change p x = 0 at heq
    exact (ne_of_gt hx) heq
  have hzero : (base l r) univ = 0 := by
    simpa [ae_iff] using hfalse
  change (volume : Measure ℝ).restrict (Icc l r) univ = 0 at hzero
  rw [Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.ofReal_eq_zero] at hzero
  linarith

theorem cumulative_difference (P : HalfLineDensity) (l r : ℝ)
    (hl : 0 ≤ l) (hlr : l ≤ r) :
    cumulative P.p r - cumulative P.p l =
      ∫ x in Icc l r, P.p x ∂volume := by
  have h0 : IntervalIntegrable P.p volume 0 l :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hl).mpr (P.local_integrable l hl)
  have h1 : IntervalIntegrable P.p volume l r :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hlr).mpr
      (local_integrable_cell P l r hl hlr)
  have hadd := intervalIntegral.integral_add_adjacent_intervals h0 h1
  rw [intervalIntegral.integral_of_le hlr, ← integral_Icc_eq_integral_Ioc] at hadd
  change cumulative P.p l + (∫ x in Icc l r, P.p x ∂volume) =
    cumulative P.p r at hadd
  linarith only [hadd]

theorem cumulative_strictMonoOn (P : HalfLineDensity) :
    StrictMonoOn (cumulative P.p) (Ici 0) := by
  intro l hl r hr hlr
  have hd := cumulative_difference P l r hl hlr.le
  have hp := positive_cell_integral P.p l r hlr
    (local_integrable_cell P l r hl hlr.le) (local_positive_cell P l r hl hlr.le)
  linarith only [hd,hp]

theorem cumulative_lower_bound (p : ℝ → ℝ) (a R : ℝ) (hR : 0 ≤ R)
    (hp : IntegrableOn p (Icc 0 R) volume)
    (hlo : ∀ᵐ x ∂(base 0 R), a ≤ p x) :
    a*R ≤ cumulative p R := by
  haveI : IsFiniteMeasure (base 0 R) := by unfold base; infer_instance
  have hi : Integrable (fun _ : ℝ => a) (base 0 R) := integrable_const _
  have hh := integral_mono_ae hi hp hlo
  have hc : (∫ _ : ℝ, a ∂(base 0 R)) = a*R := by
    rw [integral_const]
    change (base 0 R).real univ * a = a*R
    have hw : (base 0 R).real univ = R := by
      change ((volume : Measure ℝ).restrict (Icc 0 R)).real univ = R
      rw [Wariorge.ReciprocalWidth.volume_cell_width 0 R hR, sub_zero]
    rw [hw, mul_comm]
  rw [hc] at hh
  rw [cumulative_eq_closed p R hR]
  exact hh

theorem cumulative_unbounded_of_lower (p : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (hp : ∀ R : ℝ, 0 ≤ R → IntegrableOn p (Icc 0 R) volume)
    (hlo : ∀ R : ℝ, 0 ≤ R → ∀ᵐ x ∂(base 0 R), a ≤ p x) :
    ∀ y : ℝ, ∃ t : ℝ, 0 ≤ t ∧ y ≤ cumulative p t := by
  intro y
  let R := max 0 y / a
  have hR : 0 ≤ R := div_nonneg (le_max_left 0 y) ha.le
  refine ⟨R,hR,?_⟩
  have hlow := cumulative_lower_bound p a R hR (hp R hR) (hlo R hR)
  have he : a*R = max 0 y := by
    dsimp [R]
    field_simp [ne_of_gt ha]
  rw [he] at hlow
  exact (le_max_right 0 y).trans hlow

theorem quantile_exists_unique (P : HalfLineDensity) (t : ℝ) (ht : 0 ≤ t) :
    ∃! x : ℝ, 0 ≤ x ∧ cumulative P.p x = t := by
  obtain ⟨R,hR,hbig⟩ := P.unbounded t
  have hc := cumulative_continuous_on P.p R hR (P.local_integrable R hR)
  have hm : t ∈ Icc (cumulative P.p 0) (cumulative P.p R) := by
    rw [cumulative_zero]
    exact ⟨ht,hbig⟩
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hR hc hm
  refine ⟨x,⟨hx.1,he⟩,?_⟩
  intro z hz
  apply (cumulative_strictMonoOn P).injOn
    (show z ∈ Ici (0 : ℝ) from hz.1)
    (show x ∈ Ici (0 : ℝ) from hx.1)
  exact hz.2.trans he.symm

noncomputable def boundary (P : HalfLineDensity) (n : ℕ) : ℝ :=
  Classical.choose (quantile_exists_unique P (n : ℝ) (Nat.cast_nonneg n)).exists

theorem boundary_spec (P : HalfLineDensity) (n : ℕ) :
    0 ≤ boundary P n ∧ cumulative P.p (boundary P n) = (n : ℝ) :=
  Classical.choose_spec (quantile_exists_unique P (n : ℝ) (Nat.cast_nonneg n)).exists

theorem boundary_zero (P : HalfLineDensity) : boundary P 0 = 0 := by
  apply (cumulative_strictMonoOn P).injOn
    (show boundary P 0 ∈ Ici (0 : ℝ) from (boundary_spec P 0).1)
    (show (0 : ℝ) ∈ Ici (0 : ℝ) from by change (0 : ℝ) ≤ 0; exact le_rfl)
  rw [(boundary_spec P 0).2, cumulative_zero]
  norm_num

theorem boundary_strictMono (P : HalfLineDensity) : StrictMono (boundary P) := by
  intro n m hnm
  have hn := boundary_spec P n
  have hm := boundary_spec P m
  have hcast : (n : ℝ) < (m : ℝ) := by exact_mod_cast hnm
  by_contra! hle
  have hmon := (cumulative_strictMonoOn P).monotoneOn
    (show boundary P m ∈ Ici (0 : ℝ) from hm.1)
    (show boundary P n ∈ Ici (0 : ℝ) from hn.1) hle
  rw [hm.2,hn.2] at hmon
  exact (not_le_of_gt hcast) hmon

theorem boundary_tendsto_atTop (P : HalfLineDensity) :
    Tendsto (boundary P) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  let B : ℝ := max 0 b
  have hB : 0 ≤ B := le_max_left _ _
  obtain ⟨N,hN⟩ := exists_nat_gt (cumulative P.p B)
  refine ⟨N,?_⟩
  intro n hn
  have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hbig : cumulative P.p B < (n : ℝ) := hN.trans_le hcast
  have hs := boundary_spec P n
  have hgt : B < boundary P n := by
    by_contra! hle
    have hmon := (cumulative_strictMonoOn P).monotoneOn
      (show boundary P n ∈ Ici (0 : ℝ) from hs.1)
      (show B ∈ Ici (0 : ℝ) from hB) hle
    rw [hs.2] at hmon
    exact (not_le_of_gt hbig) hmon
  exact (le_max_right 0 b).trans hgt.le

theorem boundary_cell_mass (P : HalfLineDensity) (n : ℕ) :
    (∫ x in Icc (boundary P n) (boundary P (n+1)), P.p x ∂volume) = 1 := by
  have hlt : boundary P n < boundary P (n+1) :=
    boundary_strictMono P (Nat.lt_succ_self n)
  have hd := cumulative_difference P (boundary P n) (boundary P (n+1))
    (boundary_spec P n).1 hlt.le
  rw [(boundary_spec P (n+1)).2, (boundary_spec P n).2] at hd
  push_cast at hd
  linarith only [hd]

noncomputable def quantileCell (P : HalfLineDensity)
    (hrec : ∀ R : ℝ, 0 ≤ R → IntegrableOn (fun x => (P.p x)⁻¹) (Icc 0 R) volume)
    (n : ℕ) : DensityCell where
  l := boundary P n
  r := boundary P (n+1)
  ordered := (boundary_strictMono P (Nat.lt_succ_self n)).le
  p := P.p
  positive := local_positive_cell P _ _ (boundary_spec P n).1
    (boundary_strictMono P (Nat.lt_succ_self n)).le
  density_integrable := local_integrable_cell P _ _ (boundary_spec P n).1
    (boundary_strictMono P (Nat.lt_succ_self n)).le
  reciprocal_integrable := by
    apply (hrec (boundary P (n+1)) (boundary_spec P (n+1)).1).mono_set
    intro x hx
    exact ⟨(boundary_spec P n).1.trans hx.1,hx.2⟩
  mass_one := boundary_cell_mass P n

theorem boundary_cell_normalized (P : HalfLineDensity)
    (hrec : ∀ R : ℝ, 0 ≤ R → IntegrableOn (fun x => (P.p x)⁻¹) (Icc 0 R) volume)
    (n : ℕ) :
    (quantileCell P hrec n).measure univ = 1 ∧
      (∀ᵐ x ∂(quantileCell P hrec n).measure,
        x ∈ Icc (boundary P n) (boundary P (n+1))) := by
  refine ⟨?_,?_⟩
  · exact (density_measure_probability (quantileCell P hrec n)).measure_univ
  · exact density_measure_support (quantileCell P hrec n)

#print axioms cumulative_zero
#print axioms cumulative_eq_closed
#print axioms cumulative_continuous_on
#print axioms local_integrable_cell
#print axioms local_positive_cell
#print axioms positive_cell_integral
#print axioms cumulative_difference
#print axioms cumulative_strictMonoOn
#print axioms cumulative_lower_bound
#print axioms cumulative_unbounded_of_lower
#print axioms quantile_exists_unique
#print axioms boundary_spec
#print axioms boundary_zero
#print axioms boundary_strictMono
#print axioms boundary_tendsto_atTop
#print axioms boundary_cell_mass
#print axioms boundary_cell_normalized

end Wariorge.Quantile


/-!
F03-B R01: strict interiority and discrete populations.
The preceding F03-A R02 source is preserved verbatim.
The strict mean inequalities use only endpoint nullity, probability
normalization and bounded support. The subsequent population is an
actual countable sum of Dirac measures, not an abstract list of weights.
-/
namespace Wariorge.QuantilePopulation
open Filter Wariorge.CellMeasure Wariorge.CellResponse Wariorge.Quantile

theorem ae_ne_of_singleton_null (μ : Measure ℝ) (a : ℝ) (ha : μ {a} = 0) :
    ∀ᵐ x ∂μ, x ≠ a := by
  rw [ae_iff]
  have hset : {x : ℝ | ¬ x ≠ a} = {a} := by
    ext x
    simp
  rw [hset]
  exact ha

theorem prob_integral_strict_positive (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ → ℝ) (hi : Integrable f μ) (hp : ∀ᵐ x ∂μ, 0 < f x) :
    0 < ∫ x, f x ∂μ := by
  have hn : 0 ≤ᵐ[μ] f := by
    filter_upwards [hp] with x hx
    exact hx.le
  have hnn := integral_nonneg_of_ae hn
  by_contra! hle
  have he : (∫ x, f x ∂μ) = 0 := le_antisymm hle hnn
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp he
  have hfalse : ∀ᵐ x ∂μ, False := by
    filter_upwards [hp,hz] with x hx heq
    change f x = 0 at heq
    exact (ne_of_gt hx) heq
  have hzero : μ univ = 0 := by simpa [ae_iff] using hfalse
  have hone : μ univ = 1 := measure_univ
  rw [hone] at hzero
  exact one_ne_zero hzero

theorem mean_strict_interior (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (l r : ℝ) (hs : ∀ᵐ x ∂μ, x ∈ Icc l r)
    (hl : μ {l} = 0) (hr : μ {r} = 0) :
    mean μ ∈ Ioo l r := by
  have hi := (bounded_moments_integrable μ l r hs).1
  have hli : Integrable (fun x : ℝ => x-l) μ := hi.sub (integrable_const l)
  have hri : Integrable (fun x : ℝ => r-x) μ := (integrable_const r).sub hi
  have hlpos : ∀ᵐ x ∂μ, 0 < x-l := by
    filter_upwards [hs,ae_ne_of_singleton_null μ l hl] with x hx hne
    exact sub_pos.mpr (lt_of_le_of_ne hx.1 (Ne.symm hne))
  have hrpos : ∀ᵐ x ∂μ, 0 < r-x := by
    filter_upwards [hs,ae_ne_of_singleton_null μ r hr] with x hx hne
    exact sub_pos.mpr (lt_of_le_of_ne hx.2 hne)
  have hL := prob_integral_strict_positive μ (fun x => x-l) hli hlpos
  have hR := prob_integral_strict_positive μ (fun x => r-x) hri hrpos
  have heL : (∫ x, x-l ∂μ) = mean μ-l := by
    rw [integral_sub hi (integrable_const l), prob_integral_const]
    rfl
  have heR : (∫ x, r-x ∂μ) = r-mean μ := by
    rw [integral_sub (integrable_const r) hi, prob_integral_const]
    rfl
  rw [heL] at hL
  rw [heR] at hR
  exact ⟨sub_pos.mp hL,sub_pos.mp hR⟩

theorem density_barycenter_strict (c : DensityCell) :
    mean c.measure ∈ Ioo c.l c.r :=
  mean_strict_interior c.measure c.l c.r (density_measure_support c)
    (density_no_atom c c.l) (density_no_atom c c.r)

def ReciprocalLocal (P : HalfLineDensity) : Prop :=
  ∀ R : ℝ, 0 ≤ R → IntegrableOn (fun x => (P.p x)⁻¹) (Icc 0 R) volume

noncomputable def barycenter (P : HalfLineDensity) (hrec : ReciprocalLocal P)
    (n : ℕ) : ℝ := mean (quantileCell P hrec n).measure

variable (P : HalfLineDensity) (hrec : ReciprocalLocal P)

theorem barycenter_eq_integral (n : ℕ) :
    barycenter P hrec n =
      ∫ x in Icc (boundary P n) (boundary P (n+1)), P.p x*x ∂volume := by
  exact barycenter_formula (quantileCell P hrec n)

theorem barycenter_interlacing (n : ℕ) :
    boundary P n < barycenter P hrec n ∧
      barycenter P hrec n < boundary P (n+1) :=
  density_barycenter_strict (quantileCell P hrec n)

theorem barycenter_positive (n : ℕ) : 0 < barycenter P hrec n :=
  (boundary_spec P n).1.trans_lt (barycenter_interlacing P hrec n).1

theorem barycenter_strictMono : StrictMono (barycenter P hrec) := by
  intro n m hnm
  have hle : n+1 ≤ m := hnm
  have hbound := (boundary_strictMono P).monotone hle
  exact ((barycenter_interlacing P hrec n).2.trans_le hbound).trans
    (barycenter_interlacing P hrec m).1

theorem barycenter_tendsto_atTop :
    Tendsto (barycenter P hrec) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨N,hN⟩ := (tendsto_atTop_atTop.mp (boundary_tendsto_atTop P)) b
  exact ⟨N,fun n hn => (hN n hn).trans (barycenter_interlacing P hrec n).1.le⟩

theorem bounded_index_finite (R : ℝ) :
    {n : ℕ | barycenter P hrec n ≤ R}.Finite := by
  obtain ⟨N,hN⟩ := (tendsto_atTop_atTop.mp (barycenter_tendsto_atTop P hrec)) (R+1)
  apply (Set.finite_lt_nat N).subset
  intro n hn
  change barycenter P hrec n ≤ R at hn
  change n < N
  by_contra! hle
  have hh := hN n hle
  linarith only [hn,hh]

theorem bounded_population_finite (l r : ℝ) :
    (range (barycenter P hrec) ∩ Icc l r).Finite := by
  apply ((bounded_index_finite P hrec r).image (barycenter P hrec)).subset
  intro x hx
  obtain ⟨n,hn⟩ := hx.1
  refine ⟨n,?_,hn⟩
  change barycenter P hrec n ≤ r
  rw [hn]
  exact hx.2.2

-- Radial-to-energy map for a fixed spin row J.
noncomputable def rowEnergy (J : ℝ) (n : ℕ) : ℝ :=
  |J|+(barycenter P hrec n)^2

theorem row_energy_above_threshold (J : ℝ) (n : ℕ) :
    |J| < rowEnergy P hrec J n := by
  have h := barycenter_positive P hrec n
  unfold rowEnergy
  nlinarith only [sq_pos_of_pos h]

theorem row_energy_strictMono (J : ℝ) : StrictMono (rowEnergy P hrec J) := by
  intro n m hnm
  have hlt := barycenter_strictMono P hrec hnm
  have hp := barycenter_positive P hrec n
  have hm := barycenter_positive P hrec m
  have hprod := mul_pos (sub_pos.mpr hlt) (add_pos hm hp)
  unfold rowEnergy
  nlinarith only [hprod]

theorem row_energy_bounded_indices_finite (J R : ℝ) :
    {n : ℕ | rowEnergy P hrec J n ≤ R}.Finite := by
  apply (bounded_index_finite P hrec (max 1 R)).subset
  intro n hn
  change rowEnergy P hrec J n ≤ R at hn
  change barycenter P hrec n ≤ max 1 R
  by_contra! hlt
  have h1 : 1 < barycenter P hrec n := (le_max_left 1 R).trans_lt hlt
  have hR : R < barycenter P hrec n := (le_max_right 1 R).trans_lt hlt
  have hprod := mul_pos (barycenter_positive P hrec n) (sub_pos.mpr h1)
  unfold rowEnergy at hn
  nlinarith only [hn, hR, hprod, abs_nonneg J]

noncomputable def population : Measure ℝ :=
  Measure.sum (fun n : ℕ => Measure.dirac (barycenter P hrec n))

theorem population_atom_one (n : ℕ) :
    population P hrec {barycenter P hrec n} = 1 := by
  classical
  unfold population
  rw [Measure.sum_apply _ (measurableSet_singleton _)]
  rw [tsum_eq_single n]
  · exact Measure.dirac_apply_of_mem (mem_singleton _)
  · intro m hmn
    have he : barycenter P hrec m ≠ barycenter P hrec n :=
      fun he => hmn ((barycenter_strictMono P hrec).injective he)
    rw [Measure.dirac_apply, indicator_of_not_mem]
    exact fun h => he (mem_singleton_iff.mp h)

theorem population_off_range_zero (x : ℝ) (hx : x ∉ range (barycenter P hrec)) :
    population P hrec {x} = 0 := by
  unfold population
  rw [Measure.sum_apply _ (measurableSet_singleton _)]
  have he : (fun n : ℕ => Measure.dirac (barycenter P hrec n) {x}) = fun _ => 0 := by
    funext n
    rw [Measure.dirac_apply, indicator_of_not_mem]
    intro hn
    exact hx ⟨n,mem_singleton_iff.mp hn⟩
  rw [he]
  simp

theorem population_bounded_measure_finite (R : ℝ) :
    population P hrec (Iic R) < ∞ := by
  classical
  let s := (bounded_index_finite P hrec R).toFinset
  have hz : ∀ n : ℕ, n ∉ s → Measure.dirac (barycenter P hrec n) (Iic R) = 0 := by
    intro n hn
    rw [Measure.dirac_apply, indicator_of_not_mem]
    intro hmem
    apply hn
    change n ∈ (bounded_index_finite P hrec R).toFinset
    exact (Set.Finite.mem_toFinset (bounded_index_finite P hrec R)).mpr hmem
  have he : (∑' n : ℕ, Measure.dirac (barycenter P hrec n) (Iic R)) =
      ∑ n ∈ s, Measure.dirac (barycenter P hrec n) (Iic R) :=
    tsum_eq_sum hz
  unfold population
  rw [Measure.sum_apply _ measurableSet_Iic, he]
  have hle : (∑ n ∈ s, Measure.dirac (barycenter P hrec n) (Iic R)) ≤
      ∑ _n ∈ s, (1 : ℝ≥0∞) := by
    apply Finset.sum_le_sum
    intro n hn
    have hh := measure_mono (subset_univ (Iic R)) (μ := Measure.dirac (barycenter P hrec n))
    simpa only [measure_univ] using hh
  have hfinite : (∑ _n ∈ s, (1 : ℝ≥0∞)) < ∞ := by simp
  exact hle.trans_lt hfinite

#print axioms ae_ne_of_singleton_null
#print axioms prob_integral_strict_positive
#print axioms mean_strict_interior
#print axioms density_barycenter_strict
#print axioms barycenter_eq_integral
#print axioms barycenter_interlacing
#print axioms barycenter_positive
#print axioms barycenter_strictMono
#print axioms barycenter_tendsto_atTop
#print axioms bounded_index_finite
#print axioms bounded_population_finite
#print axioms row_energy_above_threshold
#print axioms row_energy_strictMono
#print axioms row_energy_bounded_indices_finite
#print axioms population_atom_one
#print axioms population_off_range_zero
#print axioms population_bounded_measure_finite

end Wariorge.QuantilePopulation


/-!
F03-C R01: reciprocal cell budgets and thermal displacement.
The certified F03-B R02 source is retained verbatim. Finite blocks
of consecutive quantile cells telescope exactly. A common cumulative
upper bound at a coordinate cutoff controls the index of every
omitted cell. The final comparison uses the actual cell measure.
Global budget integration and countable-row tail assembly are subsequent
obligations; the abstract series comparison below isolates their interface.
-/
namespace Wariorge.GlobalCellEstimates
open Filter Wariorge.CellMeasure Wariorge.CellResponse Wariorge.Quantile
  Wariorge.QuantilePopulation Wariorge.ReciprocalWidth
open scoped Interval BigOperators

variable (P : HalfLineDensity) (hrec : ReciprocalLocal P)

noncomputable def cellWidth (n : ℕ) : ℝ :=
  boundary P (n+1) - boundary P n

noncomputable def reciprocalMass (n : ℕ) : ℝ :=
  ∫ x in Icc (boundary P n) (boundary P (n+1)), (P.p x)⁻¹ ∂volume

theorem cellWidth_nonneg (n : ℕ) : 0 ≤ cellWidth P n :=
  sub_nonneg.mpr ((boundary_strictMono P) (Nat.lt_succ_self n)).le

include hrec in
theorem reciprocalMass_ge_width (n : ℕ) :
    (cellWidth P n)^2 ≤ reciprocalMass P n := by
  let c := quantileCell P hrec n
  exact reciprocal_width_le c.l c.r c.ordered c.p c.positive
    c.density_integrable c.reciprocal_integrable c.mass_one

include hrec in
theorem reciprocalMass_nonneg (n : ℕ) : 0 ≤ reciprocalMass P n :=
  (sq_nonneg _).trans (reciprocalMass_ge_width P hrec n)

include hrec in
theorem reciprocal_cumulative_difference (l r : ℝ) (hl : 0 ≤ l)
    (hlr : l ≤ r) :
    cumulative (fun x => (P.p x)⁻¹) r -
      cumulative (fun x => (P.p x)⁻¹) l =
      ∫ x in Icc l r, (P.p x)⁻¹ ∂volume := by
  have h0 : IntervalIntegrable (fun x => (P.p x)⁻¹) volume 0 l :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hl).mpr (hrec l hl)
  have hi : IntegrableOn (fun x => (P.p x)⁻¹) (Icc l r) volume := by
    apply (hrec r (hl.trans hlr)).mono_set
    intro x hx
    exact ⟨hl.trans hx.1,hx.2⟩
  have h1 : IntervalIntegrable (fun x => (P.p x)⁻¹) volume l r :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hlr).mpr hi
  have hadd := intervalIntegral.integral_add_adjacent_intervals h0 h1
  rw [intervalIntegral.integral_of_le hlr, ← integral_Icc_eq_integral_Ioc] at hadd
  change cumulative (fun x => (P.p x)⁻¹) l +
    (∫ x in Icc l r, (P.p x)⁻¹ ∂volume) =
      cumulative (fun x => (P.p x)⁻¹) r at hadd
  linarith only [hadd]

include hrec in
theorem reciprocal_cumulative_mono (l r : ℝ) (hl : 0 ≤ l)
    (hlr : l ≤ r) :
    cumulative (fun x => (P.p x)⁻¹) l ≤
      cumulative (fun x => (P.p x)⁻¹) r := by
  have hpos := local_positive_cell P l r hl hlr
  have hn : ∀ᵐ x ∂(base l r), 0 ≤ (P.p x)⁻¹ := by
    filter_upwards [hpos] with x hx
    exact inv_nonneg.mpr hx.le
  have hi := integral_nonneg_of_ae hn
  have hd := reciprocal_cumulative_difference P hrec l r hl hlr
  change 0 ≤ ∫ x in Icc l r, (P.p x)⁻¹ ∂volume at hi
  linarith only [hd,hi]

include hrec in
theorem reciprocalMass_block (K N : ℕ) :
    (∑ n ∈ Finset.range N, reciprocalMass P (K+n)) =
      cumulative (fun x => (P.p x)⁻¹) (boundary P (K+N)) -
      cumulative (fun x => (P.p x)⁻¹) (boundary P K) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hd := reciprocal_cumulative_difference P hrec
      (boundary P (K+N)) (boundary P (K+N+1))
      (boundary_spec P (K+N)).1
      ((boundary_strictMono P) (Nat.lt_succ_self (K+N))).le
    change cumulative (fun x => (P.p x)⁻¹) (boundary P (K+N+1)) -
      cumulative (fun x => (P.p x)⁻¹) (boundary P (K+N)) =
      reciprocalMass P (K+N) at hd
    rw [← hd]
    rw [show K + (N+1) = K+N+1 by omega]
    ring

include hrec in
theorem squared_width_block_le (K N : ℕ) :
    (∑ n ∈ Finset.range N, (cellWidth P (K+n))^2) ≤
      cumulative (fun x => (P.p x)⁻¹) (boundary P (K+N)) -
      cumulative (fun x => (P.p x)⁻¹) (boundary P K) := by
  calc
    _ ≤ ∑ n ∈ Finset.range N, reciprocalMass P (K+n) := by
      apply Finset.sum_le_sum
      intro n hn
      exact reciprocalMass_ge_width P hrec (K+n)
    _ = _ := reciprocalMass_block P hrec K N

theorem cutoff_precedes_boundary (U : ℝ) (hU : 0 ≤ U) (K : ℕ)
    (hK : cumulative P.p U ≤ (K : ℝ)) : U ≤ boundary P K := by
  by_contra! hlt
  have h := cumulative_strictMonoOn P
    (show boundary P K ∈ Ici (0 : ℝ) from (boundary_spec P K).1)
    (show U ∈ Ici (0 : ℝ) from hU) hlt
  rw [(boundary_spec P K).2] at h
  exact (not_lt_of_ge hK) h

include hrec in
theorem squared_width_tail_budget (U B : ℝ) (hU : 0 ≤ U) (K N : ℕ)
    (hK : cumulative P.p U ≤ (K : ℝ))
    (hB : cumulative (fun x => (P.p x)⁻¹) (boundary P (K+N)) ≤ B) :
    (∑ n ∈ Finset.range N, (cellWidth P (K+n))^2) ≤
      B - cumulative (fun x => (P.p x)⁻¹) U := by
  have h := squared_width_block_le P hrec K N
  have hm := reciprocal_cumulative_mono P hrec U (boundary P K) hU
    (cutoff_precedes_boundary P U hU K hK)
  linarith only [h,hm,hB]

theorem cell_displacement (n : ℕ) (x : ℝ)
    (hx : x ∈ Icc (boundary P n) (boundary P (n+1))) :
    |x-barycenter P hrec n| ≤ cellWidth P n := by
  have hm := barycenter_interlacing P hrec n
  rw [abs_le]
  constructor <;> unfold cellWidth <;> linarith [hx.1,hx.2,hm.1,hm.2]

theorem thermal_square_bound (x m L : ℝ) (hL : 0 ≤ L)
    (h : |x-m| ≤ L) : x^2/2-L^2 ≤ m^2 := by
  have hp : 0 ≤ L - (x-m) := sub_nonneg.mpr ((abs_le.mp h).2)
  have hm : 0 ≤ L + (x-m) := by linarith [(abs_le.mp h).1]
  have hprod := mul_nonneg hp hm
  nlinarith only [hprod,sq_nonneg (x-2*m)]

theorem thermal_weight_bound (J β x m L : ℝ) (hβ : 0 ≤ β)
    (hL : 0 ≤ L) (h : |x-m| ≤ L) :
    Real.exp (-β*(|J|+m^2)) ≤
      Real.exp (β*L^2) * Real.exp (-(β/2)*(|J|+x^2)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hs := thermal_square_bound x m L hL h
  have h1 := mul_nonneg hβ (sub_nonneg.mpr hs)
  have h2 := mul_nonneg hβ (abs_nonneg J)
  nlinarith only [h1,h2]

theorem thermal_cell_average (J β L : ℝ) (hβ : 0 ≤ β)
    (hL : 0 ≤ L) (n : ℕ) (hw : cellWidth P n ≤ L) :
    Real.exp (-β*rowEnergy P hrec J n) ≤
      Real.exp (β*L^2) *
        (∫ x, Real.exp (-(β/2)*(|J|+x^2)) ∂(quantileCell P hrec n).measure) := by
  let c := quantileCell P hrec n
  haveI : IsProbabilityMeasure c.measure := density_measure_probability c
  let f : ℝ → ℝ := fun x => Real.exp (-(β/2)*(|J|+x^2))
  have hf : Continuous f := by
    unfold f
    fun_prop
  have hi : Integrable f c.measure := by
    refine Integrable.of_mem_Icc 0 1 hf.aemeasurable ?_
    filter_upwards [] with x
    change f x ∈ Icc (0 : ℝ) 1
    refine ⟨(Real.exp_pos _).le,?_⟩
    change Real.exp (-(β/2)*(|J|+x^2)) ≤ 1
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (add_nonneg (abs_nonneg _) (sq_nonneg _))
  have hle : ∀ᵐ x ∂c.measure,
      Real.exp (-β*rowEnergy P hrec J n) ≤ Real.exp (β*L^2)*f x := by
    filter_upwards [density_measure_support c] with x hx
    have hd := (cell_displacement P hrec n x hx).trans hw
    exact thermal_weight_bound J β x (barycenter P hrec n) L hβ hL hd
  have hh := integral_mono_ae (integrable_const _) (hi.const_mul _) hle
  rw [prob_integral_const, integral_const_mul] at hh
  exact hh

-- Countable-row/cell series comparison, once the actual reciprocal budget
-- or thermal majorant has been proved summable.
theorem response_abs_summable {ι : Type*} (a budget : ι → ℝ)
    (hb : Summable budget) (h : ∀ i, |a i| ≤ budget i) :
    Summable (fun i => |a i|) :=
  Summable.of_nonneg_of_le (fun i => abs_nonneg _) h hb

theorem response_total_bound {ι : Type*} (a budget : ι → ℝ)
    (hb : Summable budget) (h : ∀ i, |a i| ≤ budget i) :
    (∑' i, |a i|) ≤ ∑' i, budget i :=
  (response_abs_summable a budget hb h).tsum_le_tsum h hb

#print axioms cellWidth_nonneg
#print axioms reciprocalMass_ge_width
#print axioms reciprocalMass_nonneg
#print axioms reciprocal_cumulative_difference
#print axioms reciprocal_cumulative_mono
#print axioms reciprocalMass_block
#print axioms squared_width_block_le
#print axioms cutoff_precedes_boundary
#print axioms squared_width_tail_budget
#print axioms cell_displacement
#print axioms thermal_square_bound
#print axioms thermal_weight_bound
#print axioms thermal_cell_average
#print axioms response_abs_summable
#print axioms response_total_bound

end Wariorge.GlobalCellEstimates


/-!
F03-D R01: actual infinite cell integrals, coordinate tail domination,
and countable row assembly. The certified F03-C R02 prefix is unchanged.
All global integrability, envelope and thermal hypotheses are explicit.
No assumption of summability of the discrete population is made.
-/
namespace Wariorge.InfiniteCellAssembly
open Filter Wariorge.CellMeasure Wariorge.CellResponse Wariorge.Quantile
  Wariorge.QuantilePopulation Wariorge.GlobalCellEstimates
open scoped Interval BigOperators

variable (P : HalfLineDensity) (hrec : ReciprocalLocal P)

-- Open-left cells are disjoint; the omitted endpoint has zero volume.
def cellSet (K n : ℕ) : Set ℝ :=
  Ioc (boundary P (K+n)) (boundary P (K+n+1))

theorem cellSet_measurable (K n : ℕ) : MeasurableSet (cellSet P K n) :=
  measurableSet_Ioc

theorem cellSet_disjoint (K : ℕ) : Pairwise (fun n m : ℕ => Disjoint (cellSet P K n) (cellSet P K m)) := by
  intro n m hne
  apply Set.disjoint_left.mpr
  intro x hx hy
  change boundary P (K+n) < x ∧ x ≤ boundary P (K+n+1) at hx
  change boundary P (K+m) < x ∧ x ≤ boundary P (K+m+1) at hy
  rcases lt_or_gt_of_ne hne with h | h
  · have hle : K+n+1 ≤ K+m := by omega
    exact (not_lt_of_ge (hx.2.trans ((boundary_strictMono P).monotone hle))) hy.1
  · have hle : K+m+1 ≤ K+n := by omega
    exact (not_lt_of_ge (hy.2.trans ((boundary_strictMono P).monotone hle))) hx.1

theorem cellSet_union (K : ℕ) : (⋃ n : ℕ, cellSet P K n) = Ioi (boundary P K) := by
  ext x
  constructor
  · intro hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    change boundary P (K+n) < x ∧ x ≤ boundary P (K+n+1) at hn
    exact ((boundary_strictMono P).monotone (by omega : K ≤ K+n)).trans_lt hn.1
  · intro hx
    change boundary P K < x at hx
    have hex : ∃ n : ℕ, x ≤ boundary P (K+n) := by
      obtain ⟨N,hN⟩ := (tendsto_atTop_atTop.mp (boundary_tendsto_atTop P)) x
      exact ⟨N,hN (K+N) (by omega)⟩
    let n := Nat.find hex
    have hn : x ≤ boundary P (K+n) := Nat.find_spec hex
    have hn0 : n ≠ 0 := by
      intro he
      rw [he, Nat.add_zero] at hn
      exact (not_le_of_gt hx) hn
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hmin : ¬ x ≤ boundary P (K+m) := by
      apply Nat.find_min hex
      change m < n
      omega
    apply mem_iUnion.mpr
    refine ⟨m,?_⟩
    change boundary P (K+m) < x ∧ x ≤ boundary P (K+m+1)
    refine ⟨lt_of_not_ge hmin,?_⟩
    rw [hm] at hn
    simpa only [Nat.add_assoc, Nat.succ_eq_add_one] using hn

-- A reusable monotonicity lemma for nonnegative integrands on nested sets.
theorem integral_subset_nonneg (f : ℝ → ℝ) (s t : Set ℝ)
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t)
    (hi : IntegrableOn f t volume) (hn : ∀ᵐ x ∂((volume : Measure ℝ).restrict t), 0 ≤ f x) :
    (∫ x in s, f x ∂volume) ≤ ∫ x in t, f x ∂volume := by
  have hle : (volume : Measure ℝ).restrict s ≤ volume.restrict t :=
    Measure.restrict_mono hst le_rfl
  have hsi : IntegrableOn f s volume := hi.mono_set hst
  have hsi' : Integrable (s.indicator f) (volume : Measure ℝ) :=
    (integrable_indicator_iff hs).mpr hsi
  have hti' : Integrable (t.indicator f) (volume : Measure ℝ) :=
    (integrable_indicator_iff ht).mpr hi
  have hn' : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ t → 0 ≤ f x :=
    (ae_restrict_iff' ht).mp hn
  have hpoint : ∀ᵐ x ∂(volume : Measure ℝ), s.indicator f x ≤ t.indicator f x := by
    filter_upwards [hn'] with x hx
    by_cases hxs : x ∈ s
    · rw [indicator_of_mem hxs, indicator_of_mem (hst hxs)]
    · rw [indicator_of_not_mem hxs]
      by_cases hxt : x ∈ t
      · rw [indicator_of_mem hxt]
        exact hx hxt
      · rw [indicator_of_not_mem hxt]
  have hh := integral_mono_ae hsi' hti' hpoint
  rw [integral_indicator hs, integral_indicator ht] at hh
  exact hh

set_option maxHeartbeats 800000 in
theorem cell_integral_exact (f : ℝ → ℝ) (K : ℕ)
    (hi : IntegrableOn f (Ioi (boundary P K)) volume) :
    (∑' n : ℕ, ∫ x in Icc (boundary P (K+n)) (boundary P (K+n+1)), f x ∂volume) =
      ∫ x in Ioi (boundary P K), f x ∂volume := by
  have hu : IntegrableOn f (⋃ n : ℕ, cellSet P K n) volume := by
    rw [cellSet_union P K]
    exact hi
  have he : (∫ x in ⋃ n : ℕ, cellSet P K n, f x ∂volume) =
      ∑' n : ℕ, ∫ x in cellSet P K n, f x ∂volume := by
    first
    | exact integral_iUnion (cellSet_measurable P K) (cellSet_disjoint P K) hu
    | exact integral_iUnion (cellSet_disjoint P K) (cellSet_measurable P K) hu
    | exact integral_iUnion (f := f) (μ := volume) (cellSet_measurable P K) (cellSet_disjoint P K) hu
  rw [cellSet_union P K] at he
  rw [he]
  apply tsum_congr
  intro n
  exact integral_Icc_eq_integral_Ioc

-- Nonnegative finite sums with a uniform upper bound are summable.
theorem summable_from_finite_bound {ι : Type*} (a : ι → ℝ) (B : ℝ)
    (ha : ∀ i, 0 ≤ a i)
    (hB : ∀ s : Finset ι, (∑ i ∈ s, a i) ≤ B) : Summable a := by
  first
  | exact summable_of_sum_le ha hB
  | exact summable_of_sum_le ha B hB
  | exact?

theorem summable_from_range_bound (a : ℕ → ℝ) (B : ℝ)
    (ha : ∀ n, 0 ≤ a n)
    (hB : ∀ N, (∑ n ∈ Finset.range N, a n) ≤ B) : Summable a := by
  classical
  apply summable_from_finite_bound a B ha
  intro s
  let N := s.sup id + 1
  have hs : s ⊆ Finset.range N := by
    intro n hn
    apply Finset.mem_range.mpr
    have h := Finset.le_sup (f := id) hn
    change n ≤ s.sup id at h
    dsimp [N]
    omega
  exact (Finset.sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => ha n)).trans (hB N)

-- Arbitrary weighted cell integrals telescope over a finite block.
theorem weighted_block (f : ℝ → ℝ) (K N : ℕ)
    (hi : ∀ R : ℝ, 0 ≤ R → IntegrableOn f (Icc 0 R) volume) :
    (∑ n ∈ Finset.range N,
      ∫ x in Icc (boundary P (K+n)) (boundary P (K+n+1)), f x ∂volume) =
      ∫ x in Icc (boundary P K) (boundary P (K+N)), f x ∂volume := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hl : boundary P K ≤ boundary P (K+N) :=
      (boundary_strictMono P).monotone (by omega)
    have hr : boundary P (K+N) ≤ boundary P (K+N+1) :=
      (boundary_strictMono P).monotone (by omega)
    have hlocal (l r : ℝ) (h0 : 0 ≤ l) (hlr : l ≤ r) :
        IntervalIntegrable f volume l r := by
      apply (intervalIntegrable_iff_integrableOn_Icc_of_le hlr).mpr
      apply (hi r (h0.trans hlr)).mono_set
      intro x hx
      exact ⟨h0.trans hx.1,hx.2⟩
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hlocal _ _ (boundary_spec P K).1 hl)
      (hlocal _ _ (boundary_spec P (K+N)).1 hr)
    rw [intervalIntegral.integral_of_le hl, intervalIntegral.integral_of_le hr,
      intervalIntegral.integral_of_le (hl.trans hr)] at hadd
    rw [← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
      ← integral_Icc_eq_integral_Ioc] at hadd
    rw [show K+(N+1) = K+N+1 by omega]
    exact hadd

theorem weighted_cells_summable (f : ℝ → ℝ) (K : ℕ)
    (hi : IntegrableOn f (Ici 0) volume)
    (hn : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ici 0)), 0 ≤ f x) :
    Summable (fun n : ℕ =>
      ∫ x in Icc (boundary P (K+n)) (boundary P (K+n+1)), f x ∂volume) := by
  have hsub (l r : ℝ) (hl : 0 ≤ l) : Icc l r ⊆ Ici (0 : ℝ) :=
    fun x hx => hl.trans hx.1
  have hpos (l r : ℝ) (hl : 0 ≤ l) :
      ∀ᵐ x ∂((volume : Measure ℝ).restrict (Icc l r)), 0 ≤ f x :=
    ae_mono (Measure.restrict_mono (hsub l r hl) le_rfl) hn
  apply summable_from_range_bound _
    (∫ x in Ici (0 : ℝ), f x ∂volume)
  · intro n
    exact integral_nonneg_of_ae (hpos _ _ (boundary_spec P (K+n)).1)
  · intro N
    rw [weighted_block P f K N (fun R hR => hi.mono_set (hsub 0 R le_rfl))]
    exact integral_subset_nonneg f _ _ measurableSet_Icc measurableSet_Ici
      (hsub _ _ (boundary_spec P K).1) hi hn

theorem reciprocal_series_exact (K : ℕ)
    (hi : IntegrableOn (fun x => (P.p x)⁻¹) (Ici 0) volume) :
    (∑' n : ℕ, reciprocalMass P (K+n)) =
      ∫ x in Ioi (boundary P K), (P.p x)⁻¹ ∂volume := by
  apply cell_integral_exact P (fun x => (P.p x)⁻¹) K
  apply hi.mono_set
  intro x hx
  exact (boundary_spec P K).1.trans hx.le

theorem reciprocal_series_summable (K : ℕ)
    (hi : IntegrableOn (fun x => (P.p x)⁻¹) (Ici 0) volume)
    (hn : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ici 0)), 0 ≤ (P.p x)⁻¹) :
    Summable (fun n => reciprocalMass P (K+n)) :=
  weighted_cells_summable P (fun x => (P.p x)⁻¹) K hi hn

include hrec in
theorem width_series_summable (K : ℕ)
    (hi : IntegrableOn (fun x => (P.p x)⁻¹) (Ici 0) volume)
    (hn : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ici 0)), 0 ≤ (P.p x)⁻¹) :
    Summable (fun n => (cellWidth P (K+n))^2) :=
  Summable.of_nonneg_of_le (fun n => sq_nonneg _)
    (fun n => reciprocalMass_ge_width P hrec (K+n))
    (reciprocal_series_summable P K hi hn)

include hrec in
theorem width_series_bound (K : ℕ)
    (hi : IntegrableOn (fun x => (P.p x)⁻¹) (Ici 0) volume)
    (hn : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ici 0)), 0 ≤ (P.p x)⁻¹) :
    (∑' n, (cellWidth P (K+n))^2) ≤
      ∫ x in Ioi (boundary P K), (P.p x)⁻¹ ∂volume := by
  rw [← reciprocal_series_exact P K hi]
  exact (width_series_summable P hrec K hi hn).tsum_le_tsum
    (fun n => reciprocalMass_ge_width P hrec (K+n))
    (reciprocal_series_summable P K hi hn)

-- A common measurable nonnegative reciprocal envelope, independent of p.
theorem reciprocal_envelope_integrable (g : ℝ → ℝ)
    (hp : Measurable P.p) (hg : IntegrableOn g (Ici 0) volume)
    (h : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ici 0)), 0 ≤ (P.p x)⁻¹ ∧ (P.p x)⁻¹ ≤ g x) :
    IntegrableOn (fun x => (P.p x)⁻¹) (Ici 0) volume := by
  apply hg.mono' hp.inv.aestronglyMeasurable
  filter_upwards [h] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
  exact hx.2

include hrec in
theorem width_uniform_coordinate_tail (g : ℝ → ℝ) (hp : Measurable P.p)
    (hg : IntegrableOn g (Ici 0) volume)
    (h : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ici 0)), 0 ≤ (P.p x)⁻¹ ∧ (P.p x)⁻¹ ≤ g x)
    (U : ℝ) (hU : 0 ≤ U) (K : ℕ) (hK : cumulative P.p U ≤ (K : ℝ)) :
    (∑' n, (cellWidth P (K+n))^2) ≤ ∫ x in Ioi U, g x ∂volume := by
  have hi := reciprocal_envelope_integrable P g hp hg h
  have hn : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ici 0)), 0 ≤ (P.p x)⁻¹ := by
    filter_upwards [h] with x hx
    exact hx.1
  have hs : Ioi (boundary P K) ⊆ Ioi U :=
    fun x hx => (cutoff_precedes_boundary P U hU K hK).trans_lt hx
  have ht : Ioi U ⊆ Ici (0 : ℝ) := fun x hx => hU.trans hx.le
  have hle : (volume : Measure ℝ).restrict (Ioi (boundary P K)) ≤ volume.restrict (Ici 0) :=
    Measure.restrict_mono (hs.trans ht) le_rfl
  have hc : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ioi (boundary P K))), (P.p x)⁻¹ ≤ g x := by
    filter_upwards [ae_mono hle h] with x hx
    exact hx.2
  have hm := integral_mono_ae (hi.mono_set (hs.trans ht)) (hg.mono_set (hs.trans ht)) hc
  have hg0 : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ioi U)), 0 ≤ g x := by
    filter_upwards [ae_mono (Measure.restrict_mono ht le_rfl) h] with x hx
    exact hx.1.trans hx.2
  exact (width_series_bound P hrec K hi hn).trans
    (hm.trans (integral_subset_nonneg g _ _ measurableSet_Ioi measurableSet_Ioi hs (hg.mono_set ht) hg0))

-- Upper density gives one common index cutoff for every admissible p.
theorem cumulative_upper_envelope (q : ℝ → ℝ) (U : ℝ) (hU : 0 ≤ U)
    (hq : IntegrableOn q (Icc 0 U) volume)
    (h : ∀ᵐ x ∂(base 0 U), P.p x ≤ q x) :
    cumulative P.p U ≤ ∫ x in Icc 0 U, q x ∂volume := by
  rw [cumulative_eq_closed P.p U hU]
  exact integral_mono_ae (P.local_integrable U hU) hq h

-- Thermal sum within an actual row: continuous half-temperature
-- integrability is sufficient, not discrete summability.
theorem thermal_row_summable (J β L : ℝ) (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (hw : ∀ n, cellWidth P n ≤ L)
    (hi : IntegrableOn (fun x => P.p x * Real.exp (-(β/2)*(|J|+x^2))) (Ici 0) volume)
    (hn : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ici 0)), 0 ≤ P.p x) :
    Summable (fun n => Real.exp (-β*rowEnergy P hrec J n)) := by
  let f : ℝ → ℝ := fun x => P.p x * Real.exp (-(β/2)*(|J|+x^2))
  have hf : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ici 0)), 0 ≤ f x := by
    filter_upwards [hn] with x hx
    exact mul_nonneg hx (Real.exp_pos _).le
  have hs := weighted_cells_summable P f 0 hi hf
  have hs' : Summable (fun n : ℕ => Real.exp (β*L^2) *
      ∫ x in Icc (boundary P n) (boundary P (n+1)), f x ∂volume) := by
    have h' := hs.mul_left (Real.exp (β*L^2))
    simpa only [Nat.zero_add] using h'
  apply Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) _ hs'
  intro n
  have h := thermal_cell_average P hrec J β L hβ hL n (hw n)
  rw [density_integral] at h
  exact h

theorem thermal_row_bound (J β L : ℝ) (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (hw : ∀ n, cellWidth P n ≤ L)
    (hi : IntegrableOn (fun x => P.p x * Real.exp (-(β/2)*(|J|+x^2))) (Ici 0) volume)
    (hn : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ici 0)), 0 ≤ P.p x) :
    (∑' n, Real.exp (-β*rowEnergy P hrec J n)) ≤
      Real.exp (β*L^2) * ∫ x in Ioi (0 : ℝ),
        P.p x * Real.exp (-(β/2)*(|J|+x^2)) ∂volume := by
  let f : ℝ → ℝ := fun x => P.p x * Real.exp (-(β/2)*(|J|+x^2))
  have hf : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ici 0)), 0 ≤ f x := by
    filter_upwards [hn] with x hx
    exact mul_nonneg hx (Real.exp_pos _).le
  have hs := weighted_cells_summable P f 0 hi hf
  have hs0 : Summable (fun n : ℕ =>
      ∫ x in Icc (boundary P n) (boundary P (n+1)), f x ∂volume) := by
    simpa only [Nat.zero_add] using hs
  have hs' := hs0.mul_left (Real.exp (β*L^2))
  have hsum := (thermal_row_summable P hrec J β L hβ hL hw hi hn).tsum_le_tsum
    (show ∀ n, Real.exp (-β*rowEnergy P hrec J n) ≤
      Real.exp (β*L^2) * ∫ x in Icc (boundary P n) (boundary P (n+1)), f x ∂volume from by
        intro n
        have h := thermal_cell_average P hrec J β L hβ hL n (hw n)
        rw [density_integral] at h
        exact h) hs'
  rw [tsum_mul_left] at hsum
  have hsub : Ioi (boundary P 0) ⊆ Ici (0 : ℝ) := by
    rw [boundary_zero P]
    intro x hx
    exact (show (0 : ℝ) < x from hx).le
  have he := cell_integral_exact P f 0 (hi.mono_set hsub)
  rw [boundary_zero P] at he
  simp only [Nat.zero_add] at he
  rw [he] at hsum
  exact hsum

-- Countable spin rows: a finite set of pairs is contained in its
-- rectangular hull. This avoids assuming any Fubini identity.
theorem pair_finite_bound {ι κ : Type*} (a : ι → κ → ℝ) (B : ι → ℝ)
    (ha : ∀ i k, 0 ≤ a i k)
    (hrow : ∀ i (s : Finset κ), (∑ k ∈ s, a i k) ≤ B i)
    (hB : Summable B) (hB0 : ∀ i, 0 ≤ B i)
    (s : Finset (ι × κ)) :
    (∑ z ∈ s, a z.1 z.2) ≤ ∑' i, B i := by
  classical
  let I := s.image Prod.fst
  let K := s.image Prod.snd
  have hsub : s ⊆ I ×ˢ K := by
    intro z hz
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_image.mpr ⟨z,hz,rfl⟩, Finset.mem_image.mpr ⟨z,hz,rfl⟩⟩
  calc
    _ ≤ ∑ z ∈ I ×ˢ K, a z.1 z.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => ha z.1 z.2)
    _ = ∑ i ∈ I, ∑ k ∈ K, a i k := by rw [Finset.sum_product]
    _ ≤ ∑ i ∈ I, B i := Finset.sum_le_sum (fun i _ => hrow i K)
    _ ≤ ∑' i, B i := hB.sum_le_tsum I (fun i _ => hB0 i)

theorem pair_summable_and_bound {ι κ : Type*} (a : ι → κ → ℝ) (B : ι → ℝ)
    (ha : ∀ i k, 0 ≤ a i k)
    (hrow : ∀ i (s : Finset κ), (∑ k ∈ s, a i k) ≤ B i)
    (hB : Summable B) (hB0 : ∀ i, 0 ≤ B i) :
    Summable (fun z : ι × κ => a z.1 z.2) ∧
      (∑' z : ι × κ, a z.1 z.2) ≤ ∑' i, B i := by
  have hs := summable_from_finite_bound (fun z : ι × κ => a z.1 z.2) (∑' i, B i)
    (fun z => ha z.1 z.2) (pair_finite_bound a B ha hrow hB hB0)
  refine ⟨hs,?_⟩
  apply le_of_tendsto hs.hasSum
  exact Filter.Eventually.of_forall (pair_finite_bound a B ha hrow hB hB0)

-- The same bound for arbitrary omitted cells, with row budgets reduced
-- on the finitely many retained rows. The row budgets can be coordinate
-- tail integrals supplied by width_uniform_coordinate_tail.
theorem pair_uniform_omitted_bound {ι κ : Type*} (a : ι → κ → ℝ)
    (keep : ι → κ → Prop) [∀ i k, Decidable (keep i k)] (B : ι → ℝ)
    (ha : ∀ i k, 0 ≤ a i k)
    (hrow : ∀ i (s : Finset κ),
      (∑ k ∈ s, if keep i k then 0 else a i k) ≤ B i)
    (hB : Summable B) (hB0 : ∀ i, 0 ≤ B i) :
    Summable (fun z : ι × κ => if keep z.1 z.2 then 0 else a z.1 z.2) ∧
      (∑' z : ι × κ, if keep z.1 z.2 then 0 else a z.1 z.2) ≤ ∑' i, B i := by
  apply pair_summable_and_bound (fun i k => if keep i k then 0 else a i k) B
    (fun i k => by
      change 0 ≤ (if keep i k then 0 else a i k)
      by_cases hk : keep i k
      · simp [hk]
      · simp [hk, ha i k]) hrow hB hB0

#print axioms cellSet_measurable
#print axioms cellSet_disjoint
#print axioms cellSet_union
#print axioms integral_subset_nonneg
#print axioms cell_integral_exact
#print axioms summable_from_finite_bound
#print axioms summable_from_range_bound
#print axioms weighted_block
#print axioms weighted_cells_summable
#print axioms reciprocal_series_exact
#print axioms reciprocal_series_summable
#print axioms width_series_summable
#print axioms width_series_bound
#print axioms reciprocal_envelope_integrable
#print axioms width_uniform_coordinate_tail
#print axioms cumulative_upper_envelope
#print axioms thermal_row_summable
#print axioms thermal_row_bound
#print axioms pair_finite_bound
#print axioms pair_summable_and_bound
#print axioms pair_uniform_omitted_bound

end Wariorge.InfiniteCellAssembly


/-!
F03-E R01: common finite retention, actual signed response, thermal
populations. All previous certified declarations are preserved verbatim.
The reference partition used to select coordinate cutoffs is fixed, not
a partition belonging to the varying provisional density.
-/
namespace Wariorge.UniformGlobalResponse
open Filter Wariorge.CellMeasure Wariorge.CellTaylor Wariorge.CellResponse
  Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.GlobalCellEstimates
  Wariorge.InfiniteCellAssembly
open scoped Interval BigOperators Topology

theorem envelope_tail_small (P : HalfLineDensity) (g : ℝ → ℝ)
    (hg : IntegrableOn g (Ici 0) volume)
    (hg0 : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ici 0)), 0 ≤ g x)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ U : ℝ, 0 ≤ U ∧ (∫ x in Ioi U, g x ∂volume) < ε := by
  let a : ℕ → ℝ := fun n =>
    ∫ x in Icc (boundary P n) (boundary P (n+1)), g x ∂volume
  have ht := tendsto_sum_nat_add a
  have hev := (Metric.tendsto_nhds.mp ht) ε hε
  obtain ⟨K,hK⟩ := eventually_atTop.mp hev
  have hh := hK K le_rfl
  rw [Real.dist_eq, sub_zero] at hh
  have he : (∑' n : ℕ, a (n+K)) =
      ∫ x in Ioi (boundary P K), g x ∂volume := by
    have hs : Ioi (boundary P K) ⊆ Ici (0 : ℝ) :=
      fun x hx => (boundary_spec P K).1.trans hx.le
    have h := cell_integral_exact P g K (hg.mono_set hs)
    simpa only [a, Nat.add_comm K] using h
  rw [he] at hh
  exact ⟨boundary P K,(boundary_spec P K).1,(abs_lt.mp hh).2⟩

-- The masked sum is the shifted tail, since the first K terms vanish.
theorem masked_row_bound (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hs : Summable a) (K : ℕ) (S : Finset ℕ) :
    (∑ n ∈ S, if n < K then 0 else a n) ≤ ∑' n, a (K+n) := by
  let b : ℕ → ℝ := fun n => if n < K then 0 else a n
  have hb0 : ∀ n, 0 ≤ b n := by
    intro n
    by_cases h : n < K <;> simp [b,h,ha n]
  have hba : ∀ n, b n ≤ a n := by
    intro n
    by_cases h : n < K <;> simp [b,h,ha n]
  have hb := Summable.of_nonneg_of_le hb0 hba hs
  have hz : (∑ n ∈ Finset.range K, b n) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    simp [b, Finset.mem_range.mp hn]
  have hsplit := hb.sum_add_tsum_nat_add K
  rw [hz,zero_add] at hsplit
  have he : (∑' n, b (n+K)) = ∑' n, a (K+n) := by
    apply tsum_congr
    intro n
    have hn : ¬ n+K < K := by omega
    rw [show b (n+K) = a (n+K) by simp only [b,if_neg hn], Nat.add_comm n K]
  rw [he] at hsplit
  exact (hb.sum_le_tsum S (fun n _ => hb0 n)).trans_eq hsplit.symm

-- Uniform finite retention for a family of nonnegative arrays.
-- Row cutoffs are allowed to depend on the row but never on the family
-- parameter. All sums, including the masked sum, are genuinely summable.

theorem uniform_finite_retention {ι α : Type*} [DecidableEq ι]
    (a : α → ι → ℕ → ℝ) (B : ι → ℝ)
    (ha : ∀ v i n, 0 ≤ a v i n) (hB0 : ∀ i, 0 ≤ B i)
    (hB : Summable B)
    (hs : ∀ v i, Summable (a v i))
    (hrow : ∀ v i, (∑' n, a v i n) ≤ B i)
    (htail : ∀ (i : ι) (δ : ℝ), 0 < δ →
      ∃ K : ℕ, ∀ v, (∑' n, a v i (K+n)) ≤ δ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (I : Finset ι) (K : ι → ℕ), ∀ v,
      Summable (fun z : ι × ℕ => if z.1 ∈ I ∧ z.2 < K z.1 then 0 else a v z.1 z.2) ∧
      (∑' z : ι × ℕ, if z.1 ∈ I ∧ z.2 < K z.1 then 0 else a v z.1 z.2) < ε := by
  classical
  have ht : Tendsto (fun I : Finset ι => ∑ i ∈ I, B i) atTop (𝓝 (∑' i, B i)) := hB.hasSum
  obtain ⟨I,hI⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp ht) (ε/2) (by linarith))
  have hI' := hI I le_rfl
  rw [Real.dist_eq] at hI'
  have hmiss : (∑' i, B i) - (∑ i ∈ I, B i) < ε/2 := by
    linarith [(abs_lt.mp hI').1]
  let δ : ℝ := ε / (2*((I.card : ℝ)+1))
  have hden : 0 < 2*((I.card : ℝ)+1) := by positivity
  have hδ : 0 < δ := div_pos hε hden
  have hcard : (I.card : ℝ)*δ ≤ ε/2 := by
    have hmul : δ*(2*((I.card : ℝ)+1)) = ε :=
      div_mul_cancel₀ ε (ne_of_gt hden)
    nlinarith only [hmul,hδ]
  choose K hK using fun i => htail i δ hδ
  let D : ι → ℝ := fun i => if i ∈ I then min (B i) δ else B i
  have hD0 : ∀ i, 0 ≤ D i := by
    intro i
    by_cases hi : i ∈ I
    · simp [D,hi,le_min,hB0 i,hδ.le]
    · simp [D,hi,hB0 i]
  have hDB : ∀ i, D i ≤ B i := by
    intro i
    by_cases hi : i ∈ I
    · simp [D,hi,min_le_left]
    · simp [D,hi]
  have hD := Summable.of_nonneg_of_le hD0 hDB hB
  have hDsmall : (∑' i, D i) ≤ (I.card : ℝ)*δ +
      ((∑' i, B i) - ∑ i ∈ I, B i) := by
    apply le_of_tendsto hD.hasSum
    apply Filter.Eventually.of_forall
    intro S
    have hsplit := Finset.sum_filter_add_sum_filter_not S (fun i => i ∈ I) D
    have hin : (∑ i ∈ S.filter (fun i => i ∈ I), D i) ≤ (I.card : ℝ)*δ := by
      calc
        _ ≤ ∑ i ∈ I, D i :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun i hi => (Finset.mem_filter.mp hi).2) (fun i _ _ => hD0 i)
        _ ≤ ∑ _i ∈ I, δ := by
          apply Finset.sum_le_sum
          intro i hi
          simp [D,hi,min_le_right]
        _ = _ := by simp
    let T := S.filter (fun i => i ∉ I)
    have hd : Disjoint I T := by
      apply Finset.disjoint_left.mpr
      intro i hi ht
      exact (Finset.mem_filter.mp ht).2 hi
    have hsum := hB.sum_le_tsum (I ∪ T) (fun i _ => hB0 i)
    rw [Finset.sum_union hd] at hsum
    have hout : (∑ i ∈ T, D i) = ∑ i ∈ T, B i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [D,(Finset.mem_filter.mp hi).2]
    change (∑ i ∈ S.filter (fun i => i ∈ I), D i) +
      (∑ i ∈ T, D i) = ∑ i ∈ S, D i at hsplit
    linarith only [hsplit,hin,hout,hsum]
  refine ⟨I,K,?_⟩
  intro v
  have hmasked : ∀ i (S : Finset ℕ),
      (∑ n ∈ S, if i ∈ I ∧ n < K i then 0 else a v i n) ≤ D i := by
    intro i S
    have hfull : (∑ n ∈ S, if i ∈ I ∧ n < K i then 0 else a v i n) ≤ B i := by
      calc
        _ ≤ ∑ n ∈ S, a v i n := by
          apply Finset.sum_le_sum
          intro n hn
          by_cases h : i ∈ I ∧ n < K i <;> simp [h,ha v i n]
        _ ≤ ∑' n, a v i n := (hs v i).sum_le_tsum S (fun n _ => ha v i n)
        _ ≤ B i := hrow v i
    by_cases hi : i ∈ I
    · have hDi : D i = min (B i) δ := by simp [D,hi]
      rw [hDi]
      apply le_min hfull
      have hh := masked_row_bound (a v i) (ha v i) (hs v i) (K i) S
      simpa only [hi,true_and] using hh.trans (hK i v)
    · simpa only [D,if_neg hi] using hfull
  obtain ⟨hm,hmb⟩ := pair_uniform_omitted_bound (a v)
    (fun i n => i ∈ I ∧ n < K i) D (ha v) hmasked hD hD0
  exact ⟨hm,lt_of_le_of_lt (hmb.trans hDsmall) (by linarith only [hcard,hmiss])⟩

-- Common upper density q and reciprocal envelope g; the reference
-- quantile partition is used only as an exhaustion of coordinate space.
structure DensityBand (ι α : Type*) where
  p : α → ι → HalfLineDensity
  local_rec : ∀ v i, ReciprocalLocal (p v i)
  ref : ι → HalfLineDensity
  g : ι → ℝ → ℝ
  q : ι → ℝ → ℝ
  measurable_p : ∀ v i, Measurable (p v i).p
  reciprocal_integrable : ∀ i, IntegrableOn (g i) (Ici 0) volume
  reciprocal_nonnegative : ∀ i, ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ici 0)), 0 ≤ g i x
  reciprocal_envelope : ∀ v i, ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ici 0)),
    0 ≤ ((p v i).p x)⁻¹ ∧ ((p v i).p x)⁻¹ ≤ g i x
  upper_local : ∀ i R, 0 ≤ R → IntegrableOn (q i) (Icc 0 R) volume
  upper_envelope : ∀ v i, ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ici 0)),
    0 ≤ (p v i).p x ∧ (p v i).p x ≤ q i x
  budget_summable : Summable (fun i => ∫ x in Ioi (0 : ℝ), g i x ∂volume)

variable {ι α : Type*} (A : DensityBand ι α)

noncomputable def budget (i : ι) : ℝ :=
  ∫ x in Ioi (0 : ℝ), A.g i x ∂volume

noncomputable def widths (v : α) (i : ι) (n : ℕ) : ℝ :=
  (cellWidth (A.p v i) n)^2

theorem budget_nonneg (i : ι) : 0 ≤ budget A i := by
  have hsub : Ioi (0 : ℝ) ⊆ Ici (0 : ℝ) := fun x hx => (show (0 : ℝ) < x from hx).le
  exact integral_nonneg_of_ae (ae_mono (Measure.restrict_mono hsub le_rfl)
    (A.reciprocal_nonnegative i))

theorem widths_row_summable (v : α) (i : ι) : Summable (widths A v i) := by
  have hi := reciprocal_envelope_integrable (A.p v i) (A.g i)
    (A.measurable_p v i) (A.reciprocal_integrable i) (A.reciprocal_envelope v i)
  have hn : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ici 0)), 0 ≤ ((A.p v i).p x)⁻¹ := by
    filter_upwards [A.reciprocal_envelope v i] with x hx
    exact hx.1
  simpa only [widths,Nat.zero_add] using width_series_summable (A.p v i) (A.local_rec v i) 0 hi hn

theorem widths_row_bound (v : α) (i : ι) : (∑' n, widths A v i n) ≤ budget A i := by
  have h := width_uniform_coordinate_tail (A.p v i) (A.local_rec v i) (A.g i)
    (A.measurable_p v i) (A.reciprocal_integrable i) (A.reciprocal_envelope v i)
    0 le_rfl 0 (by rw [cumulative_zero]; norm_num)
  simpa only [widths,budget,Nat.zero_add] using h

theorem widths_common_row_tail (i : ι) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ v, (∑' n, widths A v i (K+n)) ≤ δ := by
  obtain ⟨U,hU,hg⟩ := envelope_tail_small (A.ref i) (A.g i)
    (A.reciprocal_integrable i) (A.reciprocal_nonnegative i) δ hδ
  obtain ⟨K,hK⟩ := exists_nat_ge (∫ x in Icc 0 U, A.q i x ∂volume)
  refine ⟨K,?_⟩
  intro v
  have hsub : Icc (0 : ℝ) U ⊆ Ici (0 : ℝ) := fun x hx => hx.1
  have hupper : ∀ᵐ x ∂(base 0 U), (A.p v i).p x ≤ A.q i x := by
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) (A.upper_envelope v i)] with x hx
    exact hx.2
  have hc := cumulative_upper_envelope (A.p v i) (A.q i) U hU (A.upper_local i U hU) hupper
  have h := width_uniform_coordinate_tail (A.p v i) (A.local_rec v i) (A.g i)
    (A.measurable_p v i) (A.reciprocal_integrable i) (A.reciprocal_envelope v i)
    U hU K (hc.trans hK)
  exact h.trans hg.le

theorem widths_global (v : α) :
    Summable (fun z : ι × ℕ => widths A v z.1 z.2) ∧
    (∑' z : ι × ℕ, widths A v z.1 z.2) ≤ ∑' i, budget A i := by
  apply pair_summable_and_bound (widths A v) (budget A)
    (fun i n => sq_nonneg _) _ A.budget_summable (budget_nonneg A)
  intro i S
  exact ((widths_row_summable A v i).sum_le_tsum S (fun n _ => sq_nonneg _)).trans
    (widths_row_bound A v i)

theorem widths_uniform_finite [DecidableEq ι] (ε : ℝ) (hε : 0 < ε) :
    ∃ (I : Finset ι) (K : ι → ℕ), ∀ v,
      Summable (fun z : ι × ℕ => if z.1 ∈ I ∧ z.2 < K z.1 then 0 else widths A v z.1 z.2) ∧
      (∑' z : ι × ℕ, if z.1 ∈ I ∧ z.2 < K z.1 then 0 else widths A v z.1 z.2) < ε :=
  uniform_finite_retention (widths A) (budget A) (fun v i n => sq_nonneg _)
    (budget_nonneg A) A.budget_summable (widths_row_summable A)
    (widths_row_bound A) (widths_common_row_tail A) ε hε

theorem common_width_bound (v : α) (i : ι) (n : ℕ) :
    cellWidth (A.p v i) n ≤ Real.sqrt (∑' j, budget A j) := by
  have hB : 0 ≤ ∑' j, budget A j := tsum_nonneg (budget_nonneg A)
  have h1 := (widths_row_summable A v i).sum_le_tsum {n} (fun k _ => sq_nonneg (cellWidth (A.p v i) k))
  have h2 : widths A v i n ≤ budget A i := by
    simpa only [Finset.sum_singleton] using h1.trans (widths_row_bound A v i)
  have h3 := A.budget_summable.sum_le_tsum {i} (fun j _ => budget_nonneg A j)
  simp only [Finset.sum_singleton] at h3
  have hh := h2.trans h3
  unfold widths at hh
  have hs := Real.sq_sqrt hB
  have hsn := Real.sqrt_nonneg (∑' j, budget A j)
  have hw := cellWidth_nonneg (A.p v i) n
  by_contra! h
  have hp := mul_pos (sub_pos.mpr h) (show 0 < cellWidth (A.p v i) n +
    Real.sqrt (∑' j, budget A j) by linarith)
  nlinarith only [hh,hs,hp]

-- Actual signed-cell response to a normalized kernel.
noncomputable def response (v : α) (i : ι) (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  signedIntegral (cellSigned (quantileCell (A.p v i) (A.local_rec v i) n)) f

theorem response_width_bound (v : α) (i : ι) (n : ℕ)
    (f d dd : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hf : Measurable f)
    (hd : ∀ x, HasDerivAt f (d x) x)
    (hdd : ∀ x, HasDerivAt d (dd x) x)
    (hcurv : ∀ x, |dd x| ≤ C) :
    |response A v i n f| ≤ (C/8)*widths A v i n := by
  let c := quantileCell (A.p v i) (A.local_rec v i) n
  have h := (cell_response_le_eighth c.measure c.l c.r (density_measure_support c)
    f d dd C hC hf.aestronglyMeasurable (fun x _ => hd x)
    (fun x _ => hdd x) (fun x _ => hcurv x)).2
  change |signedIntegral (cellSigned c) f| ≤ (C/8)*widths A v i n
  rw [signed_integral_eq_defect]
  calc
    _ ≤ C*(c.r-c.l)^2/8 := h
    _ = (C/8)*widths A v i n := by
      change C*(c.r-c.l)^2/8 = (C/8)*(c.r-c.l)^2
      ring

theorem response_global (v : α) (f d dd : ι → ℝ → ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ i, Measurable (f i)) (hd : ∀ i x, HasDerivAt (f i) (d i x) x)
    (hdd : ∀ i x, HasDerivAt (d i) (dd i x) x)
    (hc : ∀ i x, |dd i x| ≤ C) :
    Summable (fun z : ι × ℕ => |response A v z.1 z.2 (f z.1)|) ∧
      (∑' z : ι × ℕ, |response A v z.1 z.2 (f z.1)|) ≤
        (C/8)*(∑' i, budget A i) := by
  obtain ⟨hs,hb⟩ := widths_global A v
  let a : ι × ℕ → ℝ := fun z => response A v z.1 z.2 (f z.1)
  let b : ι × ℕ → ℝ := fun z => (C/8)*widths A v z.1 z.2
  have hbs : Summable b := hs.mul_left _
  have h : ∀ z, |a z| ≤ b z := fun z =>
    response_width_bound A v z.1 z.2 (f z.1) (d z.1) (dd z.1)
      C hC (hf z.1) (hd z.1) (hdd z.1) (hc z.1)
  refine ⟨response_abs_summable a b hbs h,?_⟩
  calc
    _ ≤ ∑' z, b z := response_total_bound a b hbs h
    _ = (C/8)*(∑' z : ι × ℕ, widths A v z.1 z.2) := by simp only [b,tsum_mul_left]
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

-- Finite retention is independent of both density v and output y.
theorem response_uniform_finite {ο : Type*} [DecidableEq ι]
    (f d dd : ο → ι → ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ y i, Measurable (f y i))
    (hd : ∀ y i x, HasDerivAt (f y i) (d y i x) x)
    (hdd : ∀ y i x, HasDerivAt (d y i) (dd y i x) x)
    (hc : ∀ y i x, |dd y i x| ≤ C)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (I : Finset ι) (K : ι → ℕ), ∀ v y,
      Summable (fun z : ι × ℕ => if z.1 ∈ I ∧ z.2 < K z.1 then 0 else
        |response A v z.1 z.2 (f y z.1)|) ∧
      (∑' z : ι × ℕ, if z.1 ∈ I ∧ z.2 < K z.1 then 0 else
        |response A v z.1 z.2 (f y z.1)|) < ε := by
  let δ := ε/(C/8+1)
  have hden : 0 < C/8+1 := by linarith
  have hδ : 0 < δ := div_pos hε hden
  obtain ⟨I,K,hIK⟩ := widths_uniform_finite A δ hδ
  refine ⟨I,K,?_⟩
  intro v y
  obtain ⟨hs,hb⟩ := hIK v
  let a : ι × ℕ → ℝ := fun z => if z.1 ∈ I ∧ z.2 < K z.1 then 0 else
    |response A v z.1 z.2 (f y z.1)|
  let b : ι × ℕ → ℝ := fun z => if z.1 ∈ I ∧ z.2 < K z.1 then 0 else widths A v z.1 z.2
  have ha : ∀ z, 0 ≤ a z := by
    intro z
    by_cases h : z.1 ∈ I ∧ z.2 < K z.1 <;> simp [a,h,abs_nonneg]
  have hle : ∀ z, a z ≤ (C/8)*b z := by
    intro z
    by_cases h : z.1 ∈ I ∧ z.2 < K z.1
    · simp [a,b,h]
    · simpa only [a,b,if_neg h] using
        response_width_bound A v z.1 z.2 (f y z.1) (d y z.1) (dd y z.1)
          C hC (hf y z.1) (hd y z.1) (hdd y z.1) (hc y z.1)
  have hbs : Summable (fun z => (C/8)*b z) := hs.mul_left _
  have has := Summable.of_nonneg_of_le ha hle hbs
  refine ⟨has,?_⟩
  have ht := has.tsum_le_tsum hle hbs
  rw [tsum_mul_left] at ht
  have hprod : δ*(C/8+1) = ε := div_mul_cancel₀ ε (ne_of_gt hden)
  change (∑' z, b z) < δ at hb
  have hmul := mul_le_mul_of_nonneg_left hb.le (show 0 ≤ C/8 by positivity)
  change (∑' z, a z) < ε
  nlinarith only [ht,hprod,hmul,hδ]

-- Actual thermal cell weights and continuum removal.
noncomputable def atomWeight (v : α) (J : ι → ℝ) (β : ℝ) (i : ι) (n : ℕ) : ℝ :=
  Real.exp (-β*rowEnergy (A.p v i) (A.local_rec v i) (J i) n)

noncomputable def removedWeight (v : α) (J : ι → ℝ) (β : ℝ) (i : ι) (n : ℕ) : ℝ :=
  ∫ x, Real.exp (-β*(|J i|+x^2)) ∂(quantileCell (A.p v i) (A.local_rec v i) n).measure

noncomputable def thermalEnvelope (J : ι → ℝ) (β : ℝ) (i : ι) : ℝ :=
  ∫ x in Ioi (0 : ℝ), A.q i x * Real.exp (-β*(|J i|+x^2)) ∂volume

theorem thermal_density_integrable (v : α) (J : ι → ℝ) (β : ℝ) (i : ι)
    (hq : IntegrableOn (fun x => A.q i x * Real.exp (-β*(|J i|+x^2))) (Ici 0) volume) :
    IntegrableOn (fun x => (A.p v i).p x * Real.exp (-β*(|J i|+x^2))) (Ici 0) volume := by
  have hm : Measurable (fun x : ℝ => Real.exp (-β*(|J i|+x^2))) := by fun_prop
  apply hq.mono' ((A.measurable_p v i).mul hm).aestronglyMeasurable
  filter_upwards [A.upper_envelope v i] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hx.1 (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right hx.2 (Real.exp_pos _).le

theorem thermal_envelope_nonneg (v : α) (J : ι → ℝ) (β : ℝ) (i : ι) :
    0 ≤ thermalEnvelope A J β i := by
  have hsub : Ioi (0 : ℝ) ⊆ Ici (0 : ℝ) := fun x hx => (show (0 : ℝ) < x from hx).le
  apply integral_nonneg_of_ae
  filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) (A.upper_envelope v i)] with x hx
  exact mul_nonneg (hx.1.trans hx.2) (Real.exp_pos _).le

theorem thermal_density_bound (v : α) (J : ι → ℝ) (β : ℝ) (i : ι)
    (hq : IntegrableOn (fun x => A.q i x * Real.exp (-β*(|J i|+x^2))) (Ici 0) volume) :
    (∫ x in Ioi (0 : ℝ), (A.p v i).p x * Real.exp (-β*(|J i|+x^2)) ∂volume)
      ≤ thermalEnvelope A J β i := by
  have hsub : Ioi (0 : ℝ) ⊆ Ici (0 : ℝ) := fun x hx => (show (0 : ℝ) < x from hx).le
  apply integral_mono_ae ((thermal_density_integrable A v J β i hq).mono_set hsub) (hq.mono_set hsub)
  filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) (A.upper_envelope v i)] with x hx
  exact mul_le_mul_of_nonneg_right hx.2 (Real.exp_pos _).le

theorem atoms_global_thermal (v : α) (J : ι → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (hq : ∀ i, IntegrableOn (fun x => A.q i x * Real.exp (-(β/2)*(|J i|+x^2))) (Ici 0) volume)
    (hs : Summable (thermalEnvelope A J (β/2))) :
    Summable (fun z : ι × ℕ => atomWeight A v J β z.1 z.2) ∧
      (∑' z : ι × ℕ, atomWeight A v J β z.1 z.2) ≤
        Real.exp (β*(Real.sqrt (∑' i, budget A i))^2) * (∑' i, thermalEnvelope A J (β/2) i) := by
  let L := Real.sqrt (∑' i, budget A i)
  let B : ι → ℝ := fun i => Real.exp (β*L^2)*thermalEnvelope A J (β/2) i
  have hB : Summable B := hs.mul_left _
  have hB0 : ∀ i, 0 ≤ B i := fun i =>
    mul_nonneg (Real.exp_pos _).le (thermal_envelope_nonneg A v J (β/2) i)
  have hr : ∀ i (S : Finset ℕ), (∑ n ∈ S, atomWeight A v J β i n) ≤ B i := by
    intro i S
    have hi := thermal_density_integrable A v J (β/2) i (hq i)
    have hn : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ici 0)), 0 ≤ (A.p v i).p x := by
      filter_upwards [A.upper_envelope v i] with x hx
      exact hx.1
    have hw : ∀ n, cellWidth (A.p v i) n ≤ L := common_width_bound A v i
    have hrow := thermal_row_summable (A.p v i) (A.local_rec v i) (J i) β L hβ (Real.sqrt_nonneg _) hw hi hn
    have hb := thermal_row_bound (A.p v i) (A.local_rec v i) (J i) β L hβ (Real.sqrt_nonneg _) hw hi hn
    have hh := thermal_density_bound A v J (β/2) i (hq i)
    exact (hrow.sum_le_tsum S (fun n _ => (Real.exp_pos _).le)).trans
      (hb.trans (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le))
  obtain ⟨h,hh⟩ := pair_summable_and_bound (atomWeight A v J β) B
    (fun i n => (Real.exp_pos _).le) hr hB hB0
  refine ⟨h,?_⟩
  simpa only [B,L,tsum_mul_left] using hh

theorem removed_row_thermal (v : α) (J : ι → ℝ) (β : ℝ) (i : ι)
    (hq : IntegrableOn (fun x => A.q i x * Real.exp (-β*(|J i|+x^2))) (Ici 0) volume) :
    Summable (removedWeight A v J β i) ∧
      (∑' n, removedWeight A v J β i n) ≤ thermalEnvelope A J β i := by
  let f : ℝ → ℝ := fun x => (A.p v i).p x * Real.exp (-β*(|J i|+x^2))
  have hi := thermal_density_integrable A v J β i hq
  have hn : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ici 0)), 0 ≤ f x := by
    filter_upwards [A.upper_envelope v i] with x hx
    exact mul_nonneg hx.1 (Real.exp_pos _).le
  have he (n : ℕ) : removedWeight A v J β i n =
      ∫ x in Icc (boundary (A.p v i) n) (boundary (A.p v i) (n+1)), f x ∂volume := by
    unfold removedWeight
    rw [density_integral] <;> rfl
  have hss := weighted_cells_summable (A.p v i) f 0 hi hn
  have hs : Summable (removedWeight A v J β i) := by
    simpa only [Nat.zero_add,← he] using hss
  have hsub : Ioi (boundary (A.p v i) 0) ⊆ Ici (0 : ℝ) := by
    rw [boundary_zero]
    intro x hx
    exact (show (0 : ℝ) < x from hx).le
  have ht := cell_integral_exact (A.p v i) f 0 (hi.mono_set hsub)
  rw [boundary_zero] at ht
  simp only [Nat.zero_add,← he] at ht
  exact ⟨hs,ht.le.trans (thermal_density_bound A v J β i hq)⟩

theorem removed_global_thermal (v : α) (J : ι → ℝ) (β : ℝ)
    (hq : ∀ i, IntegrableOn (fun x => A.q i x * Real.exp (-β*(|J i|+x^2))) (Ici 0) volume)
    (hs : Summable (thermalEnvelope A J β)) :
    Summable (fun z : ι × ℕ => removedWeight A v J β z.1 z.2) ∧
      (∑' z : ι × ℕ, removedWeight A v J β z.1 z.2) ≤ ∑' i, thermalEnvelope A J β i := by
  have hn : ∀ i n, 0 ≤ removedWeight A v J β i n := by
    intro i n
    apply integral_nonneg
    intro x
    exact (Real.exp_pos _).le
  apply pair_summable_and_bound (removedWeight A v J β) (thermalEnvelope A J β)
    hn _ hs (thermal_envelope_nonneg A v J β)
  intro i S
  obtain ⟨h,hb⟩ := removed_row_thermal A v J β i (hq i)
  exact (h.sum_le_tsum S (fun n _ => hn i n)).trans hb

#print axioms envelope_tail_small
#print axioms masked_row_bound
#print axioms uniform_finite_retention
#print axioms budget_nonneg
#print axioms widths_row_summable
#print axioms widths_row_bound
#print axioms widths_common_row_tail
#print axioms widths_global
#print axioms widths_uniform_finite
#print axioms common_width_bound
#print axioms response_width_bound
#print axioms response_global
#print axioms response_uniform_finite
#print axioms thermal_density_integrable
#print axioms thermal_envelope_nonneg
#print axioms thermal_density_bound
#print axioms atoms_global_thermal
#print axioms removed_row_thermal
#print axioms removed_global_thermal

end Wariorge.UniformGlobalResponse


/-!
F04-A R02. Moving quantiles and tested cell responses, and integration
of the absolute output response. LocalTestConvergence is the concrete
bounded-interval consequence of the manuscript's weak-star topology;
the construction of the weak-star compact domain is a later stage.
-/
namespace Wariorge.ContinuityThermalOutput
open Filter Wariorge.CellMeasure Wariorge.CellTaylor Wariorge.CellResponse
  Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.GlobalCellEstimates
  Wariorge.InfiniteCellAssembly Wariorge.UniformGlobalResponse
open scoped Interval BigOperators Topology

-- Strict bracketing uses only fixed-coordinate convergence.
theorem boundary_tendsto (P : ℕ → HalfLineDensity) (Q : HalfLineDensity)
    (h : ∀ u : ℝ, 0 ≤ u → Tendsto (fun k => cumulative (P k).p u) atTop (𝓝 (cumulative Q.p u)))
    (n : ℕ) : Tendsto (fun k => boundary (P k) n) atTop (𝓝 (boundary Q n)) := by
  classical
  by_cases hn : n = 0
  · subst n
    simpa only [boundary_zero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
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

-- Primitive difference for signed locally integrable functions.
theorem primitive_difference (f : ℝ → ℝ) (R l r : ℝ)
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ R)
    (hf : IntegrableOn f (Icc 0 R) volume) :
    cumulative f r-cumulative f l = ∫ x in Icc l r, f x ∂volume := by
  have h0 : IntervalIntegrable f volume 0 l :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hl).mpr
      (hf.mono_set (fun x hx => ⟨hx.1,hx.2.trans (hlr.trans hr)⟩))
  have h1 : IntervalIntegrable f volume l r :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hlr).mpr
      (hf.mono_set (fun x hx => ⟨hl.trans hx.1,hx.2.trans hr⟩))
  have hh := intervalIntegral.integral_add_adjacent_intervals h0 h1
  rw [intervalIntegral.integral_of_le hlr,← integral_Icc_eq_integral_Ioc] at hh
  change cumulative f l + (∫ x in Icc l r, f x ∂volume) = cumulative f r at hh
  linarith only [hh]

theorem primitive_envelope_ordered (f g : ℝ → ℝ) (R l r : ℝ)
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ R)
    (hf : IntegrableOn f (Icc 0 R) volume) (hg : IntegrableOn g (Icc 0 R) volume)
    (h : ∀ᵐ x ∂(base 0 R), |f x| ≤ g x) :
    |cumulative f r-cumulative f l| ≤ |cumulative g r-cumulative g l| := by
  rw [primitive_difference f R l r hl hlr hr hf,primitive_difference g R l r hl hlr hr hg]
  have hsub : Icc l r ⊆ Icc (0 : ℝ) R := fun x hx => ⟨hl.trans hx.1,hx.2.trans hr⟩
  have hh : ∀ᵐ x ∂(base l r), |f x| ≤ g x :=
    ae_mono (Measure.restrict_mono hsub le_rfl) h
  have hi := norm_integral_le_of_norm_le (f := f) (hg.mono_set hsub) (by
    filter_upwards [hh] with x hx
    simpa only [Real.norm_eq_abs] using hx)
  exact (show |∫ x in Icc l r, f x ∂volume| ≤ ∫ x in Icc l r, g x ∂volume from hi).trans (le_abs_self _)

theorem primitive_envelope (f g : ℝ → ℝ) (R l r : ℝ)
    (hl : l ∈ Icc (0 : ℝ) R) (hr : r ∈ Icc (0 : ℝ) R)
    (hf : IntegrableOn f (Icc 0 R) volume) (hg : IntegrableOn g (Icc 0 R) volume)
    (h : ∀ᵐ x ∂(base 0 R), |f x| ≤ g x) :
    |cumulative f r-cumulative f l| ≤ |cumulative g r-cumulative g l| := by
  rcases le_total l r with hle|hle
  · exact primitive_envelope_ordered f g R l r hl.1 hle hr.2 hf hg h
  · have hh := primitive_envelope_ordered f g R r l hr.1 hle hl.2 hf hg h
    simpa only [abs_sub_comm] using hh

-- Absolute continuity of the common envelope controls moving endpoints.
theorem primitive_moving (f : ℕ → ℝ → ℝ) (f0 g : ℝ → ℝ)
    (u : ℕ → ℝ) (u0 R : ℝ) (hu0 : u0 ∈ Icc (0 : ℝ) R)
    (hu : Tendsto u atTop (𝓝 u0))
    (humem : ∀ᶠ k in atTop, u k ∈ Icc (0 : ℝ) R)
    (hf : ∀ k, IntegrableOn (f k) (Icc 0 R) volume)
    (hg : IntegrableOn g (Icc 0 R) volume)
    (hdom : ∀ k, ∀ᵐ x ∂(base 0 R), |f k x| ≤ g x)
    (hfixed : Tendsto (fun k => cumulative (f k) u0) atTop (𝓝 (cumulative f0 u0))) :
    Tendsto (fun k => cumulative (f k) (u k)) atTop (𝓝 (cumulative f0 u0)) := by
  have hR : 0 ≤ R := hu0.1.trans hu0.2
  have hwithin : Tendsto u atTop (𝓝[Icc (0 : ℝ) R] u0) :=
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

theorem local_mul_continuous (p f : ℝ → ℝ) (R : ℝ)
    (hp : IntegrableOn p (Icc 0 R) volume) (hf : Continuous f) :
    IntegrableOn (fun x => p x*f x) (Icc 0 R) volume := by
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image (f := fun x => ‖f x‖)
    (hf.norm.continuousOn : ContinuousOn (fun x => ‖f x‖) (Icc (0 : ℝ) R))
  have hb : ∀ᵐ x ∂(base 0 R), ‖f x‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact hM ⟨x,hx,rfl⟩
  have hi := hp.bdd_mul' hf.measurable.aestronglyMeasurable hb
  simpa only [mul_comm] using hi

-- Fixed bounded-interval tests, precisely what weak-star convergence
-- supplies after multiplication by the locally integrable envelope.
def LocalTestConvergence (P : ℕ → HalfLineDensity) (Q : HalfLineDensity) : Prop :=
  ∀ (f : ℝ → ℝ), Continuous f → ∀ u : ℝ, 0 ≤ u →
    Tendsto (fun k => cumulative (fun x => (P k).p x*f x) u) atTop
      (𝓝 (cumulative (fun x => Q.p x*f x) u))

theorem local_tests_cumulative (P : ℕ → HalfLineDensity) (Q : HalfLineDensity)
    (h : LocalTestConvergence P Q) (u : ℝ) (hu : 0 ≤ u) :
    Tendsto (fun k => cumulative (P k).p u) atTop (𝓝 (cumulative Q.p u)) := by
  simpa only [mul_one] using h (fun _ => (1 : ℝ)) continuous_const u hu

theorem moving_test_primitive (P : ℕ → HalfLineDensity) (Q : HalfLineDensity)
    (q : ℝ → ℝ)
    (hq : ∀ R : ℝ, 0 ≤ R → IntegrableOn q (Icc 0 R) volume)
    (hdom : ∀ k R, 0 ≤ R → ∀ᵐ x ∂(base 0 R), 0 ≤ (P k).p x ∧ (P k).p x ≤ q x)
    (h : LocalTestConvergence P Q) (f : ℝ → ℝ) (hf : Continuous f)
    (n : ℕ) :
    Tendsto (fun k => cumulative (fun x => (P k).p x*f x) (boundary (P k) n)) atTop
      (𝓝 (cumulative (fun x => Q.p x*f x) (boundary Q n))) := by
  let u : ℕ → ℝ := fun k => boundary (P k) n
  let u0 := boundary Q n
  let R := u0+1
  have hu0 : 0 ≤ u0 := (boundary_spec Q n).1
  have hR : 0 ≤ R := by dsimp [R]; linarith
  have hu := boundary_tendsto P Q (local_tests_cumulative P Q h) n
  have hm : ∀ᶠ k in atTop, u k ∈ Icc (0 : ℝ) R := by
    have he := Metric.tendsto_nhds.mp hu 1 (by norm_num)
    filter_upwards [he] with k hk
    rw [Real.dist_eq] at hk
    refine ⟨(boundary_spec (P k) n).1,?_⟩
    change boundary (P k) n ≤ boundary Q n+1
    linarith [(abs_lt.mp hk).2]
  apply primitive_moving (fun k x => (P k).p x*f x) (fun x => Q.p x*f x)
    (fun x => q x*|f x|) u u0 R
    ⟨hu0,by dsimp [R]; linarith⟩ hu hm
    (fun k => local_mul_continuous (P k).p f R ((P k).local_integrable R hR) hf)
    (local_mul_continuous q (fun x => |f x|) R (hq R hR) hf.abs) _ (h f hf u0 hu0)
  intro k
  filter_upwards [hdom k R hR] with x hx
  rw [abs_mul,abs_of_nonneg hx.1]
  exact mul_le_mul_of_nonneg_right hx.2 (abs_nonneg _)

theorem moving_cell_test (P : ℕ → HalfLineDensity) (Q : HalfLineDensity)
    (q : ℝ → ℝ)
    (hq : ∀ R : ℝ, 0 ≤ R → IntegrableOn q (Icc 0 R) volume)
    (hdom : ∀ k R, 0 ≤ R → ∀ᵐ x ∂(base 0 R), 0 ≤ (P k).p x ∧ (P k).p x ≤ q x)
    (h : LocalTestConvergence P Q) (f : ℝ → ℝ) (hf : Continuous f) (n : ℕ) :
    Tendsto (fun k => ∫ x in Icc (boundary (P k) n) (boundary (P k) (n+1)), (P k).p x*f x ∂volume)
      atTop (𝓝 (∫ x in Icc (boundary Q n) (boundary Q (n+1)), Q.p x*f x ∂volume)) := by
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
    (moving_test_primitive P Q q hq hdom h f hf (n+1)).sub
      (moving_test_primitive P Q q hq hdom h f hf n)

theorem barycenter_tendsto (P : ℕ → HalfLineDensity) (Q : HalfLineDensity)
    (hp : ∀ k, ReciprocalLocal (P k)) (hQ : ReciprocalLocal Q) (q : ℝ → ℝ)
    (hq : ∀ R : ℝ, 0 ≤ R → IntegrableOn q (Icc 0 R) volume)
    (hdom : ∀ k R, 0 ≤ R → ∀ᵐ x ∂(base 0 R), 0 ≤ (P k).p x ∧ (P k).p x ≤ q x)
    (h : LocalTestConvergence P Q) (n : ℕ) :
    Tendsto (fun k => barycenter (P k) (hp k) n) atTop (𝓝 (barycenter Q hQ n)) := by
  simpa only [barycenter_eq_integral] using moving_cell_test P Q q hq hdom h (fun x => x) continuous_id n

theorem signed_cell_tendsto (P : ℕ → HalfLineDensity) (Q : HalfLineDensity)
    (hp : ∀ k, ReciprocalLocal (P k)) (hQ : ReciprocalLocal Q) (q : ℝ → ℝ)
    (hq : ∀ R : ℝ, 0 ≤ R → IntegrableOn q (Icc 0 R) volume)
    (hdom : ∀ k R, 0 ≤ R → ∀ᵐ x ∂(base 0 R), 0 ≤ (P k).p x ∧ (P k).p x ≤ q x)
    (h : LocalTestConvergence P Q) (f : ℝ → ℝ) (hf : Continuous f) (n : ℕ) :
    Tendsto (fun k => signedIntegral (cellSigned (quantileCell (P k) (hp k) n)) f)
      atTop (𝓝 (signedIntegral (cellSigned (quantileCell Q hQ n)) f)) := by
  have ht := barycenter_tendsto P Q hp hQ q hq hdom h n
  have h1 := (hf.continuousAt : ContinuousAt f (barycenter Q hQ n)).tendsto.comp ht
  have h2 := moving_cell_test P Q q hq hdom h f hf n
  have he (D : HalfLineDensity) (hD : ReciprocalLocal D) :
      signedIntegral (cellSigned (quantileCell D hD n)) f =
      f (barycenter D hD n) -
      ∫ x in Icc (boundary D n) (boundary D (n+1)), D.p x*f x ∂volume := by
    rw [signed_integral_eq_defect,cellDefect,density_integral]
    rfl
  simpa only [he] using h1.sub h2

-- Integrate the sum of absolute ordinary responses, not just its
-- signed total. The function w includes both W and the Boltzmann factor.
theorem integrated_absolute_budget {X I : Type*} [MeasurableSpace X]
    (μ : Measure X) (r : I → X → ℝ) (w : X → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hw : Integrable w μ) (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hm : ∀ i, AEStronglyMeasurable (r i) μ)
    (h : ∀ᵐ x ∂μ, Summable (fun i => |r i x|) ∧ (∑' i, |r i x|) ≤ B) :
    (∀ i, Integrable (fun x => w x*|r i x|) μ) ∧
    Summable (fun i => ∫ x, w x*|r i x| ∂μ) ∧
    (∑' i, ∫ x, w x*|r i x| ∂μ) ≤ B*(∫ x, w x ∂μ) := by
  classical
  have hb (i : I) : ∀ᵐ x ∂μ, |r i x| ≤ B := by
    filter_upwards [h] with x hx
    have hh := hx.1.sum_le_tsum {i} (fun j _ => abs_nonneg (r j x))
    simpa only [Finset.sum_singleton] using hh.trans hx.2
  have hi (i : I) : Integrable (fun x => w x*|r i x|) μ := by
    have hma : AEStronglyMeasurable (fun x => |r i x|) μ := by
      simpa only [Real.norm_eq_abs] using (hm i).norm
    apply (hw.const_mul B).mono' (hw.aestronglyMeasurable.mul hma)
    filter_upwards [hw0,hb i] with x hx hh
    change ‖w x*|r i x|‖ ≤ B*w x
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hx (abs_nonneg _))]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hh hx
  have hn (i : I) : 0 ≤ ∫ x, w x*|r i x| ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hw0] with x hx
    exact mul_nonneg hx (abs_nonneg _)
  have hfinite (S : Finset I) : (∑ i ∈ S, ∫ x, w x*|r i x| ∂μ) ≤ B*(∫ x, w x ∂μ) := by
    rw [← integral_finset_sum S (fun i _ => hi i),← integral_const_mul]
    apply integral_mono_ae (integrable_finset_sum S (fun i _ => hi i)) (hw.const_mul B)
    filter_upwards [hw0,h] with x hx hh
    rw [← Finset.mul_sum]
    have hle := (hh.1.sum_le_tsum S (fun i _ => abs_nonneg (r i x))).trans hh.2
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hle hx
  have hs := summable_from_finite_bound (fun i => ∫ x, w x*|r i x| ∂μ)
    (B*(∫ x, w x ∂μ)) hn hfinite
  exact ⟨hi,hs,le_of_tendsto hs.hasSum (Filter.Eventually.of_forall hfinite)⟩

variable {ι α : Type*} (A : DensityBand ι α)

theorem normalized_response_budget (v : α) (f d dd : ι → ℝ → ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ i, Measurable (f i)) (hd : ∀ i x, HasDerivAt (f i) (d i x) x)
    (hdd : ∀ i x, HasDerivAt (d i) (dd i x) x) (hc : ∀ i x, |dd i x| ≤ C)
    (hbudget : (C/8)*(∑' i, budget A i) ≤ 1) :
    Summable (fun z : ι × ℕ => |response A v z.1 z.2 (f z.1)|) ∧
      (∑' z : ι × ℕ, |response A v z.1 z.2 (f z.1)|) ≤ 1 := by
  obtain ⟨hs,hb⟩ := response_global A v f d dd C hC hf hd hdd hc
  exact ⟨hs,hb.trans hbudget⟩

-- Output rows with weight W times the actual Boltzmann factor.
-- Measurability of each response in the output variable is explicit;
-- it will be discharged from the joint kernel hypothesis subsequently.
theorem output_thermal_global {ο : Type*} (v : α)
    (f d dd : ο → ℝ → ι → ℝ → ℝ) (W : ο → ℝ → ℝ)
    (J : ο → ℝ) (β C : ℝ) (hC : 0 ≤ C)
    (hbudget : (C/8)*(∑' i, budget A i) ≤ 1)
    (hW : ∀ j, IntegrableOn (fun y => W j y*Real.exp (-β*(|J j|+y^2))) (Ici 0) volume)
    (hW0 : ∀ j, ∀ᵐ y ∂((volume : Measure ℝ).restrict (Ici 0)), 0 ≤ W j y)
    (hthermal : Summable (fun j => ∫ y in Ici (0 : ℝ), W j y*Real.exp (-β*(|J j|+y^2)) ∂volume))
    (hm : ∀ j (z : ι × ℕ), AEStronglyMeasurable
      (fun y => response A v z.1 z.2 (f j y z.1)) ((volume : Measure ℝ).restrict (Ici 0)))
    (hreg : ∀ j, ∀ᵐ y ∂((volume : Measure ℝ).restrict (Ici 0)),
      (∀ i, Measurable (f j y i)) ∧ (∀ i x, HasDerivAt (f j y i) (d j y i x) x) ∧
      (∀ i x, HasDerivAt (d j y i) (dd j y i x) x) ∧ (∀ i x, |dd j y i x| ≤ C)) :
    Summable (fun z : ο × (ι × ℕ) => ∫ y in Ici (0 : ℝ),
      (W z.1 y*Real.exp (-β*(|J z.1|+y^2)))*
        |response A v z.2.1 z.2.2 (f z.1 y z.2.1)| ∂volume) ∧
      (∑' z : ο × (ι × ℕ), ∫ y in Ici (0 : ℝ),
        (W z.1 y*Real.exp (-β*(|J z.1|+y^2)))*
          |response A v z.2.1 z.2.2 (f z.1 y z.2.1)| ∂volume) ≤
      ∑' j, ∫ y in Ici (0 : ℝ), W j y*Real.exp (-β*(|J j|+y^2)) ∂volume := by
  let w : ο → ℝ → ℝ := fun j y => W j y*Real.exp (-β*(|J j|+y^2))
  let B : ο → ℝ := fun j => ∫ y in Ici (0 : ℝ), w j y ∂volume
  let a : ο → (ι × ℕ) → ℝ := fun j z => ∫ y in Ici (0 : ℝ),
    w j y*|response A v z.1 z.2 (f j y z.1)| ∂volume
  have hw0 (j : ο) : ∀ᵐ y ∂((volume : Measure ℝ).restrict (Ici 0)), 0 ≤ w j y := by
    filter_upwards [hW0 j] with y hy
    exact mul_nonneg hy (Real.exp_pos _).le
  have hB0 (j : ο) : 0 ≤ B j := integral_nonneg_of_ae (hw0 j)
  have ha (j : ο) (z : ι × ℕ) : 0 ≤ a j z := by
    apply integral_nonneg_of_ae
    filter_upwards [hw0 j] with y hy
    exact mul_nonneg hy (abs_nonneg _)
  have hr (j : ο) : Summable (a j) ∧ (∑' z, a j z) ≤ B j := by
    have hh : ∀ᵐ y ∂((volume : Measure ℝ).restrict (Ici 0)),
      Summable (fun z : ι × ℕ => |response A v z.1 z.2 (f j y z.1)|) ∧
      (∑' z : ι × ℕ, |response A v z.1 z.2 (f j y z.1)|) ≤ 1 := by
      filter_upwards [hreg j] with y hy
      exact normalized_response_budget A v (f j y) (d j y) (dd j y) C hC
        hy.1 hy.2.1 hy.2.2.1 hy.2.2.2 hbudget
    obtain ⟨_,hs,hb⟩ := integrated_absolute_budget ((volume : Measure ℝ).restrict (Ici 0))
      (fun (z : ι × ℕ) y => response A v z.1 z.2 (f j y z.1)) (w j) 1
      (by norm_num) (hW j) (hw0 j) (hm j) hh
    exact ⟨hs,by simpa only [one_mul] using hb⟩
  apply pair_summable_and_bound a B ha _ hthermal hB0
  intro j S
  exact ((hr j).1.sum_le_tsum S (fun z _ => ha j z)).trans (hr j).2

#print axioms boundary_tendsto
#print axioms primitive_difference
#print axioms primitive_envelope_ordered
#print axioms primitive_envelope
#print axioms primitive_moving
#print axioms local_mul_continuous
#print axioms local_tests_cumulative
#print axioms moving_test_primitive
#print axioms moving_cell_test
#print axioms barycenter_tendsto
#print axioms signed_cell_tendsto
#print axioms integrated_absolute_budget
#print axioms normalized_response_budget
#print axioms output_thermal_global

end Wariorge.ContinuityThermalOutput


/-!
F04-B1 R02: arbitrary-filter continuity of full signed response by
uniform finite retention. Independent branch from certified F03-E R02;
the moving-cell continuity results of F04-A can be connected later.
No summable pointwise common majorant is assumed.
-/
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

#print axioms signed_sum_summable
#print axioms signed_sum_abs_bound
#print axioms retained_sum_approx
#print axioms finite_sum_tendsto
#print axioms uniform_retention_tsum_tendsto
#print axioms retained_pairs_mem
#print axioms full_response_bound
#print axioms full_response_tendsto
#print axioms full_response_continuous

end Wariorge.ResponseContinuityAssembly


/-! F04-B2 R02: arbitrary-filter moving-cell continuity, joint kernel
continuity, and actual output measurability. The original two certified
branches are preserved verbatim above. -/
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

#print axioms boundary_tendsto_filter
#print axioms primitive_moving_filter
#print axioms local_tests_cumulative_filter
#print axioms moving_test_primitive_filter
#print axioms moving_cell_test_filter
#print axioms barycenter_tendsto_filter
#print axioms signed_cell_tendsto_filter
#print axioms kernel_uniform_near
#print axioms cell_test_integrable
#print axioms cell_kernel_perturbation
#print axioms kernel_slice_continuous
#print axioms joint_signed_cell_tendsto
#print axioms cell_output_continuous
#print axioms band_local_dom
#print axioms output_response_continuous
#print axioms output_response_aestronglyMeasurable
#print axioms band_joint_cell_continuous
#print axioms band_joint_full_response
#print axioms output_thermal_continuous_kernel

end Wariorge.JointResponseContinuity


/-! F04-C R02. Concrete weak-star domain, density reconstruction,
bounded-interval tests, continuous response self-map, and fixed point.
Classical L1 dual representation and Schauder--Tychonoff are explicit
theorem parameters, not new Lean axioms. The forward L1 pairing is built
directly. Compactness is actual Mathlib Banach--Alaoglu plus Tychonoff.
The integral continuity argument uses compact-uniform convergence, not
an invalid dominated convergence theorem for arbitrary nets. -/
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

#print axioms unit_mem
#print axioms unit_compact
#print axioms unit_convex
#print axioms domain_compact
#print axioms domain_convex
#print axioms domain_nonempty
#print axioms row_eval_continuous
#print axioms decode_spec
#print axioms bounded_mul_integrable
#print axioms pairing_bound
#print axioms encode_eval
#print axioms encode_mem
#print axioms normalized_spec
#print axioms provisional_bounds
#print axioms local_measure_le
#print axioms provisional_local
#print axioms provisional_meas
#print axioms provisional_reciprocal
#print axioms actual_band_tests
#print axioms integrable_compact_tail
#print axioms continuous_bounded_pairing
#print axioms normalized_output_continuous
#print axioms normalized_output_bound
#print axioms response_map_continuous
#print axioms response_fixed_point
#print axioms actual_response_fixed_point

end
end Wariorge.WeakStarFixedPoint

/-! Mac M. (1), M02 R02, 2026-12-02 JST. R01 compiler repairs only.
The preceding source is the exact inherited F04C R02 source. No inherited
proofs are edited. Only the new MacM.ST.M02 targets are claimed for this
submission. The L1 representation theorem remains an explicit standard
external dependency; no population, moving-cell, tail, or continuity
conclusion is assumed. Closed interval machinery is related to the
manuscript's half-open cells by null endpoints.
-/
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

/-! Mac M. (1), M03 R01, 2026-12-02 JST.
The inherited F04C R02 source above is unchanged. This is an independent
candidate on its DensityBand interface, so M02's pending compilation
cannot obscure errors in the new M03 proofs. M02 instantiation and
half-open response correspondence are required at final integration.
Kernel derivatives are needed only on (0,infinity); no joint continuity
or differentiability at 0 is imposed. Countability gives a common good
set of output coordinates for every input channel. No summability,
tail control or map continuity is an input. -/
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

/-! Mac M. (1), M04 R01, 2026-12-02 JST.
The exact M03 R01 candidate precedes this extension. Continuity uses the
actual M03 map, not an assumed continuous substitute. Affine cancellation
makes an output-tested kernel locally uniformly bounded. Clamp input to a
fixed window and clip its values; clipping is inactive on positive input
points in the cell. The endpoint 0 is null, and barycenters are positive.
Fubini transfers each output pairing to the inherited moving-cell test.
Only ordinary real-parameter dominated convergence is used. Uniform
absolute response tails from M03 give continuity of the full weak pairing.
The supplied input continuity on the closed half-line is made explicit;
no joint continuity, metrizability, net DCT, or fixed point is assumed. -/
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

/-! Mac M. (1), M05 R02, terminal assembly candidate, 2026-12-02 JST.
R02 also incorporates the localized M02 R02/M04 R01 compiler repairs.
Exactly one unchanged inherited F04C source, M02 R02, M03/M04 R01 with
localized M03 compiler repairs and explicit nonnegativity facts, then
this terminal layer. No mathematical assumption of continuity, uniform
retention, quantile existence, or fixed point. The sole standard
external dependency is L1Representation; kernel inputs and density
inputs are the stated application hypotheses. This file is a candidate
until independently compiled and audited. -/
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

namespace MacM.EMB.C01
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal
open Wariorge.CellMeasure Wariorge.CellTaylor Wariorge.ReciprocalWidth
  Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.CellResponse
  Wariorge.ContinuityThermalOutput Wariorge.WeakStarFixedPoint

theorem thermal_to_local (U : ℝ → ℝ) (a β R : ℝ)
    (h : IntegrableOn (fun x => U x*Real.exp (-β*(a+x^2))) (Ici 0) volume) :
    IntegrableOn U (Icc 0 R) volume := by
  have hi := h.mono_set (show Icc (0:ℝ) R ⊆ Ici 0 from fun _ hx => hx.1)
  have hc : Continuous (fun x : ℝ => Real.exp (β*(a+x^2))) := by fun_prop
  have hh := local_mul_continuous _ _ R hi hc
  apply hh.congr
  filter_upwards [] with x
  rw [mul_assoc,← Real.exp_add]
  simp

-- Standard inverse AC interface, in integral form, for the actual inverse.
def InverseAC (P : HalfLineDensity) : Prop :=
  (∀ n : ℕ, IntegrableOn (deriv (inverse P)) (Icc (n : ℝ) ((n : ℝ)+1)) volume) ∧
  (∀ s t : ℝ, 0 ≤ s → s ≤ t →
    inverse P t-inverse P s = ∫ x in Icc s t, deriv (inverse P) x ∂volume)

theorem squared_jacobian_integrable (P : HalfLineDensity) (hsub : Substitution P)
    (hd : InverseDerivative P)
    (hi : IntegrableOn (fun x => (P.p x)⁻¹) (Ici 0) volume)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    IntegrableOn (fun x => (deriv (inverse P) x)^2) (Icc s t) volume := by
  let I := Icc (inverse P s) (inverse P t)
  have hI : I ⊆ Ici (0 : ℝ) := fun _ hx => (inverse_spec P s hs).1.trans hx.1
  have he : (fun u => P.p u*((P.p u)⁻¹)^2) =ᵐ[(volume : Measure ℝ).restrict I]
      (fun u => (P.p u)⁻¹) := by
    filter_upwards [local_positive_cell P _ _ (inverse_spec P s hs).1
      (inverse_mono P s t hs hst)] with u hu
    field_simp [ne_of_gt hu] <;> ring
  have hg := (hi.mono_set hI).congr he.symm
  apply (hsub s t hs hst (fun u => ((P.p u)⁻¹)^2) hg).1.congr
  filter_upwards [ae_mono (Measure.restrict_mono
    (show Icc s t ⊆ Ici (0 : ℝ) from fun _ hx => hs.trans hx.1) le_rfl) hd] with x hx
  rw [hx]

theorem actual_cell_poincare (P : HalfLineDensity) (hr : ReciprocalLocal P)
    (hi : IntegrableOn (fun x => (P.p x)⁻¹) (Ici 0) volume)
    (hs : Substitution P) (hd : InverseDerivative P) (ha : InverseAC P)
    (hp : UnitPoincare) (n : ℕ) :
    (∫ u, (u-mean (quantileCell P hr n).measure)^2 ∂(quantileCell P hr n).measure)
      ≤ (∫ u in Icc (boundary P n) (boundary P (n+1)), (P.p u)⁻¹ ∂volume)/Real.pi^2 := by
  let c := quantileCell P hr n
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn1 : (n : ℝ) ≤ (n : ℝ)+1 := by linarith
  have hb1 : inverse P ((n : ℝ)+1) = boundary P (n+1) := by
    simpa only [Nat.cast_add,Nat.cast_one] using inverse_boundary P (n+1)
  have hends : Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1)) =
      Icc c.l c.r := by rw [inverse_boundary,hb1]; rfl
  have hfirst : IntegrableOn (fun u => P.p u*u)
      (Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1))) volume := by
    rw [hends]
    exact (density_integrable_iff c (fun u => u)).mp
      (bounded_moments_integrable c.measure c.l c.r (density_measure_support c)).1
  have hm := (hs (n : ℝ) ((n : ℝ)+1) hn hn1 (fun u => u) hfirst).2
  rw [hends] at hm
  have hmean : (∫ x in Icc (n : ℝ) ((n : ℝ)+1), inverse P x ∂volume) = mean c.measure :=
    hm.trans (barycenter_formula c).symm
  have hsecond : IntegrableOn (fun u => P.p u*(u-mean c.measure)^2)
      (Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1))) volume := by
    rw [hends]
    exact (density_integrable_iff c (fun u => (u-mean c.measure)^2)).mp
      (centered_square_integrable c.measure c.l c.r (mean c.measure) (density_measure_support c))
  have hv := (hs (n : ℝ) ((n : ℝ)+1) hn hn1 (fun u => (u-mean c.measure)^2) hsecond).2
  rw [hends] at hv
  have hpi := hp (inverse P) n (ha.1 n)
    (squared_jacobian_integrable P hs hd hi _ _ hn hn1)
    (fun s t hns hst _ => ha.2 s t (hn.trans hns) hst)
  rw [hmean,hv,squared_jacobian P hs hd hi _ _ hn hn1,hends] at hpi
  change (∫ u, (u-mean c.measure)^2 ∂c.measure) ≤ _
  rw [density_integral]
  exact hpi

end
end MacM.EMB.C01

namespace MacM.EMB.C02
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal
open Wariorge.CellMeasure Wariorge.Quantile Wariorge.QuantilePopulation
  Wariorge.UniformGlobalResponse Wariorge.InfiniteCellAssembly
  Wariorge.WeakStarFixedPoint
open MacM.EMB.C01 MacM.ST.M03

variable {J X : Type*}

structure Inputs (J X : Type*) where
  L : J → ℝ → ℝ
  U : J → ℝ → ℝ
  p : X → J → ℝ → ℝ
  Lmeas : ∀ j : J, Measurable (L j)
  pmeas : ∀ (f : X) (j : J), Measurable (p f j)
  lower : ∀ j : J, ∀ᵐ u : ℝ ∂μh, 0 < L j u ∧ L j u ≤ U j u
  bounds : ∀ (f : X) (j : J), ∀ᵐ u : ℝ ∂μh, L j u ≤ p f j u ∧ p f j u ≤ U j u
  upperLocal : ∀ (j : J) (R : ℝ), 0 ≤ R → IntegrableOn (U j) (Icc 0 R) volume
  recInt : ∀ j : J, IntegrableOn (fun u => (L j u)⁻¹) (Ici 0) volume
  recSum : Summable (fun j => ∫ u in Ioi (0 : ℝ), (L j u)⁻¹ ∂volume)

theorem local_of_envelope (p U : ℝ → ℝ) (hm : Measurable p)
    (hU : ∀ R, 0 ≤ R → IntegrableOn U (Icc 0 R) volume)
    (hb : ∀ᵐ u ∂μh, 0 ≤ p u ∧ p u ≤ U u)
    (R : ℝ) (hR : 0 ≤ R) : IntegrableOn p (Icc 0 R) volume := by
  apply (hU R hR).mono' hm.aestronglyMeasurable
  filter_upwards [ae_mono (local_measure_le R) hb] with u hu
  rw [Real.norm_eq_abs,abs_of_nonneg hu.1]
  exact hu.2

def lowerDensity (D : Inputs J X) (j : J) : HalfLineDensity :=
  weakDensity (D.L j)
    (local_of_envelope _ _ (D.Lmeas j) (D.upperLocal j)
      ((D.lower j).mono (fun _ h => ⟨h.1.le,h.2⟩)))
    ((D.lower j).mono (fun _ h => h.1)) (D.recInt j)

theorem pBounds (D : Inputs J X) (f : X) (j : J) :
    ∀ᵐ u ∂μh, 0 < D.p f j u ∧ D.p f j u ≤ D.U j u := by
  filter_upwards [D.lower j,D.bounds f j] with u hl hp
  exact ⟨hl.1.trans_le hp.1,hp.2⟩

theorem pRec (D : Inputs J X) (f : X) (j : J) :
    IntegrableOn (fun u => (D.p f j u)⁻¹) (Ici 0) volume := by
  apply reciprocal_from_lower _ _ (D.pmeas f j) (D.recInt j)
  filter_upwards [D.lower j,D.bounds f j] with u hl hp
  exact ⟨hl.1,hp.1⟩

def provisional (D : Inputs J X) (f : X) (j : J) : HalfLineDensity :=
  weakDensity (D.p f j)
    (local_of_envelope _ _ (D.pmeas f j) (D.upperLocal j)
      ((pBounds D f j).mono (fun _ h => ⟨h.1.le,h.2⟩)))
    ((pBounds D f j).mono (fun _ h => h.1)) (pRec D f j)

def band (D : Inputs J X) : DensityBand J X where
  p := provisional D
  local_rec := fun f j R _ => (pRec D f j).mono_set (fun _ h => h.1)
  ref := lowerDensity D
  g := fun j u => (D.L j u)⁻¹
  q := D.U
  measurable_p := D.pmeas
  reciprocal_integrable := D.recInt
  reciprocal_nonnegative := fun j => (D.lower j).mono (fun _ h => inv_nonneg.mpr h.1.le)
  reciprocal_envelope := fun f j => by
    filter_upwards [D.lower j,D.bounds f j] with u hl hp
    exact ⟨inv_nonneg.mpr (hl.1.trans_le hp.1).le,
      by simpa only [one_div] using one_div_le_one_div_of_le hl.1 hp.1⟩
  upper_local := D.upperLocal
  upper_envelope := fun f j => (pBounds D f j).mono (fun _ h => ⟨h.1.le,h.2⟩)
  budget_summable := D.recSum

-- Use the same kernel with a positive bookkeeping curvature when C=0.
-- The actual response is independent of that bookkeeping constant.
structure Kernels (J : Type*) where
  C : ℝ
  nonneg : 0 ≤ C
  k : J → J → ℝ → ℝ → ℝ
  k1 : J → J → ℝ → ℝ → ℝ
  k2 : J → J → ℝ → ℝ → ℝ
  joint : ∀ i j : J, Measurable (fun z : ℝ × ℝ => k i j z.1 z.2)
  good : ∀ i j : J, ∀ᵐ v : ℝ ∂μh,
    (∀ u : ℝ, 0 < u → HasDerivAt (k i j v) (k1 i j v u) u) ∧
    (∀ u : ℝ, 0 < u → HasDerivAt (k1 i j v) (k2 i j v u) u) ∧
    (∀ u : ℝ, 0 < u → |k2 i j v u| ≤ C)

def positiveWrapper (K : Kernels J) : KernelInputs J where
  C := if K.C = 0 then 1 else K.C
  C_pos := by
    split_ifs with h
    · norm_num
    · exact lt_of_le_of_ne K.nonneg (Ne.symm h)
  k := K.k
  k1 := K.k1
  k2 := K.k2
  joint := K.joint
  slice_good := fun i j => by
    filter_upwards [K.good i j] with v hv
    refine ⟨hv.1,hv.2.1,fun u hu => (hv.2.2 u hu).trans ?_⟩
    split_ifs with h
    · rw [h]; norm_num
    · exact le_rfl

theorem zero_terms [Countable J] (D : Inputs J X) (K : Kernels J)
    (hz : K.C = 0) (i : J) :
    ∀ᵐ v ∂μh, ∀ f : X, ∀ a : J × ℕ,
      term (band D) (positiveWrapper K) f i v a = 0 := by
  filter_upwards [ae_all_iff.2 (K.good i)] with v hv
  intro f a
  have h := positive_cell_taylor (band D) f a.1 a.2 (K.k i a.1 v)
    (K.k1 i a.1 v) (K.k2 i a.1 v) K.C K.nonneg
    (kernel_slice_measurable (positiveWrapper K) i a.1 v)
    (hv a.1).1 (hv a.1).2.1 (hv a.1).2.2
  rw [hz,zero_div,zero_mul] at h
  exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

theorem exact_budget [Countable J] (D : Inputs J X) (K : Kernels J) (i : J) :
    ∀ᵐ v ∂μh, ∀ f : X,
      Summable (fun a => |term (band D) (positiveWrapper K) f i v a|) ∧
      (∑' a, |term (band D) (positiveWrapper K) f i v a|)
        ≤ (K.C/8)*(∑' j, budget (band D) j) := by
  by_cases hz : K.C = 0
  · filter_upwards [zero_terms D K hz i] with v hv
    intro f
    simp [hv f,hz]
    exact summable_zero
  · filter_upwards [absolute_budget (band D) (positiveWrapper K) i] with v hv
    intro f
    simpa [epsilon,positiveWrapper,hz] using hv f

theorem common_tail [Countable J] [DecidableEq J] (D : Inputs J X)
    (K : Kernels J) (η : ℝ) (hη : 0 < η) :
    ∃ S : Finset (J × ℕ), ∀ i : J, ∀ᵐ v ∂μh, ∀ f : X,
      Summable (fun a => if a ∈ S then 0 else |term (band D) (positiveWrapper K) f i v a|) ∧
      (∑' a, if a ∈ S then 0 else |term (band D) (positiveWrapper K) f i v a|) ≤ η/2 :=
  uniform_absolute_tail (band D) (positiveWrapper K) η hη

theorem response_measurable [Countable J] (D : Inputs J X) (K : Kernels J)
    (f : X) (i : J) : AEMeasurable (Phi (band D) (positiveWrapper K) f i) μh :=
  Phi_aemeasurable _ _ _ _

theorem response_bound [Countable J] (D : Inputs J X) (K : Kernels J)
    (hb : (K.C/8)*(∑' j, budget (band D) j) ≤ 1) (i : J) :
    ∀ᵐ v ∂μh, ∀ f : X, |Phi (band D) (positiveWrapper K) f i v| ≤ 1 := by
  filter_upwards [exact_budget D K i] with v hv
  intro f
  exact ((Wariorge.ResponseContinuityAssembly.signed_sum_abs_bound _ (hv f).1).trans (hv f).2).trans hb

end
end MacM.EMB.C02

namespace MacM.EMB.C02.Hilbert
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.ST.M03
variable {J : Type*} [MeasurableSpace J]

def baseMeasure : Measure (J × ℝ) := Measure.count.prod μh

theorem tp07_baseMeasure_rows :
    (baseMeasure : Measure (J × ℝ)) =
      Measure.sum (fun j : J =>
        Measure.map (Prod.mk j) μh) := by
  letI : SFinite μh := by
    unfold μh
    infer_instance
  unfold baseMeasure Measure.count
  rw [Measure.prod_sum_left]
  simp only [Measure.dirac_prod]

def weight (W : J → ℝ → ℝ) (E : J → ℝ → ℝ) (β : ℝ)
    (z : J × ℝ) : ℝ≥0∞ := ENNReal.ofReal (W z.1 z.2 * Real.exp (-β*E z.1 z.2))

def weighted (W E : J → ℝ → ℝ) (β : ℝ) : Measure (J × ℝ) :=
  (baseMeasure : Measure (J × ℝ)).withDensity (weight W E β)

theorem weighted_finite (W E : J → ℝ → ℝ) (β : ℝ)
    (hm : Measurable (weight W E β))
    (hf : (∫⁻ z, weight W E β z ∂(baseMeasure : Measure (J × ℝ))) < ⊤) :
    IsFiniteMeasure (weighted W E β) := by
  constructor
  unfold weighted
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact hf

theorem weighted_ae (W E : J → ℝ → ℝ) (β : ℝ)
    (hm : Measurable (weight W E β))
    (hp : ∀ᵐ z ∂(baseMeasure : Measure (J × ℝ)), 0 < W z.1 z.2)
    (P : J × ℝ → Prop) :
    (∀ᵐ z ∂weighted W E β, P z) ↔ ∀ᵐ z ∂(baseMeasure : Measure (J × ℝ)), P z := by
  unfold weighted
  rw [ae_withDensity_iff hm]
  constructor
  · intro h
    filter_upwards [h,hp] with z hz hw
    apply hz
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (mul_pos hw (Real.exp_pos _)))
  · intro h
    exact h.mono (fun _ hz _ => hz)

variable {Ω : Type*} [MeasurableSpace Ω]
abbrev H (μ : Measure Ω) := Lp ℝ 2 μ

def region (μ : Measure Ω) : Set (H μ) :=
  {f | ∀ᵐ z ∂μ, |f z| ≤ 1}

theorem region_nonempty (μ : Measure Ω) : (region μ).Nonempty := by
  refine ⟨0,?_⟩
  change ∀ᵐ z ∂μ, |(0 : H μ) z| ≤ 1
  filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ)] with z hz
  rw [hz]; norm_num

theorem region_convex (μ : Measure Ω) : Convex ℝ (region μ) := by
  intro f hf g hg a b ha hb hab
  change ∀ᵐ z ∂μ, |(a • f+b • g) z| ≤ 1
  filter_upwards [Lp.coeFn_add (a • f) (b • g), Lp.coeFn_smul a f,
    Lp.coeFn_smul b g,hf,hg] with z hsum hfa hgb h1 h2
  change (a • f+b • g) z = (a • f) z+(b • g) z at hsum
  change (a • f) z = a*f z at hfa
  change (b • g) z = b*g z at hgb
  rw [hsum,hfa,hgb]
  calc
    _ ≤ |a*f z|+|b*g z| := abs_add_le _ _
    _ ≤ a*1+b*1 := by
      rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
      exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    _ = 1 := by linarith

theorem region_norm_bound (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : H μ) (hf : f ∈ region μ) :
    ‖f‖ ≤ measureUnivNNReal μ ^ ((2 : ℝ≥0∞).toReal)⁻¹ * (1 : ℝ) := by
  apply Lp.norm_le_of_ae_bound (by norm_num)
  change ∀ᵐ z ∂μ, |f z| ≤ 1 at hf
  exact hf.mono (fun _ h => by simpa only [Real.norm_eq_abs] using h)

-- Classical L2 subsequence theorem, isolated rather than assuming closedness.
def AESubsequence (μ : Measure Ω) : Prop :=
  ∀ (f : ℕ → H μ) (g : H μ), Tendsto f atTop (𝓝 g) →
    ∃ n : ℕ → ℕ, StrictMono n ∧
      ∀ᵐ z ∂μ, Tendsto (fun k => f (n k) z) atTop (𝓝 (g z))

theorem tp08_aeSubsequence_proved (μ : Measure Ω) : AESubsequence μ := by
  intro f g h
  exact (MeasureTheory.tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae

set_option synthInstance.maxHeartbeats 200000 in
theorem region_closed (μ : Measure Ω) (hs : AESubsequence μ) :
    IsClosed (region μ) := by
  apply IsSeqClosed.isClosed
  intro f g hf ht
  obtain ⟨n,hn,hlim⟩ := hs f g ht
  have hall : ∀ᵐ z ∂μ, ∀ k : ℕ, |f (n k) z| ≤ 1 :=
    ae_all_iff.2 (fun k => hf (n k))
  filter_upwards [hall,hlim] with z hz hlimz
  exact le_of_tendsto hlimz.abs (Eventually.of_forall hz)

def encodeBounded (μ : Measure Ω) [IsFiniteMeasure μ]
    (g : Ω → ℝ) (hm : AEStronglyMeasurable g μ)
    (hb : ∀ᵐ z ∂μ, |g z| ≤ 1) : H μ :=
  (MemLp.of_bound hm 1 (hb.mono (fun _ h => by simpa only [Real.norm_eq_abs] using h))).toLp g

theorem encodeBounded_ae (μ : Measure Ω) [IsFiniteMeasure μ]
    (g : Ω → ℝ) (hm : AEStronglyMeasurable g μ)
    (hb : ∀ᵐ z ∂μ, |g z| ≤ 1) :
    encodeBounded μ g hm hb =ᵐ[μ] g :=
  MemLp.coeFn_toLp _

theorem encodeBounded_mem (μ : Measure Ω) [IsFiniteMeasure μ]
    (g : Ω → ℝ) (hm : AEStronglyMeasurable g μ)
    (hb : ∀ᵐ z ∂μ, |g z| ≤ 1) :
    encodeBounded μ g hm hb ∈ region μ := by
  filter_upwards [encodeBounded_ae μ g hm hb,hb] with z hz h
  rw [hz]; exact h

-- Countable disjoint-union AE and measurability interfaces. These are
-- standard measure-space facts, not response or admissibility assumptions.
def RowAE (μ : Measure (J × ℝ)) : Prop :=
  ∀ P : J × ℝ → Prop, (∀ᵐ z ∂μ, P z) ↔ ∀ j, ∀ᵐ u ∂μh, P (j,u)

theorem tp07_rowAE_proved [Countable J] :
    RowAE (baseMeasure : Measure (J × ℝ)) := by
  intro P
  rw [tp07_baseMeasure_rows, Measure.ae_sum_iff]
  constructor
  · intro h j
    exact ae_of_ae_map measurable_prodMk_left.aemeasurable (h j)
  · intro h
    have hall : ∀ᵐ u ∂μh, ∀ j, P (j,u) := ae_all_iff.mpr h
    let N : Set ℝ := {u | ¬ ∀ j, P (j,u)}
    have hN : μh N = 0 := ae_iff.mp hall
    let M := toMeasurable μh N
    have hM : μh M = 0 := (measure_toMeasurable N).trans hN
    have hm : MeasurableSet M := measurableSet_toMeasurable μh N
    have hsub : N ⊆ M := subset_toMeasurable μh N
    have hae : ∀ᵐ u ∂μh, u ∉ M := by
      rw [ae_iff]
      simpa only [not_not, Set.setOf_mem_eq] using hM
    intro j
    have hc : MeasurableSet {z : J × ℝ | z.2 ∉ M} :=
      measurable_snd hm.compl
    have ht : ∀ᵐ z ∂Measure.map (Prod.mk j) μh, z.2 ∉ M :=
      (ae_map_iff measurable_prodMk_left.aemeasurable hc).2 hae
    filter_upwards [ht] with z hz
    by_contra hn
    apply hz
    apply hsub
    intro hp
    exact hn (hp z.1)

def RowMeas (μ : Measure (J × ℝ)) : Prop :=
  ∀ g : J × ℝ → ℝ, (∀ j, AEMeasurable (fun u => g (j,u)) μh) →
    AEStronglyMeasurable g μ

theorem tp07_rowMeas_proved [Countable J] [MeasurableSingletonClass J]
    (μ : Measure (J × ℝ)) (ha : RowAE μ) : RowMeas μ := by
  classical
  intro g hg
  let G : J × ℝ → ℝ := fun z => (hg z.1).mk (fun u => g (z.1,u)) z.2
  have hG : Measurable G := by
    intro B hB
    have he : G ⁻¹' B = ⋃ j : J, ({j} : Set J) ×ˢ
        ((hg j).mk (fun u => g (j,u)) ⁻¹' B) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
      constructor
      · intro hz
        exact ⟨z.1, rfl, hz⟩
      · rintro ⟨j, hj, hz⟩
        subst j
        exact hz
    rw [he]
    exact MeasurableSet.iUnion (fun j =>
      (measurableSet_singleton j).prod ((hg j).measurable_mk hB))
  have hEq : g =ᵐ[μ] G := (ha _).2 (fun j => (hg j).ae_eq_mk)
  exact hG.stronglyMeasurable.aestronglyMeasurable.congr hEq.symm

def responseFunction (μ : Measure (J × ℝ))
    (D : Inputs J (region μ)) (K : Kernels J) (f : region μ) (z : J × ℝ) : ℝ :=
  Phi (band D) (positiveWrapper K) f z.1 z.2

theorem responseFunction_bound [Countable J] (μ : Measure (J × ℝ))
    (ha : RowAE μ) (D : Inputs J (region μ)) (K : Kernels J)
    (hb : (K.C/8)*(∑' j, budget (band D) j) ≤ 1) (f : region μ) :
    ∀ᵐ z ∂μ, |responseFunction μ D K f z| ≤ 1 := by
  apply (ha _).2
  intro j
  exact (response_bound D K hb j).mono (fun _ h => h f)

theorem responseFunction_meas [Countable J] (μ : Measure (J × ℝ))
    (hm : RowMeas μ) (D : Inputs J (region μ)) (K : Kernels J) (f : region μ) :
    AEStronglyMeasurable (responseFunction μ D K f) μ :=
  hm _ (fun j => response_measurable D K f j)

def hilbertMap [Countable J] (μ : Measure (J × ℝ)) [IsFiniteMeasure μ]
    (ha : RowAE μ) (hm : RowMeas μ) (D : Inputs J (region μ)) (K : Kernels J)
    (hb : (K.C/8)*(∑' j, budget (band D) j) ≤ 1) (f : region μ) : region μ :=
  ⟨encodeBounded μ (responseFunction μ D K f)
    (responseFunction_meas μ hm D K f) (responseFunction_bound μ ha D K hb f),
    encodeBounded_mem μ _ _ _⟩

theorem hilbertMap_ae [Countable J] (μ : Measure (J × ℝ)) [IsFiniteMeasure μ]
    (ha : RowAE μ) (hm : RowMeas μ) (D : Inputs J (region μ)) (K : Kernels J)
    (hb : (K.C/8)*(∑' j, budget (band D) j) ≤ 1) (f : region μ) :
    (fun z => (hilbertMap μ ha hm D K hb f).val z) =ᵐ[μ] responseFunction μ D K f :=
  encodeBounded_ae μ (responseFunction μ D K f)
    (responseFunction_meas μ hm D K f) (responseFunction_bound μ ha D K hb f)

end
end MacM.EMB.C02.Hilbert

namespace MacM.EMB.C02.Hilbert
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.ST.M03
variable {J : Type*} [MeasurableSpace J]

-- Standard counting-measure Tonelli interface, not a finiteness premise.
def RowTonelli : Prop :=
  ∀ g : J × ℝ → ℝ≥0∞, Measurable g →
    (∫⁻ z, g z ∂(baseMeasure : Measure (J × ℝ))) =
      ∑' j, ∫⁻ u, g (j,u) ∂μh

theorem tp07_rowTonelli_proved :
    RowTonelli (J := J) := by
  intro g hg
  rw [tp07_baseMeasure_rows]
  rw [lintegral_sum_measure]
  apply tsum_congr
  intro j
  exact lintegral_map hg measurable_prodMk_left

theorem finite_from_rows (W E : J → ℝ → ℝ) (β : ℝ)
    (ht : RowTonelli (J := J)) (hm : Measurable (weight W E β))
    (hs : (∑' j, ∫⁻ u, weight W E β (j,u) ∂μh) < ⊤) :
    IsFiniteMeasure (weighted W E β) := by
  apply weighted_finite W E β hm
  rw [ht _ hm]
  exact hs

theorem weighted_rows (W E : J → ℝ → ℝ) (β : ℝ)
    (hm : Measurable (weight W E β))
    (ha : RowAE (baseMeasure : Measure (J × ℝ)))
    (hp : ∀ j, ∀ᵐ u ∂μh, 0 < W j u) :
    RowAE (weighted W E β) := by
  intro P
  exact (weighted_ae W E β hm ((ha _).2 hp) P).trans (ha P)

def representative (μ : Measure (J × ℝ)) (f : region μ) : J × ℝ → ℝ :=
  (Lp.aestronglyMeasurable f.val).aemeasurable.mk (fun z => f.val z)

theorem representative_measurable (μ : Measure (J × ℝ)) (f : region μ) :
    Measurable (representative μ f) :=
  (Lp.aestronglyMeasurable f.val).aemeasurable.measurable_mk

theorem representative_ae (μ : Measure (J × ℝ)) (f : region μ) :
    (fun z => f.val z) =ᵐ[μ] representative μ f :=
  (Lp.aestronglyMeasurable f.val).aemeasurable.ae_eq_mk

theorem representative_row_bound (μ : Measure (J × ℝ)) (ha : RowAE μ)
    (f : region μ) (j : J) :
    ∀ᵐ u ∂μh, |representative μ f (j,u)| ≤ 1 := by
  have hglobal : ∀ᵐ z ∂μ, |representative μ f z| ≤ 1 := by
    have hf : ∀ᵐ z ∂μ, |f.val z| ≤ 1 := f.property
    filter_upwards [representative_ae μ f,hf] with z he hb
    rw [← he]
    exact hb
  exact (ha (fun z => |representative μ f z| ≤ 1)).1 hglobal j

structure NormalizedInputs (J : Type*) where
  p0 : J → ℝ → ℝ
  W : J → ℝ → ℝ
  p0meas : ∀ j : J, Measurable (p0 j)
  Wmeas : ∀ j : J, Measurable (W j)
  positive : ∀ j : J, ∀ᵐ u : ℝ ∂μh, 0 < W j u ∧ 0 < p0 j u-W j u
  upperLocal : ∀ (j : J) (R : ℝ), 0 ≤ R → IntegrableOn (fun u => p0 j u+W j u) (Icc 0 R) volume
  recInt : ∀ j : J, IntegrableOn (fun u => (p0 j u-W j u)⁻¹) (Ici 0) volume
  recSum : Summable (fun j => ∫ u in Ioi (0 : ℝ), (p0 j u-W j u)⁻¹ ∂volume)

def normalizedInputs (μ : Measure (J × ℝ)) (ha : RowAE μ)
    (P : NormalizedInputs J) : Inputs J (region μ) where
  L := fun j u => P.p0 j u-P.W j u
  U := fun j u => P.p0 j u+P.W j u
  p := fun f j u => P.p0 j u+P.W j u*representative μ f (j,u)
  Lmeas := fun j => (P.p0meas j).sub (P.Wmeas j)
  pmeas := fun f j => (P.p0meas j).add ((P.Wmeas j).mul
    ((representative_measurable μ f).comp (measurable_const.prodMk measurable_id)))
  lower := fun j => by
    filter_upwards [P.positive j] with u hu
    exact ⟨hu.2,by linarith [hu.1]⟩
  bounds := fun f j => by
    filter_upwards [P.positive j,representative_row_bound μ ha f j] with u hu hb
    obtain ⟨hl,hr⟩ := abs_le.mp hb
    have h1 := mul_le_mul_of_nonneg_left hl hu.1.le
    have h2 := mul_le_mul_of_nonneg_left hr hu.1.le
    exact ⟨by linarith,by linarith⟩
  upperLocal := P.upperLocal
  recInt := P.recInt
  recSum := P.recSum

theorem normalized_formula (μ : Measure (J × ℝ)) (ha : RowAE μ)
    (P : NormalizedInputs J) (f : region μ) (j : J) (u : ℝ) :
    ((band (normalizedInputs μ ha P)).p f j).p u =
      P.p0 j u+P.W j u*representative μ f (j,u) := rfl

theorem normalized_rep_independent (μ : Measure (J × ℝ)) (ha : RowAE μ)
    (P : NormalizedInputs J) (f : region μ) (g : J × ℝ → ℝ)
    (hg : g =ᵐ[μ] (fun z => f.val z)) (j : J) :
    (fun u => P.p0 j u+P.W j u*g (j,u)) =ᵐ[μh]
      (normalizedInputs μ ha P).p f j := by
  have he := (ha _).1 (hg.trans (representative_ae μ f)) j
  filter_upwards [he] with u hu
  change P.p0 j u+P.W j u*g (j,u) =
    P.p0 j u+P.W j u*representative μ f (j,u)
  rw [hu]

-- Terminal C02 assembly on the concrete weighted measure. Standard
-- row interfaces and subsequence theorem remain explicit.
theorem normalized_selfmap [Countable J] (P : NormalizedInputs J)
    (E : J → ℝ → ℝ) (β : ℝ)
    (ht : RowTonelli (J := J)) (hw : Measurable (weight P.W E β))
    (hs : (∑' j, ∫⁻ u, weight P.W E β (j,u) ∂μh) < ⊤)
    (ha : RowAE (baseMeasure : Measure (J × ℝ)))
    (hm : RowMeas (weighted P.W E β))
    (hc : AESubsequence (weighted P.W E β))
    (K : Kernels J)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1) :
    let μ := weighted P.W E β
    (region μ).Nonempty ∧ IsClosed (region μ) ∧ Convex ℝ (region μ) ∧
    (∃ M : ℝ, ∀ f ∈ region μ, ‖f‖ ≤ M) ∧
    ∃ T : region μ → region μ, ∀ f : region μ,
      (fun z => (T f).val z) =ᵐ[μ]
        responseFunction μ (normalizedInputs μ
          (weighted_rows P.W E β hw ha (fun j => (P.positive j).mono (fun _ h => h.1))) P) K f := by
  dsimp only
  let μ := weighted P.W E β
  letI : IsFiniteMeasure μ := finite_from_rows P.W E β ht hw hs
  let hr := weighted_rows P.W E β hw ha (fun j => (P.positive j).mono (fun _ h => h.1))
  let D := normalizedInputs μ hr P
  have hbudget : (K.C/8)*(∑' j, budget (band D) j) ≤ 1 := hb
  refine ⟨region_nonempty μ,region_closed μ hc,region_convex μ,?_,?_⟩
  · exact ⟨_,fun f hf => region_norm_bound μ f hf⟩
  · exact ⟨hilbertMap μ hr hm D K hbudget,hilbertMap_ae μ hr hm D K hbudget⟩

end
end MacM.EMB.C02.Hilbert

namespace MacM.EMB.C03
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.ST.M03

-- Core quantitative cell comparison in inverse coordinates.
-- Standard integration facts are explicit scalar premises, not a
-- premise of cell continuity. The two barycenters are unit means.
theorem inverse_cell_comparison (a b x y L d : ℝ)
    (hL : 0 ≤ L) (hd : 0 ≤ d)
    (hb : |a-b| ≤ d)
    (hk : |x-y| ≤ L*|a-b|)
    (I J : ℝ) (hi : |I-J| ≤ L*d) :
    |(x-I)-(y-J)| ≤ 2*L*d := by
  calc
    _ = |(x-y)-(I-J)| := by congr 1 <;> ring
    _ ≤ |x-y|+|I-J| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (x-y) (-(I-J))
    _ ≤ L*d+L*d := add_le_add (hk.trans (mul_le_mul_of_nonneg_left hb hL)) hi
    _ = _ := by ring

-- Common finite retention is inherited, not assumed. The only new
-- analytic input here is convergence of each individual cell uniformly
-- in the output variables; this must be discharged by inverse coupling.
def CellUniform {J X : Type*} (A : DensityBand J X) (K : KernelInputs J)
    (f : ℕ → X) (g : X) : Prop :=
  ∀ a : J × ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ i : J,
    ∀ᵐ v ∂μh, |term A K (f m) i v a-term A K g i v a| ≤ ε

theorem finite_retention_uniform {J X : Type*} [Countable J]
    (A : DensityBand J X) (K : KernelInputs J)
    (f : ℕ → X) (g : X) (hc : CellUniform A K f g)
    (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ i : J,
      ∀ᵐ v ∂μh, |Phi A K (f m) i v-Phi A K g i v| ≤ ε := by
  classical
  obtain ⟨S,hS⟩ := uniform_retained_error A K (ε/2) (by linarith)
  let δ := ε/(2*((S.card : ℝ)+1))
  have hδ : 0 < δ := div_pos he (by positivity)
  choose N hN using fun a : J × ℕ => hc a δ hδ
  refine ⟨S.sup N,?_⟩
  intro m hm i
  have hall : ∀ᵐ v ∂μh, ∀ a : J × ℕ, a ∈ S →
      |term A K (f m) i v a-term A K g i v a| ≤ δ := by
    apply ae_all_iff.2
    intro a
    by_cases ha : a ∈ S
    · exact (hN a m (le_trans (Finset.le_sup (f := N) ha) hm) i).mono
        (fun _ h _ => h)
    · exact Eventually.of_forall (fun _ h => (ha h).elim)
  filter_upwards [hS i,hall] with v ht hv
  let x := ∑ a ∈ S, term A K (f m) i v a
  let y := ∑ a ∈ S, term A K g i v a
  have hxy : |x-y| ≤ (S.card : ℝ)*δ := by
    dsimp [x,y]
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ a ∈ S, |term A K (f m) i v a-term A K g i v a| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ S, δ := Finset.sum_le_sum (fun a ha => hv a ha)
      _ = _ := by simp
  have hsmall : (S.card : ℝ)*δ ≤ ε/2 := by
    dsimp [δ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < 2*((S.card : ℝ)+1) by positivity)).2
    nlinarith
  calc
    _ = |(Phi A K (f m) i v-x)+(x-y)+(y-Phi A K g i v)| := by congr 1 <;> ring
    _ ≤ |Phi A K (f m) i v-x|+|x-y|+|y-Phi A K g i v| :=
      (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _ ≤ ε/2/2+ε/2+ε/2/2 := by
      apply add_le_add
      · exact add_le_add (ht (f m)) (hxy.trans hsmall)
      · rw [abs_sub_comm]
        exact ht g
    _ = ε := by ring
end
end MacM.EMB.C03

namespace MacM.EMB.C03
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open Wariorge.Quantile Wariorge.QuantilePopulation
open MacM.ST.M03 MacM.EMB.C01

-- Classical inverse bracketing, monotone uniform convergence on compact
-- intervals, substitution, mean-value theorem and unit-mass integral
-- comparison are supplied as explicit standard interfaces.
def InverseUniform (P : ℕ → HalfLineDensity) (Q : HalfLineDensity) : Prop :=
  ∀ n : ℕ, ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ m ≥ N,
    ∀ s ∈ Icc (n : ℝ) ((n : ℝ)+1), |inverse (P m) s-inverse Q s| ≤ e

def ClassicalInverseBridge : Prop :=
  ∀ (P : ℕ → HalfLineDensity) (Q : HalfLineDensity),
    (∀ u : ℝ, 0 ≤ u → Tendsto (fun m => cumulative (P m).p u) atTop
      (𝓝 (cumulative Q.p u))) → InverseUniform P Q

theorem classical_inverse_bridge_proved : ClassicalInverseBridge := by
  intro P Q h
  exact MacM.EMB.C01.inverse_uniform_from_cumulative P Q h

-- Standard unit-interval integral comparison and barycenter identity.
def UnitMeanComparison : Prop :=
  ∀ (P Q : HalfLineDensity) (n : ℕ) (d : ℝ),
    (∀ s ∈ Icc (n : ℝ) ((n : ℝ)+1), |inverse P s-inverse Q s| ≤ d) →
    |MacM.ST.M02.center P n-MacM.ST.M02.center Q n| ≤ d

-- Classical affine normalization: subtract tangent at 1, use MVT
-- twice. The Lipschitz estimate is only on positive input coordinates.
def TangentLipschitz : Prop :=
  ∀ (k k1 k2 : ℝ → ℝ) (C R : ℝ),
    0 ≤ C → 1 ≤ R →
    (∀ u : ℝ, 0 < u → HasDerivAt k (k1 u) u) →
    (∀ u : ℝ, 0 < u → HasDerivAt k1 (k2 u) u) →
    (∀ u : ℝ, 0 < u → |k2 u| ≤ C) →
    ∀ x y : ℝ, 0 < x → x ≤ R → 0 < y → y ≤ R →
      |(k x-k1 1*x)-(k y-k1 1*y)| ≤ C*R*|x-y|

-- Ordinary substitution and affine cancellation, for the actual
-- response; this interface asserts an identity, not convergence.
def InverseResponseIdentity : Prop :=
  ∀ (P : HalfLineDensity) (n : ℕ) (k : ℝ → ℝ) (b : ℝ),
    Measurable k →
    (∀ x : ℝ, 0 < x → ContinuousAt k x) →
    IntegrableOn (fun s => k (inverse P s)-b*inverse P s)
      (Icc (n : ℝ) ((n : ℝ)+1)) volume →
    MacM.ST.M02.directResponse P n k =
      (k (MacM.ST.M02.center P n)-b*MacM.ST.M02.center P n) -
      ∫ s in Icc (n : ℝ) ((n : ℝ)+1),
        (k (inverse P s)-b*inverse P s) ∂volume


-- FV04: exact affine cancellation given a genuine substitution theorem.
-- This is a CONDITIONAL lemma: Substitution P has not been proved.
theorem inverse_response_of_substitution (P : HalfLineDensity) (n : ℕ)
    (k : ℝ → ℝ) (b : ℝ)
    (hsub : Substitution P)
    (hki : IntegrableOn (fun u => P.p u * k u)
      (Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1))) volume)
    (hxi : IntegrableOn (fun u => P.p u * u)
      (Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1))) volume) :
    MacM.ST.M02.directResponse P n k =
      (k (MacM.ST.M02.center P n)-b*MacM.ST.M02.center P n) -
      ∫ s in Icc (n : ℝ) ((n : ℝ)+1),
        (k (inverse P s)-b*inverse P s) ∂volume := by
  have hs : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hst : (n : ℝ) ≤ (n : ℝ)+1 := by linarith
  have hi : IntegrableOn (fun u => P.p u * (k u - b*u))
      (Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1))) volume := by
    have heq : (fun u => P.p u * (k u-b*u)) =
        (fun u => P.p u*k u-b*(P.p u*u)) := by
      funext u
      ring
    rw [heq]
    exact hki.sub (hxi.const_mul b)
  have hSub := (hsub (n : ℝ) ((n : ℝ)+1) hs hst
    (fun u => k u-b*u) hi).2
  have hInt :
      (∫ u in Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1)),
        P.p u*(k u-b*u) ∂volume) =
      (∫ u in Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1)),
        P.p u*k u ∂volume) -
        b*(∫ u in Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1)),
        P.p u*u ∂volume) := by
    have heq : (fun u => P.p u*(k u-b*u)) =
        (fun u => P.p u*k u-b*(P.p u*u)) := by
      funext u
      ring
    rw [heq, integral_sub hki (hxi.const_mul b), integral_const_mul]
  have hr : inverse P ((n : ℝ)+1) = boundary P (n+1) := by
    simpa only [Nat.cast_add,Nat.cast_one] using inverse_boundary P (n+1)
  unfold MacM.ST.M02.directResponse
  rw [hSub, hInt, inverse_boundary, hr,
    integral_Icc_eq_integral_Ico, integral_Icc_eq_integral_Ico]
  unfold MacM.ST.M02.center MacM.ST.M02.cell
  ring

-- R04: exact weighted transport for measurable real functions.
theorem tp06_weighted_integrable (P : HalfLineDensity) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (g : ℝ → ℝ) (hg : Measurable g) :
    IntegrableOn (fun s => g (inverse P s)) (Icc a b) volume ↔
    IntegrableOn (fun u => P.p u*g u) (Icc (inverse P a) (inverse P b)) volume := by
  have hp := local_integrable_cell P _ _ (inverse_spec P a ha).1 (inverse_mono P a b ha hab)
  have ht : ∀ᵐ x ∂(volume.restrict (Icc (inverse P a) (inverse P b))),
      ENNReal.ofReal (P.p x) < ∞ := Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top)
  rw [← tp06_map_integrable_iff P a b g hg, tp06_transport P a b ha hab]
  rw [integrable_withDensity_iff_integrable_smul₀' hp.aemeasurable.ennreal_ofReal ht]
  apply integrable_congr
  filter_upwards [local_positive_cell P _ _ (inverse_spec P a ha).1 (inverse_mono P a b ha hab)] with x hx
  rw [ENNReal.toReal_ofReal hx.le, smul_eq_mul]

theorem tp06_weighted_integral (P : HalfLineDensity) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (g : ℝ → ℝ) (hg : Measurable g) :
    (∫ s in Icc a b, g (inverse P s) ∂volume) =
      ∫ u in Icc (inverse P a) (inverse P b), P.p u*g u ∂volume := by
  have hp := local_integrable_cell P _ _ (inverse_spec P a ha).1 (inverse_mono P a b ha hab)
  have ht : ∀ᵐ x ∂(volume.restrict (Icc (inverse P a) (inverse P b))),
      ENNReal.ofReal (P.p x) < ∞ := Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top)
  rw [← integral_map (tp06_inverse_measurable P).aemeasurable hg.aestronglyMeasurable,
    tp06_transport P a b ha hab,
    integral_withDensity_eq_integral_toReal_smul₀ hp.aemeasurable.ennreal_ofReal ht g]
  apply integral_congr_ae
  filter_upwards [local_positive_cell P _ _ (inverse_spec P a ha).1 (inverse_mono P a b ha hab)] with x hx
  rw [ENNReal.toReal_ofReal hx.le, smul_eq_mul]

theorem tp06_inverse_response_proved : InverseResponseIdentity := by
  intro P n k b hm hcont hp
  have hs : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hst : (n : ℝ) ≤ (n : ℝ)+1 := by linarith
  have hg : Measurable (fun u : ℝ => k u-b*u) := hm.sub (measurable_const.mul measurable_id)
  have hi := (tp06_weighted_integrable P (n : ℝ) ((n : ℝ)+1) hs hst _ hg).mp hp
  have hxi : IntegrableOn (fun u => P.p u*u)
      (Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1))) volume := by
    have hr := (inverse_spec P ((n : ℝ)+1) (hs.trans hst)).1
    apply (Wariorge.ContinuityThermalOutput.local_mul_continuous P.p id _ (P.local_integrable _ hr) continuous_id).mono_set
    intro u hu
    exact ⟨(inverse_spec P (n : ℝ) hs).1.trans hu.1, hu.2⟩
  have hki : IntegrableOn (fun u => P.p u*k u)
      (Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1))) volume := by
    have he : (fun u => P.p u*k u) =
        (fun u => P.p u*(k u-b*u)+b*(P.p u*u)) := by
      funext u
      ring
    rw [he]
    exact hi.add (hxi.const_mul b)
  have hSub := tp06_weighted_integral P (n : ℝ) ((n : ℝ)+1) hs hst _ hg
  have hInt :
      (∫ u in Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1)),
        P.p u*(k u-b*u) ∂volume) =
      (∫ u in Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1)),
        P.p u*k u ∂volume) -
        b*(∫ u in Icc (inverse P (n : ℝ)) (inverse P ((n : ℝ)+1)),
          P.p u*u ∂volume) := by
    have heq : (fun u => P.p u*(k u-b*u)) =
        (fun u => P.p u*k u-b*(P.p u*u)) := by
      funext u
      ring
    rw [heq, integral_sub hki (hxi.const_mul b), integral_const_mul]
  have hr : inverse P ((n : ℝ)+1) = boundary P (n+1) := by
    simpa only [Nat.cast_add,Nat.cast_one] using inverse_boundary P (n+1)
  unfold MacM.ST.M02.directResponse
  rw [hSub, hInt, inverse_boundary, hr,
    integral_Icc_eq_integral_Ico, integral_Icc_eq_integral_Ico]
  unfold MacM.ST.M02.center MacM.ST.M02.cell
  ring

-- Standard integral comparison on a unit interval. Explicit
-- integrability avoids the totalized-integral pitfall.
def UnitIntegralComparison : Prop :=
  ∀ (g h : ℝ → ℝ) (n : ℕ) (D : ℝ),
    IntegrableOn g (Icc (n : ℝ) ((n : ℝ)+1)) volume →
    IntegrableOn h (Icc (n : ℝ) ((n : ℝ)+1)) volume →
    (∀ᵐ s ∂(volume.restrict (Icc (n : ℝ) ((n : ℝ)+1))), |g s-h s| ≤ D) →
    |(∫ s in Icc (n : ℝ) ((n : ℝ)+1), g s ∂volume) -
      (∫ s in Icc (n : ℝ) ((n : ℝ)+1), h s ∂volume)| ≤ D

-- FV05-R01: unit-cell comparison and transported barycenter.
theorem tp07_unit_integral_proved : UnitIntegralComparison := by
  intro g h n D hg hh hp
  let S := Icc (n : ℝ) ((n : ℝ)+1)
  let μ := volume.restrict S
  have hm : μ Set.univ = 1 := by
    simp [μ, S, Measure.restrict_apply, Real.volume_Icc]
  letI : IsFiniteMeasure μ := ⟨by rw [hm]; exact ENNReal.one_lt_top⟩
  have hb := norm_integral_le_of_norm_le (μ := μ)
    (f := fun x => g x-h x)
    (integrable_const D : Integrable (fun _ : ℝ => D) μ) (by
      filter_upwards [hp] with x hx
      simpa only [Real.norm_eq_abs] using hx)
  rw [integral_sub hg hh, integral_const] at hb
  have hreal : μ.real Set.univ = 1 := by
    simp [Measure.real, hm]
  rw [hreal, one_smul] at hb
  simpa only [Real.norm_eq_abs] using hb

theorem tp07_center_transport (P : HalfLineDensity) (n : ℕ) :
    MacM.ST.M02.center P n =
      ∫ s in Icc (n : ℝ) ((n : ℝ)+1), inverse P s ∂volume := by
  have hs : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have ht : (n : ℝ) ≤ (n : ℝ)+1 := by linarith
  have hr : inverse P ((n : ℝ)+1) = boundary P (n+1) := by
    simpa only [Nat.cast_add,Nat.cast_one] using inverse_boundary P (n+1)
  have h := tp06_weighted_integral P (n : ℝ) ((n : ℝ)+1) hs ht id measurable_id
  rw [inverse_boundary, hr] at h
  unfold MacM.ST.M02.center MacM.ST.M02.cell
  rw [← integral_Icc_eq_integral_Ico]
  exact h.symm

theorem tp07_inverse_cell_integrable (P : HalfLineDensity) (n : ℕ) :
    IntegrableOn (inverse P) (Icc (n : ℝ) ((n : ℝ)+1)) volume := by
  have hs : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have ht : (n : ℝ) ≤ (n : ℝ)+1 := by linarith
  apply (tp06_weighted_integrable P (n : ℝ) ((n : ℝ)+1) hs ht id measurable_id).mpr
  apply (Wariorge.ContinuityThermalOutput.local_mul_continuous P.p id _
    (P.local_integrable _ (inverse_spec P _ (hs.trans ht)).1) continuous_id).mono_set
  intro x hx
  exact ⟨(inverse_spec P _ hs).1.trans hx.1,hx.2⟩

theorem tp07_unit_mean_proved : UnitMeanComparison := by
  intro P Q n d h
  rw [tp07_center_transport P n, tp07_center_transport Q n]
  apply tp07_unit_integral_proved _ _ n d
    (tp07_inverse_cell_integrable P n) (tp07_inverse_cell_integrable Q n)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact h x hx

-- Quantitative response comparison using actual inverse representation.
-- Standard integral estimates and tangent Lipschitz bound are separate.
theorem actual_inverse_comparison (P Q : HalfLineDensity) (n : ℕ)
    (k : ℝ → ℝ) (b L d : ℝ) (hL : 0 ≤ L) (hd : 0 ≤ d)
    (hmean : |MacM.ST.M02.center P n-MacM.ST.M02.center Q n| ≤ d)
    (hkernel : |(k (MacM.ST.M02.center P n)-b*MacM.ST.M02.center P n)-
      (k (MacM.ST.M02.center Q n)-b*MacM.ST.M02.center Q n)| ≤ L*|MacM.ST.M02.center P n-MacM.ST.M02.center Q n|)
    (hid : InverseResponseIdentity) (hm : Measurable k)
    (hcont : ∀ x : ℝ, 0 < x → ContinuousAt k x)
    (hint : UnitIntegralComparison)
    (hp : IntegrableOn (fun s => k (inverse P s)-b*inverse P s)
      (Icc (n : ℝ) ((n : ℝ)+1)) volume)
    (hq : IntegrableOn (fun s => k (inverse Q s)-b*inverse Q s)
      (Icc (n : ℝ) ((n : ℝ)+1)) volume)
    (hpoint : ∀ᵐ s ∂(volume.restrict (Icc (n : ℝ) ((n : ℝ)+1))),
      |(k (inverse P s)-b*inverse P s)-(k (inverse Q s)-b*inverse Q s)| ≤ L*d) :
    |MacM.ST.M02.directResponse P n k-MacM.ST.M02.directResponse Q n k| ≤ 2*L*d := by
  rw [hid P n k b hm hcont hp,hid Q n k b hm hcont hq]
  exact inverse_cell_comparison _ _ _ _ L d hL hd hmean hkernel _ _
    (hint _ _ n _ hp hq hpoint)

-- The finite-window geometric inputs to the preceding comparison are
-- recorded explicitly; they must be connected to certified quantiles.
def WindowGeometry (P Q : HalfLineDensity) (n : ℕ) (R : ℝ) : Prop :=
  (0 < MacM.ST.M02.center P n ∧ MacM.ST.M02.center P n ≤ R) ∧
  (0 < MacM.ST.M02.center Q n ∧ MacM.ST.M02.center Q n ≤ R) ∧
  ∀ᵐ s ∂(volume.restrict (Icc (n : ℝ) ((n : ℝ)+1))),
    s ∈ Icc (n : ℝ) ((n : ℝ)+1) ∧
    0 < inverse P s ∧ inverse P s ≤ R ∧
    0 < inverse Q s ∧ inverse Q s ≤ R

theorem window_response_bound (P Q : HalfLineDensity) (n : ℕ)
    (k k1 k2 : ℝ → ℝ) (C R d : ℝ)
    (hC : 0 ≤ C) (hR : 1 ≤ R) (hd : 0 ≤ d)
    (hg : WindowGeometry P Q n R)
    (hclose : ∀ s ∈ Icc (n : ℝ) ((n : ℝ)+1), |inverse P s-inverse Q s| ≤ d)
    (hm : Measurable k)
    (h1 : ∀ u : ℝ, 0 < u → HasDerivAt k (k1 u) u)
    (h2 : ∀ u : ℝ, 0 < u → HasDerivAt k1 (k2 u) u)
    (hc : ∀ u : ℝ, 0 < u → |k2 u| ≤ C)
    (hmean : UnitMeanComparison) (hlip : TangentLipschitz)
    (hid : InverseResponseIdentity) (hint : UnitIntegralComparison)
    (hp : IntegrableOn (fun s => k (inverse P s)-k1 1*inverse P s)
      (Icc (n : ℝ) ((n : ℝ)+1)) volume)
    (hq : IntegrableOn (fun s => k (inverse Q s)-k1 1*inverse Q s)
      (Icc (n : ℝ) ((n : ℝ)+1)) volume) :
    |MacM.ST.M02.directResponse P n k-MacM.ST.M02.directResponse Q n k| ≤ 2*(C*R)*d := by
  have hl := hlip k k1 k2 C R hC hR h1 h2 hc
  apply actual_inverse_comparison P Q n k (k1 1) (C*R) d
    (mul_nonneg hC (by linarith)) hd (hmean P Q n d hclose)
    (hl _ _ hg.1.1 hg.1.2 hg.2.1.1 hg.2.1.2) hid hm
    (fun x hx => (h1 x hx).continuousAt) hint hp hq
  filter_upwards [hg.2.2] with s hs
  exact (hl _ _ hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2).trans
    (mul_le_mul_of_nonneg_left (hclose s hs.1) (mul_nonneg hC (by linarith)))

end
end MacM.EMB.C03

namespace MacM.EMB.C03
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open Wariorge.Quantile Wariorge.QuantilePopulation
open MacM.ST.M03 MacM.EMB.C01

-- Classical support and integrability facts for inverse coordinates.
-- No convergence or response estimate is included in these interfaces.
def WindowSupport : Prop :=
  ∀ (P Q : HalfLineDensity) (n : ℕ) (R : ℝ),
    boundary P (n+1) ≤ R → boundary Q (n+1) ≤ R →
    WindowGeometry P Q n R

def InverseIntegrable : Prop :=
  ∀ (P : HalfLineDensity) (n : ℕ) (k : ℝ → ℝ) (b : ℝ),
    Measurable k → (∀ x : ℝ, 0 < x → ContinuousAt k x) →
    (∀ x : ℝ, 0 < x → ∃ M : ℝ, ∀ y : ℝ, 0 < y → y ≤ x → |k y| ≤ M) →
    IntegrableOn (fun s => k (inverse P s)-b*inverse P s)
      (Icc (n : ℝ) ((n : ℝ)+1)) volume

theorem tp07_inverse_positive (P : HalfLineDensity) (s : ℝ) (hs : 0 < s) :
    0 < inverse P s := by
  obtain ⟨hn,he⟩ := inverse_spec P s hs.le
  by_contra! h
  rw [le_antisymm h hn, cumulative_zero] at he
  linarith

theorem tp07_cell_support (P : HalfLineDensity) (n : ℕ) :
    ∀ᵐ s ∂(volume.restrict (Icc (n : ℝ) ((n : ℝ)+1))),
      s ∈ Icc (n : ℝ) ((n : ℝ)+1) ∧
      0 < inverse P s ∧ inverse P s ≤ boundary P (n+1) := by
  let S := Icc (n : ℝ) ((n : ℝ)+1)
  have hz : (volume.restrict S) {0} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null (inter_subset_left) (by simp)
  have hn : ∀ᵐ s ∂(volume.restrict S), s ≠ 0 := by
    rw [ae_iff]
    simpa using hz
  filter_upwards [ae_restrict_mem (μ := volume) (s := S) measurableSet_Icc, hn] with s hs hne
  have hs0 : 0 ≤ s := (Nat.cast_nonneg n).trans hs.1
  have hb := inverse_mono P s ((n : ℝ)+1) hs0 hs.2
  have hr : inverse P ((n : ℝ)+1) = boundary P (n+1) := by
    simpa only [Nat.cast_add,Nat.cast_one] using inverse_boundary P (n+1)
  exact ⟨hs,tp07_inverse_positive P s (lt_of_le_of_ne hs0 (Ne.symm hne)),hb.trans_eq hr⟩

theorem tp07_center_bounds (P : HalfLineDensity) (n : ℕ) :
    0 < MacM.ST.M02.center P n ∧ MacM.ST.M02.center P n ≤ boundary P (n+1) := by
  let S := Icc (n : ℝ) ((n : ℝ)+1)
  let μ := volume.restrict S
  have hm : μ Set.univ = 1 := by
    simp [μ, S, Measure.restrict_apply, Real.volume_Icc]
  letI : IsProbabilityMeasure μ := ⟨hm⟩
  have hi : Integrable (inverse P) μ := tp07_inverse_cell_integrable P n
  have hp : ∀ᵐ s ∂μ, 0 < inverse P s := by
    filter_upwards [tp07_cell_support P n] with s hs
    exact hs.2.1
  have hb : ∀ᵐ s ∂μ, inverse P s ≤ boundary P (n+1) := by
    filter_upwards [tp07_cell_support P n] with s hs
    exact hs.2.2
  rw [tp07_center_transport]
  constructor
  · have hn : 0 ≤ᵐ[μ] inverse P := hp.mono (fun _ h => h.le)
    have hnn := integral_nonneg_of_ae hn
    by_contra! hle
    have he : (∫ s, inverse P s ∂μ) = 0 := le_antisymm hle hnn
    have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp he
    have hf : ∀ᵐ s ∂μ, False := by
      filter_upwards [hp,hz] with s hs heq
      exact (ne_of_gt hs) heq
    have hzero : μ Set.univ = 0 := by simpa [ae_iff] using hf
    rw [hm] at hzero
    exact one_ne_zero hzero
  · have h := integral_mono_ae hi (integrable_const (boundary P (n+1))) hb
    rw [integral_const] at h
    have hr : μ.real Set.univ = 1 := by simp [Measure.real, hm]
    rwa [hr, one_smul] at h

theorem tp07_window_support_proved : WindowSupport := by
  intro P Q n R hP hQ
  obtain ⟨hp,hp'⟩ := tp07_center_bounds P n
  obtain ⟨hq,hq'⟩ := tp07_center_bounds Q n
  refine ⟨⟨hp,hp'.trans hP⟩,⟨hq,hq'.trans hQ⟩,?_⟩
  filter_upwards [tp07_cell_support P n,tp07_cell_support Q n] with s hs ht
  exact ⟨hs.1,hs.2.1,hs.2.2.trans hP,ht.2.1,ht.2.2.trans hQ⟩

theorem tp07_inverse_integrable_proved : InverseIntegrable := by
  intro P n k b hk hc hb
  let S := Icc (n : ℝ) ((n : ℝ)+1)
  let μ := volume.restrict S
  have hm : μ Set.univ = 1 := by
    simp [μ, S, Measure.restrict_apply, Real.volume_Icc]
  letI : IsFiniteMeasure μ := ⟨by rw [hm]; exact ENNReal.one_lt_top⟩
  have hpos : 0 < boundary P (n+1) :=
    (boundary_spec P n).1.trans_lt (boundary_strictMono P (Nat.lt_succ_self n))
  obtain ⟨M,hM⟩ := hb _ hpos
  have hi : Integrable (fun s => k (inverse P s)) μ := by
    apply (integrable_const M : Integrable (fun _ : ℝ => M) μ).mono'
      (hk.comp (tp06_inverse_measurable P)).aestronglyMeasurable
    filter_upwards [tp07_cell_support P n] with s hs
    rw [Real.norm_eq_abs]
    exact hM _ hs.2.1 hs.2.2
  exact hi.sub ((tp07_inverse_cell_integrable P n).const_mul b)

-- Standard consequence of the mean-value theorem on the positive ray.
def KernelLocalBound : Prop :=
  ∀ (k k1 k2 : ℝ → ℝ) (C : ℝ),
    (∀ u : ℝ, 0 < u → HasDerivAt k (k1 u) u) →
    (∀ u : ℝ, 0 < u → HasDerivAt k1 (k2 u) u) →
    (∀ u : ℝ, 0 < u → |k2 u| ≤ C) →
    ∀ x : ℝ, 0 < x → ∃ M : ℝ, ∀ y : ℝ, 0 < y → y ≤ x → |k y| ≤ M

theorem tp07_ray_slope_bound (f d : ℝ → ℝ) (B R : ℝ)
    (hB : 0 ≤ B) (hd : ∀ z : ℝ, 0 < z → HasDerivAt f (d z) z)
    (hb : ∀ z : ℝ, 0 < z → z ≤ R → |d z| ≤ B)
    (x y : ℝ) (hx : 0 < x) (hxR : x ≤ R) (hy : 0 < y) (hyR : y ≤ R) :
    |f x-f y| ≤ B*|x-y| := by
  have aux : ∀ a b : ℝ, 0 < a → b ≤ R → a < b →
      |f b-f a| ≤ B*|b-a| := by
    intro a b ha hb' hab
    obtain ⟨z,hz,he⟩ := Wariorge.CellTaylor.slope_witness f d a b a b
      ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ hab
      (fun z hz => hd z (ha.trans_le hz.1))
    rw [he,abs_mul]
    exact mul_le_mul_of_nonneg_right (hb z (ha.trans hz.1) (hz.2.le.trans hb')) (abs_nonneg _)
  rcases lt_trichotomy x y with h | h | h
  · simpa only [abs_sub_comm] using aux x y hx hyR h
  · subst y
    simp
  · exact aux y x hy hxR h

theorem tp07_tangent_lipschitz_proved : TangentLipschitz := by
  intro k k1 k2 C R hC hR h1 h2 hc x y hx hxR hy hyR
  apply tp07_ray_slope_bound (fun z => k z-k1 1*z) (fun z => k1 z-k1 1)
    (C*R) R (mul_nonneg hC (by linarith))
  · intro z hz
    simpa only [mul_one] using (h1 z hz).sub ((hasDerivAt_id z).const_mul (k1 1))
  · intro z hz hzR
    have h := tp07_ray_slope_bound k1 k2 C R hC h2 (fun z hz _ => hc z hz)
      z 1 hz hzR (by norm_num) hR
    exact h.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,by linarith⟩) hC)
  · exact hx
  · exact hxR
  · exact hy
  · exact hyR

theorem tp07_kernel_local_bound_proved : KernelLocalBound := by
  intro k k1 k2 C h1 h2 hc x hx
  have hC : 0 ≤ C := (abs_nonneg (k2 1)).trans (hc 1 (by norm_num))
  let R := max 1 x
  have hR : 1 ≤ R := le_max_left _ _
  have hxR : x ≤ R := le_max_right _ _
  refine ⟨C*R*R + |k 1-k1 1| + |k1 1| * R, ?_⟩
  intro y hy hyx
  have hyR := hyx.trans hxR
  have h := tp07_tangent_lipschitz_proved k k1 k2 C R hC hR h1 h2 hc
    y 1 hy hyR (by norm_num) hR
  have hd : |y-1| ≤ R := abs_le.mpr ⟨by linarith,by linarith⟩
  have h' := h.trans (mul_le_mul_of_nonneg_left hd (mul_nonneg hC (by linarith)))
  calc
    |k y| = |((k y-k1 1*y)-(k 1-k1 1*1))+(k 1-k1 1*1)+k1 1*y| := by congr 1 <;> ring
    _ ≤ |(k y-k1 1*y)-(k 1-k1 1*1)|+|k 1-k1 1*1|+|k1 1*y| :=
      (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _ ≤ C*R*R + |k 1-k1 1| + |k1 1| * R := by
      rw [mul_one,abs_mul,abs_of_pos hy]
      simp only [mul_one] at h'
      exact add_le_add (add_le_add_right h' _) (mul_le_mul_of_nonneg_left hyR (abs_nonneg _))

theorem cells_from_cumulative {J X : Type*} [Countable J]
    (A : DensityBand J X) (K : KernelInputs J) (f : ℕ → X) (g : X)
    (hcum : ∀ j u, 0 ≤ u → Tendsto (fun m => cumulative (A.p (f m) j).p u)
      atTop (𝓝 (cumulative (A.p g j).p u)))
    (hinv : ClassicalInverseBridge) (hwin : WindowSupport)
    (hmean : UnitMeanComparison) (hlip : TangentLipschitz)
    (hid : InverseResponseIdentity) (hint : UnitIntegralComparison)
    (hi : InverseIntegrable) (hkb : KernelLocalBound) :
    CellUniform A K f g := by
  intro a e he
  let P := fun m => A.p (f m) a.1
  let Q := A.p g a.1
  let R := max 1 (boundary Q (a.2+1)+1)
  have hR : 1 ≤ R := le_max_left _ _
  have hQ : boundary Q (a.2+1) ≤ R := by
    exact le_trans (by linarith) (le_max_right _ _)
  let d := min 1 (e/(2*(K.C*R)+1))
  have hCR : 0 ≤ K.C*R := mul_nonneg K.C_pos.le (by linarith)
  have hd : 0 < d := lt_min (by norm_num) (div_pos he (by linarith))
  obtain ⟨N,hN⟩ := hinv P Q (hcum a.1) a.2 d hd
  refine ⟨N,?_⟩
  intro m hm i
  have hclose := hN m hm
  have hend := hclose ((a.2 : ℝ)+1) ⟨by linarith,le_rfl⟩
  have heq (p : HalfLineDensity) : inverse p ((a.2 : ℝ)+1) = boundary p (a.2+1) := by
    simpa only [Nat.cast_add,Nat.cast_one] using inverse_boundary p (a.2+1)
  rw [heq,heq] at hend
  have hP : boundary (P m) (a.2+1) ≤ R := by
    have h := (abs_le.mp hend).2
    have hd1 : d ≤ 1 := min_le_left _ _
    have hr := le_max_right (1:ℝ) (boundary Q (a.2+1)+1)
    linarith
  filter_upwards [K.slice_good i a.1] with v hv
  have hk := kernel_slice_measurable K i a.1 v
  have hcont := fun x hx => (hv.1 x hx).continuousAt
  have hbound := hkb _ _ _ K.C hv.1 hv.2.1 hv.2.2
  have hh := window_response_bound (P m) Q a.2 (K.k i a.1 v)
    (K.k1 i a.1 v) (K.k2 i a.1 v) K.C R d K.C_pos.le hR hd.le
    (hwin _ _ _ _ hP hQ) hclose hk hv.1 hv.2.1 hv.2.2
    hmean hlip hid hint (hi _ _ _ _ hk hcont hbound) (hi _ _ _ _ hk hcont hbound)
  change |response A (f m) a.1 a.2 (K.k i a.1 v)-
    response A g a.1 a.2 (K.k i a.1 v)| ≤ e
  rw [MacM.ST.M02.response_formula,MacM.ST.M02.response_formula]
  apply hh.trans
  have hden : 0 < 2*(K.C*R)+1 := by linarith
  have hd2 : d ≤ e/(2*(K.C*R)+1) := min_le_right _ _
  have hh2 := (le_div_iff₀ hden).mp hd2
  nlinarith

theorem full_uniform_from_cumulative {J X : Type*} [Countable J]
    (A : DensityBand J X) (K : KernelInputs J) (f : ℕ → X) (g : X)
    (hcum : ∀ j u, 0 ≤ u → Tendsto (fun m => cumulative (A.p (f m) j).p u)
      atTop (𝓝 (cumulative (A.p g j).p u)))
    (hinv : ClassicalInverseBridge) (hwin : WindowSupport)
    (hmean : UnitMeanComparison) (hlip : TangentLipschitz)
    (hid : InverseResponseIdentity) (hint : UnitIntegralComparison)
    (hi : InverseIntegrable) (hkb : KernelLocalBound)
    (e : ℝ) (he : 0 < e) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ i : J,
      ∀ᵐ v ∂μh, |Phi A K (f m) i v-Phi A K g i v| ≤ e :=
  finite_retention_uniform A K f g
    (cells_from_cumulative A K f g hcum hinv hwin hmean hlip hid hint hi hkb) e he

end
end MacM.EMB.C03

namespace MacM.EMB.C03
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open Wariorge.Quantile MacM.ST.M03
open MacM.EMB.C02 MacM.EMB.C02.Hilbert

-- Classical Hilbert weak convergence is convergence against every
-- continuous real linear functional.
def WeakSeq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℕ → region μ) (g : region μ) : Prop :=
  ∀ l : H μ →L[ℝ] ℝ, Tendsto (fun m => l (f m).val) atTop (𝓝 (l g.val))

-- Standard bounded linear functional represented by the finite-window
-- inverse Boltzmann test. The identity is required on the actual band.
def CumulativeTest {J : Type*} [MeasurableSpace J]
    (μ : Measure (J × ℝ)) (ha : RowAE μ) (P : NormalizedInputs J) : Prop :=
  ∀ j u, 0 ≤ u → ∃ l : H μ →L[ℝ] ℝ, ∃ c : ℝ, ∀ f : region μ,
    cumulative ((band (normalizedInputs μ ha P)).p f j).p u = c+l f.val

def tp07_windowTest {J : Type*} (a : J → ℝ) (β : ℝ) (j : J) (R : ℝ) :
    J × ℝ → ℝ :=
  (({j} : Set J) ×ˢ Icc 0 R).indicator
    (fun z => Real.exp (β * (a j + z.2^2)))

theorem tp07_windowTest_measurable {J : Type*} [MeasurableSpace J]
    [MeasurableSingletonClass J] (a : J → ℝ) (β : ℝ) (j : J) (R : ℝ) :
    Measurable (tp07_windowTest a β j R) := by
  unfold tp07_windowTest
  exact (Real.continuous_exp.measurable.comp
    (measurable_const.mul (measurable_const.add (measurable_snd.pow_const 2)))).indicator
      ((measurableSet_singleton j).prod measurableSet_Icc)

theorem tp07_windowTest_bound {J : Type*} (a : J → ℝ) (β : ℝ)
    (j : J) (R : ℝ) (z : J × ℝ) :
    ‖tp07_windowTest a β j R z‖ ≤ Real.exp (|β| * (|a j| + R^2)) := by
  classical
  unfold tp07_windowTest
  by_cases hz : z ∈ ({j} : Set J) ×ˢ Icc 0 R
  · rw [Set.indicator_of_mem hz, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have h0 : 0 ≤ z.2 := hz.2.1
    have hR : z.2 ≤ R := hz.2.2
    have hs : z.2^2 ≤ R^2 := by nlinarith
    calc
      β * (a j + z.2^2) ≤ |β * (a j + z.2^2)| := le_abs_self _
      _ = |β| * |a j + z.2^2| := abs_mul _ _
      _ ≤ |β| * (|a j| + R^2) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        calc
          |a j + z.2^2| ≤ |a j| + |z.2^2| := abs_add_le _ _
          _ = |a j| + z.2^2 := by rw [abs_of_nonneg (sq_nonneg z.2)]
          _ ≤ |a j| + R^2 := add_le_add_left hs _
  · rw [Set.indicator_of_not_mem hz, norm_zero]
    exact (Real.exp_pos _).le

theorem tp07_windowTest_memLp {J : Type*} [MeasurableSpace J]
    [MeasurableSingletonClass J] (μ : Measure (J × ℝ)) [IsFiniteMeasure μ]
    (a : J → ℝ) (β : ℝ) (j : J) (R : ℝ) :
    MemLp (tp07_windowTest a β j R) 2 μ :=
  MemLp.of_bound (tp07_windowTest_measurable a β j R).stronglyMeasurable.aestronglyMeasurable
    (Real.exp (|β| * (|a j| + R^2)))
    (Filter.Eventually.of_forall (tp07_windowTest_bound a β j R))

def tp07_windowTestLp {J : Type*} [MeasurableSpace J]
    [MeasurableSingletonClass J] (μ : Measure (J × ℝ)) [IsFiniteMeasure μ]
    (a : J → ℝ) (β : ℝ) (j : J) (R : ℝ) : H μ :=
  (tp07_windowTest_memLp μ a β j R).toLp (tp07_windowTest a β j R)

theorem tp07_windowTestLp_ae {J : Type*} [MeasurableSpace J]
    [MeasurableSingletonClass J] (μ : Measure (J × ℝ)) [IsFiniteMeasure μ]
    (a : J → ℝ) (β : ℝ) (j : J) (R : ℝ) :
    tp07_windowTestLp μ a β j R =ᵐ[μ] tp07_windowTest a β j R :=
  MemLp.coeFn_toLp _

theorem tp07_window_cancel_pointwise {J : Type*}
    (W : J → ℝ → ℝ) (a : J → ℝ) (β : ℝ) (j : J) (R : ℝ)
    (g : J × ℝ → ℝ) (z : J × ℝ) (hW : 0 ≤ W z.1 z.2) :
    (weight W (fun k v => a k + v^2) β z).toReal *
        (tp07_windowTest a β j R z * g z) =
      (({j} : Set J) ×ˢ Icc 0 R).indicator
        (fun x => W x.1 x.2 * g x) z := by
  classical
  by_cases hz : z ∈ ({j} : Set J) ×ˢ Icc 0 R
  · have hj : z.1 = j := by
      simpa only [Set.mem_singleton_iff] using hz.1
    unfold tp07_windowTest weight
    rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
    rw [ENNReal.toReal_ofReal (mul_nonneg hW (Real.exp_pos _).le)]
    rw [hj]
    have hexp : Real.exp (-β * (a j + z.2^2)) *
        Real.exp (β * (a j + z.2^2)) = 1 := by
      rw [← Real.exp_add]
      convert Real.exp_zero using 1 <;> ring
    calc
      W j z.2 * Real.exp (-β * (a j + z.2^2)) *
          (Real.exp (β * (a j + z.2^2)) * g z) =
        W j z.2 * (Real.exp (-β * (a j + z.2^2)) *
            Real.exp (β * (a j + z.2^2))) * g z := by ring
      _ = W j z.2 * g z := by rw [hexp, mul_one]
  · unfold tp07_windowTest
    rw [Set.indicator_of_not_mem hz, Set.indicator_of_not_mem hz]
    simp

theorem tp07_window_cancel_integrable {J : Type*} [MeasurableSpace J]
    (W : J → ℝ → ℝ) (a : J → ℝ) (β : ℝ) (j : J) (R : ℝ)
    (g : J × ℝ → ℝ)
    (hw : Measurable (weight W (fun k v => a k + v^2) β))
    (hp : ∀ᵐ z ∂(baseMeasure : Measure (J × ℝ)), 0 < W z.1 z.2)
    (hg : Integrable (fun z => tp07_windowTest a β j R z * g z)
      (weighted W (fun k v => a k + v^2) β)) :
    Integrable ((({j} : Set J) ×ˢ Icc 0 R).indicator
        (fun z => W z.1 z.2 * g z)) (baseMeasure : Measure (J × ℝ)) := by
  have hfin : ∀ᵐ z ∂(baseMeasure : Measure (J × ℝ)),
        weight W (fun k v => a k + v^2) β z < ⊤ :=
    Filter.Eventually.of_forall (fun z => by
        unfold weight
        exact ENNReal.ofReal_lt_top)
  unfold weighted at hg
  have hi := (integrable_withDensity_iff_integrable_smul' hw hfin).mp hg
  apply hi.congr
  filter_upwards [hp] with z hz
  rw [smul_eq_mul]
  exact tp07_window_cancel_pointwise W a β j R g z hz.le

theorem tp07_window_cancel_integral {J : Type*} [MeasurableSpace J]
    (W : J → ℝ → ℝ) (a : J → ℝ) (β : ℝ) (j : J) (R : ℝ)
    (g : J × ℝ → ℝ)
    (hw : Measurable (weight W (fun k v => a k + v^2) β))
    (hp : ∀ᵐ z ∂(baseMeasure : Measure (J × ℝ)), 0 < W z.1 z.2) :
    (∫ z, tp07_windowTest a β j R z * g z
      ∂weighted W (fun k v => a k + v^2) β) =
    ∫ z, (({j} : Set J) ×ˢ Icc 0 R).indicator
      (fun x => W x.1 x.2 * g x) z ∂(baseMeasure : Measure (J × ℝ)) := by
  have hfin : ∀ᵐ z ∂(baseMeasure : Measure (J × ℝ)),
        weight W (fun k v => a k + v^2) β z < ⊤ :=
    Filter.Eventually.of_forall (fun z => by
        unfold weight
        exact ENNReal.ofReal_lt_top)
  unfold weighted
  rw [integral_withDensity_eq_integral_toReal_smul hw hfin]
  apply integral_congr_ae
  filter_upwards [hp] with z hz
  rw [smul_eq_mul]
  exact tp07_window_cancel_pointwise W a β j R g z hz.le

theorem tp07_window_row_isolation {J : Type*} [MeasurableSpace J]
    [MeasurableSingletonClass J] (j : J) (R : ℝ)
    (F : J × ℝ → ℝ) (hF : Measurable F)
    (hi : Integrable ((({j} : Set J) ×ˢ Icc 0 R).indicator F)
      (baseMeasure : Measure (J × ℝ))) :
    (∫ z, (({j} : Set J) ×ˢ Icc 0 R).indicator F z
      ∂(baseMeasure : Measure (J × ℝ))) =
      ∫ u in Icc 0 R, F (j,u) ∂μh := by
  classical
  let G := (({j} : Set J) ×ˢ Icc 0 R).indicator F
  have hG : Measurable G :=
    hF.indicator ((measurableSet_singleton j).prod measurableSet_Icc)
  change (∫ z, G z ∂(baseMeasure : Measure (J × ℝ))) = _
  change Integrable G (baseMeasure : Measure (J × ℝ)) at hi
  rw [tp07_baseMeasure_rows] at hi ⊢
  rw [integral_sum_measure hi]
  have hrow (k : J) :
      (∫ z, G z ∂Measure.map (Prod.mk k) μh) =
        if k = j then (∫ u in Icc 0 R, F (j,u) ∂μh) else 0 := by
    rw [integral_map_of_stronglyMeasurable measurable_prodMk_left
      hG.stronglyMeasurable]
    by_cases hk : k = j
    · subst k
      rw [if_pos rfl, ← integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun u => by
        by_cases hu : u ∈ Icc (0 : ℝ) R <;> simp [G, hu])
    · rw [if_neg hk]
      have hz : (fun u : ℝ => G (k,u)) = fun _ => 0 := by
        funext u
        simp [G, hk]
      rw [hz, integral_zero]
  simp_rw [hrow]
  simp

def tp07_windowFunctional {J : Type*} [MeasurableSpace J]
    [MeasurableSingletonClass J]
    (μ : Measure (J × ℝ)) [IsFiniteMeasure μ]
    (a : J → ℝ) (β : ℝ) (j : J) (R : ℝ) :
    H μ →L[ℝ] ℝ :=
  innerSL ℝ (tp07_windowTestLp μ a β j R)

theorem tp07_windowFunctional_pairing
    {J : Type*} [MeasurableSpace J]
    [MeasurableSingletonClass J]
    (W : J → ℝ → ℝ) (a : J → ℝ) (β : ℝ)
    [IsFiniteMeasure (weighted W (fun k v => a k + v^2) β)]
    (j : J) (R : ℝ)
    (hw : Measurable (weight W (fun k v => a k + v^2) β))
    (hW : Measurable (fun z : J × ℝ => W z.1 z.2))
    (hp : ∀ᵐ z ∂(baseMeasure : Measure (J × ℝ)), 0 < W z.1 z.2)
    (f : region (weighted W (fun k v => a k + v^2) β)) :
    tp07_windowFunctional (weighted W (fun k v => a k + v^2) β)
      a β j R f.val =
    ∫ u in Icc 0 R, W j u *
      representative (weighted W (fun k v => a k + v^2) β) f (j,u) ∂μh := by
  let μ := weighted W (fun k v => a k + v^2) β
  let q := tp07_windowTestLp μ a β j R
  let g := representative μ f
  have hq := tp07_windowTestLp_ae μ a β j R
  have hf := representative_ae μ f
  have hae :
      (fun z => @inner ℝ ℝ _ (q z) (f.val z)) =ᵐ[μ]
      (fun z => tp07_windowTest a β j R z * g z) := by
    filter_upwards [hq, hf] with z hzq hzf
    change q z = _ at hzq
    change f.val z = g z at hzf
    rw [hzq, hzf]
    rw [RCLike.inner_apply', RCLike.conj_to_real]
  have hi :
      Integrable (fun z => tp07_windowTest a β j R z * g z) μ :=
    (MeasureTheory.L2.integrable_inner q f.val).congr hae
  have hib := tp07_window_cancel_integrable W a β j R g hw hp hi
  unfold tp07_windowFunctional
  rw [innerSL_apply, MeasureTheory.L2.inner_def]
  calc
    _ = ∫ z, tp07_windowTest a β j R z * g z ∂μ :=
      integral_congr_ae hae
    _ = ∫ z, (({j} : Set J) ×ˢ Icc 0 R).indicator
          (fun x => W x.1 x.2 * g x) z
          ∂(baseMeasure : Measure (J × ℝ)) :=
      tp07_window_cancel_integral W a β j R g hw hp
    _ = _ :=
      tp07_window_row_isolation j R
        (fun x => W x.1 x.2 * g x)
        (hW.mul (representative_measurable μ f)) hib

theorem tp08_joint_W {J : Type*} [MeasurableSpace J] [Countable J]
    [MeasurableSingletonClass J] (P : NormalizedInputs J) :
    Measurable (fun z : J × ℝ => P.W z.1 z.2) := by
  classical
  intro B hB
  have he : (fun z : J × ℝ => P.W z.1 z.2) ⁻¹' B =
      ⋃ j : J, ({j} : Set J) ×ˢ (P.W j ⁻¹' B) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    constructor
    · intro hz
      exact ⟨z.1, rfl, hz⟩
    · rintro ⟨j, hj, hz⟩
      subst j
      exact hz
  rw [he]
  exact MeasurableSet.iUnion (fun j =>
    (measurableSet_singleton j).prod (P.Wmeas j hB))

theorem tp08_local_inputs {J : Type*} (P : NormalizedInputs J)
    (j : J) (R : ℝ) (hR : 0 ≤ R) :
    IntegrableOn (P.p0 j) (Icc 0 R) volume ∧
    IntegrableOn (P.W j) (Icc 0 R) volume := by
  constructor
  · apply local_of_envelope _ _ (P.p0meas j) (P.upperLocal j) _ R hR
    filter_upwards [P.positive j] with u hu
    constructor <;> linarith [hu.1, hu.2]
  · apply local_of_envelope _ _ (P.Wmeas j) (P.upperLocal j) _ R hR
    filter_upwards [P.positive j] with u hu
    constructor <;> linarith [hu.1, hu.2]

theorem tp08_local_perturbation {J : Type*} [MeasurableSpace J]
    (μ : Measure (J × ℝ)) (ha : RowAE μ) (P : NormalizedInputs J)
    (f : region μ) (j : J) (R : ℝ) (hR : 0 ≤ R) :
    IntegrableOn (fun u => P.W j u * representative μ f (j,u))
      (Icc 0 R) volume := by
  have hm : Measurable (fun u => P.W j u * representative μ f (j,u)) :=
    (P.Wmeas j).mul ((representative_measurable μ f).comp
      (measurable_const.prodMk measurable_id))
  apply (tp08_local_inputs P j R hR).2.mono' hm.aestronglyMeasurable
  filter_upwards [ae_mono (local_measure_le R) (P.positive j),
    ae_mono (local_measure_le R) (representative_row_bound μ ha f j)] with u hp hf
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp.1]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hf hp.1.le

theorem tp08_window_measure (R : ℝ) :
    μh.restrict (Icc 0 R) = (volume : Measure ℝ).restrict (Icc 0 R) := by
  unfold μh
  rw [Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr (fun _ hx => hx.1)]

theorem tp08_cumulative_affine {J : Type*} [MeasurableSpace J]
    [MeasurableSingletonClass J]
    (P : NormalizedInputs J) (a : J → ℝ) (β : ℝ)
    [IsFiniteMeasure (weighted P.W (fun k v => a k + v^2) β)]
    (ha : RowAE (weighted P.W (fun k v => a k + v^2) β))
    (hw : Measurable (weight P.W (fun k v => a k + v^2) β))
    (hW : Measurable (fun z : J × ℝ => P.W z.1 z.2))
    (hp : ∀ᵐ z ∂(baseMeasure : Measure (J × ℝ)), 0 < P.W z.1 z.2)
    (f : region (weighted P.W (fun k v => a k + v^2) β))
    (j : J) (R : ℝ) (hR : 0 ≤ R) :
    cumulative ((band (normalizedInputs (weighted P.W (fun k v => a k + v^2) β)
      ha P)).p f j).p R =
      cumulative (P.p0 j) R +
        tp07_windowFunctional (weighted P.W (fun k v => a k + v^2) β)
          a β j R f.val := by
  rw [cumulative_eq_closed _ _ hR, cumulative_eq_closed _ _ hR]
  simp_rw [normalized_formula]
  rw [integral_add (tp08_local_inputs P j R hR).1
    (tp08_local_perturbation _ ha P f j R hR)]
  rw [tp07_windowFunctional_pairing P.W a β j R hw hW hp f,
    tp08_window_measure R]

theorem tp08_cumulativeTest_proved {J : Type*} [MeasurableSpace J]
    [Countable J] [MeasurableSingletonClass J]
    (P : NormalizedInputs J) (a : J → ℝ) (β : ℝ)
    (hw : Measurable (weight P.W (fun k v => a k + v^2) β))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => a k + v^2) β (j,u) ∂μh) < ⊤) :
    CumulativeTest (weighted P.W (fun k v => a k + v^2) β)
      (weighted_rows P.W (fun k v => a k + v^2) β hw tp07_rowAE_proved
        (fun j => (P.positive j).mono (fun _ h => h.1))) P := by
  letI : IsFiniteMeasure (weighted P.W (fun k v => a k + v^2) β) :=
    finite_from_rows P.W (fun k v => a k + v^2) β tp07_rowTonelli_proved hw hs
  have hp : ∀ᵐ z ∂(baseMeasure : Measure (J × ℝ)), 0 < P.W z.1 z.2 :=
    (tp07_rowAE_proved (J := J) _).2
      (fun j => (P.positive j).mono (fun _ h => h.1))
  intro j R hR
  refine ⟨tp07_windowFunctional (weighted P.W (fun k v => a k + v^2) β)
    a β j R, cumulative (P.p0 j) R, ?_⟩
  intro f
  exact tp08_cumulative_affine P a β _ hw (tp08_joint_W P) hp f j R hR

theorem weak_cumulative {J : Type*} [MeasurableSpace J]
    (μ : Measure (J × ℝ)) (ha : RowAE μ) (P : NormalizedInputs J)
    (ht : CumulativeTest μ ha P) (f : ℕ → region μ) (g : region μ)
    (hw : WeakSeq μ f g) :
    ∀ j u, 0 ≤ u → Tendsto
      (fun m => cumulative ((band (normalizedInputs μ ha P)).p (f m) j).p u)
      atTop (𝓝 (cumulative ((band (normalizedInputs μ ha P)).p g j).p u)) := by
  intro j u hu
  obtain ⟨l,c,hl⟩ := ht j u hu
  simp only [hl]
  exact tendsto_const_nhds.add (hw l)

-- Standard finite-measure L2 bound, expressed as an epsilon modulus.
-- It is independent of the response and of weak convergence.
def UniformToNorm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∀ x y : H μ,
    (∀ᵐ z ∂μ, |x z-y z| ≤ d) → dist x y < e

theorem tp07_uniformToNorm_proved {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] : UniformToNorm μ := by
  intro e he
  let A : ℝ := (measureUnivNNReal μ : ℝ) ^ ((2 : ℝ≥0∞).toReal)⁻¹
  have hA : 0 ≤ A := Real.rpow_nonneg (by positivity) _
  let d : ℝ := e / (1 + A)
  have hd : 0 < d := div_pos he (by linarith)
  refine ⟨d, hd, ?_⟩
  intro x y hxy
  have hb : ∀ᵐ z ∂μ, ‖(x - y) z‖ ≤ d := by
    filter_upwards [Lp.coeFn_sub x y, hxy] with z hz h
    change (x - y) z = x z - y z at hz
    rw [hz, Real.norm_eq_abs]
    exact h
  have hn : ‖x - y‖ ≤ A * d := Lp.norm_le_of_ae_bound hd.le hb
  have hmul : d * (1 + A) = e := div_mul_cancel₀ e (by linarith)
  rw [dist_eq_norm]
  nlinarith

theorem weak_to_strong {J : Type*} [MeasurableSpace J] [Countable J]
    (μ : Measure (J × ℝ)) [IsFiniteMeasure μ]
    (ha : RowAE μ) (hm : RowMeas μ) (P : NormalizedInputs J) (K : Kernels J)
    (hb : (K.C/8)*(∑' j, budget (band (normalizedInputs μ ha P)) j) ≤ 1)
    (ht : CumulativeTest μ ha P) (hnorm : UniformToNorm μ)
    (hinv : ClassicalInverseBridge) (hwin : WindowSupport)
    (hmean : UnitMeanComparison) (hlip : TangentLipschitz)
    (hid : InverseResponseIdentity) (hint : UnitIntegralComparison)
    (hi : InverseIntegrable) (hkb : KernelLocalBound)
    (f : ℕ → region μ) (g : region μ) (hw : WeakSeq μ f g) :
    Tendsto (fun m => (hilbertMap μ ha hm (normalizedInputs μ ha P) K hb (f m)).val)
      atTop (𝓝 (hilbertMap μ ha hm (normalizedInputs μ ha P) K hb g).val) := by
  let D := normalizedInputs μ ha P
  let T := hilbertMap μ ha hm D K hb
  apply Metric.tendsto_nhds.mpr
  intro e he
  obtain ⟨d,hd,hmod⟩ := hnorm e he
  obtain ⟨N,hN⟩ := full_uniform_from_cumulative (band D) (positiveWrapper K)
    f g (weak_cumulative μ ha P ht f g hw) hinv hwin hmean hlip hid hint hi hkb d hd
  filter_upwards [eventually_ge_atTop N] with m hNm
  apply hmod
  have hrows : ∀ᵐ z ∂μ, |responseFunction μ D K (f m) z-responseFunction μ D K g z| ≤ d :=
    (ha _).2 (hN m hNm)
  filter_upwards [hilbertMap_ae μ ha hm D K hb (f m),
    hilbertMap_ae μ ha hm D K hb g,hrows] with z h1 h2 h3
  rw [h1,h2]
  exact h3

end
end MacM.EMB.C03

namespace MacM.EMB.C04
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
open MacM.EMB.C02.Hilbert MacM.EMB.C03
variable {Ω : Type*} [MeasurableSpace Ω]

-- Classical Hilbert weak sequential compactness, restricted to the
-- actual closed bounded convex band.
set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_weakSeq_closed_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} (hc : Convex ℝ S) (hs : IsClosed S)
    (f : ℕ → E) (g : E) (hf : ∀ n, f n ∈ S)
    (hw : ∀ l : E →L[ℝ] ℝ, Tendsto (fun n => l (f n)) atTop (𝓝 (l g))) :
    g ∈ S := by
  by_contra hg
  obtain ⟨l, u, hlu, hug⟩ := geometric_hahn_banach_closed_point hc hs hg
  have hle : l g ≤ u :=
    le_of_tendsto (hw l) (Eventually.of_forall (fun n => (hlu (f n) (hf n)).le))
  exact (not_lt_of_ge hle) hug

set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_region_weakSeq_closed (μ : Measure Ω)
    (f : ℕ → region μ) (g : H μ)
    (hw : ∀ l : H μ →L[ℝ] ℝ,
      Tendsto (fun n => l (f n).val) atTop (𝓝 (l g))) :
    g ∈ region μ := by
  exact tp08_weakSeq_closed_convex (region_convex μ)
    (region_closed μ (tp08_aeSubsequence_proved μ))
    (fun n => (f n).val) g (fun n => (f n).property) hw

-- A11.2: separability of the closed span of a sequence.
set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_isSeparable_subtype {E : Type*} [MetricSpace E]
    {s : Set E} (hs : TopologicalSpace.IsSeparable s) :
    TopologicalSpace.SeparableSpace ↥s := by
  exact hs.separableSpace

set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_countable_closedSpan_separable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℕ → E) :
    TopologicalSpace.SeparableSpace
      ↥((Submodule.span ℝ (Set.range f)).topologicalClosure) := by
  have h₁ : TopologicalSpace.IsSeparable (Set.range f) :=
    (Set.countable_range f).isSeparable
  have h₂ : TopologicalSpace.IsSeparable
      (Submodule.span ℝ (Set.range f) : Set E) := h₁.span
  have h₃ : TopologicalSpace.IsSeparable
      (closure (Submodule.span ℝ (Set.range f) : Set E)) := h₂.closure
  apply tp08_isSeparable_subtype
  change TopologicalSpace.IsSeparable
    (closure (Submodule.span ℝ (Set.range f) : Set E))
  exact h₃

section
open scoped InnerProductSpace

-- A11.3.1: bounded scalar sequences admit convergent subsequences.
theorem tp08_bounded_real_subseq (u : ℕ → ℝ) (B : ℝ)
    (hB : ∀ n, |u n| ≤ B) :
    ∃ L : ℝ, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun n => u (σ n)) atTop (𝓝 L) := by
  have hm : ∀ n, u n ∈ Icc (-B) B := fun n => abs_le.mp (hB n)
  obtain ⟨L, _, σ, hσ, hlim⟩ := isCompact_Icc.tendsto_subseq hm
  exact ⟨L, σ, hσ, hlim⟩



-- A11.3.2-3: pure natural-number refinement machinery.
theorem tp08_subseq_index_ge {f : ℕ → ℕ} (hf : StrictMono f) (k : ℕ) :
    k ≤ f k := by
  have h := hf.add_le_nat k 0
  simp only [Nat.add_zero] at h
  omega

def tp08_refinement (φ : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => id
  | n + 1 => tp08_refinement φ n ∘ φ n

theorem tp08_refinement_strictMono (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ n, StrictMono (φ n)) (n : ℕ) :
    StrictMono (tp08_refinement φ n) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih => exact ih.comp (hφ n)

theorem tp08_refinement_factor (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ n, StrictMono (φ n)) (j n : ℕ) (hjn : j ≤ n) :
    ∀ k : ℕ, ∃ q : ℕ, k ≤ q ∧
      tp08_refinement φ n k = tp08_refinement φ j q := by
  induction n with
  | zero =>
    have hj : j = 0 := by omega
    subst j
    intro k
    exact ⟨k, le_rfl, rfl⟩
  | succ n ih =>
    intro k
    by_cases hj : j ≤ n
    · obtain ⟨q, hq, heq⟩ := ih hj (φ n k)
      exact ⟨q, (tp08_subseq_index_ge (hφ n) k).trans hq, heq⟩
    · have he : j = n + 1 := by omega
      subst j
      exact ⟨k, le_rfl, rfl⟩

def tp08_diagonal (φ : ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  tp08_refinement φ n n

theorem tp08_diagonal_strictMono (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ n, StrictMono (φ n)) : StrictMono (tp08_diagonal φ) := by
  apply strictMono_nat_of_lt_succ
  intro n
  change tp08_refinement φ n n < tp08_refinement φ n (φ n (n + 1))
  apply tp08_refinement_strictMono φ hφ n
  have h := tp08_subseq_index_ge (hφ n) (n + 1)
  omega

theorem tp08_diagonal_factor (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ n, StrictMono (φ n)) (j : ℕ) :
    ∀ᶠ n in atTop, ∃ q : ℕ, n ≤ q ∧
      tp08_diagonal φ n = tp08_refinement φ j q := by
  filter_upwards [eventually_ge_atTop j] with n hn
  exact tp08_refinement_factor φ hφ j n hn n



-- A11.3.4: append after the scalar and nested candidates.
theorem tp08_diagonal_tendsto (a : ℕ → ℝ) (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ n, StrictMono (φ n)) (j : ℕ) (L : ℝ)
    (h : Tendsto (fun n => a (tp08_refinement φ j n)) atTop (𝓝 L)) :
    Tendsto (fun n => a (tp08_diagonal φ n)) atTop (𝓝 L) := by
  intro s hs
  have he : ∀ᶠ n in atTop, a (tp08_refinement φ j n) ∈ s := h hs
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  change ∀ᶠ n in atTop, a (tp08_diagonal φ n) ∈ s
  filter_upwards [eventually_ge_atTop N, tp08_diagonal_factor φ hφ j] with n hn hf
  obtain ⟨q, hq, heq⟩ := hf
  rw [heq]
  exact hN q (hn.trans hq)

theorem tp08_simultaneous_scalar_subseq (a : ℕ → ℕ → ℝ) (B : ℕ → ℝ)
    (hB : ∀ j n, |a j n| ≤ B j) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ j, ∃ L : ℝ, Tendsto (fun n => a j (σ n)) atTop (𝓝 L) := by
  classical
  have hex (j : ℕ) (r : ℕ → ℕ) :
      ∃ L : ℝ, ∃ p : ℕ → ℕ, StrictMono p ∧
        Tendsto (fun n => a j (r (p n))) atTop (𝓝 L) :=
    tp08_bounded_real_subseq (fun n => a j (r n)) (B j) (fun n => hB j (r n))
  choose L p hp ht using hex
  let r : ℕ → ℕ → ℕ := fun j => Nat.rec (motive := fun _ => ℕ → ℕ)
    id (fun k prev => prev ∘ p k prev) j
  let φ : ℕ → ℕ → ℕ := fun j => p j (r j)
  have hφ : ∀ j, StrictMono (φ j) := fun j => hp j (r j)
  have hr : ∀ j, tp08_refinement φ j = r j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      change tp08_refinement φ j ∘ φ j = r j ∘ p j (r j)
      rw [ih]
  refine ⟨tp08_diagonal φ, tp08_diagonal_strictMono φ hφ, ?_⟩
  intro j
  refine ⟨L j (r j), tp08_diagonal_tendsto (a j) φ hφ (j + 1) _ ?_⟩
  change Tendsto (fun n => a j (tp08_refinement φ (j + 1) n)) atTop (𝓝 (L j (r j)))
  rw [hr]
  exact ht j (r j)

-- A11.3.5: dense scalar tests on the separable closed span.
set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_dense_inner_subseq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℕ → E) (M : ℝ) (hM : ∀ n, ‖f n‖ ≤ M) :
    ∃ d : ℕ → ↥((Submodule.span ℝ (Set.range f)).topologicalClosure),
      DenseRange d ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
        ∀ j, ∃ L : ℝ,
          Tendsto (fun n => ⟪(d j : E), f (σ n)⟫_ℝ) atTop (𝓝 L) := by
  let S := (Submodule.span ℝ (Set.range f)).topologicalClosure
  letI : TopologicalSpace.SeparableSpace ↥S :=
    tp08_countable_closedSpan_separable f
  letI : Nonempty ↥S := ⟨0⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq ↥S
  obtain ⟨σ, hσ, hlim⟩ := tp08_simultaneous_scalar_subseq
    (fun j n => ⟪(d j : E), f n⟫_ℝ) (fun j => ‖(d j : E)‖ * M)
    (fun j n => (abs_real_inner_le_norm (d j : E) (f n)).trans
      (mul_le_mul_of_nonneg_left (hM n) (norm_nonneg _)))
  exact ⟨d, hd, σ, hσ, hlim⟩
end

section
open scoped InnerProductSpace

-- A11.4.1: uniform continuity in the test vector.
theorem tp08_inner_test_bound {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v w x : E) (M : ℝ) (hx : ‖x‖ ≤ M) :
    |⟪v, x⟫_ℝ - ⟪w, x⟫_ℝ| ≤ ‖v - w‖ * M := by
  rw [← inner_sub_left]
  exact (abs_real_inner_le_norm (v - w) x).trans
    (mul_le_mul_of_nonneg_left hx (norm_nonneg _))

-- A11.4.2: transfer of scalar Cauchy estimates between tests.
theorem tp08_inner_cauchy_compare {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v w x y : E) (M : ℝ) (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) :
    |⟪v, x⟫_ℝ - ⟪v, y⟫_ℝ| ≤
      2 * M * ‖v - w‖ + |⟪w, x⟫_ℝ - ⟪w, y⟫_ℝ| := by
  have h1 := tp08_inner_test_bound v w x M hx
  have h2 := tp08_inner_test_bound v w y M hy
  have h3 := abs_add (⟪v, x⟫_ℝ - ⟪w, x⟫_ℝ)
    (⟪w, x⟫_ℝ - ⟪w, y⟫_ℝ)
  have h4 := abs_add ((⟪v, x⟫_ℝ - ⟪w, x⟫_ℝ) +
    (⟪w, x⟫_ℝ - ⟪w, y⟫_ℝ)) (-(⟪v, y⟫_ℝ - ⟪w, y⟫_ℝ))
  rw [abs_neg] at h4
  have he : (⟪v, x⟫_ℝ - ⟪w, x⟫_ℝ) +
      (⟪w, x⟫_ℝ - ⟪w, y⟫_ℝ) - (⟪v, y⟫_ℝ - ⟪w, y⟫_ℝ) =
      ⟪v, x⟫_ℝ - ⟪v, y⟫_ℝ := by ring
  rw [← sub_eq_add_neg, he] at h4
  calc
    _ ≤ (‖v - w‖ * M + |⟪w, x⟫_ℝ - ⟪w, y⟫_ℝ|) + ‖v - w‖ * M :=
      h4.trans (add_le_add (h3.trans (add_le_add_right h1 _)) h2)
    _ = _ := by ring

end

section
open scoped InnerProductSpace

-- A11.4.3: extend scalar Cauchy convergence from a dense test family.
set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_dense_inner_cauchy {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) (d : ℕ → S) (hd : DenseRange d)
    (x : ℕ → E) (M : ℝ) (hM : ∀ n, ‖x n‖ ≤ M)
    (hc : ∀ j, CauchySeq (fun n => ⟪(d j : E), x n⟫_ℝ))
    (v : S) : CauchySeq (fun n => ⟪(v : E), x n⟫_ℝ) := by
  have hM0 : 0 ≤ M := (norm_nonneg (x 0)).trans (hM 0)
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hden : 0 < 4 * (M + 1) := by positivity
  obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp hd v
    (ε / (4 * (M + 1))) (div_pos hε hden)
  have hj' : ‖(v : E) - (d j : E)‖ < ε / (4 * (M + 1)) := by
    change dist (v : E) (d j : E) < _ at hj
    simpa only [dist_eq_norm] using hj
  have hb := (lt_div_iff₀ hden).mp hj'
  have hsmall : 2 * M * ‖(v : E) - (d j : E)‖ < ε / 2 := by
    nlinarith [norm_nonneg ((v : E) - (d j : E))]
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hc j) (ε / 2) (by positivity)
  refine ⟨N, ?_⟩
  intro m hm n hn
  have htest := hN m hm n hn
  rw [Real.dist_eq] at htest ⊢
  have hcmp := tp08_inner_cauchy_compare (v : E) (d j : E)
    (x m) (x n) M (hM m) (hM n)
  linarith

-- A11.4.4: completeness of the scalar field supplies the limit.
set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_dense_inner_converges {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) (d : ℕ → S) (hd : DenseRange d)
    (x : ℕ → E) (M : ℝ) (hM : ∀ n, ‖x n‖ ≤ M)
    (hc : ∀ j, CauchySeq (fun n => ⟪(d j : E), x n⟫_ℝ))
    (v : S) : ∃ L : ℝ, Tendsto (fun n => ⟪(v : E), x n⟫_ℝ) atTop (𝓝 L) :=
  cauchySeq_tendsto_of_complete (tp08_dense_inner_cauchy S d hd x M hM hc v)

end

section
open scoped InnerProductSpace

-- A11.4.5: a single subsequence converges against every closed-span test.
set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_closedSpan_inner_subseq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℕ → E) (M : ℝ) (hM : ∀ n, ‖f n‖ ≤ M) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ v : ↥((Submodule.span ℝ (Set.range f)).topologicalClosure),
        ∃ L : ℝ, Tendsto (fun n => ⟪(v : E), f (σ n)⟫_ℝ) atTop (𝓝 L) := by
  obtain ⟨d, hd, σ, hσ, hlim⟩ := tp08_dense_inner_subseq f M hM
  refine ⟨σ, hσ, ?_⟩
  intro v
  apply tp08_dense_inner_converges
    ((Submodule.span ℝ (Set.range f)).topologicalClosure)
    d hd (fun n => f (σ n)) M (fun n => hM (σ n)) _ v
  intro j
  obtain ⟨L, hL⟩ := hlim j
  exact hL.cauchySeq

end

section
open scoped InnerProductSpace

-- A11.5: scalar limits define a bounded real linear functional.
set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_inner_limit_functional {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) (x : ℕ → E) (M : ℝ)
    (hM : ∀ n, ‖x n‖ ≤ M)
    (hlim : ∀ v : S, ∃ L : ℝ,
      Tendsto (fun n => ⟪(v : E), x n⟫_ℝ) atTop (𝓝 L)) :
    ∃ l : S →L[ℝ] ℝ,
      (∀ v : S, Tendsto (fun n => ⟪(v : E), x n⟫_ℝ) atTop (𝓝 (l v))) ∧
      (∀ v : S, ‖l v‖ ≤ M * ‖v‖) := by
  classical
  choose L hL using hlim
  have hadd (v w : S) : L (v + w) = L v + L w := by
    apply tendsto_nhds_unique (hL (v + w))
    simpa only [Submodule.coe_add, inner_add_left] using (hL v).add (hL w)
  have hsmul (r : ℝ) (v : S) : L (r • v) = r * L v := by
    apply tendsto_nhds_unique (hL (r • v))
    simpa only [Submodule.coe_smul, real_inner_smul_left] using
      (tendsto_const_nhds.mul (hL v) :
        Tendsto (fun n => r * ⟪(v : E), x n⟫_ℝ) atTop (𝓝 (r * L v)))
  have hb (v : S) : ‖L v‖ ≤ M * ‖v‖ := by
    apply le_of_tendsto (hL v).norm
    apply Eventually.of_forall
    intro n
    rw [Real.norm_eq_abs]
    calc
      _ ≤ ‖(v : E)‖ * ‖x n‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖(v : E)‖ * M := mul_le_mul_of_nonneg_left (hM n) (norm_nonneg _)
      _ = M * ‖v‖ := by rw [mul_comm]; rfl
  let A : S →ₗ[ℝ] ℝ :=
    { toFun := L
      map_add' := hadd
      map_smul' := by
        intro r v
        exact hsmul r v }
  let l := A.mkContinuous M (fun v => hb v)
  exact ⟨l, fun v => hL v, fun v => hb v⟩

end

section
open scoped InnerProductSpace

-- A11.5.3: Riesz representation of the scalar limit functional.
set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_inner_limit_vector {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) [CompleteSpace S]
    (x : ℕ → E) (M : ℝ) (hM : ∀ n, ‖x n‖ ≤ M)
    (hlim : ∀ v : S, ∃ L : ℝ,
      Tendsto (fun n => ⟪(v : E), x n⟫_ℝ) atTop (𝓝 L)) :
    ∃ g : S, ‖g‖ ≤ M ∧
      ∀ v : S, Tendsto (fun n => ⟪(v : E), x n⟫_ℝ)
        atTop (𝓝 ⟪(v : E), (g : E)⟫_ℝ) := by
  obtain ⟨l, hl, hb⟩ := tp08_inner_limit_functional S x M hM hlim
  let g : S := (InnerProductSpace.toDual ℝ S).symm l
  have hM0 : 0 ≤ M := (norm_nonneg (x 0)).trans (hM 0)
  have hn : ‖g‖ = ‖l‖ := (InnerProductSpace.toDual ℝ S).symm.norm_map l
  refine ⟨g, hn.le.trans (l.opNorm_le_bound hM0 hb), ?_⟩
  intro v
  have he : ⟪g, v⟫_ℝ = l v := InnerProductSpace.toDual_symm_apply
  have he' : ⟪(v : E), (g : E)⟫_ℝ = l v := by
    rw [real_inner_comm]
    exact he
  rw [he']
  exact hl v

-- A11.5.4: integrate extraction and representation on the closed span.
set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_closedSpan_weak_subseq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : ℕ → E) (M : ℝ) (hM : ∀ n, ‖f n‖ ≤ M) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ g : ↥((Submodule.span ℝ (Set.range f)).topologicalClosure),
        ‖g‖ ≤ M ∧
        ∀ v : ↥((Submodule.span ℝ (Set.range f)).topologicalClosure),
          Tendsto (fun n => ⟪(v : E), f (σ n)⟫_ℝ)
            atTop (𝓝 ⟪(v : E), (g : E)⟫_ℝ) := by
  let S := (Submodule.span ℝ (Set.range f)).topologicalClosure
  letI : CompleteSpace S :=
    (Submodule.isClosed_topologicalClosure (Submodule.span ℝ (Set.range f))).completeSpace_coe
  obtain ⟨σ, hσ, hlim⟩ := tp08_closedSpan_inner_subseq f M hM
  obtain ⟨g, hg, hconv⟩ := tp08_inner_limit_vector S
    (fun n => f (σ n)) M (fun n => hM (σ n)) hlim
  exact ⟨σ, hσ, g, hg, hconv⟩

end

section
open scoped InnerProductSpace

-- A11.6.1: projection preserves all pairings with vectors in the span.
theorem tp08_projection_test_pairing {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) [CompleteSpace S] (v : E) (w : S) :
    ⟪(S.orthogonalProjection v : E), (w : E)⟫_ℝ =
      ⟪v, (w : E)⟫_ℝ := by
  exact S.inner_orthogonalProjection_eq_of_mem_right w v

-- A11.6.2: ambient scalar convergence of a bounded subsequence.
set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_ambient_inner_subseq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : ℕ → E) (M : ℝ) (hM : ∀ n, ‖f n‖ ≤ M) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g : E, ‖g‖ ≤ M ∧
      ∀ v : E, Tendsto (fun n => ⟪v, f (σ n)⟫_ℝ)
        atTop (𝓝 ⟪v, g⟫_ℝ) := by
  let S := (Submodule.span ℝ (Set.range f)).topologicalClosure
  letI : CompleteSpace S :=
    (Submodule.isClosed_topologicalClosure (Submodule.span ℝ (Set.range f))).completeSpace_coe
  obtain ⟨σ, hσ, g, hg, hc⟩ := tp08_closedSpan_weak_subseq f M hM
  refine ⟨σ, hσ, (g : E), hg, ?_⟩
  intro v
  have hf (n : ℕ) : f (σ n) ∈ S :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨σ n, rfl⟩)
  have he : (fun n => ⟪(S.orthogonalProjection v : E), f (σ n)⟫_ℝ) =
      (fun n => ⟪v, f (σ n)⟫_ℝ) := by
    funext n
    exact tp08_projection_test_pairing S v ⟨f (σ n), hf n⟩
  have h := hc (S.orthogonalProjection v)
  rw [he, tp08_projection_test_pairing S v g] at h
  exact h

-- A11.6.3: convergence against every ambient continuous linear functional.
set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_ambient_weak_subseq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : ℕ → E) (M : ℝ) (hM : ∀ n, ‖f n‖ ≤ M) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g : E, ‖g‖ ≤ M ∧
      ∀ l : E →L[ℝ] ℝ, Tendsto (fun n => l (f (σ n))) atTop (𝓝 (l g)) := by
  obtain ⟨σ, hσ, g, hg, hc⟩ := tp08_ambient_inner_subseq f M hM
  refine ⟨σ, hσ, g, hg, ?_⟩
  intro l
  let v := (InnerProductSpace.toDual ℝ E).symm l
  have he (w : E) : ⟪v, w⟫_ℝ = l w := InnerProductSpace.toDual_symm_apply
  simpa only [he] using hc v

end

def WeakExtraction (μ : Measure Ω) : Prop :=
  ∀ f : ℕ → region μ, ∃ g : region μ, ∃ n : ℕ → ℕ,
    StrictMono n ∧ WeakSeq μ (fun m => f (n m)) g

-- A11.7: finite-measure weak extraction in the admissible region.
set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_weakExtraction_proved (μ : Measure Ω) [IsFiniteMeasure μ] :
    WeakExtraction μ := by
  intro f
  let M : ℝ := measureUnivNNReal μ ^ ((2 : ℝ≥0∞).toReal)⁻¹ * (1 : ℝ)
  obtain ⟨σ, hσ, g, hg, hw⟩ := tp08_ambient_weak_subseq
    (fun n => (f n).val) M (fun n => region_norm_bound μ (f n).val (f n).property)
  have hmem : g ∈ region μ :=
    tp08_region_weakSeq_closed μ (fun n => f (σ n)) g hw
  exact ⟨⟨g, hmem⟩, σ, hσ, hw⟩

def StrongSequential (μ : Measure Ω) (T : region μ → region μ) : Prop :=
  ∀ f : ℕ → region μ, ∀ g : region μ, WeakSeq μ f g →
    Tendsto (fun m => (T (f m)).val) atTop (𝓝 (T g).val)

-- Standard metric-space criterion, independent of the particular map.
def MetricCompactCriterion (μ : Measure Ω) : Prop :=
  ∀ S : Set (H μ),
    (∀ y : ℕ → H μ, (∀ m, y m ∈ S) →
      ∃ z ∈ S, ∃ n : ℕ → ℕ, StrictMono n ∧
        Tendsto (fun m => y (n m)) atTop (𝓝 z)) → IsCompact S

theorem tp08_metricCompactCriterion_proved (μ : Measure Ω) : MetricCompactCriterion μ := by
  intro S h
  apply IsSeqCompact.isCompact
  intro y hy
  exact h y hy

theorem compact_actual_image (μ : Measure Ω) (T : region μ → region μ)
    (he : WeakExtraction μ) (hs : StrongSequential μ T)
    (hc : MetricCompactCriterion μ) :
    IsCompact (Set.range (fun f : region μ => (T f).val)) := by
  apply hc
  intro y hy
  choose f hf using hy
  obtain ⟨g,n,hn,hw⟩ := he f
  refine ⟨(T g).val,⟨g,rfl⟩,n,hn,?_⟩
  have ht := hs (fun m => f (n m)) g hw
  have hEq : (fun m => y (n m)) = (fun m => (T (f (n m))).val) := by
    funext m
    exact (hf (n m)).symm
  rw [hEq]
  exact ht

-- Standard norm convergence implies weak convergence and the metric
-- sequential criterion for continuity. Neither assumes continuity of T.
def NormImpliesWeak (μ : Measure Ω) : Prop :=
  ∀ f : ℕ → region μ, ∀ g : region μ,
    Tendsto f atTop (𝓝 g) → WeakSeq μ f g

theorem tp08_normImpliesWeak_proved (μ : Measure Ω) : NormImpliesWeak μ := by
  intro f g h l
  exact ((l.continuous.comp continuous_subtype_val).tendsto g).comp h

def MetricContinuityCriterion (μ : Measure Ω) : Prop :=
  ∀ F : region μ → H μ,
    (∀ f : ℕ → region μ, ∀ g : region μ,
      Tendsto f atTop (𝓝 g) →
      Tendsto (fun m => F (f m)) atTop (𝓝 (F g))) → Continuous F

set_option synthInstance.maxHeartbeats 200000 in
theorem tp08_metricContinuityCriterion_proved (μ : Measure Ω) : MetricContinuityCriterion μ := by
  intro F h
  apply SeqContinuous.continuous
  intro f g hf
  exact h f g hf

theorem continuous_actual_map (μ : Measure Ω) (T : region μ → region μ)
    (hw : NormImpliesWeak μ) (hs : StrongSequential μ T)
    (hc : MetricContinuityCriterion μ) :
    Continuous (fun f : region μ => (T f).val) := by
  apply hc
  intro f g hf
  exact hs f g (hw f g hf)

theorem schauder_hypotheses (μ : Measure Ω) [IsFiniteMeasure μ]
    (T : region μ → region μ) (hclosed : AESubsequence μ)
    (he : WeakExtraction μ) (hs : StrongSequential μ T)
    (hc : MetricCompactCriterion μ) (hw : NormImpliesWeak μ)
    (hcont : MetricContinuityCriterion μ) :
    (region μ).Nonempty ∧ IsClosed (region μ) ∧ Convex ℝ (region μ) ∧
    (∃ M : ℝ, ∀ f ∈ region μ, ‖f‖ ≤ M) ∧
    Continuous (fun f : region μ => (T f).val) ∧
    IsCompact (Set.range (fun f : region μ => (T f).val)) := by
  exact ⟨region_nonempty μ,region_closed μ hclosed,region_convex μ,
    ⟨_,fun f hf => region_norm_bound μ f hf⟩,
    continuous_actual_map μ T hw hs hcont,compact_actual_image μ T he hs hc⟩

end
end MacM.EMB.C04

namespace MacM.EMB.C04
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03
open MacM.ST.M03

theorem normalized_schauder_hypotheses {J : Type*} [MeasurableSpace J] [Countable J]
    (μ : Measure (J × ℝ)) [IsFiniteMeasure μ]
    (ha : RowAE μ) (hm : RowMeas μ) (P : NormalizedInputs J) (K : Kernels J)
    (hb : (K.C/8)*(∑' j, budget (band (normalizedInputs μ ha P)) j) ≤ 1)
    (ht : CumulativeTest μ ha P) (hnorm : UniformToNorm μ)
    (hinv : ClassicalInverseBridge) (hwin : WindowSupport)
    (hmean : UnitMeanComparison) (hlip : TangentLipschitz)
    (hid : InverseResponseIdentity) (hint : UnitIntegralComparison)
    (hi : InverseIntegrable) (hkb : KernelLocalBound)
    (hclosed : AESubsequence μ) (he : WeakExtraction μ)
    (hc : MetricCompactCriterion μ) (hw : NormImpliesWeak μ)
    (hcont : MetricContinuityCriterion μ) :
    let T := hilbertMap μ ha hm (normalizedInputs μ ha P) K hb
    (region μ).Nonempty ∧ IsClosed (region μ) ∧ Convex ℝ (region μ) ∧
    (∃ M : ℝ, ∀ f ∈ region μ, ‖f‖ ≤ M) ∧
    Continuous (fun f : region μ => (T f).val) ∧
    IsCompact (Set.range (fun f : region μ => (T f).val)) := by
  dsimp only
  apply schauder_hypotheses μ _ hclosed he _ hc hw hcont
  intro f g hfg
  exact weak_to_strong μ ha hm P K hb ht hnorm hinv hwin hmean hlip hid hint hi hkb f g hfg

end
end MacM.EMB.C04

namespace MacM.EMB.C05
noncomputable section
open scoped BigOperators
-- Summation assembly for the thermal trace and total variation.
-- d is the reciprocal cell cost, a and p the positive atomic and
-- removed thermal weights. The cell inequality is the I.2 Taylor
-- estimate with Gaussian curvature 2 beta and Poincare variance.
theorem thermal_additive {I : Type*} (a p d : I → ℝ)
    (ha : Summable a) (hp : Summable p) (hd : Summable d)
    (β B2 Z : ℝ) (hβ : 0 ≤ β)
    (hc : ∀ i, |a i-p i| ≤ β/Real.pi^2*d i)
    (hD : (∑' i, d i) ≤ B2) (hP : (∑' i, p i) ≤ Z) :
    (∑' i, a i) ≤ Z+β/Real.pi^2*B2 := by
  have h : ∀ i, a i ≤ p i+β/Real.pi^2*d i := by
    intro i
    linarith [le_abs_self (a i-p i),hc i]
  have hh := tsum_le_tsum h ha (hp.add (hd.mul_left (β/Real.pi^2)))
  rw [hp.tsum_add (hd.mul_left (β/Real.pi^2)),tsum_mul_left] at hh
  exact hh.trans (add_le_add hP (mul_le_mul_of_nonneg_left hD (by positivity)))

theorem restored_tv (A P R Z β B2 eps W : ℝ)
    (ha : A ≤ Z+β/Real.pi^2*B2) (hp : P ≤ Z)
    (hr : R ≤ eps*W) (tv : ℝ) (ht : tv ≤ A+P+R) :
    tv ≤ 2*Z+β/Real.pi^2*B2+eps*W := by linarith

-- Same deduction for omitted cells. Common selection of the set
-- comes from simultaneous envelope tails, not from this inequality.
theorem omitted_thermal {I : Type*} [DecidableEq I] (S : Finset I)
    (a p d : I → ℝ) (β D Z : ℝ) (hβ : 0 ≤ β)
    (ha : Summable (fun i => if i ∈ S then 0 else a i))
    (hp : Summable (fun i => if i ∈ S then 0 else p i))
    (hd : Summable (fun i => if i ∈ S then 0 else d i))
    (hc : ∀ i, |a i-p i| ≤ β/Real.pi^2*d i)
    (hD : (∑' i, if i ∈ S then 0 else d i) ≤ D)
    (hP : (∑' i, if i ∈ S then 0 else p i) ≤ Z) :
    (∑' i, if i ∈ S then 0 else a i) ≤ Z+β/Real.pi^2*D := by
  apply thermal_additive _ _ _ ha hp hd β D Z hβ _ hD hP
  intro i
  by_cases h : i ∈ S
  · simp [h]
  · simpa [h] using hc i

end
end MacM.EMB.C05

namespace MacM.EMB.C05
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
open Wariorge.CellMeasure Wariorge.CellTaylor Wariorge.Quantile
  Wariorge.QuantilePopulation Wariorge.UniformGlobalResponse
open MacM.EMB.C01

def gaussian (j β u : ℝ) := Real.exp (-β*(|j|+u^2))
def gaussianD (j β u : ℝ) := -2*β*u*gaussian j β u
def gaussianDD (j β u : ℝ) := 2*β*(2*β*u^2-1)*gaussian j β u

-- Classical elementary calculus interface; no cell estimate assumed.
def GaussianCalculus : Prop :=
  ∀ j β : ℝ, 0 ≤ β →
    (∀ u, HasDerivAt (gaussian j β) (gaussianD j β u) u) ∧
    (∀ u, HasDerivAt (gaussianD j β) (gaussianDD j β u) u) ∧
    (∀ u, |gaussianDD j β u| ≤ 2*β)

theorem gaussian_cell (P : HalfLineDensity) (hr : ReciprocalLocal P)
    (hi : IntegrableOn (fun x => (P.p x)⁻¹) (Ici 0) volume)
    (hs : Substitution P) (hd : InverseDerivative P) (ha : InverseAC P)
    (hp : UnitPoincare) (hg : GaussianCalculus)
    (j β : ℝ) (hβ : 0 ≤ β) (n : ℕ) :
    |cellDefect (quantileCell P hr n).measure (gaussian j β)| ≤
      β/Real.pi^2*(∫ u in Icc (boundary P n) (boundary P (n+1)), (P.p u)⁻¹ ∂volume) := by
  let c := quantileCell P hr n
  obtain ⟨h1,h2,h3⟩ := hg j β hβ
  have hm : Continuous (gaussian j β) := by
    unfold gaussian
    fun_prop
  have ht := (integrated_taylor_bound c.measure c.l c.r (Wariorge.CellResponse.density_measure_support c)
    (gaussian j β) (gaussianD j β) (gaussianDD j β) (2*β)
    hm.aestronglyMeasurable (fun u _ => h1 u) (fun u _ => h2 u)
    (fun u _ => h3 u)).2
  have hv := actual_cell_poincare P hr hi hs hd ha hp n
  calc
    _ ≤ (2*β)/2*(∫ u, (u-mean c.measure)^2 ∂c.measure) := ht
    _ ≤ (2*β)/2*((∫ u in Icc (boundary P n) (boundary P (n+1)), (P.p u)⁻¹ ∂volume)/Real.pi^2) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = _ := by ring

-- A single common retention theorem controls both nonnegative budgets
-- by applying the inherited result to their sum.
theorem simultaneous_retention {I X : Type*} [DecidableEq I]
    (a b : X → I → ℕ → ℝ) (A B : I → ℝ)
    (ha : ∀ x i n, 0 ≤ a x i n) (hb : ∀ x i n, 0 ≤ b x i n)
    (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    (sA : Summable A) (sB : Summable B)
    (sa : ∀ x i, Summable (a x i)) (sb : ∀ x i, Summable (b x i))
    (ra : ∀ x i, (∑' n, a x i n) ≤ A i)
    (rb : ∀ x i, (∑' n, b x i n) ≤ B i)
    (tail : ∀ i δ, 0 < δ → ∃ K : ℕ, ∀ x,
      (∑' n, (a x i (K+n)+b x i (K+n))) ≤ δ)
    (ε : ℝ) (he : 0 < ε) :
    ∃ (S : Finset I) (K : I → ℕ), ∀ x,
      Summable (fun z : I × ℕ => if z.1 ∈ S ∧ z.2 < K z.1 then 0 else a x z.1 z.2+b x z.1 z.2) ∧
      (∑' z : I × ℕ, if z.1 ∈ S ∧ z.2 < K z.1 then 0 else a x z.1 z.2+b x z.1 z.2) < ε := by
  apply uniform_finite_retention (fun x i n => a x i n+b x i n) (fun i => A i+B i)
    (fun x i n => add_nonneg (ha x i n) (hb x i n))
    (fun i => add_nonneg (hA i) (hB i)) (sA.add sB)
    (fun x i => (sa x i).add (sb x i)) _ tail ε he
  intro x i
  rw [(sa x i).tsum_add (sb x i)]
  exact add_le_add (ra x i) (rb x i)

end
end MacM.EMB.C05

namespace MacM.EMB.C05
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
open Wariorge.CellMeasure Wariorge.CellTaylor Wariorge.Quantile
  Wariorge.QuantilePopulation Wariorge.UniformGlobalResponse
open MacM.EMB.C01

-- Actual combined envelope on a provisional density, not an assumed tail.
theorem combined_coordinate_tail (P : HalfLineDensity) (g G : ℝ → ℝ)
    (hg : IntegrableOn g (Ici 0) volume)
    (hG : IntegrableOn G (Ici 0) volume)
    (hb : ∀ᵐ u ∂(volume.restrict (Ici (0 : ℝ))), 0 ≤ g u ∧ g u ≤ G u)
    (R : ℝ) (hR : 0 ≤ R) (K : ℕ) (hK : cumulative P.p R ≤ (K : ℝ)) :
    (∑' n : ℕ, ∫ u in Icc (boundary P (K+n)) (boundary P (K+n+1)), g u ∂volume)
      ≤ ∫ u in Ioi R, G u ∂volume := by
  have hsub : Ioi (boundary P K) ⊆ Ioi R :=
    fun u hu => (Wariorge.GlobalCellEstimates.cutoff_precedes_boundary P R hR K hK).trans_lt hu
  have hRsub : Ioi R ⊆ Ici (0 : ℝ) := fun u hu => hR.trans hu.le
  have hsub' := hsub.trans hRsub
  rw [Wariorge.InfiniteCellAssembly.cell_integral_exact P g K (hg.mono_set hsub')]
  have hle : ∀ᵐ u ∂(volume.restrict (Ioi (boundary P K))), g u ≤ G u := by
    filter_upwards [ae_mono (Measure.restrict_mono hsub' le_rfl) hb] with u hu
    exact hu.2
  have hpos : ∀ᵐ u ∂(volume.restrict (Ioi R)), 0 ≤ G u := by
    filter_upwards [ae_mono (Measure.restrict_mono hRsub le_rfl) hb] with u hu
    exact hu.1.trans hu.2
  have hm := integral_mono_ae (hg.mono_set hsub') (hG.mono_set hsub') hle
  exact hm.trans (Wariorge.InfiniteCellAssembly.integral_subset_nonneg G _ _
    measurableSet_Ioi measurableSet_Ioi hsub (hG.mono_set hRsub) hpos)

end
end MacM.EMB.C05

namespace MacM.EMB.C05
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
open Wariorge.CellResponse Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.InfiniteCellAssembly Wariorge.UniformGlobalResponse

def combinedIntegrand {I X : Type*} (A : DensityBand I X)
    (J : I → ℝ) (β : ℝ) (x : X) (i : I) (u : ℝ) : ℝ :=
  ((A.p x i).p u)⁻¹ + (A.p x i).p u * gaussian (J i) β u

def combinedEnvelope {I X : Type*} (A : DensityBand I X)
    (J : I → ℝ) (β : ℝ) (i : I) (u : ℝ) : ℝ :=
  A.g i u + A.q i u * gaussian (J i) β u

theorem actual_combined_domination {I X : Type*} (A : DensityBand I X)
    (J : I → ℝ) (β : ℝ) (x : X) (i : I) :
    ∀ᵐ u ∂(volume.restrict (Ici (0 : ℝ))),
      0 ≤ combinedIntegrand A J β x i u ∧
      combinedIntegrand A J β x i u ≤ combinedEnvelope A J β i u := by
  filter_upwards [A.reciprocal_envelope x i,A.upper_envelope x i] with u hr ht
  have hpos : 0 ≤ gaussian (J i) β u := (Real.exp_pos _).le
  exact ⟨add_nonneg hr.1 (mul_nonneg ht.1 hpos),
    add_le_add hr.2 (mul_le_mul_of_nonneg_right ht.2 hpos)⟩

theorem actual_common_row_tail {I X : Type*} [Nonempty X] (A : DensityBand I X)
    (J : I → ℝ) (β : ℝ) (i : I)
    (hq : IntegrableOn (fun u => A.q i u * Real.exp (-β*(|J i|+u^2))) (Ici 0) volume)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ x : X,
      (∑' n : ℕ, ∫ u in Icc (boundary (A.p x i) (K+n))
        (boundary (A.p x i) (K+n+1)), combinedIntegrand A J β x i u ∂volume) ≤ δ := by
  have hG : IntegrableOn (combinedEnvelope A J β i) (Ici 0) volume :=
    (A.reciprocal_integrable i).add hq
  have hG0 : ∀ᵐ u ∂(volume.restrict (Ici (0 : ℝ))), 0 ≤ combinedEnvelope A J β i u := by
    filter_upwards [A.reciprocal_nonnegative i,A.upper_envelope (Classical.choice (inferInstance : Nonempty X)) i] with u hr ht
    exact add_nonneg hr (mul_nonneg (ht.1.trans ht.2) (Real.exp_pos _).le)
  obtain ⟨R,hR,hsmall⟩ := envelope_tail_small (A.ref i) _ hG hG0 δ hδ
  obtain ⟨K,hK⟩ := exists_nat_ge (∫ u in Icc 0 R, A.q i u ∂volume)
  refine ⟨K,?_⟩
  intro x
  have hsub : Icc (0 : ℝ) R ⊆ Ici (0 : ℝ) := fun _ h => h.1
  have hu : ∀ᵐ u ∂base 0 R, (A.p x i).p u ≤ A.q i u := by
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) (A.upper_envelope x i)] with u hu
    exact hu.2
  have hc := cumulative_upper_envelope (A.p x i) (A.q i) R hR (A.upper_local i R hR) hu
  have hi := reciprocal_envelope_integrable (A.p x i) (A.g i)
    (A.measurable_p x i) (A.reciprocal_integrable i) (A.reciprocal_envelope x i)
  have hg : IntegrableOn (combinedIntegrand A J β x i) (Ici 0) volume :=
    hi.add (thermal_density_integrable A x J β i hq)
  exact (combined_coordinate_tail (A.p x i) _ _ hg hG
    (actual_combined_domination A J β x i) R hR K (hc.trans hK)).trans hsmall.le

end
end MacM.EMB.C05

namespace MacM.EMB.C05
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.InfiniteCellAssembly
open Wariorge.UniformGlobalResponse

def combinedCell {I X : Type*} (A : DensityBand I X) (J : I → ℝ)
    (β : ℝ) (x : X) (i : I) (n : ℕ) : ℝ :=
  ∫ u in Icc (boundary (A.p x i) n) (boundary (A.p x i) (n+1)),
    combinedIntegrand A J β x i u ∂volume

theorem actual_global_retention {I X : Type*} [Nonempty X] [DecidableEq I]
    (A : DensityBand I X) (J : I → ℝ) (β : ℝ)
    (hq : ∀ i, IntegrableOn (fun u => A.q i u * Real.exp (-β*(|J i|+u^2))) (Ici 0) volume)
    (hs : Summable (thermalEnvelope A J β))
    (e : ℝ) (he : 0 < e) :
    ∃ (S : Finset I) (K : I → ℕ), ∀ x : X,
      Summable (fun z : I × ℕ => if z.1 ∈ S ∧ z.2 < K z.1 then 0 else combinedCell A J β x z.1 z.2) ∧
      (∑' z : I × ℕ, if z.1 ∈ S ∧ z.2 < K z.1 then 0 else combinedCell A J β x z.1 z.2) < e := by
  let B := fun i => budget A i + thermalEnvelope A J β i
  have hG (i : I) : IntegrableOn (combinedEnvelope A J β i) (Ici 0) volume :=
    (A.reciprocal_integrable i).add (hq i)
  have hg (x : X) (i : I) : IntegrableOn (combinedIntegrand A J β x i) (Ici 0) volume :=
    (reciprocal_envelope_integrable (A.p x i) (A.g i) (A.measurable_p x i)
      (A.reciprocal_integrable i) (A.reciprocal_envelope x i)).add
      (thermal_density_integrable A x J β i (hq i))
  have hn (x : X) (i : I) : ∀ᵐ u ∂(volume.restrict (Ici (0 : ℝ))),
      0 ≤ combinedIntegrand A J β x i u :=
    (actual_combined_domination A J β x i).mono (fun _ h => h.1)
  apply uniform_finite_retention (combinedCell A J β) B
  · intro x i n
    apply integral_nonneg_of_ae
    have hsub : Icc (boundary (A.p x i) n) (boundary (A.p x i) (n+1)) ⊆ Ici (0 : ℝ) :=
      fun _ h => (boundary_spec (A.p x i) n).1.trans h.1
    exact ae_mono (Measure.restrict_mono hsub le_rfl) (hn x i)
  · intro i
    exact add_nonneg (budget_nonneg A i) (thermal_envelope_nonneg A (Classical.choice (inferInstance : Nonempty X)) J β i)
  · exact A.budget_summable.add hs
  · intro x i
    simpa [combinedCell] using weighted_cells_summable (A.p x i) _ 0 (hg x i) (hn x i)
  · intro x i
    have hsub : Ioi (0 : ℝ) ⊆ Ici (0 : ℝ) := fun u h => (show 0 < u from h).le
    have ht := combined_coordinate_tail (A.p x i) _ _ (hg x i) (hG i)
      (actual_combined_domination A J β x i) 0 le_rfl 0 (by simp [cumulative_zero])
    have hEq : (∫ u in Ioi (0 : ℝ), combinedEnvelope A J β i u ∂volume) = B i := by
      unfold combinedEnvelope B budget thermalEnvelope gaussian
      exact integral_add ((A.reciprocal_integrable i).mono_set hsub) ((hq i).mono_set hsub)
    rw [hEq] at ht
    simpa [combinedCell] using ht
  · intro i δ hδ
    exact actual_common_row_tail A J β i (hq i) δ hδ
  · exact he

end
end MacM.EMB.C05

namespace MacM.EMB.C05
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
open Wariorge.CellMeasure Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.GlobalCellEstimates Wariorge.InfiniteCellAssembly Wariorge.UniformGlobalResponse
open MacM.EMB.C01

theorem actual_reciprocal_budget {I X : Type*} (A : DensityBand I X) (x : X) :
    Summable (fun z : I × ℕ => reciprocalMass (A.p x z.1) z.2) ∧
    (∑' z : I × ℕ, reciprocalMass (A.p x z.1) z.2) ≤ ∑' i, budget A i := by
  apply pair_summable_and_bound (fun i n => reciprocalMass (A.p x i) n) (budget A)
    (fun i n => reciprocalMass_nonneg (A.p x i) (A.local_rec x i) n)
    _ A.budget_summable (budget_nonneg A)
  intro i S
  have hi := reciprocal_envelope_integrable (A.p x i) (A.g i)
    (A.measurable_p x i) (A.reciprocal_integrable i) (A.reciprocal_envelope x i)
  have hn : ∀ᵐ u ∂(volume.restrict (Ici (0 : ℝ))), 0 ≤ ((A.p x i).p u)⁻¹ := by
    filter_upwards [A.reciprocal_envelope x i] with u hu
    exact hu.1
  have hs := reciprocal_series_summable (A.p x i) 0 hi hn
  have hs' : Summable (reciprocalMass (A.p x i)) := by simpa using hs
  have hb := combined_coordinate_tail (A.p x i) (fun u => ((A.p x i).p u)⁻¹)
    (A.g i) hi (A.reciprocal_integrable i) (A.reciprocal_envelope x i)
    0 le_rfl 0 (by simp [cumulative_zero])
  have hb' : (∑' n, reciprocalMass (A.p x i) n) ≤ budget A i := by
    simpa [reciprocalMass,budget] using hb
  exact (hs'.sum_le_tsum S (fun n _ => reciprocalMass_nonneg (A.p x i) (A.local_rec x i) n)).trans hb'

theorem actual_atomic_additive {I X : Type*} (A : DensityBand I X) (x : X)
    (J : I → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (hq : ∀ i, IntegrableOn (fun u => A.q i u * Real.exp (-β*(|J i|+u^2))) (Ici 0) volume)
    (hs : Summable (thermalEnvelope A J β))
    (hqhalf : ∀ i, IntegrableOn (fun u => A.q i u * Real.exp (-(β/2)*(|J i|+u^2))) (Ici 0) volume)
    (hshalf : Summable (thermalEnvelope A J (β/2)))
    (hsub : ∀ i, Substitution (A.p x i))
    (hder : ∀ i, InverseDerivative (A.p x i))
    (hac : ∀ i, InverseAC (A.p x i))
    (hp : UnitPoincare) (hg : GaussianCalculus) :
    (∑' z : I × ℕ, atomWeight A x J β z.1 z.2) ≤
      (∑' i, thermalEnvelope A J β i)+β/Real.pi^2*(∑' i, budget A i) := by
  obtain ⟨ha,_⟩ := atoms_global_thermal A x J β hβ hqhalf hshalf
  obtain ⟨hr,hrb⟩ := removed_global_thermal A x J β hq hs
  obtain ⟨hd,hdb⟩ := actual_reciprocal_budget A x
  apply thermal_additive _ _ _ ha hr hd β _ _ hβ _ hdb hrb
  intro z
  have hi := reciprocal_envelope_integrable (A.p x z.1) (A.g z.1)
    (A.measurable_p x z.1) (A.reciprocal_integrable z.1) (A.reciprocal_envelope x z.1)
  exact gaussian_cell (A.p x z.1) (A.local_rec x z.1) hi
    (hsub z.1) (hder z.1) (hac z.1) hp hg (J z.1) β hβ z.2

-- TV triangle inequality and weighted compensation integral are
-- separate classical measure inputs, not an atomic thermal estimate.
theorem actual_restored_bound {I X : Type*} (A : DensityBand I X) (x : X)
    (J : I → ℝ) (β eps W tv R : ℝ)
    (hatom : (∑' z : I × ℕ, atomWeight A x J β z.1 z.2) ≤
      (∑' i, thermalEnvelope A J β i)+β/Real.pi^2*(∑' i, budget A i))
    (hq : ∀ i, IntegrableOn (fun u => A.q i u * Real.exp (-β*(|J i|+u^2))) (Ici 0) volume)
    (hs : Summable (thermalEnvelope A J β))
    (hR : R ≤ eps*W)
    (htv : tv ≤ (∑' z : I × ℕ, atomWeight A x J β z.1 z.2)+
      (∑' z : I × ℕ, removedWeight A x J β z.1 z.2)+R) :
    tv ≤ 2*(∑' i, thermalEnvelope A J β i)+
      β/Real.pi^2*(∑' i, budget A i)+eps*W :=
  restored_tv _ _ _ _ _ _ _ _ hatom (removed_global_thermal A x J β hq hs).2 hR tv htv

end
end MacM.EMB.C05

namespace MacM.EMB.C05
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
open Wariorge.CellMeasure Wariorge.CellResponse Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.GlobalCellEstimates Wariorge.InfiniteCellAssembly Wariorge.UniformGlobalResponse
open MacM.EMB.C01

theorem actual_combined_cell_identity {I X : Type*} (A : DensityBand I X)
    (J : I → ℝ) (β : ℝ) (x : X) (i : I) (n : ℕ)
    (hq : IntegrableOn (fun u => A.q i u * Real.exp (-β*(|J i|+u^2))) (Ici 0) volume) :
    combinedCell A J β x i n = reciprocalMass (A.p x i) n + removedWeight A x J β i n := by
  let P := A.p x i
  let c := quantileCell P (A.local_rec x i) n
  have hsub : Icc (boundary P n) (boundary P (n+1)) ⊆ Ici (0 : ℝ) :=
    fun _ h => (boundary_spec P n).1.trans h.1
  have hi := (reciprocal_envelope_integrable P (A.g i) (A.measurable_p x i)
    (A.reciprocal_integrable i) (A.reciprocal_envelope x i)).mono_set hsub
  have ht := (thermal_density_integrable A x J β i hq).mono_set hsub
  unfold combinedCell combinedIntegrand reciprocalMass removedWeight gaussian
  rw [integral_add hi ht]
  congr 1
  exact (density_integral c (fun u => Real.exp (-β*(|J i|+u^2)))).symm

theorem actual_omitted_atomic {I X : Type*} [Nonempty X] [DecidableEq I]
    (A : DensityBand I X) (J : I → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (hq : ∀ i, IntegrableOn (fun u => A.q i u * Real.exp (-β*(|J i|+u^2))) (Ici 0) volume)
    (hs : Summable (thermalEnvelope A J β))
    (hsub : ∀ x i, Substitution (A.p x i))
    (hder : ∀ x i, InverseDerivative (A.p x i))
    (hac : ∀ x i, InverseAC (A.p x i))
    (hp : UnitPoincare) (hg : GaussianCalculus)
    (e : ℝ) (he : 0 < e) :
    ∃ (S : Finset I) (K : I → ℕ), ∀ x : X,
      Summable (fun z : I × ℕ => if z.1 ∈ S ∧ z.2 < K z.1 then 0 else atomWeight A x J β z.1 z.2) ∧
      (∑' z : I × ℕ, if z.1 ∈ S ∧ z.2 < K z.1 then 0 else atomWeight A x J β z.1 z.2) < e := by
  let M := 1+β/Real.pi^2
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨S,K,hSK⟩ := actual_global_retention A J β hq hs (e/M) (div_pos he hM)
  refine ⟨S,K,?_⟩
  intro x
  let a := fun z : I × ℕ => if z.1 ∈ S ∧ z.2 < K z.1 then 0 else atomWeight A x J β z.1 z.2
  let b := fun z : I × ℕ => if z.1 ∈ S ∧ z.2 < K z.1 then 0 else combinedCell A J β x z.1 z.2
  have hb := (hSK x).1
  have ha0 : ∀ z, 0 ≤ a z := by
    intro z
    dsimp [a]
    split
    · exact le_rfl
    · exact (Real.exp_pos _).le
  have hab : ∀ z, a z ≤ M*b z := by
    intro z
    dsimp [a,b]
    split
    · simp
    · rw [actual_combined_cell_identity A J β x z.1 z.2 (hq z.1)]
      have hi := reciprocal_envelope_integrable (A.p x z.1) (A.g z.1)
        (A.measurable_p x z.1) (A.reciprocal_integrable z.1) (A.reciprocal_envelope x z.1)
      have hc := gaussian_cell (A.p x z.1) (A.local_rec x z.1) hi
        (hsub x z.1) (hder x z.1) (hac x z.1) hp hg (J z.1) β hβ z.2
      change |atomWeight A x J β z.1 z.2-removedWeight A x J β z.1 z.2| ≤
        β/Real.pi^2*reciprocalMass (A.p x z.1) z.2 at hc
      have hd := reciprocalMass_nonneg (A.p x z.1) (A.local_rec x z.1) z.2
      have hr : 0 ≤ removedWeight A x J β z.1 z.2 := by
        apply integral_nonneg
        intro u
        positivity
      have hc0 : 0 ≤ β/Real.pi^2 := by positivity
      dsimp [M]
      nlinarith [le_abs_self (atomWeight A x J β z.1 z.2-removedWeight A x J β z.1 z.2),
        mul_nonneg hc0 hr]
  have ha := Summable.of_nonneg_of_le ha0 hab (hb.mul_left M)
  refine ⟨ha,?_⟩
  have hle := tsum_le_tsum hab ha (hb.mul_left M)
  rw [tsum_mul_left] at hle
  exact hle.trans_lt ((mul_lt_mul_of_pos_left (hSK x).2 hM).trans_le
    (by rw [mul_div_cancel₀ _ (ne_of_gt hM)]))

end
end MacM.EMB.C05


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

-- Explicit analytic inputs; no assumed self-map, continuity or compactness.
theorem weighted_certificate {J : Type*} [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
    (P : NormalizedInputs J) (E : J → ℝ → ℝ) (β : ℝ)
    (hw : Measurable (weight P.W E β))
    (hs : (∑' j, ∫⁻ u, weight P.W E β (j,u) ∂μh) < ⊤)
    (K : Kernels J)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hcum : CumulativeTest (weighted P.W E β)
      (weighted_rows P.W E β hw tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))) P)
    (hclosed : AESubsequence (weighted P.W E β))
    (he : WeakExtraction (weighted P.W E β))
    (hc : MetricCompactCriterion (weighted P.W E β))
    (hweak : NormImpliesWeak (weighted P.W E β))
    (hcont : MetricContinuityCriterion (weighted P.W E β)) :
    let μ := weighted P.W E β
    (region μ).Nonempty ∧ IsClosed (region μ) ∧ Convex ℝ (region μ) ∧
    (∃ M : ℝ, ∀ f ∈ region μ, ‖f‖ ≤ M) ∧
    ∃ T : region μ → region μ,
      Continuous (fun f => (T f).val) ∧
      IsCompact (Set.range (fun f => (T f).val)) ∧
      ∀ f : region μ, (fun z => (T f).val z) =ᵐ[μ]
        responseFunction μ (normalizedInputs μ
          (weighted_rows P.W E β hw tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))) P) K f := by
  dsimp only
  let μ := weighted P.W E β
  letI : IsFiniteMeasure μ := finite_from_rows P.W E β tp07_rowTonelli_proved hw hs
  let hr := weighted_rows P.W E β hw tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
  let hm : RowMeas μ := tp07_rowMeas_proved μ hr
  let D := normalizedInputs μ hr P
  have hbudget : (K.C/8)*(∑' j, budget (band D) j) ≤ 1 := hb
  have hinv : ClassicalInverseBridge := classical_inverse_bridge_proved
  obtain ⟨hn,hcl,hcv,hbd,hct,hcp⟩ :=
    normalized_schauder_hypotheses μ hr hm P K hbudget hcum (tp07_uniformToNorm_proved μ)
      hinv tp07_window_support_proved tp07_unit_mean_proved tp07_tangent_lipschitz_proved tp06_inverse_response_proved tp07_unit_integral_proved tp07_inverse_integrable_proved tp07_kernel_local_bound_proved hclosed he hc hweak hcont
  exact ⟨hn,hcl,hcv,hbd,hilbertMap μ hr hm D K hbudget,hct,hcp,
    hilbertMap_ae μ hr hm D K hbudget⟩

theorem physical_weighted_certificate {J : Type*} [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
    (P : NormalizedInputs J) (a : J → ℝ) (β : ℝ)
    (hw : Measurable (weight P.W (fun k v => a k + v^2) β))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => a k + v^2) β (j,u) ∂μh) < ⊤)
    (K : Kernels J)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hclosed : AESubsequence (weighted P.W (fun k v => a k + v^2) β))
    (he : WeakExtraction (weighted P.W (fun k v => a k + v^2) β))
    (hc : MetricCompactCriterion (weighted P.W (fun k v => a k + v^2) β))
    (hweak : NormImpliesWeak (weighted P.W (fun k v => a k + v^2) β))
    (hcont : MetricContinuityCriterion (weighted P.W (fun k v => a k + v^2) β)) :
    let μ := weighted P.W (fun k v => a k + v^2) β
    (region μ).Nonempty ∧ IsClosed (region μ) ∧ Convex ℝ (region μ) ∧
    (∃ M : ℝ, ∀ f ∈ region μ, ‖f‖ ≤ M) ∧
    ∃ T : region μ → region μ,
      Continuous (fun f => (T f).val) ∧
      IsCompact (Set.range (fun f => (T f).val)) ∧
      ∀ f : region μ, (fun z => (T f).val z) =ᵐ[μ]
        responseFunction μ (normalizedInputs μ
          (weighted_rows P.W (fun k v => a k + v^2) β hw tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))) P) K f := by
  exact weighted_certificate P (fun k v => a k + v^2) β hw hs K hb
    (tp08_cumulativeTest_proved P a β hw hs) hclosed he hc hweak hcont

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

-- B01: retain the general-energy cumulative test; discharge five Hilbert interfaces.
theorem tp08_weighted_certificate {J : Type*} [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
    (P : NormalizedInputs J) (E : J → ℝ → ℝ) (β : ℝ)
    (hw : Measurable (weight P.W E β))
    (hs : (∑' j, ∫⁻ u, weight P.W E β (j,u) ∂μh) < ⊤)
    (K : Kernels J)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hcum : CumulativeTest (weighted P.W E β)
      (weighted_rows P.W E β hw tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))) P)
    :
    let μ := weighted P.W E β
    (region μ).Nonempty ∧ IsClosed (region μ) ∧ Convex ℝ (region μ) ∧
    (∃ M : ℝ, ∀ f ∈ region μ, ‖f‖ ≤ M) ∧
    ∃ T : region μ → region μ,
      Continuous (fun f => (T f).val) ∧
      IsCompact (Set.range (fun f => (T f).val)) ∧
      ∀ f : region μ, (fun z => (T f).val z) =ᵐ[μ]
        responseFunction μ (normalizedInputs μ
          (weighted_rows P.W E β hw tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))) P) K f := by
  let μ := weighted P.W E β
  letI : IsFiniteMeasure μ := finite_from_rows P.W E β tp07_rowTonelli_proved hw hs
  exact weighted_certificate P E β hw hs K hb hcum
    (tp08_aeSubsequence_proved μ)
    (tp08_weakExtraction_proved μ)
    (tp08_metricCompactCriterion_proved μ)
    (tp08_normImpliesWeak_proved μ)
    (tp08_metricContinuityCriterion_proved μ)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

-- B02: physical energy, with all external analytical interfaces discharged.
theorem tp08_physical_weighted_certificate {J : Type*} [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
    (P : NormalizedInputs J) (a : J → ℝ) (β : ℝ)
    (hw : Measurable (weight P.W (fun k v => a k + v^2) β))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => a k + v^2) β (j,u) ∂μh) < ⊤)
    (K : Kernels J)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    :
    let μ := weighted P.W (fun k v => a k + v^2) β
    (region μ).Nonempty ∧ IsClosed (region μ) ∧ Convex ℝ (region μ) ∧
    (∃ M : ℝ, ∀ f ∈ region μ, ‖f‖ ≤ M) ∧
    ∃ T : region μ → region μ,
      Continuous (fun f => (T f).val) ∧
      IsCompact (Set.range (fun f => (T f).val)) ∧
      ∀ f : region μ, (fun z => (T f).val z) =ᵐ[μ]
        responseFunction μ (normalizedInputs μ
          (weighted_rows P.W (fun k v => a k + v^2) β hw tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))) P) K f := by
  exact tp08_weighted_certificate P (fun k v => a k + v^2) β hw hs K hb
    (tp08_cumulativeTest_proved P a β hw hs)

end
end WP14.Terminal

-- C01-R02: diagnostic only; no new scientific declarations.
open Lean in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    let s := n.toString.toLower
    if (["brouwer", "schauder", "sperner", "subdivision", "simplicialcomplex", "stdsimplex", "finite_cover", "finite_subcover", "finite_cover", "totallybounded", "isseqcompact", "iscompact_convexhull", "convex.sum_mem", "centermass_mem_convexhull", "iscompact.elim_finite", "iscompact.tendsto", "fixedpoint", "fixedpt"].any fun k => (s.splitOn k).length > 1) then
      count := count + 1
      logInfo m!"C01 DECL {n} : {ci.type}"
  logInfo m!"C01 COMPLETE {count}"

#print axioms Convex.sum_mem
#print axioms Set.Finite.isCompact_convexHull
#print axioms exists_continuous_forall_mem_convex_of_local_const
#print axioms isClosed_fixedPoints
#print axioms WP14.Terminal.tp08_physical_weighted_certificate


namespace WP14.Sperner
open Finset
variable {V : Type*} [DecidableEq V]

theorem face_strict_card {A B : Finset V} (h : A ⊂ B) :
    A.card < B.card := Finset.card_lt_card h

theorem face_one_extension {A B : Finset V} (h : A ⊆ B)
    (hc : B.card = A.card + 1) :
    ∃ x ∈ B, x ∉ A ∧ B = insert x A := by
  obtain ⟨x, hx, hxa⟩ := Finset.exists_mem_not_mem_of_card_lt_card
    (show A.card < B.card by omega)
  refine ⟨x, hx, hxa, ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hx
    · exact h hz
  · rw [Finset.card_insert_of_not_mem hxa, hc]

theorem face_two_difference {A B : Finset V} (h : A ⊆ B)
    (hc : B.card = A.card + 2) :
    ∃ x y : V, x ≠ y ∧ B \ A = {x, y} := by
  apply Finset.card_eq_two.mp
  rw [Finset.card_sdiff h, hc]
  omega

theorem face_two_intermediates {A B : Finset V} (h : A ⊆ B)
    (hc : B.card = A.card + 2) :
    ∃ C D : Finset V, C ≠ D ∧
      ∀ E : Finset V, (A ⊆ E ∧ E ⊆ B ∧ E.card = A.card + 1) ↔
        E = C ∨ E = D := by
  obtain ⟨x, y, hxy, hd⟩ := face_two_difference h hc
  have hx : x ∈ B \ A := by rw [hd]; simp
  have hy : y ∈ B \ A := by rw [hd]; simp
  have hxa := (Finset.mem_sdiff.mp hx).2
  have hya := (Finset.mem_sdiff.mp hy).2
  refine ⟨insert x A, insert y A, ?_, ?_⟩
  · intro he
    have hm : x ∈ insert y A := by rw [← he]; simp
    exact (Finset.mem_insert.mp hm).elim hxy hxa
  · intro E
    constructor
    · rintro ⟨ha, hb, he⟩
      obtain ⟨z, hz, hza, rfl⟩ := face_one_extension ha he
      have hz' : z ∈ B \ A := Finset.mem_sdiff.mpr ⟨hb hz, hza⟩
      rw [hd] at hz'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
      rcases hz' with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · refine ⟨?_, ?_, Finset.card_insert_of_not_mem hxa⟩
        · intro z hz
          exact Finset.mem_insert_of_mem hz
        · intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact (Finset.mem_sdiff.mp hx).1
          · exact h hz
      · refine ⟨?_, ?_, Finset.card_insert_of_not_mem hya⟩
        · intro z hz
          exact Finset.mem_insert_of_mem hz
        · intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact (Finset.mem_sdiff.mp hy).1
          · exact h hz
end WP14.Sperner


namespace WP14.Sperner
open Finset
variable {V : Type*} [DecidableEq V]

theorem chain_rank_injective (C : Finset (Finset V))
    (h : ∀ A ∈ C, ∀ D ∈ C, A ⊆ D ∨ D ⊆ A) :
    Set.InjOn Finset.card (↑C : Set (Finset V)) := by
  intro A ha D hd he
  rcases h A ha D hd with hs | hs
  · exact Finset.eq_of_subset_of_card_le hs (by omega)
  · exact (Finset.eq_of_subset_of_card_le hs (by omega)).symm

theorem chain_rank_bounds (C : Finset (Finset V)) (B : Finset V)
    (h : ∀ A ∈ C, A.Nonempty ∧ A ⊆ B) :
    C.image Finset.card ⊆ Finset.Icc 1 B.card := by
  intro k hk
  obtain ⟨A, ha, rfl⟩ := Finset.mem_image.mp hk
  exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (h A ha).1,
    Finset.card_le_card (h A ha).2⟩

theorem chain_rank_card_le (C : Finset (Finset V)) (B : Finset V)
    (h : ∀ A ∈ C, A ⊆ B ∧ A.Nonempty)
    (hc : ∀ A ∈ C, ∀ D ∈ C, A ⊆ D ∨ D ⊆ A) :
    C.card ≤ B.card := by
  have hi := Finset.card_image_of_injOn (chain_rank_injective C hc)
  have hb := Finset.card_le_card (chain_rank_bounds C B
    (fun A ha => ⟨(h A ha).2, (h A ha).1⟩))
  rw [hi, Nat.card_Icc] at hb
  omega

theorem full_chain_rank_image (C : Finset (Finset V)) (B : Finset V)
    (h : ∀ A ∈ C, A.Nonempty ∧ A ⊆ B)
    (hc : ∀ A ∈ C, ∀ D ∈ C, A ⊆ D ∨ D ⊆ A)
    (hn : C.card = B.card) :
    C.image Finset.card = Finset.Icc 1 B.card := by
  apply Finset.eq_of_subset_of_card_le (chain_rank_bounds C B h)
  rw [Finset.card_image_of_injOn (chain_rank_injective C hc), Nat.card_Icc, hn]
  omega

theorem full_chain_unique_rank (C : Finset (Finset V)) (B : Finset V)
    (h : ∀ A ∈ C, A.Nonempty ∧ A ⊆ B)
    (hc : ∀ A ∈ C, ∀ D ∈ C, A ⊆ D ∨ D ⊆ A)
    (hn : C.card = B.card) (k : ℕ) (hk : k ∈ Finset.Icc 1 B.card) :
    ∃! A : Finset V, A ∈ C ∧ A.card = k := by
  rw [← full_chain_rank_image C B h hc hn] at hk
  obtain ⟨A, ha, he⟩ := Finset.mem_image.mp hk
  refine ⟨A, ⟨ha, he⟩, ?_⟩
  intro D hd
  exact chain_rank_injective C hc hd.1 ha (hd.2.trans he.symm)

theorem chain_missing_rank (C : Finset (Finset V)) (B : Finset V)
    (h : ∀ A ∈ C, A.Nonempty ∧ A ⊆ B)
    (hc : ∀ A ∈ C, ∀ D ∈ C, A ⊆ D ∨ D ⊆ A)
    (hn : C.card + 1 = B.card) :
    ∃! k : ℕ, k ∈ Finset.Icc 1 B.card ∧ k ∉ C.image Finset.card := by
  have he : (Finset.Icc 1 B.card).card = (C.image Finset.card).card + 1 := by
    rw [Nat.card_Icc, Finset.card_image_of_injOn (chain_rank_injective C hc)]
    omega
  obtain ⟨k, hk, hkn, heq⟩ := face_one_extension (chain_rank_bounds C B h) he
  refine ⟨k, ⟨hk, hkn⟩, ?_⟩
  intro j hj
  have hj' := hj.1
  rw [heq] at hj'
  exact (Finset.mem_insert.mp hj').elim id (fun hm => False.elim (hj.2 hm))
end WP14.Sperner


namespace WP14.Sperner
open Finset
variable {V : Type*} [DecidableEq V]

def FaceChain (C : Finset (Finset V)) (B : Finset V) : Prop :=
  (∀ A ∈ C, A.Nonempty ∧ A ⊆ B) ∧
  (∀ A ∈ C, ∀ D ∈ C, A ⊆ D ∨ D ⊆ A)

def MaximalFaceChain (C : Finset (Finset V)) (B : Finset V) : Prop :=
  FaceChain C B ∧ ∀ D : Finset (Finset V), FaceChain D B → C ⊆ D → D = C

theorem face_intermediate_rank {A B : Finset V} (h : A ⊆ B)
    (k : ℕ) (ha : A.card ≤ k) (hb : k ≤ B.card) :
    ∃ E, A ⊆ E ∧ E ⊆ B ∧ E.card = k :=
  Finset.exists_subsuperset_card_eq h ha hb

theorem chain_rank_orders_faces {A D : Finset V}
    (h : A ⊆ D ∨ D ⊆ A) (hc : A.card ≤ D.card) : A ⊆ D := by
  rcases h with h | h
  · exact h
  · have he := Finset.eq_of_subset_of_card_le h hc
    rw [he]

theorem chain_insert_missing_rank (C : Finset (Finset V)) (B : Finset V)
    (h : FaceChain C B) (k : ℕ) (hk : 1 ≤ k) (hkb : k ≤ B.card)
    (hm : k ∉ C.image Finset.card) :
    ∃ E : Finset V, E.card = k ∧ E ∉ C ∧ FaceChain (insert E C) B := by
  classical
  let S := insert (∅ : Finset V) (C.filter fun A => A.card < k)
  have hs : S.Nonempty := ⟨∅, by simp [S]⟩
  let R := S.image Finset.card
  have hr : R.Nonempty := ⟨0, Finset.mem_image.mpr ⟨∅, by simp [S], by simp⟩⟩
  obtain ⟨L, hl, hL⟩ := Finset.mem_image.mp (Finset.max'_mem R hr)
  have hl' : L = ∅ ∨ L ∈ C ∧ L.card < k := by
    simpa [S] using hl
  have hlk : L.card < k := by
    rcases hl' with he | he
    · simp [he]; omega
    · exact he.2
  have hlb : L ⊆ B := by
    rcases hl' with he | he
    · simp [he]
    · exact (h.1 L he.1).2
  let T := insert B (C.filter fun A => k < A.card)
  let Q := T.image Finset.card
  have hq : Q.Nonempty := ⟨B.card, Finset.mem_image.mpr ⟨B, by simp [T], rfl⟩⟩
  obtain ⟨U, hu, hU⟩ := Finset.mem_image.mp (Finset.min'_mem Q hq)
  have hu' : U = B ∨ U ∈ C ∧ k < U.card := by
    simpa [T] using hu
  have huk : k ≤ U.card := by
    rcases hu' with he | he
    · simpa [he] using hkb
    · omega
  have hub : U ⊆ B := by
    rcases hu' with he | he
    · simp [he]
    · exact (h.1 U he.1).2
  have hlu : L ⊆ U := by
    rcases hl' with he | he
    · simp [he]
    · rcases hu' with huB | huC
      · simpa [huB] using hlb
      · exact chain_rank_orders_faces (h.2 L he.1 U huC.1) (by omega)
  obtain ⟨E, hle, heu, hek⟩ := face_intermediate_rank hlu k (by omega) huk
  have hEn : E ∉ C := fun he => hm (Finset.mem_image.mpr ⟨E, he, hek⟩)
  have hcomp : ∀ A ∈ C, A ⊆ E ∨ E ⊆ A := by
    intro A ha
    have hne : A.card ≠ k := fun he => hm (Finset.mem_image.mpr ⟨A, ha, he⟩)
    by_cases hlt : A.card < k
    · left
      have haS : A ∈ S := by simp [S, ha, hlt]
      have hmax := Finset.le_max' R A.card (Finset.mem_image.mpr ⟨A, haS, rfl⟩)
      have haL : A ⊆ L := by
        rcases hl' with he | he
        · apply chain_rank_orders_faces (Or.inr (by simp [he]))
          omega
        · exact chain_rank_orders_faces (h.2 A ha L he.1) (by omega)
      exact haL.trans hle
    · right
      have hgt : k < A.card := by omega
      have haT : A ∈ T := by simp [T, ha, hgt]
      have hmin := Finset.min'_le Q A.card (Finset.mem_image.mpr ⟨A, haT, rfl⟩)
      have hUA : U ⊆ A := by
        rcases hu' with he | he
        · apply chain_rank_orders_faces (Or.inr (by simpa [he] using (h.1 A ha).2))
          omega
        · exact chain_rank_orders_faces (h.2 U he.1 A ha) (by omega)
      exact heu.trans hUA
  refine ⟨E, hek, hEn, ?_, ?_⟩
  · intro A ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact ⟨Finset.card_pos.mp (by omega), heu.trans hub⟩
    · exact h.1 A ha
  · intro A ha D hd
    rcases Finset.mem_insert.mp ha with hAE | haC
    · rcases Finset.mem_insert.mp hd with hDE | hdC
      · rw [hAE, hDE]
        exact Or.inl (fun _ hx => hx)
      · rw [hAE]
        exact (hcomp D hdC).symm
    · rcases Finset.mem_insert.mp hd with hDE | hdC
      · rw [hDE]
        exact hcomp A haC
      · exact h.2 A haC D hdC

theorem full_chain_is_maximal (C : Finset (Finset V)) (B : Finset V)
    (h : FaceChain C B) (hn : C.card = B.card) : MaximalFaceChain C B := by
  refine ⟨h, ?_⟩
  intro D hd hs
  have hb := chain_rank_card_le D B (fun A ha => ⟨(hd.1 A ha).2, (hd.1 A ha).1⟩) hd.2
  exact (Finset.eq_of_subset_of_card_le hs (by omega)).symm

theorem maximal_chain_is_full (C : Finset (Finset V)) (B : Finset V)
    (h : MaximalFaceChain C B) : C.card = B.card := by
  have hb := chain_rank_card_le C B (fun A ha => ⟨(h.1.1 A ha).2, (h.1.1 A ha).1⟩) h.1.2
  by_contra hn
  have hi := Finset.card_image_of_injOn (chain_rank_injective C h.1.2)
  have hc : (C.image Finset.card).card < (Finset.Icc 1 B.card).card := by
    rw [hi, Nat.card_Icc]
    omega
  obtain ⟨k, hk, hm⟩ := Finset.exists_mem_not_mem_of_card_lt_card hc
  obtain ⟨E, _, he, hE⟩ := chain_insert_missing_rank C B h.1 k
    (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 hm
  have heq := h.2 (insert E C) hE (fun _ ha => Finset.mem_insert_of_mem ha)
  exact he (by rw [← heq]; simp)

theorem maximal_chain_iff_full (C : Finset (Finset V)) (B : Finset V)
    (h : FaceChain C B) : MaximalFaceChain C B ↔ C.card = B.card :=
  ⟨maximal_chain_is_full C B, full_chain_is_maximal C B h⟩
end WP14.Sperner


namespace WP14.Sperner
open Finset
variable {V : Type*} [DecidableEq V]

def IsFaceComplex (K : Finset (Finset V)) : Prop :=
  ∀ A ∈ K, ∀ B ⊆ A, B ∈ K

def nonemptyFaces (K : Finset (Finset V)) : Finset (Finset V) :=
  K.filter fun A => A.Nonempty

noncomputable def subdivision (K : Finset (Finset V)) :
    Finset (Finset (Finset V)) := by
  classical
  exact (nonemptyFaces K).powerset.filter
    (fun C => ∀ A ∈ C, ∀ D ∈ C, A ⊆ D ∨ D ⊆ A)

theorem mem_nonemptyFaces (K : Finset (Finset V)) (A : Finset V) :
    A ∈ nonemptyFaces K ↔ A ∈ K ∧ A.Nonempty := by
  unfold nonemptyFaces
  exact Finset.mem_filter

theorem mem_subdivision (K : Finset (Finset V)) (C : Finset (Finset V)) :
    C ∈ subdivision K ↔
      (∀ A ∈ C, A ∈ K ∧ A.Nonempty) ∧
      (∀ A ∈ C, ∀ D ∈ C, A ⊆ D ∨ D ⊆ A) := by
  classical
  unfold subdivision
  rw [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hs, hc⟩
    exact ⟨fun A ha => (mem_nonemptyFaces K A).mp (hs ha), hc⟩
  · rintro ⟨hs, hc⟩
    exact ⟨fun A ha => (mem_nonemptyFaces K A).mpr (hs A ha), hc⟩

theorem subdivision_empty_mem (K : Finset (Finset V)) :
    (∅ : Finset (Finset V)) ∈ subdivision K := by
  apply (mem_subdivision K _).mpr
  simp

theorem subdivision_singleton_mem (K : Finset (Finset V)) (A : Finset V) :
    ({A} : Finset (Finset V)) ∈ subdivision K ↔ A ∈ K ∧ A.Nonempty := by
  rw [mem_subdivision]
  constructor
  · intro h
    exact h.1 A (Finset.mem_singleton_self A)
  · intro h
    refine ⟨?_, ?_⟩
    · intro D hd
      rw [Finset.mem_singleton.mp hd]
      exact h
    · intro D hd E he
      rw [Finset.mem_singleton.mp hd, Finset.mem_singleton.mp he]
      exact Or.inl (fun _ hx => hx)

theorem subdivision_downward_closed (K : Finset (Finset V))
    {C D : Finset (Finset V)} (hc : C ∈ subdivision K) (hd : D ⊆ C) :
    D ∈ subdivision K := by
  have h := (mem_subdivision K C).mp hc
  exact (mem_subdivision K D).mpr
    ⟨fun A ha => h.1 A (hd ha),
      fun A ha E he => h.2 A (hd ha) E (hd he)⟩

theorem subdivision_isFaceComplex (K : Finset (Finset V)) :
    IsFaceComplex (subdivision K) := by
  intro C hc D hd
  exact subdivision_downward_closed K hc hd
end WP14.Sperner


namespace WP14.Sperner
open Finset
variable {V : Type*} [DecidableEq V]

def IsFacet (K : Finset (Finset V)) (A : Finset V) : Prop :=
  A ∈ K ∧ ∀ B ∈ K, A ⊆ B → B = A

def IsPure (K : Finset (Finset V)) (N : ℕ) : Prop :=
  K.Nonempty ∧ ∀ A, IsFacet K A → A.card = N

theorem face_exists_facet (K : Finset (Finset V)) (A : Finset V)
    (ha : A ∈ K) : ∃ B, IsFacet K B ∧ A ⊆ B := by
  classical
  let S := K.filter fun B => A ⊆ B
  let R := S.image Finset.card
  have haS : A ∈ S := by simp [S, ha]
  have hr : R.Nonempty := ⟨A.card, Finset.mem_image.mpr ⟨A, haS, rfl⟩⟩
  obtain ⟨B, hb, hB⟩ := Finset.mem_image.mp (Finset.max'_mem R hr)
  have hb' : B ∈ K ∧ A ⊆ B := Finset.mem_filter.mp hb
  refine ⟨B, ⟨hb'.1, ?_⟩, hb'.2⟩
  intro D hd hbd
  have hdS : D ∈ S := Finset.mem_filter.mpr ⟨hd, hb'.2.trans hbd⟩
  have hm := Finset.le_max' R D.card (Finset.mem_image.mpr ⟨D, hdS, rfl⟩)
  exact (Finset.eq_of_subset_of_card_le hbd (by omega)).symm

theorem subdivision_chain_has_top (K : Finset (Finset V))
    (C : Finset (Finset V)) (hc : C ∈ subdivision K) (hn : C.Nonempty) :
    ∃ B ∈ C, ∀ A ∈ C, A ⊆ B := by
  classical
  let R := C.image Finset.card
  obtain ⟨A, ha⟩ := hn
  have hr : R.Nonempty := ⟨A.card, Finset.mem_image.mpr ⟨A, ha, rfl⟩⟩
  obtain ⟨B, hb, hB⟩ := Finset.mem_image.mp (Finset.max'_mem R hr)
  refine ⟨B, hb, ?_⟩
  intro D hd
  have hm := Finset.le_max' R D.card (Finset.mem_image.mpr ⟨D, hd, rfl⟩)
  exact chain_rank_orders_faces ((mem_subdivision K C).mp hc |>.2 D hd B hb) (by omega)

theorem faceChain_mem_subdivision (K : Finset (Finset V))
    (hK : IsFaceComplex K) {B : Finset V} (hb : B ∈ K)
    {C : Finset (Finset V)} (hc : FaceChain C B) : C ∈ subdivision K :=
  (mem_subdivision K C).mpr
    ⟨fun A ha => ⟨hK B hb A (hc.1 A ha).2, (hc.1 A ha).1⟩, hc.2⟩

theorem subdivision_facet_top_is_facet (K : Finset (Finset V))
    (C : Finset (Finset V)) (hc : IsFacet (subdivision K) C)
    {B : Finset V} (hb : B ∈ C) (ht : ∀ A ∈ C, A ⊆ B) :
    IsFacet K B := by
  have h := (mem_subdivision K C).mp hc.1
  refine ⟨(h.1 B hb).1, ?_⟩
  intro D hd hbd
  have hn : D.Nonempty := by
    obtain ⟨x, hx⟩ := (h.1 B hb).2
    exact ⟨x, hbd hx⟩
  have hi : insert D C ∈ subdivision K := by
    apply (mem_subdivision K _).mpr
    refine ⟨?_, ?_⟩
    · intro A ha
      rcases Finset.mem_insert.mp ha with he | haC
      · rw [he]
        exact ⟨hd, hn⟩
      · exact h.1 A haC
    · intro A ha E he
      rcases Finset.mem_insert.mp ha with haD | haC
      · rcases Finset.mem_insert.mp he with heD | heC
        · rw [haD, heD]
          exact Or.inl (fun _ hx => hx)
        · rw [haD]
          exact Or.inr ((ht E heC).trans hbd)
      · rcases Finset.mem_insert.mp he with heD | heC
        · rw [heD]
          exact Or.inl ((ht A haC).trans hbd)
        · exact h.2 A haC E heC
  have he := hc.2 (insert D C) hi (fun _ ha => Finset.mem_insert_of_mem ha)
  have hdC : D ∈ C := by rw [← he]; exact Finset.mem_insert_self D C
  exact Finset.Subset.antisymm (ht D hdC) hbd

theorem subdivision_facet_iff (K : Finset (Finset V))
    (hK : IsFaceComplex K) (hn : K.Nonempty) (C : Finset (Finset V)) :
    IsFacet (subdivision K) C ↔ ∃ B, IsFacet K B ∧ MaximalFaceChain C B := by
  constructor
  · intro hc
    by_cases hC : C.Nonempty
    · obtain ⟨B, hb, ht⟩ := subdivision_chain_has_top K C hc.1 hC
      have hf := subdivision_facet_top_is_facet K C hc hb ht
      have h := (mem_subdivision K C).mp hc.1
      refine ⟨B, hf, ⟨⟨fun A ha => ⟨(h.1 A ha).2, ht A ha⟩, h.2⟩, ?_⟩⟩
      intro D hd hs
      exact hc.2 D (faceChain_mem_subdivision K hK hf.1 hd) hs
    · have he : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
      obtain ⟨A, ha⟩ := hn
      obtain ⟨B, hb, _⟩ := face_exists_facet K A ha
      have hB : B = ∅ := by
        by_contra hne
        have hbn : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
        have hs := (subdivision_singleton_mem K B).mpr ⟨hb.1, hbn⟩
        have heq := hc.2 {B} hs (by simp [he])
        have hm := Finset.mem_singleton_self B
        rw [heq, he] at hm
        exact Finset.not_mem_empty B hm
      refine ⟨B, hb, (full_chain_is_maximal C B ?_ (by simp [he, hB]))⟩
      simp [FaceChain, he]
  · rintro ⟨B, hb, hc⟩
    refine ⟨faceChain_mem_subdivision K hK hb.1 hc.1, ?_⟩
    intro D hd hs
    by_cases hD : D.Nonempty
    · obtain ⟨E, he, ht⟩ := subdivision_chain_has_top K D hd hD
      have h := (mem_subdivision K D).mp hd
      have hcard := maximal_chain_is_full C B hc
      have hBE : B ⊆ E := by
        by_cases hbn : B.Nonempty
        · have hfull := full_chain_rank_image C B hc.1.1 hc.1.2 hcard
          have hm : B.card ∈ C.image Finset.card := by
            rw [hfull]
            exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hbn, le_rfl⟩
          obtain ⟨A, ha, hA⟩ := Finset.mem_image.mp hm
          have heq := Finset.eq_of_subset_of_card_le (hc.1.1 A ha).2 (by omega)
          rw [← heq]
          exact ht A (hs ha)
        · have heq := Finset.not_nonempty_iff_eq_empty.mp hbn
          simp [heq]
      have heq := hb.2 E (h.1 E he).1 hBE
      exact hc.2 D ⟨fun A ha => ⟨(h.1 A ha).2, by simpa [heq] using ht A ha⟩, h.2⟩ hs
    · have he := Finset.not_nonempty_iff_eq_empty.mp hD
      exact Finset.Subset.antisymm (by simp [he]) hs

theorem subdivision_preserves_purity (K : Finset (Finset V))
    (hK : IsFaceComplex K) (N : ℕ) (hp : IsPure K N) :
    IsPure (subdivision K) N := by
  refine ⟨⟨∅, subdivision_empty_mem K⟩, ?_⟩
  intro C hc
  obtain ⟨B, hb, hchain⟩ := (subdivision_facet_iff K hK hp.1 C).mp hc
  exact (maximal_chain_is_full C B hchain).trans (hp.2 B hb)
end WP14.Sperner


namespace WP14.Sperner
open Finset
variable {V : Type*} [DecidableEq V]

noncomputable def incidentFacets (K : Finset (Finset V)) (A : Finset V) :
    Finset (Finset V) := by
  classical
  exact K.filter fun B => IsFacet K B ∧ A ⊆ B

theorem mem_incidentFacets (K : Finset (Finset V)) (A B : Finset V) :
    B ∈ incidentFacets K A ↔ IsFacet K B ∧ A ⊆ B := by
  classical
  unfold incidentFacets
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.1.1, h⟩⟩

theorem pure_face_card_le (K : Finset (Finset V)) (N : ℕ)
    (hp : IsPure K N) {A : Finset V} (ha : A ∈ K) : A.card ≤ N := by
  obtain ⟨B, hb, hs⟩ := face_exists_facet K A ha
  rw [← hp.2 B hb]
  exact Finset.card_le_card hs

theorem ridge_missing_nonmaximal_rank (C : Finset (Finset V)) (B : Finset V)
    (h : FaceChain C B) (hb : B ∈ C) (hn : C.card + 1 = B.card) :
    ∃ r : ℕ, 1 ≤ r ∧ r < B.card ∧ r ∉ C.image Finset.card ∧
      ∀ k, 1 ≤ k → k ≤ B.card → k ≠ r → k ∈ C.image Finset.card := by
  obtain ⟨r, hr, hu⟩ := chain_missing_rank C B h.1 h.2 hn
  have hrb := Finset.mem_Icc.mp hr.1
  have ht : B.card ∈ C.image Finset.card := Finset.mem_image.mpr ⟨B, hb, rfl⟩
  have hne : r ≠ B.card := fun he => hr.2 (he ▸ ht)
  refine ⟨r, hrb.1, by omega, hr.2, ?_⟩
  intro k hk hkb hkr
  by_contra hm
  exact hkr (hu k ⟨Finset.mem_Icc.mpr ⟨hk, hkb⟩, hm⟩)

theorem ridge_adjacent_faces (C : Finset (Finset V)) (B : Finset V)
    (h : FaceChain C B) (r : ℕ) (hr : 1 ≤ r) (hrb : r < B.card)
    (hall : ∀ k, 1 ≤ k → k ≤ B.card → k ≠ r → k ∈ C.image Finset.card) :
    ∃ L U : Finset V, (L = ∅ ∨ L ∈ C) ∧ U ∈ C ∧
      L.card + 1 = r ∧ U.card = r + 1 ∧ L ⊆ U := by
  obtain ⟨U, hu, huc⟩ := Finset.mem_image.mp (hall (r+1) (by omega) (by omega) (by omega))
  by_cases he : r = 1
  · exact ⟨∅, U, Or.inl rfl, hu, by simp [he], huc, by simp⟩
  · obtain ⟨L, hl, hlc⟩ := Finset.mem_image.mp (hall (r-1) (by omega) (by omega) (by omega))
    exact ⟨L, U, Or.inr hl, hu, by omega, huc,
      chain_rank_orders_faces (h.2 L hl U hu) (by omega)⟩

theorem ridge_intermediate_comparable (C : Finset (Finset V)) (B : Finset V)
    (h : FaceChain C B) (r : ℕ) (hr : 1 ≤ r)
    (hm : r ∉ C.image Finset.card) {L U E : Finset V}
    (hl : L = ∅ ∨ L ∈ C) (hu : U ∈ C)
    (hlc : L.card + 1 = r) (huc : U.card = r + 1)
    (hle : L ⊆ E) (heu : E ⊆ U) (hec : E.card = r) :
    E ∉ C ∧ FaceChain (insert E C) B := by
  have hen : E ∉ C := by
    intro he
    exact hm (Finset.mem_image.mpr ⟨E, he, hec⟩)
  have hcomp : ∀ A ∈ C, A ⊆ E ∨ E ⊆ A := by
    intro A ha
    have hne : A.card ≠ r := fun he => hm (Finset.mem_image.mpr ⟨A, ha, he⟩)
    by_cases ha' : A.card < r
    · left
      apply Finset.Subset.trans _ hle
      rcases hl with he | hl'
      · have hc := Finset.card_pos.mpr (h.1 A ha).1
        rw [he, Finset.card_empty] at hlc
        omega
      · exact chain_rank_orders_faces (h.2 A ha L hl') (by omega)
    · exact Or.inr (heu.trans (chain_rank_orders_faces (h.2 U hu A ha) (by omega)))
  refine ⟨hen, ⟨?_, ?_⟩⟩
  · intro A ha
    rcases Finset.mem_insert.mp ha with he | ha'
    · rw [he]
      exact ⟨Finset.card_pos.mp (by omega), heu.trans (h.1 U hu).2⟩
    · exact h.1 A ha'
  · intro A ha D hd
    rcases Finset.mem_insert.mp ha with he | ha'
    · rcases Finset.mem_insert.mp hd with hd' | hd'
      · rw [he, hd']
        exact Or.inl (fun _ hx => hx)
      · rw [he]
        exact (hcomp D hd').symm
    · rcases Finset.mem_insert.mp hd with he | hd'
      · rw [he]
        exact hcomp A ha'
      · exact h.2 A ha' D hd'

theorem ridge_completion_iff (K : Finset (Finset V)) (hK : IsFaceComplex K)
    (N : ℕ) (hp : IsPure K N) (C : Finset (Finset V)) (B : Finset V)
    (hb : IsFacet K B) (h : FaceChain C B) (ht : B ∈ C)
    (hn : C.card + 1 = N) (r : ℕ) (hr : 1 ≤ r)
    (hm : r ∉ C.image Finset.card) {L U : Finset V}
    (hl : L = ∅ ∨ L ∈ C) (hu : U ∈ C)
    (hlc : L.card + 1 = r) (huc : U.card = r + 1)
    (D : Finset (Finset V)) :
    D ∈ incidentFacets (subdivision K) C ↔
      ∃ E : Finset V, L ⊆ E ∧ E ⊆ U ∧ E.card = r ∧ D = insert E C := by
  have hbc := hp.2 B hb
  constructor
  · intro hd
    obtain ⟨hf, hs⟩ := (mem_incidentFacets _ _ _).mp hd
    have hdc := (subdivision_preserves_purity K hK N hp).2 D hf
    obtain ⟨E, he, hen, heq⟩ := face_one_extension hs (by omega)
    obtain ⟨F, hf', hc⟩ := (subdivision_facet_iff K hK hp.1 D).mp hf
    have hBF := (hc.1.1 B (hs ht)).2
    have hFB := hb.2 F hf'.1 hBF
    have hchain : FaceChain D B := by simpa [hFB] using hc.1
    have hfull := full_chain_rank_image D B hchain.1 hchain.2 (by omega)
    have hrb : r ≤ B.card := by
      have hh := Finset.card_le_card (h.1 U hu).2
      omega
    have hri : r ∈ D.image Finset.card := by
      rw [hfull]
      exact Finset.mem_Icc.mpr ⟨hr, hrb⟩
    obtain ⟨A, ha, hac⟩ := Finset.mem_image.mp hri
    have haE : A = E := by
      rw [heq] at ha
      exact (Finset.mem_insert.mp ha).elim id (fun hh => False.elim (hm (Finset.mem_image.mpr ⟨A, hh, hac⟩)))
    have hec : E.card = r := by simpa [haE] using hac
    refine ⟨E, ?_, ?_, hec, heq⟩
    · rcases hl with hl' | hl'
      · simp [hl']
      · exact chain_rank_orders_faces (hchain.2 L (hs hl') E he) (by omega)
    · exact chain_rank_orders_faces (hchain.2 E he U (hs hu)) (by omega)
  · rintro ⟨E, hle, heu, hec, rfl⟩
    obtain ⟨hen, hc⟩ := ridge_intermediate_comparable C B h r hr hm hl hu hlc huc hle heu hec
    have hcard : (insert E C).card = B.card := by
      rw [Finset.card_insert_of_not_mem hen]
      omega
    exact (mem_incidentFacets _ _ _).mpr
      ⟨(subdivision_facet_iff K hK hp.1 _).mpr ⟨B, hb, full_chain_is_maximal _ _ hc hcard⟩,
        Finset.subset_insert E C⟩

theorem ridge_interior_exactly_two (K : Finset (Finset V)) (hK : IsFaceComplex K)
    (N : ℕ) (hp : IsPure K N) (C : Finset (Finset V)) (B : Finset V)
    (hb : IsFacet K B) (h : FaceChain C B) (ht : B ∈ C)
    (hn : C.card + 1 = N) :
    (incidentFacets (subdivision K) C).card = 2 := by
  classical
  have hbc := hp.2 B hb
  obtain ⟨r, hr, hrb, hm, hall⟩ := ridge_missing_nonmaximal_rank C B h ht (by omega)
  obtain ⟨L, U, hl, hu, hlc, huc, hlu⟩ := ridge_adjacent_faces C B h r hr hrb hall
  obtain ⟨E, F, hef, hiff⟩ := face_two_intermediates hlu (by omega)
  have he := (hiff E).mpr (Or.inl rfl)
  have hf := (hiff F).mpr (Or.inr rfl)
  have hen : E ∉ C := fun hh => hm (Finset.mem_image.mpr ⟨E, hh, by omega⟩)
  have hfn : F ∉ C := fun hh => hm (Finset.mem_image.mpr ⟨F, hh, by omega⟩)
  apply Finset.card_eq_two.mpr
  refine ⟨insert E C, insert F C, ?_, ?_⟩
  · intro heq
    have hh : E ∈ insert F C := by rw [← heq]; exact Finset.mem_insert_self E C
    exact (Finset.mem_insert.mp hh).elim hef hen
  · ext D
    rw [ridge_completion_iff K hK N hp C B hb h ht hn r hr hm hl hu hlc huc]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨G, hlg, hgu, hgc, rfl⟩
      rcases (hiff G).mp ⟨hlg, hgu, by omega⟩ with hg | hg
      · exact Or.inl (by rw [hg])
      · exact Or.inr (by rw [hg])
    · rintro (rfl | rfl)
      · exact ⟨E, he.1, he.2.1, by omega, rfl⟩
      · exact ⟨F, hf.1, hf.2.1, by omega, rfl⟩
end WP14.Sperner


namespace WP14.Sperner
open Finset
variable {V : Type*} [DecidableEq V]

theorem ridge_full_chain_top (C : Finset (Finset V)) (A : Finset V)
    (h : FaceChain C A) (hc : C.card = A.card) (ha : A.Nonempty) :
    A ∈ C := by
  have hi := full_chain_rank_image C A h.1 h.2 hc
  have hm : A.card ∈ C.image Finset.card := by
    rw [hi]
    exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr ha, le_rfl⟩
  obtain ⟨B, hb, hbc⟩ := Finset.mem_image.mp hm
  have he := Finset.eq_of_subset_of_card_le (h.1 B hb).2 (by omega)
  simpa [he] using hb

theorem ridge_top_extension_chain (C : Finset (Finset V)) (A B : Finset V)
    (h : FaceChain C A) (hc : C.card = A.card)
    (hab : A ⊆ B) (hb : A.card + 1 = B.card) :
    B ∉ C ∧ MaximalFaceChain (insert B C) B := by
  have hn : B ∉ C := by
    intro hm
    have hh := Finset.card_le_card (h.1 B hm).2
    omega
  have hbn : B.Nonempty := Finset.card_pos.mp (by omega)
  have hchain : FaceChain (insert B C) B := by
    refine ⟨?_, ?_⟩
    · intro E he
      rcases Finset.mem_insert.mp he with he | he
      · rw [he]
        exact ⟨hbn, fun _ hx => hx⟩
      · exact ⟨(h.1 E he).1, (h.1 E he).2.trans hab⟩
    · intro E he F hf
      rcases Finset.mem_insert.mp he with he | he
      · rcases Finset.mem_insert.mp hf with hf | hf
        · rw [he, hf]
          exact Or.inl (fun _ hx => hx)
        · rw [he]
          exact Or.inr ((h.1 F hf).2.trans hab)
      · rcases Finset.mem_insert.mp hf with hf | hf
        · rw [hf]
          exact Or.inl ((h.1 E he).2.trans hab)
        · exact h.2 E he F hf
  exact ⟨hn, full_chain_is_maximal _ _ hchain (by rw [Finset.card_insert_of_not_mem hn]; omega)⟩

theorem ridge_top_completion_mem (K : Finset (Finset V)) (hK : IsFaceComplex K)
    (N : ℕ) (hp : IsPure K N) (C : Finset (Finset V)) (A B : Finset V)
    (h : FaceChain C A) (hc : C.card = A.card) (ha : A.card + 1 = N)
    (hb : B ∈ incidentFacets K A) :
    insert B C ∈ incidentFacets (subdivision K) C := by
  obtain ⟨hf, hs⟩ := (mem_incidentFacets K A B).mp hb
  have hbc := hp.2 B hf
  obtain ⟨_, hm⟩ := ridge_top_extension_chain C A B h hc hs (by omega)
  exact (mem_incidentFacets _ _ _).mpr
    ⟨(subdivision_facet_iff K hK hp.1 _).mpr ⟨B, hf, hm⟩, Finset.subset_insert B C⟩

theorem ridge_top_completion_iff (K : Finset (Finset V)) (hK : IsFaceComplex K)
    (N : ℕ) (hp : IsPure K N) (C : Finset (Finset V)) (A : Finset V)
    (h : FaceChain C A) (hc : C.card = A.card) (ha : A.card + 1 = N)
    (D : Finset (Finset V)) :
    D ∈ incidentFacets (subdivision K) C ↔
      ∃ B ∈ incidentFacets K A, D = insert B C := by
  constructor
  · intro hd
    obtain ⟨hf, hs⟩ := (mem_incidentFacets _ _ _).mp hd
    obtain ⟨B, hb, hm⟩ := (subdivision_facet_iff K hK hp.1 D).mp hf
    have hbc := hp.2 B hb
    have hab : A ⊆ B := by
      by_cases han : A.Nonempty
      · exact (hm.1.1 A (hs (ridge_full_chain_top C A h hc han))).2
      · have he := Finset.not_nonempty_iff_eq_empty.mp han
        simp [he]
    have hbd : B ∈ D := ridge_full_chain_top D B hm.1
      (maximal_chain_is_full D B hm) (Finset.card_pos.mp (by omega))
    have hbn : B ∉ C := by
      intro hh
      have hle := Finset.card_le_card (h.1 B hh).2
      omega
    have hi : insert B C ⊆ D := by
      intro E he
      rcases Finset.mem_insert.mp he with he | he
      · simpa [he] using hbd
      · exact hs he
    have heq := Finset.eq_of_subset_of_card_le hi (by
      rw [Finset.card_insert_of_not_mem hbn, maximal_chain_is_full D B hm]
      omega)
    exact ⟨B, (mem_incidentFacets K A B).mpr ⟨hb, hab⟩, heq.symm⟩
  · rintro ⟨B, hb, rfl⟩
    exact ridge_top_completion_mem K hK N hp C A B h hc ha hb

theorem ridge_top_completion_injective (K : Finset (Finset V))
    (N : ℕ) (hp : IsPure K N) (C : Finset (Finset V)) (A : Finset V)
    (h : FaceChain C A) (ha : A.card + 1 = N) :
    Set.InjOn (fun B : Finset V => insert B C) (↑(incidentFacets K A) : Set (Finset V)) := by
  intro B hb E he heq
  have hb' := (mem_incidentFacets K A B).mp (Finset.mem_coe.mp hb)
  have hbc := hp.2 B hb'.1
  have hbn : B ∉ C := by
    intro hh
    have hle := Finset.card_le_card (h.1 B hh).2
    omega
  change insert B C = insert E C at heq
  have hh : B ∈ insert E C := by rw [← heq]; exact Finset.mem_insert_self B C
  exact (Finset.mem_insert.mp hh).elim id (fun hh => False.elim (hbn hh))

theorem ridge_inherited_incidence (K : Finset (Finset V)) (hK : IsFaceComplex K)
    (N : ℕ) (hp : IsPure K N) (C : Finset (Finset V)) (A : Finset V)
    (h : FaceChain C A) (hc : C.card = A.card) (ha : A.card + 1 = N) :
    (incidentFacets (subdivision K) C).card = (incidentFacets K A).card := by
  classical
  have heq : incidentFacets (subdivision K) C =
      (incidentFacets K A).image (fun B => insert B C) := by
    ext D
    rw [ridge_top_completion_iff K hK N hp C A h hc ha, Finset.mem_image]
    constructor
    · rintro ⟨B, hb, he⟩
      exact ⟨B, hb, he.symm⟩
    · rintro ⟨B, hb, he⟩
      exact ⟨B, hb, he.symm⟩
  rw [heq]
  exact Finset.card_image_of_injOn (ridge_top_completion_injective K N hp C A h ha)
end WP14.Sperner

namespace WP14.Sperner

open Finset

variable {V : Type*} [DecidableEq V]

theorem subdivision_ridge_classification
    (K : Finset (Finset V))
    (hK : IsFaceComplex K)
    (N : ℕ) (hp : IsPure K N)
    (C : Finset (Finset V))
    (hc : C ∈ subdivision K)
    (hn : C.card + 1 = N) :
    (∃ B, IsFacet K B ∧ FaceChain C B ∧ B ∈ C) ∨
    (∃ A ∈ K, FaceChain C A ∧
      C.card = A.card ∧ A.card + 1 = N) := by
  classical
  obtain ⟨D, hd, hCD⟩ :=
    face_exists_facet (subdivision K) C hc
  obtain ⟨B, hb, hD⟩ :=
    (subdivision_facet_iff K hK hp.1 D).mp hd
  have hbc := hp.2 B hb
  have hCB : FaceChain C B :=
    ⟨fun E he => hD.1.1 E (hCD he),
      fun E he F hf => hD.1.2 E (hCD he) F (hCD hf)⟩
  by_cases ht : B ∈ C
  · exact Or.inl ⟨B, hb, hCB, ht⟩
  · right
    by_cases hne : C.Nonempty
    · obtain ⟨A, ha, htop⟩ :=
        subdivision_chain_has_top K C hc hne
      have hAK := ((mem_subdivision K C).mp hc).1 A ha
      have hAB := (hCB.1 A ha).2
      have hABne : A ≠ B := by
        intro he
        exact ht (he ▸ ha)
      have hlt : A.card < B.card := by
        by_contra h
        exact hABne
          (Finset.eq_of_subset_of_card_le hAB (by omega))
      have hCA : FaceChain C A :=
        ⟨fun E he => ⟨(hCB.1 E he).1, htop E he⟩,
          hCB.2⟩
      have hle := chain_rank_card_le C A
        (fun E he => ⟨(hCA.1 E he).2, (hCA.1 E he).1⟩)
        hCA.2
      exact ⟨A, hAK.1, hCA, by omega, by omega⟩
    · have he : C = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hne
      have hempty : (∅ : Finset V) ∈ K :=
        hK B hb.1 ∅ (by simp)
      refine ⟨∅, hempty, ?_, ?_, ?_⟩
      · simp [FaceChain, he]
      · simp [he]
      · simpa [he] using hn

theorem subdivision_ridge_incidence_one_or_two
    (K : Finset (Finset V))
    (hK : IsFaceComplex K)
    (N : ℕ) (hp : IsPure K N)
    (hinc : ∀ A ∈ K, A.card + 1 = N →
      (incidentFacets K A).card = 1 ∨
      (incidentFacets K A).card = 2)
    (C : Finset (Finset V))
    (hc : C ∈ subdivision K)
    (hn : C.card + 1 = N) :
    (incidentFacets (subdivision K) C).card = 1 ∨
    (incidentFacets (subdivision K) C).card = 2 := by
  rcases subdivision_ridge_classification K hK N hp C hc hn
    with ⟨B, hb, hCB, ht⟩ | ⟨A, ha, hCA, heq, hr⟩
  · exact Or.inr
      (ridge_interior_exactly_two K hK N hp C B hb hCB ht hn)
  · rw [ridge_inherited_incidence K hK N hp C A hCA heq hr]
    exact hinc A ha hr

theorem subdivision_boundary_ridge_iff
    (K : Finset (Finset V))
    (hK : IsFaceComplex K)
    (N : ℕ) (hp : IsPure K N)
    (C : Finset (Finset V))
    (hc : C ∈ subdivision K)
    (hn : C.card + 1 = N) :
    (incidentFacets (subdivision K) C).card = 1 ↔
      ∃ A ∈ K, FaceChain C A ∧
        C.card = A.card ∧ A.card + 1 = N ∧
        (incidentFacets K A).card = 1 := by
  constructor
  · intro hi
    rcases subdivision_ridge_classification K hK N hp C hc hn
      with ⟨B, hb, hCB, ht⟩ | ⟨A, ha, hCA, heq, hr⟩
    · have htwo :=
        ridge_interior_exactly_two K hK N hp C B hb hCB ht hn
      omega
    · refine ⟨A, ha, hCA, heq, hr, ?_⟩
      rw [← ridge_inherited_incidence K hK N hp C A hCA heq hr]
      exact hi
  · rintro ⟨A, ha, hCA, heq, hr, hi⟩
    rw [ridge_inherited_incidence K hK N hp C A hCA heq hr]
    exact hi

end WP14.Sperner

namespace WP14.Sperner

open Finset

variable {V : Type*} [DecidableEq V]

noncomputable def boundaryRidges
    (K : Finset (Finset V)) (N : ℕ) :
    Finset (Finset V) := by
  classical
  exact K.filter fun A =>
    A.card + 1 = N ∧
    (incidentFacets K A).card = 1

noncomputable def boundaryComplex
    (K : Finset (Finset V)) (N : ℕ) :
    Finset (Finset V) := by
  classical
  exact insert ∅
    ((boundaryRidges K N).biUnion
      fun A => A.powerset)

theorem mem_boundaryRidges
    (K : Finset (Finset V)) (N : ℕ)
    (A : Finset V) :
    A ∈ boundaryRidges K N ↔
      A ∈ K ∧ A.card + 1 = N ∧
      (incidentFacets K A).card = 1 := by
  classical
  unfold boundaryRidges
  exact Finset.mem_filter

theorem mem_boundaryComplex
    (K : Finset (Finset V)) (N : ℕ)
    (D : Finset V) :
    D ∈ boundaryComplex K N ↔
      D = ∅ ∨
      ∃ A ∈ K, A.card + 1 = N ∧
        (incidentFacets K A).card = 1 ∧
        D ⊆ A := by
  classical
  unfold boundaryComplex
  rw [Finset.mem_insert]
  constructor
  · rintro (he | h)
    · exact Or.inl he
    · obtain ⟨A, ha, hd⟩ :=
        Finset.mem_biUnion.mp h
      obtain ⟨hk, hr, hi⟩ :=
        (mem_boundaryRidges K N A).mp ha
      exact Or.inr
        ⟨A, hk, hr, hi,
          Finset.mem_powerset.mp hd⟩
  · rintro (he | ⟨A, hk, hr, hi, hd⟩)
    · exact Or.inl he
    · exact Or.inr
        (Finset.mem_biUnion.mpr
          ⟨A,
            (mem_boundaryRidges K N A).mpr
              ⟨hk, hr, hi⟩,
            Finset.mem_powerset.mpr hd⟩)

theorem boundaryComplex_isFaceComplex
    (K : Finset (Finset V)) (N : ℕ) :
    IsFaceComplex (boundaryComplex K N) := by
  intro D hd E he
  apply (mem_boundaryComplex K N E).mpr
  rcases (mem_boundaryComplex K N D).mp hd
    with h | ⟨A, ha, hr, hi, hs⟩
  · left
    subst D
    exact Finset.eq_of_subset_of_card_le
      he (by simp)
  · exact Or.inr
      ⟨A, ha, hr, hi, he.trans hs⟩

theorem boundaryComplex_zero
    (K : Finset (Finset V)) :
    boundaryComplex K 0 = {∅} := by
  classical
  ext D
  rw [mem_boundaryComplex, Finset.mem_singleton]
  constructor
  · rintro (he | ⟨A, ha, hr, hi, hs⟩)
    · exact he
    · omega
  · exact Or.inl

theorem boundaryComplex_one
    (K : Finset (Finset V)) :
    boundaryComplex K 1 = {∅} := by
  classical
  ext D
  rw [mem_boundaryComplex, Finset.mem_singleton]
  constructor
  · rintro (he | ⟨A, ha, hr, hi, hs⟩)
    · exact he
    · have hc := Finset.card_le_card hs
      have hz : D.card = 0 := by omega
      exact Finset.card_eq_zero.mp hz
  · exact Or.inl

theorem faceChain_extend_to_full
    (C : Finset (Finset V))
    (A : Finset V)
    (h : FaceChain C A) :
    ∃ R : Finset (Finset V),
      FaceChain R A ∧
      C ⊆ R ∧ R.card = A.card := by
  classical
  have hK : IsFaceComplex A.powerset := by
    intro B hb D hd
    exact Finset.mem_powerset.mpr
      (hd.trans (Finset.mem_powerset.mp hb))
  have ha : A ∈ A.powerset :=
    Finset.mem_powerset.mpr (fun _ hx => hx)
  have hc : C ∈ subdivision A.powerset :=
    faceChain_mem_subdivision A.powerset hK ha h
  obtain ⟨R, hr, hCR⟩ :=
    face_exists_facet (subdivision A.powerset) C hc
  obtain ⟨B, hb, hm⟩ :=
    (subdivision_facet_iff A.powerset hK
      ⟨A, ha⟩ R).mp hr
  have he : A = B :=
    hb.2 A ha (Finset.mem_powerset.mp hb.1)
  subst B
  exact ⟨R, hm.1, hCR,
    maximal_chain_is_full R A hm⟩

theorem subdivision_boundaryComplex
    (K : Finset (Finset V))
    (hK : IsFaceComplex K)
    (N : ℕ) (hp : IsPure K N) :
    boundaryComplex (subdivision K) N =
      subdivision (boundaryComplex K N) := by
  classical
  ext C
  constructor
  · intro hc
    rcases (mem_boundaryComplex
      (subdivision K) N C).mp hc
      with he | ⟨R, hr, hn, hi, hCR⟩
    · subst C
      exact subdivision_empty_mem _
    · obtain ⟨A, ha, hRA, _, hN, hI⟩ :=
        (subdivision_boundary_ridge_iff
          K hK N hp R hr hn).mp hi
      apply (mem_subdivision
        (boundaryComplex K N) C).mpr
      refine ⟨?_, ?_⟩
      · intro D hd
        have hD := hRA.1 D (hCR hd)
        exact ⟨
          (mem_boundaryComplex K N D).mpr
            (Or.inr ⟨A, ha, hN, hI, hD.2⟩),
          hD.1⟩
      · intro D hd E he
        exact hRA.2 D (hCR hd) E (hCR he)
  · intro hc
    apply (mem_boundaryComplex
      (subdivision K) N C).mpr
    by_cases hne : C.Nonempty
    · right
      obtain ⟨D, hd, ht⟩ :=
        subdivision_chain_has_top
          (boundaryComplex K N) C hc hne
      have hD :=
        ((mem_subdivision
          (boundaryComplex K N) C).mp hc).1 D hd
      rcases (mem_boundaryComplex K N D).mp hD.1
        with he | ⟨A, ha, hN, hI, hDA⟩
      · subst D
        simpa using hD.2
      · have hCA : FaceChain C A :=
          ⟨fun E he =>
            ⟨((mem_subdivision
              (boundaryComplex K N) C).mp hc).1 E he |>.2,
              (ht E he).trans hDA⟩,
            ((mem_subdivision
              (boundaryComplex K N) C).mp hc).2⟩
        obtain ⟨R, hRA, hCR, hcard⟩ :=
          faceChain_extend_to_full C A hCA
        have hr : R ∈ subdivision K :=
          faceChain_mem_subdivision K hK ha hRA
        have hn : R.card + 1 = N := by omega
        have hi :=
          (subdivision_boundary_ridge_iff
            K hK N hp R hr hn).mpr
              ⟨A, ha, hRA, hcard, hN, hI⟩
        exact ⟨R, hr, hn, hi, hCR⟩
    · exact Or.inl
        (Finset.not_nonempty_iff_eq_empty.mp hne)

end WP14.Sperner

namespace WP14.Sperner

universe u

def IterVertex (V : Type u) : ℕ → Type u
  | 0 => V
  | n + 1 => Finset (IterVertex V n)

instance iterVertexDecidableEq
    (V : Type u) [DecidableEq V] (n : ℕ) :
    DecidableEq (IterVertex V n) := by
  induction n with
  | zero =>
      change DecidableEq V
      infer_instance
  | succ n ih =>
      change DecidableEq (Finset (IterVertex V n))
      letI := ih
      infer_instance

variable {V : Type u} [DecidableEq V]

noncomputable def iterSubdivision
    (K : Finset (Finset V)) :
    (n : ℕ) → Finset (Finset (IterVertex V n))
  | 0 => K
  | n + 1 => subdivision (iterSubdivision K n)

theorem iterSubdivision_zero (K : Finset (Finset V)) :
    iterSubdivision K 0 = K := by
  rfl

theorem iterSubdivision_succ (K : Finset (Finset V)) (n : ℕ) :
    iterSubdivision K (n + 1) = subdivision (iterSubdivision K n) := by
  rfl

end WP14.Sperner

namespace WP14.Sperner

universe u
variable {V : Type u} [DecidableEq V]

theorem iterSubdivision_isFaceComplex
    (K : Finset (Finset V))
    (hK : IsFaceComplex K) (n : ℕ) :
    IsFaceComplex (iterSubdivision K n) := by
  cases n with
  | zero =>
      rw [iterSubdivision_zero]
      exact hK
  | succ n =>
      rw [iterSubdivision_succ]
      exact subdivision_isFaceComplex (iterSubdivision K n)

theorem iterSubdivision_preserves_purity
    (K : Finset (Finset V))
    (hK : IsFaceComplex K)
    (N : ℕ) (hp : IsPure K N) (n : ℕ) :
    IsPure (iterSubdivision K n) N := by
  induction n with
  | zero =>
      rw [iterSubdivision_zero]
      exact hp
  | succ n ih =>
      rw [iterSubdivision_succ]
      exact subdivision_preserves_purity (iterSubdivision K n)
        (iterSubdivision_isFaceComplex K hK n) N ih

theorem iterSubdivision_ridge_incidence_one_or_two
    (K : Finset (Finset V))
    (hK : IsFaceComplex K)
    (N : ℕ) (hp : IsPure K N)
    (hinc : ∀ A ∈ K, A.card + 1 = N →
      (incidentFacets K A).card = 1 ∨
      (incidentFacets K A).card = 2)
    (n : ℕ) :
    ∀ C : Finset (IterVertex V n), C ∈ iterSubdivision K n →
      C.card + 1 = N →
      (incidentFacets (iterSubdivision K n) C).card = 1 ∨
      (incidentFacets (iterSubdivision K n) C).card = 2 := by
  induction n with
  | zero =>
      rw [iterSubdivision_zero]
      exact hinc
  | succ n ih =>
      rw [iterSubdivision_succ]
      intro C hc hn
      exact subdivision_ridge_incidence_one_or_two
        (iterSubdivision K n)
        (iterSubdivision_isFaceComplex K hK n) N
        (iterSubdivision_preserves_purity K hK N hp n)
        ih C hc hn

end WP14.Sperner

namespace WP14.Sperner

universe u
variable {V : Type u} [DecidableEq V]

theorem iterSubdivision_boundaryComplex
    (K : Finset (Finset V))
    (hK : IsFaceComplex K)
    (N : ℕ) (hp : IsPure K N)
    (n : ℕ) :
    boundaryComplex (iterSubdivision K n) N =
      iterSubdivision (boundaryComplex K N) n := by
  induction n with
  | zero =>
      simp only [iterSubdivision_zero]
  | succ n ih =>
      simp only [iterSubdivision_succ]
      rw [subdivision_boundaryComplex
        (iterSubdivision K n)
        (iterSubdivision_isFaceComplex K hK n)
        N
        (iterSubdivision_preserves_purity K hK N hp n)]
      rw [ih]

end WP14.Sperner

namespace WP14.Sperner

universe u
variable {V : Type u} [DecidableEq V]

def iterCarrier (V : Type u) [DecidableEq V] :
    (n : ℕ) → IterVertex V n → Finset V
  | 0, v => {v}
  | n + 1, A => A.biUnion (iterCarrier V n)

def faceCarrier (n : ℕ) (F : Finset (IterVertex V n)) : Finset V :=
  F.biUnion (iterCarrier V n)

theorem iterCarrier_zero (v : V) :
    iterCarrier V 0 v = {v} := by
  rfl

theorem iterCarrier_succ (n : ℕ) (A : Finset (IterVertex V n)) :
    iterCarrier V (n + 1) A = A.biUnion (iterCarrier V n) := by
  rfl

theorem faceCarrier_zero (F : Finset V) :
    faceCarrier 0 F = F := by
  ext v
  change v ∈ F.biUnion (iterCarrier V 0) ↔ v ∈ F
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨w, hw, hv⟩
    rw [iterCarrier_zero] at hv
    have he : v = w := Finset.mem_singleton.mp hv
    exact he.symm ▸ hw
  · intro hv
    exact ⟨v, hv, by rw [iterCarrier_zero]; simp⟩

theorem faceCarrier_succ (n : ℕ)
    (C : Finset (IterVertex V (n + 1))) :
    faceCarrier (n + 1) C = C.biUnion (faceCarrier n) := by
  rfl

theorem faceCarrier_mono (n : ℕ)
    {F G : Finset (IterVertex V n)} (h : F ⊆ G) :
    faceCarrier n F ⊆ faceCarrier n G := by
  intro v hv
  unfold faceCarrier at hv ⊢
  obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.mp hv
  exact Finset.mem_biUnion.mpr ⟨w, h hw, hvw⟩

theorem iterCarrier_subset_faceCarrier (n : ℕ)
    {F : Finset (IterVertex V n)} {w : IterVertex V n}
    (hw : w ∈ F) :
    iterCarrier V n w ⊆ faceCarrier n F := by
  intro v hv
  unfold faceCarrier
  exact Finset.mem_biUnion.mpr ⟨w, hw, hv⟩

end WP14.Sperner

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

theorem tp09_fixedpoint_row_cancellation {J : Type*} [MeasurableSpace J]
    (μ : Measure (J × ℝ)) (ha : RowAE μ)
    (P : NormalizedInputs J) (K : Kernels J)
    (T : region μ → region μ)
    (hT : ∀ f : region μ, (fun z => (T f).val z) =ᵐ[μ]
      responseFunction μ (normalizedInputs μ ha P) K f)
    (f : region μ) (hf : T f = f) (j : J) :
    ∀ᵐ u ∂μh, P.p0 j u -
      ((band (normalizedInputs μ ha P)).p f j).p u +
      P.W j u * responseFunction μ (normalizedInputs μ ha P) K f (j,u) = 0 := by
  have hresp := hT f
  rw [hf] at hresp
  have he := (representative_ae μ f).symm.trans hresp
  have hr := (ha (fun z => representative μ f z =
    responseFunction μ (normalizedInputs μ ha P) K f z)).1 he j
  filter_upwards [hr] with u hu
  rw [normalized_formula, hu]
  ring

theorem tp09_physical_fixedpoint_cancellation {J : Type*}
    [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
    (P : NormalizedInputs J) (a : J → ℝ) (β : ℝ)
    (hw : Measurable (weight P.W (fun k v => a k + v^2) β))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => a k + v^2) β (j,u) ∂μh) < ⊤)
    (K : Kernels J)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hfixed : let μ := weighted P.W (fun k v => a k + v^2) β
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) →
        ∃ f, T f = f) :
    let μ := weighted P.W (fun k v => a k + v^2) β
    let ha := weighted_rows P.W (fun k v => a k + v^2) β hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    ∃ f : region μ, ∀ j, ∀ᵐ u ∂μh, P.p0 j u -
      ((band (normalizedInputs μ ha P)).p f j).p u +
      P.W j u * responseFunction μ (normalizedInputs μ ha P) K f (j,u) = 0 := by
  obtain ⟨_, _, _, _, T, hc, hk, hT⟩ :=
    tp08_physical_weighted_certificate P a β hw hs K hb
  obtain ⟨f, hf⟩ := hfixed T hc hk
  exact ⟨f, fun j => tp09_fixedpoint_row_cancellation _ _ P K T hT f hf j⟩

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

-- Global local finiteness of the actual integer-spin discretization.
-- Row finiteness alone does not establish this conclusion.
theorem tp09_integer_spin_bounded_atoms {X : Type*}
    (A : DensityBand ℤ X) (f : X) (R : ℝ) :
    {z : ℤ × ℕ | rowEnergy (A.p f z.1) (A.local_rec f z.1)
      (z.1 : ℝ) z.2 ≤ R}.Finite := by
  classical
  let N : ℤ := ⌈R⌉
  let S : Finset ℤ := Finset.Icc (-N) N
  let B : ℤ → Finset ℕ := fun j =>
    (row_energy_bounded_indices_finite (A.p f j) (A.local_rec f j)
      (j : ℝ) R).toFinset
  let F : Finset (ℤ × ℕ) := S.biUnion (fun j => (B j).image (Prod.mk j))
  apply F.finite_toSet.subset
  intro z hz
  change rowEnergy (A.p f z.1) (A.local_rec f z.1) (z.1 : ℝ) z.2 ≤ R at hz
  have hj : |(z.1 : ℝ)| ≤ R := by
    unfold rowEnergy at hz
    linarith [sq_nonneg (barycenter (A.p f z.1) (A.local_rec f z.1) z.2)]
  have hN : R ≤ (N : ℝ) := Int.le_ceil R
  have hbounds := abs_le.mp (hj.trans hN)
  have hjS : z.1 ∈ S := by
    apply Finset.mem_Icc.mpr
    constructor
    · exact_mod_cast hbounds.1
    · exact_mod_cast hbounds.2
  have hnB : z.2 ∈ B z.1 := by
    exact (Set.Finite.mem_toFinset
      (row_energy_bounded_indices_finite (A.p f z.1) (A.local_rec f z.1)
        (z.1 : ℝ) R)).mpr hz
  change z ∈ F
  exact Finset.mem_biUnion.mpr ⟨z.1, hjS, Finset.mem_image.mpr ⟨z.2, hnB, Prod.eta z⟩⟩

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

-- At the fixed point the residual continuum contributes the zero measure.
theorem tp09_fixedpoint_residual_measure_zero {J : Type*} [MeasurableSpace J]
    (μ : Measure (J × ℝ)) (ha : RowAE μ)
    (P : NormalizedInputs J) (K : Kernels J)
    (T : region μ → region μ)
    (hT : ∀ f : region μ, (fun z => (T f).val z) =ᵐ[μ]
      responseFunction μ (normalizedInputs μ ha P) K f)
    (f : region μ) (hf : T f = f) (j : J) :
    μh.withDensity (fun u => ENNReal.ofReal (|P.p0 j u -
      ((band (normalizedInputs μ ha P)).p f j).p u +
      P.W j u * responseFunction μ (normalizedInputs μ ha P) K f (j,u)|)) = 0 := by
  have he := tp09_fixedpoint_row_cancellation μ ha P K T hT f hf j
  have hz : (fun u => ENNReal.ofReal (|P.p0 j u -
      ((band (normalizedInputs μ ha P)).p f j).p u +
      P.W j u * responseFunction μ (normalizedInputs μ ha P) K f (j,u)|)) =ᵐ[μh]
      (fun _ => (0 : ℝ≥0∞)) := by
    filter_upwards [he] with u hu
    simp [hu]
  rw [withDensity_congr_ae hz]
  simp

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint
open Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert
open MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

theorem tp09_fixedpoint_residual_pairing_zero
    {J : Type*} [MeasurableSpace J]
    (μ : Measure (J × ℝ))
    (ha : RowAE μ)
    (P : NormalizedInputs J)
    (K : Kernels J)
    (T : region μ → region μ)
    (hT : ∀ f : region μ,
      (fun z => (T f).val z) =ᵐ[μ]
        responseFunction μ
          (normalizedInputs μ ha P) K f)
    (f : region μ)
    (hf : T f = f)
    (j : J)
    (g : ℝ → ℝ) :
    (∫ u, g u *
      (P.p0 j u -
        ((band (normalizedInputs μ ha P)).p f j).p u +
        P.W j u *
          responseFunction μ
            (normalizedInputs μ ha P) K f (j,u))
      ∂μh) = 0 := by
  have hr :=
    tp09_fixedpoint_row_cancellation
      μ ha P K T hT f hf j
  calc
    _ = ∫ u, (0 : ℝ) ∂μh := by
      apply integral_congr_ae
      filter_upwards [hr] with u hu
      rw [hu, mul_zero]
    _ = 0 := by simp

end
end WP14.Terminal


namespace Wariorge.ContinuityThermalOutput
open MeasureTheory Set Filter Wariorge.UniformGlobalResponse Wariorge.Quantile Wariorge.QuantilePopulation
open scoped BigOperators Topology
variable {ι α : Type*} (A : DensityBand ι α)
theorem tp10_thermal_assembly {ο : Type*} (v : α) (Jin : ι → ℝ)
    (f d dd : ο → ℝ → ι → ℝ → ℝ) (W : ο → ℝ → ℝ)
    (J : ο → ℝ) (β C : ℝ) (hC : 0 ≤ C)
    (hbudget : (C/8)*(∑' i, budget A i) ≤ 1)
    (hW : ∀ j, IntegrableOn (fun y => W j y*Real.exp (-β*(|J j|+y^2))) (Ici 0) volume)
    (hW0 : ∀ j, ∀ᵐ y ∂((volume : Measure ℝ).restrict (Ici 0)), 0 ≤ W j y)
    (hthermal : Summable (fun j => ∫ y in Ici (0 : ℝ), W j y*Real.exp (-β*(|J j|+y^2)) ∂volume))
    (hm : ∀ j (z : ι × ℕ), AEStronglyMeasurable
      (fun y => response A v z.1 z.2 (f j y z.1)) ((volume : Measure ℝ).restrict (Ici 0)))
    (hreg : ∀ j, ∀ᵐ y ∂((volume : Measure ℝ).restrict (Ici 0)),
      (∀ i, Measurable (f j y i)) ∧ (∀ i x, HasDerivAt (f j y i) (d j y i x) x) ∧
      (∀ i x, HasDerivAt (d j y i) (dd j y i x) x) ∧ (∀ i x, |dd j y i x| ≤ C))
    (hβ : 0 ≤ β)
    (hq : ∀ i, IntegrableOn (fun x => A.q i x * Real.exp (-β*(|Jin i|+x^2))) (Ici 0) volume)
    (hs : Summable (thermalEnvelope A Jin β))
    (hqhalf : ∀ i, IntegrableOn (fun x => A.q i x * Real.exp (-(β/2)*(|Jin i|+x^2))) (Ici 0) volume)
    (hshalf : Summable (thermalEnvelope A Jin (β/2))) :
    Summable (fun z : ι × ℕ => atomWeight A v Jin β z.1 z.2 + removedWeight A v Jin β z.1 z.2) ∧
    Summable (fun z : ο × (ι × ℕ) => ∫ y in Ici (0 : ℝ),
      (W z.1 y*Real.exp (-β*(|J z.1|+y^2)))*
        |response A v z.2.1 z.2.2 (f z.1 y z.2.1)| ∂volume) ∧
      (∑' z : ο × (ι × ℕ), ∫ y in Ici (0 : ℝ),
        (W z.1 y*Real.exp (-β*(|J z.1|+y^2)))*
          |response A v z.2.1 z.2.2 (f z.1 y z.2.1)| ∂volume) ≤
      ∑' j, ∫ y in Ici (0 : ℝ), W j y*Real.exp (-β*(|J j|+y^2)) ∂volume := by
  refine ⟨?_, output_thermal_global A v f d dd W J β C hC hbudget hW hW0 hthermal hm hreg⟩
  exact (atoms_global_thermal A v Jin β hβ hqhalf hshalf).1.add (removed_global_thermal A v Jin β hq hs).1
end Wariorge.ContinuityThermalOutput

namespace Wariorge.ContinuityThermalOutput
open MeasureTheory Set Filter
open scoped BigOperators Topology
theorem tp10_weighted_response_interchange {X I : Type*} [MeasurableSpace X] [Countable I]
    (μ : Measure X)
    (r : I → X → ℝ) (w k : X → ℝ) (e : X → ℝ)
    (hw : Measurable w) (hk : Measurable k)
    (he : Integrable e μ) (he0 : ∀ᵐ x ∂μ, 0 ≤ e x)
    (hdom : ∀ᵐ x ∂μ, |w x*k x| ≤ e x)
    (hr : ∀ i, AEStronglyMeasurable (r i) μ)
    (h : ∀ᵐ x ∂μ, Summable (fun i => |r i x|) ∧ (∑' i, |r i x|) ≤ 1) :
    (∑' i, ∫ x, w x*k x*r i x ∂μ) =
      ∫ x, w x*k x*(∑' i, r i x) ∂μ := by
  obtain ⟨hi,hs,_⟩ := integrated_absolute_budget μ r e 1 zero_le_one he he0 hr h
  let F : I → X → ℝ := fun i x => w x*k x*r i x
  have hb (i : I) : ∀ᵐ x ∂μ, ‖F i x‖ ≤ e x*|r i x| := by
    filter_upwards [hdom] with x hx
    change ‖w x*k x*r i x‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hF (i : I) : Integrable (F i) μ :=
    (hi i).mono' ((hw.mul hk).aestronglyMeasurable.mul (hr i)) (hb i)
  have hn : Summable (fun i => ∫ x, ‖F i x‖ ∂μ) := by
    apply Summable.of_nonneg_of_le (fun i => integral_nonneg (fun _ => norm_nonneg _)) _ hs
    intro i
    exact integral_mono_ae (hF i).norm (hi i) (hb i)
  rw [integral_tsum_of_summable_integral_norm hF hn]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  change (∑' i, w x*k x*r i x) = _
  exact tsum_mul_left

end Wariorge.ContinuityThermalOutput


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

theorem tp10_compensation_interchange
    {J : Type*} [Countable J] {X : Type*}
    (D : Inputs J X) (K : Kernels J) (f : X) (j : J)
    (w k e : ℝ → ℝ) (hw : Measurable w) (hk : Measurable k)
    (he : Integrable e μh) (he0 : ∀ᵐ u ∂μh, 0 ≤ e u)
    (hdom : ∀ᵐ u ∂μh, |w u * k u| ≤ e u)
    (hb : (K.C / 8) * (∑' i, budget (band D) i) ≤ 1) :
    (∑' z : J × ℕ, ∫ u, w u * k u *
      term (band D) (positiveWrapper K) f j u z ∂μh) =
    ∫ u, w u * k u * Phi (band D) (positiveWrapper K) f j u ∂μh := by
  unfold Phi
  apply Wariorge.ContinuityThermalOutput.tp10_weighted_response_interchange
    μh _ w k e hw hk he he0 hdom
  · intro z
    exact (term_measurable (band D) (positiveWrapper K) f j z).aestronglyMeasurable
  · filter_upwards [exact_budget D K j] with u hu
    exact ⟨(hu f).1, (hu f).2.trans hb⟩

theorem tp10_signed_compensation_test
    {J : Type*} [MeasurableSpace J] [Countable J]
    (μ : Measure (J × ℝ)) (ha : RowAE μ)
    (P : NormalizedInputs J) (K : Kernels J)
    (T : region μ → region μ)
    (hT : ∀ f : region μ, (fun z => (T f).val z) =ᵐ[μ]
      responseFunction μ (normalizedInputs μ ha P) K f)
    (f : region μ) (hf : T f = f) (j : J)
    (k e : ℝ → ℝ) (hk : Measurable k)
    (he : Integrable e μh) (he0 : ∀ᵐ u ∂μh, 0 ≤ e u)
    (hdom : ∀ᵐ u ∂μh, |P.W j u * k u| ≤ e u)
    (hb : (K.C / 8) * (∑' i, budget (band (normalizedInputs μ ha P)) i) ≤ 1) :
    (∑' z : J × ℕ, ∫ u, P.W j u * k u *
      term (band (normalizedInputs μ ha P)) (positiveWrapper K) f j u z ∂μh) =
    ∫ u, k u * (((band (normalizedInputs μ ha P)).p f j).p u - P.p0 j u) ∂μh := by
  rw [tp10_compensation_interchange (normalizedInputs μ ha P) K f j
    (P.W j) k e (P.Wmeas j) hk he he0 hdom hb]
  have hr := tp09_fixedpoint_row_cancellation μ ha P K T hT f hf j
  apply integral_congr_ae
  filter_upwards [hr] with u hu
  change P.W j u * k u * responseFunction μ (normalizedInputs μ ha P) K f (j,u) =
    k u * (((band (normalizedInputs μ ha P)).p f j).p u - P.p0 j u)
  linear_combination k u * hu
end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open MacM.ST.M03
theorem tp10_removed_test_sum
    (P : HalfLineDensity)
    (hrec : ∀ R : ℝ, 0 ≤ R → IntegrableOn (fun x => (P.p x)⁻¹) (Icc 0 R) volume)
    (k : ℝ → ℝ)
    (hi : Integrable (fun x => P.p x * k x) Wariorge.WeakStarFixedPoint.μh) :
    (∑' n : ℕ, ∫ x, k x ∂(quantileCell P hrec n).measure) =
      ∫ x, P.p x * k x ∂Wariorge.WeakStarFixedPoint.μh := by
  have hs : Ioi (boundary P 0) ⊆ Ici (0 : ℝ) := by
    rw [boundary_zero]
    exact fun x hx => (show (0 : ℝ) < x from hx).le
  have hi' : IntegrableOn (fun x => P.p x * k x) (Ici 0) volume := by
    simpa only [Wariorge.WeakStarFixedPoint.μh, IntegrableOn] using hi
  have ht := cell_integral_exact P (fun x => P.p x * k x) 0 (hi'.mono_set hs)
  rw [boundary_zero] at ht
  simp only [Nat.zero_add] at ht
  rw [show (∫ x, P.p x * k x ∂Wariorge.WeakStarFixedPoint.μh) =
      ∫ x in Ioi (0 : ℝ), P.p x * k x ∂volume by
        unfold Wariorge.WeakStarFixedPoint.μh
        exact integral_Ici_eq_integral_Ioi]
  rw [← ht]
  apply tsum_congr
  intro n
  rw [density_integral]
  rfl
end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open Wariorge.Quantile Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03
theorem tp10_row_spectral_expansion
    {J : Type*} [MeasurableSpace J] [Countable J]
    (μ : Measure (J × ℝ)) (ha : RowAE μ)
    (P : NormalizedInputs J) (K : Kernels J)
    (T : region μ → region μ)
    (hT : ∀ f : region μ, (fun z => (T f).val z) =ᵐ[μ]
      responseFunction μ (normalizedInputs μ ha P) K f)
    (f : region μ) (hf : T f = f) (j : J)
    (seed : Measure ℝ) (k e : ℝ → ℝ)
    (hk : Measurable k)
    (he : Integrable e μh) (he0 : ∀ᵐ u ∂μh, 0 ≤ e u)
    (hdom : ∀ᵐ u ∂μh, |P.W j u * k u| ≤ e u)
    (hb : (K.C / 8) * (∑' i, budget (band (normalizedInputs μ ha P)) i) ≤ 1)
    (hp : Integrable (fun u => ((band (normalizedInputs μ ha P)).p f j).p u * k u) μh)
    (hp0 : Integrable (fun u => P.p0 j u * k u) μh) :
    let A := band (normalizedInputs μ ha P)
    let F := ∫ u, k u ∂seed
    let S := ∑' n : ℕ, k (Wariorge.QuantilePopulation.barycenter (A.p f j) (A.local_rec f j) n)
    F + S =
      F + (∫ u, P.p0 j u * k u ∂μh) + S -
      (∑' n : ℕ, ∫ u, k u ∂(quantileCell (A.p f j) (A.local_rec f j) n).measure) +
      (∑' z : J × ℕ, ∫ u, P.W j u * k u *
        term A (positiveWrapper K) f j u z ∂μh) := by
  dsimp only
  rw [tp10_removed_test_sum
    ((band (normalizedInputs μ ha P)).p f j)
    ((band (normalizedInputs μ ha P)).local_rec f j) k hp]
  rw [tp10_signed_compensation_test μ ha P K T hT f hf j k e hk he he0 hdom hb]
  have hsub :
      (∫ u, k u * (((band (normalizedInputs μ ha P)).p f j).p u -
        P.p0 j u) ∂μh) =
      (∫ u, ((band (normalizedInputs μ ha P)).p f j).p u * k u ∂μh) -
      (∫ u, P.p0 j u * k u ∂μh) := by
    calc
      _ = ∫ u, (((band (normalizedInputs μ ha P)).p f j).p u * k u -
        P.p0 j u * k u) ∂μh := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun u => by ring)
      _ = _ := integral_sub hp hp0
  rw [hsub]
  ring
end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open scoped BigOperators Topology

def tp10_balanced_contribution {J : Type*}
    (a d : J × ℕ → ℝ) (C : J × (J × ℕ) → ℝ)
    (z : J × ℕ) : ℝ :=
  a z - d z + (tsum (fun j : J => C (j,z)))

theorem tp10_global_spectral_expansion
    {J : Type*} [Countable J]
    (F B : J → ℝ)
    (a d : J × ℕ → ℝ)
    (C : J × (J × ℕ) → ℝ)
    (href : Summable (fun j => F j + B j))
    (ha : Summable (fun z => |a z|))
    (hd : Summable (fun z => |d z|))
    (hC : Summable (fun z => |C z|))
    (hrow : ∀ j : J,
      F j + (tsum (fun n : ℕ => a (j,n))) =
        (F j + B j) + (tsum (fun n : ℕ => a (j,n))) -
        (tsum (fun n : ℕ => d (j,n))) + (tsum (fun z : J × ℕ => C (j,z)))) :
    (tsum (fun j : J => F j + tsum (fun n : ℕ => a (j,n)))) =
      (tsum (fun j : J => F j + B j)) +
      (tsum (tp10_balanced_contribution a d C)) := by
  have ha' : Summable a :=
    Summable.of_norm_bounded _ ha (fun i => by rw [Real.norm_eq_abs])
  have hd' : Summable d :=
    Summable.of_norm_bounded _ hd (fun i => by rw [Real.norm_eq_abs])
  have hC' : Summable C :=
    Summable.of_norm_bounded _ hC (fun i => by rw [Real.norm_eq_abs])
  have hCt : Summable (fun z : J × ℕ => tsum (fun j : J => C (j,z))) :=
    hC'.prod_symm.prod
  have hbalanced :
      (tsum (tp10_balanced_contribution a d C)) =
      (tsum (fun j : J => tsum (fun n : ℕ => a (j,n)))) -
      (tsum (fun j : J => tsum (fun n : ℕ => d (j,n)))) +
      (tsum (fun j : J => tsum (fun z : J × ℕ => C (j,z)))) := by
    unfold tp10_balanced_contribution
    rw [(ha'.sub hd').tsum_add hCt, ha'.tsum_sub hd',
      ha'.tsum_prod, hd'.tsum_prod]
    exact congrArg
      (fun x => (tsum (fun j : J => tsum (fun n : ℕ => a (j,n)))) -
        (tsum (fun j : J => tsum (fun n : ℕ => d (j,n)))) + x)
      hC'.prod_symm.tsum_comm.symm
  have hsum :
      (tsum (fun j : J => F j + tsum (fun n : ℕ => a (j,n)))) =
      (tsum (fun j : J => F j + B j)) +
      (tsum (fun j : J => tsum (fun n : ℕ => a (j,n)))) -
      (tsum (fun j : J => tsum (fun n : ℕ => d (j,n)))) +
      (tsum (fun j : J => tsum (fun z : J × ℕ => C (j,z)))) := by
    calc
      _ = tsum (fun j : J => (F j + B j) + (tsum (fun n : ℕ => a (j,n))) -
          (tsum (fun n : ℕ => d (j,n))) + (tsum (fun z : J × ℕ => C (j,z)))) :=
        tsum_congr hrow
      _ = _ := by
        rw [((href.add ha'.prod).sub hd'.prod).tsum_add hC'.prod,
          (href.add ha'.prod).tsum_sub hd'.prod, href.tsum_add ha'.prod]
  rw [hbalanced, hsum]
  ring
end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

theorem tp10_global_compensation_domination
    {J : Type*} [Countable J] {X : Type*}
    (D : Inputs J X) (K : Kernels J) (f : X)
    (e : J → ℝ → ℝ)
    (he : ∀ j, Integrable (e j) μh)
    (he0 : ∀ j, ∀ᵐ u ∂μh, 0 ≤ e j u)
    (hs : Summable (fun j => ∫ u, e j u ∂μh))
    (hb : (K.C / 8) * (tsum (fun i => budget (band D) i)) ≤ 1) :
    Summable (fun z : J × (J × ℕ) => ∫ u, e z.1 u *
      |term (band D) (positiveWrapper K) f z.1 u z.2| ∂μh) ∧
    (tsum (fun z : J × (J × ℕ) => ∫ u, e z.1 u *
      |term (band D) (positiveWrapper K) f z.1 u z.2| ∂μh)) ≤
      tsum (fun j => ∫ u, e j u ∂μh) := by
  let a : J → (J × ℕ) → ℝ := fun j z => ∫ u, e j u *
    |term (band D) (positiveWrapper K) f j u z| ∂μh
  let B : J → ℝ := fun j => ∫ u, e j u ∂μh
  have ha (j : J) (z : J × ℕ) : 0 ≤ a j z := by
    apply integral_nonneg_of_ae
    filter_upwards [he0 j] with u hu
    exact mul_nonneg hu (abs_nonneg _)
  have hB (j : J) : 0 ≤ B j := integral_nonneg_of_ae (he0 j)
  have hr (j : J) : Summable (a j) ∧ tsum (a j) ≤ B j := by
    obtain ⟨_, hsum, hbound⟩ :=
      Wariorge.ContinuityThermalOutput.integrated_absolute_budget μh
        (fun (z : J × ℕ) u => term (band D) (positiveWrapper K) f j u z)
        (e j) 1 zero_le_one (he j) (he0 j)
        (fun z => (term_measurable (band D) (positiveWrapper K) f j z).aestronglyMeasurable)
        (by
          filter_upwards [exact_budget D K j] with u hu
          exact ⟨(hu f).1, (hu f).2.trans hb⟩)
    exact ⟨hsum, by simpa only [one_mul] using hbound⟩
  apply Wariorge.InfiniteCellAssembly.pair_summable_and_bound a B ha _ hs hB
  intro j S
  exact ((hr j).1.sum_le_tsum S (fun z _ => ha j z)).trans (hr j).2

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

theorem tp10_signed_global_compensation_summable
    {J : Type*} [Countable J] {X : Type*}
    (D : Inputs J X) (K : Kernels J) (f : X)
    (w k e : J → ℝ → ℝ)
    (hw : ∀ j, Measurable (w j)) (hk : ∀ j, Measurable (k j))
    (he : ∀ j, Integrable (e j) μh)
    (he0 : ∀ j, ∀ᵐ u ∂μh, 0 ≤ e j u)
    (hdom : ∀ j, ∀ᵐ u ∂μh, |w j u * k j u| ≤ e j u)
    (hs : Summable (fun j => ∫ u, e j u ∂μh))
    (hb : (K.C / 8) * (tsum (fun i => budget (band D) i)) ≤ 1) :
    Summable (fun z : J × (J × ℕ) => |∫ u, w z.1 u * k z.1 u *
      term (band D) (positiveWrapper K) f z.1 u z.2 ∂μh|) := by
  have hglobal := (tp10_global_compensation_domination D K f e he he0 hs hb).1
  apply Summable.of_nonneg_of_le (fun z => abs_nonneg _) _ hglobal
  intro z
  let R : ℝ → ℝ := fun u => term (band D) (positiveWrapper K) f z.1 u z.2
  let F : ℝ → ℝ := fun u => w z.1 u * k z.1 u * R u
  obtain ⟨hi, _, _⟩ :=
    Wariorge.ContinuityThermalOutput.integrated_absolute_budget μh
      (fun (a : J × ℕ) u => term (band D) (positiveWrapper K) f z.1 u a)
      (e z.1) 1 zero_le_one (he z.1) (he0 z.1)
      (fun a => (term_measurable (band D) (positiveWrapper K) f z.1 a).aestronglyMeasurable)
      (by
        filter_upwards [exact_budget D K z.1] with u hu
        exact ⟨(hu f).1, (hu f).2.trans hb⟩)
  have hbound : ∀ᵐ u ∂μh, ‖F u‖ ≤ e z.1 u * |R u| := by
    filter_upwards [hdom z.1] with u hu
    change ‖w z.1 u * k z.1 u * R u‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)
  have hF : Integrable F μh :=
    (hi z.2).mono' (((hw z.1).mul (hk z.1)).aestronglyMeasurable.mul
      (term_measurable (band D) (positiveWrapper K) f z.1 z.2).aestronglyMeasurable) hbound
  change |∫ u, F u ∂μh| ≤ ∫ u, e z.1 u * |R u| ∂μh
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm F).trans
    (integral_mono_ae hF.norm (hi z.2) hbound)

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open Wariorge.Quantile Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

theorem tp10_thermal_cell_summability
    {J : Type*} [Countable J] {X : Type*}
    (D : Inputs J X) (f : X) (spin : J → ℝ) (β : ℝ)
    (hβ : 0 ≤ β)
    (hq : ∀ j, IntegrableOn (fun u => (band D).q j u *
      Real.exp (-β*(|spin j|+u^2))) (Ici 0) volume)
    (hs : Summable (thermalEnvelope (band D) spin β))
    (hqhalf : ∀ j, IntegrableOn (fun u => (band D).q j u *
      Real.exp (-(β/2)*(|spin j|+u^2))) (Ici 0) volume)
    (hshalf : Summable (thermalEnvelope (band D) spin (β/2))) :
    Summable (fun z : J × ℕ =>
      |Real.exp (-β*(|spin z.1|+
        (Wariorge.QuantilePopulation.barycenter ((band D).p f z.1)
          ((band D).local_rec f z.1) z.2)^2))|) ∧
    Summable (fun z : J × ℕ =>
      |∫ u, Real.exp (-β*(|spin z.1|+u^2))
        ∂(quantileCell ((band D).p f z.1) ((band D).local_rec f z.1) z.2).measure|) := by
  constructor
  · have h := (atoms_global_thermal (band D) f spin β hβ hqhalf hshalf).1
    simpa only [atomWeight, Wariorge.QuantilePopulation.rowEnergy,
      abs_of_nonneg (Real.exp_pos _).le] using h
  · have h := (removed_global_thermal (band D) f spin β hq hs).1
    have hn (z : J × ℕ) : 0 ≤ removedWeight (band D) f spin β z.1 z.2 := by
      unfold removedWeight
      exact integral_nonneg (fun u => (Real.exp_pos _).le)
    have hh : Summable (fun z : J × ℕ => |removedWeight (band D) f spin β z.1 z.2|) := by
      simpa only [abs_of_nonneg (hn _)] using h
    simpa only [removedWeight] using hh

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open Wariorge.Quantile Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

theorem tp10_thermal_global_spectral_expansion
    {J : Type*} [MeasurableSpace J] [Countable J]
    (μ : Measure (J × ℝ)) (ha : RowAE μ)
    (P : NormalizedInputs J) (K : Kernels J)
    (T : region μ → region μ)
    (hT : ∀ f : region μ, (fun z => (T f).val z) =ᵐ[μ]
      responseFunction μ (normalizedInputs μ ha P) K f)
    (f : region μ) (hf : T f = f)
    (seed : J → Measure ℝ) (spin : J → ℝ) (β : ℝ)
    (hβ : 0 ≤ β)
    (hq : ∀ j, IntegrableOn (fun u => (P.p0 j u + P.W j u) *
      Real.exp (-β*(|spin j|+u^2))) (Ici 0) volume)
    (hs : Summable (thermalEnvelope (band (normalizedInputs μ ha P)) spin β))
    (hqhalf : ∀ j, IntegrableOn (fun u => (P.p0 j u + P.W j u) *
      Real.exp (-(β/2)*(|spin j|+u^2))) (Ici 0) volume)
    (hshalf : Summable (thermalEnvelope (band (normalizedInputs μ ha P)) spin (β/2)))
    (hseed : Summable (fun j => ∫ u, Real.exp (-β*(|spin j|+u^2)) ∂seed j))
    (hb : (K.C / 8) * (tsum (fun i => budget (band (normalizedInputs μ ha P)) i)) ≤ 1) :
    let A := band (normalizedInputs μ ha P)
    let k : J → ℝ → ℝ := fun j u => Real.exp (-β*(|spin j|+u^2))
    let F : J → ℝ := fun j => ∫ u, k j u ∂seed j
    let B : J → ℝ := fun j => ∫ u, P.p0 j u * k j u ∂μh
    let a : J × ℕ → ℝ := fun z => k z.1 (Wariorge.QuantilePopulation.barycenter
      (A.p f z.1) (A.local_rec f z.1) z.2)
    let d : J × ℕ → ℝ := fun z => ∫ u, k z.1 u ∂(quantileCell
      (A.p f z.1) (A.local_rec f z.1) z.2).measure
    let C : J × (J × ℕ) → ℝ := fun z => ∫ u, P.W z.1 u * k z.1 u *
      term A (positiveWrapper K) f z.1 u z.2 ∂μh
    (tsum (fun j => F j + tsum (fun n : ℕ => a (j,n)))) =
      tsum (fun j => F j + B j) + tsum (tp10_balanced_contribution a d C) := by
  dsimp only
  let D := normalizedInputs μ ha P
  let A := band D
  let k : J → ℝ → ℝ := fun j u => Real.exp (-β*(|spin j|+u^2))
  let e : J → ℝ → ℝ := fun j u => (P.p0 j u + P.W j u) * k j u
  have hk (j : J) : Measurable (k j) := by dsimp [k]; fun_prop
  have he (j : J) : Integrable (e j) μh := hq j
  have he0 (j : J) : ∀ᵐ u ∂μh, 0 ≤ e j u := by
    filter_upwards [P.positive j] with u hu
    exact mul_nonneg (by linarith [hu.1,hu.2]) (Real.exp_pos _).le
  have hdom (j : J) : ∀ᵐ u ∂μh, |P.W j u * k j u| ≤ e j u := by
    filter_upwards [P.positive j] with u hu
    rw [abs_of_nonneg (mul_nonneg hu.1.le (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right (by linarith [hu.1,hu.2]) (Real.exp_pos _).le
  have heq (j : J) : (∫ u, e j u ∂μh) = thermalEnvelope A spin β j := by
    unfold thermalEnvelope
    exact integral_Ici_eq_integral_Ioi
  have hes : Summable (fun j => ∫ u, e j u ∂μh) := by
    simpa only [heq] using hs
  have hp0 (j : J) : Integrable (fun u => P.p0 j u * k j u) μh := by
    apply (he j).mono' ((P.p0meas j).mul (hk j)).aestronglyMeasurable
    filter_upwards [P.positive j] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [hu.1,hu.2]) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right (by linarith [hu.1]) (Real.exp_pos _).le
  have hBs : Summable (fun j => ∫ u, P.p0 j u * k j u ∂μh) := by
    apply Summable.of_nonneg_of_le _ _ hes
    · intro j
      apply integral_nonneg_of_ae
      filter_upwards [P.positive j] with u hu
      exact mul_nonneg (by linarith [hu.1,hu.2]) (Real.exp_pos _).le
    · intro j
      apply integral_mono_ae (hp0 j) (he j)
      filter_upwards [P.positive j] with u hu
      exact mul_le_mul_of_nonneg_right (by linarith [hu.1]) (Real.exp_pos _).le
  obtain ⟨hat, hdt⟩ := tp10_thermal_cell_summability D f spin β hβ hq hs hqhalf hshalf
  apply tp10_global_spectral_expansion
    (fun j : J => ∫ u, k j u ∂seed j)
    (fun j : J => ∫ u, P.p0 j u * k j u ∂μh)
    (fun z : J × ℕ => k z.1 (Wariorge.QuantilePopulation.barycenter
      (A.p f z.1) (A.local_rec f z.1) z.2))
    (fun z : J × ℕ => ∫ u, k z.1 u ∂(quantileCell
      (A.p f z.1) (A.local_rec f z.1) z.2).measure)
    (fun z : J × (J × ℕ) => ∫ u, P.W z.1 u * k z.1 u *
      term A (positiveWrapper K) f z.1 u z.2 ∂μh)
  · exact hseed.add hBs
  · exact hat
  · exact hdt
  · exact tp10_signed_global_compensation_summable D K f P.W k e P.Wmeas hk he he0 hdom hes hb
  · intro j
    exact tp10_row_spectral_expansion μ ha P K T hT f hf j (seed j) (k j) (e j)
      (hk j) (he j) (he0 j) (hdom j) hb
      (thermal_density_integrable A f spin β j (hq j)) (hp0 j)

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open Wariorge.Quantile Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

theorem tp10_spinful_atomic_test_summability
    {J : Type*} [Countable J] {X : Type*}
    (D : Inputs J X) (f : X) (spin : J → ℝ) (β : ℝ)
    (hβ : 0 ≤ β)
    (hqhalf : ∀ j, IntegrableOn (fun u => (band D).q j u *
      Real.exp (-(β/2)*(|spin j|+u^2))) (Ici 0) volume)
    (hshalf : Summable (thermalEnvelope (band D) spin (β/2)))
    (k : J → ℝ → ℝ)
    (hk : ∀ j u, 0 ≤ u → |k j u| ≤ Real.exp (-β*(|spin j|+u^2))) :
    Summable (fun z : J × ℕ => |k z.1
      (Wariorge.QuantilePopulation.barycenter ((band D).p f z.1)
        ((band D).local_rec f z.1) z.2)|) := by
  have h := (atoms_global_thermal (band D) f spin β hβ hqhalf hshalf).1
  apply Summable.of_nonneg_of_le (fun z => abs_nonneg _) _ h
  intro z
  unfold atomWeight Wariorge.QuantilePopulation.rowEnergy
  exact hk z.1 _ (Wariorge.QuantilePopulation.barycenter_positive
    ((band D).p f z.1) ((band D).local_rec f z.1) z.2).le

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open Wariorge.Quantile Wariorge.CellResponse Wariorge.CellMeasure
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

theorem tp10_spinful_removed_test_summability
    {J : Type*} [Countable J] {X : Type*}
    (D : Inputs J X) (f : X) (spin : J → ℝ) (β : ℝ)
    (hq : ∀ j, IntegrableOn (fun u => (band D).q j u *
      Real.exp (-β*(|spin j|+u^2))) (Ici 0) volume)
    (hs : Summable (thermalEnvelope (band D) spin β))
    (k : J → ℝ → ℝ) (hm : ∀ j, Measurable (k j))
    (hk : ∀ j u, 0 ≤ u → |k j u| ≤ Real.exp (-β*(|spin j|+u^2))) :
    Summable (fun z : J × ℕ => |∫ u, k z.1 u ∂(quantileCell
      ((band D).p f z.1) ((band D).local_rec f z.1) z.2).measure|) := by
  have h := (removed_global_thermal (band D) f spin β hq hs).1
  apply Summable.of_nonneg_of_le (fun z => abs_nonneg _) _ h
  intro z
  let P := (band D).p f z.1
  let c := quantileCell P ((band D).local_rec f z.1) z.2
  let g : ℝ → ℝ := fun u => Real.exp (-β*(|spin z.1|+u^2))
  have hg : Integrable g c.measure := by
    apply (density_integrable_iff c g).2
    have hi := thermal_density_integrable (band D) f spin β z.1 (hq z.1)
    exact hi.mono_set (fun x hx => (boundary_spec P z.2).1.trans hx.1)
  have hdom : ∀ᵐ u ∂c.measure, ‖k z.1 u‖ ≤ g u := by
    filter_upwards [density_measure_support c] with u hu
    rw [Real.norm_eq_abs]
    exact hk z.1 u ((boundary_spec P z.2).1.trans hu.1)
  have hi : Integrable (k z.1) c.measure :=
    hg.mono' (hm z.1).aestronglyMeasurable hdom
  change |∫ u, k z.1 u ∂c.measure| ≤ ∫ u, g u ∂c.measure
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm (k z.1)).trans
    (integral_mono_ae hi.norm hg hdom)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open Wariorge.Quantile Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03
theorem tp10_dominated_global_spectral_expansion
    {J : Type*} [MeasurableSpace J] [Countable J]
    (μ : Measure (J × ℝ)) (ha : RowAE μ)
    (P : NormalizedInputs J) (K : Kernels J)
    (T : region μ → region μ)
    (hT : ∀ f : region μ, (fun z => (T f).val z) =ᵐ[μ]
      responseFunction μ (normalizedInputs μ ha P) K f)
    (f : region μ) (hf : T f = f)
    (seed : J → Measure ℝ) (spin : J → ℝ) (β : ℝ)
    (hβ : 0 ≤ β)
    (hq : ∀ j, IntegrableOn (fun u => (P.p0 j u + P.W j u) *
      Real.exp (-β*(|spin j|+u^2))) (Ici 0) volume)
    (hs : Summable (thermalEnvelope (band (normalizedInputs μ ha P)) spin β))
    (hqhalf : ∀ j, IntegrableOn (fun u => (P.p0 j u + P.W j u) *
      Real.exp (-(β/2)*(|spin j|+u^2))) (Ici 0) volume)
    (hshalf : Summable (thermalEnvelope (band (normalizedInputs μ ha P)) spin (β/2)))
    (k : J → ℝ → ℝ) (hk : ∀ j, Measurable (k j))
    (hkdom : ∀ j u, 0 ≤ u → |k j u| ≤ Real.exp (-β*(|spin j|+u^2)))
    (hseed : Summable (fun j => ∫ u, k j u ∂seed j))
    (hb : (K.C / 8) * (tsum (fun i => budget (band (normalizedInputs μ ha P)) i)) ≤ 1) :
    let A := band (normalizedInputs μ ha P)
    let F : J → ℝ := fun j => ∫ u, k j u ∂seed j
    let B : J → ℝ := fun j => ∫ u, P.p0 j u * k j u ∂μh
    let a : J × ℕ → ℝ := fun z => k z.1 (Wariorge.QuantilePopulation.barycenter
      (A.p f z.1) (A.local_rec f z.1) z.2)
    let d : J × ℕ → ℝ := fun z => ∫ u, k z.1 u ∂(quantileCell
      (A.p f z.1) (A.local_rec f z.1) z.2).measure
    let C : J × (J × ℕ) → ℝ := fun z => ∫ u, P.W z.1 u * k z.1 u *
      term A (positiveWrapper K) f z.1 u z.2 ∂μh
    (tsum (fun j => F j + tsum (fun n : ℕ => a (j,n)))) =
      tsum (fun j => F j + B j) + tsum (tp10_balanced_contribution a d C) := by
  dsimp only
  let D := normalizedInputs μ ha P
  let A := band D
  let e : J → ℝ → ℝ := fun j u => (P.p0 j u + P.W j u) * Real.exp (-β*(|spin j|+u^2))
  have he (j : J) : Integrable (e j) μh := hq j
  have he0 (j : J) : ∀ᵐ u ∂μh, 0 ≤ e j u := by
    filter_upwards [P.positive j] with u hu
    exact mul_nonneg (by linarith [hu.1,hu.2]) (Real.exp_pos _).le
  have hu0 (j : J) : ∀ᵐ u ∂μh, 0 ≤ u := ae_restrict_mem measurableSet_Ici
  have hdom (j : J) : ∀ᵐ u ∂μh, |P.W j u * k j u| ≤ e j u := by
    filter_upwards [P.positive j, hu0 j] with u hu h0
    rw [abs_mul, abs_of_nonneg hu.1.le]
    exact (mul_le_mul_of_nonneg_left (hkdom j u h0) hu.1.le).trans
      (mul_le_mul_of_nonneg_right (by linarith [hu.1,hu.2]) (Real.exp_pos _).le)
  have heq (j : J) : (∫ u, e j u ∂μh) = thermalEnvelope A spin β j := by
    unfold thermalEnvelope
    exact integral_Ici_eq_integral_Ioi
  have hes : Summable (fun j => ∫ u, e j u ∂μh) := by
    simpa only [heq] using hs
  have hp0 (j : J) : Integrable (fun u => P.p0 j u * k j u) μh := by
    apply (he j).mono' ((P.p0meas j).mul (hk j)).aestronglyMeasurable
    filter_upwards [P.positive j, hu0 j] with u hu h0
    have hp : 0 ≤ P.p0 j u := by linarith [hu.1,hu.2]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_left (hkdom j u h0) hp).trans
      (mul_le_mul_of_nonneg_right (by linarith [hu.1]) (Real.exp_pos _).le)
  have hBsabs : Summable (fun j => |∫ u, P.p0 j u * k j u ∂μh|) := by
    apply Summable.of_nonneg_of_le (fun j => abs_nonneg _) _ hes
    intro j
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono_ae (hp0 j).norm (he j)
    filter_upwards [P.positive j, hu0 j] with u hu h0
    have hp : 0 ≤ P.p0 j u := by linarith [hu.1,hu.2]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_left (hkdom j u h0) hp).trans
      (mul_le_mul_of_nonneg_right (by linarith [hu.1]) (Real.exp_pos _).le)
  have hBs : Summable (fun j => ∫ u, P.p0 j u * k j u ∂μh) := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs] using hBsabs
  have hat := tp10_spinful_atomic_test_summability D f spin β hβ hqhalf hshalf k hkdom
  have hdt := tp10_spinful_removed_test_summability D f spin β hq hs k hk hkdom
  have hp (j : J) : Integrable (fun u => (A.p f j).p u * k j u) μh := by
    apply (thermal_density_integrable A f spin β j (hq j)).mono'
      ((A.measurable_p f j).mul (hk j)).aestronglyMeasurable
    filter_upwards [A.upper_envelope f j, hu0 j] with u hu h0
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hu.1]
    exact mul_le_mul_of_nonneg_left (hkdom j u h0) hu.1
  apply tp10_global_spectral_expansion
    (fun j : J => ∫ u, k j u ∂seed j)
    (fun j : J => ∫ u, P.p0 j u * k j u ∂μh)
    (fun z : J × ℕ => k z.1 (Wariorge.QuantilePopulation.barycenter
      (A.p f z.1) (A.local_rec f z.1) z.2))
    (fun z : J × ℕ => ∫ u, k z.1 u ∂(quantileCell
      (A.p f z.1) (A.local_rec f z.1) z.2).measure)
    (fun z : J × (J × ℕ) => ∫ u, P.W z.1 u * k z.1 u *
      term A (positiveWrapper K) f z.1 u z.2 ∂μh)
  · exact hseed.add hBs
  · exact hat
  · exact hdt
  · exact tp10_signed_global_compensation_summable D K f P.W k e P.Wmeas hk he he0 hdom hes hb
  · intro j
    exact tp10_row_spectral_expansion μ ha P K T hT f hf j (seed j) (k j) (e j)
      (hk j) (he j) (he0 j) (hdom j) hb
      (hp j) (hp0 j)

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open scoped BigOperators

theorem tp10_consistency_transfer {T I : Type*}
    (g : T → T) (Z Zref : T → ℝ) (Q : I → T → ℝ)
    (hexp : ∀ t, Z t = Zref t + tsum (fun z => Q z t))
    (href : ∀ t, Zref (g t) = Zref t)
    (hcell : ∀ z t, Q z (g t) = Q z t) :
    ∀ t, Z (g t) = Z t := by
  intro t
  have hc : tsum (fun z => Q z (g t)) = tsum (fun z => Q z t) :=
    tsum_congr (fun z => hcell z t)
  rw [hexp (g t), hexp t, href t, hc]

theorem tp10_spectral_consistency {T J : Type*} [Countable J]
    (g : T → T) (F B : T → J → ℝ)
    (a d : T → J × ℕ → ℝ) (C : T → J × (J × ℕ) → ℝ)
    (hrefsum : ∀ t, Summable (fun j => F t j + B t j))
    (ha : ∀ t, Summable (fun z => |a t z|))
    (hd : ∀ t, Summable (fun z => |d t z|))
    (hC : ∀ t, Summable (fun z => |C t z|))
    (hrow : ∀ t (j : J),
      F t j + tsum (fun n : ℕ => a t (j,n)) =
        (F t j + B t j) + tsum (fun n : ℕ => a t (j,n)) -
        tsum (fun n : ℕ => d t (j,n)) + tsum (fun z : J × ℕ => C t (j,z)))
    (href : ∀ t, tsum (fun j => F (g t) j + B (g t) j) =
      tsum (fun j => F t j + B t j))
    (hcell : ∀ z t, tp10_balanced_contribution (a (g t)) (d (g t)) (C (g t)) z =
      tp10_balanced_contribution (a t) (d t) (C t) z) :
    ∀ t, tsum (fun j : J => F (g t) j + tsum (fun n : ℕ => a (g t) (j,n))) =
      tsum (fun j : J => F t j + tsum (fun n : ℕ => a t (j,n))) := by
  apply tp10_consistency_transfer g
    (fun t => tsum (fun j : J => F t j + tsum (fun n : ℕ => a t (j,n))))
    (fun t => tsum (fun j : J => F t j + B t j))
    (fun z t => tp10_balanced_contribution (a t) (d t) (C t) z)
  · intro t
    exact tp10_global_spectral_expansion (F t) (B t) (a t) (d t) (C t)
      (hrefsum t) (ha t) (hd t) (hC t) (hrow t)
  · exact href
  · exact hcell

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open scoped BigOperators
theorem tp10_simultaneous_spectral_consistency {Λ T J : Type*} [Countable J]
    (g : Λ → T → T) (F B : T → J → ℝ)
    (a d : T → J × ℕ → ℝ) (C : T → J × (J × ℕ) → ℝ)
    (hrefsum : ∀ t, Summable (fun j => F t j + B t j))
    (ha : ∀ t, Summable (fun z => |a t z|))
    (hd : ∀ t, Summable (fun z => |d t z|))
    (hC : ∀ t, Summable (fun z => |C t z|))
    (hrow : ∀ t (j : J),
      F t j + tsum (fun n : ℕ => a t (j,n)) =
        (F t j + B t j) + tsum (fun n : ℕ => a t (j,n)) -
        tsum (fun n : ℕ => d t (j,n)) + tsum (fun z : J × ℕ => C t (j,z)))
    (href : ∀ ell t, tsum (fun j => F (g ell t) j + B (g ell t) j) =
      tsum (fun j => F t j + B t j))
    (hcell : ∀ ell z t, tp10_balanced_contribution (a (g ell t)) (d (g ell t)) (C (g ell t)) z =
      tp10_balanced_contribution (a t) (d t) (C t) z) :
    ∀ ell t, tsum (fun j : J => F (g ell t) j + tsum (fun n : ℕ => a (g ell t) (j,n))) =
      tsum (fun j : J => F t j + tsum (fun n : ℕ => a t (j,n))) := by
  intro ell
  exact tp10_spectral_consistency (g ell) F B a d C hrefsum ha hd hC hrow
    (href ell) (hcell ell)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03
theorem tp10_common_fixedpoint {J : Type*}
    [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
    (P : NormalizedInputs J) (a : J → ℝ) (β : ℝ)
    (hw : Measurable (weight P.W (fun k v => a k + v^2) β))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => a k + v^2) β (j,u) ∂μh) < ⊤)
    (K : Kernels J)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hfixed : let μ := weighted P.W (fun k v => a k + v^2) β
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) →
        ∃ f, T f = f) :
    let μ := weighted P.W (fun k v => a k + v^2) β
    let ha := weighted_rows P.W (fun k v => a k + v^2) β hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    ∃ (T : region μ → region μ) (f : region μ),
      (∀ v : region μ, (fun z => (T v).val z) =ᵐ[μ]
        responseFunction μ (normalizedInputs μ ha P) K v) ∧
      T f = f ∧
      (∀ j, ∀ᵐ u ∂μh, P.p0 j u -
        ((band (normalizedInputs μ ha P)).p f j).p u +
        P.W j u * responseFunction μ (normalizedInputs μ ha P) K f (j,u) = 0) := by
  obtain ⟨_, _, _, _, T, hc, hk, hT⟩ :=
    tp08_physical_weighted_certificate P a β hw hs K hb
  obtain ⟨f, hf⟩ := hfixed T hc hk
  exact ⟨T, f, hT, hf, fun j => tp09_fixedpoint_row_cancellation _ _ P K T hT f hf j⟩

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

def tp10_spectral_measure {J X : Type*} [MeasurableSpace J]
    (A : DensityBand J X) (f : X) (seed : Measure (J × ℝ)) :
    Measure (J × ℝ) :=
  seed + Measure.sum (fun z : J × ℕ =>
    Measure.dirac (z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2))

theorem tp10_spectral_measure_apply {J X : Type*} [MeasurableSpace J]
    (A : DensityBand J X) (f : X) (seed : Measure (J × ℝ))
    (S : Set (J × ℝ)) (hS : MeasurableSet S) :
    tp10_spectral_measure A f seed S =
      seed S + tsum (fun z : J × ℕ =>
        Measure.dirac (z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2) S) := by
  unfold tp10_spectral_measure
  rw [Measure.add_apply, Measure.sum_apply _ hS]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse

theorem tp10_spectral_seed_le {J X : Type*} [MeasurableSpace J]
    (A : DensityBand J X) (f : X) (seed : Measure (J × ℝ)) :
    seed ≤ tp10_spectral_measure A f seed := by
  apply Measure.le_iff.mpr
  intro S hS
  rw [tp10_spectral_measure_apply A f seed S hS]
  exact le_add_of_nonneg_right (zero_le _)

theorem tp10_atom_positive {J X : Type*} (A : DensityBand J X)
    (f : X) (z : J × ℕ) :
    0 < barycenter (A.p f z.1) (A.local_rec f z.1) z.2 :=
  barycenter_positive _ _ _

theorem tp10_atom_injective {J X : Type*} (A : DensityBand J X) (f : X) :
    Function.Injective (fun z : J × ℕ =>
      (z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)) := by
  rintro ⟨j,n⟩ ⟨k,m⟩ h
  have hj : j = k := congrArg Prod.fst h
  subst k
  have hn : n = m := (barycenter_strictMono (A.p f j) (A.local_rec f j)).injective
    (congrArg Prod.snd h)
  subst m
  rfl

theorem tp10_spectral_bounded_finite {X : Type*} [MeasurableSpace ℤ]
    (A : DensityBand ℤ X) (f : X) (seed : Measure (ℤ × ℝ))
    (R : ℝ) (S : Set (ℤ × ℝ)) (hS : MeasurableSet S)
    (hbound : ∀ z ∈ S, |(z.1 : ℝ)| + z.2^2 ≤ R)
    (hseed : seed S < ∞) :
    tp10_spectral_measure A f seed S < ∞ := by
  classical
  let p := fun z : ℤ × ℕ =>
    (z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)
  let B := (tp09_integer_spin_bounded_atoms A f R).toFinset
  have hz : ∀ z : ℤ × ℕ, z ∉ B → Measure.dirac (p z) S = 0 := by
    intro z hn
    rw [Measure.dirac_apply' _ hS, indicator_of_not_mem]
    intro hm
    apply hn
    exact (Set.Finite.mem_toFinset (tp09_integer_spin_bounded_atoms A f R)).mpr
      (hbound (p z) hm)
  rw [tp10_spectral_measure_apply A f seed S hS]
  change seed S + (∑' z, Measure.dirac (p z) S) < ∞
  rw [tsum_eq_sum hz]
  have hle : (∑ z ∈ B, Measure.dirac (p z) S) ≤ ∑ _z ∈ B, (1 : ℝ≥0∞) := by
    apply Finset.sum_le_sum
    intro z _
    simpa only [measure_univ] using
      (measure_mono (subset_univ S) (μ := Measure.dirac (p z)))
  exact ENNReal.add_lt_top.mpr ⟨hseed, hle.trans_lt (by simp)⟩

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse

theorem tp10_spectral_atom_mass {J X : Type*} [MeasurableSpace J]
    [MeasurableSingletonClass J] (A : DensityBand J X) (f : X)
    (seed : Measure (J × ℝ)) (z : J × ℕ) :
    let p := fun w : J × ℕ =>
      (w.1, barycenter (A.p f w.1) (A.local_rec f w.1) w.2)
    tp10_spectral_measure A f seed {p z} = seed {p z} + 1 := by
  classical
  dsimp only
  rw [tp10_spectral_measure_apply A f seed _ (measurableSet_singleton _)]
  congr 1
  rw [tsum_eq_single z]
  · exact Measure.dirac_apply_of_mem (mem_singleton _)
  · intro w hw
    rw [Measure.dirac_apply, indicator_of_not_mem]
    intro hm
    exact hw (tp10_atom_injective A f (mem_singleton_iff.mp hm))

theorem tp10_spectral_off_atoms {J X : Type*} [MeasurableSpace J]
    [MeasurableSingletonClass J] (A : DensityBand J X) (f : X)
    (seed : Measure (J × ℝ)) (x : J × ℝ)
    (hx : x ∉ Set.range (fun w : J × ℕ =>
      (w.1, barycenter (A.p f w.1) (A.local_rec f w.1) w.2))) :
    tp10_spectral_measure A f seed {x} = seed {x} := by
  rw [tp10_spectral_measure_apply A f seed _ (measurableSet_singleton _)]
  have he : (fun w : J × ℕ =>
      Measure.dirac (w.1, barycenter (A.p f w.1) (A.local_rec f w.1) w.2) {x}) =
      fun _ => 0 := by
    funext w
    rw [Measure.dirac_apply, indicator_of_not_mem]
    intro hm
    exact hx ⟨w, mem_singleton_iff.mp hm⟩
  rw [he]
  simp

theorem tp10_spectral_lintegral {J X : Type*} [MeasurableSpace J]
    (A : DensityBand J X) (f : X) (seed : Measure (J × ℝ))
    (k : J × ℝ → ℝ≥0∞) (hk : Measurable k) :
    (∫⁻ x, k x ∂tp10_spectral_measure A f seed) =
      (∫⁻ x, k x ∂seed) + tsum (fun w : J × ℕ =>
        k (w.1, barycenter (A.p f w.1) (A.local_rec f w.1) w.2)) := by
  unfold tp10_spectral_measure
  rw [lintegral_add_measure, lintegral_sum_measure]
  congr 1
  apply tsum_congr
  intro w
  exact lintegral_dirac' _ hk

theorem tp10_spectral_thermal_finite {J X : Type*} [MeasurableSpace J]
    (A : DensityBand J X) (f : X) (seed : Measure (J × ℝ))
    (spin : J → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (hq : ∀ i, IntegrableOn (fun x => A.q i x * Real.exp (-(β/2)*(|spin i|+x^2))) (Ici 0) volume)
    (hs : Summable (thermalEnvelope A spin (β/2)))
    (hk : Measurable (fun x : J × ℝ => ENNReal.ofReal (Real.exp (-β*(|spin x.1|+x.2^2)))))
    (hseed : (∫⁻ x : J × ℝ, ENNReal.ofReal (Real.exp (-β*(|spin x.1|+x.2^2))) ∂seed) < ∞) :
    (∫⁻ x : J × ℝ, ENNReal.ofReal (Real.exp (-β*(|spin x.1|+x.2^2))) ∂tp10_spectral_measure A f seed) < ∞ := by
  rw [tp10_spectral_lintegral A f seed _ hk]
  apply ENNReal.add_lt_top.mpr
  refine ⟨hseed, ?_⟩
  have h := (atoms_global_thermal A f spin β hβ hq hs).1
  change (∑' w : J × ℕ, ENNReal.ofReal (atomWeight A f spin β w.1 w.2)) < ∞
  have hn : ∀ w : J × ℕ, 0 ≤ atomWeight A f spin β w.1 w.2 :=
    fun w => (Real.exp_pos _).le
  have he := ENNReal.ofReal_tsum_of_nonneg hn h
  exact he ▸ ENNReal.ofReal_lt_top

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse

theorem tp10_common_measure_consistency {J X T L : Type*} [MeasurableSpace J]
    (A : DensityBand J X) (f : X) (seed : Measure (J × ℝ))
    (g : L → T → T) (k : T → J × ℝ → ℝ≥0∞)
    (hk : ∀ t, Measurable (k t))
    (B : T → ℝ≥0∞) (Q : T → ℝ≥0∞)
    (hbalance : ∀ t,
      (∫⁻ x, k t x ∂seed) + tsum (fun w : J × ℕ =>
        k t (w.1, barycenter (A.p f w.1) (A.local_rec f w.1) w.2)) = B t + Q t)
    (hB : ∀ l t, B (g l t) = B t)
    (hQ : ∀ l t, Q (g l t) = Q t) :
    ∀ l t, (∫⁻ x, k (g l t) x ∂tp10_spectral_measure A f seed) =
      (∫⁻ x, k t x ∂tp10_spectral_measure A f seed) := by
  intro l t
  rw [tp10_spectral_lintegral A f seed _ (hk (g l t)),
      tp10_spectral_lintegral A f seed _ (hk t),
      hbalance (g l t), hbalance t, hB l t, hQ l t]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

theorem tp10_existential_spectral_certificate {J : Type*}
    [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
    (P : NormalizedInputs J) (a : J → ℝ) (β : ℝ)
    (hw : Measurable (weight P.W (fun k v => a k + v^2) β))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => a k + v^2) β (j,u) ∂μh) < ⊤)
    (K : Kernels J)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hfixed : let μ := weighted P.W (fun k v => a k + v^2) β
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) →
        ∃ f, T f = f)
    (seed : Measure (J × ℝ)) :
    let μ := weighted P.W (fun k v => a k + v^2) β
    let ha := weighted_rows P.W (fun k v => a k + v^2) β hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let A := band (normalizedInputs μ ha P)
    ∃ (T : region μ → region μ) (f : region μ) (ξ : Measure (J × ℝ)),
      (∀ v : region μ, (fun z => (T v).val z) =ᵐ[μ]
        responseFunction μ (normalizedInputs μ ha P) K v) ∧
      T f = f ∧
      (∀ j, ∀ᵐ u ∂μh, P.p0 j u - (A.p f j).p u +
        P.W j u * responseFunction μ (normalizedInputs μ ha P) K f (j,u) = 0) ∧
      ξ = tp10_spectral_measure A f seed ∧ seed ≤ ξ ∧
      (∀ z : J × ℕ, 0 < barycenter (A.p f z.1) (A.local_rec f z.1) z.2) ∧
      (∀ z : J × ℕ, ξ {(z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)} =
        seed {(z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)} + 1) ∧
      (∀ k : J × ℝ → ℝ≥0∞, Measurable k →
        (∫⁻ x, k x ∂ξ) = (∫⁻ x, k x ∂seed) + tsum (fun z : J × ℕ =>
          k (z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2))) := by
  dsimp only
  obtain ⟨T, f, hT, hf, hc⟩ := tp10_common_fixedpoint P a β hw hs K hb hfixed
  let A := band (normalizedInputs (weighted P.W (fun k v => a k + v^2) β)
    (weighted_rows P.W (fun k v => a k + v^2) β hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))) P)
  exact ⟨T, f, tp10_spectral_measure A f seed, hT, hf, hc, rfl,
    tp10_spectral_seed_le A f seed, tp10_atom_positive A f,
    tp10_spectral_atom_mass A f seed, tp10_spectral_lintegral A f seed⟩

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

theorem tp10_full_spectral_certificate
    [MeasurableSpace ℤ] [MeasurableSingletonClass ℤ]
    (P : NormalizedInputs ℤ) (a : ℤ → ℝ) (β : ℝ)
    (hw : Measurable (weight P.W (fun k v => a k + v^2) β))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => a k + v^2) β (j,u) ∂μh) < ⊤)
    (K : Kernels ℤ)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hfixed : let μ := weighted P.W (fun k v => a k + v^2) β
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) →
        ∃ f, T f = f)
    (seed : Measure (ℤ × ℝ)) :
    let μ := weighted P.W (fun k v => a k + v^2) β
    let ha := weighted_rows P.W (fun k v => a k + v^2) β hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let A := band (normalizedInputs μ ha P)
    ∃ (T : region μ → region μ) (f : region μ) (ξ : Measure (ℤ × ℝ)),
      (∀ v : region μ, (fun z => (T v).val z) =ᵐ[μ]
        responseFunction μ (normalizedInputs μ ha P) K v) ∧
      T f = f ∧
      (∀ j, ∀ᵐ u ∂μh, P.p0 j u - (A.p f j).p u +
        P.W j u * responseFunction μ (normalizedInputs μ ha P) K f (j,u) = 0) ∧
      ξ = tp10_spectral_measure A f seed ∧ seed ≤ ξ ∧
      (∀ z : ℤ × ℕ, 0 < barycenter (A.p f z.1) (A.local_rec f z.1) z.2) ∧
      (∀ z : ℤ × ℕ, ξ {(z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)} =
        seed {(z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)} + 1) ∧
      (∀ k : ℤ × ℝ → ℝ≥0∞, Measurable k →
        (∫⁻ x, k x ∂ξ) = (∫⁻ x, k x ∂seed) + tsum (fun z : ℤ × ℕ =>
          k (z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2))) ∧
      (∀ x : ℤ × ℝ, x ∉ Set.range (fun w : ℤ × ℕ =>
        (w.1, barycenter (A.p f w.1) (A.local_rec f w.1) w.2)) → ξ {x} = seed {x}) ∧
      (∀ (R : ℝ) (S : Set (ℤ × ℝ)), MeasurableSet S →
        (∀ z ∈ S, |(z.1 : ℝ)| + z.2^2 ≤ R) → seed S < ∞ → ξ S < ∞) ∧
      (∀ (b : ℝ), 0 ≤ b →
        (∀ i, IntegrableOn (fun x => A.q i x * Real.exp (-(b/2)*(|(i : ℝ)|+x^2))) (Ici 0) volume) →
        Summable (thermalEnvelope A (fun i => (i : ℝ)) (b/2)) →
        Measurable (fun x : ℤ × ℝ => ENNReal.ofReal (Real.exp (-b*(|(x.1 : ℝ)|+x.2^2)))) →
        (∫⁻ x : ℤ × ℝ, ENNReal.ofReal (Real.exp (-b*(|(x.1 : ℝ)|+x.2^2))) ∂seed) < ∞ →
        (∫⁻ x : ℤ × ℝ, ENNReal.ofReal (Real.exp (-b*(|(x.1 : ℝ)|+x.2^2))) ∂ξ) < ∞) := by
  dsimp only
  obtain ⟨T, f, hT, hf, hc⟩ := tp10_common_fixedpoint P a β hw hs K hb hfixed
  let A := band (normalizedInputs (weighted P.W (fun k v => a k + v^2) β)
    (weighted_rows P.W (fun k v => a k + v^2) β hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))) P)
  exact ⟨T, f, tp10_spectral_measure A f seed, hT, hf, hc, rfl,
    tp10_spectral_seed_le A f seed, tp10_atom_positive A f,
    tp10_spectral_atom_mass A f seed, tp10_spectral_lintegral A f seed,
    tp10_spectral_off_atoms A f seed, tp10_spectral_bounded_finite A f seed,
    fun b => tp10_spectral_thermal_finite A f seed (fun i => (i : ℝ)) b⟩

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

theorem tp10_conditional_emb_certificate {L U : Type*}
    [MeasurableSpace ℤ] [MeasurableSingletonClass ℤ]
    (P : NormalizedInputs ℤ) (a : ℤ → ℝ) (β : ℝ)
    (hw : Measurable (weight P.W (fun k v => a k + v^2) β))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => a k + v^2) β (j,u) ∂μh) < ⊤)
    (K : Kernels ℤ)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hfixed : let μ := weighted P.W (fun k v => a k + v^2) β
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) →
        ∃ f, T f = f)
    (seed : Measure (ℤ × ℝ)) :
    let μ := weighted P.W (fun k v => a k + v^2) β
    let ha := weighted_rows P.W (fun k v => a k + v^2) β hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let A := band (normalizedInputs μ ha P)
    ∃ (T : region μ → region μ) (f : region μ) (ξ : Measure (ℤ × ℝ)),
      (∀ v : region μ, (fun z => (T v).val z) =ᵐ[μ]
        responseFunction μ (normalizedInputs μ ha P) K v) ∧
      T f = f ∧
      (∀ j, ∀ᵐ u ∂μh, P.p0 j u - (A.p f j).p u +
        P.W j u * responseFunction μ (normalizedInputs μ ha P) K f (j,u) = 0) ∧
      ξ = tp10_spectral_measure A f seed ∧ seed ≤ ξ ∧
      (∀ z : ℤ × ℕ, 0 < barycenter (A.p f z.1) (A.local_rec f z.1) z.2) ∧
      (∀ z : ℤ × ℕ, ξ {(z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)} =
        seed {(z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2)} + 1) ∧
      (∀ k : ℤ × ℝ → ℝ≥0∞, Measurable k →
        (∫⁻ x, k x ∂ξ) = (∫⁻ x, k x ∂seed) + tsum (fun z : ℤ × ℕ =>
          k (z.1, barycenter (A.p f z.1) (A.local_rec f z.1) z.2))) ∧
      (∀ x : ℤ × ℝ, x ∉ Set.range (fun w : ℤ × ℕ =>
        (w.1, barycenter (A.p f w.1) (A.local_rec f w.1) w.2)) → ξ {x} = seed {x}) ∧
      (∀ (R : ℝ) (S : Set (ℤ × ℝ)), MeasurableSet S →
        (∀ z ∈ S, |(z.1 : ℝ)| + z.2^2 ≤ R) → seed S < ∞ → ξ S < ∞) ∧
      (∀ (b : ℝ), 0 ≤ b →
        (∀ i, IntegrableOn (fun x => A.q i x * Real.exp (-(b/2)*(|(i : ℝ)|+x^2))) (Ici 0) volume) →
        Summable (thermalEnvelope A (fun i => (i : ℝ)) (b/2)) →
        Measurable (fun x : ℤ × ℝ => ENNReal.ofReal (Real.exp (-b*(|(x.1 : ℝ)|+x.2^2)))) →
        (∫⁻ x : ℤ × ℝ, ENNReal.ofReal (Real.exp (-b*(|(x.1 : ℝ)|+x.2^2))) ∂seed) < ∞ →
        (∫⁻ x : ℤ × ℝ, ENNReal.ofReal (Real.exp (-b*(|(x.1 : ℝ)|+x.2^2))) ∂ξ) < ∞) ∧
      (∀ (g : L → U → U) (k : U → ℤ × ℝ → ℝ≥0∞),
        (∀ t, Measurable (k t)) →
        ∀ (B Q : U → ℝ≥0∞),
        (∀ t, (∫⁻ x, k t x ∂seed) + tsum (fun w : ℤ × ℕ =>
          k t (w.1, barycenter (A.p f w.1) (A.local_rec f w.1) w.2)) = B t + Q t) →
        (∀ l t, B (g l t) = B t) →
        (∀ l t, Q (g l t) = Q t) →
        ∀ l t, (∫⁻ x, k (g l t) x ∂ξ) = (∫⁻ x, k t x ∂ξ)) := by
  dsimp only
  obtain ⟨T, f, hT, hf, hc⟩ := tp10_common_fixedpoint P a β hw hs K hb hfixed
  let A := band (normalizedInputs (weighted P.W (fun k v => a k + v^2) β)
    (weighted_rows P.W (fun k v => a k + v^2) β hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))) P)
  exact ⟨T, f, tp10_spectral_measure A f seed, hT, hf, hc, rfl,
    tp10_spectral_seed_le A f seed, tp10_atom_positive A f,
    tp10_spectral_atom_mass A f seed, tp10_spectral_lintegral A f seed,
    tp10_spectral_off_atoms A f seed, tp10_spectral_bounded_finite A f seed,
    fun b => tp10_spectral_thermal_finite A f seed (fun i => (i : ℝ)) b,
    fun g k hk B Q hb hB hQ => tp10_common_measure_consistency A f seed g k hk B Q hb hB hQ⟩

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open Wariorge.CellMeasure Wariorge.CellResponse Wariorge.Quantile Wariorge.QuantilePopulation
open scoped ENNReal

theorem tp10_quantile_balanced_pair (P : HalfLineDensity) (hr : ReciprocalLocal P) (n : ℕ) :
    let c := quantileCell P hr n
    let p := Measure.dirac (barycenter P hr n)
    let q := c.measure
    p.real univ = q.real univ ∧
    (∃ Z : ℝ, 0 ≤ Z ∧ (∀ᵐ z ∂p, |z| ≤ Z) ∧ (∀ᵐ z ∂q, |z| ≤ Z)) ∧
    (∀ f : ℝ → ℝ, Continuous f → Integrable f p ∧ Integrable f q) ∧
    (∀ f : ℝ → ℝ, signedIntegral (cellSigned c) f =
      (∫ x, f x ∂p) - (∫ x, f x ∂q)) := by
  dsimp only
  let c := quantileCell P hr n
  have hb : barycenter P hr n ∈ Icc c.l c.r := barycenter_in_cell c
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [measureReal_def]
  · let Z := max |c.l| |c.r|
    have hz (x : ℝ) (hx : x ∈ Icc c.l c.r) : |x| ≤ Z := by
      apply abs_le.mpr
      constructor
      · have h := le_max_left |c.l| |c.r|
        have h' := neg_abs_le c.l
        dsimp [Z]
        linarith [hx.1]
      · exact hx.2.trans ((le_abs_self c.r).trans (le_max_right _ _))
    refine ⟨Z, (abs_nonneg c.l).trans (le_max_left _ _), ?_, ?_⟩
    · exact (ae_dirac_iff (measurableSet_le measurable_id.abs measurable_const)).2 (hz _ hb)
    · exact (density_measure_support c).mono (fun x hx => hz x hx)
  · intro f hf
    refine ⟨integrable_dirac, ?_⟩
    obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image (f := fun x => ‖f x‖)
      (hf.norm.continuousOn : ContinuousOn (fun x => ‖f x‖) (Icc c.l c.r))
    apply (integrable_const M : Integrable (fun _ : ℝ => M) c.measure).mono'
      hf.measurable.aestronglyMeasurable
    filter_upwards [density_measure_support c] with x hx
    exact hM ⟨x,hx,rfl⟩
  · intro f
    rw [signed_integral_eq_defect, integral_dirac]
    rfl

end
end WP14.Terminal

namespace Wariorge.BalancedPoincare
noncomputable section
open MeasureTheory Set
open scoped BigOperators Topology ENNReal

-- Generic integration properties of a compact signed row, implemented
-- below by a difference of finite positive measures. The domain of
-- the integration identities is continuous functions, not arbitrary
-- functions with potentially undefined integrals.
structure CompactIntegral where
  eval : (ℝ → ℝ) → ℝ
  Z : ℝ
  M : ℝ
  Z_nonneg : 0 ≤ Z
  M_nonneg : 0 ≤ M
  subtract_constant : ∀ (f : ℝ → ℝ) (c : ℝ), Continuous f →
    eval (fun z => f z-c)=eval f-c*eval (fun _ => 1)
  bound : ∀ (f : ℝ → ℝ) (C : ℝ), Continuous f →
    (∀ z, |z| ≤ Z → |f z| ≤ C) → |eval f| ≤ M*C

def signedEval (p n : Measure ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ z, f z ∂p)-(∫ z, f z ∂n)

theorem finite_integral_bound (p : Measure ℝ) [IsFiniteMeasure p]
    (f : ℝ → ℝ) (C Z : ℝ) (hp : ∀ᵐ z ∂p, |z| ≤ Z)
    (hb : ∀ z, |z| ≤ Z → |f z| ≤ C) :
    |∫ z, f z ∂p| ≤ p.real univ*C := by
  have h := norm_integral_le_of_norm_le (f := f)
    (integrable_const C : Integrable (fun _ : ℝ => C) p) (by
      filter_upwards [hp] with z hz
      rw [Real.norm_eq_abs]
      exact hb z hz)
  simpa only [Real.norm_eq_abs,integral_const,smul_eq_mul] using h

def fromMeasures (p n : Measure ℝ) [IsFiniteMeasure p] [IsFiniteMeasure n]
    (Z : ℝ) (hZ : 0 ≤ Z)
    (hp : ∀ᵐ z ∂p, |z| ≤ Z) (hn : ∀ᵐ z ∂n, |z| ≤ Z)
    (hi : ∀ f : ℝ → ℝ, Continuous f → Integrable f p ∧ Integrable f n) :
    CompactIntegral where
  eval := signedEval p n
  Z := Z
  M := p.real univ+n.real univ
  Z_nonneg := hZ
  M_nonneg := by
    unfold Measure.real
    positivity
  subtract_constant := by
    intro f c hf
    unfold signedEval
    rw [integral_sub (hi f hf).1 (integrable_const c),
      integral_sub (hi f hf).2 (integrable_const c)]
    simp only [integral_const,smul_eq_mul,mul_one]
    ring
  bound := by
    intro f C hf hb
    unfold signedEval
    calc
      _ ≤ |∫ z, f z ∂p|+|∫ z, f z ∂n| := abs_sub _ _
      _ ≤ p.real univ*C+n.real univ*C :=
        add_le_add (finite_integral_bound p f C Z hp hb)
          (finite_integral_bound n f C Z hn hb)
      _ = _ := by ring

theorem signed_mass (p n : Measure ℝ) :
    signedEval p n (fun _ => 1)=p.real univ-n.real univ := by
  simp only [signedEval,integral_const,smul_eq_mul,mul_one]

def Balanced (σ : CompactIntegral) : Prop := σ.eval (fun _ => 1)=0

theorem equal_mass_balanced (p n : Measure ℝ) [IsFiniteMeasure p] [IsFiniteMeasure n]
    (Z : ℝ) (hZ : 0 ≤ Z)
    (hp : ∀ᵐ z ∂p, |z| ≤ Z) (hn : ∀ᵐ z ∂n, |z| ≤ Z)
    (hi : ∀ f : ℝ → ℝ, Continuous f → Integrable f p ∧ Integrable f n)
    (hm : p.real univ=n.real univ) :
    Balanced (fromMeasures p n Z hZ hp hn hi) := by
  change signedEval p n (fun _ => 1)=0
  rw [signed_mass,hm,sub_self]


end
end Wariorge.BalancedPoincare

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open Wariorge.CellMeasure Wariorge.CellResponse Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.BalancedPoincare

theorem tp10_quantile_compact_restoration_input (P : HalfLineDensity)
    (hr : ReciprocalLocal P) (n : ℕ) :
    ∃ σ : CompactIntegral, Balanced σ ∧
      (∀ f : ℝ → ℝ, σ.eval f = signedIntegral (cellSigned (quantileCell P hr n)) f) := by
  obtain ⟨hm, ⟨Z,hZ,hp,hq⟩, hi, he⟩ := tp10_quantile_balanced_pair P hr n
  let p := Measure.dirac (barycenter P hr n)
  let q := (quantileCell P hr n).measure
  refine ⟨fromMeasures p q Z hZ hp hq hi, equal_mass_balanced p q Z hZ hp hq hi hm, ?_⟩
  intro f
  exact (he f).symm

end
end WP14.Terminal

namespace Wariorge.SpinfulSpectralTests
noncomputable section
structure Torus where
  x : ℝ
  y : ℝ
  hy : 0 < y

def beta (t : Torus) : ℝ := 2*Real.pi*t.y
def phase (t : Torus) (J : ℤ) : ℝ := 2*Real.pi*t.x*(J : ℝ)
def Tmove (t : Torus) : Torus := ⟨t.x+1,t.y,t.hy⟩
def Smove (t : Torus) : Torus :=
  ⟨-t.x/(t.x^2+t.y^2),t.y/(t.x^2+t.y^2),
    div_pos t.hy (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos t.hy))⟩

theorem beta_pos (t : Torus) : 0 < beta t := by
  unfold beta
  exact mul_pos (mul_pos (by norm_num) Real.pi_pos) t.hy

def energyReading (t : Torus) (J : ℤ) (E : ℝ) : ℂ :=
  ⟨Real.exp (-beta t*E)*Real.cos (phase t J),
   Real.exp (-beta t*E)*Real.sin (phase t J)⟩

theorem energy_reading_exp (t : Torus) (J : ℤ) (E : ℝ) :
    energyReading t J E=Complex.exp (Complex.mk (-beta t*E) (phase t J)) := by
  apply Complex.ext
  · rw [Complex.exp_re]
    rfl
  · rw [Complex.exp_im]
    rfl

theorem phase_T (t : Torus) (J : ℤ) :
    phase (Tmove t) J=phase t J+(J : ℝ)*(2*Real.pi) := by
  unfold phase Tmove
  ring

theorem energy_reading_T (t : Torus) (J : ℤ) (E : ℝ) :
    energyReading (Tmove t) J E=energyReading t J E := by
  have hb : beta (Tmove t)=beta t := rfl
  apply Complex.ext
  · change Real.exp (-beta (Tmove t)*E)*Real.cos (phase (Tmove t) J) =
      Real.exp (-beta t*E)*Real.cos (phase t J)
    rw [hb,phase_T,Real.cos_add_int_mul_two_pi]
  · change Real.exp (-beta (Tmove t)*E)*Real.sin (phase (Tmove t) J) =
      Real.exp (-beta t*E)*Real.sin (phase t J)
    rw [hb,phase_T,Real.sin_add_int_mul_two_pi]


end
end Wariorge.SpinfulSpectralTests
namespace Wariorge.BalancedPoincare
noncomputable section
open MeasureTheory Set Wariorge.SpinfulSpectralTests
open scoped BigOperators Topology ENNReal
def expReading (y z : ℝ) : ℝ := Real.exp (-2*Real.pi*y*z)
def expDifference (y z : ℝ) : ℝ := expReading y z-1

theorem exp_reading_cont (y : ℝ) : Continuous (expReading y) := by
  unfold expReading
  fun_prop

theorem exp_difference_cont (y : ℝ) : Continuous (expDifference y) :=
  (exp_reading_cont y).sub continuous_const

theorem balanced_subtraction (σ : CompactIntegral) (hb : Balanced σ) (y : ℝ) :
    σ.eval (expDifference y)=σ.eval (expReading y) := by
  unfold expDifference
  rw [σ.subtract_constant _ _ (exp_reading_cont y),hb,mul_zero,sub_zero]

-- Standard scalar Taylor/mean value estimate, independent of modularity.
def ExpRemainder : Prop :=
  ∀ r : ℝ, |Real.exp r-1| ≤ |r| * Real.exp |r|

def seedConstant (σ : CompactIntegral) (Y : ℝ) : ℝ :=
  σ.M*(2*Real.pi*σ.Z*Real.exp (2*Real.pi*σ.Z*Y))

theorem exp_difference_bound (H : ExpRemainder) (Z Y y z : ℝ)
    (hZ : 0 ≤ Z) (hy : 0 ≤ y) (hyY : y ≤ Y) (hz : |z| ≤ Z) :
    |expDifference y z| ≤ (2*Real.pi*Z*Real.exp (2*Real.pi*Z*Y))*y := by
  have hp : 0 ≤ 2*Real.pi := by positivity
  have h0 : |-2*Real.pi*y*z| ≤ (2*Real.pi*Z)*y := by
    rw [show -2*Real.pi*y*z= -(2*Real.pi*y*z) by ring,abs_neg,abs_mul,abs_mul,
      abs_of_nonneg hp,abs_of_nonneg hy]
    calc
      _ ≤ (2*Real.pi*y)*Z := mul_le_mul_of_nonneg_left hz (mul_nonneg hp hy)
      _ = _ := by ring
  have h1 : |-2*Real.pi*y*z| ≤ (2*Real.pi*Z)*Y :=
    h0.trans (mul_le_mul_of_nonneg_left hyY (mul_nonneg hp hZ))
  unfold expDifference expReading
  calc
    _ ≤ |-2*Real.pi*y*z| * Real.exp |-2*Real.pi*y*z| := H _
    _ ≤ ((2*Real.pi*Z)*y)*Real.exp ((2*Real.pi*Z)*Y) :=
      mul_le_mul h0 (Real.exp_le_exp.mpr h1) (Real.exp_pos _).le
        (mul_nonneg (mul_nonneg hp hZ) hy)
    _ = _ := by ring

theorem balanced_integral_bound (H : ExpRemainder) (σ : CompactIntegral)
    (Y y : ℝ) (hy : 0 ≤ y) (hyY : y ≤ Y) :
    |σ.eval (expDifference y)| ≤ seedConstant σ Y*y := by
  calc
    _ ≤ σ.M*((2*Real.pi*σ.Z*Real.exp (2*Real.pi*σ.Z*Y))*y) :=
      σ.bound _ _ (exp_difference_cont y)
        (fun z hz => exp_difference_bound H σ.Z Y y z σ.Z_nonneg hy hyY hz)
    _ = _ := by unfold seedConstant; ring

theorem seedConstant_nonneg (σ : CompactIntegral) (Y : ℝ) :
    0 ≤ seedConstant σ Y := by
  have hM := σ.M_nonneg
  have hZ := σ.Z_nonneg
  unfold seedConstant
  positivity

-- Actual spin phase of the already certified reduced torus reading.
def rowPhase (t : Torus) (j : ℤ) : ℂ := energyReading t j 0
def rowTerm (σ : CompactIntegral) (j : ℤ) (t : Torus) : ℂ :=
  ((Real.sqrt t.y*σ.eval (expDifference t.y) : ℝ) : ℂ)*rowPhase t j

theorem rowPhase_norm (t : Torus) (j : ℤ) : ‖rowPhase t j‖=1 := by
  unfold rowPhase
  rw [energy_reading_exp,Complex.norm_exp]
  simp

theorem rowTerm_T (σ : CompactIntegral) (j : ℤ) (t : Torus) :
    rowTerm σ j (Tmove t)=rowTerm σ j t := by
  unfold rowTerm rowPhase
  rw [energy_reading_T]
  rfl

theorem rowTerm_unsubtracted (σ : CompactIntegral) (hb : Balanced σ)
    (j : ℤ) (t : Torus) :
    rowTerm σ j t =
      ((Real.sqrt t.y*σ.eval (expReading t.y) : ℝ) : ℂ)*rowPhase t j := by
  unfold rowTerm
  rw [balanced_subtraction σ hb]

theorem rowTerm_bound (H : ExpRemainder) (σ : CompactIntegral) (j : ℤ)
    (t : Torus) (Y : ℝ) (hyY : t.y ≤ Y) :
    ‖rowTerm σ j t‖ ≤ seedConstant σ Y*(Real.sqrt t.y)^3 := by
  unfold rowTerm
  rw [norm_mul,rowPhase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ Real.sqrt t.y*(seedConstant σ Y*t.y) :=
      mul_le_mul_of_nonneg_left (balanced_integral_bound H σ Y t.y t.hy.le hyY)
        (Real.sqrt_nonneg _)
    _ = _ := by
      rw [show (Real.sqrt t.y)^3=Real.sqrt t.y*t.y by
        rw [pow_succ,Real.sq_sqrt t.hy.le]; ring]
      ring

-- Compact-strip coercivity, with an explicit constant rather than
-- an assumed uniform lower bound on modular denominators.
def rowSquare (r : ℤ × ℤ) : ℝ := (r.1 : ℝ)^2+(r.2 : ℝ)^2
def denominator (t : Torus) (r : ℤ × ℤ) : ℝ :=
  ((r.1 : ℝ)*t.x+(r.2 : ℝ))^2+((r.1 : ℝ)*t.y)^2
def stripK (X δ : ℝ) : ℝ := 2+(1+2*X^2)/δ^2

theorem rowSquare_pos (r : ℤ × ℤ) (hr : r ≠ (0,0)) : 0 < rowSquare r := by
  have h : 0 ≤ rowSquare r := by unfold rowSquare; positivity
  apply lt_of_le_of_ne h
  intro he
  unfold rowSquare at he
  have h1 : (r.1 : ℝ)=0 := by nlinarith [sq_nonneg (r.1 : ℝ),sq_nonneg (r.2 : ℝ)]
  have h2 : (r.2 : ℝ)=0 := by nlinarith [sq_nonneg (r.1 : ℝ),sq_nonneg (r.2 : ℝ)]
  apply hr
  exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)

theorem stripK_ge_two (X δ : ℝ) : 2 ≤ stripK X δ := by
  unfold stripK
  have h : 0 ≤ (1+2*X^2)/δ^2 := by positivity
  linarith

theorem stripK_y (t : Torus) (X δ : ℝ) (hδ : 0 < δ)
    (hx : |t.x| ≤ X) (hy : δ ≤ t.y) :
    1+2*t.x^2 ≤ stripK X δ*t.y^2 := by
  have hX : 0 ≤ X := (abs_nonneg _).trans hx
  have hx2 : t.x^2 ≤ X^2 := by
    have hh := mul_le_mul hx hx (abs_nonneg _) hX
    simpa only [← sq,sq_abs] using hh
  have hy2 : δ^2 ≤ t.y^2 := by
    have hh := mul_le_mul hy hy hδ.le t.hy.le
    simpa only [pow_two] using hh
  have hc : 0 ≤ (1+2*X^2)/δ^2 := by positivity
  have he : ((1+2*X^2)/δ^2)*δ^2=1+2*X^2 := by
    field_simp [hδ.ne']
  calc
    _ ≤ 1+2*X^2 := by linarith only [hx2]
    _ = ((1+2*X^2)/δ^2)*δ^2 := he.symm
    _ ≤ ((1+2*X^2)/δ^2)*t.y^2 := mul_le_mul_of_nonneg_left hy2 hc
    _ ≤ _ := by
      unfold stripK
      nlinarith only [sq_nonneg t.y]

theorem denominator_coercive (t : Torus) (r : ℤ × ℤ) (X δ : ℝ)
    (hδ : 0 < δ) (hx : |t.x| ≤ X) (hy : δ ≤ t.y) :
    rowSquare r ≤ stripK X δ*denominator t r := by
  let m : ℝ := r.1
  let d : ℝ := r.2
  have hK := stripK_ge_two X δ
  have hY := stripK_y t X δ hδ hx hy
  have hd : d^2 ≤ 2*(m*t.x+d)^2+2*m^2*t.x^2 := by
    nlinarith only [sq_nonneg (m*t.x+d+m*t.x)]
  have h1 := mul_le_mul_of_nonneg_left hK (sq_nonneg (m*t.x+d))
  have h2 := mul_le_mul_of_nonneg_left hY (sq_nonneg m)
  change m^2+d^2 ≤ stripK X δ*((m*t.x+d)^2+(m*t.y)^2)
  nlinarith only [hd,h1,h2]

theorem denominator_pos (t : Torus) (r : ℤ × ℤ) (hr : r ≠ (0,0))
    (X δ : ℝ) (hδ : 0 < δ) (hx : |t.x| ≤ X) (hy : δ ≤ t.y) :
    0 < denominator t r := by
  have h := (rowSquare_pos r hr).trans_le (denominator_coercive t r X δ hδ hx hy)
  have hK : 0 < stripK X δ := lt_of_lt_of_le (by norm_num) (stripK_ge_two X δ)
  exact pos_of_mul_pos_right h hK.le

def latticeWeight (r : ℤ × ℤ) : ℝ := ((Real.sqrt (rowSquare r))⁻¹)^3

theorem height_comparison (t : Torus) (r : ℤ × ℤ) (hr : r ≠ (0,0))
    (X δ Y : ℝ) (hδ : 0 < δ) (hx : |t.x| ≤ X) (hy : δ ≤ t.y)
    (hY : t.y ≤ Y) :
    t.y/denominator t r ≤ (Y*stripK X δ)/rowSquare r := by
  have hq := rowSquare_pos r hr
  have hden := denominator_pos t r hr X δ hδ hx hy
  have hYY : 0 ≤ Y := t.hy.le.trans hY
  apply (div_le_div_iff₀ hden hq).mpr
  calc
    _ ≤ Y*rowSquare r := mul_le_mul_of_nonneg_right hY hq.le
    _ ≤ Y*(stripK X δ*denominator t r) :=
      mul_le_mul_of_nonneg_left (denominator_coercive t r X δ hδ hx hy) hYY
    _ = _ := by ring

theorem height_power_comparison (h C : ℝ) (r : ℤ × ℤ)
    (hr : r ≠ (0,0)) (hh : 0 ≤ h) (hC : 0 ≤ C)
    (hle : h ≤ C/rowSquare r) :
    (Real.sqrt h)^3 ≤ (Real.sqrt C)^3*latticeWeight r := by
  have hq := rowSquare_pos r hr
  have hs := Real.sqrt_le_sqrt hle
  rw [Real.sqrt_div hC] at hs
  have hp := pow_le_pow_left₀ (Real.sqrt_nonneg h) hs 3
  unfold latticeWeight
  calc
    _ ≤ (Real.sqrt C/Real.sqrt (rowSquare r))^3 := hp
    _ = _ := by rw [div_eq_mul_inv,mul_pow]

-- Standard arithmetic and group geometry interface: canonical primitive
-- lower rows modulo sign, including the identity (0,1). No convergence
-- or modularity of a Poincare sum is a field of this structure.
structure CosetGeometry (ι : Type*) where
  row : ι → ℤ × ℤ
  row_injective : Function.Injective row
  row_nonzero : ∀ i, row i ≠ (0,0)
  image : ι → Torus → Torus
  image_height : ∀ i t, (image i t).y=t.y/denominator t (row i)

-- Explicit generic summability and reindexing inputs.
structure ClassicalCosetRules (ι : Type*) : Prop where
  lattice_summable : Summable latticeWeight
  restrict_lattice : ∀ r : ι → ℤ × ℤ, Function.Injective r →
    Summable (fun i => latticeWeight (r i))
  permutation_sum : ∀ (e : ι ≃ ι) (f : ι → ℂ), Summable f →
    (∑' i, f (e i))=∑' i, f i

def cosetTerm {ι : Type*} (G : CosetGeometry ι) (σ : CompactIntegral)
    (j : ℤ) (t : Torus) (i : ι) : ℂ := rowTerm σ j (G.image i t)

def poincare {ι : Type*} (G : CosetGeometry ι) (σ : CompactIntegral)
    (j : ℤ) (t : Torus) : ℂ := ∑' i, cosetTerm G σ j t i

-- The integer lattice norm is at least one away from the zero pair.
theorem rowSquare_ge_one (r : ℤ × ℤ) (hr : r ≠ (0,0)) : 1 ≤ rowSquare r := by
  have h : 0 < r.1^2+r.2^2 := by
    have hh := rowSquare_pos r hr
    unfold rowSquare at hh
    exact_mod_cast hh
  have h1 : (1:ℤ) ≤ r.1^2+r.2^2 := by omega
  unfold rowSquare
  exact_mod_cast h1

theorem image_height_bound {ι : Type*} (G : CosetGeometry ι) (t : Torus)
    (i : ι) (X δ Y : ℝ) (hδ : 0 < δ) (hx : |t.x| ≤ X)
    (hy : δ ≤ t.y) (hY : t.y ≤ Y) :
    (G.image i t).y ≤ Y*stripK X δ := by
  have hC : 0 ≤ Y*stripK X δ :=
    mul_nonneg (t.hy.le.trans hY) (le_trans (by norm_num) (stripK_ge_two X δ))
  rw [G.image_height]
  exact (height_comparison t (G.row i) (G.row_nonzero i) X δ Y hδ hx hy hY).trans
    ((div_le_iff₀ (rowSquare_pos _ (G.row_nonzero i))).mpr (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (rowSquare_ge_one _ (G.row_nonzero i)) hC))

def compactMajor {ι : Type*} (G : CosetGeometry ι) (σ : CompactIntegral)
    (X δ Y : ℝ) (i : ι) : ℝ :=
  (seedConstant σ (Y*stripK X δ)*(Real.sqrt (Y*stripK X δ))^3)*latticeWeight (G.row i)

theorem coset_term_majorized {ι : Type*} (H : ExpRemainder) (G : CosetGeometry ι)
    (σ : CompactIntegral) (j : ℤ) (t : Torus) (i : ι)
    (X δ Y : ℝ) (hδ : 0 < δ) (hx : |t.x| ≤ X) (hy : δ ≤ t.y) (hY : t.y ≤ Y) :
    ‖cosetTerm G σ j t i‖ ≤ compactMajor G σ X δ Y i := by
  let C := Y*stripK X δ
  have hC : 0 ≤ C :=
    mul_nonneg (t.hy.le.trans hY) (le_trans (by norm_num) (stripK_ge_two X δ))
  have hH : (G.image i t).y ≤ C/rowSquare (G.row i) := by
    rw [G.image_height]
    exact height_comparison t _ (G.row_nonzero i) X δ Y hδ hx hy hY
  have hpow := height_power_comparison (G.image i t).y C (G.row i)
    (G.row_nonzero i) (G.image i t).hy.le hC hH
  unfold cosetTerm
  calc
    _ ≤ seedConstant σ C*(Real.sqrt (G.image i t).y)^3 :=
      rowTerm_bound H σ j (G.image i t) C (image_height_bound G t i X δ Y hδ hx hy hY)
    _ ≤ seedConstant σ C*((Real.sqrt C)^3*latticeWeight (G.row i)) :=
      mul_le_mul_of_nonneg_left hpow (seedConstant_nonneg σ C)
    _ = _ := by unfold compactMajor C; ring

theorem compact_major_summable {ι : Type*} (G : CosetGeometry ι)
    (L : ClassicalCosetRules ι) (σ : CompactIntegral) (X δ Y : ℝ) :
    Summable (compactMajor G σ X δ Y) :=
  (L.restrict_lattice G.row G.row_injective).mul_left _

-- One summable majorant for every point of the strip, not just one
-- pointwise convergent series. This supplies the classical M-test.
theorem uniform_absolute_majorant {ι : Type*} (H : ExpRemainder)
    (G : CosetGeometry ι) (L : ClassicalCosetRules ι) (σ : CompactIntegral)
    (j : ℤ) (X δ Y : ℝ) (hδ : 0 < δ) :
    ∃ b : ι → ℝ, Summable b ∧ ∀ t : Torus, |t.x| ≤ X → δ ≤ t.y → t.y ≤ Y →
      ∀ i, ‖cosetTerm G σ j t i‖ ≤ b i :=
  ⟨compactMajor G σ X δ Y,compact_major_summable G L σ X δ Y,
    fun t hx hy hY i => coset_term_majorized H G σ j t i X δ Y hδ hx hy hY⟩

theorem coset_abs_summable {ι : Type*} (H : ExpRemainder)
    (G : CosetGeometry ι) (L : ClassicalCosetRules ι) (σ : CompactIntegral)
    (j : ℤ) (t : Torus) : Summable (fun i => ‖cosetTerm G σ j t i‖) := by
  obtain ⟨b,hb,hmajor⟩ := uniform_absolute_majorant H G L σ j |t.x| t.y t.y t.hy
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hmajor t le_rfl le_rfl le_rfl) hb

theorem coset_summable {ι : Type*} (H : ExpRemainder)
    (G : CosetGeometry ι) (L : ClassicalCosetRules ι) (σ : CompactIntegral)
    (j : ℤ) (t : Torus) : Summable (cosetTerm G σ j t) :=
  Summable.of_norm_bounded _ (coset_abs_summable H G L σ j t) (fun _ => le_rfl)

-- Coset right multiplication supplies a permutation and an integral
-- translation of each representative. Encode the classical phase fact
-- as the explicit equality of the unit spin phases, not an equality
-- of completed sums. The height and phase equalities imply equality
-- of the actual seed summands.
theorem term_reindex {ι : Type*} (G : CosetGeometry ι) (σ : CompactIntegral)
    (j : ℤ) (t t' : Torus) (e : ι ≃ ι)
    (hh : ∀ i, (G.image i t').y=(G.image (e i) t).y)
    (hp : ∀ i, rowPhase (G.image i t') j=rowPhase (G.image (e i) t) j) :
    ∀ i, cosetTerm G σ j t' i=cosetTerm G σ j t (e i) := by
  intro i
  unfold cosetTerm rowTerm
  rw [hh i,hp i]

theorem poincare_invariant {ι : Type*} (H : ExpRemainder)
    (G : CosetGeometry ι) (L : ClassicalCosetRules ι) (σ : CompactIntegral)
    (j : ℤ) (t t' : Torus) (e : ι ≃ ι)
    (hh : ∀ i, (G.image i t').y=(G.image (e i) t).y)
    (hp : ∀ i, rowPhase (G.image i t') j=rowPhase (G.image (e i) t) j) :
    poincare G σ j t'=poincare G σ j t := by
  unfold poincare
  calc
    _ = ∑' i, cosetTerm G σ j t (e i) :=
      tsum_congr (term_reindex G σ j t t' e hh hp)
    _ = _ := L.permutation_sum e _ (coset_summable H G L σ j t)

theorem balanced_poincare_original {ι : Type*} (G : CosetGeometry ι)
    (σ : CompactIntegral) (hb : Balanced σ) (j : ℤ) (t : Torus) :
    poincare G σ j t =
      ∑' i, ((Real.sqrt (G.image i t).y*σ.eval (expReading (G.image i t).y) : ℝ) : ℂ)*
        rowPhase (G.image i t) j := by
  unfold poincare cosetTerm
  exact tsum_congr (fun i => rowTerm_unsubtracted σ hb j (G.image i t))


end
end Wariorge.BalancedPoincare

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open Wariorge.CellMeasure Wariorge.CellResponse Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.BalancedPoincare Wariorge.SpinfulSpectralTests

theorem tp10_quantile_poincare_convergence {ι : Type*}
    (H : ExpRemainder) (G : CosetGeometry ι) (L : ClassicalCosetRules ι)
    (P : HalfLineDensity) (hr : ReciprocalLocal P) (n : ℕ) (j : ℤ) :
    ∃ σ : CompactIntegral, Balanced σ ∧
      (∀ f : ℝ → ℝ, σ.eval f = signedIntegral (cellSigned (quantileCell P hr n)) f) ∧
      (∀ t : Torus, Summable (fun i => ‖cosetTerm G σ j t i‖)) ∧
      (∀ t : Torus, Summable (cosetTerm G σ j t)) := by
  obtain ⟨σ,hb,he⟩ := tp10_quantile_compact_restoration_input P hr n
  exact ⟨σ,hb,he,fun t => coset_abs_summable H G L σ j t,
    fun t => coset_summable H G L σ j t⟩

end
end WP14.Terminal

namespace Wariorge.BalancedPoincare
noncomputable section

theorem tp10_exp_remainder_proved : ExpRemainder := by
  intro r
  by_cases hr : 0 ≤ r
  · have he : 1 ≤ Real.exp r := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hr
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-r)) (Real.exp_pos r).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    rw [abs_of_nonneg (sub_nonneg.mpr he), abs_of_nonneg hr]
    linarith
  · have hn : r ≤ 0 := le_of_not_ge hr
    have he : Real.exp r ≤ 1 := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hn
    have h := Real.add_one_le_exp r
    have h1 : 1 ≤ Real.exp (-r) := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (neg_nonneg.mpr hn)
    rw [abs_of_nonpos (sub_nonpos.mpr he), abs_of_nonpos hn]
    calc
      _ ≤ -r := by linarith
      _ ≤ (-r)*Real.exp (-r) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (neg_nonneg.mpr hn)

end
end Wariorge.BalancedPoincare

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open Wariorge.CellMeasure Wariorge.CellResponse Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.BalancedPoincare Wariorge.SpinfulSpectralTests

theorem tp10_quantile_poincare_convergence_exp {ι : Type*}
    (G : CosetGeometry ι) (L : ClassicalCosetRules ι)
    (P : HalfLineDensity) (hr : ReciprocalLocal P) (n : ℕ) (j : ℤ) :
    ∃ σ : CompactIntegral, Balanced σ ∧
      (∀ f : ℝ → ℝ, σ.eval f = signedIntegral (cellSigned (quantileCell P hr n)) f) ∧
      (∀ t : Torus, Summable (fun i => ‖cosetTerm G σ j t i‖)) ∧
      (∀ t : Torus, Summable (cosetTerm G σ j t)) :=
  tp10_quantile_poincare_convergence tp10_exp_remainder_proved G L P hr n j

end
end WP14.Terminal

namespace Wariorge.BalancedPoincare
noncomputable section

def tp10_axisMajor (n : ℤ) : ℝ := (1 + |(n : ℝ)|) ^ (-(3/2 : ℝ))

theorem tp10_axisMajor_summable : Summable tp10_axisMajor := by
  have h := (Real.summable_one_div_nat_add_rpow 1 (3/2)).2 (by norm_num)
  have hn (n : ℕ) : tp10_axisMajor (n : ℤ) = 1 / |(n : ℝ)+1| ^ (3/2 : ℝ) := by
    unfold tp10_axisMajor
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)+1), Real.rpow_neg (by positivity : 0 ≤ 1+(n : ℝ)), one_div, add_comm]
  apply Summable.of_nat_of_neg
  · exact h.congr (fun n => (hn n).symm)
  · apply h.congr
    intro n
    rw [← hn n]
    simp [tp10_axisMajor]

set_option maxHeartbeats 2000000 in
theorem tp10_product_major_summable :
    Summable (fun r : ℤ × ℤ => tp10_axisMajor r.1 * tp10_axisMajor r.2) := by
  have hn (n : ℤ) : 0 ≤ tp10_axisMajor n := by unfold tp10_axisMajor; positivity
  apply (summable_prod_of_nonneg (f := fun r : ℤ × ℤ => tp10_axisMajor r.1 * tp10_axisMajor r.2) (fun r => mul_nonneg (hn r.1) (hn r.2))).2
  refine ⟨fun x => tp10_axisMajor_summable.mul_left (tp10_axisMajor x), ?_⟩
  simp_rw [tsum_mul_left]
  exact tp10_axisMajor_summable.mul_right _

theorem tp10_lattice_major_bound (r : ℤ × ℤ) :
    latticeWeight r ≤ 8 * (tp10_axisMajor r.1 * tp10_axisMajor r.2) := by
  by_cases hr : r = (0,0)
  · subst r
    simp [latticeWeight, rowSquare, tp10_axisMajor]
  have hq := rowSquare_ge_one r hr
  have hq0 : 0 ≤ rowSquare r := by linarith
  have hs := Real.sq_sqrt hq0
  have hs1 : 1 ≤ Real.sqrt (rowSquare r) := by
    simpa using Real.sqrt_le_sqrt hq
  have h1 : |(r.1 : ℝ)| ≤ Real.sqrt (rowSquare r) := by
    have ha := sq_abs (r.1 : ℝ)
    have hb : (r.1 : ℝ)^2 ≤ rowSquare r := by unfold rowSquare; linarith [sq_nonneg (r.2 : ℝ)]
    nlinarith [abs_nonneg (r.1 : ℝ), Real.sqrt_nonneg (rowSquare r)]
  have h2 : |(r.2 : ℝ)| ≤ Real.sqrt (rowSquare r) := by
    have ha := sq_abs (r.2 : ℝ)
    have hb : (r.2 : ℝ)^2 ≤ rowSquare r := by unfold rowSquare; linarith [sq_nonneg (r.1 : ℝ)]
    nlinarith [abs_nonneg (r.2 : ℝ), Real.sqrt_nonneg (rowSquare r)]
  have hm : (1+|(r.1 : ℝ)|)*(1+|(r.2 : ℝ)|) ≤ 4*rowSquare r := by
    calc
      _ ≤ (2*Real.sqrt (rowSquare r))*(2*Real.sqrt (rowSquare r)) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ = _ := by nlinarith
  have hh := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (1+|(r.1 : ℝ)|)*(1+|(r.2 : ℝ)|)) hm (by norm_num : -(3/2 : ℝ) ≤ 0)
  rw [Real.mul_rpow (by norm_num : 0 ≤ (4:ℝ)) hq0,
    Real.mul_rpow (by positivity : 0 ≤ 1+|(r.1 : ℝ)|) (by positivity : 0 ≤ 1+|(r.2 : ℝ)|)] at hh
  have hfour : (4:ℝ) ^ (-(3/2 : ℝ)) = 1/8 := by
    rw [Real.rpow_neg (by norm_num : 0 ≤ (4:ℝ)), Real.rpow_div_two_eq_sqrt 3 (by norm_num : 0 ≤ (4:ℝ))]
    have hs4 : Real.sqrt (4:ℝ) = 2 := by
      have h := Real.sq_sqrt (by norm_num : 0 ≤ (4:ℝ))
      nlinarith [Real.sqrt_nonneg (4:ℝ)]
    rw [hs4]
    norm_num [show (3:ℝ) = (3:ℕ) by norm_num, Real.rpow_natCast]
  rw [hfour] at hh
  unfold tp10_axisMajor
  have he : latticeWeight r = rowSquare r ^ (-(3/2 : ℝ)) := by
    unfold latticeWeight
    rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq0,
      ← Real.rpow_neg hq0]
    congr 1
    norm_num
  change latticeWeight r ≤ _
  rw [he]
  linarith

theorem tp10_lattice_summable : Summable latticeWeight := by
  exact Summable.of_nonneg_of_le (fun r => by unfold latticeWeight; positivity)
    tp10_lattice_major_bound (tp10_product_major_summable.mul_left 8)

end
end Wariorge.BalancedPoincare

namespace Wariorge.BalancedPoincare
noncomputable section

theorem tp10_classical_coset_rules (ι : Type*) : ClassicalCosetRules ι := by
  refine ⟨tp10_lattice_summable, ?_, ?_⟩
  · intro r hr
    exact tp10_lattice_summable.comp_injective hr
  · intro e f hf
    exact e.tsum_eq f

end
end Wariorge.BalancedPoincare

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open Wariorge.CellMeasure Wariorge.CellResponse Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.BalancedPoincare Wariorge.SpinfulSpectralTests

theorem tp10_quantile_poincare_convergence_coset {ι : Type*}
    (G : CosetGeometry ι)
    (P : HalfLineDensity) (hr : ReciprocalLocal P) (n : ℕ) (j : ℤ) :
    ∃ σ : CompactIntegral, Balanced σ ∧
      (∀ f : ℝ → ℝ, σ.eval f = signedIntegral (cellSigned (quantileCell P hr n)) f) ∧
      (∀ t : Torus, Summable (fun i => ‖cosetTerm G σ j t i‖)) ∧
      (∀ t : Torus, Summable (cosetTerm G σ j t)) :=
  tp10_quantile_poincare_convergence_exp G (tp10_classical_coset_rules ι) P hr n j

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open Wariorge.CellMeasure Wariorge.CellResponse Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.BalancedPoincare Wariorge.SpinfulSpectralTests

def tp10_physical_energy (j : ℤ) (u : ℝ) : ℝ := |(j : ℝ)| + u^2

theorem tp10_physical_energy_cont (j : ℤ) : Continuous (tp10_physical_energy j) := by
  unfold tp10_physical_energy
  fun_prop

def tp10_energy_atom (P : HalfLineDensity) (hr : ReciprocalLocal P) (n : ℕ) (j : ℤ) :
    Measure ℝ := Measure.map (tp10_physical_energy j) (Measure.dirac (barycenter P hr n))

def tp10_energy_removed (P : HalfLineDensity) (hr : ReciprocalLocal P) (n : ℕ) (j : ℤ) :
    Measure ℝ := Measure.map (tp10_physical_energy j) (quantileCell P hr n).measure

theorem tp10_energy_defect_pairing (P : HalfLineDensity) (hr : ReciprocalLocal P)
    (n : ℕ) (j : ℤ) (f : ℝ → ℝ) (hf : Continuous f) :
    signedEval (tp10_energy_atom P hr n j) (tp10_energy_removed P hr n j) f =
      signedIntegral (cellSigned (quantileCell P hr n)) (fun u => f (tp10_physical_energy j u)) := by
  obtain ⟨hm, hz, hi, he⟩ := tp10_quantile_balanced_pair P hr n
  unfold signedEval tp10_energy_atom tp10_energy_removed
  rw [integral_map (tp10_physical_energy_cont j).measurable.aemeasurable hf.aestronglyMeasurable,
      integral_map (tp10_physical_energy_cont j).measurable.aemeasurable hf.aestronglyMeasurable]
  exact (he _).symm

theorem tp10_energy_defect_balanced (P : HalfLineDensity) (hr : ReciprocalLocal P)
    (n : ℕ) (j : ℤ) :
    (tp10_energy_atom P hr n j).real univ = (tp10_energy_removed P hr n j).real univ := by
  obtain ⟨hm, hz, hi, he⟩ := tp10_quantile_balanced_pair P hr n
  unfold tp10_energy_atom tp10_energy_removed Measure.real
  rw [Measure.map_apply (tp10_physical_energy_cont j).measurable MeasurableSet.univ,
      Measure.map_apply (tp10_physical_energy_cont j).measurable MeasurableSet.univ]
  simpa only [preimage_univ, Measure.real] using hm

theorem tp10_energy_defect_thermal (P : HalfLineDensity) (hr : ReciprocalLocal P)
    (n : ℕ) (j : ℤ) (y : ℝ) :
    signedEval (tp10_energy_atom P hr n j) (tp10_energy_removed P hr n j) (expReading y) =
      signedIntegral (cellSigned (quantileCell P hr n))
        (fun u => Real.exp (-2*Real.pi*y*(|(j : ℝ)|+u^2))) :=
  tp10_energy_defect_pairing P hr n j (expReading y) (exp_reading_cont y)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open Wariorge.CellMeasure Wariorge.CellResponse Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.BalancedPoincare Wariorge.SpinfulSpectralTests

theorem tp10_energy_map_support (p : Measure ℝ) (j : ℤ) (Z : ℝ)
    (hZ : 0 ≤ Z) (hp : ∀ᵐ u ∂p, |u| ≤ Z) :
    ∀ᵐ E ∂Measure.map (tp10_physical_energy j) p, |E| ≤ |(j : ℝ)| + Z^2 := by
  apply (ae_map_iff (tp10_physical_energy_cont j).measurable.aemeasurable
    (measurableSet_le measurable_id.abs measurable_const)).2
  filter_upwards [hp] with u hu
  change |tp10_physical_energy j u| ≤ |(j : ℝ)| + Z^2
  unfold tp10_physical_energy
  rw [abs_of_nonneg (by positivity : 0 ≤ |(j : ℝ)| + u^2)]
  have h := abs_le.mp hu
  have hsum : 0 ≤ Z + u := by linarith [h.1]
  nlinarith [mul_nonneg (sub_nonneg.mpr h.2) hsum]

theorem tp10_energy_compact_convergence {ι : Type*} (G : CosetGeometry ι)
    (P : HalfLineDensity) (hr : ReciprocalLocal P) (n : ℕ) (j : ℤ) :
    ∃ σ : CompactIntegral, Balanced σ ∧
      (∀ f : ℝ → ℝ, Continuous f →
        σ.eval f = signedIntegral (cellSigned (quantileCell P hr n))
          (fun u => f (tp10_physical_energy j u))) ∧
      (∀ t : Torus, Summable (fun i => ‖cosetTerm G σ j t i‖)) ∧
      (∀ t : Torus, Summable (cosetTerm G σ j t)) := by
  obtain ⟨hm, ⟨Z,hZ,hp,hq⟩, hi, he⟩ := tp10_quantile_balanced_pair P hr n
  let p := tp10_energy_atom P hr n j
  let q := tp10_energy_removed P hr n j
  haveI : IsFiniteMeasure p := by dsimp [p, tp10_energy_atom]; infer_instance
  haveI : IsFiniteMeasure q := by dsimp [q, tp10_energy_removed]; infer_instance
  let B := |(j : ℝ)| + Z^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hp' : ∀ᵐ E ∂p, |E| ≤ B := tp10_energy_map_support _ j Z hZ hp
  have hq' : ∀ᵐ E ∂q, |E| ≤ B := tp10_energy_map_support _ j Z hZ hq
  have hi' : ∀ f : ℝ → ℝ, Continuous f → Integrable f p ∧ Integrable f q := by
    intro f hf
    have hh := hi (fun u => f (tp10_physical_energy j u)) (hf.comp (tp10_physical_energy_cont j))
    constructor
    · exact (integrable_map_measure hf.aestronglyMeasurable
        (tp10_physical_energy_cont j).measurable.aemeasurable).2 hh.1
    · exact (integrable_map_measure hf.aestronglyMeasurable
        (tp10_physical_energy_cont j).measurable.aemeasurable).2 hh.2
  let σ := fromMeasures p q B hB hp' hq' hi'
  have hb : Balanced σ := equal_mass_balanced p q B hB hp' hq' hi'
    (tp10_energy_defect_balanced P hr n j)
  refine ⟨σ,hb,?_,?_,?_⟩
  · intro f hf
    exact tp10_energy_defect_pairing P hr n j f hf
  · intro t
    exact coset_abs_summable tp10_exp_remainder_proved G (tp10_classical_coset_rules ι) σ j t
  · intro t
    exact coset_summable tp10_exp_remainder_proved G (tp10_classical_coset_rules ι) σ j t

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

-- Proposition 2.1: fixed point, sharp perturbation bound, discrete atoms.
-- The fixed point principle is granted only on the certified domain.
theorem proposition_2_1_fixedpoint
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (schauder : let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) → ∃ f, T f = f) :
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
        (z.1 : ℝ) z.2 ≤ R}.Finite) := by
  dsimp only
  let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
  let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
  let D := normalizedInputs μ ha P
  let A := band D
  obtain ⟨T,f,hT,hf,hcancel⟩ := tp10_common_fixedpoint P
    (fun j => |(j : ℝ)|) 1 hw hs K hb schauder
  refine ⟨T,f,hT,hf,hcancel,?_,?_,?_,?_⟩
  · intro j
    filter_upwards [hcancel j, P.positive j,
      exact_budget D K j] with u hc hp he
    have hh := (Wariorge.ResponseContinuityAssembly.signed_sum_abs_bound _ (he f).1).trans (he f).2
    have hr : (A.p f j).p u - P.p0 j u =
      P.W j u * responseFunction μ D K f (j,u) := by linarith
    rw [hr, abs_mul, abs_of_nonneg hp.1.le, mul_comm (P.W j u)]
    exact mul_le_mul_of_nonneg_right hh hp.1.le
  · exact tp10_atom_positive _ f
  · exact tp10_atom_injective _ f
  · exact tp09_integer_spin_bounded_atoms _ f

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

-- Proposition 2.1: fixed point, sharp perturbation bound, discrete atoms.
-- The fixed point principle is granted only on the certified domain.
set_option maxHeartbeats 4000000 in
theorem proposition_2_1_thermal
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hq : ∀ b : ℝ, 0 < b → ∀ j : ℤ, IntegrableOn
      (fun u => (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2))) (Ici 0) volume)
    (ht : ∀ b : ℝ, 0 < b → Summable (fun j : ℤ =>
      ∫ u in Ioi (0 : ℝ), (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2)) ∂volume))
    (schauder : let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) → ∃ f, T f = f) :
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
        atomWeight A f (fun j => (j : ℝ)) b z.1 z.2)) := by
  dsimp only
  let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
  let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
  let D := normalizedInputs μ ha P
  let A := band D
  obtain ⟨T,f,hT,hf,hc,hbound,hpos,hinj,hfin⟩ :=
    proposition_2_1_fixedpoint P K hw hs hb schauder
  refine ⟨T,f,hT,hf,hc,hbound,hpos,hinj,hfin,?_⟩
  intro b hbp
  have hhalf : 0 < b/2 := by linarith
  have hq' : ∀ j, IntegrableOn (fun u => A.q j u *
      Real.exp (-(b/2)*(|((j : ℤ) : ℝ)|+u^2))) (Ici 0) volume :=
    hq (b/2) hhalf
  have ht' : Summable (thermalEnvelope A (fun j : ℤ => (j : ℝ)) (b/2)) :=
    ht (b/2) hhalf
  exact (atoms_global_thermal A f (fun j : ℤ => (j : ℝ)) b hbp.le hq' ht').1

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03
set_option maxHeartbeats 4000000 in
theorem proposition_2_1_signed
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hq : ∀ b : ℝ, 0 < b → ∀ j : ℤ, IntegrableOn
      (fun u => (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2))) (Ici 0) volume)
    (ht : ∀ b : ℝ, 0 < b → Summable (fun j : ℤ =>
      ∫ u in Ioi (0 : ℝ), (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2)) ∂volume))
    (seed : ℤ → Measure ℝ)
    (schauder : let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) → ∃ f, T f = f) :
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
      (∀ (b : ℝ), 0 < b → ∀ (k : ℤ → ℝ → ℝ),
        (∀ j, Measurable (k j)) →
        (∀ j u, 0 ≤ u → |k j u| ≤ Real.exp (-b*(|(j : ℝ)|+u^2))) →
        Summable (fun j => ∫ u, k j u ∂seed j) →
        let F : ℤ → ℝ := fun j => ∫ u, k j u ∂seed j
        let B : ℤ → ℝ := fun j => ∫ u, P.p0 j u * k j u ∂μh
        let a : ℤ × ℕ → ℝ := fun z => k z.1 (barycenter (A.p f z.1) (A.local_rec f z.1) z.2)
        let d : ℤ × ℕ → ℝ := fun z => ∫ u, k z.1 u ∂(quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure
        let C : ℤ × (ℤ × ℕ) → ℝ := fun z => ∫ u, P.W z.1 u * k z.1 u *
          term A (positiveWrapper K) f z.1 u z.2 ∂μh
        (tsum (fun j => F j + tsum (fun n : ℕ => a (j,n)))) =
          tsum (fun j => F j + B j) + tsum (tp10_balanced_contribution a d C)) := by
  dsimp only
  let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
  let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
  let D := normalizedInputs μ ha P
  let A := band D
  obtain ⟨T,f,hT,hf,hc,hbound,hpos,hinj,hfin,hthermal⟩ :=
    proposition_2_1_thermal P K hw hs hb hq ht schauder
  refine ⟨T,f,hT,hf,hc,hbound,hpos,hinj,hfin,hthermal,?_⟩
  intro b hbp k hk hkdom hseed
  have hhalf : 0 < b/2 := by linarith
  have ht' : Summable (thermalEnvelope A (fun j : ℤ => (j : ℝ)) b) := ht b hbp
  have hth : Summable (thermalEnvelope A (fun j : ℤ => (j : ℝ)) (b/2)) := ht (b/2) hhalf
  have hb' : (K.C/8)*(∑' i, budget A i) ≤ 1 := hb
  exact tp10_dominated_global_spectral_expansion μ ha P K T hT f hf seed
    (fun j : ℤ => (j : ℝ)) b hbp.le (hq b hbp) ht' (hq (b/2) hhalf) hth k hk hkdom hseed hb'

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03
set_option maxHeartbeats 4000000 in
theorem proposition_2_1_modular_components
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hq : ∀ b : ℝ, 0 < b → ∀ j : ℤ, IntegrableOn
      (fun u => (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2))) (Ici 0) volume)
    (ht : ∀ b : ℝ, 0 < b → Summable (fun j : ℤ =>
      ∫ u in Ioi (0 : ℝ), (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2)) ∂volume))
    (seed : ℤ → Measure ℝ)
    (schauder : let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) → ∃ f, T f = f)

    {U G : Type*} (act : G → U → U)
    (b : U → ℝ) (k : Bool → U → ℤ → ℝ → ℝ)
    (hbp : ∀ t, 0 < b t)
    (hk : ∀ e t j, Measurable (k e t j))
    (hd : ∀ e t j u, 0 ≤ u → |k e t j u| ≤ Real.exp (-b t*(|(j : ℝ)|+u^2)))
    (hseed : ∀ e t, Summable (fun j => ∫ u, k e t j u ∂seed j))
    (hbackground : ∀ e g t,
      tsum (fun j => (∫ u, k e (act g t) j u ∂seed j) + (∫ u, P.p0 j u * k e (act g t) j u ∂μh)) =
      tsum (fun j => (∫ u, k e t j u ∂seed j) + (∫ u, P.p0 j u * k e t j u ∂μh)))
    (hrestore :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
      ∀ (f : region μ) e g t,
        let Q := fun t => tsum (tp10_balanced_contribution
          (fun z : ℤ × ℕ => k e t z.1 (barycenter (A.p f z.1) (A.local_rec f z.1) z.2))
          (fun z : ℤ × ℕ => ∫ u, k e t z.1 u ∂(quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure)
          (fun z : ℤ × (ℤ × ℕ) => ∫ u, P.W z.1 u * k e t z.1 u *
            term A (positiveWrapper K) f z.1 u z.2 ∂μh))
        Q (act g t) = Q t) :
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
      (∀ e g t,
        tsum (fun j => (∫ u, k e (act g t) j u ∂seed j) +
          tsum (fun n : ℕ => k e (act g t) j (barycenter (A.p f j) (A.local_rec f j) n))) =
        tsum (fun j => (∫ u, k e t j u ∂seed j) +
          tsum (fun n : ℕ => k e t j (barycenter (A.p f j) (A.local_rec f j) n)))) := by
  dsimp only
  obtain ⟨T,f,hT,hf,hc,hbound,hpos,hinj,hfin,hthermal,hexp⟩ :=
    proposition_2_1_signed P K hw hs hb hq ht seed schauder
  refine ⟨T,f,hT,hf,hc,hbound,hpos,hinj,hfin,hthermal,?_⟩
  intro e g t
  rw [hexp (b (act g t)) (hbp _) (k e (act g t)) (hk _ _) (hd _ _) (hseed _ _),
      hexp (b t) (hbp _) (k e t) (hk _ _) (hd _ _) (hseed _ _)]
  rw [hbackground e g t]
  have hr := hrestore f e g t
  dsimp only at hr
  rw [hr]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03
set_option maxHeartbeats 4000000 in
theorem proposition_2_1_complex_components
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hq : ∀ b : ℝ, 0 < b → ∀ j : ℤ, IntegrableOn
      (fun u => (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2))) (Ici 0) volume)
    (ht : ∀ b : ℝ, 0 < b → Summable (fun j : ℤ =>
      ∫ u in Ioi (0 : ℝ), (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2)) ∂volume))
    (seed : ℤ → Measure ℝ)
    (schauder : let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) → ∃ f, T f = f)

    {U G : Type*} (act : G → U → U)
    (b : U → ℝ) (k : Bool → U → ℤ → ℝ → ℝ)
    (hbp : ∀ t, 0 < b t)
    (hk : ∀ e t j, Measurable (k e t j))
    (hd : ∀ e t j u, 0 ≤ u → |k e t j u| ≤ Real.exp (-b t*(|(j : ℝ)|+u^2)))
    (hseed : ∀ e t, Summable (fun j => ∫ u, k e t j u ∂seed j))
    (hbackground : ∀ e g t,
      tsum (fun j => (∫ u, k e (act g t) j u ∂seed j) + (∫ u, P.p0 j u * k e (act g t) j u ∂μh)) =
      tsum (fun j => (∫ u, k e t j u ∂seed j) + (∫ u, P.p0 j u * k e t j u ∂μh)))
    (hrestore :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
      ∀ (f : region μ) e g t,
        let Q := fun t => tsum (tp10_balanced_contribution
          (fun z : ℤ × ℕ => k e t z.1 (barycenter (A.p f z.1) (A.local_rec f z.1) z.2))
          (fun z : ℤ × ℕ => ∫ u, k e t z.1 u ∂(quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure)
          (fun z : ℤ × (ℤ × ℕ) => ∫ u, P.W z.1 u * k e t z.1 u *
            term A (positiveWrapper K) f z.1 u z.2 ∂μh))
        Q (act g t) = Q t) :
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
      (∀ g t,
        let Z := fun t => Complex.mk
          (tsum (fun j => (∫ u, k false t j u ∂seed j) +
            tsum (fun n : ℕ => k false t j (barycenter (A.p f j) (A.local_rec f j) n))))
          (tsum (fun j => (∫ u, k true t j u ∂seed j) +
            tsum (fun n : ℕ => k true t j (barycenter (A.p f j) (A.local_rec f j) n))))
        Z (act g t) = Z t) := by
  dsimp only
  obtain ⟨T,f,hT,hf,hc,hbound,hpos,hinj,hfin,hthermal,hinv⟩ :=
    proposition_2_1_modular_components P K hw hs hb hq ht seed schauder
      act b k hbp hk hd hseed hbackground hrestore
  refine ⟨T,f,hT,hf,hc,hbound,hpos,hinj,hfin,hthermal,?_⟩
  intro g t
  exact congrArg₂ Complex.mk (hinv false g t) (hinv true g t)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03
def tp12_partition_probe (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) (j : ℤ) (u : ℝ) : ℝ :=
  Real.exp (-(2 * Real.pi * t.val.2) * (|(j : ℝ)| + u^2)) *
    (if e then Real.sin (2 * Real.pi * (j : ℝ) * t.val.1)
     else Real.cos (2 * Real.pi * (j : ℝ) * t.val.1))

theorem tp12_partition_probe_measurable (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) (j : ℤ) :
    Measurable (tp12_partition_probe e t j) := by
  unfold tp12_partition_probe
  fun_prop

theorem tp12_partition_probe_bound (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) (j : ℤ) (u : ℝ) :
    |tp12_partition_probe e t j u| ≤ Real.exp (-(2 * Real.pi * t.val.2) * (|(j : ℝ)| + u^2)) := by
  unfold tp12_partition_probe
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hh : |(if e then Real.sin (2 * Real.pi * (j : ℝ) * t.val.1)
     else Real.cos (2 * Real.pi * (j : ℝ) * t.val.1))| ≤ 1 := by
    cases e <;> simp [Real.abs_sin_le_one, Real.abs_cos_le_one]
  nlinarith [Real.exp_pos (-(2 * Real.pi * t.val.2) * (|(j : ℝ)| + u^2))]

set_option maxHeartbeats 4000000 in
theorem proposition_2_1_physical_partition
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hq : ∀ b : ℝ, 0 < b → ∀ j : ℤ, IntegrableOn
      (fun u => (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2))) (Ici 0) volume)
    (ht : ∀ b : ℝ, 0 < b → Summable (fun j : ℤ =>
      ∫ u in Ioi (0 : ℝ), (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2)) ∂volume))
    (seed : ℤ → Measure ℝ)
    (schauder : let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) → ∃ f, T f = f)

    {G : Type*} (act : G → {t : ℝ × ℝ // 0 < t.2} → {t : ℝ × ℝ // 0 < t.2})
    (hseed : ∀ e t, Summable (fun j => ∫ u, tp12_partition_probe e t j u ∂seed j))
    (hbackground : ∀ e g t,
      tsum (fun j => (∫ u, tp12_partition_probe e (act g t) j u ∂seed j) + (∫ u, P.p0 j u * tp12_partition_probe e (act g t) j u ∂μh)) =
      tsum (fun j => (∫ u, tp12_partition_probe e t j u ∂seed j) + (∫ u, P.p0 j u * tp12_partition_probe e t j u ∂μh)))
    (hrestore :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
      ∀ (f : region μ) e g t,
        let Q := fun t => tsum (tp10_balanced_contribution
          (fun z : ℤ × ℕ => tp12_partition_probe e t z.1 (barycenter (A.p f z.1) (A.local_rec f z.1) z.2))
          (fun z : ℤ × ℕ => ∫ u, tp12_partition_probe e t z.1 u ∂(quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure)
          (fun z : ℤ × (ℤ × ℕ) => ∫ u, P.W z.1 u * tp12_partition_probe e t z.1 u *
            term A (positiveWrapper K) f z.1 u z.2 ∂μh))
        Q (act g t) = Q t) :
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
      (∀ g t,
        let Z := fun t => Complex.mk
          (tsum (fun j => (∫ u, tp12_partition_probe false t j u ∂seed j) +
            tsum (fun n : ℕ => tp12_partition_probe false t j (barycenter (A.p f j) (A.local_rec f j) n))))
          (tsum (fun j => (∫ u, tp12_partition_probe true t j u ∂seed j) +
            tsum (fun n : ℕ => tp12_partition_probe true t j (barycenter (A.p f j) (A.local_rec f j) n))))
        Z (act g t) = Z t) := by
  exact proposition_2_1_complex_components P K hw hs hb hq ht seed schauder
    act (fun t => 2 * Real.pi * t.val.2) tp12_partition_probe
    (fun t => mul_pos (mul_pos (by norm_num) Real.pi_pos) t.property)
    tp12_partition_probe_measurable
    (fun e t j u _ => tp12_partition_probe_bound e t j u)
    hseed hbackground hrestore

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03
set_option maxHeartbeats 4000000 in
theorem proposition_2_1_cellwise_restoration
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hq : ∀ b : ℝ, 0 < b → ∀ j : ℤ, IntegrableOn
      (fun u => (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2))) (Ici 0) volume)
    (ht : ∀ b : ℝ, 0 < b → Summable (fun j : ℤ =>
      ∫ u in Ioi (0 : ℝ), (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2)) ∂volume))
    (seed : ℤ → Measure ℝ)
    (schauder : let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) → ∃ f, T f = f)

    {G : Type*} (act : G → {t : ℝ × ℝ // 0 < t.2} → {t : ℝ × ℝ // 0 < t.2})
    (hseed : ∀ e t, Summable (fun j => ∫ u, tp12_partition_probe e t j u ∂seed j))
    (hbackground : ∀ e g t,
      tsum (fun j => (∫ u, tp12_partition_probe e (act g t) j u ∂seed j) + (∫ u, P.p0 j u * tp12_partition_probe e (act g t) j u ∂μh)) =
      tsum (fun j => (∫ u, tp12_partition_probe e t j u ∂seed j) + (∫ u, P.p0 j u * tp12_partition_probe e t j u ∂μh)))
    (hrestore :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
      ∀ (f : region μ) e g t (z : ℤ × ℕ),
        let Q := fun t => tp10_balanced_contribution
          (fun z : ℤ × ℕ => tp12_partition_probe e t z.1 (barycenter (A.p f z.1) (A.local_rec f z.1) z.2))
          (fun z : ℤ × ℕ => ∫ u, tp12_partition_probe e t z.1 u ∂(quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure)
          (fun z : ℤ × (ℤ × ℕ) => ∫ u, P.W z.1 u * tp12_partition_probe e t z.1 u *
            term A (positiveWrapper K) f z.1 u z.2 ∂μh) z
        Q (act g t) = Q t) :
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
      (∀ g t,
        let Z := fun t => Complex.mk
          (tsum (fun j => (∫ u, tp12_partition_probe false t j u ∂seed j) +
            tsum (fun n : ℕ => tp12_partition_probe false t j (barycenter (A.p f j) (A.local_rec f j) n))))
          (tsum (fun j => (∫ u, tp12_partition_probe true t j u ∂seed j) +
            tsum (fun n : ℕ => tp12_partition_probe true t j (barycenter (A.p f j) (A.local_rec f j) n))))
        Z (act g t) = Z t) := by
  apply proposition_2_1_physical_partition P K hw hs hb hq ht seed schauder act hseed hbackground
  try dsimp only
  intro f e g t
  try dsimp only
  apply tsum_congr
  intro z
  exact hrestore f e g t z

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03
set_option maxHeartbeats 4000000 in
theorem proposition_2_1_physical_normalized
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hq : ∀ b : ℝ, 0 < b → ∀ j : ℤ, IntegrableOn
      (fun u => (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2))) (Ici 0) volume)
    (ht : ∀ b : ℝ, 0 < b → Summable (fun j : ℤ =>
      ∫ u in Ioi (0 : ℝ), (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2)) ∂volume))
    (seed : ℤ → Measure ℝ)
    (schauder : let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) → ∃ f, T f = f)

    {G : Type*} (act : G → {t : ℝ × ℝ // 0 < t.2} → {t : ℝ × ℝ // 0 < t.2})
    (hseed : ∀ e t, Summable (fun j => ∫ u, tp12_partition_probe e t j u ∂seed j))
    (hbackground : ∀ e g t,
      Real.sqrt (act g t).val.2 * tsum (fun j => (∫ u, tp12_partition_probe e (act g t) j u ∂seed j) + (∫ u, P.p0 j u * tp12_partition_probe e (act g t) j u ∂μh)) =
      Real.sqrt t.val.2 * tsum (fun j => (∫ u, tp12_partition_probe e t j u ∂seed j) + (∫ u, P.p0 j u * tp12_partition_probe e t j u ∂μh)))
    (hrestore :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
      ∀ (f : region μ) e g t,
        let Q := fun t => tsum (tp10_balanced_contribution
          (fun z : ℤ × ℕ => tp12_partition_probe e t z.1 (barycenter (A.p f z.1) (A.local_rec f z.1) z.2))
          (fun z : ℤ × ℕ => ∫ u, tp12_partition_probe e t z.1 u ∂(quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure)
          (fun z : ℤ × (ℤ × ℕ) => ∫ u, P.W z.1 u * tp12_partition_probe e t z.1 u *
            term A (positiveWrapper K) f z.1 u z.2 ∂μh))
        Real.sqrt (act g t).val.2 * Q (act g t) = Real.sqrt t.val.2 * Q t) :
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
      (∀ g t,
        let Z := fun t => Complex.mk
          (Real.sqrt t.val.2 * tsum (fun j => (∫ u, tp12_partition_probe false t j u ∂seed j) +
            tsum (fun n : ℕ => tp12_partition_probe false t j (barycenter (A.p f j) (A.local_rec f j) n))))
          (Real.sqrt t.val.2 * tsum (fun j => (∫ u, tp12_partition_probe true t j u ∂seed j) +
            tsum (fun n : ℕ => tp12_partition_probe true t j (barycenter (A.p f j) (A.local_rec f j) n))))
        Z (act g t) = Z t) := by
  dsimp only
  let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
  let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
    tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
  let D := normalizedInputs μ ha P
  let A := band D
  obtain ⟨T,f,hT,hf,hc,hbound,hpos,hinj,hfin,hthermal,hexp⟩ :=
    proposition_2_1_signed P K hw hs hb hq ht seed schauder
  refine ⟨T,f,hT,hf,hc,hbound,hpos,hinj,hfin,hthermal,?_⟩
  have hExp (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) :
      (tsum (fun j => (∫ u, tp12_partition_probe e t j u ∂seed j) +
        tsum (fun n : ℕ => tp12_partition_probe e t j
          (barycenter (A.p f j) (A.local_rec f j) n)))) =
        tsum (fun j => (∫ u, tp12_partition_probe e t j u ∂seed j) +
          (∫ u, P.p0 j u * tp12_partition_probe e t j u ∂μh)) +
        tsum (tp10_balanced_contribution
          (fun z : ℤ × ℕ => tp12_partition_probe e t z.1
            (barycenter (A.p f z.1) (A.local_rec f z.1) z.2))
          (fun z : ℤ × ℕ => ∫ u, tp12_partition_probe e t z.1 u ∂
            (quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure)
          (fun z : ℤ × (ℤ × ℕ) => ∫ u, P.W z.1 u *
            tp12_partition_probe e t z.1 u *
            term A (positiveWrapper K) f z.1 u z.2 ∂μh)) := by
    exact hexp (2 * Real.pi * t.val.2)
      (mul_pos (mul_pos (by norm_num) Real.pi_pos) t.property)
      (tp12_partition_probe e t)
      (tp12_partition_probe_measurable e t)
      (fun j u _ => tp12_partition_probe_bound e t j u)
      (hseed e t)
  have hcomponent (e : Bool) (g : G) (t : {t : ℝ × ℝ // 0 < t.2}) :
      Real.sqrt (act g t).val.2 *
        tsum (fun j => (∫ u, tp12_partition_probe e (act g t) j u ∂seed j) +
          tsum (fun n : ℕ => tp12_partition_probe e (act g t) j
            (barycenter (A.p f j) (A.local_rec f j) n))) =
      Real.sqrt t.val.2 *
        tsum (fun j => (∫ u, tp12_partition_probe e t j u ∂seed j) +
          tsum (fun n : ℕ => tp12_partition_probe e t j
            (barycenter (A.p f j) (A.local_rec f j) n))) := by
    rw [hExp e (act g t), hExp e t]
    rw [mul_add, mul_add, hbackground e g t]
    have hr := hrestore f e g t
    dsimp only at hr
    rw [hr]
  intro g t
  exact congrArg₂ Complex.mk (hcomponent false g t) (hcomponent true g t)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03
theorem tp11_row_spectral_expansion_generic
    {J : Type*} [MeasurableSpace J] [Countable J]
    (μ : Measure (J × ℝ)) (ha : RowAE μ)
    (P : NormalizedInputs J) (K : Kernels J)
    (T : region μ → region μ)
    (hT : ∀ f : region μ, (fun z => (T f).val z) =ᵐ[μ]
      responseFunction μ (normalizedInputs μ ha P) K f)
    (f : region μ) (hf : T f = f) (j : J)
    (F : ℝ) (k e : ℝ → ℝ)
    (hk : Measurable k)
    (he : Integrable e μh) (he0 : ∀ᵐ u ∂μh, 0 ≤ e u)
    (hdom : ∀ᵐ u ∂μh, |P.W j u * k u| ≤ e u)
    (hb : (K.C / 8) * (∑' i, budget (band (normalizedInputs μ ha P)) i) ≤ 1)
    (hp : Integrable (fun u => ((band (normalizedInputs μ ha P)).p f j).p u * k u) μh)
    (hp0 : Integrable (fun u => P.p0 j u * k u) μh) :
    let A := band (normalizedInputs μ ha P)
    let S := ∑' n : ℕ, k (Wariorge.QuantilePopulation.barycenter (A.p f j) (A.local_rec f j) n)
    F + S =
      F + (∫ u, P.p0 j u * k u ∂μh) + S -
      (∑' n : ℕ, ∫ u, k u ∂(quantileCell (A.p f j) (A.local_rec f j) n).measure) +
      (∑' z : J × ℕ, ∫ u, P.W j u * k u *
        term A (positiveWrapper K) f j u z ∂μh) := by
  dsimp only
  rw [tp10_removed_test_sum
    ((band (normalizedInputs μ ha P)).p f j)
    ((band (normalizedInputs μ ha P)).local_rec f j) k hp]
  rw [tp10_signed_compensation_test μ ha P K T hT f hf j k e hk he he0 hdom hb]
  have hsub :
      (∫ u, k u * (((band (normalizedInputs μ ha P)).p f j).p u -
        P.p0 j u) ∂μh) =
      (∫ u, ((band (normalizedInputs μ ha P)).p f j).p u * k u ∂μh) -
      (∫ u, P.p0 j u * k u ∂μh) := by
    calc
      _ = ∫ u, (((band (normalizedInputs μ ha P)).p f j).p u * k u -
        P.p0 j u * k u) ∂μh := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun u => by ring)
      _ = _ := integral_sub hp hp0
  rw [hsub]
  ring
theorem tp11_dominated_global_spectral_expansion_generic
    {J : Type*} [MeasurableSpace J] [Countable J]
    (μ : Measure (J × ℝ)) (ha : RowAE μ)
    (P : NormalizedInputs J) (K : Kernels J)
    (T : region μ → region μ)
    (hT : ∀ f : region μ, (fun z => (T f).val z) =ᵐ[μ]
      responseFunction μ (normalizedInputs μ ha P) K f)
    (f : region μ) (hf : T f = f)
    (F : J → ℝ) (spin : J → ℝ) (β : ℝ)
    (hβ : 0 ≤ β)
    (hq : ∀ j, IntegrableOn (fun u => (P.p0 j u + P.W j u) *
      Real.exp (-β*(|spin j|+u^2))) (Ici 0) volume)
    (hs : Summable (thermalEnvelope (band (normalizedInputs μ ha P)) spin β))
    (hqhalf : ∀ j, IntegrableOn (fun u => (P.p0 j u + P.W j u) *
      Real.exp (-(β/2)*(|spin j|+u^2))) (Ici 0) volume)
    (hshalf : Summable (thermalEnvelope (band (normalizedInputs μ ha P)) spin (β/2)))
    (k : J → ℝ → ℝ) (hk : ∀ j, Measurable (k j))
    (hkdom : ∀ j u, 0 ≤ u → |k j u| ≤ Real.exp (-β*(|spin j|+u^2)))
    (hseed : Summable F)
    (hb : (K.C / 8) * (tsum (fun i => budget (band (normalizedInputs μ ha P)) i)) ≤ 1) :
    let A := band (normalizedInputs μ ha P)
    let B : J → ℝ := fun j => ∫ u, P.p0 j u * k j u ∂μh
    let a : J × ℕ → ℝ := fun z => k z.1 (Wariorge.QuantilePopulation.barycenter
      (A.p f z.1) (A.local_rec f z.1) z.2)
    let d : J × ℕ → ℝ := fun z => ∫ u, k z.1 u ∂(quantileCell
      (A.p f z.1) (A.local_rec f z.1) z.2).measure
    let C : J × (J × ℕ) → ℝ := fun z => ∫ u, P.W z.1 u * k z.1 u *
      term A (positiveWrapper K) f z.1 u z.2 ∂μh
    (tsum (fun j => F j + tsum (fun n : ℕ => a (j,n)))) =
      tsum (fun j => F j + B j) + tsum (tp10_balanced_contribution a d C) := by
  dsimp only
  let D := normalizedInputs μ ha P
  let A := band D
  let e : J → ℝ → ℝ := fun j u => (P.p0 j u + P.W j u) * Real.exp (-β*(|spin j|+u^2))
  have he (j : J) : Integrable (e j) μh := hq j
  have he0 (j : J) : ∀ᵐ u ∂μh, 0 ≤ e j u := by
    filter_upwards [P.positive j] with u hu
    exact mul_nonneg (by linarith [hu.1,hu.2]) (Real.exp_pos _).le
  have hu0 (j : J) : ∀ᵐ u ∂μh, 0 ≤ u := ae_restrict_mem measurableSet_Ici
  have hdom (j : J) : ∀ᵐ u ∂μh, |P.W j u * k j u| ≤ e j u := by
    filter_upwards [P.positive j, hu0 j] with u hu h0
    rw [abs_mul, abs_of_nonneg hu.1.le]
    exact (mul_le_mul_of_nonneg_left (hkdom j u h0) hu.1.le).trans
      (mul_le_mul_of_nonneg_right (by linarith [hu.1,hu.2]) (Real.exp_pos _).le)
  have heq (j : J) : (∫ u, e j u ∂μh) = thermalEnvelope A spin β j := by
    unfold thermalEnvelope
    exact integral_Ici_eq_integral_Ioi
  have hes : Summable (fun j => ∫ u, e j u ∂μh) := by
    simpa only [heq] using hs
  have hp0 (j : J) : Integrable (fun u => P.p0 j u * k j u) μh := by
    apply (he j).mono' ((P.p0meas j).mul (hk j)).aestronglyMeasurable
    filter_upwards [P.positive j, hu0 j] with u hu h0
    have hp : 0 ≤ P.p0 j u := by linarith [hu.1,hu.2]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_left (hkdom j u h0) hp).trans
      (mul_le_mul_of_nonneg_right (by linarith [hu.1]) (Real.exp_pos _).le)
  have hBsabs : Summable (fun j => |∫ u, P.p0 j u * k j u ∂μh|) := by
    apply Summable.of_nonneg_of_le (fun j => abs_nonneg _) _ hes
    intro j
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono_ae (hp0 j).norm (he j)
    filter_upwards [P.positive j, hu0 j] with u hu h0
    have hp : 0 ≤ P.p0 j u := by linarith [hu.1,hu.2]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_left (hkdom j u h0) hp).trans
      (mul_le_mul_of_nonneg_right (by linarith [hu.1]) (Real.exp_pos _).le)
  have hBs : Summable (fun j => ∫ u, P.p0 j u * k j u ∂μh) := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs] using hBsabs
  have hat := tp10_spinful_atomic_test_summability D f spin β hβ hqhalf hshalf k hkdom
  have hdt := tp10_spinful_removed_test_summability D f spin β hq hs k hk hkdom
  have hp (j : J) : Integrable (fun u => (A.p f j).p u * k j u) μh := by
    apply (thermal_density_integrable A f spin β j (hq j)).mono'
      ((A.measurable_p f j).mul (hk j)).aestronglyMeasurable
    filter_upwards [A.upper_envelope f j, hu0 j] with u hu h0
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hu.1]
    exact mul_le_mul_of_nonneg_left (hkdom j u h0) hu.1
  apply tp10_global_spectral_expansion
    F
    (fun j : J => ∫ u, P.p0 j u * k j u ∂μh)
    (fun z : J × ℕ => k z.1 (Wariorge.QuantilePopulation.barycenter
      (A.p f z.1) (A.local_rec f z.1) z.2))
    (fun z : J × ℕ => ∫ u, k z.1 u ∂(quantileCell
      (A.p f z.1) (A.local_rec f z.1) z.2).measure)
    (fun z : J × (J × ℕ) => ∫ u, P.W z.1 u * k z.1 u *
      term A (positiveWrapper K) f z.1 u z.2 ∂μh)
  · exact hseed.add hBs
  · exact hat
  · exact hdt
  · exact tp10_signed_global_compensation_summable D K f P.W k e P.Wmeas hk he he0 hdom hes hb
  · intro j
    exact tp11_row_spectral_expansion_generic μ ha P K T hT f hf j (F j) (k j) (e j)
      (hk j) (he j) (he0 j) (hdom j) hb
      (hp j) (hp0 j)

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

structure TP11SignedDiscrete where
  energy : ℤ × ℕ → ℝ
  mass : ℤ × ℕ → ℝ
  thermal : ∀ b : ℝ, 0 < b →
    Summable (fun z : ℤ × ℕ => |mass z| * Real.exp (-b * energy z))

def tp11_fixed_probe (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2})
    (j : ℤ) (energy : ℝ) : ℝ :=
  Real.exp (-(2 * Real.pi * t.val.2) * energy) *
    (if e then Real.sin (2 * Real.pi * (j : ℝ) * t.val.1)
     else Real.cos (2 * Real.pi * (j : ℝ) * t.val.1))

noncomputable def tp11_fixed_signed_row (S : TP11SignedDiscrete)
    (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) (j : ℤ) : ℝ :=
  ∑' n : ℕ, S.mass (j,n) * tp11_fixed_probe e t j (S.energy (j,n))

theorem tp11_fixed_probe_bound (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2})
    (j : ℤ) (E : ℝ) :
    |tp11_fixed_probe e t j E| ≤ Real.exp (-(2 * Real.pi * t.val.2) * E) := by
  unfold tp11_fixed_probe
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hh : |(if e then Real.sin (2 * Real.pi * (j : ℝ) * t.val.1)
     else Real.cos (2 * Real.pi * (j : ℝ) * t.val.1))| ≤ 1 := by
    cases e <;> simp [Real.abs_sin_le_one, Real.abs_cos_le_one]
  nlinarith [Real.exp_pos (-(2 * Real.pi * t.val.2) * E)]

theorem tp11_fixed_signed_summable (S : TP11SignedDiscrete)
    (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) :
    Summable (fun j : ℤ => tp11_fixed_signed_row S e t j) := by
  have hb : 0 < 2 * Real.pi * t.val.2 :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) t.property
  have habs := S.thermal (2 * Real.pi * t.val.2) hb
  have hfull : Summable (fun z : ℤ × ℕ =>
      S.mass z * tp11_fixed_probe e t z.1 (S.energy z)) := by
    apply Summable.of_norm_bounded _ habs
    intro z
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (tp11_fixed_probe_bound e t z.1 (S.energy z)) (abs_nonneg _)
  simpa only [tp11_fixed_signed_row] using hfull.prod

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03
set_option maxHeartbeats 4000000 in
theorem proposition_2_1_signed_discrete_normalized
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hq : ∀ b : ℝ, 0 < b → ∀ j : ℤ, IntegrableOn
      (fun u => (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2))) (Ici 0) volume)
    (ht : ∀ b : ℝ, 0 < b → Summable (fun j : ℤ =>
      ∫ u in Ioi (0 : ℝ), (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2)) ∂volume))
    (S : TP11SignedDiscrete)
    (schauder : let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) → ∃ f, T f = f)

    {G : Type*} (act : G → {t : ℝ × ℝ // 0 < t.2} → {t : ℝ × ℝ // 0 < t.2})
    (hbackground : ∀ e g t,
      Real.sqrt (act g t).val.2 * tsum (fun j => (tp11_fixed_signed_row S e (act g t) j) + (∫ u, P.p0 j u * tp12_partition_probe e (act g t) j u ∂μh)) =
      Real.sqrt t.val.2 * tsum (fun j => (tp11_fixed_signed_row S e t j) + (∫ u, P.p0 j u * tp12_partition_probe e t j u ∂μh)))
    (hrestore :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
      ∀ (f : region μ) e g t,
        let Q := fun t => tsum (tp10_balanced_contribution
          (fun z : ℤ × ℕ => tp12_partition_probe e t z.1 (barycenter (A.p f z.1) (A.local_rec f z.1) z.2))
          (fun z : ℤ × ℕ => ∫ u, tp12_partition_probe e t z.1 u ∂(quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure)
          (fun z : ℤ × (ℤ × ℕ) => ∫ u, P.W z.1 u * tp12_partition_probe e t z.1 u *
            term A (positiveWrapper K) f z.1 u z.2 ∂μh))
        Real.sqrt (act g t).val.2 * Q (act g t) = Real.sqrt t.val.2 * Q t) :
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
      (∀ g t,
        let Z := fun t => Complex.mk
          (Real.sqrt t.val.2 * tsum (fun j => (tp11_fixed_signed_row S false t j) +
            tsum (fun n : ℕ => tp12_partition_probe false t j (barycenter (A.p f j) (A.local_rec f j) n))))
          (Real.sqrt t.val.2 * tsum (fun j => (tp11_fixed_signed_row S true t j) +
            tsum (fun n : ℕ => tp12_partition_probe true t j (barycenter (A.p f j) (A.local_rec f j) n))))
        Z (act g t) = Z t) := by
  dsimp only
  let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
  let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
    tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
  let D := normalizedInputs μ ha P
  let A := band D
  obtain ⟨T,f,hT,hf,hc,hbound,hpos,hinj,hfin,hthermal⟩ :=
    proposition_2_1_thermal P K hw hs hb hq ht schauder
  refine ⟨T,f,hT,hf,hc,hbound,hpos,hinj,hfin,hthermal,?_⟩
  have hExp (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) :
      (tsum (fun j => (tp11_fixed_signed_row S e t j) +
        tsum (fun n : ℕ => tp12_partition_probe e t j
          (barycenter (A.p f j) (A.local_rec f j) n)))) =
        tsum (fun j => (tp11_fixed_signed_row S e t j) +
          (∫ u, P.p0 j u * tp12_partition_probe e t j u ∂μh)) +
        tsum (tp10_balanced_contribution
          (fun z : ℤ × ℕ => tp12_partition_probe e t z.1
            (barycenter (A.p f z.1) (A.local_rec f z.1) z.2))
          (fun z : ℤ × ℕ => ∫ u, tp12_partition_probe e t z.1 u ∂
            (quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure)
          (fun z : ℤ × (ℤ × ℕ) => ∫ u, P.W z.1 u *
            tp12_partition_probe e t z.1 u *
            term A (positiveWrapper K) f z.1 u z.2 ∂μh)) := by
    exact tp11_dominated_global_spectral_expansion_generic μ ha P K T hT f hf
      (tp11_fixed_signed_row S e t) (fun j : ℤ => (j : ℝ))
      (2 * Real.pi * t.val.2)
      (mul_pos (mul_pos (by norm_num) Real.pi_pos) t.property).le
      (hq (2 * Real.pi * t.val.2)
        (mul_pos (mul_pos (by norm_num) Real.pi_pos) t.property))
      (ht (2 * Real.pi * t.val.2)
        (mul_pos (mul_pos (by norm_num) Real.pi_pos) t.property))
      (hq ((2 * Real.pi * t.val.2)/2)
        (half_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) t.property)))
      (ht ((2 * Real.pi * t.val.2)/2)
        (half_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) t.property)))
      (tp12_partition_probe e t)
      (tp12_partition_probe_measurable e t)
      (fun j u _ => tp12_partition_probe_bound e t j u)
      (tp11_fixed_signed_summable S e t)
      (show (K.C/8)*(∑' i, budget A i) ≤ 1 from hb)
  have hcomponent (e : Bool) (g : G) (t : {t : ℝ × ℝ // 0 < t.2}) :
      Real.sqrt (act g t).val.2 *
        tsum (fun j => (tp11_fixed_signed_row S e (act g t) j) +
          tsum (fun n : ℕ => tp12_partition_probe e (act g t) j
            (barycenter (A.p f j) (A.local_rec f j) n))) =
      Real.sqrt t.val.2 *
        tsum (fun j => (tp11_fixed_signed_row S e t j) +
          tsum (fun n : ℕ => tp12_partition_probe e t j
            (barycenter (A.p f j) (A.local_rec f j) n))) := by
    rw [hExp e (act g t), hExp e t]
    rw [mul_add, mul_add, hbackground e g t]
    have hr := hrestore f e g t
    dsimp only at hr
    rw [hr]
  intro g t
  exact congrArg₂ Complex.mk (hcomponent false g t) (hcomponent true g t)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03
set_option maxHeartbeats 4000000 in
theorem proposition_2_1_signed_discrete_cellwise_normalized
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hq : ∀ b : ℝ, 0 < b → ∀ j : ℤ, IntegrableOn
      (fun u => (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2))) (Ici 0) volume)
    (ht : ∀ b : ℝ, 0 < b → Summable (fun j : ℤ =>
      ∫ u in Ioi (0 : ℝ), (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2)) ∂volume))
    (S : TP11SignedDiscrete)
    (schauder : let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) → ∃ f, T f = f)

    {G : Type*} (act : G → {t : ℝ × ℝ // 0 < t.2} → {t : ℝ × ℝ // 0 < t.2})
    (hbackground : ∀ e g t,
      Real.sqrt (act g t).val.2 * tsum (fun j => (tp11_fixed_signed_row S e (act g t) j) + (∫ u, P.p0 j u * tp12_partition_probe e (act g t) j u ∂μh)) =
      Real.sqrt t.val.2 * tsum (fun j => (tp11_fixed_signed_row S e t j) + (∫ u, P.p0 j u * tp12_partition_probe e t j u ∂μh)))
    (hrestore :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
      ∀ (f : region μ) e g t (z : ℤ × ℕ),
        let Q := fun t => tp10_balanced_contribution
          (fun z : ℤ × ℕ => tp12_partition_probe e t z.1 (barycenter (A.p f z.1) (A.local_rec f z.1) z.2))
          (fun z : ℤ × ℕ => ∫ u, tp12_partition_probe e t z.1 u ∂(quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure)
          (fun z : ℤ × (ℤ × ℕ) => ∫ u, P.W z.1 u * tp12_partition_probe e t z.1 u *
            term A (positiveWrapper K) f z.1 u z.2 ∂μh) z
        Real.sqrt (act g t).val.2 * Q (act g t) = Real.sqrt t.val.2 * Q t) :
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
      (∀ g t,
        let Z := fun t => Complex.mk
          (Real.sqrt t.val.2 * tsum (fun j => (tp11_fixed_signed_row S false t j) +
            tsum (fun n : ℕ => tp12_partition_probe false t j (barycenter (A.p f j) (A.local_rec f j) n))))
          (Real.sqrt t.val.2 * tsum (fun j => (tp11_fixed_signed_row S true t j) +
            tsum (fun n : ℕ => tp12_partition_probe true t j (barycenter (A.p f j) (A.local_rec f j) n))))
        Z (act g t) = Z t) := by
  apply proposition_2_1_signed_discrete_normalized
    P K hw hs hb hq ht S schauder act hbackground
  dsimp only
  intro f e g t
  try dsimp only
  rw [← tsum_mul_left, ← tsum_mul_left]
  apply tsum_congr
  intro z
  exact hrestore f e g t z

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

/-!
Proposition 3.1, Step E: strict threshold exclusion for every positive
barycenter. This uses the positive barycenter conclusion of the certified
Proposition 2.1, and introduces no modular-invariance or positivity interface.
The concrete Steps A-D are not asserted here.
-/

theorem tp11_emb02_generated_twist_strict
    (a u : ℝ) (hu : 0 < u) : a < a + u ^ 2 := by
  have hs : 0 < u ^ 2 := sq_pos_of_pos hu
  linarith

theorem tp11_emb02_generated_not_subthreshold
    (a u E : ℝ) (hu : 0 < u) (hE : E < a) :
    E ≠ a + u ^ 2 := by
  have ht := tp11_emb02_generated_twist_strict a u hu
  intro heq
  linarith

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section

/-! Cumulative Gate A development. Preserve R51 and Step E of R01.
    Recover the certified Gaussian scalar identity and prove the concrete
    modular T-generator law for the actual physical probes. -/

theorem tp11_emb02_scalar_constant_gaussian
    (y : ℝ) (hy : 0 < y) :
    2 * Real.sqrt (2 * y) *
      (∫ u in Ioi (0 : ℝ), Real.exp (-(2 * Real.pi * y) * u ^ 2) ∂volume) = 1 := by
  rw [integral_gaussian_Ioi]
  have hden : 0 < 2 * y := by positivity
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hr : Real.pi / (2 * Real.pi * y) = (2 * y)⁻¹ := by
    field_simp
    <;> ring
  rw [hr]
  calc
    2 * Real.sqrt (2 * y) * (Real.sqrt ((2 * y)⁻¹) / 2)
        = Real.sqrt (2 * y) * Real.sqrt ((2 * y)⁻¹) := by ring
    _ = Real.sqrt ((2 * y) * ((2 * y)⁻¹)) := by
      rw [Real.sqrt_mul (le_of_lt hden)]
    _ = 1 := by rw [mul_inv_cancel₀ (ne_of_gt hden)]; norm_num


def tp11_translation (t : {t : ℝ × ℝ // 0 < t.2}) :
    {t : ℝ × ℝ // 0 < t.2} := ⟨(t.val.1 + 1, t.val.2), t.property⟩

theorem tp11_translation_partition_probe (e : Bool)
    (t : {t : ℝ × ℝ // 0 < t.2}) (j : ℤ) (u : ℝ) :
    tp12_partition_probe e (tp11_translation t) j u =
      tp12_partition_probe e t j u := by
  unfold tp12_partition_probe tp11_translation
  change Real.exp (-(2 * Real.pi * t.val.2) * (|(j : ℝ)| + u^2)) *
    (if e then Real.sin (2 * Real.pi * (j : ℝ) * (t.val.1 + 1))
     else Real.cos (2 * Real.pi * (j : ℝ) * (t.val.1 + 1))) =
    Real.exp (-(2 * Real.pi * t.val.2) * (|(j : ℝ)| + u^2)) *
    (if e then Real.sin (2 * Real.pi * (j : ℝ) * t.val.1)
     else Real.cos (2 * Real.pi * (j : ℝ) * t.val.1))
  have hp : 2 * Real.pi * (j : ℝ) * (t.val.1 + 1) =
      2 * Real.pi * (j : ℝ) * t.val.1 + (j : ℝ) * (2 * Real.pi) := by ring
  rw [hp, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

theorem tp11_translation_fixed_probe (e : Bool)
    (t : {t : ℝ × ℝ // 0 < t.2}) (j : ℤ) (E : ℝ) :
    tp11_fixed_probe e (tp11_translation t) j E =
      tp11_fixed_probe e t j E := by
  unfold tp11_fixed_probe tp11_translation
  change Real.exp (-(2 * Real.pi * t.val.2) * E) *
    (if e then Real.sin (2 * Real.pi * (j : ℝ) * (t.val.1 + 1))
     else Real.cos (2 * Real.pi * (j : ℝ) * (t.val.1 + 1))) =
    Real.exp (-(2 * Real.pi * t.val.2) * E) *
    (if e then Real.sin (2 * Real.pi * (j : ℝ) * t.val.1)
     else Real.cos (2 * Real.pi * (j : ℝ) * t.val.1))
  have hp : 2 * Real.pi * (j : ℝ) * (t.val.1 + 1) =
      2 * Real.pi * (j : ℝ) * t.val.1 + (j : ℝ) * (2 * Real.pi) := by ring
  rw [hp, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

theorem tp11_translation_fixed_signed_row (S : TP11SignedDiscrete)
    (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) (j : ℤ) :
    tp11_fixed_signed_row S e (tp11_translation t) j =
      tp11_fixed_signed_row S e t j := by
  unfold tp11_fixed_signed_row
  apply tsum_congr
  intro n
  rw [tp11_translation_fixed_probe]

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

/-! R05: discharging the exact background and individual cellwise hypotheses
of R51 for the concrete translation generator. Keep R51 unchanged; never
re-expand its long fixed-point conclusion in the new theorem statement. -/

theorem tp11_T_background_invariant
    (P : NormalizedInputs ℤ) (S : TP11SignedDiscrete)
    (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) :
    Real.sqrt (tp11_translation t).val.2 *
      tsum (fun j : ℤ => tp11_fixed_signed_row S e (tp11_translation t) j +
        (∫ u, P.p0 j u * tp12_partition_probe e (tp11_translation t) j u ∂μh)) =
    Real.sqrt t.val.2 *
      tsum (fun j : ℤ => tp11_fixed_signed_row S e t j +
        (∫ u, P.p0 j u * tp12_partition_probe e t j u ∂μh)) := by
  simp_rw [tp11_translation_fixed_signed_row, tp11_translation_partition_probe]
  rfl

theorem tp11_T_cellwise_invariant
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1)) :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
    ∀ (f : region μ) e t (z : ℤ × ℕ),
      let Q := fun t => tp10_balanced_contribution
        (fun z : ℤ × ℕ => tp12_partition_probe e t z.1
          (barycenter (A.p f z.1) (A.local_rec f z.1) z.2))
        (fun z : ℤ × ℕ => ∫ u, tp12_partition_probe e t z.1 u
          ∂(quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure)
        (fun z : ℤ × (ℤ × ℕ) => ∫ u, P.W z.1 u *
          tp12_partition_probe e t z.1 u *
          term A (positiveWrapper K) f z.1 u z.2 ∂μh) z
      Real.sqrt (tp11_translation t).val.2 * Q (tp11_translation t) =
        Real.sqrt t.val.2 * Q t := by
  dsimp only
  intro f e t z
  try dsimp only
  unfold tp10_balanced_contribution
  simp_rw [tp11_translation_partition_probe]
  rfl

/-! The exact R51 invariance obligations have now been discharged for T.
This theorem extracts a deliberately *small* conclusion of the unchanged
R51 full theorem, preventing gigantic dependent definitional equality
elaboration. The full R51 conclusions remain certified and available. -/
set_option maxHeartbeats 1000000 in
theorem tp11_T_partition_exists
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ),
      (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hq : ∀ b : ℝ, 0 < b → ∀ j : ℤ, IntegrableOn
      (fun u => (P.p0 j u + P.W j u) *
        Real.exp (-b*(|(j : ℝ)|+u^2))) (Ici 0) volume)
    (ht : ∀ b : ℝ, 0 < b → Summable (fun j : ℤ =>
      ∫ u in Ioi (0 : ℝ), (P.p0 j u + P.W j u) *
        Real.exp (-b*(|(j : ℝ)|+u^2)) ∂volume))
    (S : TP11SignedDiscrete)
    (schauder : let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
      ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
        IsCompact (Set.range (fun f => (T f).val)) → ∃ f, T f = f) :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let A := band (normalizedInputs μ ha P)
    ∃ f : region μ,
      ∀ t : {t : ℝ × ℝ // 0 < t.2},
        let Z := fun t => Complex.mk
          (Real.sqrt t.val.2 * tsum (fun j => tp11_fixed_signed_row S false t j +
            tsum (fun n : ℕ => tp12_partition_probe false t j
              (barycenter (A.p f j) (A.local_rec f j) n))))
          (Real.sqrt t.val.2 * tsum (fun j => tp11_fixed_signed_row S true t j +
            tsum (fun n : ℕ => tp12_partition_probe true t j
              (barycenter (A.p f j) (A.local_rec f j) n))))
        Z (tp11_translation t) = Z t := by
  have h := proposition_2_1_signed_discrete_cellwise_normalized
    P K hw hs hb hq ht S schauder
    (fun (_ : Unit) => tp11_translation)
    (by intro e g t
        exact tp11_T_background_invariant P S e t)
    (by
      dsimp only
      intro f e g t z
      exact tp11_T_cellwise_invariant P K hw f e t z)
  dsimp only at h ⊢
  obtain ⟨T, f, hresp, hfix, hcancel, hbound, hpos, hinj,
    hfin, hthermal, hmod⟩ := h
  exact ⟨f, fun t => hmod () t⟩

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open Wariorge.BalancedPoincare Wariorge.SpinfulSpectralTests
open scoped BigOperators

/-! Gate A, concrete S transformation on modular lower rows.
The denominator identity is the geometric input for reindexing the actual
nonidentity modular images. No modular-invariance hypothesis is added. -/

def tp11_S_lower_row : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun r := (r.2, -r.1)
  invFun r := (-r.2, r.1)
  left_inv := by
    intro r
    cases r
    simp
  right_inv := by
    intro r
    cases r
    simp

theorem tp11_S_lower_row_denominator (t : Torus) (r : ℤ × ℤ) :
    denominator (Smove t) (tp11_S_lower_row r) *
      (t.x ^ 2 + t.y ^ 2) = denominator t r := by
  have hq : t.x ^ 2 + t.y ^ 2 ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg t.x) (sq_pos_of_pos t.hy))
  dsimp [denominator, tp11_S_lower_row, Smove]
  field_simp
  ring

theorem tp11_S_lower_row_tsum (f : (ℤ × ℤ) → ℂ)
    (hf : Summable f) :
    (∑' r, f (tp11_S_lower_row r)) = ∑' r, f r := by
  exact (tp10_classical_coset_rules (ℤ × ℤ)).permutation_sum
    tp11_S_lower_row f hf

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open Matrix Matrix.SpecialLinearGroup ModularGroup
open Wariorge.BalancedPoincare
open scoped MatrixGroups

/-! Gate A, the actual SL(2,Z) primitive-row parametrization.
    This is a direct specialization of certified Mathlib theorems;
    neither primality nor existence of modular lifts is assumed. -/

def tp11_modular_lower_row (g : SL(2, ℤ)) : ℤ × ℤ :=
  ((↑g : Matrix (Fin 2) (Fin 2) ℤ) 1 0,
   (↑g : Matrix (Fin 2) (Fin 2) ℤ) 1 1)

theorem tp11_modular_lower_row_coprime (g : SL(2, ℤ)) :
    IsCoprime (tp11_modular_lower_row g).1
      (tp11_modular_lower_row g).2 := by
  exact ModularGroup.bottom_row_coprime g

theorem tp11_primitive_lower_row_lift
    (p : Fin 2 → ℤ) (hp : IsCoprime (p 0) (p 1)) :
    ∃ g : SL(2, ℤ),
      ((↑g : Matrix (Fin 2) (Fin 2) ℤ) 1) = p := by
  obtain ⟨g, _, hg⟩ := (ModularGroup.bottom_row_surj (R := ℤ)) hp
  exact ⟨g, hg⟩

theorem tp11_modular_lower_row_range :
    Set.range tp11_modular_lower_row =
      {p : ℤ × ℤ | IsCoprime p.1 p.2} := by
  ext p
  constructor
  · rintro ⟨g, rfl⟩
    exact tp11_modular_lower_row_coprime g
  · intro hp
    obtain ⟨g, hg⟩ :=
      tp11_primitive_lower_row_lift (![p.1, p.2]) (by simpa using hp)
    refine ⟨g, ?_⟩
    apply Prod.ext
    · exact congrFun hg 0
    · exact congrFun hg 1

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open Matrix Matrix.SpecialLinearGroup ModularGroup
open scoped MatrixGroups

/-! A concrete modular S-generator computation on primitive lower rows.
    This identifies the action of genuine SL(2,Z) right multiplication
    rather than introducing an abstract coset-action hypothesis. -/

theorem tp11_S_lower_row_right_mul (g : SL(2, ℤ)) :
    tp11_modular_lower_row (g * ModularGroup.S) =
      tp11_S_lower_row (tp11_modular_lower_row g) := by
  simp [tp11_modular_lower_row, tp11_S_lower_row,
    Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S,
    Matrix.mul_apply, Fin.sum_univ_two]
    
theorem tp11_primitive_S_row_coprime (p : ℤ × ℤ)
    (hp : IsCoprime p.1 p.2) :
    IsCoprime (tp11_S_lower_row p).1 (tp11_S_lower_row p).2 := by
  obtain ⟨g, hg⟩ := (tp11_modular_lower_row_range).symm ▸
    (show p ∈ {q : ℤ × ℤ | IsCoprime q.1 q.2} from hp)
  rw [← hg, ← tp11_S_lower_row_right_mul]
  exact tp11_modular_lower_row_coprime (g * ModularGroup.S)

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open scoped MatrixGroups

theorem tp11_same_row_relative_c_zero (g h : SL(2, ℤ))
    (hr : tp11_modular_lower_row g = tp11_modular_lower_row h) :
    (↑(g * h⁻¹) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by
  have hc := congrArg Prod.fst hr
  have hd := congrArg Prod.snd hr
  change (↑g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 =
    (↑h : Matrix (Fin 2) (Fin 2) ℤ) 1 0 at hc
  change (↑g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 =
    (↑h : Matrix (Fin 2) (Fin 2) ℤ) 1 1 at hd
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hc, hd]
  <;> ring

theorem tp11_same_row_translation (g h : SL(2, ℤ))
    (hr : tp11_modular_lower_row g = tp11_modular_lower_row h) :
    ∃ n : ℤ, ∀ z : ℍ, g • z = ModularGroup.T ^ n • (h • z) := by
  obtain ⟨n, hn⟩ := ModularGroup.exists_eq_T_zpow_of_c_eq_zero
    (tp11_same_row_relative_c_zero g h hr)
  refine ⟨n, fun z => ?_⟩
  have hh := hn (h • z)
  calc
    g • z = (g * h⁻¹ * h) • z := by rw [mul_assoc, inv_mul_cancel, mul_one]
    _ = (g * h⁻¹) • (h • z) := by
      exact MulAction.mul_smul (g * h⁻¹) h z
    _ = ModularGroup.T ^ n • (h • z) := hh

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open Wariorge.BalancedPoincare Wariorge.SpinfulSpectralTests
open scoped MatrixGroups

theorem tp11_signed_row_translation (g h : SL(2, ℤ))
    (hr : tp11_modular_lower_row g = tp11_modular_lower_row h ∨
      tp11_modular_lower_row g = tp11_modular_lower_row (-h)) :
    ∃ n : ℤ, ∀ z : ℍ, g • z = ModularGroup.T ^ n • (h • z) := by
  rcases hr with hr | hr
  · exact tp11_same_row_translation g h hr
  · obtain ⟨n, hn⟩ := tp11_same_row_translation g (-h) hr
    exact ⟨n, fun z => by simpa only [SL_neg_smul] using hn z⟩

def tp11_upper_torus (z : ℍ) : Torus := ⟨z.re, z.im, z.im_pos⟩

theorem tp11_integer_translation_phase (z : ℍ) (n j : ℤ) :
    rowPhase (tp11_upper_torus (ModularGroup.T ^ n • z)) j =
      rowPhase (tp11_upper_torus z) j := by
  unfold rowPhase energyReading phase beta tp11_upper_torus
  simp only [ModularGroup.re_T_zpow_smul, ModularGroup.im_T_zpow_smul]
  have hp : 2 * Real.pi * (z.re + (n : ℝ)) * (j : ℝ) =
      2 * Real.pi * z.re * (j : ℝ) + ((j * n : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [hp, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem tp11_S_phase_reindex (g h : SL(2, ℤ)) (z : ℍ) (j : ℤ)
    (hr : tp11_modular_lower_row (g * ModularGroup.S) = tp11_modular_lower_row h ∨
      tp11_modular_lower_row (g * ModularGroup.S) = tp11_modular_lower_row (-h)) :
    rowPhase (tp11_upper_torus (g • (ModularGroup.S • z))) j =
      rowPhase (tp11_upper_torus (h • z)) j := by
  obtain ⟨n, hn⟩ := tp11_signed_row_translation (g * ModularGroup.S) h hr
  calc
    _ = rowPhase (tp11_upper_torus ((g * ModularGroup.S) • z)) j := by
      rw [MulAction.mul_smul]
    _ = rowPhase (tp11_upper_torus (ModularGroup.T ^ n • (h • z))) j := by rw [hn z]
    _ = _ := tp11_integer_translation_phase (h • z) n j

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open Wariorge.BalancedPoincare Wariorge.SpinfulSpectralTests
open scoped MatrixGroups

def tp11_rowSign (p : ℤ × ℤ) : ℤ × ℤ := (-p.1, -p.2)

def tp11_signedRowSetoid : Setoid (ℤ × ℤ) where
  r p q := p = q ∨ p = tp11_rowSign q
  iseqv := {
    refl := fun p => Or.inl rfl
    symm := by
      intro p q h
      rcases h with h | h
      · exact Or.inl h.symm
      · right
        rw [h]
        cases q
        simp [tp11_rowSign]
    trans := by
      intro p q r hp hq
      rcases hp with hp | hp <;> rcases hq with hq | hq
      · exact Or.inl (hp.trans hq)
      · exact Or.inr (hp.trans hq)
      · exact Or.inr (hp.trans (congrArg tp11_rowSign hq))
      · left
        rw [hp, hq]
        cases r
        simp [tp11_rowSign] }

theorem tp11_S_sign_compatible (p q : ℤ × ℤ)
    (h : tp11_signedRowSetoid.r p q) :
    tp11_signedRowSetoid.r (tp11_S_lower_row p) (tp11_S_lower_row q) := by
  change p = q ∨ p = tp11_rowSign q at h
  change tp11_S_lower_row p = tp11_S_lower_row q ∨
    tp11_S_lower_row p = tp11_rowSign (tp11_S_lower_row q)
  rcases h with h | h
  · exact Or.inl (congrArg tp11_S_lower_row h)
  · right
    rw [h]
    cases q
    simp [tp11_S_lower_row, tp11_rowSign]

def tp11_signedRowS : Quotient tp11_signedRowSetoid → Quotient tp11_signedRowSetoid :=
  Quotient.map tp11_S_lower_row tp11_S_sign_compatible

theorem tp11_signedRowS_involution :
    Function.Involutive tp11_signedRowS := by
  intro q
  induction q using Quotient.inductionOn with
  | _ p =>
    apply Quotient.sound
    change tp11_S_lower_row (tp11_S_lower_row p) = p ∨
      tp11_S_lower_row (tp11_S_lower_row p) = tp11_rowSign p
    right
    cases p
    simp [tp11_S_lower_row, tp11_rowSign]

def tp11_signedRowSEquiv : Quotient tp11_signedRowSetoid ≃ Quotient tp11_signedRowSetoid :=
  ⟨tp11_signedRowS, tp11_signedRowS, tp11_signedRowS_involution,
    tp11_signedRowS_involution⟩

def tp11_primitiveClass : Set (Quotient tp11_signedRowSetoid) :=
  Set.range (fun g : SL(2, ℤ) => Quotient.mk tp11_signedRowSetoid (tp11_modular_lower_row g))

theorem tp11_primitiveClass_S (q : Quotient tp11_signedRowSetoid)
    (hq : q ∈ tp11_primitiveClass) :
    tp11_signedRowS q ∈ tp11_primitiveClass := by
  obtain ⟨g, rfl⟩ := hq
  refine ⟨g * ModularGroup.S, ?_⟩
  change Quotient.mk tp11_signedRowSetoid (tp11_modular_lower_row (g * ModularGroup.S)) =
    Quotient.mk tp11_signedRowSetoid (tp11_S_lower_row (tp11_modular_lower_row g))
  rw [tp11_S_lower_row_right_mul]

def tp11_primitiveClassSEquiv : tp11_primitiveClass ≃ tp11_primitiveClass where
  toFun q := ⟨tp11_signedRowS q.val, tp11_primitiveClass_S q.val q.property⟩
  invFun q := ⟨tp11_signedRowS q.val, tp11_primitiveClass_S q.val q.property⟩
  left_inv q := Subtype.ext (tp11_signedRowS_involution q.val)
  right_inv q := Subtype.ext (tp11_signedRowS_involution q.val)

theorem tp11_primitiveClass_global_reindex (F : tp11_primitiveClass → ℂ)
    (hF : Summable F) :
    (∑' q, F (tp11_primitiveClassSEquiv q)) = ∑' q, F q :=
  (tp10_classical_coset_rules tp11_primitiveClass).permutation_sum
    tp11_primitiveClassSEquiv F hF

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open Wariorge.BalancedPoincare Wariorge.SpinfulSpectralTests
open scoped MatrixGroups

def tp11_cosetRep (q : tp11_primitiveClass) : SL(2, ℤ) :=
  Classical.choose q.property

theorem tp11_cosetRep_spec (q : tp11_primitiveClass) :
    Quotient.mk tp11_signedRowSetoid (tp11_modular_lower_row (tp11_cosetRep q)) =
      q.val := Classical.choose_spec q.property

theorem tp11_cosetRep_row_injective :
    Function.Injective (fun q : tp11_primitiveClass =>
      tp11_modular_lower_row (tp11_cosetRep q)) := by
  intro q r h
  apply Subtype.ext
  calc
    q.val = Quotient.mk tp11_signedRowSetoid
        (tp11_modular_lower_row (tp11_cosetRep q)) :=
      (tp11_cosetRep_spec q).symm
    _ = Quotient.mk tp11_signedRowSetoid
        (tp11_modular_lower_row (tp11_cosetRep r)) := congrArg _ h
    _ = r.val := tp11_cosetRep_spec r

theorem tp11_cosetRep_row_nonzero (q : tp11_primitiveClass) :
    tp11_modular_lower_row (tp11_cosetRep q) ≠ (0,0) := by
  intro h
  have hc := tp11_modular_lower_row_coprime (tp11_cosetRep q)
  rw [h] at hc
  norm_num [IsCoprime] at hc

def tp11_torus_upper (t : Torus) : ℍ :=
  ⟨Complex.mk t.x t.y, t.hy⟩

theorem tp11_actual_image_height (g : SL(2, ℤ)) (t : Torus) :
    (tp11_upper_torus (g • tp11_torus_upper t)).y =
      t.y / denominator t (tp11_modular_lower_row g) := by
  change (g • tp11_torus_upper t).im = _
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply]
  congr 1
  simp [tp11_torus_upper, tp11_modular_lower_row, denominator,
    Complex.normSq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  <;> ring

def tp11_actualCosetGeometry : CosetGeometry tp11_primitiveClass where
  row q := tp11_modular_lower_row (tp11_cosetRep q)
  row_injective := tp11_cosetRep_row_injective
  row_nonzero := tp11_cosetRep_row_nonzero
  image q t := tp11_upper_torus (tp11_cosetRep q • tp11_torus_upper t)
  image_height q t := tp11_actual_image_height (tp11_cosetRep q) t

theorem tp11_cosetRep_S_relation (q : tp11_primitiveClass) :
    tp11_modular_lower_row (tp11_cosetRep q * ModularGroup.S) =
      tp11_modular_lower_row (tp11_cosetRep (tp11_primitiveClassSEquiv q)) ∨
    tp11_modular_lower_row (tp11_cosetRep q * ModularGroup.S) =
      tp11_modular_lower_row (-tp11_cosetRep (tp11_primitiveClassSEquiv q)) := by
  have h : Quotient.mk tp11_signedRowSetoid
      (tp11_modular_lower_row (tp11_cosetRep q * ModularGroup.S)) =
      Quotient.mk tp11_signedRowSetoid
        (tp11_modular_lower_row (tp11_cosetRep (tp11_primitiveClassSEquiv q))) := by
    rw [tp11_cosetRep_spec, tp11_S_lower_row_right_mul]
    change tp11_signedRowS (Quotient.mk tp11_signedRowSetoid
      (tp11_modular_lower_row (tp11_cosetRep q))) = tp11_signedRowS q.val
    rw [tp11_cosetRep_spec]
  have hh := Quotient.exact h
  change _ = _ ∨ _ = tp11_rowSign _ at hh
  simpa [tp11_rowSign, tp11_modular_lower_row] using hh

theorem tp11_actual_poincare_S (σ : CompactIntegral) (j : ℤ) (z : ℍ) :
    poincare tp11_actualCosetGeometry σ j (tp11_upper_torus (ModularGroup.S • z)) =
      poincare tp11_actualCosetGeometry σ j (tp11_upper_torus z) := by
  apply poincare_invariant tp10_exp_remainder_proved tp11_actualCosetGeometry
    (tp10_classical_coset_rules tp11_primitiveClass) σ j
    (tp11_upper_torus z) (tp11_upper_torus (ModularGroup.S • z))
    tp11_primitiveClassSEquiv
  · intro q
    obtain ⟨n, hn⟩ := tp11_signed_row_translation
      (tp11_cosetRep q * ModularGroup.S)
      (tp11_cosetRep (tp11_primitiveClassSEquiv q)) (tp11_cosetRep_S_relation q)
    change (tp11_cosetRep q • (ModularGroup.S • z)).im =
      (tp11_cosetRep (tp11_primitiveClassSEquiv q) • z).im
    rw [← MulAction.mul_smul, hn z, ModularGroup.im_T_zpow_smul]
  · intro q
    exact tp11_S_phase_reindex (tp11_cosetRep q)
      (tp11_cosetRep (tp11_primitiveClassSEquiv q)) z j (tp11_cosetRep_S_relation q)

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory

-- Appendix D.7: both chiral Gaussian factors, with complex frequency.
theorem tp12_chiral_gaussian (y x : ℝ) (hy : 0 < y) (t : ℂ) :
    (∫ u : ℝ, Complex.exp (Complex.I * t * u) *
      Complex.exp (-(Real.pi : ℂ) * Complex.mk y x * (u : ℂ)^2)) =
    ((Real.pi : ℂ) / ((Real.pi : ℂ) * Complex.mk y x)) ^ (1 / 2 : ℂ) *
      Complex.exp (-t^2 / (4 * ((Real.pi : ℂ) * Complex.mk y x))) := by
  have hb : 0 < ((Real.pi : ℂ) * Complex.mk y x).re := by
    simpa [Complex.mul_re] using mul_pos Real.pi_pos hy
  simpa only [neg_mul] using (fourierIntegral_gaussian hb t)

theorem tp12_chiral_gaussian_integrable (y x : ℝ) (hy : 0 < y) (t : ℂ) :
    Integrable (fun u : ℝ => Complex.exp (Complex.I * t * u) *
      Complex.exp (-(Real.pi : ℂ) * Complex.mk y x * (u : ℂ)^2)) := by
  have hb : 0 < ((Real.pi : ℂ) * Complex.mk y x).re := by
    simpa [Complex.mul_re] using mul_pos Real.pi_pos hy
  have h := integrable_cexp_quadratic hb (Complex.I * t) 0
  convert h using 1
  ext u
  rw [← Complex.exp_add]
  congr 1
  ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory

def tp12_gaussFactor (y x : ℝ) (t : ℂ) (u : ℝ) : ℂ :=
  Complex.exp (Complex.I * t * u) *
    Complex.exp (-(Real.pi : ℂ) * Complex.mk y x * (u : ℂ)^2)

def tp12_gaussValue (y x : ℝ) (t : ℂ) : ℂ :=
  ((Real.pi : ℂ) / ((Real.pi : ℂ) * Complex.mk y x)) ^ (1 / 2 : ℂ) *
    Complex.exp (-t^2 / (4 * ((Real.pi : ℂ) * Complex.mk y x)))

theorem tp12_gaussFactor_integrable (y x : ℝ) (hy : 0 < y) (t : ℂ) :
    Integrable (tp12_gaussFactor y x t) :=
  tp12_chiral_gaussian_integrable y x hy t

theorem tp12_gaussFactor_integral (y x : ℝ) (hy : 0 < y) (t : ℂ) :
    (∫ u : ℝ, tp12_gaussFactor y x t u) = tp12_gaussValue y x t :=
  tp12_chiral_gaussian y x hy t

-- Balanced two-chiral integral, before simplifying the Gaussian prefactors.
theorem tp12_balanced_gaussian_iterated (y x : ℝ) (hy : 0 < y) (a b : ℂ) :
    (∫ u : ℝ, ∫ v : ℝ,
      (tp12_gaussFactor y (-x) a u * tp12_gaussFactor y x b v -
       tp12_gaussFactor y (-x) 0 u * tp12_gaussFactor y x 0 v)) =
    tp12_gaussValue y (-x) a * tp12_gaussValue y x b -
      tp12_gaussValue y (-x) 0 * tp12_gaussValue y x 0 := by
  have h (u : ℝ) :
      (∫ v : ℝ,
        (tp12_gaussFactor y (-x) a u * tp12_gaussFactor y x b v -
         tp12_gaussFactor y (-x) 0 u * tp12_gaussFactor y x 0 v)) =
      tp12_gaussFactor y (-x) a u * tp12_gaussValue y x b -
        tp12_gaussFactor y (-x) 0 u * tp12_gaussValue y x 0 := by
    rw [integral_sub ((tp12_gaussFactor_integrable y x hy b).const_mul _)
      ((tp12_gaussFactor_integrable y x hy 0).const_mul _)]
    rw [integral_const_mul, integral_const_mul,
      tp12_gaussFactor_integral y x hy b, tp12_gaussFactor_integral y x hy 0]
  simp_rw [h]
  rw [integral_sub ((tp12_gaussFactor_integrable y (-x) hy a).mul_const _)
    ((tp12_gaussFactor_integrable y (-x) hy 0).mul_const _)]
  rw [integral_mul_const, integral_mul_const,
    tp12_gaussFactor_integral y (-x) hy a, tp12_gaussFactor_integral y (-x) hy 0]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory

def tp12_chiralFrequency (m : ℝ) (w : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ) / (m : ℂ)) * (w : ℂ) ^ (1 / 2 : ℂ)

theorem tp12_complex_half_power_sq (w : ℂ) :
    (w ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = w := by
  rw [← Complex.cpow_nat_mul]
  norm_num

theorem tp12_chiralFrequency_sq (m w : ℝ) :
    tp12_chiralFrequency m w ^ (2 : ℕ) =
      (2 * (Real.pi : ℂ) / (m : ℂ)) ^ (2 : ℕ) * (w : ℂ) := by
  rw [tp12_chiralFrequency, mul_pow, tp12_complex_half_power_sq]

theorem tp12_chiral_denominator_ne (y x : ℝ) (hy : 0 < y) :
    Complex.mk y x ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  change y = 0 at h'
  exact hy.ne' h'

theorem tp12_chiral_exponent (m y x w : ℝ) (hm : m ≠ 0) (hy : 0 < y) :
    -(tp12_chiralFrequency m w)^2 /
      (4 * ((Real.pi : ℂ) * Complex.mk y x)) =
    -(Real.pi : ℂ) * (w : ℂ) / ((m : ℂ)^2 * Complex.mk y x) := by
  rw [tp12_chiralFrequency_sq]
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hd := tp12_chiral_denominator_ne y x hy
  field_simp [hm', hp, hd] <;> ring

theorem tp12_gaussian_prefactor_sq (y x : ℝ) (hy : 0 < y) :
    (((Real.pi : ℂ) / ((Real.pi : ℂ) * Complex.mk y x)) ^
      (1 / 2 : ℂ)) ^ (2 : ℕ) = (Complex.mk y x)⁻¹ := by
  rw [tp12_complex_half_power_sq]
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hd := tp12_chiral_denominator_ne y x hy
  field_simp [hp, hd]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory

def tp12_prefactor (y x : ℝ) : ℂ :=
  ((Real.pi : ℂ) / ((Real.pi : ℂ) * Complex.mk y x)) ^ (1 / 2 : ℂ)

theorem tp12_prefactor_base (y x : ℝ) (hy : 0 < y) :
    (Real.pi : ℂ) / ((Real.pi : ℂ) * Complex.mk y x) =
      (Complex.mk y x)⁻¹ := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hd := tp12_chiral_denominator_ne y x hy
  field_simp [hp, hd]

theorem tp12_prefactor_conj (y x : ℝ) (hy : 0 < y) :
    tp12_prefactor y (-x) = star (tp12_prefactor y x) := by
  unfold tp12_prefactor
  rw [tp12_prefactor_base y (-x) hy, tp12_prefactor_base y x hy]
  have hc : Complex.mk y (-x) = star (Complex.mk y x) := by
    apply Complex.ext <;> simp
  rw [hc, ← star_inv₀]
  have hr : 0 < ((Complex.mk y x)⁻¹).re := by
    rw [Complex.inv_re]
    exact div_pos hy (Complex.normSq_pos.mpr (tp12_chiral_denominator_ne y x hy))
  have ha : ((Complex.mk y x)⁻¹).arg ≠ Real.pi := by
    intro h
    have hh := Complex.arg_eq_pi_iff.mp h
    linarith [hh.1]
  change (starRingEnd ℂ ((Complex.mk y x)⁻¹)) ^ (1 / 2 : ℂ) =
    starRingEnd ℂ (((Complex.mk y x)⁻¹) ^ (1 / 2 : ℂ))
  have hh := Complex.conj_cpow ((Complex.mk y x)⁻¹) (1 / 2 : ℂ) ha
  have he : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    exact map_div₀ (starRingEnd ℂ) 1 2 |>.trans (by rw [map_one, map_ofNat])
  rw [he] at hh
  exact hh

theorem tp12_prefactor_product (y x : ℝ) (hy : 0 < y) :
    tp12_prefactor y (-x) * tp12_prefactor y x =
      ((Real.sqrt (y^2 + x^2) : ℝ) : ℂ)⁻¹ := by
  rw [tp12_prefactor_conj y x hy]
  have hs : tp12_prefactor y x ^ (2 : ℕ) = (Complex.mk y x)⁻¹ :=
    tp12_gaussian_prefactor_sq y x hy
  have hn := congrArg norm hs
  rw [norm_pow, norm_inv] at hn
  have hnorm : ‖Complex.mk y x‖ = Real.sqrt (y^2 + x^2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1 <;> ring
  rw [hnorm] at hn
  have hprod : star (tp12_prefactor y x) * tp12_prefactor y x =
      (‖tp12_prefactor y x‖ ^ 2 : ℝ) := by
    rw [mul_comm]
    exact Complex.mul_conj _
      |>.trans (by rw [Complex.normSq_eq_norm_sq])
  rw [hprod, hn]
  push_cast
  rfl

theorem tp12_physical_gaussian_iterated (m y x z j : ℝ)
    (hm : m ≠ 0) (hy : 0 < y) :
    (∫ u : ℝ, ∫ v : ℝ,
      (tp12_gaussFactor y (-x) (tp12_chiralFrequency m (z+j)) u *
       tp12_gaussFactor y x (tp12_chiralFrequency m (z-j)) v -
       tp12_gaussFactor y (-x) 0 u * tp12_gaussFactor y x 0 v)) =
    ((Real.sqrt (y^2+x^2) : ℝ) : ℂ)⁻¹ *
      (Complex.exp (-(Real.pi : ℂ) * ((z+j : ℝ) : ℂ) /
          ((m : ℂ)^2 * Complex.mk y (-x)) +
        -(Real.pi : ℂ) * ((z-j : ℝ) : ℂ) /
          ((m : ℂ)^2 * Complex.mk y x)) - 1) := by
  rw [tp12_balanced_gaussian_iterated y x hy]
  unfold tp12_gaussValue
  rw [tp12_chiral_exponent m y (-x) (z+j) hm hy,
    tp12_chiral_exponent m y x (z-j) hm hy]
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero, zero_div,
    Complex.exp_zero, mul_one]
  change tp12_prefactor y (-x) * _ * (tp12_prefactor y x * _) -
    tp12_prefactor y (-x) * tp12_prefactor y x = _
  rw [← tp12_prefactor_product y x hy, Complex.exp_add]
  ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory

theorem tp12_chiral_phase_identity (m y x z j : ℝ)
    (hm : m ≠ 0) (hy : 0 < y) :
    -(Real.pi : ℂ) * ((z+j : ℝ) : ℂ) /
          ((m : ℂ)^2 * Complex.mk y (-x)) +
        -(Real.pi : ℂ) * ((z-j : ℝ) : ℂ) /
          ((m : ℂ)^2 * Complex.mk y x) =
    -(2 * (Real.pi : ℂ)) * Complex.mk (z*y) (j*x) /
      ((m : ℂ)^2 * ((y^2+x^2 : ℝ) : ℂ)) := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hp := tp12_chiral_denominator_ne y x hy
  have hn := tp12_chiral_denominator_ne y (-x) hy
  have hr : 0 < y^2+x^2 := by positivity
  have hr' : ((y^2+x^2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hprod : Complex.mk y (-x) * Complex.mk y x =
      ((y^2+x^2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im] <;> ring
  have hsum : ((z+j : ℝ) : ℂ) * Complex.mk y x +
      ((z-j : ℝ) : ℂ) * Complex.mk y (-x) =
      2 * Complex.mk (z*y) (j*x) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  calc
    _ = -(Real.pi : ℂ) *
      (((z+j : ℝ) : ℂ) * Complex.mk y x +
       ((z-j : ℝ) : ℂ) * Complex.mk y (-x)) /
      ((m : ℂ)^2 * (Complex.mk y (-x) * Complex.mk y x)) := by
        field_simp [hm', hp, hn] <;> ring
    _ = _ := by rw [hsum, hprod]; ring

-- The actual balanced row profile (D.4), with no restriction on signed inputs.
def tp12_balancedRowProfile (m y x z j : ℝ) : ℂ :=
  ((Real.sqrt y : ℝ) : ℂ) / (m : ℂ) *
    ((Real.sqrt (y^2+x^2) : ℝ) : ℂ)⁻¹ *
    (Complex.exp (-(2 * (Real.pi : ℂ)) * Complex.mk (z*y) (j*x) /
      ((m : ℂ)^2 * ((y^2+x^2 : ℝ) : ℂ))) - 1)

theorem tp12_balancedRow_gaussian (m y x z j : ℝ)
    (hm : m ≠ 0) (hy : 0 < y) :
    ((Real.sqrt y : ℝ) : ℂ) / (m : ℂ) *
    (∫ u : ℝ, ∫ v : ℝ,
      (tp12_gaussFactor y (-x) (tp12_chiralFrequency m (z+j)) u *
       tp12_gaussFactor y x (tp12_chiralFrequency m (z-j)) v -
       tp12_gaussFactor y (-x) 0 u * tp12_gaussFactor y x 0 v)) =
    tp12_balancedRowProfile m y x z j := by
  rw [tp12_physical_gaussian_iterated m y x z j hm hy,
    tp12_chiral_phase_identity m y x z j hm hy]
  unfold tp12_balancedRowProfile
  ring

-- The continuous energy and spin variables of (D.8).
def tp12_contEnergy (u v : ℝ) : ℝ := (u^2+v^2)/2
def tp12_contSpin (u v : ℝ) : ℝ := (u^2-v^2)/2

theorem tp12_contEnergy_spin (u v : ℝ) :
    tp12_contEnergy u v + tp12_contSpin u v = u^2 ∧
    tp12_contEnergy u v - tp12_contSpin u v = v^2 := by
  unfold tp12_contEnergy tp12_contSpin
  constructor <;> ring

theorem tp12_contEnergy_support (u v : ℝ) :
    |tp12_contSpin u v| ≤ tp12_contEnergy u v := by
  obtain ⟨h₁,h₂⟩ := tp12_contEnergy_spin u v
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg u, sq_nonneg v]

theorem tp12_contEnergy_threshold (u v : ℝ) :
    tp12_contEnergy u v = |tp12_contSpin u v| ↔ u = 0 ∨ v = 0 := by
  obtain ⟨h₁,h₂⟩ := tp12_contEnergy_spin u v
  constructor
  · intro h
    by_cases hs : 0 ≤ tp12_contSpin u v
    · rw [abs_of_nonneg hs] at h
      right
      nlinarith
    · rw [abs_of_neg (lt_of_not_ge hs)] at h
      left
      nlinarith
  · intro h
    rcases h with h | h
    · subst u
      unfold tp12_contEnergy tp12_contSpin
      rw [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, zero_sub, neg_div,
        abs_neg, abs_of_nonneg (by positivity : 0 ≤ v^2/2)]
    · subst v
      unfold tp12_contEnergy tp12_contSpin
      rw [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, sub_zero,
        abs_of_nonneg (by positivity : 0 ≤ u^2/2)]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory

theorem tp12_threshold_section_null (u : ℝ) (hu : u ≠ 0) :
    (volume : Measure ℝ) {v | tp12_contEnergy u v = |tp12_contSpin u v|} = 0 := by
  have h : {v | tp12_contEnergy u v = |tp12_contSpin u v|} = ({0} : Set ℝ) := by
    ext v
    simp [tp12_contEnergy_threshold, hu]
  rw [h, measure_singleton]

theorem tp12_threshold_ae :
    ∀ᵐ u : ℝ ∂volume, ∀ᵐ v : ℝ ∂volume,
      |tp12_contSpin u v| < tp12_contEnergy u v := by
  have h : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by
    rw [ae_iff]
    simpa using (measure_singleton (0 : ℝ) : (volume : Measure ℝ) {0} = 0)
  filter_upwards [h] with u hu
  filter_upwards [h] with v hv
  exact lt_of_le_of_ne (tp12_contEnergy_support u v)
    (fun he => (tp12_contEnergy_threshold u v).mp he.symm |>.elim hu hv)

theorem tp12_cosine_symmetrization (a b : ℂ) :
    (Complex.exp (Complex.I*a) * Complex.exp (Complex.I*b) +
     Complex.exp (Complex.I*(-a)) * Complex.exp (Complex.I*b) +
     Complex.exp (Complex.I*a) * Complex.exp (Complex.I*(-b)) +
     Complex.exp (Complex.I*(-a)) * Complex.exp (Complex.I*(-b))) / 4 - 1 =
      Complex.cos a * Complex.cos b - 1 := by
  rw [Complex.cos, Complex.cos]
  simp only [mul_neg, neg_mul]
  ring

theorem tp12_energy_spin_jacobian (u v : ℝ) :
    (u * (-v) - v*u) = -2*u*v := by ring

theorem tp12_energy_spin_radical (u v : ℝ) :
    Real.sqrt (tp12_contEnergy u v ^ 2 - tp12_contSpin u v ^ 2) =
      |u*v| := by
  have h : tp12_contEnergy u v ^ 2 - tp12_contSpin u v ^ 2 = (u*v)^2 := by
    unfold tp12_contEnergy tp12_contSpin
    ring
  rw [h, Real.sqrt_sq_eq_abs]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

-- Exact positive-half-line square substitution, including its inverse density.
theorem tp12_square_substitution (g : ℝ → ℂ) :
    (∫ u in Ioi (0 : ℝ), g u) =
      ∫ q in Ioi (0 : ℝ), (1 / (2 * Real.sqrt q)) • g (Real.sqrt q) := by
  let h : ℝ → ℂ := fun q => (1 / (2 * Real.sqrt q)) • g (Real.sqrt q)
  have H := integral_comp_rpow_Ioi_of_pos (g := h) (p := (2 : ℝ)) (by norm_num)
  rw [← H]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hu' : 0 < u := hu
  have hs : Real.sqrt (u ^ (2 : ℝ)) = u := by
    rw [Real.rpow_two, Real.sqrt_sq_eq_abs, abs_of_pos hu']
  have hp : (2 : ℝ) - 1 = 1 := by norm_num
  change g u = (2 * u ^ ((2 : ℝ) - 1)) • h (u ^ (2 : ℝ))
  rw [hp, Real.rpow_one]
  dsimp [h]
  rw [hs, ← mul_assoc, ← Complex.ofReal_mul]
  have hc : 2 * u * (1 / (2 * u)) = 1 := by
    field_simp [hu'.ne']
  rw [hc, Complex.ofReal_one, one_mul]

-- Apply the actual substitution to both chiral coordinates.
theorem tp12_quadrant_square_substitution (g : ℝ → ℝ → ℂ) :
    (∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), g u v) =
      ∫ p in Ioi (0 : ℝ), (1 / (2 * Real.sqrt p)) •
        (∫ q in Ioi (0 : ℝ), (1 / (2 * Real.sqrt q)) •
          g (Real.sqrt p) (Real.sqrt q)) := by
  rw [tp12_square_substitution (fun u => ∫ v in Ioi (0 : ℝ), g u v)]
  congr 1
  funext p
  rw [tp12_square_substitution (g (Real.sqrt p))]

theorem tp12_chiral_square_density (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    (1 / (2 * Real.sqrt p)) * (1 / (2 * Real.sqrt q)) =
      1 / (4 * Real.sqrt (p*q)) := by
  rw [Real.sqrt_mul hp.le]
  have hp' := (Real.sqrt_pos.2 hp).ne'
  have hq' := (Real.sqrt_pos.2 hq).ne'
  field_simp [hp', hq'] <;> ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

-- Physical cosine numerator, expressed using the certified signed frequencies.
def tp12_physicalCosine (m z j E J : ℝ) : ℂ :=
  Complex.cos (tp12_chiralFrequency m (z+j) * (Real.sqrt (E+J) : ℂ)) *
  Complex.cos (tp12_chiralFrequency m (z-j) * (Real.sqrt (E-J) : ℂ)) - 1

theorem tp12_physicalCosine_chiral (m z j u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    tp12_physicalCosine m z j (tp12_contEnergy u v) (tp12_contSpin u v) =
      Complex.cos (tp12_chiralFrequency m (z+j) * (u : ℂ)) *
      Complex.cos (tp12_chiralFrequency m (z-j) * (v : ℂ)) - 1 := by
  obtain ⟨h₁,h₂⟩ := tp12_contEnergy_spin u v
  unfold tp12_physicalCosine
  rw [h₁,h₂, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs,
    abs_of_nonneg hu, abs_of_nonneg hv]

-- The actual integrated quadrant density with the physical numerator.
theorem tp12_physical_quadrant_density (m z j : ℝ) (f : ℝ → ℝ → ℂ) :
    (∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ),
      f (tp12_contEnergy u v) (tp12_contSpin u v) *
        tp12_physicalCosine m z j (tp12_contEnergy u v) (tp12_contSpin u v)) =
    ∫ p in Ioi (0 : ℝ), ∫ q in Ioi (0 : ℝ),
      (1 / (4 * Real.sqrt (p*q))) •
        (f ((p+q)/2) ((p-q)/2) *
          tp12_physicalCosine m z j ((p+q)/2) ((p-q)/2)) := by
  rw [tp12_quadrant_square_substitution]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro p hp
  have hp' : 0 < p := hp
  change (1 / (2 * Real.sqrt p)) • (∫ q in Ioi (0 : ℝ),
    (1 / (2 * Real.sqrt q)) • (f (tp12_contEnergy (Real.sqrt p) (Real.sqrt q))
      (tp12_contSpin (Real.sqrt p) (Real.sqrt q)) *
      tp12_physicalCosine m z j (tp12_contEnergy (Real.sqrt p) (Real.sqrt q))
        (tp12_contSpin (Real.sqrt p) (Real.sqrt q)))) = _
  rw [← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro q hq
  have hq' : 0 < q := hq
  change (1 / (2 * Real.sqrt p)) • ((1 / (2 * Real.sqrt q)) •
    (f (tp12_contEnergy (Real.sqrt p) (Real.sqrt q))
      (tp12_contSpin (Real.sqrt p) (Real.sqrt q)) *
      tp12_physicalCosine m z j (tp12_contEnergy (Real.sqrt p) (Real.sqrt q))
        (tp12_contSpin (Real.sqrt p) (Real.sqrt q)))) = _
  rw [smul_smul, tp12_chiral_square_density p q hp' hq']
  unfold tp12_contEnergy tp12_contSpin
  rw [Real.sq_sqrt hp'.le, Real.sq_sqrt hq'.le]

theorem tp12_energy_spin_density (E J : ℝ) (h : |J| < E) :
    (2 : ℝ) * (1 / (4 * Real.sqrt ((E+J)*(E-J)))) =
      1 / (2 * Real.sqrt (E^2-J^2)) := by
  have he : (E+J)*(E-J) = E^2-J^2 := by ring
  rw [he]
  have hh := abs_lt.mp h
  have hs : 0 < Real.sqrt (E^2-J^2) := by
    apply Real.sqrt_pos.2
    rw [← he]
    exact mul_pos (by linarith) (by linarith)
  field_simp [hs.ne'] <;> ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

def tp12_balancedGaussian (y x : ℝ) (a b : ℂ) (w : ℝ × ℝ) : ℂ :=
  tp12_gaussFactor y (-x) a w.1 * tp12_gaussFactor y x b w.2 -
  tp12_gaussFactor y (-x) 0 w.1 * tp12_gaussFactor y x 0 w.2

theorem tp12_balancedGaussian_integrable (y x : ℝ) (hy : 0 < y) (a b : ℂ) :
    Integrable (tp12_balancedGaussian y x a b)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  unfold tp12_balancedGaussian
  exact ((tp12_gaussFactor_integrable y (-x) hy a).mul_prod
    (tp12_gaussFactor_integrable y x hy b)).sub
    ((tp12_gaussFactor_integrable y (-x) hy 0).mul_prod
    (tp12_gaussFactor_integrable y x hy 0))

theorem tp12_physicalGaussian_product (m y x z j : ℝ)
    (hm : m ≠ 0) (hy : 0 < y) :
    ((Real.sqrt y : ℝ) : ℂ) / (m : ℂ) *
      (∫ w, tp12_balancedGaussian y x (tp12_chiralFrequency m (z+j))
        (tp12_chiralFrequency m (z-j)) w
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) =
      tp12_balancedRowProfile m y x z j := by
  rw [integral_prod _ (tp12_balancedGaussian_integrable y x hy _ _)]
  exact tp12_balancedRow_gaussian m y x z j hm hy

theorem tp12_threshold_product_ae :
    ∀ᵐ w : ℝ × ℝ ∂((volume : Measure ℝ).prod (volume : Measure ℝ)),
      |tp12_contSpin w.1 w.2| < tp12_contEnergy w.1 w.2 := by
  have hs : MeasurableSet {w : ℝ × ℝ |
      |tp12_contSpin w.1 w.2| < tp12_contEnergy w.1 w.2} := by
    apply measurableSet_lt
    · unfold tp12_contSpin
      fun_prop
    · unfold tp12_contEnergy
      fun_prop
  exact (Measure.ae_prod_iff_ae_ae hs).2 tp12_threshold_ae

end
end WP14.Terminal

-- Gate B certified additions from 6d78db86dd6078eba414106286fbbb8b6288d2c7
/-! Gate B, XII-A R01: explicit physical output-envelope estimates.
    E = |j| + u², D = 2|j| + u², u > 0. -/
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

-- Gate C certified additions from 8ef4648c5012e37c100d6be23b82e6127b148139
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

-- Gate D certified additions from 6b3b8a9b2e98d7109a2a4d49109719f31d78a272
namespace WP14.Terminal
noncomputable section

/-!
Tower P. XII-C, Gate D R02: physical radial comparison and factored
exterior exponential majorant. This is the actual Step D / Appendix E
spin-ray estimate, prior to the remaining global integral/sum bounds.
No assumed physical reciprocal-integrability or abundance budget.
-/

/-- Manuscript ray comparison (Appendix E), with sharp sqrt(2) factor. -/
theorem tp12c_ray_comparison (s u : ℝ) (hs : 0 ≤ s) (hu : 0 ≤ u) :
    (Real.sqrt s + u) / Real.sqrt 2 ≤ Real.sqrt (s + u ^ 2) ∧
      Real.sqrt (s + u ^ 2) ≤ Real.sqrt s + u := by
  have he : 0 ≤ s + u ^ 2 := by positivity
  have htwo : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have htwo_sq : (Real.sqrt (2 : ℝ)) ^ 2 = 2 :=
    Real.sq_sqrt (by norm_num)
  have ha_sq : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt hs
  have hr_sq : (Real.sqrt (s + u ^ 2)) ^ 2 = s + u ^ 2 :=
    Real.sq_sqrt he
  have ha_nonneg : 0 ≤ Real.sqrt s + u :=
    add_nonneg (Real.sqrt_nonneg _) hu
  have hr_nonneg : 0 ≤ Real.sqrt (s + u ^ 2) * Real.sqrt 2 :=
    mul_nonneg (Real.sqrt_nonneg _) htwo.le
  have hquad : (Real.sqrt s + u) ^ 2 ≤
      (Real.sqrt (s + u ^ 2) * Real.sqrt 2) ^ 2 := by
    rw [mul_pow, hr_sq, htwo_sq]
    nlinarith [sq_nonneg (Real.sqrt s - u)]
  have hlin : Real.sqrt s + u ≤
      Real.sqrt (s + u ^ 2) * Real.sqrt 2 := by
    nlinarith
  have hupper_quad : s + u ^ 2 ≤ (Real.sqrt s + u) ^ 2 := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg s) hu]
  have hupper : Real.sqrt (s + u ^ 2) ≤ Real.sqrt s + u := by
    nlinarith [Real.sqrt_nonneg (s + u ^ 2)]
  exact ⟨(div_le_iff₀ htwo).2 hlin, hupper⟩

/-- The exterior reciprocal majorant factors uniformly into the spin
    and radial coordinates, preserving the sharp sqrt(2) in the exponent. -/
theorem tp12c_exterior_ray_majorant (s u rate : ℝ)
    (hs : 0 ≤ s) (hu : 0 ≤ u) (hrate : 0 ≤ rate) :
    Real.sqrt (s + u ^ 2) * Real.exp (-rate * Real.sqrt (s + u ^ 2)) ≤
      (Real.sqrt s + u) *
        Real.exp (-(rate / Real.sqrt 2) * Real.sqrt s) *
        Real.exp (-(rate / Real.sqrt 2) * u) := by
  obtain ⟨hl, hr⟩ := tp12c_ray_comparison s u hs hu
  have hmul := mul_le_mul_of_nonneg_left hl hrate
  have hrew : rate * ((Real.sqrt s + u) / Real.sqrt 2) =
      (rate / Real.sqrt 2) * (Real.sqrt s + u) := by ring
  rw [hrew] at hmul
  have hmono : -rate * Real.sqrt (s + u ^ 2) ≤
      -(rate / Real.sqrt 2) * (Real.sqrt s + u) := by
    linarith
  have hexp := (Real.exp_le_exp).mpr hmono
  have hnonneg : 0 ≤ Real.sqrt s + u :=
    add_nonneg (Real.sqrt_nonneg _) hu
  have hsplit : Real.exp (-(rate / Real.sqrt 2) * (Real.sqrt s + u)) =
      Real.exp (-(rate / Real.sqrt 2) * Real.sqrt s) *
        Real.exp (-(rate / Real.sqrt 2) * u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    Real.sqrt (s + u ^ 2) * Real.exp (-rate * Real.sqrt (s + u ^ 2))
        ≤ (Real.sqrt s + u) * Real.exp (-rate * Real.sqrt (s + u ^ 2)) :=
      mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le
    _ ≤ (Real.sqrt s + u) *
        Real.exp (-(rate / Real.sqrt 2) * (Real.sqrt s + u)) :=
      mul_le_mul_of_nonneg_left hexp hnonneg
    _ = (Real.sqrt s + u) *
        Real.exp (-(rate / Real.sqrt 2) * Real.sqrt s) *
        Real.exp (-(rate / Real.sqrt 2) * u) := by rw [hsplit]; ring

/-- Physical specialization to every integer output spin (including zero). -/
theorem tp12c_integer_spin_exterior_majorant (j : ℤ) (u rate : ℝ)
    (hu : 0 ≤ u) (hrate : 0 ≤ rate) :
    Real.sqrt (|(j : ℝ)| + u ^ 2) *
      Real.exp (-rate * Real.sqrt (|(j : ℝ)| + u ^ 2)) ≤
      (Real.sqrt |(j : ℝ)| + u) *
        Real.exp (-(rate / Real.sqrt 2) * Real.sqrt |(j : ℝ)|) *
        Real.exp (-(rate / Real.sqrt 2) * u) :=
  tp12c_exterior_ray_majorant |(j : ℝ)| u rate (abs_nonneg _) hu hrate

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

theorem tp12c_radial_exp_integrable (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun u : ℝ => Real.exp (-a * u)) (Ioi 0) := by
  exact integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0

theorem tp12c_radial_exp_integral (a : ℝ) (ha : 0 < a) :
    (∫ u : ℝ in Ioi 0, Real.exp (-a * u)) = 1 / a := by
  rw [integral_exp_mul_Ioi (neg_neg_of_pos ha)]
  simp

theorem tp12c_radial_first_moment_integrable (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun u : ℝ => u * Real.exp (-a * u)) (Ioi 0) := by
  have h : IntegrableOn (fun x : ℝ => Real.exp (-x) * x) (Ioi 0) := by
    have hh := Real.GammaIntegral_convergent (s := 2) (by norm_num)
    have he : (2 : ℝ) - 1 = 1 := by norm_num
    simpa only [he, Real.rpow_one] using hh
  have hscaled := (integrableOn_Ioi_comp_mul_left_iff
    (fun x : ℝ => Real.exp (-x) * x) 0 ha).2 (by simpa using h)
  have hc := hscaled.const_mul a⁻¹
  have he : (fun u : ℝ => u * Real.exp (-a * u)) =
      (fun u : ℝ => a⁻¹ * (Real.exp (-(a * u)) * (a * u))) := by
    funext u
    rw [neg_mul]
    field_simp [ha.ne']
    <;> ring
  rw [he]
  exact hc

theorem tp12c_radial_first_moment_integral (a : ℝ) (ha : 0 < a) :
    (∫ u : ℝ in Ioi 0, u * Real.exp (-a * u)) = 1 / a ^ 2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := 2) (r := a) (by norm_num) ha
  have hg : Real.Gamma 2 = 1 := by
    simpa using (Real.Gamma_nat_eq_factorial 1)
  rw [hg] at h
  norm_num [Real.rpow_two, Real.rpow_one, neg_mul] at h
  simpa only [neg_mul, one_div] using h

theorem tp12c_factored_majorant_integrable (s a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun u : ℝ => (Real.sqrt s + u) *
      Real.exp (-a * Real.sqrt s) * Real.exp (-a * u)) (Ioi 0) := by
  have h := ((tp12c_radial_exp_integrable a ha).const_mul (Real.sqrt s)).add
    (tp12c_radial_first_moment_integrable a ha)
  have he : (fun u : ℝ => (Real.sqrt s + u) *
      Real.exp (-a * Real.sqrt s) * Real.exp (-a * u)) =
      (fun u : ℝ => Real.exp (-a * Real.sqrt s) *
        (Real.sqrt s * Real.exp (-a * u) + u * Real.exp (-a * u))) := by
    funext u
    ring
  rw [he]
  exact h.const_mul (Real.exp (-a * Real.sqrt s))

theorem tp12c_factored_majorant_integral (s a : ℝ) (ha : 0 < a) :
    (∫ u : ℝ in Ioi 0, (Real.sqrt s + u) *
      Real.exp (-a * Real.sqrt s) * Real.exp (-a * u)) =
      Real.exp (-a * Real.sqrt s) * (Real.sqrt s / a + 1 / a ^ 2) := by
  have heq : (fun u : ℝ => (Real.sqrt s + u) *
      Real.exp (-a * Real.sqrt s) * Real.exp (-a * u)) =
      (fun u : ℝ => Real.exp (-a * Real.sqrt s) *
        (Real.sqrt s * Real.exp (-a * u) + u * Real.exp (-a * u))) := by
    funext u
    ring
  rw [heq, integral_const_mul, integral_add
    ((tp12c_radial_exp_integrable a ha).const_mul (Real.sqrt s))
    (tp12c_radial_first_moment_integrable a ha), integral_const_mul,
    tp12c_radial_exp_integral a ha, tp12c_radial_first_moment_integral a ha]
  ring

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

theorem tp12c_exp_neg_fourth_fifth (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-t) * (t ^ 5 + t ^ 4) ≤ 144 := by
  have h4 := Real.pow_div_factorial_le_exp t ht 4
  have h5 := Real.pow_div_factorial_le_exp t ht 5
  norm_num at h4 h5
  have hp : 0 < Real.exp t := Real.exp_pos _
  rw [Real.exp_neg]
  have h4' : t ^ 4 ≤ 24 * Real.exp t := by linarith
  have h5' : t ^ 5 ≤ 120 * Real.exp t := by linarith
  rw [mul_comm, ← div_eq_mul_inv]
  apply (div_le_iff₀ hp).2
  linarith

theorem tp12c_radial_inverse_square (s a : ℝ) (hs : 1 ≤ s) (ha : 0 < a) :
    Real.exp (-a * Real.sqrt s) * (Real.sqrt s / a + 1 / a ^ 2) ≤
      144 / (a ^ 6 * s ^ 2) := by
  have hs0 : 0 ≤ s := by linarith
  have hsq := Real.sq_sqrt hs0
  have h := tp12c_exp_neg_fourth_fifth (a * Real.sqrt s) (by positivity)
  have hd : 0 < a ^ 6 * s ^ 2 := by positivity
  apply (le_div_iff₀ hd).2
  calc
    _ = Real.exp (-(a * Real.sqrt s)) *
        ((a * Real.sqrt s) ^ 5 + (a * Real.sqrt s) ^ 4) := by
      rw [neg_mul]
      have hsa : s ^ 2 = Real.sqrt s ^ 4 := by calc
        s ^ 2 = (Real.sqrt s ^ 2) ^ 2 := congrArg (fun x : ℝ => x ^ 2) hsq.symm
        _ = Real.sqrt s ^ 4 := by ring
      rw [hsa]
      field_simp [ha.ne']
      <;> ring
    _ ≤ 144 := h

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

-- Manuscript (3.16), with the scalar threshold value given by continuity.
def tp12e_W (j : ℤ) (u : ℝ) : ℝ :=
  2 * (abs (j : ℝ) + u^2) / Real.sqrt (2 * abs (j : ℝ) + u^2)

theorem tp12e_W_positive (j : ℤ) (u : ℝ) (hu : 0 < u) :
    0 < tp12e_W j u := by
  exact tp12a_physical_envelope_positive (j : ℝ) u hu

theorem tp12e_W_growth (j : ℤ) (u : ℝ) (hu : 0 < u) :
    tp12e_W j u ≤ 2 * Real.sqrt (abs (j : ℝ) + u^2) := by
  exact tp12a_physical_envelope_growth (j : ℝ) u hu

theorem tp12e_W_scalar (u : ℝ) : tp12e_W 0 u = 2 * abs u := by
  unfold tp12e_W
  simp only [Int.cast_zero, abs_zero, zero_add, mul_zero, Real.sqrt_sq_eq_abs]
  by_cases h : u = 0
  · simp [h]
  · have ha : abs u ≠ 0 := abs_ne_zero.mpr h
    apply (div_eq_iff ha).2
    rw [mul_assoc, ← sq, sq_abs]

theorem tp12e_W_measurable (j : ℤ) : Measurable (tp12e_W j) := by
  unfold tp12e_W
  fun_prop

theorem tp12e_W_joint : Measurable (fun z : ℤ × ℝ => tp12e_W z.1 z.2) := by
  have hj : Measurable (fun z : ℤ × ℝ => (z.1 : ℝ)) :=
    (Measurable.of_discrete : Measurable (fun j : ℤ => (j : ℝ))).comp measurable_fst
  unfold tp12e_W
  fun_prop

theorem tp12e_weight_measurable :
    Measurable (MacM.EMB.C02.Hilbert.weight tp12e_W (fun j u => abs (j : ℝ) + u^2) 1) := by
  have hj : Measurable (fun z : ℤ × ℝ => (z.1 : ℝ)) :=
    (Measurable.of_discrete : Measurable (fun j : ℤ => (j : ℝ))).comp measurable_fst
  have hw := tp12e_W_joint
  unfold MacM.EMB.C02.Hilbert.weight
  fun_prop

end
end WP14.Terminal

-- Certified extension c77e566d9ac9df4bdbd29ea9ce3949ef54fccf94


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

-- Translation of the positive half-line, without an integrability assumption.
theorem tp12_translate_Ioi (g : ℝ → ℂ) (a : ℝ) :
    (∫ x in Ioi (0 : ℝ), g (x+a)) = ∫ x in Ioi a, g x := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) a).integral_comp
    (Homeomorph.addRight a).measurableEmbedding ((Ioi a).indicator g)
  rw [← integral_indicator measurableSet_Ioi]
  rw [← integral_indicator measurableSet_Ioi]
  rw [← h]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : 0 < x
  · rw [Set.indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx),
      Set.indicator_of_mem (show x+a ∈ Ioi a from by
        change a < x+a
        linarith)]
  · rw [Set.indicator_of_not_mem (show x ∉ Ioi (0 : ℝ) from hx),
      Set.indicator_of_not_mem (show x+a ∉ Ioi a from by
        change ¬ a < x+a
        linarith)]

-- For fixed positive p, change the second chiral coordinate q to E.
theorem tp12_energy_slice_substitution (g : ℝ → ℂ) (p : ℝ) :
    (∫ q in Ioi (0 : ℝ), g ((p+q)/2)) =
      (2 : ℝ) • ∫ E in Ioi (p/2), g E := by
  have h := integral_comp_mul_left_Ioi
    (fun x : ℝ => g (x+p/2)) (0 : ℝ) (b := (1/2 : ℝ)) (by norm_num)
  have he : (∫ q in Ioi (0 : ℝ), g ((p+q)/2)) =
      ∫ q in Ioi (0 : ℝ), g ((1/2 : ℝ)*q+p/2) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro q hq
    congr 1
    ring
  rw [he, h]
  norm_num
  rw [tp12_translate_Ioi]

theorem tp12_energy_slice_physical (f : ℝ → ℝ → ℂ) (p : ℝ) :
    (∫ q in Ioi (0 : ℝ), f ((p+q)/2) ((p-q)/2)) =
      (2 : ℝ) • ∫ E in Ioi (p/2), f E (p-E) := by
  rw [← tp12_energy_slice_substitution (fun E => f E (p-E)) p]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro q hq
  change f ((p+q)/2) ((p-q)/2) = f ((p+q)/2) (p-(p+q)/2)
  congr 1
  ring

end
end WP14.Terminal

-- Certified extension 430f5278e5d851a93dffd10dfbeda6ceadf44159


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

-- Certified extension f3e7cf7f65f9791a126ab91ced0518585f8f1579



namespace WP14.Terminal
noncomputable section

theorem tp12c_radial_nat_summable (a : ℝ) (ha : 0 < a) :
    Summable (fun n : ℕ =>
      Real.exp (-a * Real.sqrt (n : ℝ)) *
        (Real.sqrt (n : ℝ) / a + 1 / a ^ 2)) := by
  have hp : Summable (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hz : Summable (fun n : ℕ =>
      if n = 0 then 1 / a ^ 2 else 0) :=
    summable_of_ne_finset_zero (s := {0}) (by
      intro n hn
      simp_all)
  have hm := (hp.mul_left (144 / a ^ 6)).add hz
  refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ hm
  intro n
  by_cases hn : n = 0
  · subst n
    simp [Real.rpow_neg]
  · have hn' : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have h := tp12c_radial_inverse_square (n : ℝ) a hn' ha
    simp only [hn, if_false, add_zero]
    rw [Real.rpow_neg (by positivity), Real.rpow_two]
    convert h using 1 <;> ring

theorem tp12c_radial_spin_summable (a : ℝ) (ha : 0 < a) :
    Summable (fun j : ℤ =>
      Real.exp (-a * Real.sqrt |(j : ℝ)|) *
        (Real.sqrt |(j : ℝ)| / a + 1 / a ^ 2)) := by
  have h := tp12c_radial_nat_summable a ha
  let F : ℕ → ℝ := fun n =>
    Real.exp (-a * Real.sqrt (n : ℝ)) *
      (Real.sqrt (n : ℝ) / a + 1 / a ^ 2)
  have hF : Summable F := h
  let e : ℤ → ℕ × Bool := fun j => (j.natAbs, decide (0 ≤ j))
  have he : Function.Injective e := by
    intro i j hij
    have hab := congrArg Prod.fst hij
    have hsign := congrArg Prod.snd hij
    change i.natAbs = j.natAbs at hab
    change decide (0 ≤ i) = decide (0 ≤ j) at hsign
    have hiff : (0 ≤ i) ↔ (0 ≤ j) := by
      simpa only [decide_eq_decide] using hsign
    omega
  have hprod : Summable (fun p : ℕ × Bool => F p.1) := by
    have hn : ∀ p : ℕ × Bool, 0 ≤ F p.1 := by
      intro p
      dsimp [F]
      positivity
    apply (summable_prod_of_nonneg hn).2
    constructor
    · intro n
      apply summable_of_ne_finset_zero (s := Finset.univ)
      simp
    · simpa [tsum_fintype, Fintype.sum_bool, two_mul] using hF.add hF
  have hh := hprod.comp_injective he
  convert hh using 1
  funext j
  simp [e, F, Int.cast_natAbs]

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

-- Compare the physical thermal envelope to the already certified radial
-- majorant at rate one. The constant exp(1) absorbs the bounded region.
theorem tp12e_thermal_envelope_bound (j : ℤ) (u : ℝ) (hu : 0 < u) :
    tp12e_W j u * Real.exp (-(abs (j : ℝ) + u^2)) ≤
      (2 * Real.exp 1) * ((Real.sqrt (abs (j : ℝ)) + u) *
        Real.exp (-(1 / Real.sqrt 2) * Real.sqrt (abs (j : ℝ))) *
        Real.exp (-(1 / Real.sqrt 2) * u)) := by
  let E := abs (j : ℝ) + u^2
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hs := Real.sq_sqrt hE
  have he : -E ≤ 1 - Real.sqrt E := by nlinarith [sq_nonneg (Real.sqrt E - 1)]
  have hex := Real.exp_le_exp.mpr he
  rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg] at hex
  have hW := tp12e_W_growth j u hu
  have hR := tp12c_integer_spin_exterior_majorant j u 1 hu.le (by norm_num)
  change tp12e_W j u * Real.exp (-E) ≤ _
  calc
    _ ≤ (2 * Real.sqrt E) * (Real.exp 1 * Real.exp (-Real.sqrt E)) :=
      mul_le_mul hW hex (Real.exp_pos _).le (by positivity)
    _ = (2 * Real.exp 1) * (Real.sqrt E * Real.exp (-Real.sqrt E)) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [neg_mul, one_mul] using hR

theorem tp12e_thermal_envelope_row (j : ℤ) :
    IntegrableOn (fun u => tp12e_W j u * Real.exp (-(abs (j : ℝ) + u^2)))
      (Ioi 0) volume := by
  have ha : 0 < (1 : ℝ) / Real.sqrt 2 := by positivity
  have h := (tp12c_factored_majorant_integrable (abs (j : ℝ))
    (1 / Real.sqrt 2) ha).const_mul (2 * Real.exp 1)
  have hm : Measurable (fun u : ℝ =>
      tp12e_W j u * Real.exp (-(abs (j : ℝ) + u^2))) := by
    have hw := tp12e_W_measurable j
    fun_prop
  apply h.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
  have hp := tp12e_W_positive j u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp.le (Real.exp_pos _).le)]
  exact tp12e_thermal_envelope_bound j u hu

end
end WP14.Terminal

-- Certified extension c748857d8904d437453441a3739553d8d42a4ab6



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

-- Certified extension 4cc6f454af0e3b4f1c6a5c09fe55a1a11ff8be74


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

-- Certified extension 6f044568dd95a4e9af998cd77f8aa35726dd4b55



namespace WP14.Terminal
noncomputable section

theorem tp12c_exterior_spin_integrable (j : ℤ) (rate : ℝ) (hr : 0 < rate) :
    IntegrableOn (fun u : ℝ =>
      Real.sqrt (|(j : ℝ)| + u ^ 2) *
        Real.exp (-rate * Real.sqrt (|(j : ℝ)| + u ^ 2))) (Ioi 0) := by
  have ha : 0 < rate / Real.sqrt 2 := by positivity
  apply (tp12c_factored_majorant_integrable |(j : ℝ)| (rate / Real.sqrt 2) ha).mono'
  · exact (by fun_prop : Measurable (fun u : ℝ =>
      Real.sqrt (|(j : ℝ)| + u ^ 2) *
        Real.exp (-rate * Real.sqrt (|(j : ℝ)| + u ^ 2)))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact tp12c_integer_spin_exterior_majorant j u rate (le_of_lt hu) hr.le

theorem tp12c_exterior_spin_integral_bound (j : ℤ) (rate : ℝ) (hr : 0 < rate) :
    (∫ u : ℝ in Ioi 0, Real.sqrt (|(j : ℝ)| + u ^ 2) *
        Real.exp (-rate * Real.sqrt (|(j : ℝ)| + u ^ 2))) ≤
      Real.exp (-(rate / Real.sqrt 2) * Real.sqrt |(j : ℝ)|) *
        (Real.sqrt |(j : ℝ)| / (rate / Real.sqrt 2) +
          1 / (rate / Real.sqrt 2) ^ 2) := by
  have ha : 0 < rate / Real.sqrt 2 := by positivity
  rw [← tp12c_factored_majorant_integral |(j : ℝ)| (rate / Real.sqrt 2) ha]
  apply integral_mono_ae (tp12c_exterior_spin_integrable j rate hr)
    (tp12c_factored_majorant_integrable |(j : ℝ)| (rate / Real.sqrt 2) ha)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact tp12c_integer_spin_exterior_majorant j u rate (le_of_lt hu) hr.le

theorem tp12c_exterior_global_integrability (rate : ℝ) (hr : 0 < rate) :
    (∀ j : ℤ, IntegrableOn (fun u : ℝ =>
      Real.sqrt (|(j : ℝ)| + u ^ 2) *
        Real.exp (-rate * Real.sqrt (|(j : ℝ)| + u ^ 2))) (Ioi 0)) ∧
    Summable (fun j : ℤ => ∫ u : ℝ in Ioi 0,
      Real.sqrt (|(j : ℝ)| + u ^ 2) *
        Real.exp (-rate * Real.sqrt (|(j : ℝ)| + u ^ 2))) := by
  refine ⟨fun j => tp12c_exterior_spin_integrable j rate hr, ?_⟩
  have ha : 0 < rate / Real.sqrt 2 := by positivity
  refine Summable.of_nonneg_of_le (fun j => integral_nonneg (fun u => by positivity))
    (fun j => tp12c_exterior_spin_integral_bound j rate hr)
    (tp12c_radial_spin_summable (rate / Real.sqrt 2) ha)

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open Wariorge.WeakStarFixedPoint
open MacM.EMB.C02.Hilbert

theorem tp12e_thermal_envelope_summable :
    Summable (fun j : ℤ => ∫ u in Ioi (0 : ℝ),
      tp12e_W j u * Real.exp (-(abs (j : ℝ) + u^2)) ∂volume) := by
  let a : ℝ := 1 / Real.sqrt 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hs := (tp12c_radial_spin_summable a ha).mul_left (2 * Real.exp 1)
  refine Summable.of_nonneg_of_le ?_ ?_ hs
  · intro j
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    exact mul_nonneg (tp12e_W_positive j u hu).le (Real.exp_pos _).le
  · intro j
    rw [← tp12c_factored_majorant_integral (abs (j : ℝ)) a ha,
      ← integral_const_mul]
    apply integral_mono_ae (tp12e_thermal_envelope_row j)
      ((tp12c_factored_majorant_integrable (abs (j : ℝ)) a ha).const_mul (2 * Real.exp 1))
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    exact tp12e_thermal_envelope_bound j u hu

theorem tp12e_halfline_measure :
    μh = (volume : Measure ℝ).restrict (Ioi 0) := by
  unfold μh
  apply Measure.restrict_congr_set
  have hne : ∀ᵐ u : ℝ ∂(volume : Measure ℝ), u ≠ 0 := by
    rw [ae_iff]
    simpa only [not_ne_iff] using (measure_singleton (0 : ℝ) : (volume : Measure ℝ) {0} = 0)
  filter_upwards [hne] with u hu
  apply propext
  change (0 ≤ u ↔ 0 < u)
  exact ⟨fun h => lt_of_le_of_ne h (Ne.symm hu), le_of_lt⟩

theorem tp12e_thermal_weight_finite :
    (∑' j : ℤ, ∫⁻ u, weight tp12e_W
      (fun k v => abs (k : ℝ) + v^2) 1 (j,u) ∂μh) < ⊤ := by
  rw [tp12e_halfline_measure]
  have hn (j : ℤ) : 0 ≤ ∫ u in Ioi (0 : ℝ),
      tp12e_W j u * Real.exp (-(abs (j : ℝ) + u^2)) ∂volume := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    exact mul_nonneg (tp12e_W_positive j u hu).le (Real.exp_pos _).le
  have he (j : ℤ) :
      (∫⁻ u, weight tp12e_W (fun k v => abs (k : ℝ) + v^2) 1 (j,u)
        ∂((volume : Measure ℝ).restrict (Ioi 0))) =
      ENNReal.ofReal (∫ u in Ioi (0 : ℝ),
        tp12e_W j u * Real.exp (-(abs (j : ℝ) + u^2)) ∂volume) := by
    simp only [weight, neg_mul, one_mul]
    exact (ofReal_integral_eq_lintegral_ofReal (tp12e_thermal_envelope_row j)
      (by
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
        exact mul_nonneg (tp12e_W_positive j u hu).le (Real.exp_pos _).le)).symm
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg hn tp12e_thermal_envelope_summable]
  exact ENNReal.ofReal_lt_top

end
end WP14.Terminal

-- Certified extension 7409b8a0acb41589195495527c57b3c80bb4a9a0


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

def tp12_cosGaussian (y x : ℝ) (a : ℂ) (u : ℝ) : ℂ :=
  Complex.cos (a * (u : ℂ)) *
    Complex.exp (-(Real.pi : ℂ) * Complex.mk y x * (u : ℂ)^2)

theorem tp12_cosGaussian_average (y x : ℝ) (a : ℂ) (u : ℝ) :
    tp12_cosGaussian y x a u =
      (tp12_gaussFactor y x a u + tp12_gaussFactor y x (-a) u) / 2 := by
  unfold tp12_cosGaussian tp12_gaussFactor
  rw [Complex.cos]
  simp only [mul_neg, neg_mul]
  ring_nf

theorem tp12_cosGaussian_integrable (y x : ℝ) (hy : 0 < y) (a : ℂ) :
    Integrable (tp12_cosGaussian y x a) := by
  have he : tp12_cosGaussian y x a = fun u =>
      (tp12_gaussFactor y x a u + tp12_gaussFactor y x (-a) u) * (2 : ℂ)⁻¹ := by
    funext u
    rw [tp12_cosGaussian_average, div_eq_mul_inv]
  rw [he]
  exact ((tp12_gaussFactor_integrable y x hy a).add
    (tp12_gaussFactor_integrable y x hy (-a))).mul_const _

theorem tp12_cosGaussian_integral (y x : ℝ) (hy : 0 < y) (a : ℂ) :
    (∫ u : ℝ, tp12_cosGaussian y x a u) = tp12_gaussValue y x a := by
  have he : tp12_cosGaussian y x a = fun u =>
      (tp12_gaussFactor y x a u + tp12_gaussFactor y x (-a) u) * (2 : ℂ)⁻¹ := by
    funext u
    rw [tp12_cosGaussian_average, div_eq_mul_inv]
  have hn : tp12_gaussValue y x (-a) = tp12_gaussValue y x a := by
    unfold tp12_gaussValue
    rw [neg_sq]
  rw [he, integral_mul_const, integral_add
    (tp12_gaussFactor_integrable y x hy a)
    (tp12_gaussFactor_integrable y x hy (-a)),
    tp12_gaussFactor_integral y x hy a,
    tp12_gaussFactor_integral y x hy (-a), hn]
  ring

theorem tp12_balanced_cosine_product (y x : ℝ) (hy : 0 < y) (a b : ℂ) :
    (∫ w : ℝ × ℝ,
      (tp12_cosGaussian y (-x) a w.1 * tp12_cosGaussian y x b w.2 -
       tp12_cosGaussian y (-x) 0 w.1 * tp12_cosGaussian y x 0 w.2)
      ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) =
    tp12_gaussValue y (-x) a * tp12_gaussValue y x b -
      tp12_gaussValue y (-x) 0 * tp12_gaussValue y x 0 := by
  rw [integral_sub ((tp12_cosGaussian_integrable y (-x) hy a).mul_prod
    (tp12_cosGaussian_integrable y x hy b))
    ((tp12_cosGaussian_integrable y (-x) hy 0).mul_prod
    (tp12_cosGaussian_integrable y x hy 0))]
  rw [integral_prod_mul, integral_prod_mul]
  simp only [tp12_cosGaussian_integral _ _ hy]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

theorem tp12_even_half_integral (g : ℝ → ℂ) (hg : Integrable g)
    (he : ∀ x, g (-x) = g x) :
    (∫ x : ℝ, g x) = 2 * ∫ x in Ioi (0 : ℝ), g x := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (Homeomorph.neg ℝ).measurableEmbedding ((Ioi (0 : ℝ)).indicator g)
  have hn : (∫ x in Iio (0 : ℝ), g x) = ∫ x in Ioi (0 : ℝ), g x := by
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi, ← h]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x < 0
    · rw [Set.indicator_of_mem (show x ∈ Iio (0 : ℝ) from hx),
        Set.indicator_of_mem (show -x ∈ Ioi (0 : ℝ) from neg_pos.mpr hx), he]
    · rw [Set.indicator_of_not_mem (show x ∉ Iio (0 : ℝ) from hx),
        Set.indicator_of_not_mem (show -x ∉ Ioi (0 : ℝ) from by
          change ¬ 0 < -x
          linarith)]
  have hz : (∫ x in Ici (0 : ℝ), g x) = ∫ x in Ioi (0 : ℝ), g x :=
    integral_Ici_eq_integral_Ioi
  have hc := integral_add_compl (s := Iio (0 : ℝ)) measurableSet_Iio hg
  rw [compl_Iio, hz, hn] at hc
  rw [← hc]
  ring

theorem tp12_cosGaussian_even (y x : ℝ) (a : ℂ) (u : ℝ) :
    tp12_cosGaussian y x a (-u) = tp12_cosGaussian y x a u := by
  unfold tp12_cosGaussian
  rw [Complex.ofReal_neg, mul_neg, Complex.cos_neg, neg_sq]

theorem tp12_cosGaussian_half (y x : ℝ) (hy : 0 < y) (a : ℂ) :
    tp12_gaussValue y x a =
      2 * ∫ u in Ioi (0 : ℝ), tp12_cosGaussian y x a u := by
  rw [← tp12_cosGaussian_integral y x hy a]
  exact tp12_even_half_integral _ (tp12_cosGaussian_integrable y x hy a)
    (tp12_cosGaussian_even y x a)

theorem tp12_balanced_cosine_quadrant (y x : ℝ) (hy : 0 < y) (a b : ℂ) :
    (∫ w : ℝ × ℝ,
      (tp12_cosGaussian y (-x) a w.1 * tp12_cosGaussian y x b w.2 -
       tp12_cosGaussian y (-x) 0 w.1 * tp12_cosGaussian y x 0 w.2)
      ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) =
    4 * (∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ),
      (tp12_cosGaussian y (-x) a u * tp12_cosGaussian y x b v -
       tp12_cosGaussian y (-x) 0 u * tp12_cosGaussian y x 0 v)) := by
  rw [tp12_balanced_cosine_product y x hy a b]
  simp only [tp12_cosGaussian_half _ _ hy]
  have h (u : ℝ) :
      (∫ v in Ioi (0 : ℝ),
        (tp12_cosGaussian y (-x) a u * tp12_cosGaussian y x b v -
         tp12_cosGaussian y (-x) 0 u * tp12_cosGaussian y x 0 v)) =
      tp12_cosGaussian y (-x) a u * (∫ v in Ioi (0 : ℝ), tp12_cosGaussian y x b v) -
      tp12_cosGaussian y (-x) 0 u * (∫ v in Ioi (0 : ℝ), tp12_cosGaussian y x 0 v) := by
    rw [integral_sub ((tp12_cosGaussian_integrable y x hy b).integrableOn.const_mul _)
      ((tp12_cosGaussian_integrable y x hy 0).integrableOn.const_mul _),
      integral_const_mul, integral_const_mul]
  simp_rw [h]
  rw [integral_sub ((tp12_cosGaussian_integrable y (-x) hy a).integrableOn.mul_const _)
    ((tp12_cosGaussian_integrable y (-x) hy 0).integrableOn.mul_const _),
    integral_mul_const, integral_mul_const]
  ring

end
end WP14.Terminal

-- Certified extension e56f4e5f3309f8476665120903f28b255de06b43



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

-- Certified extension 44e4dd8fd098ad4c10590afe10f6c5bedc6ddeba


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

-- Certified extension 4502508218d9ee83898c49441f11107315ede80a



namespace WP14.Terminal
noncomputable section

theorem tp12c_exterior_reciprocal_integrability
    (p : ℤ → ℝ → ℝ) (C rate : ℝ)
    (hC : 0 < C) (hr : 0 < rate)
    (hm : ∀ j, Measurable (p j))
    (hlower : ∀ (j : ℤ) (u : ℝ), 0 < u →
      C * Real.exp (rate * Real.sqrt (|(j : ℝ)| + u ^ 2)) ≤
      Real.sqrt (|(j : ℝ)| + u ^ 2) * p j u) :
    (∀ j : ℤ, IntegrableOn (fun u : ℝ => (p j u)⁻¹) (Ioi 0)) ∧
    Summable (fun j : ℤ => ∫ u : ℝ in Ioi 0, (p j u)⁻¹) := by
  let G : ℤ → ℝ → ℝ := fun j u =>
    Real.sqrt (|(j : ℝ)| + u ^ 2) *
      Real.exp (-rate * Real.sqrt (|(j : ℝ)| + u ^ 2))
  have hG := tp12c_exterior_global_integrability rate hr
  have hdom (j : ℤ) (u : ℝ) (hu : 0 < u) :
      0 ≤ (p j u)⁻¹ ∧ (p j u)⁻¹ ≤ C⁻¹ * G j u := by
    let x := Real.sqrt (|(j : ℝ)| + u ^ 2)
    have hx : 0 < x := by
      dsimp [x]
      apply Real.sqrt_pos.2
      positivity
    have hl : C * Real.exp (rate * x) ≤ x * p j u := hlower j u hu
    have he : 0 < Real.exp (rate * x) := Real.exp_pos _
    have hp : 0 < p j u := by
      by_contra! hn
      have hnp := mul_nonpos_of_nonneg_of_nonpos hx.le hn
      have hpos := mul_pos hC he
      linarith
    refine ⟨inv_nonneg.mpr hp.le, ?_⟩
    change (p j u)⁻¹ ≤ C⁻¹ * (x * Real.exp (-rate * x))
    rw [neg_mul, Real.exp_neg, ← one_div]
    apply (div_le_iff₀ hp).2
    have hh := mul_le_mul_of_nonneg_left hl
      (inv_nonneg.mpr (mul_nonneg hC.le he.le))
    have hc : (C * Real.exp (rate * x))⁻¹ *
        (C * Real.exp (rate * x)) = 1 := by
      field_simp [hC.ne', he.ne']
    rw [hc] at hh
    rw [mul_inv] at hh
    convert hh using 1 <;> ring
  have hi (j : ℤ) : IntegrableOn (fun u : ℝ => (p j u)⁻¹) (Ioi 0) := by
    apply ((hG.1 j).const_mul C⁻¹).mono' (hm j).inv.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    obtain ⟨hn, hb⟩ := hdom j u hu
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact hb
  refine ⟨hi, ?_⟩
  have hs : Summable (fun j : ℤ => C⁻¹ * ∫ u : ℝ in Ioi 0, G j u) :=
    hG.2.mul_left C⁻¹
  apply Summable.of_nonneg_of_le _ _ hs
  · intro j
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (hdom j u hu).1
  · intro j
    rw [← integral_const_mul]
    apply integral_mono_ae (hi j) ((hG.1 j).const_mul C⁻¹)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (hdom j u hu).2

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

-- The prescribed scalar threshold atom, supported at one index.
def tp12e_thresholdMass (K : ℕ) (z : ℤ × ℕ) : ℝ :=
  if z = (0, 0) then (K : ℝ) else 0

theorem tp12e_thresholdMass_thermal (K : ℕ) (b : ℝ) :
    Summable (fun z : ℤ × ℕ => abs (tp12e_thresholdMass K z) *
      Real.exp (-b * (0 : ℝ))) := by
  apply summable_of_ne_finset_zero (s := {(0, 0)})
  intro z hz
  have h : z ≠ (0, 0) := by simpa using hz
  unfold tp12e_thresholdMass
  rw [if_neg h, abs_zero, zero_mul]

def tp12e_thresholdDiscrete (K : ℕ) : TP11SignedDiscrete where
  energy := fun _ => 0
  mass := tp12e_thresholdMass K
  thermal := fun b _ => tp12e_thresholdMass_thermal K b

theorem tp12e_thresholdMass_exact (K : ℕ) :
    (tp12e_thresholdDiscrete K).mass (0, 0) = (K : ℝ) := by
  simp [tp12e_thresholdDiscrete, tp12e_thresholdMass]

theorem tp12e_thresholdMass_off (K : ℕ) (z : ℤ × ℕ)
    (hz : z ≠ (0, 0)) : (tp12e_thresholdDiscrete K).mass z = 0 := by
  change tp12e_thresholdMass K z = 0
  unfold tp12e_thresholdMass
  exact if_neg hz

end
end WP14.Terminal

-- Certified extension bbca6f28e0a190472e7060ee04bff4ed1e374cfa


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

def tp12_energyPhase (y x E J : ℝ) : ℂ :=
  Complex.exp (-(2 * (Real.pi : ℂ)) * Complex.mk (y*E) (-x*J))

theorem tp12_energyPhase_chiral (y x u v : ℝ) :
    tp12_energyPhase y x (tp12_contEnergy u v) (tp12_contSpin u v) =
      Complex.exp (-(Real.pi : ℂ) * Complex.mk y (-x) * (u : ℂ)^2) *
      Complex.exp (-(Real.pi : ℂ) * Complex.mk y x * (v : ℂ)^2) := by
  rw [← Complex.exp_add]
  unfold tp12_energyPhase tp12_contEnergy tp12_contSpin
  congr 1
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring

theorem tp12_physical_cosine_integrand (m y x z j u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    tp12_energyPhase y x (tp12_contEnergy u v) (tp12_contSpin u v) *
      tp12_physicalCosine m z j (tp12_contEnergy u v) (tp12_contSpin u v) =
    tp12_cosGaussian y (-x) (tp12_chiralFrequency m (z+j)) u *
      tp12_cosGaussian y x (tp12_chiralFrequency m (z-j)) v -
    tp12_cosGaussian y (-x) 0 u * tp12_cosGaussian y x 0 v := by
  rw [tp12_energyPhase_chiral, tp12_physicalCosine_chiral m z j u v hu hv]
  unfold tp12_cosGaussian
  simp only [zero_mul, Complex.cos_zero, one_mul]
  ring

theorem tp12_physical_chiral_integral (m y x z j : ℝ)
    (hm : m ≠ 0) (hy : 0 < y) :
    tp12_balancedRowProfile m y x z j =
      ((Real.sqrt y : ℝ) : ℂ) / (m : ℂ) *
      (4 * (∫ p in Ioi (0 : ℝ), ∫ q in Ioi (0 : ℝ),
        (1 / (4 * Real.sqrt (p*q))) •
          (tp12_energyPhase y x ((p+q)/2) ((p-q)/2) *
            tp12_physicalCosine m z j ((p+q)/2) ((p-q)/2)))) := by
  rw [← tp12_physicalGaussian_product m y x z j hm hy]
  have h := tp12_balanced_cosine_product y x hy
    (tp12_chiralFrequency m (z+j)) (tp12_chiralFrequency m (z-j))
  have hg : (∫ w, tp12_balancedGaussian y x (tp12_chiralFrequency m (z+j))
        (tp12_chiralFrequency m (z-j)) w
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) =
      tp12_gaussValue y (-x) (tp12_chiralFrequency m (z+j)) *
        tp12_gaussValue y x (tp12_chiralFrequency m (z-j)) -
      tp12_gaussValue y (-x) 0 * tp12_gaussValue y x 0 := by
    rw [integral_prod _ (tp12_balancedGaussian_integrable y x hy _ _)]
    exact tp12_balanced_gaussian_iterated y x hy _ _
  rw [hg, ← h, tp12_balanced_cosine_quadrant y x hy,
    ← tp12_physical_quadrant_density m z j (tp12_energyPhase y x)]
  congr 2
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  exact (tp12_physical_cosine_integrand m y x z j u v
    (le_of_lt hu) (le_of_lt hv)).symm

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

def tp12_energyDensity (m y x z j E J : ℝ) : ℂ :=
  (1 / (2 * Real.sqrt (E^2-J^2))) •
    (tp12_energyPhase y x E J * tp12_physicalCosine m z j E J)

theorem tp12_chiral_to_energy_slice (m y x z j p : ℝ) :
    (∫ q in Ioi (0 : ℝ), (1 / (4 * Real.sqrt (p*q))) •
      (tp12_energyPhase y x ((p+q)/2) ((p-q)/2) *
        tp12_physicalCosine m z j ((p+q)/2) ((p-q)/2))) =
    ∫ E in Ioi (p/2), tp12_energyDensity m y x z j E (p-E) := by
  let f : ℝ → ℝ → ℂ := fun E J =>
    (1 / (4 * Real.sqrt ((E+J)*(E-J)))) •
      (tp12_energyPhase y x E J * tp12_physicalCosine m z j E J)
  have h := tp12_energy_slice_physical f p
  have he : (∫ q in Ioi (0 : ℝ), (1 / (4 * Real.sqrt (p*q))) •
      (tp12_energyPhase y x ((p+q)/2) ((p-q)/2) *
        tp12_physicalCosine m z j ((p+q)/2) ((p-q)/2))) =
      ∫ q in Ioi (0 : ℝ), f ((p+q)/2) ((p-q)/2) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro q hq
    have h1 : (p+q)/2 + (p-q)/2 = p := by ring
    have h2 : (p+q)/2 - (p-q)/2 = q := by ring
    simp only [f, h1, h2]
  rw [he, h, ← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro E hE
  change (2 : ℝ) • ((1 / (4 * Real.sqrt ((E+(p-E))*(E-(p-E))))) •
    (tp12_energyPhase y x E (p-E) * tp12_physicalCosine m z j E (p-E))) = _
  rw [smul_smul]
  unfold tp12_energyDensity
  have heq : (E+(p-E))*(E-(p-E)) = E^2-(p-E)^2 := by ring
  rw [heq]
  congr 1
  ring

theorem tp12_physical_energy_slice_integral (m y x z j : ℝ)
    (hm : m ≠ 0) (hy : 0 < y) :
    tp12_balancedRowProfile m y x z j =
      ((Real.sqrt y : ℝ) : ℂ) / (m : ℂ) *
      (4 * (∫ p in Ioi (0 : ℝ), ∫ E in Ioi (p/2),
        tp12_energyDensity m y x z j E (p-E))) := by
  rw [tp12_physical_chiral_integral m y x z j hm hy]
  simp_rw [tp12_chiral_to_energy_slice]

theorem tp12_energy_wedge_swap (g : ℝ → ℝ → ℂ)
    (hg : Integrable (fun w : ℝ × ℝ =>
      (Ioi (w.1/2)).indicator (g w.1) w.2)
      (((volume : Measure ℝ).restrict (Ioi 0)).prod (volume : Measure ℝ))) :
    (∫ p in Ioi (0 : ℝ), ∫ E in Ioi (p/2), g p E) =
      ∫ E : ℝ, ∫ p in Ioi (0 : ℝ),
        (Ioi (p/2)).indicator (g p) E := by
  calc
    _ = ∫ p in Ioi (0 : ℝ), ∫ E : ℝ,
        (Ioi (p/2)).indicator (g p) E := by
      simp_rw [integral_indicator measurableSet_Ioi]
    _ = _ := integral_integral_swap hg

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

theorem tp12_square_density_integrable (g : ℝ → ℂ)
    (hg : IntegrableOn g (Ioi 0)) :
    IntegrableOn (fun q : ℝ => (1 / (2 * Real.sqrt q)) • g (Real.sqrt q))
      (Ioi 0) := by
  let f : ℝ → ℂ := fun q => (1 / (2 * Real.sqrt q)) • g (Real.sqrt q)
  apply (integrableOn_Ioi_comp_rpow_iff f (p := (2 : ℝ)) (by norm_num)).mp
  apply hg.congr_fun
  · intro u hu
    have hu' : 0 < u := hu
    have hs : Real.sqrt (u ^ (2 : ℝ)) = u := by
      rw [Real.rpow_two, Real.sqrt_sq_eq_abs, abs_of_pos hu']
    change g u = (|(2 : ℝ)| * u ^ ((2 : ℝ)-1)) • f (u ^ (2 : ℝ))
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), show (2 : ℝ)-1 = 1 by norm_num,
      Real.rpow_one]
    dsimp [f]
    rw [hs, ← mul_assoc, ← Complex.ofReal_mul]
    have hc : 2*u*(1/(2*u)) = 1 := by field_simp [hu'.ne']
    rw [hc, Complex.ofReal_one, one_mul]
  · exact measurableSet_Ioi

def tp12_squareCosGaussian (y x : ℝ) (a : ℂ) (p : ℝ) : ℂ :=
  (1 / (2 * Real.sqrt p)) • tp12_cosGaussian y x a (Real.sqrt p)

theorem tp12_squareCosGaussian_integrable (y x : ℝ) (hy : 0 < y) (a : ℂ) :
    IntegrableOn (tp12_squareCosGaussian y x a) (Ioi 0) :=
  tp12_square_density_integrable _ (tp12_cosGaussian_integrable y x hy a).integrableOn

theorem tp12_balanced_square_product_integrable (y x : ℝ) (hy : 0 < y) (a b : ℂ) :
    Integrable (fun w : ℝ × ℝ =>
      tp12_squareCosGaussian y (-x) a w.1 * tp12_squareCosGaussian y x b w.2 -
      tp12_squareCosGaussian y (-x) 0 w.1 * tp12_squareCosGaussian y x 0 w.2)
      (((volume : Measure ℝ).restrict (Ioi 0)).prod
        ((volume : Measure ℝ).restrict (Ioi 0))) := by
  exact ((tp12_squareCosGaussian_integrable y (-x) hy a).mul_prod
    (tp12_squareCosGaussian_integrable y x hy b)).sub
    ((tp12_squareCosGaussian_integrable y (-x) hy 0).mul_prod
    (tp12_squareCosGaussian_integrable y x hy 0))

end
end WP14.Terminal

-- Certified extension b5258cfbc90fa6a98afa5adae11ddef4b9562dc5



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

-- Certified extension 6ba04ace9167fee739035d13384f2f4cfc9cbad4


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

-- Certified extension dd98f77bbd304e97644b63875b250b18eb220467



namespace WP14.Terminal
noncomputable section

-- A finite spin and bounded radial correction to the exterior envelope.
theorem tp12c_compact_envelope_integrable (S : Finset ℤ) (U M : ℝ)
    (j : ℤ) :
    IntegrableOn (fun u : ℝ =>
      if j ∈ S then (Ioc (0 : ℝ) U).indicator (fun _ => M) u else 0)
      (Ioi 0) := by
  classical
  by_cases hj : j ∈ S
  · simp only [hj, if_true]
    have h : IntegrableOn (fun _ : ℝ => M) (Ioc 0 U) :=
      integrableOn_const.mpr (Or.inr (by simp))
    exact (h.integrable_indicator measurableSet_Ioc).integrableOn
  · simp [hj]

theorem tp12c_compact_envelope_summable (S : Finset ℤ) (U M : ℝ) :
    Summable (fun j : ℤ => ∫ u : ℝ in Ioi 0,
      if j ∈ S then (Ioc (0 : ℝ) U).indicator (fun _ => M) u else 0) := by
  classical
  apply summable_of_ne_finset_zero (s := S)
  intro j hj
  simp [hj]

-- Combine a bounded interior with the actual exterior majorant.
theorem tp12c_reciprocal_compact_exterior
    (p : ℤ → ℝ → ℝ) (S : Finset ℤ) (U M C rate : ℝ)
    (hM : 0 ≤ M) (hC : 0 < C) (hr : 0 < rate)
    (hm : ∀ j, Measurable (p j))
    (hp : ∀ j u, 0 < u → 0 < p j u)
    (hint : ∀ j u, j ∈ S → 0 < u → u ≤ U → (p j u)⁻¹ ≤ M)
    (hext : ∀ j u, 0 < u → (j ∉ S ∨ U < u) →
      (p j u)⁻¹ ≤ C⁻¹ * (Real.sqrt (|(j : ℝ)| + u ^ 2) *
        Real.exp (-rate * Real.sqrt (|(j : ℝ)| + u ^ 2)))) :
    (∀ j : ℤ, IntegrableOn (fun u : ℝ => (p j u)⁻¹) (Ioi 0)) ∧
    Summable (fun j : ℤ => ∫ u : ℝ in Ioi 0, (p j u)⁻¹) := by
  classical
  let G : ℤ → ℝ → ℝ := fun j u =>
    Real.sqrt (|(j : ℝ)| + u ^ 2) *
      Real.exp (-rate * Real.sqrt (|(j : ℝ)| + u ^ 2))
  let B : ℤ → ℝ → ℝ := fun j u =>
    if j ∈ S then (Ioc (0 : ℝ) U).indicator (fun _ => M) u else 0
  have hG := tp12c_exterior_global_integrability rate hr
  have hB (j : ℤ) : IntegrableOn (B j) (Ioi 0) :=
    tp12c_compact_envelope_integrable S U M j
  have hE (j : ℤ) : IntegrableOn (fun u => C⁻¹ * G j u + B j u) (Ioi 0) :=
    ((hG.1 j).const_mul C⁻¹).add (hB j)
  have hdom (j : ℤ) (u : ℝ) (hu : 0 < u) :
      (p j u)⁻¹ ≤ C⁻¹ * G j u + B j u := by
    have hg : 0 ≤ C⁻¹ * G j u := by dsimp [G]; positivity
    by_cases hj : j ∈ S
    · by_cases hU : u ≤ U
      · have hb : B j u = M := by simp [B, hj, Set.indicator_of_mem, show u ∈ Ioc 0 U from ⟨hu,hU⟩]
        rw [hb]
        linarith [hint j u hj hu hU]
      · have hb : B j u = 0 := by
          simp [B, hj, show u ∉ Ioc 0 U from fun h => hU h.2]
        rw [hb, add_zero]
        exact hext j u hu (Or.inr (lt_of_not_ge hU))
    · have hb : B j u = 0 := by simp [B, hj]
      rw [hb, add_zero]
      exact hext j u hu (Or.inl hj)
  have hi (j : ℤ) : IntegrableOn (fun u : ℝ => (p j u)⁻¹) (Ioi 0) := by
    apply (hE j).mono' (hm j).inv.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hp j u hu).le)]
    exact hdom j u hu
  refine ⟨hi, ?_⟩
  have hs : Summable (fun j : ℤ =>
      C⁻¹ * (∫ u : ℝ in Ioi 0, G j u) + ∫ u : ℝ in Ioi 0, B j u) :=
    (hG.2.mul_left C⁻¹).add (tp12c_compact_envelope_summable S U M)
  apply Summable.of_nonneg_of_le _ _ hs
  · intro j
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact inv_nonneg.mpr (hp j u hu).le
  · intro j
    rw [← integral_const_mul, ← integral_add ((hG.1 j).const_mul C⁻¹) (hB j)]
    apply integral_mono_ae (hi j) (hE j)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact hdom j u hu

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

theorem tp12c_scaled_reciprocal_integral (p : ℝ → ℝ) (K : ℝ)
    (hK : 0 < K) :
    (∫ u : ℝ in Ioi 0, (K * p u)⁻¹) =
      K⁻¹ * (∫ u : ℝ in Ioi 0, (p u)⁻¹) := by
  simp only [mul_inv, integral_const_mul]

theorem tp12c_scaled_reciprocal_budget (p : ℤ → ℝ → ℝ) (K : ℝ)
    (hK : 0 < K)
    (hi : ∀ j, IntegrableOn (fun u : ℝ => (p j u)⁻¹) (Ioi 0))
    (hs : Summable (fun j : ℤ => ∫ u : ℝ in Ioi 0, (p j u)⁻¹)) :
    (∀ j, IntegrableOn (fun u : ℝ => (K * p j u)⁻¹) (Ioi 0)) ∧
    Summable (fun j : ℤ => ∫ u : ℝ in Ioi 0, (K * p j u)⁻¹) ∧
    (∑' j : ℤ, ∫ u : ℝ in Ioi 0, (K * p j u)⁻¹) =
      K⁻¹ * (∑' j : ℤ, ∫ u : ℝ in Ioi 0, (p j u)⁻¹) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    simpa only [mul_inv] using (hi j).const_mul K⁻¹
  · simpa only [tp12c_scaled_reciprocal_integral _ K hK] using hs.mul_left K⁻¹
  · simp only [tp12c_scaled_reciprocal_integral _ K hK, tsum_mul_left]

theorem tp12c_large_K_budget (C B : ℝ) :
    ∃ K0 : ℕ, ∀ K : ℕ, K0 ≤ K →
      0 < (K : ℝ) ∧ (C / 8) * ((K : ℝ)⁻¹ * B) ≤ 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (C / 8 * B))
  refine ⟨N, fun K hK => ?_⟩
  have hn : (N : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hp : 0 < (K : ℝ) := by linarith [le_max_left (1 : ℝ) (C / 8 * B)]
  refine ⟨hp, ?_⟩
  calc
    _ = (C / 8 * B) / (K : ℝ) := by ring
    _ ≤ 1 := (div_le_iff₀ hp).2 (by
      rw [one_mul]
      linarith [le_max_right (1 : ℝ) (C / 8 * B)])

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

-- Reserve index zero in every row; shift the prescribed seed without
-- changing its spin, energy, or signed multiplicity.
def tp12e_combinedEnergy (S : TP11SignedDiscrete) (z : ℤ × ℕ) : ℝ :=
  match z.2 with
  | 0 => 0
  | n + 1 => S.energy (z.1, n)

def tp12e_combinedMass (S : TP11SignedDiscrete) (K : ℕ) (z : ℤ × ℕ) : ℝ :=
  match z.2 with
  | 0 => tp12e_thresholdMass K z
  | n + 1 => S.mass (z.1, n)

theorem tp12e_combined_seed_exact (S : TP11SignedDiscrete) (K : ℕ)
    (j : ℤ) (n : ℕ) :
    tp12e_combinedEnergy S (j, n+1) = S.energy (j,n) ∧
    tp12e_combinedMass S K (j,n+1) = S.mass (j,n) := by
  exact ⟨rfl, rfl⟩

theorem tp12e_combined_threshold_exact (S : TP11SignedDiscrete) (K : ℕ) :
    tp12e_combinedEnergy S (0,0) = 0 ∧
    tp12e_combinedMass S K (0,0) = (K : ℝ) := by
  refine ⟨rfl, ?_⟩
  exact tp12e_thresholdMass_exact K

theorem tp12e_combined_other_zero (S : TP11SignedDiscrete) (K : ℕ)
    (j : ℤ) (hj : j ≠ 0) :
    tp12e_combinedMass S K (j,0) = 0 := by
  change tp12e_thresholdMass K (j,0) = 0
  apply tp12e_thresholdMass_off
  intro h
  exact hj (congrArg Prod.fst h)

theorem tp12e_combined_thermal (S : TP11SignedDiscrete) (K : ℕ)
    (b : ℝ) (hb : 0 < b) :
    Summable (fun z : ℤ × ℕ => abs (tp12e_combinedMass S K z) *
      Real.exp (-b * tp12e_combinedEnergy S z)) := by
  let f : ℤ × ℕ → ℝ := fun z =>
    abs (tp12e_combinedMass S K z) * Real.exp (-b * tp12e_combinedEnergy S z)
  have hseed := S.thermal b hb
  have hzero := tp12e_thresholdMass_thermal K b
  have hrows : ∀ j : ℤ, Summable (fun n : ℕ => f (j,n)) := by
    intro j
    apply (summable_nat_add_iff 1).mp
    simpa [f, tp12e_combinedMass, tp12e_combinedEnergy, Nat.add_comm] using hseed.prod_factor j
  apply summable_prod_of_nonneg (fun z => by dsimp [f]; positivity) |>.mpr
  refine ⟨hrows, ?_⟩
  have hsum : ∀ j : ℤ, (∑' n : ℕ, f (j,n)) =
      (abs (tp12e_thresholdMass K (j,0)) * Real.exp (-b * (0 : ℝ))) +
      ∑' n : ℕ, abs (S.mass (j,n)) * Real.exp (-b * S.energy (j,n)) := by
    intro j
    rw [← (hrows j).sum_add_tsum_nat_add 1]
    simp [f, tp12e_combinedMass, tp12e_combinedEnergy, Nat.add_comm]
  change Summable (fun j : ℤ => ∑' n : ℕ, f (j,n))
  simp_rw [hsum]
  exact (hzero.prod.congr (fun j => by
    rw [tsum_eq_single 0]
    intro n hn
    have hz : (j,n) ≠ (0,0) := fun h => hn (congrArg Prod.snd h)
    unfold tp12e_thresholdMass
    rw [if_neg hz, abs_zero, zero_mul])).add hseed.prod

def tp12e_combinedDiscrete (S : TP11SignedDiscrete) (K : ℕ) : TP11SignedDiscrete where
  energy := tp12e_combinedEnergy S
  mass := tp12e_combinedMass S K
  thermal := tp12e_combined_thermal S K

end
end WP14.Terminal

-- Certified extension 5509d2046d6c40c4b44f29df5c8b778012b87776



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

-- Certified extension 12fbaf8e4d12c9740f90c9c0a3c907eb5318c439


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

-- Certified extension f36fbca6a8e6a5660b369423a3624c5075c4d088



namespace WP14.Terminal
noncomputable section

theorem tp12c_affine_density_monotone (s g W K0 K : ℝ)
    (hg : 0 ≤ g) (hK : K0 ≤ K) :
    s + K0 * g - W ≤ s + K * g - W := by
  linarith [mul_le_mul_of_nonneg_right hK hg]

theorem tp12c_affine_reciprocal_monotone (s g W K0 K : ℝ)
    (hg : 0 ≤ g) (hK : K0 ≤ K)
    (hp : 0 < s + K0 * g - W) :
    0 < s + K * g - W ∧
    (s + K * g - W)⁻¹ ≤ (s + K0 * g - W)⁻¹ := by
  have hm := tp12c_affine_density_monotone s g W K0 K hg hK
  refine ⟨lt_of_lt_of_le hp hm, ?_⟩
  simpa only [one_div] using one_div_le_one_div_of_le hp hm

theorem tp12c_affine_reciprocal_eventually_small (s g W : ℝ)
    (hg : 0 < g) (e : ℝ) (he : 0 < e) :
    ∃ N : ℕ, ∀ K : ℕ, N ≤ K →
      0 < s + (K : ℝ) * g - W ∧
      (s + (K : ℝ) * g - W)⁻¹ ≤ e := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((e⁻¹ - s + W) / g)
  refine ⟨N, fun K hK => ?_⟩
  have hn : (N : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hh := (div_lt_iff₀ hg).1 (lt_of_lt_of_le hN hn)
  have hp : 0 < s + (K : ℝ) * g - W := by
    linarith [inv_pos.mpr he]
  refine ⟨hp, ?_⟩
  rw [← one_div]
  apply (div_le_iff₀ hp).2
  have h := mul_le_mul_of_nonneg_left
    (show e⁻¹ ≤ s + (K : ℝ) * g - W by linarith) he.le
  simpa [he.ne'] using h

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

def tp12e_radiusWeight (r : ℝ) : ℝ :=
  (Real.sqrt Real.pi)⁻¹ * Real.exp (-r^2)

def tp12e_radiusVectorDensity (j : ℤ) (r d u : ℝ) : ℝ :=
  (tp12e_radiusWeight (r+d) + tp12e_radiusWeight (r-d)) /
    Real.sqrt (2 * abs (j : ℝ) + u^2)

theorem tp12e_radiusWeight_pos (r : ℝ) : 0 < tp12e_radiusWeight r := by
  unfold tp12e_radiusWeight
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.2 Real.pi_pos)) (Real.exp_pos _)

theorem tp12e_radiusVectorDensity_pos (j : ℤ) (hj : j ≠ 0)
    (r d u : ℝ) : 0 < tp12e_radiusVectorDensity j r d u := by
  have hjr : (j : ℝ) ≠ 0 := by exact_mod_cast hj
  unfold tp12e_radiusVectorDensity
  apply div_pos (add_pos (tp12e_radiusWeight_pos _) (tp12e_radiusWeight_pos _))
  apply Real.sqrt_pos.2
  have h := abs_pos.mpr hjr
  nlinarith [sq_nonneg u]

def tp12e_scalarFiller (ordinary : ℝ → ℝ) (u : ℝ) : ℝ :=
  ordinary u + 2 * Real.sqrt 2

theorem tp12e_scalarFiller_pos (ordinary : ℝ → ℝ) (u : ℝ)
    (h : 0 ≤ ordinary u) : 0 < tp12e_scalarFiller ordinary u := by
  unfold tp12e_scalarFiller
  have hp : 0 < Real.sqrt (2 : ℝ) := by positivity
  linarith

theorem tp12e_scalarFiller_threshold (ordinary : ℝ → ℝ)
    (h : ordinary 0 = 0) : tp12e_scalarFiller ordinary 0 = 2 * Real.sqrt 2 := by
  simp [tp12e_scalarFiller, h]

def tp12e_background (s g : ℤ → ℝ → ℝ) (K : ℕ) (j : ℤ) (u : ℝ) : ℝ :=
  s j u + (K : ℝ) * g j u

theorem tp12e_background_measurable (s g : ℤ → ℝ → ℝ) (K : ℕ)
    (hs : ∀ j, Measurable (s j)) (hg : ∀ j, Measurable (g j)) (j : ℤ) :
    Measurable (tp12e_background s g K j) := by
  exact (hs j).add (measurable_const.mul (hg j))

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open scoped BigOperators

-- Enumerate signed lattice vectors of nonzero spin by positive divisors.
-- The two simultaneous sign choices give the factor two.
def tp12e_radiusDivisors (j : ℤ) : Finset ℕ :=
  (Finset.Icc 1 j.natAbs).filter (fun d => d ∣ j.natAbs)

def tp12e_radiusCenter (j : ℤ) (d : ℕ) : ℝ :=
  Real.log (Real.sqrt (abs (j : ℝ)) / (d : ℝ))

def tp12e_radiusDelta (j : ℤ) (u : ℝ) : ℝ :=
  Real.arsinh (u / Real.sqrt (2 * abs (j : ℝ)))

def tp12e_nonzeroFiller (j : ℤ) (u : ℝ) : ℝ :=
  2 * ∑ d ∈ tp12e_radiusDivisors j,
    tp12e_radiusVectorDensity j (tp12e_radiusCenter j d)
      (tp12e_radiusDelta j u) u

theorem tp12e_radiusDivisors_one (j : ℤ) (hj : j ≠ 0) :
    1 ∈ tp12e_radiusDivisors j := by
  have hn : 0 < j.natAbs := by
    exact Nat.pos_of_ne_zero (by simpa using hj)
  have hle : 1 ≤ j.natAbs := by omega
  simp [tp12e_radiusDivisors, hle]

theorem tp12e_nonzeroFiller_pos (j : ℤ) (hj : j ≠ 0) (u : ℝ) :
    0 < tp12e_nonzeroFiller j u := by
  unfold tp12e_nonzeroFiller
  apply mul_pos (by norm_num)
  apply Finset.sum_pos
  · intro d hd
    exact tp12e_radiusVectorDensity_pos j hj _ _ _
  · exact ⟨1, tp12e_radiusDivisors_one j hj⟩

def tp12e_scalarOrdinary (u : ℝ) : ℝ :=
  4 / u * ∑' n : ℕ,
    tp12e_radiusWeight (Real.log (Real.sqrt 2 * u / ((n : ℝ) + 1)))

def tp12e_filler (j : ℤ) (u : ℝ) : ℝ :=
  if j = 0 then tp12e_scalarFiller tp12e_scalarOrdinary u
  else tp12e_nonzeroFiller j u

theorem tp12e_scalarOrdinary_nonneg (u : ℝ) (hu : 0 ≤ u) :
    0 ≤ tp12e_scalarOrdinary u := by
  unfold tp12e_scalarOrdinary
  apply mul_nonneg (div_nonneg (by norm_num) hu)
  exact tsum_nonneg (fun n => (tp12e_radiusWeight_pos _).le)

theorem tp12e_scalarOrdinary_zero : tp12e_scalarOrdinary 0 = 0 := by
  simp [tp12e_scalarOrdinary]

theorem tp12e_filler_pos (j : ℤ) (u : ℝ) (hu : 0 ≤ u) :
    0 < tp12e_filler j u := by
  unfold tp12e_filler
  split
  · exact tp12e_scalarFiller_pos _ _ (tp12e_scalarOrdinary_nonneg u hu)
  · exact tp12e_nonzeroFiller_pos j (by assumption) u

theorem tp12e_filler_scalar_threshold :
    tp12e_filler 0 0 = 2 * Real.sqrt 2 := by
  simpa only [tp12e_filler, if_pos rfl] using
    tp12e_scalarFiller_threshold tp12e_scalarOrdinary tp12e_scalarOrdinary_zero

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

theorem tp12e_radiusWeight_log_bound (x : ℝ) (hx : 0 < x) :
    tp12e_radiusWeight (Real.log x) ≤
      ((Real.sqrt Real.pi)⁻¹ * Real.exp 1) * x^2 := by
  have h : -(Real.log x)^2 ≤ 1 + (Real.log x + Real.log x) := by
    nlinarith [sq_nonneg (Real.log x + 1)]
  unfold tp12e_radiusWeight
  calc
    _ ≤ (Real.sqrt Real.pi)⁻¹ * Real.exp (1 + (Real.log x + Real.log x)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (by positivity)
    _ = _ := by rw [Real.exp_add, Real.exp_add, Real.exp_log hx]; ring

def tp12e_scalarMajorant (u : ℝ) (n : ℕ) : ℝ :=
  (((Real.sqrt Real.pi)⁻¹ * Real.exp 1) * (Real.sqrt 2 * u)^2) *
    (1 / ((n : ℝ) + 1)^2)

theorem tp12e_scalarMajorant_summable (u : ℝ) :
    Summable (tp12e_scalarMajorant u) := by
  have h := (Real.summable_one_div_nat_add_rpow 1 2).2 (by norm_num)
  have h' : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)^2) := by
    simpa [Real.rpow_natCast] using h
  exact h'.mul_left _

theorem tp12e_scalarTerm_le (u : ℝ) (hu : 0 < u) (n : ℕ) :
    tp12e_radiusWeight (Real.log (Real.sqrt 2 * u / ((n : ℝ) + 1))) ≤
      tp12e_scalarMajorant u n := by
  have h := tp12e_radiusWeight_log_bound
    (Real.sqrt 2 * u / ((n : ℝ) + 1)) (by positivity)
  unfold tp12e_scalarMajorant
  rw [div_pow] at h
  simpa only [div_eq_mul_inv, one_mul, mul_assoc] using h

theorem tp12e_scalarSeries_summable (u : ℝ) (hu : 0 < u) :
    Summable (fun n : ℕ =>
      tp12e_radiusWeight (Real.log (Real.sqrt 2 * u / ((n : ℝ) + 1)))) := by
  exact Summable.of_nonneg_of_le (fun n => (tp12e_radiusWeight_pos _).le)
    (tp12e_scalarTerm_le u hu) (tp12e_scalarMajorant_summable u)

theorem tp12e_scalarOrdinary_linear_bound (u : ℝ) (hu : 0 < u) :
    tp12e_scalarOrdinary u ≤
      (8 * ((Real.sqrt Real.pi)⁻¹ * Real.exp 1) *
        (∑' n : ℕ, 1 / ((n : ℝ) + 1)^2)) * u := by
  have h := (tp12e_scalarSeries_summable u hu).tsum_le_tsum
    (tp12e_scalarTerm_le u hu) (tp12e_scalarMajorant_summable u)
  unfold tp12e_scalarOrdinary
  calc
    _ ≤ 4 / u * (∑' n : ℕ, tp12e_scalarMajorant u n) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      simp only [tp12e_scalarMajorant, tsum_mul_left]
      have hs : (Real.sqrt (2 : ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
      rw [mul_pow, hs]
      field_simp [ne_of_gt hu]
      <;> ring

end
end WP14.Terminal

-- Gate D R14 certified analytic closure; physical hypotheses are not asserted here.

namespace WP14.Terminal
noncomputable section
open Filter

theorem tp12c_affine_ray_decay (s g W : ℝ → ℝ) (K0 : ℕ)
    (hm : ∀ n : ℕ, Measurable (fun u => (s u + ((K0+n : ℕ) : ℝ) * g u - W u)⁻¹))
    (hg : ∀ u, 0 < u → 0 < g u)
    (hp : ∀ u, 0 < u → 0 < s u + (K0 : ℝ) * g u - W u)
    (hi : IntegrableOn (fun u => (s u + (K0 : ℝ) * g u - W u)⁻¹) (Ioi 0)) :
    Tendsto (fun n : ℕ => ∫ u : ℝ in Ioi 0,
      (s u + ((K0+n : ℕ) : ℝ) * g u - W u)⁻¹) atTop (nhds 0) := by
  have h := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun n : ℕ => fun u : ℝ => (s u + ((K0+n : ℕ) : ℝ) * g u - W u)⁻¹)
    (f := fun _ => (0 : ℝ))
    (fun u => (s u + (K0 : ℝ) * g u - W u)⁻¹)
    (fun n => (hm n).aestronglyMeasurable) hi
  have hb : ∀ n : ℕ, ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      ‖(s u + ((K0+n : ℕ) : ℝ) * g u - W u)⁻¹‖ ≤
        (s u + (K0 : ℝ) * g u - W u)⁻¹ := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hk : (K0 : ℝ) ≤ ((K0+n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right K0 n
    obtain ⟨hpos, hle⟩ := tp12c_affine_reciprocal_monotone
      (s u) (g u) (W u) K0 (K0+n : ℕ) (hg u hu).le hk (hp u hu)
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
    exact hle
  have hl : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      Tendsto (fun n : ℕ => (s u + ((K0+n : ℕ) : ℝ) * g u - W u)⁻¹) atTop (nhds 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    apply Metric.tendsto_atTop.2
    intro e he
    obtain ⟨N,hN⟩ := tp12c_affine_reciprocal_eventually_small (s u) (g u) (W u) (hg u hu) (e/2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hpos, hle⟩ := hN (K0+n) (hn.trans (Nat.le_add_left n K0))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
    linarith
  simpa using h hb hl

theorem tp12c_spin_dominated_decay (A : ℕ → ℤ → ℝ) (B : ℤ → ℝ)
    (hs : Summable B) (hb : ∀ n j, 0 ≤ A n j ∧ A n j ≤ B j)
    (hl : ∀ j, Tendsto (fun n => A n j) atTop (nhds 0)) :
    Tendsto (fun n => ∑' j, A n j) atTop (nhds 0) := by
  have hi : Integrable B (Measure.count : Measure ℤ) := by
    rw [integrable_count_iff]
    have he : (fun j => ‖B j‖) = B := by
      funext j
      rw [Real.norm_eq_abs, abs_of_nonneg ((hb 0 j).1.trans (hb 0 j).2)]
    rw [he]
    exact hs
  have h := tendsto_integral_of_dominated_convergence
    (μ := (Measure.count : Measure ℤ)) (F := A) (f := fun _ => (0 : ℝ))
    B (fun n => (Measurable.of_discrete : Measurable (A n)).aestronglyMeasurable)
    hi (fun n => ae_of_all _ fun j => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb n j).1]
      exact (hb n j).2) (ae_of_all _ hl)
  have he (n : ℕ) : (∫ j : ℤ, A n j ∂Measure.count) = ∑' j, A n j := by
    have ha : Integrable (A n) (Measure.count : Measure ℤ) := by
      apply hi.mono' (Measurable.of_discrete : Measurable (A n)).aestronglyMeasurable
      exact ae_of_all _ fun j => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hb n j).1]
        exact (hb n j).2
    rw [integral_countable' ha]
    simp [measureReal_def]
  have hz : (∫ j : ℤ, (0 : ℝ) ∂Measure.count) = 0 := by
    exact integral_zero ℤ ℝ
  rw [hz] at h
  simpa only [he] using h

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open Filter

theorem tp12c_affine_global_decay (s g W : ℤ → ℝ → ℝ) (K0 : ℕ)
    (hm : ∀ n : ℕ, ∀ j : ℤ, Measurable
      (fun u => (s j u + ((K0+n : ℕ) : ℝ) * g j u - W j u)⁻¹))
    (hg : ∀ j u, 0 < u → 0 < g j u)
    (hp : ∀ j u, 0 < u → 0 < s j u + (K0 : ℝ) * g j u - W j u)
    (hi : ∀ j, IntegrableOn (fun u => (s j u + (K0 : ℝ) * g j u - W j u)⁻¹) (Ioi 0))
    (hs : Summable (fun j => ∫ u : ℝ in Ioi 0,
      (s j u + (K0 : ℝ) * g j u - W j u)⁻¹)) :
    Tendsto (fun n : ℕ => ∑' j : ℤ, ∫ u : ℝ in Ioi 0,
      (s j u + ((K0+n : ℕ) : ℝ) * g j u - W j u)⁻¹) atTop (nhds 0) := by
  apply tp12c_spin_dominated_decay _ _ hs
  · intro n j
    have hk : (K0 : ℝ) ≤ ((K0+n : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right K0 n
    have hb : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
        0 ≤ (s j u + ((K0+n : ℕ) : ℝ) * g j u - W j u)⁻¹ ∧
        (s j u + ((K0+n : ℕ) : ℝ) * g j u - W j u)⁻¹ ≤
          (s j u + (K0 : ℝ) * g j u - W j u)⁻¹ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      obtain ⟨hpos, hle⟩ := tp12c_affine_reciprocal_monotone
        (s j u) (g j u) (W j u) K0 (K0+n : ℕ) (hg j u hu).le hk (hp j u hu)
      exact ⟨inv_nonneg.mpr hpos.le, hle⟩
    have hn : IntegrableOn (fun u => (s j u + ((K0+n : ℕ) : ℝ) * g j u - W j u)⁻¹) (Ioi 0) := by
      apply (hi j).mono' (hm n j).aestronglyMeasurable
      filter_upwards [hb] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg hu.1]
      exact hu.2
    exact ⟨integral_nonneg_of_ae (hb.mono fun u hu => hu.1),
      integral_mono_ae hn (hi j) (hb.mono fun u hu => hu.2)⟩
  · intro j
    exact tp12c_affine_ray_decay (s j) (g j) (W j) K0
      (fun n => hm n j) (hg j) (hp j) (hi j)

theorem tp12c_eventual_abundance (F : ℕ → ℝ) (C : ℝ)
    (h : Tendsto F atTop (nhds 0)) :
    ∃ N : ℕ, ∀ n ≥ N, (C / 8) * F n ≤ 1 := by
  have hh : Tendsto (fun n => (C / 8) * F n) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := C / 8)).mul h
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hh 1 (by norm_num)
  refine ⟨N, fun n hn => ?_⟩
  have he := hN n hn
  rw [Real.dist_eq, sub_zero] at he
  exact (le_abs_self _).trans he.le

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open Filter

theorem tp12c_compact_normalization (s g W : ℤ → ℝ → ℝ)
    (S : Finset ℤ) (U M d : ℝ) (hd : 0 < d)
    (hs : ∀ j u, j ∈ S → 0 ≤ u → u ≤ U → -M ≤ s j u - W j u)
    (hg : ∀ j u, j ∈ S → 0 ≤ u → u ≤ U → d ≤ g j u) :
    ∃ K0 : ℕ, ∀ K : ℕ, K0 ≤ K → ∀ j u,
      j ∈ S → 0 ≤ u → u ≤ U →
      1 ≤ s j u + (K : ℝ) * g j u - W j u := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 + M) / d)
  refine ⟨N, fun K hK j u hj hu hU => ?_⟩
  have hk : (N : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hkd := (div_lt_iff₀ hd).1 (lt_of_lt_of_le hN hk)
  have hm := mul_le_mul_of_nonneg_left (hg j u hj hu hU) (Nat.cast_nonneg K : (0 : ℝ) ≤ K)
  linarith [hs j u hj hu hU]

theorem tp12c_affine_baseline (s g W : ℤ → ℝ → ℝ)
    (S : Finset ℤ) (U M d C rate : ℝ)
    (hd : 0 < d) (hC : 0 < C) (hr : 0 < rate)
    (hm : ∀ j, Measurable (s j) ∧ Measurable (g j) ∧ Measurable (W j))
    (hg : ∀ j u, 0 ≤ u → 0 < g j u)
    (hs : ∀ j u, j ∈ S → 0 ≤ u → u ≤ U → -M ≤ s j u - W j u)
    (hc : ∀ j u, j ∈ S → 0 ≤ u → u ≤ U → d ≤ g j u)
    (he : ∀ j u, 0 ≤ u → (j ∉ S ∨ U < u) →
      0 < s j u - W j u)
    (hext : ∀ j u, 0 < u → (j ∉ S ∨ U < u) →
      (s j u - W j u)⁻¹ ≤ C⁻¹ *
        (Real.sqrt (|(j : ℝ)| + u ^ 2) *
          Real.exp (-rate * Real.sqrt (|(j : ℝ)| + u ^ 2)))) :
    ∃ K0 : ℕ, (∀ j u, 0 ≤ u →
      0 < s j u + (K0 : ℝ) * g j u - W j u) ∧
      (∀ j, IntegrableOn (fun u => (s j u + (K0 : ℝ) * g j u - W j u)⁻¹) (Ioi 0)) ∧
      Summable (fun j => ∫ u : ℝ in Ioi 0,
        (s j u + (K0 : ℝ) * g j u - W j u)⁻¹) := by
  obtain ⟨K0, hK⟩ := tp12c_compact_normalization s g W S U M d hd hs hc
  have hp : ∀ j u, 0 ≤ u → 0 < s j u + (K0 : ℝ) * g j u - W j u := by
    intro j u hu
    by_cases hj : j ∈ S ∧ u ≤ U
    · linarith [hK K0 le_rfl j u hj.1 hu hj.2]
    · have hx : j ∉ S ∨ U < u := by
        by_cases h : j ∈ S
        · exact Or.inr (lt_of_not_ge (fun hh => hj ⟨h, hh⟩))
        · exact Or.inl h
      have hn : 0 ≤ (K0 : ℝ) * g j u := mul_nonneg (Nat.cast_nonneg _) (hg j u hu).le
      linarith [he j u hu hx]
  refine ⟨K0, hp, ?_⟩
  apply tp12c_reciprocal_compact_exterior
    (fun j u => s j u + (K0 : ℝ) * g j u - W j u) S U 1 C rate
    (by norm_num) hC hr
  · intro j
    exact ((hm j).1.add (measurable_const.mul (hm j).2.1)).sub (hm j).2.2
  · exact fun j u hu => hp j u hu.le
  · intro j u hj hu hU
    have h := hK K0 le_rfl j u hj hu.le hU
    simpa using (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) h)
  · intro j u hu hx
    have h := tp12c_affine_reciprocal_monotone (s j u) (g j u) (W j u)
      0 (K0 : ℝ) (hg j u hu.le).le (Nat.cast_nonneg _)
      (by simpa using he j u hu.le hx)
    exact (by simpa using h.2 : (s j u + (K0 : ℝ) * g j u - W j u)⁻¹ ≤
      (s j u - W j u)⁻¹).trans (hext j u hu hx)

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open Filter

theorem tp12c_sufficient_abundance (s g W : ℤ → ℝ → ℝ)
    (S : Finset ℤ) (U M d C rate A : ℝ)
    (hd : 0 < d) (hC : 0 < C) (hr : 0 < rate)
    (hm : ∀ j, Measurable (s j) ∧ Measurable (g j) ∧ Measurable (W j))
    (hg : ∀ j u, 0 ≤ u → 0 < g j u)
    (hs : ∀ j u, j ∈ S → 0 ≤ u → u ≤ U → -M ≤ s j u - W j u)
    (hc : ∀ j u, j ∈ S → 0 ≤ u → u ≤ U → d ≤ g j u)
    (he : ∀ j u, 0 ≤ u → (j ∉ S ∨ U < u) → 0 < s j u - W j u)
    (hext : ∀ j u, 0 < u → (j ∉ S ∨ U < u) →
      (s j u - W j u)⁻¹ ≤ C⁻¹ *
        (Real.sqrt (|(j : ℝ)| + u ^ 2) *
          Real.exp (-rate * Real.sqrt (|(j : ℝ)| + u ^ 2)))) :
    ∃ N : ℕ, ∀ K : ℕ, N ≤ K →
      (∀ j u, 0 ≤ u → 0 < s j u + (K : ℝ) * g j u - W j u) ∧
      (∀ j, IntegrableOn (fun u => (s j u + (K : ℝ) * g j u - W j u)⁻¹) (Ioi 0)) ∧
      Summable (fun j => ∫ u : ℝ in Ioi 0, (s j u + (K : ℝ) * g j u - W j u)⁻¹) ∧
      (A / 8) * (∑' j : ℤ, ∫ u : ℝ in Ioi 0,
        (s j u + (K : ℝ) * g j u - W j u)⁻¹) ≤ 1 := by
  obtain ⟨K0, hp, hi, hsum⟩ := tp12c_affine_baseline s g W S U M d C rate
    hd hC hr hm hg hs hc he hext
  have hmeas (K : ℕ) (j : ℤ) : Measurable
      (fun u => (s j u + (K : ℝ) * g j u - W j u)⁻¹) :=
    (((hm j).1.add (measurable_const.mul (hm j).2.1)).sub (hm j).2.2).inv
  have hlim := tp12c_affine_global_decay s g W K0
    (fun n j => hmeas (K0+n) j) (fun j u hu => hg j u hu.le)
    (fun j u hu => hp j u hu.le) hi hsum
  obtain ⟨N, hN⟩ := tp12c_eventual_abundance _ A hlim
  refine ⟨K0+N, fun K hK => ?_⟩
  have hk : K0 ≤ K := by omega
  have hkr : (K0 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk
  have hpoint (j : ℤ) (u : ℝ) (hu : 0 ≤ u) :=
    tp12c_affine_reciprocal_monotone (s j u) (g j u) (W j u)
      K0 K (hg j u hu).le hkr (hp j u hu)
  have hpos : ∀ j u, 0 ≤ u → 0 < s j u + (K : ℝ) * g j u - W j u :=
    fun j u hu => (hpoint j u hu).1
  have hbound (j : ℤ) : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      0 ≤ (s j u + (K : ℝ) * g j u - W j u)⁻¹ ∧
      (s j u + (K : ℝ) * g j u - W j u)⁻¹ ≤
        (s j u + (K0 : ℝ) * g j u - W j u)⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact ⟨inv_nonneg.mpr (hpos j u hu.le).le, (hpoint j u hu.le).2⟩
  have hint (j : ℤ) : IntegrableOn
      (fun u => (s j u + (K : ℝ) * g j u - W j u)⁻¹) (Ioi 0) := by
    apply (hi j).mono' (hmeas K j).aestronglyMeasurable
    filter_upwards [hbound j] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg hu.1]
    exact hu.2
  refine ⟨hpos, hint, ?_, ?_⟩
  · exact Summable.of_nonneg_of_le
      (fun j => integral_nonneg_of_ae ((hbound j).mono fun u hu => hu.1))
      (fun j => integral_mono_ae (hint j) (hi j) ((hbound j).mono fun u hu => hu.2))
      hsum
  · have hn : N ≤ K-K0 := by omega
    have h := hN (K-K0) hn
    simpa only [Nat.add_sub_of_le hk] using h

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open scoped BigOperators
open Set

theorem tp12e_radiusWeight_continuous : Continuous tp12e_radiusWeight := by
  unfold tp12e_radiusWeight
  fun_prop

theorem tp12e_nonzeroFiller_continuous (j : ℤ) (hj : j ≠ 0) :
    Continuous (tp12e_nonzeroFiller j) := by
  have hjr : (j : ℝ) ≠ 0 := by exact_mod_cast hj
  have hpos : ∀ u : ℝ, 0 < 2 * abs (j : ℝ) + u^2 := by
    intro u
    nlinarith [abs_pos.mpr hjr, sq_nonneg u]
  unfold tp12e_nonzeroFiller
  apply continuous_const.mul
  apply continuous_finset_sum
  intro d hd
  unfold tp12e_radiusVectorDensity tp12e_radiusDelta
  apply Continuous.div
  · exact (tp12e_radiusWeight_continuous.comp
      (continuous_const.add (Real.continuous_arsinh.comp
        (continuous_id.div_const _)))).add
      (tp12e_radiusWeight_continuous.comp
        (continuous_const.sub (Real.continuous_arsinh.comp
          (continuous_id.div_const _))))
  · fun_prop
  · intro u
    exact ne_of_gt (Real.sqrt_pos.2 (hpos u))

theorem tp12e_nonzeroFiller_compact_min (j : ℤ) (hj : j ≠ 0)
    (U : ℝ) (hU : 0 ≤ U) :
    ∃ d : ℝ, 0 < d ∧ ∀ u ∈ Icc (0 : ℝ) U, d ≤ tp12e_nonzeroFiller j u := by
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (0 : ℝ) U).Nonempty from ⟨0, le_rfl, hU⟩)
    (tp12e_nonzeroFiller_continuous j hj).continuousOn
  exact ⟨tp12e_nonzeroFiller j x, tp12e_nonzeroFiller_pos j hj x, fun u hu => hmin hu⟩

theorem tp12e_scalarFiller_uniform_lower (u : ℝ) (hu : 0 ≤ u) :
    2 * Real.sqrt 2 ≤ tp12e_filler 0 u := by
  have h := tp12e_scalarOrdinary_nonneg u hu
  have he : tp12e_filler 0 u = tp12e_scalarOrdinary u + 2 * Real.sqrt 2 := by
    unfold tp12e_filler
    rw [if_pos (show (0 : ℤ) = 0 from rfl)]
    rfl
  rw [he]
  linarith

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open Set

theorem tp12e_filler_ray_compact_min (j : ℤ) (U : ℝ) (hU : 0 ≤ U) :
    ∃ d : ℝ, 0 < d ∧ ∀ u ∈ Icc (0 : ℝ) U, d ≤ tp12e_filler j u := by
  by_cases hj : j = 0
  · subst j
    exact ⟨2 * Real.sqrt 2, by positivity,
      fun u hu => tp12e_scalarFiller_uniform_lower u hu.1⟩
  · obtain ⟨d, hd, hmin⟩ := tp12e_nonzeroFiller_compact_min j hj U hU
    exact ⟨d, hd, fun u hu => by
      simpa only [tp12e_filler, if_neg hj] using hmin u hu⟩

theorem tp12e_filler_compact_min (S : Finset ℤ) (U : ℝ) (hU : 0 ≤ U) :
    ∃ d : ℝ, 0 < d ∧ ∀ j u, j ∈ S → 0 ≤ u → u ≤ U → d ≤ tp12e_filler j u := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨1, by norm_num, by simp⟩
  | @insert j S hj ih =>
    obtain ⟨d, hd, hmin⟩ := ih
    obtain ⟨e, he, hray⟩ := tp12e_filler_ray_compact_min j U hU
    refine ⟨min d e, lt_min hd he, ?_⟩
    intro k u hk hu hU'
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact (min_le_right d e).trans (hray u ⟨hu, hU'⟩)
    · exact (min_le_left d e).trans (hmin k u hk hu hU')

theorem tp12e_scalarOrdinary_threshold_bound (u : ℝ) (hu : 0 ≤ u) :
    0 ≤ tp12e_scalarOrdinary u ∧
      tp12e_scalarOrdinary u ≤
        (8 * ((Real.sqrt Real.pi)⁻¹ * Real.exp 1) *
          (∑' n : ℕ, 1 / ((n : ℝ) + 1)^2)) * u := by
  refine ⟨tp12e_scalarOrdinary_nonneg u hu, ?_⟩
  rcases eq_or_lt_of_le hu with h | h
  · subst u
    simp [tp12e_scalarOrdinary_zero]
  · exact tp12e_scalarOrdinary_linear_bound u h

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open scoped BigOperators

theorem tp12e_radiusWeight_upper (r : ℝ) :
    tp12e_radiusWeight r ≤ (Real.sqrt Real.pi)⁻¹ := by
  unfold tp12e_radiusWeight
  have h : Real.exp (-r^2) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg r])
  simpa using mul_le_mul_of_nonneg_left h
    (inv_nonneg.mpr (Real.sqrt_nonneg Real.pi))

theorem tp12e_radiusVectorDensity_upper (j : ℤ) (hj : j ≠ 0)
    (r d u : ℝ) :
    tp12e_radiusVectorDensity j r d u ≤ 2 * (Real.sqrt Real.pi)⁻¹ := by
  have hn : (1 : ℤ) ≤ |j| := by
    have hp : 0 < |j| := abs_pos.mpr hj
    omega
  have ha : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast hn
  have hden : 1 ≤ Real.sqrt (2 * abs (j : ℝ) + u^2) := by
    calc
      1 = Real.sqrt 1 := by norm_num
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u])
  unfold tp12e_radiusVectorDensity
  apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hden)).2
  calc
    _ ≤ 2 * (Real.sqrt Real.pi)⁻¹ := by
      linarith [tp12e_radiusWeight_upper (r+d), tp12e_radiusWeight_upper (r-d)]
    _ ≤ _ := by
      simpa using mul_le_mul_of_nonneg_left hden
        (show 0 ≤ 2 * (Real.sqrt Real.pi)⁻¹ by positivity)

theorem tp12e_nonzeroFiller_upper (j : ℤ) (hj : j ≠ 0) (u : ℝ) :
    tp12e_nonzeroFiller j u ≤
      4 * (Real.sqrt Real.pi)⁻¹ * (tp12e_radiusDivisors j).card := by
  unfold tp12e_nonzeroFiller
  calc
    _ ≤ 2 * ∑ d ∈ tp12e_radiusDivisors j, (2 * (Real.sqrt Real.pi)⁻¹) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum fun d hd => tp12e_radiusVectorDensity_upper j hj _ _ _
    _ = _ := by simp; ring

theorem tp12e_filler_measurable (j : ℤ) : Measurable (tp12e_filler j) := by
  by_cases hj : j = 0
  · subst j
    have hterm (n : ℕ) : Measurable (fun u : ℝ =>
        tp12e_radiusWeight (Real.log (Real.sqrt 2 * u / ((n : ℝ) + 1)))) :=
      tp12e_radiusWeight_continuous.measurable.comp
        (Real.measurable_log.comp ((measurable_const.mul measurable_id).div_const _))
    have hs : Measurable (fun u : ℝ => ∑' n : ℕ,
        tp12e_radiusWeight (Real.log (Real.sqrt 2 * u / ((n : ℝ) + 1)))) :=
      by
        let F : ℕ → ℝ → ℝ := fun N u => if u = 0 then 0 else
          ∑ n ∈ Finset.range N, tp12e_radiusWeight
            (Real.log (Real.sqrt 2 * u / ((n : ℝ) + 1)))
        apply measurable_of_tendsto_metrizable (f := F)
        · intro N
          exact Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const
            (Finset.measurable_sum _ (fun n _ => hterm n))
        · apply tendsto_pi_nhds.2
          intro u
          by_cases hu : u = 0
          · subst u
            have hn : ¬ Summable (fun _ : ℕ => tp12e_radiusWeight 0) := by
              intro h
              have ht := h.tendsto_atTop_zero
              exact (ne_of_gt (tp12e_radiusWeight_pos 0)) (tendsto_nhds_unique tendsto_const_nhds ht)
            simpa [F, tsum_eq_zero_of_not_summable hn] using
              (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds 0))
          · have hsum : Summable (fun n : ℕ =>
                tp12e_radiusWeight (Real.log (Real.sqrt 2 * u / ((n : ℝ) + 1)))) := by
              apply (tp12e_scalarSeries_summable |u| (abs_pos.mpr hu)).congr
              intro n
              congr 1
              rw [← Real.log_abs (Real.sqrt 2 * u / ((n : ℝ) + 1)), abs_div, abs_mul,
                abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (by positivity : 0 < (n : ℝ) + 1)]
            simpa [F, hu] using hsum.hasSum.tendsto_sum_nat
    have ho : Measurable tp12e_scalarOrdinary :=
      (measurable_const.div measurable_id).mul hs
    have he : tp12e_filler 0 = fun u => tp12e_scalarOrdinary u + 2 * Real.sqrt 2 := by
      funext u
      unfold tp12e_filler
      rw [if_pos (show (0 : ℤ) = 0 from rfl)]
      rfl
    rw [he]
    exact ho.add measurable_const
  · have he : tp12e_filler j = tp12e_nonzeroFiller j := by
      funext u
      unfold tp12e_filler
      rw [if_neg hj]
    rw [he]
    exact (tp12e_nonzeroFiller_continuous j hj).measurable

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set
open scoped BigOperators

theorem tp12e_divisor_card_bound (j : ℤ) :
    ((tp12e_radiusDivisors j).card : ℝ) ≤ |(j : ℝ)| := by
  have h : (tp12e_radiusDivisors j).card ≤ j.natAbs := by
    unfold tp12e_radiusDivisors
    calc
      _ ≤ (Finset.Icc 1 j.natAbs).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      _ = j.natAbs := by simp
  have hc : ((tp12e_radiusDivisors j).card : ℝ) ≤ (j.natAbs : ℝ) := by exact_mod_cast h
  simpa only [Int.cast_natAbs, Int.cast_abs] using hc

theorem tp12e_filler_polynomial_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ j : ℤ, ∀ u : ℝ, 0 ≤ u →
      tp12e_filler j u ≤ D * (1 + |(j : ℝ)| + u^2) := by
  let L := 8 * ((Real.sqrt Real.pi)⁻¹ * Real.exp 1) *
          (∑' n : ℕ, 1 / ((n : ℝ) + 1)^2)
  let D := |L| + 2 * Real.sqrt 2 + 4 * (Real.sqrt Real.pi)⁻¹ + 1
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro j u hu
  by_cases hj : j = 0
  · subst j
    have h := (tp12e_scalarOrdinary_threshold_bound u hu).2
    change tp12e_scalarOrdinary u ≤ L * u at h
    have he : tp12e_filler 0 u = tp12e_scalarOrdinary u + 2 * Real.sqrt 2 := by
      unfold tp12e_filler
      rw [if_pos (show (0 : ℤ) = 0 from rfl)]
      rfl
    rw [he]
    have h1 : u ≤ 1 + u^2 := by nlinarith [sq_nonneg (u - 1)]
    have h2 : L * u ≤ |L| * (1 + u^2) :=
      (mul_le_mul_of_nonneg_right (le_abs_self L) hu).trans
        (mul_le_mul_of_nonneg_left h1 (abs_nonneg L))
    have h3 : |L| + 2 * Real.sqrt 2 ≤ D := by
      dsimp [D]
      linarith [show 0 ≤ 4 * (Real.sqrt Real.pi)⁻¹ by positivity]
    have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 1 + u^2 by positivity)
    have h5 : 0 ≤ 2 * Real.sqrt 2 * u^2 := by positivity
    simp only [Int.cast_zero, abs_zero, add_zero]
    nlinarith
  · have h := tp12e_nonzeroFiller_upper j hj u
    have hc := mul_le_mul_of_nonneg_left (tp12e_divisor_card_bound j)
      (show 0 ≤ 4 * (Real.sqrt Real.pi)⁻¹ by positivity)
    have hD' : 4 * (Real.sqrt Real.pi)⁻¹ ≤ D := by
      dsimp [D]
      linarith [abs_nonneg L, Real.sqrt_nonneg 2]
    have hE : |(j : ℝ)| ≤ 1 + |(j : ℝ)| + u^2 := by nlinarith [sq_nonneg u]
    rw [tp12e_filler, if_neg hj]
    exact h.trans (hc.trans ((mul_le_mul_of_nonneg_right hD' (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hE hD.le)))

theorem tp12e_filler_thermal_bound (b : ℝ) (hb : 0 < b) :
    ∃ M : ℝ, 0 < M ∧ ∀ j : ℤ, ∀ u : ℝ, 0 ≤ u →
      tp12e_filler j u * Real.exp (-b * (|(j : ℝ)| + u^2)) ≤
        M * Real.exp (-(b / 2) * Real.sqrt |(j : ℝ)|) *
          Real.exp (-(b / 2) * u) := by
  obtain ⟨D, hD, hbound⟩ := tp12e_filler_polynomial_bound
  let M := D * (1 + 2 / b) * Real.exp (b / 2)
  refine ⟨M, by dsimp [M]; positivity, ?_⟩
  intro j u hu
  let E := |(j : ℝ)| + u^2
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hex := Real.add_one_le_exp (b / 2 * E)
  have hpoly : 1 + E ≤ (1 + 2 / b) * Real.exp (b / 2 * E) := by
    have hcoef : 0 ≤ 1 + 2 / b := by positivity
    have h := mul_le_mul_of_nonneg_left hex hcoef
    have heq : (1 + 2 / b) * (b / 2 * E + 1) =
        1 + E + 2 / b + b / 2 * E := by field_simp [ne_of_gt hb] <;> ring
    rw [heq] at h
    linarith [show 0 ≤ 2 / b by positivity, mul_nonneg (show 0 ≤ b / 2 by positivity) hE]
  have hs := Real.sq_sqrt (abs_nonneg (j : ℝ))
  have hr : Real.sqrt |(j : ℝ)| + u ≤ E + 1 := by
    dsimp [E]
    nlinarith [sq_nonneg (Real.sqrt |(j : ℝ)| - 1 / 2), sq_nonneg (u - 1 / 2)]
  have hExp : Real.exp (-(b / 2) * E) ≤
      Real.exp (b / 2) * Real.exp (-(b / 2) * Real.sqrt |(j : ℝ)|) *
        Real.exp (-(b / 2) * u) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (show 0 ≤ b / 2 by positivity) (sub_nonneg.mpr hr)]
  calc
    _ ≤ (D * (1 + E)) * Real.exp (-b * E) :=
      mul_le_mul_of_nonneg_right (show tp12e_filler j u ≤ D * (1 + E) by
        dsimp [E]
        simpa only [add_assoc] using hbound j u hu) (Real.exp_pos _).le
    _ ≤ (D * ((1 + 2 / b) * Real.exp (b / 2 * E))) * Real.exp (-b * E) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hD.le) (Real.exp_pos _).le
    _ = D * (1 + 2 / b) * Real.exp (-(b / 2) * E) := by
      rw [show -(b / 2) * E = b / 2 * E + -b * E by ring, Real.exp_add]
      ring
    _ ≤ _ := by
      dsimp [M]
      calc
        _ ≤ D * (1 + 2 / b) * (Real.exp (b / 2) *
          Real.exp (-(b / 2) * Real.sqrt |(j : ℝ)|) *
          Real.exp (-(b / 2) * u)) :=
          mul_le_mul_of_nonneg_left hExp (by positivity)
        _ = _ := by ring

theorem tp12e_filler_thermal_row (b : ℝ) (hb : 0 < b) (j : ℤ) :
    IntegrableOn (fun u => tp12e_filler j u *
      Real.exp (-b * (|(j : ℝ)| + u^2))) (Ioi 0) volume := by
  obtain ⟨M, hM, hbound⟩ := tp12e_filler_thermal_bound b hb
  have h := (tp12c_radial_exp_integrable (b / 2) (by positivity)).const_mul
    (M * Real.exp (-(b / 2) * Real.sqrt |(j : ℝ)|))
  have hm : Measurable (fun u => tp12e_filler j u *
      Real.exp (-b * (|(j : ℝ)| + u^2))) := by
    have hf := tp12e_filler_measurable j
    fun_prop
  apply h.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (tp12e_filler_pos j u hu.le).le (Real.exp_pos _).le)]
  exact hbound j u hu.le

theorem tp12e_filler_thermal_summable (b : ℝ) (hb : 0 < b) :
    Summable (fun j : ℤ => ∫ u in Ioi (0 : ℝ), tp12e_filler j u *
      Real.exp (-b * (|(j : ℝ)| + u^2)) ∂volume) := by
  obtain ⟨M, hM, hbound⟩ := tp12e_filler_thermal_bound b hb
  let a := b / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hs := (tp12c_radial_spin_summable a ha).mul_left (M * a)
  refine Summable.of_nonneg_of_le ?_ ?_ hs
  · intro j
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    exact mul_nonneg (tp12e_filler_pos j u hu.le).le (Real.exp_pos _).le
  · intro j
    have hi := (tp12c_radial_exp_integrable a ha).const_mul
      (M * Real.exp (-a * Real.sqrt |(j : ℝ)|))
    calc
      _ ≤ ∫ u in Ioi (0 : ℝ), (M * Real.exp (-a * Real.sqrt |(j : ℝ)|)) *
          Real.exp (-a * u) ∂volume := by
        apply integral_mono_ae (tp12e_filler_thermal_row b hb j) hi
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
        exact hbound j u hu.le
      _ = M * Real.exp (-a * Real.sqrt |(j : ℝ)|) * (1 / a) := by
        rw [integral_const_mul, tp12c_radial_exp_integral a ha]
      _ ≤ _ := by
        have h : 1 / a ≤ a * (Real.sqrt |(j : ℝ)| / a + 1 / a^2) := by
          have he : a * (Real.sqrt |(j : ℝ)| / a + 1 / a^2) =
              Real.sqrt |(j : ℝ)| + 1 / a := by field_simp [ne_of_gt ha] <;> ring
          rw [he]
          linarith [Real.sqrt_nonneg |(j : ℝ)|]
        calc
          _ ≤ (M * Real.exp (-a * Real.sqrt |(j : ℝ)|)) *
              (a * (Real.sqrt |(j : ℝ)| / a + 1 / a^2)) :=
            mul_le_mul_of_nonneg_left h (by positivity)
          _ = _ := by ring

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

-- Radius-lattice energy and the two inverse branches in the nonzero-spin ray.
def tp12e_latticeEnergy (m n : ℤ) (r : ℝ) : ℝ :=
  ((m : ℝ)^2 * Real.exp (2*r) + (n : ℝ)^2 * Real.exp (-2*r)) / 2

theorem tp12e_latticeEnergy_gap (m n : ℤ) (r : ℝ) :
    tp12e_latticeEnergy m n r - |((m*n : ℤ) : ℝ)| =
      (|(m : ℝ)| * Real.exp r - |(n : ℝ)| * Real.exp (-r))^2 / 2 := by
  have he : Real.exp r * Real.exp (-r) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hp : Real.exp (2*r) = Real.exp r * Real.exp r := by
    rw [show 2*r = r+r by ring, Real.exp_add]
  have hn : Real.exp (-2*r) = Real.exp (-r) * Real.exp (-r) := by
    rw [show -2*r = -r + -r by ring, Real.exp_add]
  unfold tp12e_latticeEnergy
  rw [Int.cast_mul, abs_mul, hp, hn]
  have hm : |(m : ℝ)|^2 = (m : ℝ)^2 := sq_abs _
  have hnn : |(n : ℝ)|^2 = (n : ℝ)^2 := sq_abs _
  calc
    _ = (|(m : ℝ)|^2 * (Real.exp r)^2 +
      |(n : ℝ)|^2 * (Real.exp (-r))^2) / 2 -
        |(m : ℝ)| * |(n : ℝ)| := by rw [hm, hnn]; ring
    _ = _ := by
      have hh := congrArg (fun x : ℝ => |(m : ℝ)| * |(n : ℝ)| * x) he
      dsimp at hh
      nlinarith only [hh]

theorem tp12e_latticeEnergy_threshold (m n : ℤ) (r : ℝ) :
    |((m*n : ℤ) : ℝ)| ≤ tp12e_latticeEnergy m n r := by
  have h := tp12e_latticeEnergy_gap m n r
  linarith [sq_nonneg (|(m : ℝ)| * Real.exp r - |(n : ℝ)| * Real.exp (-r))]

-- The positive root gives the exact inverse of the difference coordinate.
theorem tp12e_radius_inverse_root (a u : ℝ) (ha : 0 < a) :
    let v := Real.sqrt (2*a + u^2)
    let p := (v+u)/Real.sqrt 2
    let q := (v-u)/Real.sqrt 2
    0 < p ∧ 0 < q ∧ p*q = a ∧
      (p-q)/Real.sqrt 2 = u ∧ (p^2+q^2)/2 = a+u^2 := by
  dsimp
  let v := Real.sqrt (2*a + u^2)
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hv2 : v^2 = 2*a+u^2 := Real.sq_sqrt (by positivity)
  have hplus : 0 < v+u := by nlinarith
  have hminus : 0 < v-u := by nlinarith
  have hs : 0 < Real.sqrt (2 : ℝ) := by positivity
  have hs2 : (Real.sqrt (2 : ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  change 0 < (v+u)/Real.sqrt 2 ∧ 0 < (v-u)/Real.sqrt 2 ∧ _
  refine ⟨div_pos hplus hs, div_pos hminus hs, ?_, ?_, ?_⟩
  · field_simp [ne_of_gt hs]
    nlinarith
  · field_simp [ne_of_gt hs] <;> nlinarith
  · field_simp [ne_of_gt hs]
    nlinarith

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

-- Signed radial coordinate and its exact energy relation.
def tp12e_latticeRadial (m n : ℤ) (r : ℝ) : ℝ :=
  (|(m : ℝ)| * Real.exp r - |(n : ℝ)| * Real.exp (-r)) / Real.sqrt 2

theorem tp12e_latticeRadial_energy (m n : ℤ) (r : ℝ) :
    tp12e_latticeEnergy m n r =
      |((m*n : ℤ) : ℝ)| + (tp12e_latticeRadial m n r)^2 := by
  have hs : (Real.sqrt (2 : ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt (2 : ℝ) ≠ 0 := by positivity
  have h := tp12e_latticeEnergy_gap m n r
  unfold tp12e_latticeRadial
  rw [div_pow, hs]
  linarith

theorem tp12e_latticeRadial_deriv (m n : ℤ) (r : ℝ) :
    HasDerivAt (tp12e_latticeRadial m n)
      ((|(m : ℝ)| * Real.exp r + |(n : ℝ)| * Real.exp (-r)) / Real.sqrt 2) r := by
  unfold tp12e_latticeRadial
  have h1 := (Real.hasDerivAt_exp r).const_mul |(m : ℝ)|
  have h2 := ((Real.hasDerivAt_exp (-r)).comp r (hasDerivAt_id r).neg).const_mul |(n : ℝ)|
  convert (h1.sub h2).div_const (Real.sqrt 2) using 1 <;> ring

theorem tp12e_latticeRadial_jacobian (m n : ℤ) (r : ℝ) :
    (|(m : ℝ)| * Real.exp r + |(n : ℝ)| * Real.exp (-r)) / Real.sqrt 2 =
      Real.sqrt (2 * |((m*n : ℤ) : ℝ)| + (tp12e_latticeRadial m n r)^2) := by
  have he : Real.exp r * Real.exp (-r) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  let p := |(m : ℝ)| * Real.exp r
  let q := |(n : ℝ)| * Real.exp (-r)
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p*q = |((m*n : ℤ) : ℝ)| := by
    rw [Int.cast_mul, abs_mul]
    dsimp [p,q]
    calc
      _ = |(m : ℝ)| * |(n : ℝ)| * (Real.exp r * Real.exp (-r)) := by ring
      _ = _ := by rw [he, mul_one]
  have hs : (Real.sqrt (2 : ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  change (p+q)/Real.sqrt 2 = Real.sqrt (2 * |((m*n : ℤ) : ℝ)| + ((p-q)/Real.sqrt 2)^2)
  rw [← hpq]
  have hsq : 2*(p*q) + ((p-q)/Real.sqrt 2)^2 = ((p+q)/Real.sqrt 2)^2 := by
    rw [div_pow, div_pow, hs]
    ring
  rw [hsq, Real.sqrt_sq (by positivity)]

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

def tp12e_latticeRadiusInverse (m n : ℤ) (u : ℝ) : ℝ :=
  Real.log (((Real.sqrt (2 * |((m*n : ℤ) : ℝ)| + u^2) + u) /
    Real.sqrt 2) / |(m : ℝ)|)

theorem tp12e_latticeRadial_rightInverse (m n : ℤ)
    (hm : m ≠ 0) (hn : n ≠ 0) :
    Function.RightInverse (tp12e_latticeRadiusInverse m n)
      (tp12e_latticeRadial m n) := by
  intro u
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hmpos : 0 < |(m : ℝ)| := abs_pos.mpr hm0
  have hnpos : 0 < |(n : ℝ)| := abs_pos.mpr hn0
  let a := |((m*n : ℤ) : ℝ)|
  have haeq : a = |(m : ℝ)| * |(n : ℝ)| := by
    dsimp [a]
    rw [Int.cast_mul, abs_mul]
  have ha : 0 < a := by rw [haeq]; exact mul_pos hmpos hnpos
  let p := (Real.sqrt (2*a+u^2)+u)/Real.sqrt 2
  let q := (Real.sqrt (2*a+u^2)-u)/Real.sqrt 2
  have hroot := tp12e_radius_inverse_root a u ha
  change 0 < p ∧ 0 < q ∧ p*q = a ∧
    (p-q)/Real.sqrt 2 = u ∧ (p^2+q^2)/2 = a+u^2 at hroot
  obtain ⟨hp,hq,hpq,hu,_⟩ := hroot
  have hex : Real.exp (Real.log (p / |(m : ℝ)|)) = p / |(m : ℝ)| :=
    Real.exp_log (div_pos hp hmpos)
  have hfirst : |(m : ℝ)| * Real.exp (Real.log (p / |(m : ℝ)|)) = p := by
    rw [hex]
    field_simp [ne_of_gt hmpos] <;> ring
  have hsecond : |(n : ℝ)| * Real.exp (-Real.log (p / |(m : ℝ)|)) = q := by
    rw [Real.exp_neg, hex]
    field_simp [ne_of_gt hmpos, ne_of_gt hp] <;> nlinarith [hpq, haeq]
  change (|(m : ℝ)| * Real.exp (Real.log (p / |(m : ℝ)|)) -
    |(n : ℝ)| * Real.exp (-Real.log (p / |(m : ℝ)|))) / Real.sqrt 2 = u
  rw [hfirst, hsecond]
  exact hu

theorem tp12e_latticeRadial_strictMono (m n : ℤ)
    (hm : m ≠ 0) (hn : n ≠ 0) :
    StrictMono (tp12e_latticeRadial m n) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  intro x y hxy
  have h1 := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hxy) (abs_pos.mpr hm0)
  have h2 := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg hxy)) (abs_pos.mpr hn0)
  unfold tp12e_latticeRadial
  exact div_lt_div_of_pos_right (sub_lt_sub h1 h2) (by positivity)

theorem tp12e_latticeRadial_leftInverse (m n : ℤ)
    (hm : m ≠ 0) (hn : n ≠ 0) :
    Function.LeftInverse (tp12e_latticeRadiusInverse m n)
      (tp12e_latticeRadial m n) := by
  intro r
  apply (tp12e_latticeRadial_strictMono m n hm hn).injective
  exact tp12e_latticeRadial_rightInverse m n hm hn (tp12e_latticeRadial m n r)

theorem tp12e_latticeRadial_bijective (m n : ℤ)
    (hm : m ≠ 0) (hn : n ≠ 0) :
    Function.Bijective (tp12e_latticeRadial m n) :=
  ⟨(tp12e_latticeRadial_strictMono m n hm hn).injective,
    (tp12e_latticeRadial_rightInverse m n hm hn).surjective⟩

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

-- Exact global change of variables, using the certified radial bijection.
theorem tp12e_latticeRadial_integral (m n : ℤ)
    (hm : m ≠ 0) (hn : n ≠ 0) (g : ℝ → ℝ) :
    (∫ u : ℝ, g u) =
      ∫ r : ℝ, Real.sqrt (2 * |((m*n : ℤ) : ℝ)| +
        (tp12e_latticeRadial m n r)^2) * g (tp12e_latticeRadial m n r) := by
  have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Set.univ) (f := tp12e_latticeRadial m n)
    (f' := fun r => (|(m : ℝ)| * Real.exp r +
      |(n : ℝ)| * Real.exp (-r)) / Real.sqrt 2)
    MeasurableSet.univ
    (fun r _ => (tp12e_latticeRadial_deriv m n r).hasDerivWithinAt)
    (tp12e_latticeRadial_bijective m n hm hn).1.injOn g
  rw [Set.image_univ, (tp12e_latticeRadial_bijective m n hm hn).2.range_eq] at h
  simp only [Measure.restrict_univ, smul_eq_mul] at h
  rw [h]
  apply integral_congr_ae
  filter_upwards [] with r
  rw [tp12e_latticeRadial_jacobian, abs_of_nonneg (Real.sqrt_nonneg _)]

-- Push forward the radius weight, with an arbitrary spectral test function.
theorem tp12e_latticeRadius_pushforward (m n : ℤ)
    (hm : m ≠ 0) (hn : n ≠ 0) (g : ℝ → ℝ) :
    (∫ r : ℝ, tp12e_radiusWeight r * g (tp12e_latticeEnergy m n r)) =
      ∫ u : ℝ, (tp12e_radiusWeight (tp12e_latticeRadiusInverse m n u) /
        Real.sqrt (2 * |((m*n : ℤ) : ℝ)| + u^2)) *
        g (|((m*n : ℤ) : ℝ)| + u^2) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have ha : 0 < |((m*n : ℤ) : ℝ)| := by
    rw [Int.cast_mul, abs_mul]
    exact mul_pos (abs_pos.mpr hm0) (abs_pos.mpr hn0)
  rw [tp12e_latticeRadial_integral m n hm hn
    (fun u => (tp12e_radiusWeight (tp12e_latticeRadiusInverse m n u) /
      Real.sqrt (2 * |((m*n : ℤ) : ℝ)| + u^2)) *
      g (|((m*n : ℤ) : ℝ)| + u^2))]
  apply integral_congr_ae
  filter_upwards [] with r
  rw [tp12e_latticeRadial_leftInverse m n hm hn r, tp12e_latticeRadial_energy]
  have hp : 0 < Real.sqrt (2 * |((m*n : ℤ) : ℝ)| +
      (tp12e_latticeRadial m n r)^2) := by
    apply Real.sqrt_pos.2
    nlinarith [sq_nonneg (tp12e_latticeRadial m n r)]
  field_simp [ne_of_gt hp] <;> ring

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

-- The logarithmic inverse agrees with the physical center and arsinh shift.
theorem tp12e_latticeRadiusInverse_center (m n : ℤ)
    (hm : m ≠ 0) (hn : n ≠ 0) (u : ℝ) :
    tp12e_latticeRadiusInverse m n u =
      Real.log (Real.sqrt |((m*n : ℤ) : ℝ)| / |(m : ℝ)|) +
        tp12e_radiusDelta (m*n) u := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hmpos := abs_pos.mpr hm0
  let a := |((m*n : ℤ) : ℝ)|
  have ha : 0 < a := by
    dsimp [a]
    rw [Int.cast_mul, abs_mul]
    exact mul_pos hmpos (abs_pos.mpr hn0)
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have ht : 0 < Real.sqrt (2*a) := Real.sqrt_pos.2 (by positivity)
  have htwo : 0 < Real.sqrt (2 : ℝ) := by positivity
  have hmul : Real.sqrt (2*a) = Real.sqrt 2 * Real.sqrt a := by
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
  have hrad : Real.sqrt (2*a + u^2) =
      Real.sqrt (2*a) * Real.sqrt (1 + (u / Real.sqrt (2*a))^2) := by
    rw [← Real.sqrt_mul (show 0 ≤ 2*a by positivity)]
    congr 1
    have ht2 : (Real.sqrt (2*a))^2 = 2*a := Real.sq_sqrt (by positivity)
    rw [div_pow, ht2]
    field_simp [ne_of_gt ha] <;> ring
  have hroot := tp12e_radius_inverse_root a u ha
  have hp : 0 < (Real.sqrt (2*a+u^2)+u)/Real.sqrt 2 := hroot.1
  change Real.log (((Real.sqrt (2*a+u^2)+u)/Real.sqrt 2)/|(m : ℝ)|) =
    Real.log (Real.sqrt a / |(m : ℝ)|) +
      Real.arsinh (u / Real.sqrt (2*a))
  apply Real.exp_injective
  rw [Real.exp_log (div_pos hp hmpos), Real.exp_add,
    Real.exp_log (div_pos hs hmpos), Real.exp_arsinh, hrad]
  rw [hmul]
  field_simp [ne_of_gt hmpos, ne_of_gt hs, ne_of_gt htwo] <;> ring

theorem tp12e_radiusDelta_neg (j : ℤ) (u : ℝ) :
    tp12e_radiusDelta j (-u) = -tp12e_radiusDelta j u := by
  unfold tp12e_radiusDelta
  rw [neg_div, Real.arsinh_neg]

theorem tp12e_latticeRadiusInverse_branches (m n : ℤ)
    (hm : m ≠ 0) (hn : n ≠ 0) (u : ℝ) :
    tp12e_latticeRadiusInverse m n u =
      tp12e_radiusCenter (m*n) m.natAbs + tp12e_radiusDelta (m*n) u ∧
    tp12e_latticeRadiusInverse m n (-u) =
      tp12e_radiusCenter (m*n) m.natAbs - tp12e_radiusDelta (m*n) u := by
  have hc : (m.natAbs : ℝ) = |(m : ℝ)| := by
    rw [Int.cast_natAbs, Int.cast_abs]
  unfold tp12e_radiusCenter
  rw [hc, tp12e_latticeRadiusInverse_center m n hm hn u,
    tp12e_latticeRadiusInverse_center m n hm hn (-u),
    tp12e_radiusDelta_neg, sub_eq_add_neg]
  exact ⟨rfl, rfl⟩

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

theorem tp12e_fold_integral (g : ℝ → ℝ) (hg : Integrable g)
    (hn : Integrable (fun x => g (-x))) :
    (∫ x : ℝ, g x) = ∫ x in Ioi (0 : ℝ), (g x + g (-x)) := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (Homeomorph.neg ℝ).measurableEmbedding
    ((Ioi (0 : ℝ)).indicator (fun x => g (-x)))
  have he : (∫ x in Iio (0 : ℝ), g x) =
      ∫ x in Ioi (0 : ℝ), g (-x) := by
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi, ← h]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x < 0
    · rw [Set.indicator_of_mem (show x ∈ Iio (0 : ℝ) from hx),
        Set.indicator_of_mem (show -x ∈ Ioi (0 : ℝ) from neg_pos.mpr hx)]
      simp
    · rw [Set.indicator_of_not_mem (show x ∉ Iio (0 : ℝ) from hx),
        Set.indicator_of_not_mem (show -x ∉ Ioi (0 : ℝ) from by
          change ¬ 0 < -x
          linarith)]
  have hc := integral_add_compl (s := Iio (0 : ℝ)) measurableSet_Iio hg
  rw [compl_Iio, integral_Ici_eq_integral_Ioi, he] at hc
  rw [integral_add hg.integrableOn hn.integrableOn, ← hc]
  ring

theorem tp12e_latticeRadius_folded (m n : ℤ)
    (hm : m ≠ 0) (hn : n ≠ 0) (g : ℝ → ℝ)
    (hi : Integrable (fun u : ℝ =>
      (tp12e_radiusWeight (tp12e_latticeRadiusInverse m n u) /
        Real.sqrt (2 * |((m*n : ℤ) : ℝ)| + u^2)) *
        g (|((m*n : ℤ) : ℝ)| + u^2)))
    (hir : Integrable (fun u : ℝ =>
      (tp12e_radiusWeight (tp12e_latticeRadiusInverse m n (-u)) /
        Real.sqrt (2 * |((m*n : ℤ) : ℝ)| + (-u)^2)) *
        g (|((m*n : ℤ) : ℝ)| + (-u)^2))) :
    (∫ r : ℝ, tp12e_radiusWeight r * g (tp12e_latticeEnergy m n r)) =
      ∫ u in Ioi (0 : ℝ),
        tp12e_radiusVectorDensity (m*n) (tp12e_radiusCenter (m*n) m.natAbs)
          (tp12e_radiusDelta (m*n) u) u * g (|((m*n : ℤ) : ℝ)| + u^2) := by
  rw [tp12e_latticeRadius_pushforward m n hm hn g,
    tp12e_fold_integral _ hi hir]
  apply integral_congr_ae
  filter_upwards [] with u
  obtain ⟨hp, hq⟩ := tp12e_latticeRadiusInverse_branches m n hm hn u
  rw [hp, hq, neg_sq]
  unfold tp12e_radiusVectorDensity
  rw [add_div, add_mul]

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

theorem tp12e_radius_thermal_integrable (j : ℤ) (hj : j ≠ 0)
    (b : ℝ) (hb : 0 < b) (R : ℝ → ℝ) (hR : Measurable R) :
    Integrable (fun u : ℝ =>
      (tp12e_radiusWeight (R u) / Real.sqrt (2 * |(j : ℝ)| + u^2)) *
        Real.exp (-b * (|(j : ℝ)| + u^2))) := by
  have hn : (1 : ℤ) ≤ |j| := by
    have hp : 0 < |j| := abs_pos.mpr hj
    omega
  have ha : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast hn
  have hm : Measurable (fun u : ℝ =>
      (tp12e_radiusWeight (R u) / Real.sqrt (2 * |(j : ℝ)| + u^2)) *
        Real.exp (-b * (|(j : ℝ)| + u^2))) := by
    have hw := tp12e_radiusWeight_continuous.measurable.comp hR
    fun_prop
  apply ((integrable_exp_neg_mul_sq hb).const_mul
    ((Real.sqrt Real.pi)⁻¹)).mono' hm.aestronglyMeasurable
  filter_upwards [] with u
  have hd : 1 ≤ Real.sqrt (2 * |(j : ℝ)| + u^2) := by
    calc
      1 = Real.sqrt 1 := by norm_num
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u])
  have hp := (tp12e_radiusWeight_pos (R u)).le
  have hq : tp12e_radiusWeight (R u) / Real.sqrt (2 * |(j : ℝ)| + u^2)
      ≤ (Real.sqrt Real.pi)⁻¹ := by
    apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hd)).2
    calc
      _ ≤ (Real.sqrt Real.pi)⁻¹ := tp12e_radiusWeight_upper _
      _ ≤ _ := by
        simpa using mul_le_mul_of_nonneg_left hd
          (show 0 ≤ (Real.sqrt Real.pi)⁻¹ by positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
    (div_nonneg hp (Real.sqrt_nonneg _)) (Real.exp_pos _).le)]
  exact mul_le_mul hq (Real.exp_le_exp.mpr (by nlinarith [abs_nonneg (j : ℝ)]))
    (Real.exp_pos _).le (by positivity)

theorem tp12e_latticeRadius_thermal_folded (m n : ℤ)
    (hm : m ≠ 0) (hn : n ≠ 0) (b : ℝ) (hb : 0 < b) :
    (∫ r : ℝ, tp12e_radiusWeight r * Real.exp (-b * tp12e_latticeEnergy m n r)) =
      ∫ u in Ioi (0 : ℝ),
        tp12e_radiusVectorDensity (m*n) (tp12e_radiusCenter (m*n) m.natAbs)
          (tp12e_radiusDelta (m*n) u) u *
          Real.exp (-b * (|((m*n : ℤ) : ℝ)| + u^2)) := by
  have hR : Measurable (tp12e_latticeRadiusInverse m n) := by
    unfold tp12e_latticeRadiusInverse
    fun_prop
  apply tp12e_latticeRadius_folded m n hm hn (fun E => Real.exp (-b * E))
  · exact tp12e_radius_thermal_integrable (m*n) (mul_ne_zero hm hn) b hb _ hR
  · simp only [neg_sq]
    exact tp12e_radius_thermal_integrable (m*n) (mul_ne_zero hm hn) b hb _
      (hR.comp measurable_id.neg)

theorem tp12e_latticeRadius_sign_pair (m n : ℤ) (r : ℝ) :
    tp12e_latticeEnergy (-m) (-n) r = tp12e_latticeEnergy m n r := by
  unfold tp12e_latticeEnergy
  simp only [Int.cast_neg, neg_sq]

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

theorem tp12e_divisor_of_lattice (m n : ℤ) (hm : m ≠ 0) (hn : n ≠ 0) :
    m.natAbs ∈ tp12e_radiusDivisors (m*n) := by
  have hp : 0 < m.natAbs := Int.natAbs_pos.mpr hm
  have hq : 0 < n.natAbs := Int.natAbs_pos.mpr hn
  unfold tp12e_radiusDivisors
  rw [Finset.mem_filter, Finset.mem_Icc, Int.natAbs_mul]
  exact ⟨⟨by omega, by nlinarith⟩, dvd_mul_right _ _⟩

theorem tp12e_positive_divisor_lattice (j : ℤ) (d : ℕ)
    (hd : d ∈ tp12e_radiusDivisors j) :
    0 < (d : ℤ) ∧ (d : ℤ) * (j / (d : ℤ)) = j := by
  unfold tp12e_radiusDivisors at hd
  rw [Finset.mem_filter, Finset.mem_Icc] at hd
  have hp : 0 < (d : ℤ) := by exact_mod_cast (show 0 < d by omega)
  have hab : (d : ℤ) ∣ (j.natAbs : ℤ) := by exact_mod_cast hd.2
  have hj : (d : ℤ) ∣ j := by
    apply Int.natAbs_dvd_natAbs.mp
    simpa using hd.2
  exact ⟨hp, by rw [mul_comm, Int.ediv_mul_cancel hj]⟩

theorem tp12e_lattice_divisor_thermal_sum (j : ℤ) (hj : j ≠ 0)
    (b : ℝ) (hb : 0 < b) :
    (2 * ∑ d ∈ tp12e_radiusDivisors j,
      ∫ r : ℝ, tp12e_radiusWeight r *
        Real.exp (-b * tp12e_latticeEnergy (d : ℤ) (j / (d : ℤ)) r)) =
      2 * ∑ d ∈ tp12e_radiusDivisors j,
        ∫ u in Ioi (0 : ℝ),
          tp12e_radiusVectorDensity j (tp12e_radiusCenter j d)
            (tp12e_radiusDelta j u) u *
            Real.exp (-b * (|(j : ℝ)| + u^2)) := by
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  obtain ⟨hp, he⟩ := tp12e_positive_divisor_lattice j d hd
  have hn : j / (d : ℤ) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at he
    exact hj he.symm
  rw [tp12e_latticeRadius_thermal_folded _ _ (ne_of_gt hp) hn b hb, he]
  simp

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

theorem tp12e_lattice_positive_unique (j m n : ℤ)
    (hm : 0 < m) (he : m*n = j) :
    n = j / m := by
  rw [← he, mul_comm, Int.mul_ediv_cancel _ (ne_of_gt hm)]

theorem tp12e_lattice_signed_exhaustive (j m n : ℤ)
    (hj : j ≠ 0) (he : m*n = j) :
    ∃ d : ℕ, d ∈ tp12e_radiusDivisors j ∧
      ((m = (d : ℤ) ∧ n = j / (d : ℤ)) ∨
       (m = -(d : ℤ) ∧ n = -(j / (d : ℤ)))) := by
  have hm : m ≠ 0 := by intro h; simp [h] at he; exact hj he.symm
  have hn : n ≠ 0 := by intro h; simp [h] at he; exact hj he.symm
  have hd := tp12e_divisor_of_lattice m n hm hn
  rw [he] at hd
  refine ⟨m.natAbs, hd, ?_⟩
  have hc : (m.natAbs : ℤ) = |m| := Int.natCast_natAbs m
  by_cases hp : 0 < m
  · have h : (m.natAbs : ℤ) = m := by rw [hc, abs_of_pos hp]
    left
    rw [h]
    exact ⟨rfl, tp12e_lattice_positive_unique j m n hp he⟩
  · have h : (m.natAbs : ℤ) = -m := by rw [hc, abs_of_neg (by omega)]
    right
    rw [h]
    have he' : (-m)*(-n) = j := by simpa using he
    have hh := tp12e_lattice_positive_unique j (-m) (-n) (by omega) he'
    exact ⟨by simp, by omega⟩

theorem tp12e_lattice_signed_divisor_unique (m : ℤ) (d : ℕ)
    (h : m = (d : ℤ) ∨ m = -(d : ℤ)) :
    m.natAbs = d := by
  rcases h with h | h <;> rw [h] <;> simp

theorem tp12e_vector_thermal_integrable (j : ℤ) (hj : j ≠ 0)
    (d : ℕ) (b : ℝ) (hb : 0 < b) :
    Integrable (fun u : ℝ =>
      tp12e_radiusVectorDensity j (tp12e_radiusCenter j d)
        (tp12e_radiusDelta j u) u * Real.exp (-b * (|(j : ℝ)| + u^2))) := by
  have hp : Measurable (fun u : ℝ => tp12e_radiusCenter j d + tp12e_radiusDelta j u) := by
    unfold tp12e_radiusDelta
    exact measurable_const.add (Real.continuous_arsinh.measurable.comp
      (measurable_id.div_const _))
  have hn : Measurable (fun u : ℝ => tp12e_radiusCenter j d - tp12e_radiusDelta j u) := by
    unfold tp12e_radiusDelta
    exact measurable_const.sub (Real.continuous_arsinh.measurable.comp
      (measurable_id.div_const _))
  have h := (tp12e_radius_thermal_integrable j hj b hb _ hp).add
    (tp12e_radius_thermal_integrable j hj b hb _ hn)
  convert h using 1
  funext u
  unfold tp12e_radiusVectorDensity
  rw [add_div, add_mul]
  rfl

theorem tp12e_nonzeroFiller_thermal_identity (j : ℤ) (hj : j ≠ 0)
    (b : ℝ) (hb : 0 < b) :
    (2 * ∑ d ∈ tp12e_radiusDivisors j,
      ∫ r : ℝ, tp12e_radiusWeight r *
        Real.exp (-b * tp12e_latticeEnergy (d : ℤ) (j / (d : ℤ)) r)) =
      ∫ u in Ioi (0 : ℝ), tp12e_nonzeroFiller j u *
        Real.exp (-b * (|(j : ℝ)| + u^2)) := by
  rw [tp12e_lattice_divisor_thermal_sum j hj b hb,
    ← integral_finset_sum _ (fun d _ =>
      (tp12e_vector_thermal_integrable j hj d b hb).integrableOn),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with u
  unfold tp12e_nonzeroFiller
  rw [← Finset.sum_mul]
  ring

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

def tp12e_scalarRadial (a r : ℝ) : ℝ := a * Real.exp r / Real.sqrt 2

theorem tp12e_scalarRadial_pos (a r : ℝ) (ha : 0 < a) :
    0 < tp12e_scalarRadial a r := by
  unfold tp12e_scalarRadial
  positivity

theorem tp12e_scalarRadial_deriv (a r : ℝ) :
    HasDerivAt (tp12e_scalarRadial a) (tp12e_scalarRadial a r) r := by
  unfold tp12e_scalarRadial
  exact ((Real.hasDerivAt_exp r).const_mul a).div_const (Real.sqrt 2)

theorem tp12e_scalarRadial_inverse (a u : ℝ) (ha : 0 < a) (hu : 0 < u) :
    tp12e_scalarRadial a (Real.log (Real.sqrt 2 * u / a)) = u := by
  unfold tp12e_scalarRadial
  rw [Real.exp_log (by positivity : 0 < Real.sqrt 2 * u / a)]
  field_simp [ne_of_gt ha, ne_of_gt (Real.sqrt_pos.2 (by norm_num : 0 < (2 : ℝ)))] <;> ring

theorem tp12e_scalarRadial_leftInverse (a r : ℝ) (ha : 0 < a) :
    Real.log (Real.sqrt 2 * tp12e_scalarRadial a r / a) = r := by
  have h : Real.sqrt 2 * tp12e_scalarRadial a r / a = Real.exp r := by
    unfold tp12e_scalarRadial
    field_simp [ne_of_gt ha, ne_of_gt (Real.sqrt_pos.2 (by norm_num : 0 < (2 : ℝ)))] <;> ring
  rw [h, Real.log_exp]

theorem tp12e_scalarRadial_range (a : ℝ) (ha : 0 < a) :
    Set.range (tp12e_scalarRadial a) = Ioi 0 := by
  ext u
  constructor
  · rintro ⟨r, rfl⟩
    exact tp12e_scalarRadial_pos a r ha
  · intro hu
    exact ⟨Real.log (Real.sqrt 2 * u / a), tp12e_scalarRadial_inverse a u ha hu⟩

theorem tp12e_scalarRadial_injective (a : ℝ) (ha : 0 < a) :
    Function.Injective (tp12e_scalarRadial a) := by
  intro r s h
  have h' := congrArg (fun u => Real.log (Real.sqrt 2 * u / a)) h
  simpa only [tp12e_scalarRadial_leftInverse a _ ha] using h'

theorem tp12e_scalarRadial_integral (a : ℝ) (ha : 0 < a) (g : ℝ → ℝ) :
    (∫ u in Ioi (0 : ℝ), g u) =
      ∫ r : ℝ, tp12e_scalarRadial a r * g (tp12e_scalarRadial a r) := by
  have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Set.univ) (f := tp12e_scalarRadial a)
    (f' := tp12e_scalarRadial a) MeasurableSet.univ
    (fun r _ => (tp12e_scalarRadial_deriv a r).hasDerivWithinAt)
    (tp12e_scalarRadial_injective a ha).injOn g
  rw [Set.image_univ, tp12e_scalarRadial_range a ha] at h
  simp only [Measure.restrict_univ, smul_eq_mul] at h
  rw [h]
  apply integral_congr_ae
  filter_upwards [] with r
  rw [abs_of_pos (tp12e_scalarRadial_pos a r ha)]

theorem tp12e_scalarRadius_pushforward (a : ℝ) (ha : 0 < a) (g : ℝ → ℝ) :
    (∫ r : ℝ, tp12e_radiusWeight r * g ((tp12e_scalarRadial a r)^2)) =
      ∫ u in Ioi (0 : ℝ),
        (tp12e_radiusWeight (Real.log (Real.sqrt 2 * u / a)) / u) * g (u^2) := by
  rw [tp12e_scalarRadial_integral a ha]
  apply integral_congr_ae
  filter_upwards [] with r
  rw [tp12e_scalarRadial_leftInverse a r ha]
  field_simp [ne_of_gt (tp12e_scalarRadial_pos a r ha)] <;> ring

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

theorem tp12e_radiusWeight_even (r : ℝ) :
    tp12e_radiusWeight (-r) = tp12e_radiusWeight r := by
  simp [tp12e_radiusWeight, neg_sq]

theorem tp12e_scalar_axis_energy (n : ℕ) (r : ℝ) :
    tp12e_latticeEnergy ((n : ℤ) + 1) 0 r =
      (tp12e_scalarRadial ((n : ℝ) + 1) r)^2 := by
  unfold tp12e_latticeEnergy tp12e_scalarRadial
  push_cast
  simp only [Int.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, add_zero]
  rw [div_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), mul_pow, ← Real.exp_nat_mul]
  ring_nf

theorem tp12e_scalar_axis_swap (m : ℤ) (r : ℝ) :
    tp12e_latticeEnergy 0 m r = tp12e_latticeEnergy m 0 (-r) := by
  simp [tp12e_latticeEnergy]

theorem tp12e_scalar_axis_exhaustive (m n : ℤ) (h : m*n = 0) :
    (m = 0 ∧ n = 0) ∨
      (∃ k : ℕ, (m = (k : ℤ) + 1 ∨ m = -((k : ℤ) + 1)) ∧ n = 0) ∨
      (∃ k : ℕ, m = 0 ∧ (n = (k : ℤ) + 1 ∨ n = -((k : ℤ) + 1))) := by
  rcases mul_eq_zero.mp h with hm | hn
  · by_cases hz : n = 0
    · exact Or.inl ⟨hm, hz⟩
    · right; right
      refine ⟨n.natAbs - 1, hm, ?_⟩
      have hp : 0 < n.natAbs := Int.natAbs_pos.mpr hz
      have hc : (n.natAbs : ℤ) = |n| := Int.natCast_natAbs n
      by_cases hpos : 0 ≤ n
      · left; rw [abs_of_nonneg hpos] at hc; omega
      · right; rw [abs_of_neg (by omega)] at hc; omega
  · by_cases hz : m = 0
    · exact Or.inl ⟨hz, hn⟩
    · right; left
      refine ⟨m.natAbs - 1, ?_, hn⟩
      have hp : 0 < m.natAbs := Int.natAbs_pos.mpr hz
      have hc : (m.natAbs : ℤ) = |m| := Int.natCast_natAbs m
      by_cases hpos : 0 ≤ m
      · left; rw [abs_of_nonneg hpos] at hc; omega
      · right; rw [abs_of_neg (by omega)] at hc; omega

theorem tp12e_scalar_axis_pushforward (n : ℕ) (g : ℝ → ℝ) :
    (∫ r : ℝ, tp12e_radiusWeight r *
      g (tp12e_latticeEnergy ((n : ℤ) + 1) 0 r)) =
    ∫ u in Ioi (0 : ℝ),
      (tp12e_radiusWeight (Real.log (Real.sqrt 2 * u / ((n : ℝ) + 1))) / u) *
      g (u^2) := by
  simp only [tp12e_scalar_axis_energy]
  exact tp12e_scalarRadius_pushforward _ (by positivity) g

theorem tp12e_scalar_density_tsum (u : ℝ) (hu : 0 < u) :
    Summable (fun n : ℕ =>
      4 * (tp12e_radiusWeight (Real.log (Real.sqrt 2 * u / ((n : ℝ) + 1))) / u)) ∧
    (∑' n : ℕ, 4 * (tp12e_radiusWeight
      (Real.log (Real.sqrt 2 * u / ((n : ℝ) + 1))) / u)) =
      tp12e_scalarOrdinary u := by
  have h := (tp12e_scalarSeries_summable u hu).mul_left (4 / u)
  have he : (fun n : ℕ => 4 * (tp12e_radiusWeight
      (Real.log (Real.sqrt 2 * u / ((n : ℝ) + 1))) / u)) =
      fun n : ℕ => (4 / u) * tp12e_radiusWeight
        (Real.log (Real.sqrt 2 * u / ((n : ℝ) + 1))) := by
    funext n
    ring
  rw [he]
  exact ⟨h, by rw [tsum_mul_left]; rfl⟩

theorem tp12e_scalar_zero_energy (r : ℝ) :
    tp12e_latticeEnergy 0 0 r = 0 := by
  simp [tp12e_latticeEnergy]

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

def tp12e_scalarThermalTerm (b : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  4 * (tp12e_radiusWeight (Real.log (Real.sqrt 2 * u / ((n : ℝ) + 1))) / u) *
    Real.exp (-b * u^2)

theorem tp12e_scalarThermalTerm_measurable (b : ℝ) (n : ℕ) :
    Measurable (tp12e_scalarThermalTerm b n) := by
  unfold tp12e_scalarThermalTerm
  have hw := tp12e_radiusWeight_continuous.measurable
  fun_prop

theorem tp12e_scalarThermalTerm_nonneg (b : ℝ) (n : ℕ) (u : ℝ) (hu : 0 < u) :
    0 ≤ tp12e_scalarThermalTerm b n u := by
  unfold tp12e_scalarThermalTerm
  have hw := tp12e_radiusWeight_pos (Real.log (Real.sqrt 2 * u / ((n : ℝ) + 1)))
  positivity

theorem tp12e_scalarThermalTerm_bound (b : ℝ) (n : ℕ) (u : ℝ) (hu : 0 < u) :
    tp12e_scalarThermalTerm b n u ≤
      (8 * ((Real.sqrt Real.pi)⁻¹ * Real.exp 1) *
        (1 / ((n : ℝ) + 1)^2)) * (u * Real.exp (-b*u^2)) := by
  have h := tp12e_scalarTerm_le u hu n
  unfold tp12e_scalarMajorant at h
  have hs : (Real.sqrt (2 : ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  rw [mul_pow, hs] at h
  unfold tp12e_scalarThermalTerm
  have he : 4 * (tp12e_radiusWeight (Real.log (Real.sqrt 2 * u / ((n : ℝ) + 1))) / u) =
      (4/u) * tp12e_radiusWeight (Real.log (Real.sqrt 2 * u / ((n : ℝ) + 1))) := by ring
  rw [he]
  calc
    _ ≤ ((4/u) * (((Real.sqrt Real.pi)⁻¹ * Real.exp 1) * (2*u^2) *
        (1 / ((n : ℝ) + 1)^2))) * Real.exp (-b*u^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)
    _ = _ := by field_simp [ne_of_gt hu] <;> ring

theorem tp12e_scalarThermalTerm_tsum (b u : ℝ) (hu : 0 < u) :
    (∑' n : ℕ, tp12e_scalarThermalTerm b n u) =
      tp12e_scalarOrdinary u * Real.exp (-b*u^2) := by
  unfold tp12e_scalarThermalTerm
  rw [tsum_mul_right, (tp12e_scalar_density_tsum u hu).2]

theorem tp12e_radiusWeight_integral :
    (∫ r : ℝ, tp12e_radiusWeight r) = 1 := by
  unfold tp12e_radiusWeight
  rw [integral_const_mul]
  have he : (fun r : ℝ => Real.exp (-r^2)) =
      fun r : ℝ => Real.exp (-(1 : ℝ)*r^2) := by funext r; ring_nf
  rw [he, integral_gaussian]
  simp [ne_of_gt (Real.sqrt_pos.2 Real.pi_pos)]

theorem tp12e_zeroVector_thermal (b : ℝ) :
    (∫ r : ℝ, tp12e_radiusWeight r *
      Real.exp (-b * tp12e_latticeEnergy 0 0 r)) = 1 := by
  simpa only [tp12e_scalar_zero_energy, mul_zero, Real.exp_zero, mul_one]
    using tp12e_radiusWeight_integral

theorem tp12e_scalarThermal_interchange (b : ℝ)
    (hi : IntegrableOn (fun u : ℝ => u * Real.exp (-b*u^2)) (Ioi 0)) :
    (∑' n : ℕ, ∫ u in Ioi (0 : ℝ), tp12e_scalarThermalTerm b n u) =
      ∫ u in Ioi (0 : ℝ), tp12e_scalarOrdinary u * Real.exp (-b*u^2) := by
  let C : ℕ → ℝ := fun n => 8 * ((Real.sqrt Real.pi)⁻¹ * Real.exp 1) *
    (1 / ((n : ℝ) + 1)^2)
  have hC (n : ℕ) : 0 ≤ C n := by dsimp [C]; positivity
  have hs : Summable C := by
    have h := (Real.summable_one_div_nat_add_rpow 1 2).2 (by norm_num)
    have h' : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)^2) := by
      simpa [Real.rpow_natCast] using h
    exact h'.mul_left _
  have hb (n : ℕ) : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      ‖tp12e_scalarThermalTerm b n u‖ ≤ C n * (u * Real.exp (-b*u^2)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (tp12e_scalarThermalTerm_nonneg b n u hu)]
    exact tp12e_scalarThermalTerm_bound b n u hu
  have hF (n : ℕ) : IntegrableOn (tp12e_scalarThermalTerm b n) (Ioi 0) :=
    (hi.const_mul (C n)).mono' (tp12e_scalarThermalTerm_measurable b n).aestronglyMeasurable (hb n)
  have hn : Summable (fun n => ∫ u in Ioi (0 : ℝ), ‖tp12e_scalarThermalTerm b n u‖) := by
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _)) _ (hs.mul_right (∫ u in Ioi (0 : ℝ), u * Real.exp (-b*u^2)))
    intro n
    rw [← integral_const_mul]
    exact integral_mono_ae (hF n).norm (hi.const_mul (C n)) (hb n)
  rw [integral_tsum_of_summable_integral_norm hF hn]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
  exact tp12e_scalarThermalTerm_tsum b u hu

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

theorem tp12e_gaussian_first_moment_integrable (b : ℝ) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ => u * Real.exp (-b*u^2)) (Ioi 0) := by
  have h := (tp12c_radial_first_moment_integrable b hb).const_mul (Real.exp b)
  have hm : Measurable (fun u : ℝ => u * Real.exp (-b*u^2)) := by fun_prop
  apply h.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hu.le (Real.exp_pos _).le)]
  have he : -b*u^2 ≤ b + (-b*u) := by
    nlinarith [mul_nonneg hb.le (sq_nonneg (u - 1/2))]
  calc
    _ ≤ u * Real.exp (b + (-b*u)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hu.le
    _ = _ := by rw [Real.exp_add]; ring

theorem tp12e_scalarThermal_interchange_positive (b : ℝ) (hb : 0 < b) :
    (∑' n : ℕ, ∫ u in Ioi (0 : ℝ), tp12e_scalarThermalTerm b n u) =
      ∫ u in Ioi (0 : ℝ), tp12e_scalarOrdinary u * Real.exp (-b*u^2) :=
  tp12e_scalarThermal_interchange b (tp12e_gaussian_first_moment_integrable b hb)

theorem tp12e_scalar_axis_thermal (b : ℝ) (n : ℕ) :
    4 * (∫ r : ℝ, tp12e_radiusWeight r *
      Real.exp (-b * tp12e_latticeEnergy ((n : ℤ) + 1) 0 r)) =
      ∫ u in Ioi (0 : ℝ), tp12e_scalarThermalTerm b n u := by
  rw [tp12e_scalar_axis_pushforward n (fun E => Real.exp (-b*E)),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with u
  unfold tp12e_scalarThermalTerm
  ring

theorem tp12e_scalar_axis_thermal_sum (b : ℝ) (hb : 0 < b) :
    (∑' n : ℕ, 4 * (∫ r : ℝ, tp12e_radiusWeight r *
      Real.exp (-b * tp12e_latticeEnergy ((n : ℤ) + 1) 0 r))) =
      ∫ u in Ioi (0 : ℝ), tp12e_scalarOrdinary u * Real.exp (-b*u^2) := by
  simp only [tp12e_scalar_axis_thermal]
  exact tp12e_scalarThermal_interchange_positive b hb

theorem tp12e_scalarOrdinary_thermal_integrable (b : ℝ) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ => tp12e_scalarOrdinary u * Real.exp (-b*u^2)) (Ioi 0) := by
  let C : ℝ := 8 * ((Real.sqrt Real.pi)⁻¹ * Real.exp 1) *
    (∑' n : ℕ, 1 / ((n : ℝ) + 1)^2)
  have hm : Measurable tp12e_scalarOrdinary := by
    unfold tp12e_scalarOrdinary
    have hterm (n : ℕ) : Measurable (fun u : ℝ =>
        tp12e_radiusWeight (Real.log (Real.sqrt 2 * u / ((n : ℝ) + 1)))) :=
      tp12e_radiusWeight_continuous.measurable.comp
        (Real.measurable_log.comp ((measurable_const.mul measurable_id).div_const _))
    have hs : Measurable (fun u : ℝ => ∑' n : ℕ,
        tp12e_radiusWeight (Real.log (Real.sqrt 2 * u / ((n : ℝ) + 1)))) :=
      by
        let F : ℕ → ℝ → ℝ := fun N u => if u = 0 then 0 else
          ∑ n ∈ Finset.range N, tp12e_radiusWeight
            (Real.log (Real.sqrt 2 * u / ((n : ℝ) + 1)))
        apply measurable_of_tendsto_metrizable (f := F)
        · intro N
          exact Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const
            (Finset.measurable_sum _ (fun n _ => hterm n))
        · apply tendsto_pi_nhds.2
          intro u
          by_cases hu : u = 0
          · subst u
            have hn : ¬ Summable (fun _ : ℕ => tp12e_radiusWeight 0) := by
              intro h
              have ht := h.tendsto_atTop_zero
              exact (ne_of_gt (tp12e_radiusWeight_pos 0)) (tendsto_nhds_unique tendsto_const_nhds ht)
            simpa [F, tsum_eq_zero_of_not_summable hn] using
              (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds 0))
          · have hsum : Summable (fun n : ℕ =>
                tp12e_radiusWeight (Real.log (Real.sqrt 2 * u / ((n : ℝ) + 1)))) := by
              apply (tp12e_scalarSeries_summable |u| (abs_pos.mpr hu)).congr
              intro n
              congr 1
              rw [← Real.log_abs (Real.sqrt 2 * u / ((n : ℝ) + 1)), abs_div, abs_mul,
                abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (by positivity : 0 < (n : ℝ) + 1)]
            simpa [F, hu] using hsum.hasSum.tendsto_sum_nat
    exact (measurable_const.div measurable_id).mul hs
  apply ((tp12e_gaussian_first_moment_integrable b hb).const_mul C).mono'
    (hm.mul (by fun_prop)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (tp12e_scalarOrdinary_nonneg u hu.le) (Real.exp_pos _).le)]
  calc
    _ ≤ (C*u) * Real.exp (-b*u^2) :=
      mul_le_mul_of_nonneg_right (tp12e_scalarOrdinary_linear_bound u hu) (Real.exp_pos _).le
    _ = _ := by ring

theorem tp12e_scalar_filler_thermal_identity (y : ℝ) (hy : 0 < y) :
    Real.sqrt y * (∫ u in Ioi (0 : ℝ), tp12e_filler 0 u *
      Real.exp (-(2*Real.pi*y)*u^2)) =
    1 + Real.sqrt y * (∑' n : ℕ, 4 * (∫ r : ℝ, tp12e_radiusWeight r *
      Real.exp (-(2*Real.pi*y)*tp12e_latticeEnergy ((n : ℤ) + 1) 0 r))) := by
  let b := 2*Real.pi*y
  have hb : 0 < b := by dsimp [b]; positivity
  change Real.sqrt y * (∫ u in Ioi (0 : ℝ), tp12e_filler 0 u *
    Real.exp (-b*u^2)) = 1 + Real.sqrt y * _
  rw [tp12e_scalar_axis_thermal_sum b hb]
  have he : (fun u : ℝ => tp12e_filler 0 u * Real.exp (-b*u^2)) =
      fun u : ℝ => tp12e_scalarOrdinary u * Real.exp (-b*u^2) +
        (2*Real.sqrt 2) * Real.exp (-b*u^2) := by
    funext u
    simp [tp12e_filler, tp12e_scalarFiller]
    <;> ring
  rw [he, integral_add (tp12e_scalarOrdinary_thermal_integrable b hb)
    (((integrable_exp_neg_mul_sq hb).const_mul (2*Real.sqrt 2)).integrableOn),
    integral_const_mul]
  have hs : Real.sqrt (2*y) = Real.sqrt 2 * Real.sqrt y :=
    Real.sqrt_mul (by norm_num) y
  have h := tp11_emb02_scalar_constant_gaussian y hy
  rw [hs] at h
  dsimp [b]
  nlinarith [h]

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

def tp12e_latticeThermal (b : ℝ) (m n : ℤ) : ℝ :=
  ∫ r : ℝ, tp12e_radiusWeight r * Real.exp (-b * tp12e_latticeEnergy m n r)

theorem tp12e_latticeThermal_sign (b : ℝ) (m n : ℤ) :
    tp12e_latticeThermal b (-m) (-n) = tp12e_latticeThermal b m n := by
  simp only [tp12e_latticeThermal, tp12e_latticeRadius_sign_pair]

theorem tp12e_latticeThermal_axis_swap (b : ℝ) (m : ℤ) :
    tp12e_latticeThermal b 0 m = tp12e_latticeThermal b m 0 := by
  unfold tp12e_latticeThermal
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (Homeomorph.neg ℝ).measurableEmbedding
    (fun r : ℝ => tp12e_radiusWeight r * Real.exp (-b * tp12e_latticeEnergy m 0 r))
  rw [← h]
  apply integral_congr_ae
  filter_upwards [] with r
  simp only [Function.comp_apply, tp12e_radiusWeight_even, tp12e_scalar_axis_swap]

theorem tp12e_latticeThermal_four_axes (b : ℝ) (m : ℤ) :
    tp12e_latticeThermal b m 0 + tp12e_latticeThermal b (-m) 0 +
      tp12e_latticeThermal b 0 m + tp12e_latticeThermal b 0 (-m) =
      4 * tp12e_latticeThermal b m 0 := by
  have h := tp12e_latticeThermal_sign b m 0
  simp only [neg_zero] at h
  rw [tp12e_latticeThermal_axis_swap b m, tp12e_latticeThermal_axis_swap b (-m), h]
  ring

def tp12e_latticeSpinRow (b : ℝ) (j : ℤ) : ℝ :=
  if j = 0 then ∑' n : ℕ, 4 * tp12e_latticeThermal b ((n : ℤ)+1) 0
  else 2 * ∑ d ∈ tp12e_radiusDivisors j, tp12e_latticeThermal b (d : ℤ) (j / (d : ℤ))

theorem tp12e_latticeSpinRow_nonzero (b : ℝ) (hb : 0 < b) (j : ℤ) (hj : j ≠ 0) :
    tp12e_latticeSpinRow b j =
      ∫ u in Ioi (0 : ℝ), tp12e_filler j u * Real.exp (-b*(|(j : ℝ)|+u^2)) := by
  simpa only [tp12e_latticeSpinRow, if_neg hj, tp12e_latticeThermal, tp12e_filler]
    using tp12e_nonzeroFiller_thermal_identity j hj b hb

theorem tp12e_latticeSpinRow_zero (b : ℝ) (hb : 0 < b) :
    tp12e_latticeSpinRow b 0 =
      ∫ u in Ioi (0 : ℝ), tp12e_scalarOrdinary u * Real.exp (-b*u^2) := by
  simpa [tp12e_latticeSpinRow, tp12e_latticeThermal] using tp12e_scalar_axis_thermal_sum b hb

theorem tp12e_filler_spin_assembly (y : ℝ) (hy : 0 < y) (j : ℤ) :
    Real.sqrt y * (∫ u in Ioi (0 : ℝ), tp12e_filler j u *
      Real.exp (-(2*Real.pi*y)*(|(j : ℝ)|+u^2))) =
      (if j = 0 then 1 else 0) + Real.sqrt y * tp12e_latticeSpinRow (2*Real.pi*y) j := by
  by_cases hj : j = 0
  · subst j
    simpa [tp12e_latticeSpinRow, tp12e_latticeThermal] using tp12e_scalar_filler_thermal_identity y hy
  · rw [if_neg hj, zero_add, tp12e_latticeSpinRow_nonzero _ (by positivity) j hj]

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

def tp12e_spinPhase (e : Bool) (x : ℝ) (j : ℤ) : ℝ :=
  if e then Real.sin (2 * Real.pi * (j : ℝ) * x)
  else Real.cos (2 * Real.pi * (j : ℝ) * x)

theorem tp12e_spinPhase_bound (e : Bool) (x : ℝ) (j : ℤ) :
    |tp12e_spinPhase e x j| ≤ 1 := by
  cases e <;> simp [tp12e_spinPhase, Real.abs_sin_le_one, Real.abs_cos_le_one]

theorem tp12e_spinPhase_zero (e : Bool) (x : ℝ) :
    tp12e_spinPhase e x 0 = if e then 0 else 1 := by
  cases e <;> simp [tp12e_spinPhase]

theorem tp12e_latticeSpinRow_summable (y : ℝ) (hy : 0 < y) :
    Summable (tp12e_latticeSpinRow (2*Real.pi*y)) := by
  have hb : 0 < 2*Real.pi*y := by positivity
  have hs := (tp12e_filler_thermal_summable _ hb).mul_left (Real.sqrt y)
  have hd : Summable (fun j : ℤ => if j = 0 then (1 : ℝ) else 0) := by
    exact summable_of_ne_finset_zero (s := {0}) (by intro j hj; simp at hj; simp [hj])
  have he : (fun j : ℤ => Real.sqrt y * (∫ u in Ioi (0 : ℝ), tp12e_filler j u *
      Real.exp (-(2*Real.pi*y)*(|(j : ℝ)|+u^2))) -
        (if j = 0 then 1 else 0)) =
      fun j : ℤ => Real.sqrt y * tp12e_latticeSpinRow (2*Real.pi*y) j := by
    funext j
    rw [tp12e_filler_spin_assembly y hy j]
    ring
  have hh := hs.sub hd
  rw [he] at hh
  have h := hh.mul_left (Real.sqrt y)⁻¹
  have hfun : (fun j : ℤ => (Real.sqrt y)⁻¹ *
      (Real.sqrt y * tp12e_latticeSpinRow (2*Real.pi*y) j)) =
      tp12e_latticeSpinRow (2*Real.pi*y) := by
    funext j
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.2 hy)), one_mul]
  rwa [hfun] at h

theorem tp12e_filler_phase_row (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) (j : ℤ) :
    Real.sqrt t.val.2 * (∫ u in Ioi (0 : ℝ), tp12e_filler j u *
      tp12_partition_probe e t j u) =
      tp12e_spinPhase e t.val.1 j *
        ((if j = 0 then 1 else 0) + Real.sqrt t.val.2 *
          tp12e_latticeSpinRow (2*Real.pi*t.val.2) j) := by
  have he : (fun u : ℝ => tp12e_filler j u * tp12_partition_probe e t j u) =
      fun u : ℝ => tp12e_spinPhase e t.val.1 j *
        (tp12e_filler j u * Real.exp (-(2*Real.pi*t.val.2)*(|(j : ℝ)|+u^2))) := by
    funext u
    unfold tp12_partition_probe tp12e_spinPhase
    ring
  rw [he, integral_const_mul, ← mul_assoc, mul_comm (Real.sqrt t.val.2), mul_assoc,
    tp12e_filler_spin_assembly t.val.2 t.property j]

theorem tp12e_latticeThermal_nonneg (b : ℝ) (m n : ℤ) :
    0 ≤ tp12e_latticeThermal b m n := by
  apply integral_nonneg
  intro r
  exact mul_nonneg (tp12e_radiusWeight_pos r).le (Real.exp_pos _).le

theorem tp12e_latticeSpinRow_nonneg (b : ℝ) (j : ℤ) :
    0 ≤ tp12e_latticeSpinRow b j := by
  unfold tp12e_latticeSpinRow
  split
  · exact tsum_nonneg (fun n => mul_nonneg (by norm_num) (tp12e_latticeThermal_nonneg b _ _))
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun d _ => tp12e_latticeThermal_nonneg b _ _))

theorem tp12e_latticePhase_summable (e : Bool) (x y : ℝ) (hy : 0 < y) :
    Summable (fun j : ℤ => tp12e_spinPhase e x j * tp12e_latticeSpinRow (2*Real.pi*y) j) := by
  apply Summable.of_norm_bounded _ (tp12e_latticeSpinRow_summable y hy)
  intro j
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tp12e_latticeSpinRow_nonneg _ j)]
  simpa using mul_le_mul_of_nonneg_right (tp12e_spinPhase_bound e x j)
    (tp12e_latticeSpinRow_nonneg _ j)

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

def tp12e_fillerPartition (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) : ℝ :=
  Real.sqrt t.val.2 * ∑' j : ℤ, ∫ u in Ioi (0 : ℝ),
    tp12e_filler j u * tp12_partition_probe e t j u

theorem tp12e_filler_phase_assembly (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) :
    tp12e_fillerPartition e t =
      (if e then 0 else 1) + Real.sqrt t.val.2 *
        ∑' j : ℤ, tp12e_spinPhase e t.val.1 j *
          tp12e_latticeSpinRow (2*Real.pi*t.val.2) j := by
  let D : ℤ → ℝ := fun j => if j = 0 then tp12e_spinPhase e t.val.1 0 else 0
  let L : ℤ → ℝ := fun j => tp12e_spinPhase e t.val.1 j *
    tp12e_latticeSpinRow (2*Real.pi*t.val.2) j
  have hd : Summable D := by
    exact summable_of_ne_finset_zero (s := {0}) (by intro j hj; simp at hj; simp [D, hj])
  have hl : Summable L := tp12e_latticePhase_summable e t.val.1 t.val.2 t.property
  have hD : (∑' j : ℤ, D j) = if e then 0 else 1 := by
    rw [tsum_eq_single 0]
    · simpa [D] using tp12e_spinPhase_zero e t.val.1
    · intro j hj
      simp [D, hj]
  have he : (fun j : ℤ => Real.sqrt t.val.2 *
      (∫ u in Ioi (0 : ℝ), tp12e_filler j u * tp12_partition_probe e t j u)) =
      fun j => D j + Real.sqrt t.val.2 * L j := by
    funext j
    rw [tp12e_filler_phase_row]
    by_cases hj : j = 0
    · subst j
      simp [D, L]
      <;> ring
    · simp [D, L, hj]
      <;> ring
  unfold tp12e_fillerPartition
  rw [← tsum_mul_left, he, hd.tsum_add (hl.mul_left _), tsum_mul_left, hD]

theorem tp12e_filler_phase_summable (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) :
    Summable (fun j : ℤ => ∫ u in Ioi (0 : ℝ),
      tp12e_filler j u * tp12_partition_probe e t j u) := by
  let D : ℤ → ℝ := fun j => if j = 0 then tp12e_spinPhase e t.val.1 0 else 0
  let L : ℤ → ℝ := fun j => tp12e_spinPhase e t.val.1 j *
    tp12e_latticeSpinRow (2*Real.pi*t.val.2) j
  have hd : Summable D := by
    exact summable_of_ne_finset_zero (s := {0}) (by intro j hj; simp at hj; simp [D, hj])
  have hl : Summable L := tp12e_latticePhase_summable e t.val.1 t.val.2 t.property
  have he : (fun j : ℤ => Real.sqrt t.val.2 *
      (∫ u in Ioi (0 : ℝ), tp12e_filler j u * tp12_partition_probe e t j u)) =
      fun j => D j + Real.sqrt t.val.2 * L j := by
    funext j
    rw [tp12e_filler_phase_row]
    by_cases hj : j = 0
    · subst j
      simp [D, L]
      <;> ring
    · simp [D, L, hj]
      <;> ring
  have hs := hd.add (hl.mul_left (Real.sqrt t.val.2))
  rw [← he] at hs
  have h := hs.mul_left (Real.sqrt t.val.2)⁻¹
  have hf : (fun j : ℤ => (Real.sqrt t.val.2)⁻¹ *
      (Real.sqrt t.val.2 * (∫ u in Ioi (0 : ℝ),
        tp12e_filler j u * tp12_partition_probe e t j u))) =
      fun j : ℤ => ∫ u in Ioi (0 : ℝ), tp12e_filler j u * tp12_partition_probe e t j u := by
    funext j
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.2 t.property)), one_mul]
  rwa [hf] at h

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

def tp12e_signedDivisorPair (j : ℤ)
    (a : {d : ℕ // d ∈ tp12e_radiusDivisors j} × Bool) : ℤ × ℤ :=
  if a.2 then (-(a.1.val : ℤ), -(j / (a.1.val : ℤ)))
  else ((a.1.val : ℤ), j / (a.1.val : ℤ))

theorem tp12e_signedDivisorPair_spin (j : ℤ)
    (a : {d : ℕ // d ∈ tp12e_radiusDivisors j} × Bool) :
    (tp12e_signedDivisorPair j a).1 * (tp12e_signedDivisorPair j a).2 = j := by
  obtain ⟨d, e⟩ := a
  have h := (tp12e_positive_divisor_lattice j d.val d.property).2
  cases e <;> simp [tp12e_signedDivisorPair, h]

theorem tp12e_signedDivisorPair_abs (j : ℤ)
    (a : {d : ℕ // d ∈ tp12e_radiusDivisors j} × Bool) :
    (tp12e_signedDivisorPair j a).1.natAbs = a.1.val := by
  obtain ⟨d, e⟩ := a
  cases e <;> simp [tp12e_signedDivisorPair]

theorem tp12e_signedDivisorPair_injective (j : ℤ) :
    Function.Injective (tp12e_signedDivisorPair j) := by
  rintro ⟨d,e⟩ ⟨c,g⟩ h
  have ha := congrArg (fun z : ℤ × ℤ => z.1.natAbs) h
  change (tp12e_signedDivisorPair j (d,e)).1.natAbs =
    (tp12e_signedDivisorPair j (c,g)).1.natAbs at ha
  rw [tp12e_signedDivisorPair_abs, tp12e_signedDivisorPair_abs] at ha
  have hc : d = c := Subtype.ext ha
  subst c
  have hp := (tp12e_positive_divisor_lattice j d.val d.property).1
  have hh := congrArg Prod.fst h
  cases e <;> cases g <;> simp_all [tp12e_signedDivisorPair] <;> omega

theorem tp12e_signedDivisorPair_exhaustive (j : ℤ) (hj : j ≠ 0)
    (z : ℤ × ℤ) (hz : z.1*z.2 = j) :
    ∃ a, tp12e_signedDivisorPair j a = z := by
  obtain ⟨m,n⟩ := z
  obtain ⟨d,hd,h⟩ := tp12e_lattice_signed_exhaustive j m n hj hz
  rcases h with ⟨hm,hn⟩ | ⟨hm,hn⟩
  · exact ⟨(⟨d,hd⟩,false), by simp [tp12e_signedDivisorPair, hm, hn]⟩
  · exact ⟨(⟨d,hd⟩,true), by simp [tp12e_signedDivisorPair, hm, hn]⟩

def tp12e_signedDivisorEquiv (j : ℤ) (hj : j ≠ 0) :
    ({d : ℕ // d ∈ tp12e_radiusDivisors j} × Bool) ≃
      {z : ℤ × ℤ // z.1*z.2 = j} :=
  Equiv.ofBijective (fun a => ⟨tp12e_signedDivisorPair j a,
    tp12e_signedDivisorPair_spin j a⟩) (by
      constructor
      · intro a b h
        exact tp12e_signedDivisorPair_injective j (congrArg Subtype.val h)
      · intro z
        obtain ⟨a,ha⟩ := tp12e_signedDivisorPair_exhaustive j hj z.val z.property
        exact ⟨a, Subtype.ext ha⟩)

theorem tp12e_signedDivisorPair_thermal (b : ℝ) (j : ℤ)
    (a : {d : ℕ // d ∈ tp12e_radiusDivisors j} × Bool) :
    tp12e_latticeThermal b (tp12e_signedDivisorPair j a).1
      (tp12e_signedDivisorPair j a).2 =
      tp12e_latticeThermal b (a.1.val : ℤ) (j / (a.1.val : ℤ)) := by
  obtain ⟨d,e⟩ := a
  cases e <;> simp [tp12e_signedDivisorPair, tp12e_latticeThermal_sign]

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

theorem tp12e_nonzero_fiber_thermal_sum (b : ℝ) (j : ℤ) (hj : j ≠ 0) :
    (∑' z : {z : ℤ × ℤ // z.1*z.2 = j},
      tp12e_latticeThermal b z.val.1 z.val.2) =
      tp12e_latticeSpinRow b j := by
  rw [← (tp12e_signedDivisorEquiv j hj).tsum_eq]
  have he : (fun a : {d : ℕ // d ∈ tp12e_radiusDivisors j} × Bool =>
      tp12e_latticeThermal b ((tp12e_signedDivisorEquiv j hj a).val.1)
        ((tp12e_signedDivisorEquiv j hj a).val.2)) =
      fun a => tp12e_latticeThermal b (a.1.val : ℤ) (j / (a.1.val : ℤ)) := by
    funext a
    exact tp12e_signedDivisorPair_thermal b j a
  rw [he, tsum_fintype]
  unfold tp12e_latticeSpinRow
  rw [if_neg hj, Fintype.sum_prod_type]
  simp [Finset.sum_subtype, Finset.mul_sum, two_mul]
  exact Finset.sum_attach (tp12e_radiusDivisors j)
    (fun d : ℕ => tp12e_latticeThermal b (d : ℤ) (j / (d : ℤ)) +
      tp12e_latticeThermal b (d : ℤ) (j / (d : ℤ)))

theorem tp12e_nonzero_fiber_phase_sum (b x : ℝ) (e : Bool) (j : ℤ) (hj : j ≠ 0) :
    (∑' z : {z : ℤ × ℤ // z.1*z.2 = j},
      tp12e_spinPhase e x j * tp12e_latticeThermal b z.val.1 z.val.2) =
      tp12e_spinPhase e x j * tp12e_latticeSpinRow b j := by
  rw [tsum_mul_left, tp12e_nonzero_fiber_thermal_sum b j hj]

theorem tp12e_nonzero_filler_fiber (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2})
    (j : ℤ) (hj : j ≠ 0) :
    Real.sqrt t.val.2 * (∫ u in Ioi (0 : ℝ), tp12e_filler j u *
      tp12_partition_probe e t j u) =
      Real.sqrt t.val.2 * (∑' z : {z : ℤ × ℤ // z.1*z.2 = j},
        tp12e_spinPhase e t.val.1 j *
          tp12e_latticeThermal (2*Real.pi*t.val.2) z.val.1 z.val.2) := by
  rw [tp12e_filler_phase_row, if_neg hj, zero_add,
    tp12e_nonzero_fiber_phase_sum _ _ _ j hj]
  ring

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

def tp12e_axisPair (a : ℕ × (Bool × Bool)) : ℤ × ℤ :=
  let k : ℤ := (a.1 : ℤ) + 1
  let v := if a.2.1 then -k else k
  if a.2.2 then (0,v) else (v,0)

theorem tp12e_axisPair_spec (a : ℕ × (Bool × Bool)) :
    (tp12e_axisPair a).1 * (tp12e_axisPair a).2 = 0 ∧
      tp12e_axisPair a ≠ (0,0) := by
  obtain ⟨k,s,d⟩ := a
  cases s <;> cases d <;> simp [tp12e_axisPair] <;> omega

theorem tp12e_axisPair_injective : Function.Injective tp12e_axisPair := by
  rintro ⟨k,s,d⟩ ⟨l,t,e⟩ h
  cases s <;> cases d <;> cases t <;> cases e <;>
    simp [tp12e_axisPair] at h ⊢ <;> omega

theorem tp12e_axisPair_surjective (z : ℤ × ℤ)
    (hz : z.1*z.2 = 0) (hn : z ≠ (0,0)) :
    ∃ a, tp12e_axisPair a = z := by
  obtain ⟨m,n⟩ := z
  rcases tp12e_scalar_axis_exhaustive m n hz with h | h | h
  · exact False.elim (hn (Prod.ext h.1 h.2))
  · obtain ⟨k,hk,hn⟩ := h
    rcases hk with hk | hk
    · exact ⟨(k,false,false), by simp [tp12e_axisPair,hk,hn]⟩
    · exact ⟨(k,true,false), by simp [tp12e_axisPair,hk,hn]⟩
  · obtain ⟨k,hm,hk⟩ := h
    rcases hk with hk | hk
    · exact ⟨(k,false,true), by simp [tp12e_axisPair,hm,hk]⟩
    · exact ⟨(k,true,true), by simp [tp12e_axisPair,hm,hk]⟩

def tp12e_axisEquiv : (ℕ × (Bool × Bool)) ≃
    {z : ℤ × ℤ // z.1*z.2 = 0 ∧ z ≠ (0,0)} :=
  Equiv.ofBijective (fun a => ⟨tp12e_axisPair a,tp12e_axisPair_spec a⟩) (by
    constructor
    · intro a b h
      exact tp12e_axisPair_injective (congrArg Subtype.val h)
    · intro z
      obtain ⟨a,ha⟩ := tp12e_axisPair_surjective z.val z.property.1 z.property.2
      exact ⟨a,Subtype.ext ha⟩)

theorem tp12e_axisPair_thermal (b : ℝ) (a : ℕ × (Bool × Bool)) :
    tp12e_latticeThermal b (tp12e_axisPair a).1 (tp12e_axisPair a).2 =
      tp12e_latticeThermal b ((a.1 : ℤ)+1) 0 := by
  obtain ⟨k,s,d⟩ := a
  have h := tp12e_latticeThermal_sign b ((k : ℤ)+1) 0
  simp only [neg_zero] at h
  have h' : tp12e_latticeThermal b (-1 + -(k : ℤ)) 0 =
      tp12e_latticeThermal b ((k : ℤ)+1) 0 := by
    rw [show (-1 + -(k : ℤ)) = -((k : ℤ)+1) by ring]
    exact h
  cases s <;> cases d <;> simp [tp12e_axisPair,tp12e_latticeThermal_axis_swap,h,h']

theorem tp12e_axis_finite_sum (b : ℝ) (k : ℕ) :
    (∑ a : Bool × Bool, tp12e_latticeThermal b (tp12e_axisPair (k,a)).1
      (tp12e_axisPair (k,a)).2) =
      4 * tp12e_latticeThermal b ((k : ℤ)+1) 0 := by
  simp [tp12e_axisPair_thermal]
  <;> norm_num

theorem tp12e_zeroVector_latticeThermal (b : ℝ) :
    tp12e_latticeThermal b 0 0 = 1 :=
  tp12e_zeroVector_thermal b

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

-- The discrete threshold atom is separate from the continuous constant invariant.
def tp12e_fullFiller (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) : ℝ :=
  tp12e_fillerPartition e t + (if e then 0 else Real.sqrt t.val.2)

theorem tp12e_fullFiller_assembly (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) :
    tp12e_fullFiller e t =
      (if e then 0 else 1) + Real.sqrt t.val.2 *
        ((if e then 0 else 1) + ∑' j : ℤ, tp12e_spinPhase e t.val.1 j *
          tp12e_latticeSpinRow (2*Real.pi*t.val.2) j) := by
  unfold tp12e_fullFiller
  rw [tp12e_filler_phase_assembly]
  cases e <;> simp <;> ring

theorem tp12e_spinPhase_translate (e : Bool) (x : ℝ) (j k : ℤ) :
    tp12e_spinPhase e (x + (k : ℝ)) j = tp12e_spinPhase e x j := by
  have h : 2 * Real.pi * (j : ℝ) * (x + (k : ℝ)) =
      2 * Real.pi * (j : ℝ) * x + (↑(j*k) : ℝ) * (2*Real.pi) := by
    push_cast
    ring
  unfold tp12e_spinPhase
  rw [h]
  cases e
  · simp only [Bool.false_eq_true, if_false]
    exact Real.cos_add_int_mul_two_pi _ _
  · simp only [if_true]
    exact Real.sin_add_int_mul_two_pi _ _

theorem tp12e_fullFiller_translate (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2})
    (k : ℤ) :
    tp12e_fullFiller e ⟨(t.val.1 + (k : ℝ),t.val.2),t.property⟩ =
      tp12e_fullFiller e t := by
  rw [tp12e_fullFiller_assembly,tp12e_fullFiller_assembly]
  simp only [tp12e_spinPhase_translate]

theorem tp12e_axis_thermal_sum (b : ℝ)
    (hs : Summable (fun n : ℕ => 4 * tp12e_latticeThermal b ((n : ℤ)+1) 0)) :
    (∑' z : {z : ℤ × ℤ // z.1*z.2 = 0 ∧ z ≠ (0,0)},
      tp12e_latticeThermal b z.val.1 z.val.2) = tp12e_latticeSpinRow b 0 := by
  rw [← tp12e_axisEquiv.tsum_eq]
  have he : (fun a : ℕ × (Bool × Bool) =>
      tp12e_latticeThermal b (tp12e_axisEquiv a).val.1
        (tp12e_axisEquiv a).val.2) =
      fun a => tp12e_latticeThermal b ((a.1 : ℤ)+1) 0 := by
    funext a
    exact tp12e_axisPair_thermal b a
  rw [he]
  have hbase : Summable (fun n : ℕ => tp12e_latticeThermal b ((n : ℤ)+1) 0) := by
    have h := hs.mul_left (1/4 : ℝ)
    convert h using 1
    ext n
    ring
  have hp : Summable (fun a : ℕ × (Bool × Bool) =>
      tp12e_latticeThermal b ((a.1 : ℤ)+1) 0) := by
    exact summable_prod_of_nonneg (fun a => tp12e_latticeThermal_nonneg b _ _) |>.2
      ⟨fun _ => summable_of_ne_finset_zero (s := Finset.univ) (by simp), by simpa [tsum_fintype] using hs⟩
  rw [hp.tsum_prod]
  simp [tp12e_latticeSpinRow,tsum_fintype]

end
end WP14.Terminal



/-! Certified standalone Schauder assembly (JS R08), carried forward. -/
/-!
Juliusz S. (I), independent Schauder Division B, R08.

Pinned EMB Mathlib: v4.19.0. The accepted R51 source is not modified.
R08 preserves the 14 certified R07b facts, incorporates the 27\ncertified Mini-Jules B R10 theorems, and proves the R51-shaped adapter.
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

/-- A convex combination of two admissible points stays admissible. -/
theorem convex_weighted_pair_mem (C : Set E) (hconvex : Convex ℝ C)
    (x y : C) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • (x : E) + b • (y : E) ∈ C :=
  hconvex x.property y.property ha hb hab

/-- Compactness of the range provides a norm bound on the image. -/
theorem compact_image_bounded (C : Set E) (T : C → C)
    (hk : IsCompact (Set.range (fun x : C => (T x).val))) :
    Bornology.IsBounded (Set.range (fun x : C => (T x).val)) :=
  hk.isBounded

/-- A closed admissible region contains a limit of a convergent sequence
    of its admissible points. -/
theorem closed_domain_seq_limit (C : Set E) (hclosed : IsClosed C)
    (u : ℕ → E) (x : E)
    (hu : Filter.Tendsto u Filter.atTop (nhds x))
    (hin : ∀ n, u n ∈ C) : x ∈ C :=
  hclosed.mem_of_tendsto hu (Filter.Eventually.of_forall hin)


/-- A convergent sequence of approximate fixed points with vanishing
    norm residual converges to an actual fixed point. This lemma does not
    assume or hide any fixed-point theorem. -/
theorem fixed_point_of_convergent_approximation
    (C : Set E) (T : C → C)
    (hcont : Continuous (fun x : C => (T x).val))
    (u : ℕ → C) (x : C)
    (hu : Filter.Tendsto u Filter.atTop (nhds x))
    (hr : Filter.Tendsto
      (fun n => ‖(u n : E) - (T (u n) : E)‖)
      Filter.atTop (nhds (0 : ℝ))) :
    T x = x := by
  have huval : Filter.Tendsto (fun n => (u n : E))
      Filter.atTop (nhds (x : E)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hu
  have hT : Filter.Tendsto (fun n => (T (u n) : E))
      Filter.atTop (nhds (T x : E)) :=
    hcont.continuousAt.tendsto.comp hu
  have hd : Filter.Tendsto
      (fun n => (u n : E) - (T (u n) : E))
      Filter.atTop (nhds ((x : E) - (T x : E))) :=
    huval.sub hT
  have hn : Filter.Tendsto
      (fun n => ‖(u n : E) - (T (u n) : E)‖)
      Filter.atTop (nhds (‖(x : E) - (T x : E)‖)) :=
    hd.norm
  have hz : ‖(x : E) - (T x : E)‖ = 0 :=
    tendsto_nhds_unique hn hr
  apply Subtype.ext
  exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm


/-- The key compact-image limiting step: convergence of the images together
    with vanishing residuals forces an exact fixed point in a closed domain.
    Compactness will supply the image-convergent subsequence in the eventual
    Schauder argument; this lemma does not assume compactness or a fixed point. -/
theorem fixed_point_of_image_convergence_and_residual
    (C : Set E) (hclosed : IsClosed C) (T : C → C)
    (hcont : Continuous (fun x : C => (T x).val))
    (u : ℕ → C) (x : E)
    (himage : Filter.Tendsto
      (fun n => (T (u n) : E)) Filter.atTop (nhds x))
    (hr : Filter.Tendsto
      (fun n => ‖(u n : E) - (T (u n) : E)‖)
      Filter.atTop (nhds (0 : ℝ))) :
    ∃ z : C, (z : E) = x ∧ T z = z := by
  have hzero : Filter.Tendsto
      (fun n => (u n : E) - (T (u n) : E))
      Filter.atTop (nhds (0 : E)) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hr
  have huval : Filter.Tendsto (fun n => (u n : E))
      Filter.atTop (nhds x) := by
    simpa only [sub_add_cancel, zero_add] using hzero.add himage
  have hx : x ∈ C :=
    closed_domain_seq_limit C hclosed (fun n => (u n : E)) x
      huval (fun n => (u n).property)
  let z : C := ⟨x, hx⟩
  have hu : Filter.Tendsto u Filter.atTop (nhds z) :=
    tendsto_subtype_rng.mpr huval
  exact ⟨z, rfl,
    fixed_point_of_convergent_approximation C T hcont u z hu hr⟩


/-- An exact fixed point of the approximated return map Q ∘ T is an
    approximate fixed point of T whenever Q uniformly approximates the
    identity on the image of T. -/
theorem residual_of_approximate_return_fixed_point
    (C : Set E) (T Q : C → C) (ε : ℝ)
    (happrox : ∀ y ∈ Set.range T,
      ‖(Q y : E) - (y : E)‖ < ε)
    (x : C) (hfixed : Q (T x) = x) :
    ‖(x : E) - (T x : E)‖ < ε := by
  have h := happrox (T x) ⟨x, rfl⟩
  simpa only [hfixed] using h

/-- The finite-approximation-to-approximate-fixed-point interface.
    Its hypotheses describe the two independently proved ingredients
    to be supplied by Mini-Jules A and B, not an assumed Schauder theorem. -/
theorem approximate_fixed_point_of_return_map
    (C : Set E) (T Q : C → C) (ε : ℝ)
    (happrox : ∀ y ∈ Set.range T,
      ‖(Q y : E) - (y : E)‖ < ε)
    (hreturn : ∃ x : C, Q (T x) = x) :
    ∃ x : C, ‖(x : E) - (T x : E)‖ < ε := by
  obtain ⟨x, hx⟩ := hreturn
  exact ⟨x, residual_of_approximate_return_fixed_point C T Q ε happrox x hx⟩


/-- An approximation need only be defined on the image of T, not on all
    of the (possibly noncompact) convex domain. This is the natural
    interface for compact-image finite partition constructions. -/
theorem residual_of_image_only_return_fixed_point
    (C : Set E) (T : C → C) (ε : ℝ)
    (Q : Set.range T → C)
    (happrox : ∀ y : Set.range T,
      ‖(Q y : E) - (y.val : E)‖ < ε)
    (x : C)
    (hfixed : Q ⟨T x, ⟨x, rfl⟩⟩ = x) :
    ‖(x : E) - (T x : E)‖ < ε := by
  have h := happrox ⟨T x, ⟨x, rfl⟩⟩
  simpa only [hfixed] using h

/-- The image-restricted return-map approximation scheme yields
    approximate fixed points at every positive accuracy. The hypothesis
    is the explicit finite-dimensional construction still to be proved,
    not a granted Schauder or Brouwer fixed-point theorem. -/
theorem approximate_fixed_points_of_image_return_scheme
    (C : Set E) (T : C → C)
    (hscheme : ∀ ε : ℝ, 0 < ε →
      ∃ Q : Set.range T → C,
        (∀ y : Set.range T, ‖(Q y : E) - (y.val : E)‖ < ε) ∧
        ∃ x : C, Q ⟨T x, ⟨x, rfl⟩⟩ = x) :
    ∀ ε : ℝ, 0 < ε →
      ∃ x : C, ‖(x : E) - (T x : E)‖ < ε := by
  intro ε hε
  obtain ⟨Q, happrox, x, hx⟩ := hscheme ε hε
  exact ⟨x, residual_of_image_only_return_fixed_point C T ε Q happrox x hx⟩


/-- Compactness of the full image supplies a convergent subsequence of
    images of any sequence of admissible points. -/
theorem compact_image_subsequence
    (C : Set E) (T : C → C)
    (hk : IsCompact (Set.range (fun x : C => (T x).val)))
    (u : ℕ → C) :
    ∃ x : E, x ∈ Set.range (fun z : C => (T z).val) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Filter.Tendsto (fun n => (T (u (φ n)) : E))
          Filter.atTop (nhds x) := by
  obtain ⟨x, hx, φ, hφ, hlim⟩ :=
    hk.tendsto_subseq (x := fun n => (T (u n) : E))
      (fun n => ⟨u n, rfl⟩)
  exact ⟨x, hx, φ, hφ, by simpa only [Function.comp_def] using hlim⟩

/-- The compact-image half of Schauder: a sequence of approximate
    fixed points with residual converging to zero has an exact fixed
    point. No finite-dimensional theorem is assumed. -/
theorem fixed_point_of_compact_image_and_residual_sequence
    (C : Set E) (hclosed : IsClosed C) (T : C → C)
    (hcont : Continuous (fun x : C => (T x).val))
    (hk : IsCompact (Set.range (fun x : C => (T x).val)))
    (u : ℕ → C)
    (hr : Filter.Tendsto
      (fun n => ‖(u n : E) - (T (u n) : E)‖)
      Filter.atTop (nhds (0 : ℝ))) :
    ∃ z : C, T z = z := by
  obtain ⟨x, _hx, φ, hφ, hlim⟩ :=
    compact_image_subsequence C T hk u
  have hres : Filter.Tendsto
      (fun n => ‖(u (φ n) : E) - (T (u (φ n)) : E)‖)
      Filter.atTop (nhds (0 : ℝ)) := by
    simpa only [Function.comp_def] using hr.comp hφ.tendsto_atTop
  obtain ⟨z, _hz, hfix⟩ :=
    fixed_point_of_image_convergence_and_residual
      C hclosed T hcont (fun n => u (φ n)) x hlim hres
  exact ⟨z, hfix⟩

end JuliuszS.Schauder

/-!
Mini-Jules B certified source carried verbatim (apart from its duplicate
import Mathlib), from MJB_APPROX_R10.lean at e3bf00994658d446bb03f7d10c0be3f0244db04d.
All 27 theorem names remain unchanged and are individually audited.
-/
/-!
Mini-Jules B, Division B2, R10: continuous finite weights.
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

end MiniJulesB


namespace JuliuszS.Schauder

/-- Exact abstract interface of the EMB R51 Schauder parameter, for
    any nonempty convex domain. Mini-Jules B supplies the construction,
    and the sole remaining fixed-point input is simplex Brouwer.
    When specialized to R51's `region μ`, its already-certified
    `region_nonempty` and `region_convex` discharge the two hypotheses. -/
theorem emb_r51_fixed_point_interface_of_successor_simplex_brouwer
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (hconvex : Convex ℝ C) (hne : C.Nonempty)
    (hB : ∀ n : ℕ,
      ∀ F : stdSimplex ℝ (Fin (n + 1)) → stdSimplex ℝ (Fin (n + 1)),
        Continuous F → ∃ a, F a = a) :
    ∀ T : C → C, Continuous (fun f => (T f).val) →
      IsCompact (Set.range (fun f : C => (T f).val)) →
      ∃ f, T f = f := by
  exact MiniJulesB.schauder_interface_of_successor_simplex_brouwer
    C hconvex hne hB

end JuliuszS.Schauder


/-!
R09: exact specialization to the actual R51 region and Hilbert-space
definitions, not a stand-in predicate. R51 is carried verbatim from
accepted commit 727700ffd0210165a38ba2c71b7b94eb490acccc. The ONLY added fixed-point hypothesis is
finite-dimensional Brouwer on successor-indexed standard simplices.
-/
namespace JuliuszS.Schauder

open MeasureTheory
open MacM.EMB.C02.Hilbert

theorem emb_r51_actual_region_schauder_of_successor_simplex_brouwer
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (hB : ∀ n : ℕ,
      ∀ F : stdSimplex ℝ (Fin (n + 1)) → stdSimplex ℝ (Fin (n + 1)),
        Continuous F → ∃ a, F a = a) :
    ∀ T : region μ → region μ,
      Continuous (fun f => (T f).val) →
      IsCompact (Set.range (fun f : region μ => (T f).val)) →
      ∃ f, T f = f := by
  exact MiniJulesB.schauder_interface_of_successor_simplex_brouwer
    (region μ) (region_convex μ) (region_nonempty μ) hB

end JuliuszS.Schauder


/-!
R10: physical thermal measure specialization and terminal R51 elimination
of the granted Schauder parameter, *conditional exclusively on simplex
Brouwer*, with every other original R51 hypothesis and conclusion intact.
-/
namespace JuliuszS.Schauder

open MeasureTheory
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.ST.M03

/-- Exactly the fixed-point hypothesis of accepted R51, for its thermal
weighted measure. No nonemptiness, convexity, closure, or measure
finiteness assumption is introduced here. -/
theorem emb_r51_thermal_weighted_schauder_of_successor_simplex_brouwer
    (P : NormalizedInputs ℤ)
    (hB : ∀ n : ℕ,
      ∀ F : stdSimplex ℝ (Fin (n + 1)) → stdSimplex ℝ (Fin (n + 1)),
        Continuous F → ∃ a, F a = a) :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    ∀ T : region μ → region μ,
      Continuous (fun f => (T f).val) →
      IsCompact (Set.range (fun f => (T f).val)) →
      ∃ f, T f = f := by
  exact emb_r51_actual_region_schauder_of_successor_simplex_brouwer
    (weighted P.W (fun j u => |(j : ℝ)| + u^2) 1) hB

end JuliuszS.Schauder

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

set_option maxHeartbeats 4000000 in
/-- The accepted physical Proposition 2.1 conclusion with its Schauder
hypothesis discharged by independently verified finite approximation
mathematics; the sole remaining fixed-point hypothesis is successor
simplex Brouwer, assigned to Mini-Jules A. -/
theorem proposition_2_1_signed_discrete_cellwise_normalized_of_simplex_brouwer
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hq : ∀ b : ℝ, 0 < b → ∀ j : ℤ, IntegrableOn
      (fun u => (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2))) (Ici 0) volume)
    (ht : ∀ b : ℝ, 0 < b → Summable (fun j : ℤ =>
      ∫ u in Ioi (0 : ℝ), (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2)) ∂volume))
    (S : TP11SignedDiscrete)
    (hB : ∀ n : ℕ,
      ∀ F : stdSimplex ℝ (Fin (n + 1)) → stdSimplex ℝ (Fin (n + 1)),
        Continuous F → ∃ a, F a = a)

    {G : Type*} (act : G → {t : ℝ × ℝ // 0 < t.2} → {t : ℝ × ℝ // 0 < t.2})
    (hbackground : ∀ e g t,
      Real.sqrt (act g t).val.2 * tsum (fun j => (tp11_fixed_signed_row S e (act g t) j) + (∫ u, P.p0 j u * tp12_partition_probe e (act g t) j u ∂μh)) =
      Real.sqrt t.val.2 * tsum (fun j => (tp11_fixed_signed_row S e t j) + (∫ u, P.p0 j u * tp12_partition_probe e t j u ∂μh)))
    (hrestore :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
      ∀ (f : region μ) e g t (z : ℤ × ℕ),
        let Q := fun t => tp10_balanced_contribution
          (fun z : ℤ × ℕ => tp12_partition_probe e t z.1 (barycenter (A.p f z.1) (A.local_rec f z.1) z.2))
          (fun z : ℤ × ℕ => ∫ u, tp12_partition_probe e t z.1 u ∂(quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure)
          (fun z : ℤ × (ℤ × ℕ) => ∫ u, P.W z.1 u * tp12_partition_probe e t z.1 u *
            term A (positiveWrapper K) f z.1 u z.2 ∂μh) z
        Real.sqrt (act g t).val.2 * Q (act g t) = Real.sqrt t.val.2 * Q t) :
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
      (∀ g t,
        let Z := fun t => Complex.mk
          (Real.sqrt t.val.2 * tsum (fun j => (tp11_fixed_signed_row S false t j) +
            tsum (fun n : ℕ => tp12_partition_probe false t j (barycenter (A.p f j) (A.local_rec f j) n))))
          (Real.sqrt t.val.2 * tsum (fun j => (tp11_fixed_signed_row S true t j) +
            tsum (fun n : ℕ => tp12_partition_probe true t j (barycenter (A.p f j) (A.local_rec f j) n))))
        Z (act g t) = Z t) := by
  exact proposition_2_1_signed_discrete_cellwise_normalized
    P K hw hs hb hq ht S
    (JuliuszS.Schauder.emb_r51_thermal_weighted_schauder_of_successor_simplex_brouwer P hB)
    act hbackground hrestore

end
end WP14.Terminal


/-! R12: the previously conditional fixed-point theorem becomes unconditional,
using Mini-Jules A's certified finite-simplex Brouwer, plus Mini-Jules B's
certified approximation-to-Schauder construction. -/
namespace JuliuszS.Schauder
open MeasureTheory
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.ST.M03

theorem simplex_brouwer_certified :
    ∀ n : ℕ,
      ∀ F : stdSimplex ℝ (Fin (n + 1)) → stdSimplex ℝ (Fin (n + 1)),
        Continuous F → ∃ a, F a = a := by
  intro n F hF
  let N : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  change ∃ a : stdSimplex ℝ (Fin N), F a = a
  exact MiniJulesA.Brouwer (n := N) (f := F) hF

/-- Unconditional general normed-space Schauder; no fixed-point premise. -/
theorem schauder_of_compact_image
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (hc : Convex ℝ C) (hne : C.Nonempty) :
    ∀ T : C → C, Continuous (fun x => (T x : E)) →
      IsCompact (Set.range (fun x : C => (T x : E))) →
      ∃ x : C, T x = x := by
  exact MiniJulesB.schauder_interface_of_successor_simplex_brouwer
    C hc hne simplex_brouwer_certified

/-- Exact thermal measure and region interface used by EMB R51, without
the previously granted Schauder parameter or any Brouwer assumption. -/
theorem emb_r51_thermal_weighted_schauder
    (P : NormalizedInputs ℤ) :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    ∀ T : region μ → region μ, Continuous (fun f => (T f).val) →
      IsCompact (Set.range (fun f => (T f).val)) →
      ∃ f, T f = f := by
  exact emb_r51_thermal_weighted_schauder_of_successor_simplex_brouwer
    P simplex_brouwer_certified

end JuliuszS.Schauder

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

set_option maxHeartbeats 4000000 in
/-- R51's physical Proposition 2.1 conclusion, with its granted Schauder
parameter eliminated entirely; this theorem has no fixed-point hypothesis. -/
theorem proposition_2_1_signed_discrete_cellwise_normalized_schauder_discharged
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hq : ∀ b : ℝ, 0 < b → ∀ j : ℤ, IntegrableOn
      (fun u => (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2))) (Ici 0) volume)
    (ht : ∀ b : ℝ, 0 < b → Summable (fun j : ℤ =>
      ∫ u in Ioi (0 : ℝ), (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2)) ∂volume))
    (S : TP11SignedDiscrete)

    {G : Type*} (act : G → {t : ℝ × ℝ // 0 < t.2} → {t : ℝ × ℝ // 0 < t.2})
    (hbackground : ∀ e g t,
      Real.sqrt (act g t).val.2 * tsum (fun j => (tp11_fixed_signed_row S e (act g t) j) + (∫ u, P.p0 j u * tp12_partition_probe e (act g t) j u ∂μh)) =
      Real.sqrt t.val.2 * tsum (fun j => (tp11_fixed_signed_row S e t j) + (∫ u, P.p0 j u * tp12_partition_probe e t j u ∂μh)))
    (hrestore :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
      ∀ (f : region μ) e g t (z : ℤ × ℕ),
        let Q := fun t => tp10_balanced_contribution
          (fun z : ℤ × ℕ => tp12_partition_probe e t z.1 (barycenter (A.p f z.1) (A.local_rec f z.1) z.2))
          (fun z : ℤ × ℕ => ∫ u, tp12_partition_probe e t z.1 u ∂(quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure)
          (fun z : ℤ × (ℤ × ℕ) => ∫ u, P.W z.1 u * tp12_partition_probe e t z.1 u *
            term A (positiveWrapper K) f z.1 u z.2 ∂μh) z
        Real.sqrt (act g t).val.2 * Q (act g t) = Real.sqrt t.val.2 * Q t) :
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
      (∀ g t,
        let Z := fun t => Complex.mk
          (Real.sqrt t.val.2 * tsum (fun j => (tp11_fixed_signed_row S false t j) +
            tsum (fun n : ℕ => tp12_partition_probe false t j (barycenter (A.p f j) (A.local_rec f j) n))))
          (Real.sqrt t.val.2 * tsum (fun j => (tp11_fixed_signed_row S true t j) +
            tsum (fun n : ℕ => tp12_partition_probe true t j (barycenter (A.p f j) (A.local_rec f j) n))))
        Z (act g t) = Z t) := by
  exact proposition_2_1_signed_discrete_cellwise_normalized_of_simplex_brouwer
    P K hw hs hb hq ht S
    JuliuszS.Schauder.simplex_brouwer_certified
    act hbackground hrestore

end
end WP14.Terminal


/-! R13: terminal R51 interfaces with granted Schauder parameter
eliminated. No changes to certified mathematical inputs. -/
namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03
theorem proposition_2_1_thermal_schauder_discharged
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hq : ∀ b : ℝ, 0 < b → ∀ j : ℤ, IntegrableOn
      (fun u => (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2))) (Ici 0) volume)
    (ht : ∀ b : ℝ, 0 < b → Summable (fun j : ℤ =>
      ∫ u in Ioi (0 : ℝ), (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2)) ∂volume))
 :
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
        atomWeight A f (fun j => (j : ℝ)) b z.1 z.2)) := by
  exact proposition_2_1_thermal P K hw hs hb hq ht
    (JuliuszS.Schauder.emb_r51_thermal_weighted_schauder P)

theorem proposition_2_1_signed_discrete_normalized_schauder_discharged
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hq : ∀ b : ℝ, 0 < b → ∀ j : ℤ, IntegrableOn
      (fun u => (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2))) (Ici 0) volume)
    (ht : ∀ b : ℝ, 0 < b → Summable (fun j : ℤ =>
      ∫ u in Ioi (0 : ℝ), (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2)) ∂volume))
    (S : TP11SignedDiscrete)


    {G : Type*} (act : G → {t : ℝ × ℝ // 0 < t.2} → {t : ℝ × ℝ // 0 < t.2})
    (hbackground : ∀ e g t,
      Real.sqrt (act g t).val.2 * tsum (fun j => (tp11_fixed_signed_row S e (act g t) j) + (∫ u, P.p0 j u * tp12_partition_probe e (act g t) j u ∂μh)) =
      Real.sqrt t.val.2 * tsum (fun j => (tp11_fixed_signed_row S e t j) + (∫ u, P.p0 j u * tp12_partition_probe e t j u ∂μh)))
    (hrestore :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
      ∀ (f : region μ) e g t,
        let Q := fun t => tsum (tp10_balanced_contribution
          (fun z : ℤ × ℕ => tp12_partition_probe e t z.1 (barycenter (A.p f z.1) (A.local_rec f z.1) z.2))
          (fun z : ℤ × ℕ => ∫ u, tp12_partition_probe e t z.1 u ∂(quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure)
          (fun z : ℤ × (ℤ × ℕ) => ∫ u, P.W z.1 u * tp12_partition_probe e t z.1 u *
            term A (positiveWrapper K) f z.1 u z.2 ∂μh))
        Real.sqrt (act g t).val.2 * Q (act g t) = Real.sqrt t.val.2 * Q t) :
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
      (∀ g t,
        let Z := fun t => Complex.mk
          (Real.sqrt t.val.2 * tsum (fun j => (tp11_fixed_signed_row S false t j) +
            tsum (fun n : ℕ => tp12_partition_probe false t j (barycenter (A.p f j) (A.local_rec f j) n))))
          (Real.sqrt t.val.2 * tsum (fun j => (tp11_fixed_signed_row S true t j) +
            tsum (fun n : ℕ => tp12_partition_probe true t j (barycenter (A.p f j) (A.local_rec f j) n))))
        Z (act g t) = Z t) := by
  exact proposition_2_1_signed_discrete_normalized P K hw hs hb hq ht S
    (JuliuszS.Schauder.emb_r51_thermal_weighted_schauder P)
    act hbackground hrestore

theorem proposition_2_1_physical_normalized_schauder_discharged
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hq : ∀ b : ℝ, 0 < b → ∀ j : ℤ, IntegrableOn
      (fun u => (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2))) (Ici 0) volume)
    (ht : ∀ b : ℝ, 0 < b → Summable (fun j : ℤ =>
      ∫ u in Ioi (0 : ℝ), (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2)) ∂volume))
    (seed : ℤ → Measure ℝ)


    {G : Type*} (act : G → {t : ℝ × ℝ // 0 < t.2} → {t : ℝ × ℝ // 0 < t.2})
    (hseed : ∀ e t, Summable (fun j => ∫ u, tp12_partition_probe e t j u ∂seed j))
    (hbackground : ∀ e g t,
      Real.sqrt (act g t).val.2 * tsum (fun j => (∫ u, tp12_partition_probe e (act g t) j u ∂seed j) + (∫ u, P.p0 j u * tp12_partition_probe e (act g t) j u ∂μh)) =
      Real.sqrt t.val.2 * tsum (fun j => (∫ u, tp12_partition_probe e t j u ∂seed j) + (∫ u, P.p0 j u * tp12_partition_probe e t j u ∂μh)))
    (hrestore :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
      ∀ (f : region μ) e g t,
        let Q := fun t => tsum (tp10_balanced_contribution
          (fun z : ℤ × ℕ => tp12_partition_probe e t z.1 (barycenter (A.p f z.1) (A.local_rec f z.1) z.2))
          (fun z : ℤ × ℕ => ∫ u, tp12_partition_probe e t z.1 u ∂(quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure)
          (fun z : ℤ × (ℤ × ℕ) => ∫ u, P.W z.1 u * tp12_partition_probe e t z.1 u *
            term A (positiveWrapper K) f z.1 u z.2 ∂μh))
        Real.sqrt (act g t).val.2 * Q (act g t) = Real.sqrt t.val.2 * Q t) :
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
      (∀ g t,
        let Z := fun t => Complex.mk
          (Real.sqrt t.val.2 * tsum (fun j => (∫ u, tp12_partition_probe false t j u ∂seed j) +
            tsum (fun n : ℕ => tp12_partition_probe false t j (barycenter (A.p f j) (A.local_rec f j) n))))
          (Real.sqrt t.val.2 * tsum (fun j => (∫ u, tp12_partition_probe true t j u ∂seed j) +
            tsum (fun n : ℕ => tp12_partition_probe true t j (barycenter (A.p f j) (A.local_rec f j) n))))
        Z (act g t) = Z t) := by
  exact proposition_2_1_physical_normalized P K hw hs hb hq ht seed
    (JuliuszS.Schauder.emb_r51_thermal_weighted_schauder P)
    act hseed hbackground hrestore

end
end WP14.Terminal


/-! R14 — FINAL INDEPENDENT SCHAUDER CERTIFICATION CHECKPOINT.

Theorems below are deliberately thin, certified integration interfaces.
They do not replace, weaken, or modify the accepted R51 proposition,
the certified Mini-Jules A Brouwer theorem, or Mini-Jules B's Schauder
construction. All historical cumulative obligations remain audited.

The final EMB statement has precisely the remaining physical and modular
hypotheses of accepted R51; neither a Schauder grant nor finite-simplex
Brouwer is among them.
-/

namespace JuliuszS.Schauder

/-- Final unconditional normed-space Schauder interface, for direct reuse.
    No axiom or external fixed-point theorem is assumed. -/
theorem schauder_final
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (hconvex : Convex ℝ C) (hne : C.Nonempty)
    (T : C → C)
    (hcontinuous : Continuous (fun x => (T x : E)))
    (hcompact : IsCompact (Set.range (fun x : C => (T x : E)))) :
    ∃ x : C, T x = x :=
  schauder_of_compact_image C hconvex hne T hcontinuous hcompact

end JuliuszS.Schauder

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

/-- Final EMB-facing interface: the accepted complete Proposition 2.1
conclusion without a granted Schauder hypothesis. -/
theorem proposition_2_1_final_without_granted_schauder
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hq : ∀ b : ℝ, 0 < b → ∀ j : ℤ, IntegrableOn
      (fun u => (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2))) (Ici 0) volume)
    (ht : ∀ b : ℝ, 0 < b → Summable (fun j : ℤ =>
      ∫ u in Ioi (0 : ℝ), (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2)) ∂volume))
    (S : TP11SignedDiscrete)

    {G : Type*} (act : G → {t : ℝ × ℝ // 0 < t.2} → {t : ℝ × ℝ // 0 < t.2})
    (hbackground : ∀ e g t,
      Real.sqrt (act g t).val.2 * tsum (fun j => (tp11_fixed_signed_row S e (act g t) j) + (∫ u, P.p0 j u * tp12_partition_probe e (act g t) j u ∂μh)) =
      Real.sqrt t.val.2 * tsum (fun j => (tp11_fixed_signed_row S e t j) + (∫ u, P.p0 j u * tp12_partition_probe e t j u ∂μh)))
    (hrestore :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
      ∀ (f : region μ) e g t (z : ℤ × ℕ),
        let Q := fun t => tp10_balanced_contribution
          (fun z : ℤ × ℕ => tp12_partition_probe e t z.1 (barycenter (A.p f z.1) (A.local_rec f z.1) z.2))
          (fun z : ℤ × ℕ => ∫ u, tp12_partition_probe e t z.1 u ∂(quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure)
          (fun z : ℤ × (ℤ × ℕ) => ∫ u, P.W z.1 u * tp12_partition_probe e t z.1 u *
            term A (positiveWrapper K) f z.1 u z.2 ∂μh) z
        Real.sqrt (act g t).val.2 * Q (act g t) = Real.sqrt t.val.2 * Q t) :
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
      (∀ g t,
        let Z := fun t => Complex.mk
          (Real.sqrt t.val.2 * tsum (fun j => (tp11_fixed_signed_row S false t j) +
            tsum (fun n : ℕ => tp12_partition_probe false t j (barycenter (A.p f j) (A.local_rec f j) n))))
          (Real.sqrt t.val.2 * tsum (fun j => (tp11_fixed_signed_row S true t j) +
            tsum (fun n : ℕ => tp12_partition_probe true t j (barycenter (A.p f j) (A.local_rec f j) n))))
        Z (act g t) = Z t) := by
  exact proposition_2_1_signed_discrete_cellwise_normalized_schauder_discharged
    P K hw hs hb hq ht S act hbackground hrestore

end
end WP14.Terminal


/-! Juliusz R15 — final supplementary R51 compatibility checkpoints.
The independently certified R14 unconditional Schauder and accepted R51
mathematics are preserved verbatim. The three remaining historical
physical interfaces below have the original conclusion and hypotheses,
with only their Schauder grant discharged. -/
namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

theorem proposition_2_1_signed_schauder_discharged
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hq : ∀ b : ℝ, 0 < b → ∀ j : ℤ, IntegrableOn
      (fun u => (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2))) (Ici 0) volume)
    (ht : ∀ b : ℝ, 0 < b → Summable (fun j : ℤ =>
      ∫ u in Ioi (0 : ℝ), (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2)) ∂volume))
    (seed : ℤ → Measure ℝ)
 :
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
      (∀ (b : ℝ), 0 < b → ∀ (k : ℤ → ℝ → ℝ),
        (∀ j, Measurable (k j)) →
        (∀ j u, 0 ≤ u → |k j u| ≤ Real.exp (-b*(|(j : ℝ)|+u^2))) →
        Summable (fun j => ∫ u, k j u ∂seed j) →
        let F : ℤ → ℝ := fun j => ∫ u, k j u ∂seed j
        let B : ℤ → ℝ := fun j => ∫ u, P.p0 j u * k j u ∂μh
        let a : ℤ × ℕ → ℝ := fun z => k z.1 (barycenter (A.p f z.1) (A.local_rec f z.1) z.2)
        let d : ℤ × ℕ → ℝ := fun z => ∫ u, k z.1 u ∂(quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure
        let C : ℤ × (ℤ × ℕ) → ℝ := fun z => ∫ u, P.W z.1 u * k z.1 u *
          term A (positiveWrapper K) f z.1 u z.2 ∂μh
        (tsum (fun j => F j + tsum (fun n : ℕ => a (j,n)))) =
          tsum (fun j => F j + B j) + tsum (tp10_balanced_contribution a d C)) := by
  exact proposition_2_1_signed P K hw hs hb hq ht seed
    (JuliuszS.Schauder.emb_r51_thermal_weighted_schauder P)

theorem proposition_2_1_physical_partition_schauder_discharged
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hq : ∀ b : ℝ, 0 < b → ∀ j : ℤ, IntegrableOn
      (fun u => (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2))) (Ici 0) volume)
    (ht : ∀ b : ℝ, 0 < b → Summable (fun j : ℤ =>
      ∫ u in Ioi (0 : ℝ), (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2)) ∂volume))
    (seed : ℤ → Measure ℝ)


    {G : Type*} (act : G → {t : ℝ × ℝ // 0 < t.2} → {t : ℝ × ℝ // 0 < t.2})
    (hseed : ∀ e t, Summable (fun j => ∫ u, tp12_partition_probe e t j u ∂seed j))
    (hbackground : ∀ e g t,
      tsum (fun j => (∫ u, tp12_partition_probe e (act g t) j u ∂seed j) + (∫ u, P.p0 j u * tp12_partition_probe e (act g t) j u ∂μh)) =
      tsum (fun j => (∫ u, tp12_partition_probe e t j u ∂seed j) + (∫ u, P.p0 j u * tp12_partition_probe e t j u ∂μh)))
    (hrestore :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
      ∀ (f : region μ) e g t,
        let Q := fun t => tsum (tp10_balanced_contribution
          (fun z : ℤ × ℕ => tp12_partition_probe e t z.1 (barycenter (A.p f z.1) (A.local_rec f z.1) z.2))
          (fun z : ℤ × ℕ => ∫ u, tp12_partition_probe e t z.1 u ∂(quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure)
          (fun z : ℤ × (ℤ × ℕ) => ∫ u, P.W z.1 u * tp12_partition_probe e t z.1 u *
            term A (positiveWrapper K) f z.1 u z.2 ∂μh))
        Q (act g t) = Q t) :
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
      (∀ g t,
        let Z := fun t => Complex.mk
          (tsum (fun j => (∫ u, tp12_partition_probe false t j u ∂seed j) +
            tsum (fun n : ℕ => tp12_partition_probe false t j (barycenter (A.p f j) (A.local_rec f j) n))))
          (tsum (fun j => (∫ u, tp12_partition_probe true t j u ∂seed j) +
            tsum (fun n : ℕ => tp12_partition_probe true t j (barycenter (A.p f j) (A.local_rec f j) n))))
        Z (act g t) = Z t) := by
  exact proposition_2_1_physical_partition P K hw hs hb hq ht seed
    (JuliuszS.Schauder.emb_r51_thermal_weighted_schauder P)
    act hseed hbackground hrestore

theorem proposition_2_1_cellwise_restoration_schauder_discharged
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hq : ∀ b : ℝ, 0 < b → ∀ j : ℤ, IntegrableOn
      (fun u => (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2))) (Ici 0) volume)
    (ht : ∀ b : ℝ, 0 < b → Summable (fun j : ℤ =>
      ∫ u in Ioi (0 : ℝ), (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2)) ∂volume))
    (seed : ℤ → Measure ℝ)


    {G : Type*} (act : G → {t : ℝ × ℝ // 0 < t.2} → {t : ℝ × ℝ // 0 < t.2})
    (hseed : ∀ e t, Summable (fun j => ∫ u, tp12_partition_probe e t j u ∂seed j))
    (hbackground : ∀ e g t,
      tsum (fun j => (∫ u, tp12_partition_probe e (act g t) j u ∂seed j) + (∫ u, P.p0 j u * tp12_partition_probe e (act g t) j u ∂μh)) =
      tsum (fun j => (∫ u, tp12_partition_probe e t j u ∂seed j) + (∫ u, P.p0 j u * tp12_partition_probe e t j u ∂μh)))
    (hrestore :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
      ∀ (f : region μ) e g t (z : ℤ × ℕ),
        let Q := fun t => tp10_balanced_contribution
          (fun z : ℤ × ℕ => tp12_partition_probe e t z.1 (barycenter (A.p f z.1) (A.local_rec f z.1) z.2))
          (fun z : ℤ × ℕ => ∫ u, tp12_partition_probe e t z.1 u ∂(quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure)
          (fun z : ℤ × (ℤ × ℕ) => ∫ u, P.W z.1 u * tp12_partition_probe e t z.1 u *
            term A (positiveWrapper K) f z.1 u z.2 ∂μh) z
        Q (act g t) = Q t) :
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
      (∀ g t,
        let Z := fun t => Complex.mk
          (tsum (fun j => (∫ u, tp12_partition_probe false t j u ∂seed j) +
            tsum (fun n : ℕ => tp12_partition_probe false t j (barycenter (A.p f j) (A.local_rec f j) n))))
          (tsum (fun j => (∫ u, tp12_partition_probe true t j u ∂seed j) +
            tsum (fun n : ℕ => tp12_partition_probe true t j (barycenter (A.p f j) (A.local_rec f j) n))))
        Z (act g t) = Z t) := by
  exact proposition_2_1_cellwise_restoration P K hw hs hb hq ht seed
    (JuliuszS.Schauder.emb_r51_thermal_weighted_schauder P)
    act hseed hbackground hrestore

end
end WP14.Terminal


/-! Juliusz R16 — closure of all historical R51 Schauder-grant interfaces.
Every pre-existing historical theorem and 76 certified audit targets are
preserved. New theorems replicate the original physical hypotheses and
conclusions, omitting only the previously granted fixed-point parameter.
The original R51 propositions remain immutable for compatibility. -/
namespace WP14.Terminal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open Wariorge.Quantile Wariorge.QuantilePopulation Wariorge.CellResponse Wariorge.InfiniteCellAssembly
open Wariorge.WeakStarFixedPoint Wariorge.UniformGlobalResponse
open MacM.EMB.C02 MacM.EMB.C02.Hilbert MacM.EMB.C03 MacM.EMB.C04
open MacM.ST.M03

theorem proposition_2_1_fixedpoint_schauder_discharged
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
 :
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
        (z.1 : ℝ) z.2 ≤ R}.Finite) := by
  exact proposition_2_1_fixedpoint P K hw hs hb
    (JuliuszS.Schauder.emb_r51_thermal_weighted_schauder P)

theorem proposition_2_1_modular_components_schauder_discharged
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hq : ∀ b : ℝ, 0 < b → ∀ j : ℤ, IntegrableOn
      (fun u => (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2))) (Ici 0) volume)
    (ht : ∀ b : ℝ, 0 < b → Summable (fun j : ℤ =>
      ∫ u in Ioi (0 : ℝ), (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2)) ∂volume))
    (seed : ℤ → Measure ℝ)


    {U G : Type*} (act : G → U → U)
    (b : U → ℝ) (k : Bool → U → ℤ → ℝ → ℝ)
    (hbp : ∀ t, 0 < b t)
    (hk : ∀ e t j, Measurable (k e t j))
    (hd : ∀ e t j u, 0 ≤ u → |k e t j u| ≤ Real.exp (-b t*(|(j : ℝ)|+u^2)))
    (hseed : ∀ e t, Summable (fun j => ∫ u, k e t j u ∂seed j))
    (hbackground : ∀ e g t,
      tsum (fun j => (∫ u, k e (act g t) j u ∂seed j) + (∫ u, P.p0 j u * k e (act g t) j u ∂μh)) =
      tsum (fun j => (∫ u, k e t j u ∂seed j) + (∫ u, P.p0 j u * k e t j u ∂μh)))
    (hrestore :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
      ∀ (f : region μ) e g t,
        let Q := fun t => tsum (tp10_balanced_contribution
          (fun z : ℤ × ℕ => k e t z.1 (barycenter (A.p f z.1) (A.local_rec f z.1) z.2))
          (fun z : ℤ × ℕ => ∫ u, k e t z.1 u ∂(quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure)
          (fun z : ℤ × (ℤ × ℕ) => ∫ u, P.W z.1 u * k e t z.1 u *
            term A (positiveWrapper K) f z.1 u z.2 ∂μh))
        Q (act g t) = Q t) :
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
      (∀ e g t,
        tsum (fun j => (∫ u, k e (act g t) j u ∂seed j) +
          tsum (fun n : ℕ => k e (act g t) j (barycenter (A.p f j) (A.local_rec f j) n))) =
        tsum (fun j => (∫ u, k e t j u ∂seed j) +
          tsum (fun n : ℕ => k e t j (barycenter (A.p f j) (A.local_rec f j) n)))) := by
  exact proposition_2_1_modular_components P K hw hs hb hq ht seed
    (JuliuszS.Schauder.emb_r51_thermal_weighted_schauder P)
    act b k hbp hk hd hseed hbackground hrestore

theorem proposition_2_1_complex_components_schauder_discharged
    (P : NormalizedInputs ℤ) (K : Kernels ℤ)
    (hw : Measurable (weight P.W (fun j u => |(j : ℝ)| + u^2) 1))
    (hs : (∑' j, ∫⁻ u, weight P.W (fun k v => |(k : ℝ)| + v^2) 1 (j,u) ∂μh) < ⊤)
    (hb : (K.C/8)*(∑' j, ∫ u in Ioi (0 : ℝ), (P.p0 j u-P.W j u)⁻¹ ∂volume) ≤ 1)
    (hq : ∀ b : ℝ, 0 < b → ∀ j : ℤ, IntegrableOn
      (fun u => (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2))) (Ici 0) volume)
    (ht : ∀ b : ℝ, 0 < b → Summable (fun j : ℤ =>
      ∫ u in Ioi (0 : ℝ), (P.p0 j u + P.W j u) * Real.exp (-b*(|(j : ℝ)|+u^2)) ∂volume))
    (seed : ℤ → Measure ℝ)


    {U G : Type*} (act : G → U → U)
    (b : U → ℝ) (k : Bool → U → ℤ → ℝ → ℝ)
    (hbp : ∀ t, 0 < b t)
    (hk : ∀ e t j, Measurable (k e t j))
    (hd : ∀ e t j u, 0 ≤ u → |k e t j u| ≤ Real.exp (-b t*(|(j : ℝ)|+u^2)))
    (hseed : ∀ e t, Summable (fun j => ∫ u, k e t j u ∂seed j))
    (hbackground : ∀ e g t,
      tsum (fun j => (∫ u, k e (act g t) j u ∂seed j) + (∫ u, P.p0 j u * k e (act g t) j u ∂μh)) =
      tsum (fun j => (∫ u, k e t j u ∂seed j) + (∫ u, P.p0 j u * k e t j u ∂μh)))
    (hrestore :
    let μ := weighted P.W (fun j u => |(j : ℝ)| + u^2) 1
    let ha := weighted_rows P.W (fun j u => |(j : ℝ)| + u^2) 1 hw
      tp07_rowAE_proved (fun j => (P.positive j).mono (fun _ h => h.1))
    let D := normalizedInputs μ ha P
    let A := band D
      ∀ (f : region μ) e g t,
        let Q := fun t => tsum (tp10_balanced_contribution
          (fun z : ℤ × ℕ => k e t z.1 (barycenter (A.p f z.1) (A.local_rec f z.1) z.2))
          (fun z : ℤ × ℕ => ∫ u, k e t z.1 u ∂(quantileCell (A.p f z.1) (A.local_rec f z.1) z.2).measure)
          (fun z : ℤ × (ℤ × ℕ) => ∫ u, P.W z.1 u * k e t z.1 u *
            term A (positiveWrapper K) f z.1 u z.2 ∂μh))
        Q (act g t) = Q t) :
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
      (∀ g t,
        let Z := fun t => Complex.mk
          (tsum (fun j => (∫ u, k false t j u ∂seed j) +
            tsum (fun n : ℕ => k false t j (barycenter (A.p f j) (A.local_rec f j) n))))
          (tsum (fun j => (∫ u, k true t j u ∂seed j) +
            tsum (fun n : ℕ => k true t j (barycenter (A.p f j) (A.local_rec f j) n))))
        Z (act g t) = Z t) := by
  exact proposition_2_1_complex_components P K hw hs hb hq ht seed
    (JuliuszS.Schauder.emb_r51_thermal_weighted_schauder P)
    act b k hbp hk hd hseed hbackground hrestore

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
theorem tp12e_partial_poisson (r x y : ℝ)
    (hy : 0 < y) (m : ℤ) :
    let a : ℂ := ↑(y * Real.exp (-2*r))
    let b : ℂ := Complex.I * ↑x * (m : ℂ)
    (∑' n : ℤ, Complex.exp (-↑Real.pi * a * (n : ℂ)^2 +
        2 * ↑Real.pi * b * (n : ℂ))) =
      1 / a ^ (1 / 2 : ℂ) *
        ∑' k : ℤ, Complex.exp (-↑Real.pi / a *
            ((k : ℂ) + Complex.I * b)^2) := by
  dsimp only
  apply Complex.tsum_exp_neg_quadratic
  rw [Complex.ofReal_re]
  exact mul_pos hy (Real.exp_pos _)
end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

theorem tp12e_axis_base_summable (b : ℝ) (hbpos : 0 < b) :
    Summable (fun n : ℕ => 4 * tp12e_latticeThermal b ((n : ℤ)+1) 0) := by
  have hi := tp12e_gaussian_first_moment_integrable b hbpos
  let C : ℕ → ℝ := fun n => 8 * ((Real.sqrt Real.pi)⁻¹ * Real.exp 1) *
    (1 / ((n : ℝ) + 1)^2)
  have hC (n : ℕ) : 0 ≤ C n := by dsimp [C]; positivity
  have hs : Summable C := by
    have h := (Real.summable_one_div_nat_add_rpow 1 2).2 (by norm_num)
    have h' : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)^2) := by
      simpa [Real.rpow_natCast] using h
    exact h'.mul_left _
  have hb (n : ℕ) : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      ‖tp12e_scalarThermalTerm b n u‖ ≤ C n * (u * Real.exp (-b*u^2)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (tp12e_scalarThermalTerm_nonneg b n u hu)]
    exact tp12e_scalarThermalTerm_bound b n u hu
  have hF (n : ℕ) : IntegrableOn (tp12e_scalarThermalTerm b n) (Ioi 0) :=
    (hi.const_mul (C n)).mono' (tp12e_scalarThermalTerm_measurable b n).aestronglyMeasurable (hb n)
  have hn : Summable (fun n => ∫ u in Ioi (0 : ℝ), ‖tp12e_scalarThermalTerm b n u‖) := by
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _)) _ (hs.mul_right (∫ u in Ioi (0 : ℝ), u * Real.exp (-b*u^2)))
    intro n
    rw [← integral_const_mul]
    exact integral_mono_ae (hF n).norm (hi.const_mul (C n)) (hb n)

  apply hn.congr
  intro n
  rw [tp12e_latticeThermal, tp12e_scalar_axis_thermal]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (tp12e_scalarThermalTerm_nonneg b n u hu)]

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

def tp12e_zeroFiberEquiv :
    Unit ⊕ (ℕ × (Bool × Bool)) ≃ {z : ℤ × ℤ // z.1*z.2 = 0} :=
  Equiv.ofBijective (fun a => match a with
    | Sum.inl _ => ⟨(0,0), by simp⟩
    | Sum.inr v => ⟨(tp12e_axisEquiv v).val, (tp12e_axisEquiv v).property.1⟩) (by
      constructor
      · intro a b h
        cases a with
        | inl a =>
          cases b with
          | inl b => cases a; cases b; rfl
          | inr b => exact False.elim ((tp12e_axisEquiv b).property.2 (congrArg Subtype.val h).symm)
        | inr a =>
          cases b with
          | inl b => exact False.elim ((tp12e_axisEquiv a).property.2 (congrArg Subtype.val h))
          | inr b =>
            congr 1
            have hv := congrArg (fun z : {z : ℤ × ℤ // z.1*z.2 = 0} => z.val) h
            exact tp12e_axisEquiv.injective (Subtype.ext hv)
      · intro z
        by_cases h : z.val = (0,0)
        · exact ⟨Sum.inl (), Subtype.ext h.symm⟩
        · let v : {z : ℤ × ℤ // z.1*z.2 = 0 ∧ z ≠ (0,0)} := ⟨z.val,z.property,h⟩
          refine ⟨Sum.inr (tp12e_axisEquiv.symm v), Subtype.ext ?_⟩
          change (tp12e_axisEquiv (tp12e_axisEquiv.symm v)).val = z.val
          rw [Equiv.apply_symm_apply])

theorem tp12e_axis_product_summable (b : ℝ) (hb : 0 < b) :
    Summable (fun a : ℕ × (Bool × Bool) =>
      tp12e_latticeThermal b ((a.1 : ℤ)+1) 0) := by
  exact summable_prod_of_nonneg (fun a => tp12e_latticeThermal_nonneg b _ _) |>.2
    ⟨fun _ => summable_of_ne_finset_zero (s := Finset.univ) (by simp),
      by simpa [tsum_fintype] using tp12e_axis_base_summable b hb⟩

theorem tp12e_zeroFiber_summable (b : ℝ) (hb : 0 < b) :
    Summable (fun z : {z : ℤ × ℤ // z.1*z.2 = 0} =>
      tp12e_latticeThermal b z.val.1 z.val.2) := by
  apply tp12e_zeroFiberEquiv.summable_iff.mp
  apply Summable.sum
  · exact summable_of_ne_finset_zero (s := Finset.univ) (by simp)
  · apply (tp12e_axis_product_summable b hb).congr
    intro a
    exact (tp12e_axisPair_thermal b a).symm

set_option maxHeartbeats 4000000 in
theorem tp12e_zeroFiber_thermal_sum (b : ℝ) (hb : 0 < b) :
    (∑' z : {z : ℤ × ℤ // z.1*z.2 = 0},
      tp12e_latticeThermal b z.val.1 z.val.2) =
      1 + tp12e_latticeSpinRow b 0 := by
  rw [← tp12e_zeroFiberEquiv.tsum_eq]
  have h := tp12e_zeroFiberEquiv.summable_iff.mpr (tp12e_zeroFiber_summable b hb)
  have hl : Summable (fun u : Unit => tp12e_latticeThermal b
      (tp12e_zeroFiberEquiv (Sum.inl u)).val.1
      (tp12e_zeroFiberEquiv (Sum.inl u)).val.2) :=
    summable_of_ne_finset_zero (s := Finset.univ) (by simp)
  have hr : Summable (fun a : ℕ × (Bool × Bool) => tp12e_latticeThermal b
      (tp12e_zeroFiberEquiv (Sum.inr a)).val.1
      (tp12e_zeroFiberEquiv (Sum.inr a)).val.2) := by
    apply (tp12e_axis_product_summable b hb).congr
    intro a
    exact (tp12e_axisPair_thermal b a).symm
  rw [Summable.tsum_sum hl hr]
  have h0 : (∑' u : Unit, tp12e_latticeThermal b
      (tp12e_zeroFiberEquiv (Sum.inl u)).val.1
      (tp12e_zeroFiberEquiv (Sum.inl u)).val.2) = 1 := by
    change (∑' _ : Unit, tp12e_latticeThermal b 0 0) = 1
    simp [tsum_fintype, tp12e_zeroVector_latticeThermal]
  have h1 : (∑' a : ℕ × (Bool × Bool), tp12e_latticeThermal b
      (tp12e_zeroFiberEquiv (Sum.inr a)).val.1
      (tp12e_zeroFiberEquiv (Sum.inr a)).val.2) = tp12e_latticeSpinRow b 0 := by
    rw [← tp12e_axis_thermal_sum b (tp12e_axis_base_summable b hb)]
    rw [← tp12e_axisEquiv.tsum_eq]
    rfl
  rw [h0, h1]

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

theorem tp12e_nonzero_fiber_summable (b : ℝ) (j : ℤ) (hj : j ≠ 0) :
    Summable (fun z : {z : ℤ × ℤ // z.1*z.2 = j} =>
      tp12e_latticeThermal b z.val.1 z.val.2) := by
  apply (tp12e_signedDivisorEquiv j hj).summable_iff.mp
  exact summable_of_ne_finset_zero (s := Finset.univ) (by simp)

theorem tp12e_nonzero_fiber_phase_summable (b x : ℝ) (e : Bool)
    (j : ℤ) (hj : j ≠ 0) :
    Summable (fun z : {z : ℤ × ℤ // z.1*z.2 = j} =>
      tp12e_spinPhase e x j * tp12e_latticeThermal b z.val.1 z.val.2) :=
  (tp12e_nonzero_fiber_summable b j hj).mul_left _

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section

def tp12e_spinFiberEquiv :
    (Σ j : ℤ, {z : ℤ × ℤ // z.1*z.2 = j}) ≃ ℤ × ℤ where
  toFun a := a.2.val
  invFun z := ⟨z.1*z.2, ⟨z,rfl⟩⟩
  left_inv := by
    rintro ⟨j,⟨z,h⟩⟩
    subst j
    rfl
  right_inv := by intro z; rfl

theorem tp12e_allFiber_thermal_sum (b : ℝ) (hb : 0 < b) (j : ℤ) :
    (∑' z : {z : ℤ × ℤ // z.1*z.2 = j},
      tp12e_latticeThermal b z.val.1 z.val.2) =
      tp12e_latticeSpinRow b j + (if j = 0 then 1 else 0) := by
  by_cases hj : j = 0
  · subst j
    rw [tp12e_zeroFiber_thermal_sum b hb]
    simp [add_comm]
  · rw [tp12e_nonzero_fiber_thermal_sum b j hj, if_neg hj, add_zero]

theorem tp12e_global_lattice_summable (y : ℝ) (hy : 0 < y) :
    Summable (fun z : ℤ × ℤ =>
      tp12e_latticeThermal (2*Real.pi*y) z.1 z.2) := by
  let b : ℝ := 2*Real.pi*y
  have hb : 0 < b := by dsimp [b]; positivity
  change Summable (fun z : ℤ × ℤ => tp12e_latticeThermal b z.1 z.2)
  apply tp12e_spinFiberEquiv.summable_iff.mp
  change Summable (fun a : Σ j : ℤ, {z : ℤ × ℤ // z.1*z.2 = j} =>
    tp12e_latticeThermal b a.2.val.1 a.2.val.2)
  apply (summable_sigma_of_nonneg (fun a => tp12e_latticeThermal_nonneg b _ _)).2
  constructor
  · intro j
    by_cases hj : j = 0
    · subst j
      exact tp12e_zeroFiber_summable b hb
    · exact tp12e_nonzero_fiber_summable b j hj
  · have hd : Summable (fun j : ℤ => if j = 0 then (1 : ℝ) else 0) := by
      apply summable_of_ne_finset_zero (s := {0})
      intro j hj
      have hn : j ≠ 0 := by simpa using hj
      simp [hn]
    have hs : Summable (tp12e_latticeSpinRow b) :=
      tp12e_latticeSpinRow_summable y hy
    apply (hs.add hd).congr
    intro j
    exact (tp12e_allFiber_thermal_sum b hb j).symm

theorem tp12e_global_lattice_summable_pos (b : ℝ) (hb : 0 < b) :
    Summable (fun z : ℤ × ℤ => tp12e_latticeThermal b z.1 z.2) := by
  have hp : 0 < 2 * Real.pi := by positivity
  have h := tp12e_global_lattice_summable (b / (2*Real.pi)) (div_pos hb hp)
  have he : 2*Real.pi*(b/(2*Real.pi)) = b := by
    field_simp
  rw [he] at h
  exact h

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

theorem tp12e_global_phase_abs_summable (e : Bool) (x b : ℝ) (hb : 0 < b) :
    Summable (fun z : ℤ × ℤ =>
      |tp12e_spinPhase e x (z.1*z.2) * tp12e_latticeThermal b z.1 z.2|) := by
  apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _ (tp12e_global_lattice_summable_pos b hb)
  intro z
  rw [abs_mul, abs_of_nonneg (tp12e_latticeThermal_nonneg b _ _)]
  exact (mul_le_mul_of_nonneg_right (tp12e_spinPhase_bound e x _) (tp12e_latticeThermal_nonneg b _ _)).trans_eq (one_mul _)

theorem tp12e_global_phase_summable (e : Bool) (x b : ℝ) (hb : 0 < b) :
    Summable (fun z : ℤ × ℤ =>
      tp12e_spinPhase e x (z.1*z.2) * tp12e_latticeThermal b z.1 z.2) := by
  apply Summable.of_norm
  simpa only [Real.norm_eq_abs] using tp12e_global_phase_abs_summable e x b hb

set_option maxHeartbeats 4000000 in
theorem tp12e_fullFiller_lattice (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) :
    tp12e_fullFiller e t = (if e then 0 else 1) + Real.sqrt t.val.2 *
      ∑' z : ℤ × ℤ, tp12e_spinPhase e t.val.1 (z.1*z.2) *
        tp12e_latticeThermal (2*Real.pi*t.val.2) z.1 z.2 := by
  let b := 2*Real.pi*t.val.2
  have hb : 0 < b := mul_pos (mul_pos (by norm_num) Real.pi_pos) t.property
  have hs := tp12e_spinFiberEquiv.summable_iff.mpr
    (tp12e_global_phase_summable e t.val.1 b hb)
  rw [tp12e_fullFiller_assembly, ← tp12e_spinFiberEquiv.tsum_eq]
  change _ = _ + Real.sqrt t.val.2 *
    ∑' a : Σ j : ℤ, {z : ℤ × ℤ // z.1*z.2 = j},
      tp12e_spinPhase e t.val.1 (a.2.val.1*a.2.val.2) *
        tp12e_latticeThermal b a.2.val.1 a.2.val.2
  change Summable (fun a : Σ j : ℤ, {z : ℤ × ℤ // z.1*z.2 = j} =>
    tp12e_spinPhase e t.val.1 (a.2.val.1*a.2.val.2) *
      tp12e_latticeThermal b a.2.val.1 a.2.val.2) at hs
  rw [hs.tsum_sigma]
  have hf (j : ℤ) : (∑' z : {z : ℤ × ℤ // z.1*z.2 = j},
      tp12e_spinPhase e t.val.1 (z.val.1*z.val.2) *
        tp12e_latticeThermal b z.val.1 z.val.2) =
      tp12e_spinPhase e t.val.1 j * tp12e_latticeSpinRow b j +
        (if j = 0 then (if e then 0 else 1) else 0) := by
    have hphase (z : {z : ℤ × ℤ // z.1*z.2 = j}) :
        tp12e_spinPhase e t.val.1 (z.val.1*z.val.2) = tp12e_spinPhase e t.val.1 j :=
      congrArg (tp12e_spinPhase e t.val.1) z.property
    simp only [hphase, tsum_mul_left, tp12e_allFiber_thermal_sum b hb, mul_add]
    by_cases hj : j = 0
    · subst j
      simp [tp12e_spinPhase_zero]
    · simp [hj]
  simp_rw [hf]
  have hd : Summable (fun j : ℤ => if j = 0 then (if e then (0 : ℝ) else 1) else 0) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro j hj
    have hn : j ≠ 0 := by simpa using hj
    simp [hn]
  have hm : Summable (fun j : ℤ => tp12e_spinPhase e t.val.1 j * tp12e_latticeSpinRow b j) :=
    tp12e_latticePhase_summable e t.val.1 t.val.2 t.property
  rw [hm.tsum_add hd]
  dsimp only [b]
  simp [tsum_ite_eq, add_comm]

theorem tp12e_radiusKernel_integrable (b : ℝ) (hb : 0 < b) (m n : ℤ) :
    Integrable (fun r : ℝ => tp12e_radiusWeight r *
      Real.exp (-b * tp12e_latticeEnergy m n r)) := by
  have hw : Integrable tp12e_radiusWeight := by
    unfold tp12e_radiusWeight
    simpa only [neg_mul, one_mul] using
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul
        ((Real.sqrt Real.pi)⁻¹)
  apply hw.mono'
  · apply Continuous.aestronglyMeasurable
    unfold tp12e_radiusWeight tp12e_latticeEnergy
    fun_prop
  · filter_upwards [] with r
    have he : 0 ≤ tp12e_latticeEnergy m n r := by
      unfold tp12e_latticeEnergy
      positivity
    have hp := (tp12e_radiusWeight_pos r).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp (Real.exp_pos _).le)]
    calc
      _ ≤ tp12e_radiusWeight r * 1 := mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hb.le he])) hp
      _ = _ := mul_one _

def tp12e_radiusPhaseKernel (e : Bool) (x b : ℝ) (z : ℤ × ℤ) (r : ℝ) : ℝ :=
  tp12e_spinPhase e x (z.1*z.2) *
    (tp12e_radiusWeight r * Real.exp (-b * tp12e_latticeEnergy z.1 z.2 r))

theorem tp12e_radiusPhase_interchange (e : Bool) (x b : ℝ) (hb : 0 < b) :
    (∑' z : ℤ × ℤ, tp12e_spinPhase e x (z.1*z.2) *
      tp12e_latticeThermal b z.1 z.2) =
    ∫ r : ℝ, ∑' z : ℤ × ℤ, tp12e_radiusPhaseKernel e x b z r := by
  have hF (z : ℤ × ℤ) : Integrable (tp12e_radiusPhaseKernel e x b z) :=
    (tp12e_radiusKernel_integrable b hb z.1 z.2).const_mul _
  have hn : Summable (fun z : ℤ × ℤ => ∫ r : ℝ, ‖tp12e_radiusPhaseKernel e x b z r‖) := by
    apply Summable.of_nonneg_of_le (fun z => integral_nonneg (fun _ => norm_nonneg _)) _
      (tp12e_global_lattice_summable_pos b hb)
    intro z
    unfold tp12e_latticeThermal
    apply integral_mono_ae (hF z).norm (tp12e_radiusKernel_integrable b hb z.1 z.2)
    filter_upwards [] with r
    have hk := mul_nonneg (tp12e_radiusWeight_pos r).le (Real.exp_pos (-b * tp12e_latticeEnergy z.1 z.2 r)).le
    rw [tp12e_radiusPhaseKernel, Real.norm_eq_abs, abs_mul, abs_of_nonneg hk]
    exact (mul_le_mul_of_nonneg_right (tp12e_spinPhase_bound e x _) hk).trans_eq (one_mul _)
  calc
    _ = ∑' z : ℤ × ℤ, ∫ r : ℝ, tp12e_radiusPhaseKernel e x b z r := by
      apply tsum_congr
      intro z
      unfold tp12e_radiusPhaseKernel tp12e_latticeThermal
      rw [integral_const_mul]
    _ = _ := integral_tsum_of_summable_integral_norm hF hn

theorem tp12e_fullFiller_integrated (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) :
    tp12e_fullFiller e t = (if e then 0 else 1) + Real.sqrt t.val.2 *
      (∫ r : ℝ, ∑' z : ℤ × ℤ,
        tp12e_radiusPhaseKernel e t.val.1 (2*Real.pi*t.val.2) z r) := by
  have hb : 0 < 2 * Real.pi * t.val.2 :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) t.property
  rw [tp12e_fullFiller_lattice, tp12e_radiusPhase_interchange e t.val.1 _ hb]

end
end WP14.Terminal

namespace WP14.Terminal
noncomputable section
open MeasureTheory Set

def tp12e_thetaTerm (x y r : ℝ) (z : ℤ × ℤ) : ℂ :=
  Complex.exp (Complex.mk (-(2*Real.pi*y) * tp12e_latticeEnergy z.1 z.2 r)
    (2*Real.pi*((z.1*z.2 : ℤ) : ℝ)*x))

def tp12e_dualTerm (x y r : ℝ) (z : ℤ × ℤ) : ℝ :=
  Real.exp (-Real.pi * Real.exp (2*r) *
    (y^2 * (z.1 : ℝ)^2 + ((z.2 : ℝ) - x*(z.1 : ℝ))^2) / y)

theorem tp12e_gauss_Z (a : ℝ) (ha : 0 < a) :
    Summable (fun m : ℤ => Real.exp (-a * (m : ℝ)^2)) := by
  have h : Summable (fun n : ℕ => Real.exp (-a * (n : ℝ)^2)) := by
    apply Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) _
      (summable_geometric_of_lt_one (Real.exp_pos (-a)).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)))
    intro n
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have hn : (n : ℝ) ≤ (n : ℝ)^2 := by
      exact_mod_cast (show n ≤ n^2 by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left hn ha.le]
  apply Summable.of_nat_of_neg
  · simpa only [Int.cast_natCast] using h
  · simpa only [Int.cast_neg, neg_sq, Int.cast_natCast] using h

theorem tp12e_gauss_pair (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Summable (fun z : ℤ × ℤ =>
      Real.exp (-a * (z.1 : ℝ)^2) * Real.exp (-b * (z.2 : ℝ)^2)) :=
  (tp12e_gauss_Z a ha).mul_of_nonneg (tp12e_gauss_Z b hb)
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)

theorem tp12e_thetaTerm_summable (x y r : ℝ) (hy : 0 < y) :
    Summable (tp12e_thetaTerm x y r) := by
  apply Summable.of_norm
  apply (tp12e_gauss_pair (Real.pi*y*Real.exp (2*r)) (Real.pi*y*Real.exp (-2*r))
    (by positivity) (by positivity)).congr
  intro z
  rw [tp12e_thetaTerm, Complex.norm_exp, ← Real.exp_add]
  congr 1
  dsimp [tp12e_latticeEnergy]
  ring

theorem tp12e_dual_bound (x y a b : ℝ) :
    y^2 * (a^2 + b^2) ≤
      (y^2*a^2 + (b-x*a)^2) * (1 + 2*x^2 + 2*y^2) := by
  have h : 0 ≤ (1+2*x^2)*(b-x*a)^2 + 2*y^4*a^2 + y^2*(b-2*x*a)^2 := by
    positivity
  linarith only [h]

set_option maxHeartbeats 800000 in
theorem tp12e_dualTerm_summable (x y r : ℝ) (hy : 0 < y) :
    Summable (tp12e_dualTerm x y r) := by
  let D := 1 + 2*x^2 + 2*y^2
  have hD : 0 < D := by unfold D; positivity
  let c := Real.pi * Real.exp (2*r) * y / D
  have hc : 0 < c := by unfold c; positivity
  apply Summable.of_nonneg_of_le (fun z => (Real.exp_pos _).le) _
    (tp12e_gauss_pair c c hc hc)
  intro z
  rw [← Real.exp_add, Real.exp_le_exp]
  have h := tp12e_dual_bound x y (z.1 : ℝ) (z.2 : ℝ)
  change y^2 * ((z.1 : ℝ)^2 + (z.2 : ℝ)^2) ≤
    (y^2 * (z.1 : ℝ)^2 + ((z.2 : ℝ) - x*(z.1 : ℝ))^2) * D at h
  have hq : y / D * ((z.1 : ℝ)^2 + (z.2 : ℝ)^2) ≤
      (y^2 * (z.1 : ℝ)^2 + ((z.2 : ℝ) - x*(z.1 : ℝ))^2) / y := by
    apply (le_div_iff₀ hy).2
    rw [show y / D * ((z.1 : ℝ)^2 + (z.2 : ℝ)^2) * y =
      (y^2 * ((z.1 : ℝ)^2 + (z.2 : ℝ)^2)) / D by ring]
    exact (div_le_iff₀ hD).2 h
  have hh := mul_le_mul_of_nonneg_left hq (mul_pos Real.pi_pos (Real.exp_pos (2*r))).le
  unfold c
  calc
    _ = -(Real.pi * Real.exp (2*r) *
      ((y^2 * (z.1 : ℝ)^2 + ((z.2 : ℝ) - x*(z.1 : ℝ))^2) / y)) := by ring
    _ ≤ -(Real.pi * Real.exp (2*r) *
      (y / D * ((z.1 : ℝ)^2 + (z.2 : ℝ)^2))) := neg_le_neg hh
    _ = _ := by ring

theorem tp12e_poisson_prefactor (y r : ℝ) (hy : 0 < y) :
    (Real.sqrt y : ℂ) *
      (1 / ((y * Real.exp (-2*r) : ℝ) : ℂ) ^ (1 / 2 : ℂ)) =
      (Real.exp r : ℂ) := by
  have ha : 0 < y * Real.exp (-2*r) := mul_pos hy (Real.exp_pos _)
  have hc : ((y * Real.exp (-2*r) : ℝ) : ℂ) ^ (1/2 : ℂ) =
      (Real.sqrt (y * Real.exp (-2*r)) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ha.le]
    congr 1
    norm_num
  rw [hc, Real.sqrt_mul hy.le]
  have he : Real.sqrt (Real.exp (-2*r)) = (Real.exp r)⁻¹ := by
    rw [show -2*r = -r + -r by ring, Real.exp_add, ← sq,
      Real.sqrt_sq (Real.exp_pos _).le, Real.exp_neg]
  rw [he, Complex.ofReal_mul, Complex.ofReal_inv]
  have hs : (Real.sqrt y : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hy).ne'
  have hr : (Real.exp r : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos r).ne'
  field_simp [hs,hr] <;> ring


set_option maxHeartbeats 1200000 in
theorem tp12e_theta_split (x y r : ℝ) (m n : ℤ) :
    tp12e_thetaTerm x y r (m,n) =
      Complex.exp (-↑Real.pi * (y : ℂ) * ↑(Real.exp (2*r)) * (m : ℂ)^2) *
      Complex.exp (-↑Real.pi * ((y * Real.exp (-2*r) : ℝ) : ℂ) * (n : ℂ)^2 +
        2*↑Real.pi*(Complex.I * ↑x * (m : ℂ)) * (n : ℂ)) := by
  have hm (a b : ℝ) : Complex.mk a b = (a : ℂ) + (b : ℂ)*Complex.I := by
    apply Complex.ext <;> simp
  rw [tp12e_thetaTerm, ← Complex.exp_add, hm]
  congr 1
  dsimp only [tp12e_latticeEnergy]
  push_cast
  ring

set_option maxHeartbeats 1200000 in
theorem tp12e_dual_split (x y r : ℝ) (hy : 0 < y) (m k : ℤ) :
    Complex.exp (-↑Real.pi * (y : ℂ) * ↑(Real.exp (2*r)) * (m : ℂ)^2) *
      Complex.exp (-↑Real.pi / ((y * Real.exp (-2*r) : ℝ) : ℂ) *
        ((k : ℂ) + Complex.I * (Complex.I * ↑x * (m : ℂ)))^2) =
    (tp12e_dualTerm x y r (m,k) : ℂ) := by
  have hi : Complex.I * (Complex.I * ↑x * (m : ℂ)) = -((x : ℂ) * (m : ℂ)) := by
    rw [← mul_assoc, ← mul_assoc, Complex.I_mul_I]
    ring
  have he : Real.exp (-2*r) = (Real.exp (2*r))⁻¹ := by rw [neg_mul, Real.exp_neg]
  rw [hi, he, ← Complex.exp_add, tp12e_dualTerm, Complex.ofReal_exp]
  congr 1
  try dsimp only
  push_cast
  have ha : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hb : (Real.exp (2*r) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos (2*r)).ne'
  field_simp [ha,hb] <;> ring

theorem tp12e_row_poisson (x y r : ℝ) (hy : 0 < y) (m : ℤ) :
    (Real.sqrt y : ℂ) * (∑' n : ℤ, tp12e_thetaTerm x y r (m,n)) =
      (Real.exp r : ℂ) * (∑' k : ℤ, (tp12e_dualTerm x y r (m,k) : ℂ)) := by
  have h := tp12e_partial_poisson r x y hy m
  try dsimp only at h
  simp_rw [tp12e_theta_split x y r m, ← tp12e_dual_split x y r hy m]
  rw [tsum_mul_left, tsum_mul_left, h, ← tp12e_poisson_prefactor y r hy]
  ring

theorem tp12e_theta_poisson (x y r : ℝ) (hy : 0 < y) :
    (Real.sqrt y : ℂ) * (∑' z : ℤ × ℤ, tp12e_thetaTerm x y r z) =
      (Real.exp r : ℂ) * ((∑' z : ℤ × ℤ, tp12e_dualTerm x y r z : ℝ) : ℂ) := by
  rw [(tp12e_thetaTerm_summable x y r hy).tsum_prod,
      (tp12e_dualTerm_summable x y r hy).tsum_prod]
  simp_rw [Complex.ofReal_tsum]
  rw [← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr (tp12e_row_poisson x y r hy)

def tp12e_quarterTurn : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun z := (-z.2, z.1)
  invFun z := (z.2, -z.1)
  left_inv z := by simp
  right_inv z := by simp

set_option maxHeartbeats 1500000 in
theorem tp12e_dual_S (x y r : ℝ) (hy : 0 < y) (z : ℤ × ℤ) :
    tp12e_dualTerm (-x/(x^2+y^2)) (y/(x^2+y^2)) r (tp12e_quarterTurn z) =
      tp12e_dualTerm x y r z := by
  have h : 0 < x^2+y^2 := by positivity
  unfold tp12e_dualTerm
  congr 1
  change -Real.pi * Real.exp (2*r) *
    ((y/(x^2+y^2))^2 * ((-z.2 : ℤ) : ℝ)^2 +
      ((z.1 : ℝ) - (-x/(x^2+y^2))*((-z.2 : ℤ) : ℝ))^2) / (y/(x^2+y^2)) = _
  rw [Int.cast_neg]
  field_simp [hy,h] <;> ring

theorem tp12e_theta_S (x y r : ℝ) (hy : 0 < y) :
    (Real.sqrt (y/(x^2+y^2)) : ℂ) *
        (∑' z, tp12e_thetaTerm (-x/(x^2+y^2)) (y/(x^2+y^2)) r z) =
      (Real.sqrt y : ℂ) * (∑' z, tp12e_thetaTerm x y r z) := by
  have hy' : 0 < y/(x^2+y^2) := by positivity
  rw [tp12e_theta_poisson _ _ _ hy', tp12e_theta_poisson _ _ _ hy]
  have h := tp12e_quarterTurn.tsum_eq
    (tp12e_dualTerm (-x/(x^2+y^2)) (y/(x^2+y^2)) r)
  simp_rw [tp12e_dual_S x y r hy] at h
  rw [h]


def tp12e_Spoint (t : {t : ℝ × ℝ // 0 < t.2}) :
    {t : ℝ × ℝ // 0 < t.2} :=
  ⟨(-t.val.1 / (t.val.1^2 + t.val.2^2), t.val.2 / (t.val.1^2 + t.val.2^2)),
    div_pos t.property (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos t.property _))⟩

theorem tp12e_radiusPhase_projection (e : Bool) (x y r : ℝ) (hy : 0 < y) :
    Real.sqrt y * (∑' z, tp12e_radiusPhaseKernel e x (2*Real.pi*y) z r) =
    tp12e_radiusWeight r *
      (if e then ((Real.sqrt y : ℂ) * ∑' z, tp12e_thetaTerm x y r z).im
       else ((Real.sqrt y : ℂ) * ∑' z, tp12e_thetaTerm x y r z).re) := by
  have h := tp12e_thetaTerm_summable x y r hy
  cases e
  · simp only [Bool.false_eq_true, if_false, Complex.re_ofReal_mul, Complex.re_tsum h]
    rw [mul_left_comm (tp12e_radiusWeight r) (Real.sqrt y), ← tsum_mul_left (a := tp12e_radiusWeight r)]
    congr 1
    apply tsum_congr
    intro z
    simp only [tp12e_radiusPhaseKernel, tp12e_spinPhase, Bool.false_eq_true, if_false,
      tp12e_thetaTerm, Complex.exp_re]
    try dsimp only
    ring
  · simp only [if_true, Complex.im_ofReal_mul, Complex.im_tsum h]
    rw [mul_left_comm (tp12e_radiusWeight r) (Real.sqrt y), ← tsum_mul_left (a := tp12e_radiusWeight r)]
    congr 1
    apply tsum_congr
    intro z
    simp only [tp12e_radiusPhaseKernel, tp12e_spinPhase, if_true, tp12e_thetaTerm, Complex.exp_im]
    try dsimp only
    ring

theorem tp12e_fullFiller_S (e : Bool) (t : {t : ℝ × ℝ // 0 < t.2}) :
    tp12e_fullFiller e (tp12e_Spoint t) = tp12e_fullFiller e t := by
  rw [tp12e_fullFiller_integrated, tp12e_fullFiller_integrated,
    ← integral_const_mul, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with r
  rw [tp12e_radiusPhase_projection _ _ _ _ (tp12e_Spoint t).property,
      tp12e_radiusPhase_projection _ _ _ _ t.property]
  dsimp only [tp12e_Spoint]
  rw [tp12e_theta_S _ _ _ t.property]

end
end WP14.Terminal


namespace WP14.Terminal
noncomputable section
open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open scoped MatrixGroups

def tp12e_upperPoint (z : ℍ) : {t : ℝ × ℝ // 0 < t.2} :=
  ⟨(z.re,z.im),z.im_pos⟩

theorem tp12e_upperPoint_T (z : ℍ) (n : ℤ) :
    tp12e_upperPoint (ModularGroup.T ^ n • z) =
      ⟨(z.re + (n : ℝ),z.im),z.im_pos⟩ := by
  apply Subtype.ext
  simp only [tp12e_upperPoint, ModularGroup.re_T_zpow_smul, ModularGroup.im_T_zpow_smul]

theorem tp12e_upperPoint_S (z : ℍ) :
    tp12e_upperPoint (ModularGroup.S • z) = tp12e_Spoint (tp12e_upperPoint z) := by
  apply Subtype.ext
  rw [UpperHalfPlane.modular_S_smul]
  apply Prod.ext
  · change ((-(z : ℂ))⁻¹).re = -z.re / (z.re^2+z.im^2)
    simp [Complex.inv_re, Complex.normSq, pow_two, neg_div]
  · change ((-(z : ℂ))⁻¹).im = z.im / (z.re^2+z.im^2)
    simp [Complex.inv_im, Complex.normSq, pow_two, neg_div]

theorem tp12e_fullFiller_upper_T (e : Bool) (z : ℍ) (n : ℤ) :
    tp12e_fullFiller e (tp12e_upperPoint (ModularGroup.T ^ n • z)) =
      tp12e_fullFiller e (tp12e_upperPoint z) := by
  rw [tp12e_upperPoint_T]
  exact tp12e_fullFiller_translate e (tp12e_upperPoint z) n

theorem tp12e_fullFiller_upper_S (e : Bool) (z : ℍ) :
    tp12e_fullFiller e (tp12e_upperPoint (ModularGroup.S • z)) =
      tp12e_fullFiller e (tp12e_upperPoint z) := by
  rw [tp12e_upperPoint_S]
  exact tp12e_fullFiller_S e (tp12e_upperPoint z)

theorem tp12e_euclidean_step (g : SL(2, ℤ)) (hc : g 1 0 ≠ 0) :
    ((ModularGroup.S * ModularGroup.T ^ (-(g 0 0 / g 1 0)) * g) 1 0).natAbs <
      (g 1 0).natAbs := by
  have he : (ModularGroup.S * ModularGroup.T ^ (-(g 0 0 / g 1 0)) * g) 1 0 =
      g 0 0 % g 1 0 := by
    simp only [coe_mul, ModularGroup.coe_S, ModularGroup.coe_T_zpow, Matrix.mul_fin_two]
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    have hd := Int.emod_add_ediv (g 0 0) (g 1 0)
    nlinarith only [hd]
  rw [he]
  have hp := Int.emod_nonneg (g 0 0) hc
  have hl := Int.emod_lt_abs (g 0 0) hc
  have ha : |g 0 0 % g 1 0| = g 0 0 % g 1 0 := abs_of_nonneg hp
  have hb : |g 0 0 % g 1 0| < |g 1 0| := by rw [ha]; exact hl
  exact_mod_cast (show ((g 0 0 % g 1 0).natAbs : ℤ) < ((g 1 0).natAbs : ℤ) by
    simpa only [Int.natCast_natAbs] using hb)

set_option maxHeartbeats 1000000 in
theorem tp12e_fullFiller_modular (e : Bool) (g : SL(2, ℤ)) (z : ℍ) :
    tp12e_fullFiller e (tp12e_upperPoint (g • z)) =
      tp12e_fullFiller e (tp12e_upperPoint z) := by
  generalize hn : (g 1 0).natAbs = n
  induction n using Nat.strong_induction_on generalizing g with
  | h n ih =>
    by_cases hc : g 1 0 = 0
    · obtain ⟨k,hk⟩ := ModularGroup.exists_eq_T_zpow_of_c_eq_zero hc
      rw [hk z]
      exact tp12e_fullFiller_upper_T e z k
    · let k : ℤ := -(g 0 0 / g 1 0)
      let h : SL(2, ℤ) := ModularGroup.S * ModularGroup.T ^ k * g
      have hd : (h 1 0).natAbs < n := by
        rw [← hn]
        exact tp12e_euclidean_step g hc
      have hi := ih (h 1 0).natAbs hd h rfl
      change tp12e_fullFiller e (tp12e_upperPoint
        ((ModularGroup.S * ModularGroup.T ^ k * g) • z)) = _ at hi
      rw [MulAction.mul_smul, MulAction.mul_smul,
        tp12e_fullFiller_upper_S, tp12e_fullFiller_upper_T] at hi
      exact hi

end
end WP14.Terminal
