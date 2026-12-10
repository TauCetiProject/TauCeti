/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Forcing.ChainCondition

/-!
# Chain conditions of finite products of forcing preorders

The product `P × Q` of two preorders of forcing conditions carries the componentwise order:
`(p, q) ≤ (p', q')` when `p ≤ p'` and `q ≤ q'`, so two conditions of the product are compatible
exactly when their components are. The same holds for the product `∀ i, P i` of a family of
preorders, with the pointwise order. Product forcing uses these preorders: a generic filter for
`P × Q` adds a generic filter for `P` together with one for `Q`.

This file shows how the width properties of `TauCeti.Forcing.IsSigmaCentered`,
`TauCeti.Forcing.IsSigmaLinked`, `TauCeti.Forcing.IsKnaster` and `TauCeti.Forcing.IsCCC` behave
under such products:

* products of linked (respectively centered) sets are linked (respectively centered);
* σ-centeredness, σ-linkedness and the Knaster property are preserved by products of two
  preorders, and by products of finitely many; for nonempty factors, a finite product has one of
  these properties exactly when every factor has it;
* the product of a preorder with the Knaster property and a ccc preorder is ccc;
* a product of two preorders, or of any family of nonempty preorders, is ccc only if each
  factor with nonempty partners is, and likewise for the other three properties.

The Knaster hypothesis in the third item cannot simply be dropped: if there is a Suslin tree, the
tree is ccc as a forcing notion but its product with itself is not. Finiteness of the index type
is needed for families: the product of countably many copies of a two-condition antichain is an
antichain of the size of the continuum. All sets and cardinalities are external.

## Main declarations

* `Set.IsLinked.prod`, `Set.IsCentered.prod`, `Set.IsLinked.pi`, `Set.IsCentered.pi`:
  products of linked and centered sets.
* `TauCeti.Forcing.IsSigmaCentered.prod`, `TauCeti.Forcing.IsSigmaLinked.prod`,
  `TauCeti.Forcing.IsKnaster.prod`: products of two preorders.
* `TauCeti.Forcing.isSigmaCentered_pi`, `TauCeti.Forcing.isSigmaLinked_pi`,
  `TauCeti.Forcing.isKnaster_pi`: products of finitely many preorders.
* `TauCeti.Forcing.isCCC_prod_of_isKnaster_of_isCCC`,
  `TauCeti.Forcing.isCCC_prod_of_isCCC_of_isKnaster`: a Knaster preorder times a ccc preorder is
  ccc.
* `TauCeti.Forcing.IsCCC.of_prod_left`, `TauCeti.Forcing.IsCCC.of_pi` and their analogues: the
  factors inherit each property from the product.
* `TauCeti.Forcing.isKnaster_prod_iff`, `TauCeti.Forcing.isKnaster_pi_iff` and their analogues.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter II, §2 (the Knaster property and the countable chain condition), and Chapter VIII, §1
  (product forcing).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 15 (product
  forcing) and Chapter 16 (Martin's axiom and the Knaster property).
-/

public section

open Set

universe u v

variable {P : Type u} {Q : Type v}

/-- Two conditions of a product of two preorders are compatible exactly when their components
are. -/
private theorem Prod.exists_le_le_iff [LE P] [LE Q] {x y : P × Q} :
    (∃ r, r ≤ x ∧ r ≤ y) ↔ (∃ p, p ≤ x.1 ∧ p ≤ y.1) ∧ ∃ q, q ≤ x.2 ∧ q ≤ y.2 :=
  ⟨fun ⟨r, hrx, hry⟩ ↦ ⟨⟨r.1, hrx.1, hry.1⟩, r.2, hrx.2, hry.2⟩,
    fun ⟨⟨p, hpx, hpy⟩, q, hqx, hqy⟩ ↦ ⟨(p, q), ⟨hpx, hqx⟩, ⟨hpy, hqy⟩⟩⟩

/-- Two conditions of a product of a family of preorders are compatible exactly when their values
at each coordinate are. -/
private theorem Pi.exists_le_le_iff {ι : Type*} {P : ι → Type*} [∀ i, LE (P i)]
    {x y : ∀ i, P i} : (∃ r, r ≤ x ∧ r ≤ y) ↔ ∀ i, ∃ r, r ≤ x i ∧ r ≤ y i := by
  refine ⟨fun ⟨r, hrx, hry⟩ i ↦ ⟨r i, hrx i, hry i⟩, fun h ↦ ?_⟩
  choose r hrx hry using h
  exact ⟨r, hrx, hry⟩

namespace Set

/-! ### Products of linked and centered sets -/

section Prod

variable [LE P] [LE Q] {A : Set P} {B : Set Q}

/-- The product of two linked sets of conditions is linked. -/
theorem IsLinked.prod (hA : A.IsLinked) (hB : B.IsLinked) : (A ×ˢ B).IsLinked :=
  isLinked_iff.2 fun x hx y hy ↦ Prod.exists_le_le_iff.2
    ⟨isLinked_iff.1 hA x.1 hx.1 y.1 hy.1, isLinked_iff.1 hB x.2 hx.2 y.2 hy.2⟩

/-- The product of two centered sets of conditions is centered. -/
theorem IsCentered.prod (hA : A.IsCentered) (hB : B.IsCentered) : (A ×ˢ B).IsCentered := by
  classical
  refine isCentered_iff.2 fun s hs hsAB ↦ ?_
  -- The first and the second components of the members of `s` have common strengthenings.
  obtain ⟨p, hp⟩ := isCentered_iff.1 hA (s.image Prod.fst) (hs.image _) (by
    rw [Finset.coe_image]; exact image_subset_iff.2 fun x hx ↦ (hsAB hx).1)
  obtain ⟨q, hq⟩ := isCentered_iff.1 hB (s.image Prod.snd) (hs.image _) (by
    rw [Finset.coe_image]; exact image_subset_iff.2 fun x hx ↦ (hsAB hx).2)
  exact ⟨(p, q), fun x hx ↦ Prod.le_def.2
    ⟨hp _ (Finset.mem_image_of_mem _ hx), hq _ (Finset.mem_image_of_mem _ hx)⟩⟩

end Prod

section Pi

variable {ι : Type*} {P : ι → Type*} [∀ i, LE (P i)] {A : ∀ i, Set (P i)}

/-- The product of a family of linked sets of conditions is linked. -/
theorem IsLinked.pi (h : ∀ i, (A i).IsLinked) : (univ.pi A).IsLinked :=
  isLinked_iff.2 fun p hp q hq ↦ Pi.exists_le_le_iff.2 fun i ↦
    isLinked_iff.1 (h i) (p i) (hp i trivial) (q i) (hq i trivial)

/-- The product of a family of centered sets of conditions is centered. -/
theorem IsCentered.pi (h : ∀ i, (A i).IsCentered) : (univ.pi A).IsCentered := by
  classical
  refine isCentered_iff.2 fun s hs hsA ↦ ?_
  -- In each coordinate, the values of the members of `s` have a common strengthening.
  choose r hr using fun i ↦ isCentered_iff.1 (h i) (s.image (Function.eval i)) (hs.image _) (by
    rw [Finset.coe_image]; exact image_subset_iff.2 fun p hp ↦ hsA hp i trivial)
  exact ⟨r, fun p hp ↦ Pi.le_def.2 fun i ↦ hr i _ (Finset.mem_image_of_mem _ hp)⟩

end Pi

end Set

namespace TauCeti.Forcing

/-! ### Products of two preorders -/

section Prod

variable [Preorder P] [Preorder Q]

/-- A product of two σ-centered preorders is σ-centered. -/
theorem IsSigmaCentered.prod (hP : IsSigmaCentered P) (hQ : IsSigmaCentered Q) :
    IsSigmaCentered (P × Q) := by
  obtain ⟨A, hA, hcovA⟩ := isSigmaCentered_iff.1 hP
  obtain ⟨B, hB, hcovB⟩ := isSigmaCentered_iff.1 hQ
  refine isSigmaCentered_of_iUnion_eq_univ (fun n : ℕ × ℕ ↦ A n.1 ×ˢ B n.2)
    (fun n ↦ (hA n.1).prod (hB n.2)) (eq_univ_of_forall fun x ↦ mem_iUnion.2 ?_)
  obtain ⟨n, hn⟩ := hcovA x.1
  obtain ⟨m, hm⟩ := hcovB x.2
  exact ⟨(n, m), hn, hm⟩

/-- A product of two σ-linked preorders is σ-linked. -/
theorem IsSigmaLinked.prod (hP : IsSigmaLinked P) (hQ : IsSigmaLinked Q) :
    IsSigmaLinked (P × Q) := by
  obtain ⟨A, hA, hcovA⟩ := isSigmaLinked_iff.1 hP
  obtain ⟨B, hB, hcovB⟩ := isSigmaLinked_iff.1 hQ
  refine isSigmaLinked_of_iUnion_eq_univ (fun n : ℕ × ℕ ↦ A n.1 ×ˢ B n.2)
    (fun n ↦ (hA n.1).prod (hB n.2)) (eq_univ_of_forall fun x ↦ mem_iUnion.2 ?_)
  obtain ⟨n, hn⟩ := hcovA x.1
  obtain ⟨m, hm⟩ := hcovB x.2
  exact ⟨(n, m), hn, hm⟩

/-- **The Knaster property is productive.** A product of two preorders with the Knaster property
has the Knaster property. -/
theorem IsKnaster.prod (hP : IsKnaster P) (hQ : IsKnaster Q) : IsKnaster (P × Q) := by
  refine isKnaster_iff.2 fun A hA ↦ ?_
  -- Thin out `A` first to pairwise compatible first components, then to pairwise compatible
  -- second components.
  obtain ⟨B, hBA, hB, hBP⟩ := hP.exists_not_countable_subset hA Prod.fst
  obtain ⟨C, hCB, hC, hCQ⟩ := hQ.exists_not_countable_subset hB Prod.snd
  exact ⟨C, hCB.trans hBA, hC, isLinked_iff.2 fun x hx y hy ↦
    Prod.exists_le_le_iff.2 ⟨hBP x (hCB hx) y (hCB hy), hCQ x hx y hy⟩⟩

/-- **A Knaster preorder times a ccc preorder is ccc.** If `P` has the Knaster property and `Q`
has the countable chain condition, then `P × Q` has the countable chain condition. -/
theorem isCCC_prod_of_isKnaster_of_isCCC (hP : IsKnaster P) (hQ : IsCCC Q) : IsCCC (P × Q) := by
  refine isCCC_iff.2 fun A hA ↦ ?_
  by_contra hAc
  -- An uncountable subfamily has pairwise compatible first components, so its second components
  -- are pairwise incompatible, which the countable chain condition of `Q` forbids.
  obtain ⟨B, hBA, hB, hBP⟩ := hP.exists_not_countable_subset hAc Prod.fst
  exact hB (hQ.countable_of_pairwise Prod.snd fun x hx y hy hxy hq ↦
    hA (hBA hx) (hBA hy) hxy (Prod.exists_le_le_iff.2 ⟨hBP x hx y hy, hq⟩))

/-- **A ccc preorder times a Knaster preorder is ccc.** If `P` has the countable chain condition
and `Q` has the Knaster property, then `P × Q` has the countable chain condition. -/
theorem isCCC_prod_of_isCCC_of_isKnaster (hP : IsCCC P) (hQ : IsKnaster Q) : IsCCC (P × Q) :=
  (OrderIso.prodComm.isCCC_iff).1 (isCCC_prod_of_isKnaster_of_isCCC hQ hP)

/-! ### Factors of a product -/

/-- A factor of a ccc product with a nonempty second factor is ccc. -/
theorem IsCCC.of_prod_left [Nonempty Q] (h : IsCCC (P × Q)) : IsCCC P :=
  h.of_isCoinitial_range monotone_fst (by rw [Prod.range_fst]; exact .univ)

/-- A factor of a ccc product with a nonempty first factor is ccc. -/
theorem IsCCC.of_prod_right [Nonempty P] (h : IsCCC (P × Q)) : IsCCC Q :=
  h.of_isCoinitial_range monotone_snd (by rw [Prod.range_snd]; exact .univ)

/-- A factor of a product with the Knaster property and a nonempty second factor has the Knaster
property. -/
theorem IsKnaster.of_prod_left [Nonempty Q] (h : IsKnaster (P × Q)) : IsKnaster P :=
  h.of_isCoinitial_range monotone_fst (by rw [Prod.range_fst]; exact .univ)

/-- A factor of a product with the Knaster property and a nonempty first factor has the Knaster
property. -/
theorem IsKnaster.of_prod_right [Nonempty P] (h : IsKnaster (P × Q)) : IsKnaster Q :=
  h.of_isCoinitial_range monotone_snd (by rw [Prod.range_snd]; exact .univ)

/-- A factor of a σ-linked product with a nonempty second factor is σ-linked. -/
theorem IsSigmaLinked.of_prod_left [Nonempty Q] (h : IsSigmaLinked (P × Q)) : IsSigmaLinked P :=
  h.of_isCoinitial_range monotone_fst (by rw [Prod.range_fst]; exact .univ)

/-- A factor of a σ-linked product with a nonempty first factor is σ-linked. -/
theorem IsSigmaLinked.of_prod_right [Nonempty P] (h : IsSigmaLinked (P × Q)) :
    IsSigmaLinked Q :=
  h.of_isCoinitial_range monotone_snd (by rw [Prod.range_snd]; exact .univ)

/-- A factor of a σ-centered product with a nonempty second factor is σ-centered. -/
theorem IsSigmaCentered.of_prod_left [Nonempty Q] (h : IsSigmaCentered (P × Q)) :
    IsSigmaCentered P :=
  h.of_isCoinitial_range monotone_fst (by rw [Prod.range_fst]; exact .univ)

/-- A factor of a σ-centered product with a nonempty first factor is σ-centered. -/
theorem IsSigmaCentered.of_prod_right [Nonempty P] (h : IsSigmaCentered (P × Q)) :
    IsSigmaCentered Q :=
  h.of_isCoinitial_range monotone_snd (by rw [Prod.range_snd]; exact .univ)

/-- A product of two nonempty preorders has the Knaster property exactly when both factors do. -/
theorem isKnaster_prod_iff [Nonempty P] [Nonempty Q] :
    IsKnaster (P × Q) ↔ IsKnaster P ∧ IsKnaster Q :=
  ⟨fun h ↦ ⟨h.of_prod_left, h.of_prod_right⟩, fun h ↦ h.1.prod h.2⟩

/-- A product of two nonempty preorders is σ-linked exactly when both factors are. -/
theorem isSigmaLinked_prod_iff [Nonempty P] [Nonempty Q] :
    IsSigmaLinked (P × Q) ↔ IsSigmaLinked P ∧ IsSigmaLinked Q :=
  ⟨fun h ↦ ⟨h.of_prod_left, h.of_prod_right⟩, fun h ↦ h.1.prod h.2⟩

/-- A product of two nonempty preorders is σ-centered exactly when both factors are. -/
theorem isSigmaCentered_prod_iff [Nonempty P] [Nonempty Q] :
    IsSigmaCentered (P × Q) ↔ IsSigmaCentered P ∧ IsSigmaCentered Q :=
  ⟨fun h ↦ ⟨h.of_prod_left, h.of_prod_right⟩, fun h ↦ h.1.prod h.2⟩

end Prod

/-! ### Products of finitely many preorders -/

section Pi

variable {ι : Type*} {P : ι → Type*} [∀ i, Preorder (P i)]

/-- A product of finitely many σ-centered preorders is σ-centered. -/
theorem isSigmaCentered_pi [Finite ι] (h : ∀ i, IsSigmaCentered (P i)) :
    IsSigmaCentered (∀ i, P i) := by
  choose A hA hcov using fun i ↦ isSigmaCentered_iff.1 (h i)
  -- The products of one centered set from each factor, indexed by the countable type `ι → ℕ`,
  -- cover the product.
  refine isSigmaCentered_of_iUnion_eq_univ (fun n : ι → ℕ ↦ univ.pi fun i ↦ A i (n i))
    (fun n ↦ IsCentered.pi fun i ↦ hA i (n i)) (eq_univ_of_forall fun p ↦ mem_iUnion.2 ?_)
  choose n hn using fun i ↦ hcov i (p i)
  exact ⟨n, fun i _ ↦ hn i⟩

/-- A product of finitely many σ-linked preorders is σ-linked. -/
theorem isSigmaLinked_pi [Finite ι] (h : ∀ i, IsSigmaLinked (P i)) :
    IsSigmaLinked (∀ i, P i) := by
  choose A hA hcov using fun i ↦ isSigmaLinked_iff.1 (h i)
  -- The products of one linked set from each factor, indexed by the countable type `ι → ℕ`,
  -- cover the product.
  refine isSigmaLinked_of_iUnion_eq_univ (fun n : ι → ℕ ↦ univ.pi fun i ↦ A i (n i))
    (fun n ↦ IsLinked.pi fun i ↦ hA i (n i)) (eq_univ_of_forall fun p ↦ mem_iUnion.2 ?_)
  choose n hn using fun i ↦ hcov i (p i)
  exact ⟨n, fun i _ ↦ hn i⟩

/-- Under the Knaster property of each factor, an uncountable family of conditions of the product
has an uncountable subfamily which is pairwise compatible in each of finitely many prescribed
coordinates. -/
private theorem exists_not_countable_subset_forall_mem_finset (h : ∀ i, IsKnaster (P i))
    {κ : Type*} {s : Set κ} (hs : ¬s.Countable) (g : κ → ∀ i, P i) (F : Finset ι) :
    ∃ t ⊆ s, ¬t.Countable ∧ ∀ i ∈ F, ∀ a ∈ t, ∀ b ∈ t, ∃ r, r ≤ g a i ∧ r ≤ g b i := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨s, subset_rfl, hs, by simp⟩
  | insert j F _ ih =>
    obtain ⟨t, hts, ht, htF⟩ := ih
    obtain ⟨t', ht't, ht', ht'j⟩ := (h j).exists_not_countable_subset ht fun a ↦ g a j
    refine ⟨t', ht't.trans hts, ht', ?_⟩
    simp only [Finset.mem_insert, forall_eq_or_imp]
    exact ⟨ht'j, fun i hi a ha b hb ↦ htF i hi a (ht't ha) b (ht't hb)⟩

/-- **The Knaster property is finitely productive.** A product of finitely many preorders with the
Knaster property has the Knaster property. -/
theorem isKnaster_pi [Finite ι] (h : ∀ i, IsKnaster (P i)) : IsKnaster (∀ i, P i) := by
  have := Fintype.ofFinite ι
  refine isKnaster_iff.2 fun A hA ↦ ?_
  obtain ⟨t, htA, ht, hcompat⟩ :=
    exists_not_countable_subset_forall_mem_finset h hA id Finset.univ
  exact ⟨t, htA, ht, isLinked_iff.2 fun p hp q hq ↦
    Pi.exists_le_le_iff.2 fun i ↦ hcompat i (Finset.mem_univ i) p hp q hq⟩

/-! ### Factors of a product of a family -/

variable [∀ i, Nonempty (P i)]

/-- Each factor of a ccc product of a family of nonempty preorders is ccc. -/
theorem IsCCC.of_pi (h : IsCCC (∀ i, P i)) (i : ι) : IsCCC (P i) :=
  h.of_isCoinitial_range (Function.monotone_eval i) (by rw [range_eval]; exact .univ)

/-- Each factor of a product of a family of nonempty preorders with the Knaster property has the
Knaster property. -/
theorem IsKnaster.of_pi (h : IsKnaster (∀ i, P i)) (i : ι) : IsKnaster (P i) :=
  h.of_isCoinitial_range (Function.monotone_eval i) (by rw [range_eval]; exact .univ)

/-- Each factor of a σ-linked product of a family of nonempty preorders is σ-linked. -/
theorem IsSigmaLinked.of_pi (h : IsSigmaLinked (∀ i, P i)) (i : ι) : IsSigmaLinked (P i) :=
  h.of_isCoinitial_range (Function.monotone_eval i) (by rw [range_eval]; exact .univ)

/-- Each factor of a σ-centered product of a family of nonempty preorders is σ-centered. -/
theorem IsSigmaCentered.of_pi (h : IsSigmaCentered (∀ i, P i)) (i : ι) :
    IsSigmaCentered (P i) :=
  h.of_isCoinitial_range (Function.monotone_eval i) (by rw [range_eval]; exact .univ)

/-- A product of finitely many nonempty preorders is σ-centered exactly when every factor is. -/
theorem isSigmaCentered_pi_iff [Finite ι] :
    IsSigmaCentered (∀ i, P i) ↔ ∀ i, IsSigmaCentered (P i) :=
  ⟨fun h i ↦ h.of_pi i, isSigmaCentered_pi⟩

/-- A product of finitely many nonempty preorders is σ-linked exactly when every factor is. -/
theorem isSigmaLinked_pi_iff [Finite ι] :
    IsSigmaLinked (∀ i, P i) ↔ ∀ i, IsSigmaLinked (P i) :=
  ⟨fun h i ↦ h.of_pi i, isSigmaLinked_pi⟩

/-- A product of finitely many nonempty preorders has the Knaster property exactly when every
factor does. -/
theorem isKnaster_pi_iff [Finite ι] : IsKnaster (∀ i, P i) ↔ ∀ i, IsKnaster (P i) :=
  ⟨fun h i ↦ h.of_pi i, isKnaster_pi⟩

end Pi

end TauCeti.Forcing
