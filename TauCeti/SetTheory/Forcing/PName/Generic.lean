/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Forcing.BName.Generic
public import TauCeti.SetTheory.Forcing.PName
public import TauCeti.SetTheory.Forcing.RegularCompletion.Filter

/-!
# Atomic Boolean values of poset names at a generic filter

Let `e : CompletionMap P B` be a completion map of a preorder `P` of forcing conditions into a
complete Boolean algebra `B`, let `G` be a filter of conditions, and let `U_G` be the filter of `B`
it generates (`TauCeti.Forcing.CompletionMap.generatedFilter`). A poset name `τ` is translated into
the Boolean-weighted name `τ.relabel e`. This file compares the Boolean values of membership and
equality between translated names with the valuations of the poset names at `G`:

`⟦τ̂ ∈ σ̂⟧ ∈ U_G ↔ τ.val G ∈ σ.val G` and `⟦τ̂ = σ̂⟧ ∈ U_G ↔ τ.val G ≈ σ.val G`,

for `τ` and `σ` in a subname-closed family `N` of poset names. These are the preservation of
membership and the injectivity modulo `U_G`-equality of the map sending the class of `τ̂` to the
valuation `τ.val G`. Two hypotheses are needed, and each is met by every filter meeting the
corresponding dense sets of conditions:

* `U_G` recovers `G`, that is `e p ∈ U_G ↔ p ∈ G`; then the valuation of `τ̂` at `U_G` is the
  valuation of `τ` at `G` (`TauCeti.Forcing.PName.val_relabel_generatedFilter`). This holds for a
  separative `P`, and for a filter meeting the dense sets
  `{r | r ≤ q ∨ ¬∃ s, s ≤ r ∧ s ≤ q}`
  (`TauCeti.Forcing.CompletionMap.apply_mem_generatedFilter_iff_of_separative`,
  `TauCeti.Forcing.CompletionMap.apply_mem_generatedFilter_iff_of_forall_exists`).
* `U_G` is generic over the translated family (`TauCeti.Forcing.BName.IsGeneric`). This holds when
  `G` meets, for every pair of translated names `x` and `y`, the dense sets of conditions
  `TauCeti.Forcing.CompletionMap.memTest e x y` and `TauCeti.Forcing.CompletionMap.eqTest e x y`
  (`TauCeti.Forcing.CompletionMap.isGeneric_generatedFilter`): conditions deciding `⟦x ∈ y⟧`
  through a child of `y`, and conditions forcing `⟦x = y⟧` or refuting it through a child.

The forcing relation is not used: the statements are about Boolean values and valuations only.

## Main declarations

* `TauCeti.Forcing.CompletionMap.memTest`, `TauCeti.Forcing.CompletionMap.eqTest`: the dense sets
  of conditions that make the generated filter generic.
* `TauCeti.Forcing.CompletionMap.isGeneric_generatedFilter`: a filter of conditions meeting them
  generates a generic filter.
* `TauCeti.Forcing.PName.val_relabel_generatedFilter`: valuation of translated names at `U_G`.
* `TauCeti.Forcing.PName.memVal_relabel_mem_generatedFilter_iff`,
  `TauCeti.Forcing.PName.eqVal_relabel_mem_generatedFilter_iff`: the atomic comparison.

## References

* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14 (the
  correspondence between generic filters on a separative partial order and on its completion, and
  between `P`-names and `B`-valued names).
* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII.
-/

public section

universe u v w

open Order

namespace TauCeti.Forcing

variable {P : Type u} [Preorder P] {B : Type v} [CompleteBooleanAlgebra B]

namespace CompletionMap

open BName

variable (e : CompletionMap P B) {x y : BName.{v, w} B} {p : P}

/-- The conditions deciding through a child of `y` whether `x` belongs to `y`: those whose image
lies below `⟦x ∈ y⟧ᶜ`, or below `w_y j ⊓ ⟦x = y_j⟧` for a child `y_j` of `y`. -/
def memTest (x y : BName.{v, w} B) : Set P :=
  {p | e p ≤ (memVal x y)ᶜ ∨ ∃ j, e p ≤ y.weight j ⊓ eqVal x (y.child j)}

/-- The conditions deciding through a child whether `x` equals `y`: those whose image lies below
`⟦x = y⟧`, or below `wₓ i \ ⟦xᵢ ∈ y⟧` for a child `xᵢ` of `x`, or below `w_y j \ ⟦y_j ∈ x⟧` for a
child `y_j` of `y`. -/
def eqTest (x y : BName.{v, w} B) : Set P :=
  {p | e p ≤ eqVal x y ∨ (∃ i, e p ≤ x.weight i \ memVal (x.child i) y) ∨
    ∃ j, e p ≤ y.weight j \ memVal (y.child j) x}

@[simp]
theorem mem_memTest :
    p ∈ e.memTest x y ↔ e p ≤ (memVal x y)ᶜ ∨ ∃ j, e p ≤ y.weight j ⊓ eqVal x (y.child j) :=
  Iff.rfl

@[simp]
theorem mem_eqTest :
    p ∈ e.eqTest x y ↔ e p ≤ eqVal x y ∨ (∃ i, e p ≤ x.weight i \ memVal (x.child i) y) ∨
      ∃ j, e p ≤ y.weight j \ memVal (y.child j) x :=
  Iff.rfl

/-- The conditions deciding membership through a child are dense, because `⟦x ∈ y⟧` is the join
of the values `w_y j ⊓ ⟦x = y_j⟧`. -/
theorem isCoinitial_memTest (x y : BName.{v, w} B) : IsCoinitial (e.memTest x y) :=
  e.isCoinitial_setOf_le_or_exists_le (by rw [compl_compl, memVal_def])

/-- The conditions deciding equality through a child are dense, because the complement of
`⟦x = y⟧` is the join of the values `wₓ i \ ⟦xᵢ ∈ y⟧` and `w_y j \ ⟦y_j ∈ x⟧`. -/
theorem isCoinitial_eqTest (x y : BName.{v, w} B) : IsCoinitial (e.eqTest x y) := fun q ↦ by
  obtain ⟨p, hp | ⟨i | j, hp⟩, hpq⟩ := e.isCoinitial_setOf_le_or_exists_le (b := eqVal x y)
    (c := Sum.elim (fun i ↦ x.weight i \ memVal (x.child i) y)
      fun j ↦ y.weight j \ memVal (y.child j) x)
    (by simp only [compl_eqVal, iSup_sum, Sum.elim_inl, Sum.elim_inr, le_refl]) q
  exacts [⟨p, .inl hp, hpq⟩, ⟨p, .inr (.inl ⟨i, hp⟩), hpq⟩, ⟨p, .inr (.inr ⟨j, hp⟩), hpq⟩]

/-- If a filter `G` of conditions meets the sets `memTest e x y` and `eqTest e x y` for all names
`x` and `y` of a family `D`, then the filter of `B` it generates is generic over `D`. -/
theorem isGeneric_generatedFilter {D : Set (BName.{v, w} B)} {G : PFilter P}
    (hmem : ∀ x ∈ D, ∀ y ∈ D, ∃ p ∈ G, p ∈ e.memTest x y)
    (heq : ∀ x ∈ D, ∀ y ∈ D, ∃ p ∈ G, p ∈ e.eqTest x y) :
    IsGeneric (e.generatedFilter G) D := by
  -- A condition of `G` below `a \ m` puts `a` in the generated filter and keeps `m` out of it.
  have hsdiff {a m : B} (h : ∃ p ∈ G, e p ≤ a \ m) (ham : a ∈ e.generatedFilter G →
      m ∈ e.generatedFilter G) : False := by
    rw [← e.mem_generatedFilter, sdiff_eq, PFilter.inf_mem_iff] at h
    exact PFilter.compl_notMem e.bot_notMem_generatedFilter (ham h.1) h.2
  refine ⟨fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy hyx ↦ ?_⟩
  · obtain ⟨p, hp, hpc | ⟨j, hpj⟩⟩ := hmem x hx y hy
    · exact (PFilter.compl_notMem e.bot_notMem_generatedFilter hxy
        (e.mem_generatedFilter.2 ⟨p, hp, hpc⟩)).elim
    · exact ⟨j, PFilter.inf_mem_iff.1 (e.mem_generatedFilter.2 ⟨p, hp, hpj⟩)⟩
  · obtain ⟨p, hp, hpe | ⟨i, hpi⟩ | ⟨j, hpj⟩⟩ := heq x hx y hy
    · exact e.mem_generatedFilter.2 ⟨p, hp, hpe⟩
    · exact (hsdiff ⟨p, hp, hpi⟩ (hxy i)).elim
    · exact (hsdiff ⟨p, hp, hpj⟩ (hyx j)).elim

end CompletionMap

namespace PName

variable (e : CompletionMap P B) {N : Set (PName.{u, w} P)} {G : PFilter P}
  {τ σ : PName.{u, w} P}

/-- If the filter generated by `G` contains the image of exactly the members of `G`, the
valuation of a translated poset name at the generated filter is the valuation of the poset name at
`G`. -/
theorem val_relabel_generatedFilter (hG : ∀ p, e p ∈ e.generatedFilter G ↔ p ∈ G)
    (τ : PName.{u, w} P) : (τ.relabel e).val (e.generatedFilter G) = τ.val G := by
  rw [val_relabel]
  congr 1
  ext p
  exact hG p

variable (hN : SubnameClosed N) (hG : ∀ p, e p ∈ e.generatedFilter G ↔ p ∈ G)
  (hgen : BName.IsGeneric (e.generatedFilter G) (relabel e '' N))
include hN hG hgen

/-- **Preservation of membership.** For poset names `τ` and `σ` of a subname-closed family `N`,
the Boolean membership value of their translations lies in the filter generated by `G` exactly when
the valuation of `τ` at `G` is a member of that of `σ`, provided the generated filter recovers `G`
and is generic over the translated family. -/
theorem memVal_relabel_mem_generatedFilter_iff (hτ : τ ∈ N) (hσ : σ ∈ N) :
    BName.memVal (τ.relabel e) (σ.relabel e) ∈ e.generatedFilter G ↔ τ.val G ∈ σ.val G := by
  rw [hgen.memVal_mem_iff_val_mem (fun _ hx ↦ hN.child_mem_image_relabel e hx) ⟨τ, hτ, rfl⟩
    ⟨σ, hσ, rfl⟩, val_relabel_generatedFilter e hG, val_relabel_generatedFilter e hG]

/-- **Injectivity modulo equality in the generated filter.** For poset names `τ` and `σ` of a
subname-closed family `N`, the Boolean equality value of their translations lies in the filter
generated by `G` exactly when their valuations at `G` are extensionally equivalent, provided the
generated filter recovers `G` and is generic over the translated family. -/
theorem eqVal_relabel_mem_generatedFilter_iff (hτ : τ ∈ N) (hσ : σ ∈ N) :
    BName.eqVal (τ.relabel e) (σ.relabel e) ∈ e.generatedFilter G ↔
      (τ.val G).Equiv (σ.val G) := by
  rw [hgen.eqVal_mem_iff_val_equiv (fun _ hx ↦ hN.child_mem_image_relabel e hx) ⟨τ, hτ, rfl⟩
    ⟨σ, hσ, rfl⟩, val_relabel_generatedFilter e hG, val_relabel_generatedFilter e hG]

end PName

end TauCeti.Forcing
