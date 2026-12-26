/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.AlgebraicSet.Irreducible
import TauCeti.RingTheory.MvPolynomial.AlgebraicSet.Group
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# An algebraic subgroup from irreducible sets

Consider a family of sets that contains the identity singleton and is closed under
products. One algebraic subgroup contains every irreducible member through the identity.
It has the same vanishing ideal as one of these members.

## References

* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §7.5, Proposition.
  The proof adapts the maximal dimension argument for generation by irreducible
  subsets. Here we minimize the height of a prime vanishing ideal.

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §10.
  The application is to semialgebraic pieces of a subgroup.
-/

public section

open Set MvPolynomial
open scoped Pointwise

namespace TauCeti

variable {G ι R : Type*} [Group G] [CommRing R] {c : G → ι → R}
  (ha : HasAlgebraicTranslates c)

include ha

/-- Suppose a family contains `{1}` and is closed under products. Some member `S`
that contains `1` has the same vanishing ideal as an algebraic subgroup `H` that
contains `S`. The subgroup `H` contains every member that contains `1` and has
prime vanishing ideal. -/
theorem exists_isAlgebraicSet_subgroup_of_mul [IsDomain R] [IsNoetherianRing (MvPolynomial ι R)]
    {D : Set G → Prop} (he : D {1}) (hm : ∀ S T, D S → D T → D (S * T)) :
    ∃ (S : Set G) (H : Subgroup G), D S ∧ 1 ∈ S ∧ S ⊆ H ∧ IsAlgebraicSet c (H : Set G) ∧
      coordVanishingIdeal c S = coordVanishingIdeal c (H : Set G) ∧
      ∀ T, D T → 1 ∈ T → (coordVanishingIdeal c T).IsPrime → T ⊆ H := by
  let A := {S : Set G | D S ∧ 1 ∈ S ∧ (coordVanishingIdeal c S).IsPrime}
  let f := fun S ↦ (coordVanishingIdeal c S).height
  have hne : (f '' A).Nonempty :=
    ⟨_, {1}, ⟨he, rfl, isPrime_coordVanishingIdeal_singleton _ _⟩, rfl⟩
  obtain ⟨_, ⟨S, hs, rfl⟩, hmin⟩ := wellFounded_lt.has_min _ hne
  let M := c ⁻¹' affineZeroLocus (fun q : coordVanishingIdeal c S ↦ q.val)
  have hM : IsAlgebraicSet c M :=
    isAlgebraicSet_iff_exists.mpr ⟨↑(coordVanishingIdeal c S), rfl⟩
  have hSM : S ⊆ M := fun x hx ↦ mem_affineZeroLocus.mpr fun q ↦
    mem_coordVanishingIdeal_iff.mp q.property x hx
  have hEq : coordVanishingIdeal c S = coordVanishingIdeal c M := by
    refine le_antisymm ?_ (coordVanishingIdeal_antitone c hSM)
    intro p hp
    exact mem_coordVanishingIdeal_iff.mpr fun _ hx ↦ mem_affineZeroLocus.mp hx ⟨p, hp⟩
  have hmul (T : Set G) (ht : T ∈ A) : S * T ⊆ M := by
    have hi := isPrime_coordVanishingIdeal_mul ha hs.2.2 ht.2.2
    have hst : S * T ∈ A :=
      ⟨hm _ _ hs.1 ht.1, by simpa using mul_mem_mul hs.2.1 ht.2.1, hi⟩
    have hle := coordVanishingIdeal_antitone c (Set.subset_mul_left S ht.2.1)
    have hst' := (coordVanishingIdeal c (S * T)).eq_of_le_of_height_le hle
      (le_of_not_gt (hmin _ ⟨_, hst, rfl⟩))
    exact hM.subset_of_coordVanishingIdeal_le (hst'.trans hEq).ge
  have h1 := hSM hs.2.1
  have hprod := hM.mul_mem_of_coordVanishingIdeal_le ha hEq.le (hmul S hs)
  let H : Subgroup G := {
    carrier := M
    one_mem' := h1
    mul_mem' := fun ha hb ↦ hprod _ ha _ hb
    inv_mem' := hM.inv_mem ha h1 hprod }
  exact ⟨S, H, hs.1, hs.2.1, hSM, hM, hEq, fun T ht h1 hi ↦
    (Set.subset_mul_right T hs.2.1).trans (hmul T ⟨ht, h1, hi⟩)⟩

end TauCeti
