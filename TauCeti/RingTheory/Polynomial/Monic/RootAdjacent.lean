/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Submonoid.Defs
public import TauCeti.RingTheory.Polynomial.Monic.Separation
public import TauCeti.RingTheory.RootsOfUnity.Adjacency

/-!
# Monic separation of linear factors at adjacent roots

Adjacent elements `ζ`, `ζ'` of a commutative ring `R` (`TauCeti.RootAdjacent R ζ ζ'`) give
Habiro's relation `X - ζ ⇒_R X - ζ'` between the linear factors, since `R` is separated at
`ζ - ζ'`. So chains of adjacent elements make linear factors monic-separate, and restriction
between completions of `R[X]` along linear factors is injective when every root is reached by such
a chain. For roots of unity in a domain the relation characterizes adjacency, so there only such
chains make linear factors monic-separate.

## Main results

* `TauCeti.RootAdjacent.radicalRel`, `TauCeti.rootAdjacent_iff_radicalRel`: adjacent elements `ζ`,
  `ζ'` give `X - ζ ⇒_R X - ζ'`, and for roots of unity in a domain this characterizes adjacency.
* `TauCeti.monicSeparates_image_X_sub_C`, `TauCeti.monicSeparates_image_X_sub_C_iff`: chains of
  adjacent elements make the linear factors at the starting elements monic-separate those at all
  elements, and for roots of unity in a domain only such chains do.
* `TauCeti.PolyFamilyLimit.reduce_injective_of_rootChain`: **Habiro's restriction theorem for
  roots.** Restriction from the completion of `R[X]` along the linear factors at a set of elements
  to the completion along those at a subset reached by chains of adjacent elements is injective.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, §5, proof of Theorem 5.1.
-/

public section

open Polynomial Relation

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- Adjacent elements give Habiro's relation between the linear factors: if `ζ` and `ζ'` are
adjacent over `R`, then `X - ζ ⇒_R X - ζ'`. -/
theorem RootAdjacent.radicalRel {ζ ζ' : R} (h : RootAdjacent R ζ ζ') :
    RadicalRel R (X - C ζ) (X - C ζ') :=
  radicalRel_X_sub_C_iff.2 h.isHausdorff_span_sub

/-- For roots of unity in a domain, adjacency is Habiro's relation between the linear factors. -/
theorem rootAdjacent_iff_radicalRel [IsDomain R] {N : ℕ} (hN : N ≠ 0) {ζ ζ' : R}
    (hζ : ζ ^ N = 1) (hζ' : ζ' ^ N = 1) :
    RootAdjacent R ζ ζ' ↔ RadicalRel R (X - C ζ) (X - C ζ') := by
  rw [radicalRel_X_sub_C_iff, rootAdjacent_iff_isHausdorff_span_sub hN hζ hζ']

/-- Chains of adjacent elements give monic separation of linear factors: if every element of `Z`
is joined to an element of `Z'` by a chain of adjacent elements inside `Z`, the linear factors at
the elements of `Z'` monic-separate those at the elements of `Z`. -/
theorem monicSeparates_image_X_sub_C {Z Z' : Set R}
    (hchain : ∀ ζ ∈ Z, ∃ ζ' ∈ Z',
      ReflTransGen (fun a b ↦ a ∈ Z ∧ b ∈ Z ∧ RootAdjacent R a b) ζ' ζ) :
    MonicSeparates R ((fun ζ ↦ X - C ζ) '' Z') ((fun ζ ↦ X - C ζ) '' Z) :=
  monicSeparates_image_of_reflTransGen _ (fun _ _ _ _ ↦ RootAdjacent.radicalRel) hchain

/-- For a set `Z` of roots of unity in a domain, the linear factors at the elements of `Z'`
monic-separate those at the elements of `Z` exactly when every element of `Z` is joined to an
element of `Z'` by a chain of adjacent elements inside `Z`. -/
theorem monicSeparates_image_X_sub_C_iff [IsDomain R] {Z Z' : Set R}
    (hZ : ∀ ζ ∈ Z, IsOfFinOrder ζ) :
    MonicSeparates R ((fun ζ ↦ X - C ζ) '' Z') ((fun ζ ↦ X - C ζ) '' Z) ↔
      ∀ ζ ∈ Z, ∃ ζ' ∈ Z',
        ReflTransGen (fun a b ↦ a ∈ Z ∧ b ∈ Z ∧ RootAdjacent R a b) ζ' ζ := by
  refine monicSeparates_image_iff _ (fun a ha b hb ↦ ?_)
    fun a _ b hb hab ↦ C_injective (sub_right_injective hab) ▸ hb
  -- The product of the orders of `a` and `b` is a common exponent.
  exact rootAdjacent_iff_radicalRel
    (mul_ne_zero (hZ a ha).orderOf_pos.ne' (hZ b hb).orderOf_pos.ne')
    (orderOf_dvd_iff_pow_eq_one.1 (dvd_mul_right _ _))
    (orderOf_dvd_iff_pow_eq_one.1 (dvd_mul_left _ _))

/-- **Habiro's restriction theorem for roots.** If every element of `Z` is joined to an element of
`Z'` by a chain of adjacent elements inside `Z`, restriction from the completion of `R[X]` along
the products of the linear factors `X - ζ`, `ζ ∈ Z`, to the completion along those with `ζ ∈ Z'`
is injective. For instance, `Z` may be chain-connected for `TauCeti.RootAdjacent R` and `Z'` a
nonempty subset. -/
theorem PolyFamilyLimit.reduce_injective_of_rootChain {Z Z' : Set R}
    (hchain : ∀ ζ ∈ Z, ∃ ζ' ∈ Z',
      ReflTransGen (fun a b ↦ a ∈ Z ∧ b ∈ Z ∧ RootAdjacent R a b) ζ' ζ)
    (hdom : ∀ F : Submonoid.closure ((fun ζ ↦ X - C ζ) '' Z'),
      ∃ G : Submonoid.closure ((fun ζ ↦ X - C ζ) '' Z), (F : R[X]) ∣ G) :
    Function.Injective (reduce (directed_dvd_coe _) hdom) :=
  reduce_injective_of_monicSeparates (by rintro _ ⟨ζ, -, rfl⟩; exact monic_X_sub_C ζ)
    (monicSeparates_image_X_sub_C hchain) (directed_dvd_coe _) hdom

end TauCeti
