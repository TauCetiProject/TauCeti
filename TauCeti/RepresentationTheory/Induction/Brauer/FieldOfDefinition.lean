/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.Brauer.Induction
public import TauCeti.RepresentationTheory.Induction.Cyclotomic.SplittingField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.RepresentationTheory.CharacterTable.CoefficientAction

/-!
# Brauer's induction theorem over a field of definition

Brauer's induction theorem is proved in
`TauCeti.ClassFunction.indVirtualCharacters_eq_virtualCharacters_isElementary` over an
algebraically closed field of characteristic zero. This file removes the algebraic closedness
hypothesis at the cost of the roots of unity that the character values actually involve: if a
characteristic-zero field `K` contains a primitive `e`-th root of unity, where
`e = Monoid.exponent G`, then every virtual character of `G` over `K` is already an integral
combination of virtual characters induced from elementary subgroups.

The proof is descent along the algebraic closure `L` of `K`. Brauer's theorem over `L` writes a
virtual character over `L` as an induced one; the virtual characters over `L` are exactly the
scalar extensions of virtual characters over `K`
(`TauCeti.virtualCharacters_eq_map_of_isPrimitiveRoot`, applied to `G` and to each of its
subgroups, whose exponents divide `e`), and induction commutes with the scalar extension
(`Subgroup.indClassFun_comp`), so the induced virtual characters over `L` are exactly the scalar
extensions of the induced virtual characters over `K`. Injectivity of the scalar extension then
gives the equality over `K`.

Re-running the algebraically closed proof over `K` itself is not possible with the current
API: its local inputs, such as the spanning of the class functions by the irreducible characters,
are stated for algebraically closed fields, and `K` is a splitting field for `G` only through the
descent theorem used here.

## Main results

* `TauCeti.ClassFunction.indVirtualCharacters_eq_virtualCharacters_isElementary_of_isPrimitiveRoot`:
  **Brauer's induction theorem over a field of definition**, in virtual-character lattice form.
* `TauCeti.ClassFunction.one_mem_indVirtualCharacters_isElementary_of_isPrimitiveRoot`: the
  constant function `1` is induced from the elementary subgroups.
* `TauCeti.ClassFunction.indVirtualCharacterDirectSumAddHom_surjective_of_isPrimitiveRoot`:
  the direct sum of induction maps from elementary subgroups is surjective.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Springer GTM 42 (1977), Part II,
  Section 10.3, Theorem 18, and Section 12.3.
* I. M. Isaacs, *Character Theory of Finite Groups*, AMS Chelsea (1976), Chapter 8.
-/

public section

namespace TauCeti

namespace ClassFunction

universe u v

variable {K : Type u} {G : Type v} [Field K] [Group G] [Finite G]

/-- The virtual characters induced from elementary subgroups over the algebraic closure of `K`
are exactly the scalar extensions of those induced over `K`, provided `K` contains a primitive
`Monoid.exponent G`-th root of unity: a virtual character of a subgroup over the closure descends
to `K` by `TauCeti.virtualCharacters_eq_map_of_isPrimitiveRoot`, since the exponent of the
subgroup divides the exponent of `G`, and induction commutes with scalar extension. -/
private theorem indVirtualCharacters_algebraicClosure_le_map [CharZero K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ (Monoid.exponent G)) :
    indVirtualCharacters (AlgebraicClosure K) G (fun E ↦ IsElementary E) ≤
      (indVirtualCharacters K G (fun E ↦ IsElementary E)).map
        ((algebraMap K (AlgebraicClosure K)).toAddMonoidHom.compLeft G) := by
  classical
  let _ : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  rw [indVirtualCharacters_le_iff]
  intro S hS ψ hψ
  have hSexp : Monoid.exponent S ∣ Monoid.exponent G :=
    Monoid.exponent_dvd_of_monoidHom S.subtype S.subtype_injective
  have hψ' : ψ ∈ (virtualCharacters K S).map
      ((algebraMap K (AlgebraicClosure K)).toAddMonoidHom.compLeft S) := by
    rw [← virtualCharacters_eq_map_of_isPrimitiveRoot hζ hSexp]
    exact hψ
  obtain ⟨ψ₀, hψ₀, hψ₀eq⟩ := AddSubgroup.mem_map.mp hψ'
  refine AddSubgroup.mem_map.mpr
    ⟨Subgroup.indClassFun S ψ₀, indClassFun_mem_indVirtualCharacters hS hψ₀, ?_⟩
  rw [← hψ₀eq]
  exact (Subgroup.indClassFun_comp S (algebraMap K (AlgebraicClosure K)).toAddMonoidHom ψ₀).symm

/-- **Brauer's induction theorem over a field of definition.** Let `K` be a field of
characteristic zero containing a primitive `e`-th root of unity, where `e` is the exponent of
the finite group `G`. Then every virtual character of `G` over `K` is an integral combination
of virtual characters induced from elementary subgroups, with no algebraic closedness
hypothesis on `K`. -/
theorem indVirtualCharacters_eq_virtualCharacters_isElementary_of_isPrimitiveRoot
    [CharZero K] {ζ : K} (hζ : IsPrimitiveRoot ζ (Monoid.exponent G)) :
    indVirtualCharacters K G (fun E ↦ IsElementary E) = virtualCharacters K G := by
  classical
  let _ : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : CharZero (AlgebraicClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
  refine le_antisymm indVirtualCharacters_le_virtualCharacters fun f hf ↦ ?_
  have hfL : ((algebraMap K (AlgebraicClosure K)).toAddMonoidHom.compLeft G) f ∈
      indVirtualCharacters (AlgebraicClosure K) G (fun E ↦ IsElementary E) := by
    have h := (algebraMap K (AlgebraicClosure K)).comp_mem_virtualCharacters hf
    rw [← indVirtualCharacters_eq_virtualCharacters_isElementary] at h
    exact h
  obtain ⟨g, hg, hgf⟩ := AddSubgroup.mem_map.mp
    (indVirtualCharacters_algebraicClosure_le_map hζ hfL)
  have hgf' : ∀ x : G, algebraMap K (AlgebraicClosure K) (g x) =
      algebraMap K (AlgebraicClosure K) (f x) := fun x ↦ by
    have hx := congrFun hgf x
    exact hx
  have hfg : f = g := funext fun x ↦
    (algebraMap K (AlgebraicClosure K)).injective (hgf' x).symm
  rwa [hfg]

/-- **The constant function `1` is induced from the elementary subgroups**, over a field of
definition as in
`TauCeti.ClassFunction.indVirtualCharacters_eq_virtualCharacters_isElementary_of_isPrimitiveRoot`.
By `TauCeti.ClassFunction.indVirtualCharacters_eq_virtualCharacters_iff` this single membership
is equivalent to the full induction theorem. -/
theorem one_mem_indVirtualCharacters_isElementary_of_isPrimitiveRoot
    [CharZero K] {ζ : K} (hζ : IsPrimitiveRoot ζ (Monoid.exponent G)) :
    (1 : G → K) ∈ indVirtualCharacters K G (fun E ↦ IsElementary E) :=
  indVirtualCharacters_eq_virtualCharacters_isElementary_of_isPrimitiveRoot hζ ▸
    one_mem_virtualCharacters

/-- The direct sum of induction maps from elementary subgroups is surjective, over a field of
definition as in
`TauCeti.ClassFunction.indVirtualCharacters_eq_virtualCharacters_isElementary_of_isPrimitiveRoot`.
This is the direct-sum formulation of Brauer's induction theorem over `K`. -/
theorem indVirtualCharacterDirectSumAddHom_surjective_of_isPrimitiveRoot
    [CharZero K] {ζ : K} (hζ : IsPrimitiveRoot ζ (Monoid.exponent G)) :
    Function.Surjective
      (indVirtualCharacterDirectSumAddHom K G (fun E ↦ IsElementary E)) :=
  indVirtualCharacterDirectSumAddHom_surjective_iff.mpr
    (indVirtualCharacters_eq_virtualCharacters_isElementary_of_isPrimitiveRoot hζ)

end ClassFunction

end TauCeti
