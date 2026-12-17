/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.Brauer.Induction
public import TauCeti.RepresentationTheory.Induction.Cyclotomic.SplittingField
public import TauCeti.RepresentationTheory.RepresentationRing.Induction
public import TauCeti.RepresentationTheory.RepresentationRing.Injective
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.RepresentationTheory.CharacterTable.CoefficientAction

/-!
# Brauer's induction theorem over a field of definition

Brauer's induction theorem is proved in
`TauCeti.ClassFunction.indVirtualCharacters_eq_virtualCharacters_isElementary` over an
algebraically closed field of characteristic zero. This file removes the algebraic closedness
hypothesis at the cost of the roots of unity that the character values actually involve: if a
characteristic-zero field `K` contains a primitive `n`-th root of unity, where the exponent of
`G` divides `n`, then every virtual character of `G` over `K` is already an integral combination
of virtual characters induced from elementary subgroups. The proof descends the induced lattice
along `K → L` with `TauCeti.ClassFunction.indVirtualCharacters_eq_map_of_isPrimitiveRoot`.

## Main results

* `TauCeti.ClassFunction.indVirtualCharacters_eq_virtualCharacters_isElementary_of_isPrimitiveRoot`:
  **Brauer's induction theorem over a field of definition**, in virtual-character lattice form.
* `TauCeti.ClassFunction.one_mem_indVirtualCharacters_isElementary_of_isPrimitiveRoot`: the
  constant function `1` is induced from the elementary subgroups.
* `TauCeti.one_mem_iSup_repRingInd_range_of_isPrimitiveRoot`: **Brauer's induction
  theorem in the representation ring**: the unit of `repRing K G` is induced from the
  elementary subgroups.
* `ClassFunction.indVirtualCharacterDirectSumAddHom_isElementary_surjective_of_isPrimitiveRoot`:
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

/-- **Brauer's induction theorem over a field of definition.** Let `K` be a field of
characteristic zero containing a primitive `n`-th root of unity, where the exponent of the finite
group `G` divides `n`. Then every virtual character of `G` over `K` is an integral combination
of virtual characters induced from elementary subgroups, with no algebraic closedness
hypothesis on `K`. -/
theorem indVirtualCharacters_eq_virtualCharacters_isElementary_of_isPrimitiveRoot
    [CharZero K] {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (hG : Monoid.exponent G ∣ n) :
    indVirtualCharacters K G (fun E ↦ IsElementary E) = virtualCharacters K G := by
  refine le_antisymm indVirtualCharacters_le_virtualCharacters fun f hf ↦ ?_
  let ι := (algebraMap K (AlgebraicClosure K)).toAddMonoidHom.compLeft G
  have hιinj : Function.Injective ι := fun g₁ g₂ h ↦
    (algebraMap K (AlgebraicClosure K)).injective.comp_left (by exact h)
  have hfL : ι f ∈ (indVirtualCharacters K G (fun E ↦ IsElementary E)).map ι := by
    rw [← indVirtualCharacters_eq_map_of_isPrimitiveRoot _ hζ hG,
      indVirtualCharacters_eq_virtualCharacters_isElementary]
    exact (algebraMap K (AlgebraicClosure K)).comp_mem_virtualCharacters hf
  exact (AddSubgroup.mem_map_iff_mem hιinj).mp hfL

/-- **The constant function `1` is induced from the elementary subgroups**, over a field of
definition as in
`TauCeti.ClassFunction.indVirtualCharacters_eq_virtualCharacters_isElementary_of_isPrimitiveRoot`.
By `TauCeti.ClassFunction.indVirtualCharacters_eq_virtualCharacters_iff` this single membership
is equivalent to the full induction theorem. -/
theorem one_mem_indVirtualCharacters_isElementary_of_isPrimitiveRoot
    [CharZero K] {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (hG : Monoid.exponent G ∣ n) :
    (1 : G → K) ∈ indVirtualCharacters K G (fun E ↦ IsElementary E) :=
  indVirtualCharacters_eq_virtualCharacters_isElementary_of_isPrimitiveRoot hζ hG ▸
    one_mem_virtualCharacters

/-- The direct sum of induction maps from elementary subgroups is surjective, over a field of
definition as in
`TauCeti.ClassFunction.indVirtualCharacters_eq_virtualCharacters_isElementary_of_isPrimitiveRoot`.
This is the direct-sum formulation of Brauer's induction theorem over `K`. -/
theorem indVirtualCharacterDirectSumAddHom_isElementary_surjective_of_isPrimitiveRoot
    [CharZero K] {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (hG : Monoid.exponent G ∣ n) :
    Function.Surjective
      (indVirtualCharacterDirectSumAddHom K G (fun E ↦ IsElementary E)) :=
  indVirtualCharacterDirectSumAddHom_surjective_iff.mpr
    (indVirtualCharacters_eq_virtualCharacters_isElementary_of_isPrimitiveRoot hζ hG)

end ClassFunction

/-! ### The representation-ring form -/

section RepresentationRingForm

variable {K : Type u} {G : Type v} [Field K] [Group G] [Finite G]

/-- The unit of the representation ring of `G` is induced from the elementary subgroups:
this is Brauer's induction theorem
`ClassFunction.one_mem_indVirtualCharacters_isElementary_of_isPrimitiveRoot`
transported along the character homomorphism, which is injective in characteristic zero
(`TauCeti.repRingCharacter_injective`), using that the character of an induced virtual
representation is the induced class function (`TauCeti.repRingCharacter_repRingInd`) and that
every virtual character is the character of a virtual representation
(`TauCeti.range_repRingCharacter`). -/
theorem one_mem_iSup_repRingInd_range_of_isPrimitiveRoot [CharZero K] {n : ℕ} [NeZero n]
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) (hG : Monoid.exponent G ∣ n) :
    (1 : repRing K G) ∈
      ⨆ (E : Subgroup G) (_ : IsElementary E), (repRingInd K E).range := by
  have hBrauer := ClassFunction.one_mem_indVirtualCharacters_isElementary_of_isPrimitiveRoot
    (K := K) (G := G) hζ hG
  rw [ClassFunction.indVirtualCharacters_eq_closure_indFDRepCharacter] at hBrauer
  -- The motive: a class function is the character of a class induced from an elementary
  -- subgroup. It holds for the generators and is additive, so it holds on the closure.
  have key : ∃ x : repRing K G,
      x ∈ ⨆ (E : Subgroup G) (_ : IsElementary E), (repRingInd K E).range ∧
        repRingCharacter K G x = 1 := by
    refine AddSubgroup.closure_induction
      (p := fun f _ ↦ ∃ x : repRing K G,
        x ∈ ⨆ (E : Subgroup G) (_ : IsElementary E), (repRingInd K E).range ∧
          repRingCharacter K G x = f) ?_ ?_ ?_ ?_ hBrauer
    · intro f hf
      obtain ⟨E, hE, V, rfl⟩ := hf
      refine ⟨repRingInd K E (SplitK0.of V),
        le_iSup₂ (f := fun (E : Subgroup G) (_ : IsElementary E) ↦ (repRingInd K E).range)
          E hE ⟨SplitK0.of V, rfl⟩, ?_⟩
      rw [repRingCharacter_repRingInd, repRingCharacter_of]
    · exact ⟨0, AddSubgroup.zero_mem _, map_zero _⟩
    · intro f g _ _ hf hg
      obtain ⟨x, hx, hχx⟩ := hf
      obtain ⟨y, hy, hχy⟩ := hg
      exact ⟨x + y, AddSubgroup.add_mem _ hx hy, by rw [map_add, hχx, hχy]⟩
    · intro f _ hf
      obtain ⟨x, hx, hχx⟩ := hf
      exact ⟨-x, AddSubgroup.neg_mem _ hx, by rw [map_neg, hχx]⟩
  obtain ⟨x, hx, hχx⟩ := key
  have hx1 : x = 1 := repRingCharacter_injective (k := K) (G := G) (by rw [hχx, map_one])
  exact hx1 ▸ hx

end RepresentationRingForm

end TauCeti
