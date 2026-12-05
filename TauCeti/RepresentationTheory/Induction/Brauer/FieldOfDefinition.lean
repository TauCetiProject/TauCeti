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
characteristic-zero field `K` contains a primitive `n`-th root of unity, where the exponent of
`G` divides `n`, then every virtual character of `G` over `K` is already an integral combination
of virtual characters induced from elementary subgroups.

## Main results

* `TauCeti.ClassFunction.indVirtualCharacters_eq_map_of_isPrimitiveRoot`: for any family of
  subgroups, the induced virtual characters over an algebraically closed extension `L` of `K`
  are exactly the scalar extensions of the induced virtual characters over `K`.
* `TauCeti.ClassFunction.indVirtualCharacters_eq_virtualCharacters_isElementary_of_isPrimitiveRoot`:
  **Brauer's induction theorem over a field of definition**, in virtual-character lattice form.
* `TauCeti.ClassFunction.one_mem_indVirtualCharacters_isElementary_of_isPrimitiveRoot`: the
  constant function `1` is induced from the elementary subgroups.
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

universe u v w

variable {K : Type u} {G : Type v} [Field K] [Group G] [Finite G]

/-- **Induced virtual characters descend to a field of definition.** Let `K` be a field of
characteristic zero containing a primitive `n`-th root of unity, where the exponent of the finite
group `G` divides `n`, and let `L` be an algebraically closed extension of `K`. Then for every
family `P` of subgroups, the virtual characters over `L` induced from `P` are exactly the scalar
extensions of the virtual characters over `K` induced from `P`. -/
theorem indVirtualCharacters_eq_map_of_isPrimitiveRoot {L : Type w} [Field L] [Algebra K L]
    [CharZero K] [IsAlgClosed L] (P : Subgroup G → Prop) {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (hG : Monoid.exponent G ∣ n) :
    indVirtualCharacters L G P =
      (indVirtualCharacters K G P).map ((algebraMap K L).toAddMonoidHom.compLeft G) := by
  -- Scalar extension of coefficients is postcomposition with the algebra map.
  have hcomp (X : Type v) (h : X → K) :
      (algebraMap K L).toAddMonoidHom.compLeft X h = (algebraMap K L).toAddMonoidHom ∘ h :=
    funext fun x ↦ by simp [AddMonoidHom.compLeft_apply]
  apply le_antisymm
  · rw [indVirtualCharacters_le_iff]
    intro S hS ψ hψ
    -- The exponent of a subgroup divides that of `G`, so `ψ` descends to `K`.
    have hSexp : Monoid.exponent S ∣ n :=
      (Monoid.exponent_dvd_of_monoidHom S.subtype S.subtype_injective).trans hG
    rw [virtualCharacters_eq_map_of_isPrimitiveRoot hζ hSexp] at hψ
    obtain ⟨ψ₀, hψ₀, rfl⟩ := AddSubgroup.mem_map.mp hψ
    refine AddSubgroup.mem_map.mpr
      ⟨Subgroup.indClassFun S ψ₀, indClassFun_mem_indVirtualCharacters hS hψ₀, ?_⟩
    rw [hcomp, hcomp, Subgroup.indClassFun_comp]
  · rw [AddSubgroup.map_le_iff_le_comap, indVirtualCharacters_le_iff]
    intro S hS ψ hψ
    rw [AddSubgroup.mem_comap, hcomp, ← Subgroup.indClassFun_comp, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_ofClass]
    exact indClassFun_mem_indVirtualCharacters hS
      ((algebraMap K L).comp_mem_virtualCharacters hψ)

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
  have hι (h : G → K) : ι h = algebraMap K (AlgebraicClosure K) ∘ h :=
    funext fun x ↦ by simp [ι, AddMonoidHom.compLeft_apply]
  have hιinj : Function.Injective ι := fun g₁ g₂ h ↦
    (algebraMap K (AlgebraicClosure K)).injective.comp_left (by rwa [hι, hι] at h)
  have hfL : ι f ∈ (indVirtualCharacters K G (fun E ↦ IsElementary E)).map ι := by
    rw [← indVirtualCharacters_eq_map_of_isPrimitiveRoot _ hζ hG,
      indVirtualCharacters_eq_virtualCharacters_isElementary, hι]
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

end TauCeti
