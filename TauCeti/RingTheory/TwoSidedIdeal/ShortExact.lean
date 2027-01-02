/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.RingTheory.TwoSidedIdeal.Small

/-!
# The short exact sequence of a two-sided ideal

The sequence `0 → J → A → A ⧸ J → 0` can be formed in any module universe in which
`A` is small. Its last term is the regular quotient module restricted to `A`.
-/

public section

open CategoryTheory

universe v u

namespace TwoSidedIdeal

/-- In any universe in which the ring is small, the restricted regular quotient module
is the cokernel of an inclusion of the ideal into the regular module. -/
theorem exists_shortExact_quotient {A : Type u} [Ring A] [Small.{v} A] (J : TwoSidedIdeal A) :
    ∃ (i : ModuleCat.of A (Shrink.{v} J.asIdeal) ⟶ ModuleCat.of A (Shrink.{v} A))
      (q : ModuleCat.of A (Shrink.{v} A) ⟶ (ModuleCat.restrictScalars (Quotient.mkRingHom J)).obj
        (ModuleCat.of (A ⧸ J) (Shrink.{v} (A ⧸ J)))) (h : i ≫ q = 0),
      (ShortComplex.mk i q h).ShortExact := by
  let B := (ModuleCat.restrictScalars (Quotient.mkRingHom J)).obj
    (ModuleCat.of (A ⧸ J) (Shrink.{v} (A ⧸ J)))
  -- The two-sided quotient and the quotient by the underlying left ideal have the
  -- same carrier. Multiplication by the class of a representative gives the A-action.
  have hsmul (a : A) (z : A ⧸ J.asIdeal) : Ideal.Quotient.mk J.asIdeal a * z = a • z := by
    obtain ⟨x, rfl⟩ := J.asIdeal.mkQ_surjective z
    rfl
  -- Restricting scalars keeps the carrier, so the shrinking equivalence still applies.
  let e := Shrink.linearEquiv.{v} (A ⧸ J) (A ⧸ J)
  let eB : B ≃ₗ[A] (A ⧸ J.asIdeal) :=
    { e.toAddEquiv with
      map_smul' := fun a x ↦ by
        rw [ModuleCat.restrictScalars.smul_def (Quotient.mkRingHom J)]
        refine (map_smul e (Quotient.mkRingHom J a) x).trans ?_
        rw [smul_eq_mul, Quotient.coe_mkRingHom, ← Quotient.idealQuotientMk_asIdeal_eq_mk]
        exact hsmul a (e x) }
  let j := Shrink.linearEquiv.{v} A J.asIdeal
  let a := Shrink.linearEquiv.{v} A A
  have hex := LinearMap.exact_subtype_mkQ J.asIdeal
  let S := ModuleCat.shortComplexOfConj j a eB _ _ hex.linearMap_comp_eq_zero
  exact ⟨S.f, S.g, S.zero, ModuleCat.shortComplexOfConj_shortExact j a eB _ _ hex
    J.asIdeal.injective_subtype J.asIdeal.mkQ_surjective⟩

end TwoSidedIdeal
