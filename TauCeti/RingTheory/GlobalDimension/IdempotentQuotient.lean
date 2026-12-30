/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Projective.ChangeOfRings
public import TauCeti.CategoryTheory.Abelian.GlobalDimension
public import TauCeti.RingTheory.TwoSidedIdeal.Small
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.Homology.Ext.Presentation
import TauCeti.Algebra.Module.Torsion.Vanishing
import TauCeti.RingTheory.Ideal.Operations

/-!
# Projective dimension over an idempotent quotient

For a left projective idempotent ideal `J`, restriction from `A ⧸ J` to `A` cannot decrease
projective dimension. The resolution of `A ⧸ J` by `J` and `A` gives the required vanishing of
positive Ext from the regular quotient module. Coproducts and dimension shifting then
handle arbitrary left modules, including infinitely generated ones. The resolution
uses `Shrink` to represent the ideal, ring and quotient in the module universe.

This gives the quotient estimate used in the induction of V. Dlab and C. M. Ringel,
*Quasi-hereditary algebras*, Illinois J. Math. 33 (1989), 280–291, Theorem 2.
-/

public section

open CategoryTheory CategoryTheory.Abelian

universe v u

namespace TwoSidedIdeal

variable {A : Type u} [Ring A] [Small.{v} A] (J : TwoSidedIdeal A)

/-- All positive Ext groups from the regular quotient module to any quotient module
vanish over the original ring if the ideal is idempotent and projective on the left. -/
theorem ext_restrictScalars_quotient_eq_zero (hJ : IsIdempotentElem J.asIdeal)
    (hp : Module.Projective A J.asIdeal) (Y : ModuleCat.{v} (A ⧸ J)) (n : ℕ)
    (e : Ext.{v} ((ModuleCat.restrictScalars (Quotient.mkRingHom J)).obj
      (ModuleCat.of (A ⧸ J) (Shrink.{v} (A ⧸ J))))
      ((ModuleCat.restrictScalars (Quotient.mkRingHom J)).obj Y) (n + 1)) : e = 0 := by
  let B := (ModuleCat.restrictScalars (Quotient.mkRingHom J)).obj
    (ModuleCat.of (A ⧸ J) (Shrink.{v} (A ⧸ J)))
  let eB := (Shrink.linearEquiv.{v} (A ⧸ J) (A ⧸ J)).symm
  let q : A →ₗ[A] B := LinearMap.toSpanSingleton A B (eB 1)
  have hq (a : A) : q a = eB (Quotient.mk J a) := by
    rw [show q a = a • (show B from eB 1) from LinearMap.toSpanSingleton_apply A B _ _,
      ModuleCat.restrictScalars.smul_def (Quotient.mkRingHom J), Quotient.coe_mkRingHom]
    exact (map_smul eB (Quotient.mk J a) 1).symm.trans (congrArg eB (mul_one _))
  have hex : Function.Exact J.asIdeal.subtype q := by
    intro a
    rw [hq]
    -- Restriction preserves zero in the transported regular module.
    change eB (Quotient.mk J a) = 0 ↔ _
    rw [map_eq_zero_iff eB eB.injective, Quotient.eq_zero_iff_mem]
    exact ⟨fun ha ↦ ⟨⟨a, ha⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.property⟩
  have hsurj : Function.Surjective q := by
    rw [show ⇑q = eB ∘ Quotient.mk J from funext hq]
    exact eB.surjective.comp (Quotient.mk_surjective J)
  let a := Shrink.linearEquiv.{v} A A
  let j := Shrink.linearEquiv.{v} A J.asIdeal
  let i := a.symm.toLinearMap ∘ₗ J.asIdeal.subtype ∘ₗ j.toLinearMap
  have he : Function.Exact i (q ∘ₗ a.toLinearMap) :=
    (LinearEquiv.conj_symm_exact_iff_exact _ _ a).mpr
      (LinearEquiv.precomp_exact_iff_exact.mpr hex)
  let S := ModuleCat.shortComplexOfCompEqZero i _ he.linearMap_comp_eq_zero
  have hs : S.ShortExact := ModuleCat.shortComplex_shortExact _ he
    (a.symm.injective.comp (J.asIdeal.injective_subtype.comp j.injective))
    (hsurj.comp a.surjective)
  let N := (ModuleCat.restrictScalars (Quotient.mkRingHom J)).obj Y
  have : Projective S.X₂ := inferInstanceAs (Projective (ModuleCat.of A (Shrink.{v} A)))
  cases n with
  | zero =>
    obtain ⟨f, rfl⟩ := TauCeti.homBoundary_surjective ℤ hs N e
    have hN : Module.IsTorsionBySet A N (J.asIdeal : Set A) := by
      intro x a
      exact ModuleCat.restrictScalars.smul_eq_zero_of_map_eq_zero
        (f := Quotient.mkRingHom J) (M := Y) (r := a.val) (by
          rw [Quotient.coe_mkRingHom]
          exact Quotient.eq_zero_iff_mem.mpr a.property) x
    have hz := LinearMap.eq_zero_of_smul_top_eq_top_of_isTorsionBySet
      (Ideal.smul_top_eq_top_of_isIdempotentElem hJ) hN
      (f.hom.comp j.symm.toLinearMap)
    have hf : f = 0 := by
      ext x
      simpa using LinearMap.congr_fun hz (j x)
    rw [hf, map_zero]
  | succ n =>
    have : Projective S.X₁ := inferInstanceAs (Projective (ModuleCat.of A (Shrink.{v} J.asIdeal)))
    exact hs.ext_X₃_eq_zero_of_ext_X₁_eq_zero (fun _ ↦ Ext.eq_zero_of_projective _) e

/-- Passing to the quotient by an idempotent left projective ideal cannot increase the
projective dimension of a module annihilated by that ideal. -/
theorem projectiveDimension_le_restrictScalars (hJ : IsIdempotentElem J.asIdeal)
    (hp : Module.Projective A J.asIdeal) (M : ModuleCat.{v} (A ⧸ J)) :
    projectiveDimension M ≤
      projectiveDimension ((ModuleCat.restrictScalars (Quotient.mkRingHom J)).obj M) := by
  have : (ModuleCat.restrictScalars.{v} (Quotient.mkRingHom J)).Full := by
    apply RingHom.full_restrictScalars
    rw [Quotient.coe_mkRingHom]
    exact Quotient.mk_surjective J
  exact ModuleCat.projectiveDimension_le_restrictScalars_of_ext_eq_zero
    (Quotient.mkRingHom J) (J.ext_restrictScalars_quotient_eq_zero hJ hp) M

/-- The left global dimension of the quotient by a left projective idempotent ideal
is at most that of the original ring. In particular this applies at each heredity step. -/
theorem globalDimension_quotient_le (hJ : IsIdempotentElem J.asIdeal)
    (hp : Module.Projective A J.asIdeal) :
    globalDimension (ModuleCat.{v} (A ⧸ J)) ≤ globalDimension (ModuleCat.{v} A) :=
  (globalDimension_le_iff _ _).mpr fun M ↦
    (J.projectiveDimension_le_restrictScalars hJ hp M).trans
      (projectiveDimension_le_globalDimension _)

end TwoSidedIdeal
