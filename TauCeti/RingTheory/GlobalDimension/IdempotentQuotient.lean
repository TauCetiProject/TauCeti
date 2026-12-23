/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.CategoryTheory.Abelian.GlobalDimension
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import TauCeti.Algebra.Category.ModuleCat.Generator
import TauCeti.Algebra.Homology.Ext.Coproduct
import TauCeti.Algebra.Homology.Ext.Presentation
import TauCeti.RingTheory.Ideal.Idempotent.Torsion
import TauCeti.CategoryTheory.Abelian.Projective.Dimension.Reflection

/-!
# Projective dimension over an idempotent quotient

For a left projective idempotent ideal `J`, restriction from `A ⧸ J` to `A` cannot decrease
projective dimension. The resolution of `A ⧸ J` by `J` and `A` gives the required vanishing of
positive Ext from the regular quotient module. Coproducts and dimension shifting then
handle arbitrary left modules, including infinitely generated ones.

This gives the quotient estimate used in the induction of V. Dlab and C. M. Ringel,
*Quasi-hereditary algebras*, Illinois J. Math. 33 (1989), 280–291, Theorem 2.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe u

namespace TwoSidedIdeal

variable {A : Type u} [Ring A] (J : TwoSidedIdeal A)

/-- All positive Ext groups from the regular quotient module to any quotient module
vanish over the original ring if the ideal is idempotent and projective on the left. -/
theorem ext_restrictScalars_quotient_eq_zero (hJ : IsIdempotentElem J.asIdeal)
    (hp : Module.Projective A J.asIdeal) (Y : ModuleCat.{u} (A ⧸ J)) (n : ℕ)
    (e : Ext.{u} ((ModuleCat.restrictScalars (Quotient.mkRingHom J)).obj
      (ModuleCat.of (A ⧸ J) (A ⧸ J)))
      ((ModuleCat.restrictScalars (Quotient.mkRingHom J)).obj Y) (n + 1)) : e = 0 := by
  let B := (ModuleCat.restrictScalars (Quotient.mkRingHom J)).obj
    (ModuleCat.of (A ⧸ J) (A ⧸ J))
  let b : B := (1 : A ⧸ J)
  let q : A →ₗ[A] B := LinearMap.toSpanSingleton A B b
  have hq (a : A) : q a = Quotient.mk J a := by
    simp only [q, LinearMap.toSpanSingleton_apply]
    rw [ModuleCat.restrictScalars.smul_def, Quotient.coe_mkRingHom]
    exact mul_one (Quotient.mk J a)
  have hex : Function.Exact J.asIdeal.subtype q := by
    intro a
    rw [hq]
    -- Restriction preserves the carrier and zero, so we can use the quotient kernel criterion.
    change Quotient.mk J a = (0 : A ⧸ J) ↔ _
    rw [Quotient.eq_zero_iff_mem]
    exact ⟨fun ha ↦ ⟨⟨a, ha⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.property⟩
  let S := ModuleCat.shortComplexOfCompEqZero J.asIdeal.subtype q hex.linearMap_comp_eq_zero
  have hs : S.ShortExact := ModuleCat.shortComplex_shortExact _ hex
    J.asIdeal.injective_subtype (show Function.Surjective q by
      rw [show ⇑q = Quotient.mk J from funext hq]
      exact Quotient.mk_surjective J)
  let N := (ModuleCat.restrictScalars (Quotient.mkRingHom J)).obj Y
  have : Projective S.X₂ := inferInstanceAs (Projective (ModuleCat.of A A))
  cases n with
  | zero =>
    obtain ⟨f, rfl⟩ := TauCeti.homBoundary_surjective ℤ hs N e
    have hN : Module.IsTorsionBySet A N (J.asIdeal : Set A) := by
      intro x a
      exact ModuleCat.restrictScalars.smul_eq_zero_of_map_eq_zero
        (f := Quotient.mkRingHom J) (M := Y) (r := a.val) (by
          rw [Quotient.coe_mkRingHom]
          exact Quotient.eq_zero_iff_mem.mpr a.property) x
    have hf : f = 0 := ModuleCat.hom_ext
      (J.asIdeal.linearMap_eq_zero_of_isIdempotentElem hJ hN f.hom)
    rw [hf, map_zero]
  | succ n =>
    have : Projective S.X₁ := inferInstanceAs (Projective (ModuleCat.of A J.asIdeal))
    exact hs.ext_X₃_eq_zero_of_ext_X₁_eq_zero (fun _ ↦ Ext.eq_zero_of_projective _) e

/-- Passing to the quotient by an idempotent left projective ideal cannot increase the
projective dimension of a module annihilated by that ideal. -/
theorem projectiveDimension_le_restrictScalars (hJ : IsIdempotentElem J.asIdeal)
    (hp : Module.Projective A J.asIdeal) (M : ModuleCat.{u} (A ⧸ J)) :
    projectiveDimension M ≤
      projectiveDimension ((ModuleCat.restrictScalars (Quotient.mkRingHom J)).obj M) := by
  let F := ModuleCat.restrictScalars.{u} (Quotient.mkRingHom J)
  have : F.Full := RingHom.full_restrictScalars _ (by
    rw [Quotient.coe_mkRingHom]
    exact Quotient.mk_surjective J)
  let G := ModuleCat.of (A ⧸ J) (A ⧸ J)
  have hG : IsSeparator G := ModuleCat.isSeparator_of_isGenerator G
  refine F.projectiveDimension_le_obj_of_exists_epi (fun X ↦ ?_) M
  refine ⟨_, Sigma.desc fun f : G ⟶ X ↦ f, (isSeparator_iff_epi G).mp hG X, ?_⟩
  intro Y n e
  have hc := isColimitCofanMkObjOfIsColimit F (fun _ : G ⟶ X ↦ G) _
    (coproductIsCoproduct _)
  apply (Ext.coproductAddEquiv hc (F.obj Y) (n + 1)).map_eq_zero_iff.mp
  exact funext fun _ ↦ J.ext_restrictScalars_quotient_eq_zero hJ hp Y n _

/-- The left global dimension of the quotient by a left projective idempotent ideal
is at most that of the original ring. In particular this applies at each heredity step. -/
theorem globalDimension_quotient_le (hJ : IsIdempotentElem J.asIdeal)
    (hp : Module.Projective A J.asIdeal) :
    globalDimension (ModuleCat.{u} (A ⧸ J)) ≤ globalDimension (ModuleCat.{u} A) :=
  (globalDimension_le_iff _ _).mpr fun M ↦
    (J.projectiveDimension_le_restrictScalars hJ hp M).trans
      (projectiveDimension_le_globalDimension _)

end TwoSidedIdeal
