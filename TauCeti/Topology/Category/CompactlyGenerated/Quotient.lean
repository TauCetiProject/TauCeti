/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Category.TopCat.EffectiveEpi
public import TauCeti.Topology.Category.CompactlyGenerated.CartesianClosed
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import TauCeti.CategoryTheory.Limits.Preserves.Shapes.RegularEpi

/-!
# Quotient maps and convenient products

In compactly generated spaces, effective epimorphisms are precisely the quotient maps.
Since taking a convenient product preserves coequalizers in each variable, the product of
two quotient maps is again a quotient map for the convenient product topologies. A continuous
map on representatives thus descends whenever it is constant on the fibres of the product map.

The characterization follows Mathlib's `TopCat.effectiveEpi_iff_isQuotientMap`. For preservation
of quotients by convenient products see C. Rezk, *Compactly generated spaces*, Proposition 9.2.
-/

public section

open CategoryTheory Limits MonoidalCategory Topology

universe u w

namespace CompactlyGenerated

variable {X Y : CompactlyGenerated.{u, w}}

/-- A morphism of compactly generated spaces is an effective epimorphism exactly when its
underlying map is a quotient map. -/
theorem effectiveEpi_iff_isQuotientMap (q : X ⟶ Y) : EffectiveEpi q ↔ IsQuotientMap q := by
  constructor
  · intro h
    exact (TopCat.effectiveEpi_iff_isQuotientMap (compactlyGeneratedToTop.map q)).1 inferInstance
  · intro hq
    have factors {Z : CompactlyGenerated.{u, w}} (e : X ⟶ Z)
        (h : ∀ {T} (a b : T ⟶ X), a ≫ q = b ≫ q → a ≫ e = b ≫ e) :
        Function.FactorsThrough e q := by
      intro a b hab
      let point (x : X) : X ⟶ X := ofHom (ContinuousMap.const X x)
      exact ConcreteCategory.congr_hom (h (point a) (point b)
        (ConcreteCategory.hom_ext _ _ fun _ ↦ hab)) a
    refine ⟨⟨{
      desc := fun e h ↦ ofHom (hq.lift e.hom.hom (factors e h))
      fac := fun e h ↦ ?_
      uniq := fun e h m hm ↦ ?_ }⟩⟩
    · exact ConcreteCategory.hom_ext _ _ (DFunLike.congr_fun (hq.lift_comp _ (factors e h)))
    · refine ConcreteCategory.hom_ext _ _ (hq.surjective.forall.mpr fun x ↦ ?_)
      exact (ConcreteCategory.congr_hom hm x).trans
        (DFunLike.congr_fun (hq.lift_comp _ (factors e h)) x).symm

end CompactlyGenerated

namespace Topology.IsQuotientMap

open CompactlyGenerated

variable {X Y X' Y' : CompactlyGenerated.{u, w}}

/-- Taking a convenient product with a fixed left factor preserves quotient maps. -/
theorem whiskerLeft {q : X' ⟶ Y'} (hq : IsQuotientMap q) (X : CompactlyGenerated.{u, w}) :
    IsQuotientMap (X ◁ q) := by
  have := (effectiveEpi_iff_isQuotientMap q).2 hq
  exact (effectiveEpi_iff_isQuotientMap _).1
    (inferInstanceAs (EffectiveEpi ((tensorLeft X).map q)))

/-- Taking a convenient product with a fixed right factor preserves quotient maps. -/
theorem whiskerRight {q : X ⟶ Y} (hq : IsQuotientMap q)
    (X' : CompactlyGenerated.{u, w}) : IsQuotientMap (q ▷ X') := by
  have := (effectiveEpi_iff_isQuotientMap q).2 hq
  exact (effectiveEpi_iff_isQuotientMap _).1
    (inferInstanceAs (EffectiveEpi ((tensorRight X').map q)))

/-- The product of two quotient maps, formed with the convenient product topologies on source
and target, is a quotient map. -/
theorem tensorHom {f : X ⟶ Y} {g : X' ⟶ Y'}
    (hf : IsQuotientMap f) (hg : IsQuotientMap g) : IsQuotientMap (f ⊗ₘ g) := by
  rw [tensorHom_def]
  exact (hg.whiskerLeft Y).comp (hf.whiskerRight X')

end Topology.IsQuotientMap
