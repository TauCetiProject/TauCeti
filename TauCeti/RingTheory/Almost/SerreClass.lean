/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Abelian.SerreClass.MorphismProperty
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.Homology.ShortComplex.SerreClass
public import TauCeti.Algebra.Category.ModuleCat.Annihilated
public import TauCeti.RingTheory.Almost.BasicSetup

/-!
# The Serre class of almost zero modules

For a basic setup `(V, m)`, the almost zero `V`-modules, those killed by the idempotent ideal `m`,
form a Serre class of the abelian category `ModuleCat V`: they contain `0` and are closed under
submodules, quotients and extensions. Closure under extensions is where `m * m = m` enters; the
flatness of `m ⊗[V] m` is not used. The category of almost `V`-modules is the Serre quotient of
`ModuleCat V` by this class, that is, its localization at the morphism property
`S.almostZero.isoModSerre` of morphisms whose categorical kernel and cokernel are almost zero.

This file registers the Serre class and identifies `S.almostZero.isoModSerre` with the almost
isomorphisms of `TauCeti.Almost.BasicSetup.IsAlmostIso`, which are defined through the
module-theoretic kernel and cokernel. For the classical setup `(V, V)` these morphisms are exactly
the isomorphisms, so the Serre quotient changes nothing, and for the zero setup `(V, 0)` every
morphism is one.

## Main results

* `TauCeti.Almost.BasicSetup.almostZero_isSerreClass`: almost zero modules form a Serre class.
* `TauCeti.Almost.BasicSetup.isAlmostZero_shortComplex_homology_iff` and
  `TauCeti.Almost.BasicSetup.isAlmostZero_homology_iff`: the homology of a short complex, or of a
  complex in one degree, is almost zero iff the ideal of the setup multiplies the cycles into the
  boundaries.
* `TauCeti.Almost.BasicSetup.isAlmostIso_iff_isoModSerre`: a morphism of `V`-modules is an almost
  isomorphism iff it is an isomorphism modulo almost zero modules.
* `TauCeti.Almost.BasicSetup.isAlmostIso_homologyMap`: an almost epimorphism, an almost
  isomorphism and an almost monomorphism in three consecutive degrees give an almost
  isomorphism on homology. `TauCeti.Almost.BasicSetup.isAlmostIso_homologyMap_of_piMap`
  applies this to coordinatewise comparisons of products.
* `TauCeti.Almost.BasicSetup.isoModSerre_isInvertedBy_iff`: an exact functor out of `ModuleCat V`
  inverts the almost isomorphisms iff it kills the almost zero modules.
* `TauCeti.Almost.BasicSetup.isoModSerre_classical` and
  `TauCeti.Almost.BasicSetup.isoModSerre_zero`: the isomorphisms modulo almost zero modules for
  the classical and the zero setups.

## References

* O. Gabber, L. Ramero, *Almost ring theory*, Lecture Notes in Mathematics 1800, §2.2, (2.2.2).
* P. Scholze, *Perfectoid spaces*, Publ. Math. IHÉS 116 (2012), §4, Lemma 4.2.
-/

public section

universe u v w

open CategoryTheory

namespace TauCeti.Almost.BasicSetup

variable {V : Type u} [CommRing V] (S : BasicSetup V)

/-- **Almost zero modules form a Serre class** of `ModuleCat V` (Gabber–Ramero (2.2.2), Scholze,
*Perfectoid spaces*, Lemma 4.2). The category of almost `V`-modules is the Serre quotient of
`ModuleCat V` by this class. -/
instance almostZero_isSerreClass :
    (S.almostZero : ObjectProperty (ModuleCat.{v} V)).IsSerreClass := by
  have : (S.almostZero : ObjectProperty (ModuleCat.{v} V)) =
      fun M : ModuleCat.{v} V ↦ Module.IsTorsionBySet V M (S.ideal : Set V) :=
    funext fun M ↦ propext ((S.almostZero_iff M).trans isAlmostZero_iff_isTorsionBySet)
  rw [this]
  exact S.ideal.isSerreClass_isTorsionBySet S.isIdempotentElem

/-- **A morphism of `V`-modules is an almost isomorphism iff it is an isomorphism modulo almost
zero modules**, that is, iff it is inverted by the Serre quotient by almost zero modules. -/
theorem isAlmostIso_iff_isoModSerre {M N : ModuleCat.{v} V} (f : M ⟶ N) :
    S.IsAlmostIso f.hom ↔ S.almostZero.isoModSerre f := by
  rw [ObjectProperty.isoModSerre_iff, ObjectProperty.monoModSerre_iff,
    ObjectProperty.epiModSerre_iff, S.almostZero.prop_iff_of_iso (ModuleCat.kernelIsoKer f),
    S.almostZero.prop_iff_of_iso (ModuleCat.cokernelIsoRangeQuotient f), almostZero_iff,
    almostZero_iff]
  exact isAlmostIso_iff

/-- For the classical setup, the isomorphisms modulo almost zero modules are exactly the
isomorphisms of `V`-modules. -/
@[simp]
theorem isoModSerre_classical :
    (classical V).almostZero.isoModSerre = MorphismProperty.isomorphisms (ModuleCat.{v} V) := by
  ext M N f
  rw [← isAlmostIso_iff_isoModSerre, isAlmostIso_classical_iff,
    MorphismProperty.isomorphisms.iff, ConcreteCategory.isIso_iff_bijective]

/-- For the zero setup, every morphism of `V`-modules is an isomorphism modulo almost zero
modules. -/
@[simp]
theorem isoModSerre_zero :
    (zero V).almostZero.isoModSerre = (⊤ : MorphismProperty (ModuleCat.{v} V)) := by
  ext M N f
  simpa only [MorphismProperty.top_apply, iff_true] using
    (isAlmostIso_iff_isoModSerre _ f).mp (isAlmostIso_zero f.hom)

/-- An exact functor from `V`-modules to an abelian category inverts the almost isomorphisms iff
it kills the almost zero modules. -/
theorem isoModSerre_isInvertedBy_iff {D : Type*} [Category* D] [Abelian D]
    (F : ModuleCat.{v} V ⥤ D) [Limits.PreservesFiniteLimits F] [Limits.PreservesFiniteColimits F] :
    S.almostZero.isoModSerre.IsInvertedBy F ↔
      ∀ M : ModuleCat.{v} V, S.IsAlmostZero M → Limits.IsZero (F.obj M) := by
  rw [ObjectProperty.isoModSerre_isInvertedBy_iff]
  exact forall_congr' fun M ↦ imp_congr (S.almostZero_iff M) Iff.rfl

variable {ι : Type*} {c : ComplexShape ι}

/-- The homology of a short complex of modules is almost zero iff the ideal of the setup multiplies
the cycles into the boundaries. -/
theorem isAlmostZero_shortComplex_homology_iff (T : ShortComplex (ModuleCat.{v} V)) :
    S.IsAlmostZero T.homology ↔
      S.ideal • LinearMap.ker T.g.hom ≤ LinearMap.range T.f.hom :=
  S.isAlmostZero_iff_le_annihilator.trans (T.le_annihilator_homology_iff S.ideal)

/-- The homology in degree `i` of a complex of modules is almost zero iff the ideal of the setup
multiplies the cycles into the boundaries. -/
theorem isAlmostZero_homology_iff (K : HomologicalComplex (ModuleCat.{v} V) c) (i : ι) :
    S.IsAlmostZero (K.homology i) ↔
      S.ideal • LinearMap.ker (K.d i (c.next i)).hom ≤
        LinearMap.range (K.d (c.prev i) i).hom :=
  S.isAlmostZero_iff_le_annihilator.trans (K.le_annihilator_homology_iff S.ideal i)

/-- An almost epimorphism at the previous degree, an almost isomorphism at `i` and an
almost monomorphism at the next degree induce an almost isomorphism on homology at `i`. -/
theorem isAlmostIso_homologyMap
    {K L : HomologicalComplex (ModuleCat.{v} V) c} (f : K ⟶ L) (i : ι)
    (hprev : S.IsAlmostZero (L.X (c.prev i) ⧸ LinearMap.range (f.f (c.prev i)).hom))
    (hi : S.IsAlmostIso (f.f i).hom)
    (hnext : S.IsAlmostZero (LinearMap.ker (f.f (c.next i)).hom)) :
    S.IsAlmostIso (HomologicalComplex.homologyMap f i).hom := by
  rw [S.isAlmostIso_iff_isoModSerre]
  refine S.almostZero.isoModSerre_homologyMap
    ((HomologicalComplex.shortComplexFunctor (ModuleCat.{v} V) c i).map f) ?_
    ((S.isAlmostIso_iff_isoModSerre _).mp hi) ?_
  · apply (S.almostZero.epiModSerre_iff (f.f (c.prev i))).mpr
    rw [S.almostZero.prop_iff_of_iso (ModuleCat.cokernelIsoRangeQuotient _), S.almostZero_iff]
    exact hprev
  · apply (S.almostZero.monoModSerre_iff (f.f (c.next i))).mpr
    rw [S.almostZero.prop_iff_of_iso (ModuleCat.kernelIsoKer _), S.almostZero_iff]
    exact hnext

/-- A comparison of complexes that acts coordinatewise by almost isomorphisms in product
presentations induces an almost isomorphism on homology. The index set can change with the
degree, as for the products of sections on intersections in a Čech complex. -/
theorem isAlmostIso_homologyMap_of_piMap
    {K L : HomologicalComplex (ModuleCat.{max v w} V) c} (f : K ⟶ L) (i : ι)
    {J : ι → Type w} {M N : ∀ j, J j → ModuleCat.{v} V}
    (eK : ∀ j, ModuleCat.of V (∀ a, M j a) ≅ K.X j)
    (eL : ∀ j, ModuleCat.of V (∀ a, N j a) ≅ L.X j)
    (g : ∀ j a, M j a →ₗ[V] N j a)
    (comm : ∀ j, (eK j).hom ≫ f.f j = ModuleCat.ofHom (LinearMap.piMap (g j)) ≫ (eL j).hom)
    (hg : ∀ j a, S.IsAlmostIso (g j a)) :
    S.IsAlmostIso (HomologicalComplex.homologyMap f i).hom := by
  have h (j : ι) : S.IsAlmostIso (f.f j).hom := by
    rw [S.isAlmostIso_iff_isoModSerre,
      ← S.almostZero.isoModSerre.cancel_left_of_respectsIso (eK j).hom (f.f j), comm j]
    rw [S.almostZero.isoModSerre.cancel_right_of_respectsIso
      (ModuleCat.ofHom (LinearMap.piMap (g j))) (eL j).hom,
      ← S.isAlmostIso_iff_isoModSerre, ModuleCat.hom_ofHom]
    exact isAlmostIso_piMap (hg j)
  exact S.isAlmostIso_homologyMap f i (isAlmostIso_iff.mp (h (c.prev i))).2 (h i)
    (isAlmostIso_iff.mp (h (c.next i))).1

end TauCeti.Almost.BasicSetup
