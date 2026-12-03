/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Restrict
public import TauCeti.RepresentationTheory.OfMulAction.Hecke.Invariants
public import TauCeti.RepresentationTheory.Smooth.Invariants.Exact

/-!
# Invariants of smooth representations as modules over the Hecke algebra of a level

Let `G` be a topological group, `U` a subgroup whose double cosets are finite unions of left
cosets (`TauCeti.FiniteStabilizerOrbits G (G ⧸ U)`, for instance a compact open subgroup of a
locally profinite group), and `A` a commutative ring. The `U`-invariants of a smooth
representation are a right module over the Hecke algebra `H(G, U; A) = End_G(A[G ⧸ U])`, giving the
functor `TauCeti.SmoothRep.heckeInvariantsFunctor A U : SmoothRep A G ⥤ ModuleCat H(G, U; A)ᵐᵒᵖ`.
In the language of the convolution Hecke algebra this is `V ↦ e_U V`, a module over the corner
`e_U H(G, A) e_U`; here no Haar measure is used, so it is defined over every ring.

* It is left exact, and exact when `U` is compact of pro-order invertible in `A`
  (`TauCeti.HasUnitProOrder A U`), since after restricting scalars to `A` it is the functor of
  `U`-invariants (`TauCeti.SmoothRep.preservesFiniteColimits_invariantsFunctor`).
* When `U` is open, `A[G ⧸ U]` is smooth, hence so is `M ⊗_{H(G, U; A)} A[G ⧸ U]` for every right
  `H(G, U; A)`-module `M` (`TauCeti.HeckeAlgebraLevel.isSmooth_tensorRep`). The functor
  `M ↦ M ⊗_{H(G, U; A)} A[G ⧸ U]` is then left adjoint to `heckeInvariantsFunctor A U` on smooth
  representations (`TauCeti.SmoothRep.heckeTensorAdjunction`), restricting
  `TauCeti.HeckeAlgebraLevel.tensorAdjunction`.

## Main definitions

* `TauCeti.SmoothRep.heckeInvariantsFunctor A U`: the functor `V ↦ V^U` from smooth
  representations to right `H(G, U; A)`-modules.
* `TauCeti.SmoothRep.heckeTensorFunctor A hU`: for `U` open, the functor
  `M ↦ M ⊗_{H(G, U; A)} A[G ⧸ U]` into smooth representations.
* `TauCeti.SmoothRep.heckeTensorAdjunction A hU`: the adjunction
  `heckeTensorFunctor A hU ⊣ heckeInvariantsFunctor A U`.

## Main results

* `TauCeti.SmoothRep.preservesFiniteLimits_heckeInvariantsFunctor`: the functor is left exact.
* `TauCeti.SmoothRep.preservesFiniteColimits_heckeInvariantsFunctor`,
  `TauCeti.SmoothRep.preservesHomology_heckeInvariantsFunctor`: for `U` compact of invertible
  pro-order, it is exact.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §4.2, Lemma 7, p. 19.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §4.3, pp. 38–39.
-/

public section
noncomputable section

open CategoryTheory Limits Representation

universe w u v

namespace TauCeti

section TensorRep

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {U : Subgroup G} [FiniteStabilizerOrbits G (G ⧸ U)]

/-- For an open subgroup `U`, the representation `M ⊗_{H(G, U; A)} A[G ⧸ U]` is smooth: it is
spanned by the images of the maps `x ↦ m ⊗ x` out of the smooth representation `A[G ⧸ U]`. -/
theorem HeckeAlgebraLevel.isSmooth_tensorRep (hU : IsOpen (U : Set G)) (M : Type*)
    [AddCommGroup M] [Module A M] [Module (HeckeAlgebraLevel G U A)ᵐᵒᵖ M] :
    IsSmooth (tensorRep A U M) :=
  have : IsSmooth (ofMulAction A G (G ⧸ U)) :=
    isSmooth_ofMulAction_quotient (A := A) ⟨U, hU⟩
  isSmooth_of_iSup_range_eq_top (tmulIntertwiningMap (A := A) U)
    (iSup_range_tmulIntertwiningMap A U M)

end TensorRep

namespace SmoothRep

variable (A : Type u) [CommRing A] {G : Type v} [Group G] [TopologicalSpace G] (U : Subgroup G)
  [FiniteStabilizerOrbits G (G ⧸ U)]

/-- The functor `V ↦ V^U` from smooth representations to right `H(G, U; A)`-modules: the
inclusion into `Rep A G`, then `TauCeti.HeckeAlgebraLevel.invariantsFunctor`. -/
abbrev heckeInvariantsFunctor : SmoothRep.{w} A G ⥤ ModuleCat.{w} (HeckeAlgebraLevel G U A)ᵐᵒᵖ :=
  ι A G ⋙ HeckeAlgebraLevel.invariantsFunctor A U

/-- After restricting scalars to `A`, `heckeInvariantsFunctor A U` is the functor of
`U`-invariants. -/
private def heckeInvariantsFunctorCompRestrictScalarsIso :
    heckeInvariantsFunctor.{w} A U ⋙
        ModuleCat.restrictScalars (algebraMap A (HeckeAlgebraLevel G U A)ᵐᵒᵖ) ≅
      invariantsFunctor A U :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (ι A G) (HeckeAlgebraLevel.invariantsFunctorCompRestrictScalarsIso A U)

/-- **The invariants of a level are left exact** as a functor to right `H(G, U; A)`-modules. -/
instance preservesFiniteLimits_heckeInvariantsFunctor [SeparatelyContinuousMul G] :
    PreservesFiniteLimits (heckeInvariantsFunctor.{w} A U) :=
  have := preservesFiniteLimits_of_natIso (heckeInvariantsFunctorCompRestrictScalarsIso A U).symm
  have : PreservesFiniteLimits
      (ModuleCat.restrictScalars.{w} (algebraMap A (HeckeAlgebraLevel G U A)ᵐᵒᵖ)) :=
    ⟨fun _ _ _ ↦ ⟨fun {K} ↦ ModuleCat.preservesLimit_restrictScalars _ K⟩⟩
  preservesFiniteLimits_of_reflects_of_preserves _
    (ModuleCat.restrictScalars.{w} (algebraMap A (HeckeAlgebraLevel G U A)ᵐᵒᵖ))

section Adjunction

variable [SeparatelyContinuousMul G] {U}

attribute [local instance] ModuleCat.moduleOfAlgebra ModuleCat.isScalarTower_moduleOfAlgebra

/-- For an open subgroup `U`, the functor `M ↦ M ⊗_{H(G, U; A)} A[G ⧸ U]` from right
`H(G, U; A)`-modules to smooth representations: `TauCeti.HeckeAlgebraLevel.tensorFunctor`, whose
values are smooth (`TauCeti.HeckeAlgebraLevel.isSmooth_tensorRep`). -/
abbrev heckeTensorFunctor (hU : IsOpen (U : Set G)) :
    ModuleCat.{max u v w} (HeckeAlgebraLevel G U A)ᵐᵒᵖ ⥤ SmoothRep.{max u v w} A G :=
  (isSmoothProperty A G).lift (HeckeAlgebraLevel.tensorFunctor A U) fun M ↦
    HeckeAlgebraLevel.isSmooth_tensorRep hU M

/-- **`M ↦ M ⊗_{H(G, U; A)} A[G ⧸ U]` is left adjoint to `V ↦ V^U` on smooth representations**, for
an open subgroup `U`. This restricts `TauCeti.HeckeAlgebraLevel.tensorAdjunction` along the fully
faithful inclusion of smooth representations. -/
def heckeTensorAdjunction (hU : IsOpen (U : Set G)) :
    heckeTensorFunctor A hU ⊣ heckeInvariantsFunctor.{max u v w} A U :=
  (HeckeAlgebraLevel.tensorAdjunction A U).restrictFullyFaithful (Functor.FullyFaithful.id _)
    (ObjectProperty.fullyFaithfulι _) (Iso.refl _) (Iso.refl _)

/-- The hom-set bijection of `heckeTensorAdjunction A hU` sends a `G`-map `f` to
`m ↦ f(m ⊗ [U])` (`TauCeti.HeckeAlgebraLevel.tensorRepHomEquiv`). Not a simp lemma: `simp`
unfolds the abbreviation `heckeInvariantsFunctor` in the type of the left-hand side. -/
theorem heckeTensorAdjunction_homEquiv_apply_hom (hU : IsOpen (U : Set G))
    {M : ModuleCat.{max u v w} (HeckeAlgebraLevel G U A)ᵐᵒᵖ} {V : SmoothRep.{max u v w} A G}
    (f : (heckeTensorFunctor A hU).obj M ⟶ V) :
    ((heckeTensorAdjunction A hU).homEquiv M V f).hom =
      HeckeAlgebraLevel.tensorRepHomEquiv V.obj.ρ f.hom.hom := by
  simp only [heckeTensorAdjunction, Adjunction.restrictFullyFaithful,
    Adjunction.mkOfHomEquiv_homEquiv]
  exact HeckeAlgebraLevel.tensorAdjunction_homEquiv_apply_hom A U f.hom

end Adjunction

variable [SeparatelyContinuousMul G] [CompactSpace U]

/-- **The invariants of a level are right exact** as a functor to right `H(G, U; A)`-modules, for
`U` compact of pro-order invertible in `A`. -/
theorem preservesFiniteColimits_heckeInvariantsFunctor (hU : HasUnitProOrder A U) :
    PreservesFiniteColimits (heckeInvariantsFunctor.{w} A U) :=
  have := preservesFiniteColimits_invariantsFunctor.{w} U hU
  have := preservesFiniteColimits_of_natIso (heckeInvariantsFunctorCompRestrictScalarsIso A U).symm
  have : PreservesFiniteColimits
      (ModuleCat.restrictScalars.{w} (algebraMap A (HeckeAlgebraLevel G U A)ᵐᵒᵖ)) :=
    ⟨fun _ _ _ ↦ ⟨fun {K} ↦ ModuleCat.preservesColimit_restrictScalars _ K⟩⟩
  preservesFiniteColimits_of_reflects_of_preserves _
    (ModuleCat.restrictScalars.{w} (algebraMap A (HeckeAlgebraLevel G U A)ᵐᵒᵖ))

/-- **The invariants of a level are exact** as a functor to right `H(G, U; A)`-modules, for `U`
compact of pro-order invertible in `A`: they preserve homology. -/
theorem preservesHomology_heckeInvariantsFunctor (hU : HasUnitProOrder A U) :
    (heckeInvariantsFunctor.{w} A U).PreservesHomology :=
  have := preservesFiniteColimits_heckeInvariantsFunctor.{w} A U hU
  Functor.preservesHomology_of_preservesEpis_and_kernels _

end SmoothRep

end TauCeti
