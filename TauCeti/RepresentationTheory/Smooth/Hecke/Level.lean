/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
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
* `TauCeti.SmoothRep.heckeInvariantsFunctorCompRestrictScalarsIso A U`: after restricting scalars
  to `A`, it is the functor of `U`-invariants.
* `TauCeti.SmoothRep.heckeTensorFunctor A hU`: for `U` open, the functor
  `M ↦ M ⊗_{H(G, U; A)} A[G ⧸ U]` into smooth representations.
* `TauCeti.SmoothRep.heckeTensorAdjunction A hU`: the adjunction
  `heckeTensorFunctor A hU ⊣ heckeInvariantsFunctor A U`, with unit `m ↦ m ⊗ [U]`
  (`TauCeti.SmoothRep.heckeTensorAdjunction_unit_app_hom_apply`) and counit `v ⊗ x ↦ φ_v(x)`
  (`TauCeti.SmoothRep.heckeTensorAdjunction_counit_app_hom_tmul`).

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
@[expose] def heckeInvariantsFunctor :
    SmoothRep.{w} A G ⥤ ModuleCat.{w} (HeckeAlgebraLevel G U A)ᵐᵒᵖ :=
  ι A G ⋙ HeckeAlgebraLevel.invariantsFunctor A U

variable {A U} in
/-- The object `(heckeInvariantsFunctor A U).obj V` is `V^U` with the right action of
`H(G, U; A)`. -/
theorem heckeInvariantsFunctor_obj (V : SmoothRep.{w} A G) :
    (heckeInvariantsFunctor A U).obj V = ModuleCat.of _ (invariants (V.obj.ρ.comp U.subtype)) :=
  (rfl)

variable {A U} in
/-- The map induced by `heckeInvariantsFunctor A U` is
`TauCeti.HeckeAlgebraLevel.invariantsMap U`, the restriction to `U`-invariants. -/
@[simp]
theorem heckeInvariantsFunctor_map_hom {V W : SmoothRep.{w} A G} (f : V ⟶ W) :
    ((heckeInvariantsFunctor A U).map f).hom = HeckeAlgebraLevel.invariantsMap U f.hom.hom :=
  (rfl)

/-- After restricting scalars to `A`, `heckeInvariantsFunctor A U` is the functor of
`U`-invariants. -/
def heckeInvariantsFunctorCompRestrictScalarsIso :
    heckeInvariantsFunctor.{w} A U ⋙
        ModuleCat.restrictScalars (algebraMap A (HeckeAlgebraLevel G U A)ᵐᵒᵖ) ≅
      invariantsFunctor A U :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (ι A G) (HeckeAlgebraLevel.invariantsFunctorCompRestrictScalarsIso A U)

/-- **The invariants of a level are left exact** as a functor to right `H(G, U; A)`-modules. -/
instance preservesFiniteLimits_heckeInvariantsFunctor [SeparatelyContinuousMul G] :
    PreservesFiniteLimits (heckeInvariantsFunctor.{w} A U) :=
  have := preservesFiniteLimits_of_natIso (heckeInvariantsFunctorCompRestrictScalarsIso A U).symm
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
`m ↦ f(m ⊗ [U])` (`TauCeti.HeckeAlgebraLevel.tensorRepHomEquiv`). -/
@[simp]
theorem heckeTensorAdjunction_homEquiv_apply_hom (hU : IsOpen (U : Set G))
    {M : ModuleCat.{max u v w} (HeckeAlgebraLevel G U A)ᵐᵒᵖ} {V : SmoothRep.{max u v w} A G}
    (f : (heckeTensorFunctor A hU).obj M ⟶ V) :
    ((heckeTensorAdjunction A hU).homEquiv M V f).hom =
      HeckeAlgebraLevel.tensorRepHomEquiv V.obj.ρ f.hom.hom := by
  rw [heckeTensorAdjunction]
  unfold heckeInvariantsFunctor
  rw [Adjunction.restrictFullyFaithful_homEquiv_apply,
    ← HeckeAlgebraLevel.tensorAdjunction_homEquiv_apply_hom A U f.hom, Adjunction.homEquiv_unit]
  simp

/-- The inverse hom-set bijection of `heckeTensorAdjunction A hU` is the inverse of
`TauCeti.HeckeAlgebraLevel.tensorRepHomEquiv`. -/
@[simp]
theorem heckeTensorAdjunction_homEquiv_symm_apply_hom (hU : IsOpen (U : Set G))
    {M : ModuleCat.{max u v w} (HeckeAlgebraLevel G U A)ᵐᵒᵖ} {V : SmoothRep.{max u v w} A G}
    (ψ : M ⟶ (heckeInvariantsFunctor A U).obj V) :
    (((heckeTensorAdjunction A hU).homEquiv M V).symm ψ).hom.hom =
      (HeckeAlgebraLevel.tensorRepHomEquiv V.obj.ρ).symm ψ.hom :=
  (HeckeAlgebraLevel.tensorRepHomEquiv V.obj.ρ).eq_symm_apply.2 <|
    (heckeTensorAdjunction_homEquiv_apply_hom A hU _).symm.trans
      (congrArg ModuleCat.Hom.hom (Equiv.apply_symm_apply _ ψ))

/-- The unit of `heckeTensorAdjunction A hU` sends `m` to the `U`-invariant vector `m ⊗ [U]`,
where `[U]` is the basis vector of the coset `U`. -/
@[simp]
theorem heckeTensorAdjunction_unit_app_hom_apply (hU : IsOpen (U : Set G))
    (M : ModuleCat.{max u v w} (HeckeAlgebraLevel G U A)ᵐᵒᵖ) (m : M) :
    Subtype.val (p := (· ∈ invariants (((heckeTensorFunctor A hU).obj M).obj.ρ.comp U.subtype)))
        (DFunLike.coe (F := M →ₗ[(HeckeAlgebraLevel G U A)ᵐᵒᵖ]
          (heckeInvariantsFunctor A U).obj ((heckeTensorFunctor A hU).obj M))
          ((heckeTensorAdjunction A hU).unit.app M).hom m) =
      BalancedTensorProduct.tmul A (HeckeAlgebraLevel G U A) m
        (MonoidAlgebra.single ((1 : G) : G ⧸ U) (1 : A)) := by
  rw [← Adjunction.homEquiv_id]
  exact (congrArg Subtype.val (LinearMap.congr_fun
    (heckeTensorAdjunction_homEquiv_apply_hom A hU (𝟙 _)) m)).trans
      (HeckeAlgebraLevel.coe_tensorRepHomEquiv_apply _ _ _)

/-- The counit of `heckeTensorAdjunction A hU` sends `v ⊗ x` to `φ_v(x)`, where
`φ_v : A[G ⧸ U] → V` is the intertwining map sending the coset `g U` to `ρ g v`. Not a simp
lemma: `simp` rewrites the composite functors in the type of the left-hand side, after which it no
longer applies. -/
theorem heckeTensorAdjunction_counit_app_hom_tmul (hU : IsOpen (U : Set G))
    (V : SmoothRep.{max u v w} A G) (v : (heckeInvariantsFunctor A U).obj V)
    (x : MonoidAlgebra A (G ⧸ U)) :
    ((heckeTensorAdjunction A hU).counit.app V).hom.hom (BalancedTensorProduct.tmul A _ v x) =
      (V.obj.ρ.ofMulActionQuotientMapEquiv U).symm v x := by
  rw [← Adjunction.homEquiv_symm_id]
  exact (DFunLike.congr_fun (heckeTensorAdjunction_homEquiv_symm_apply_hom A hU (𝟙 _)) _).trans
    (HeckeAlgebraLevel.tensorRepHomEquiv_symm_apply_tmul _ _ _ _)

/-- The counit of `heckeTensorAdjunction A hU` sends `v ⊗ [U]` to `v`, where `[U]` is the basis
vector of the coset `U`. Not a simp lemma, for the same reason as
`TauCeti.SmoothRep.heckeTensorAdjunction_counit_app_hom_tmul`. -/
theorem heckeTensorAdjunction_counit_app_hom_tmul_single_one (hU : IsOpen (U : Set G))
    {V : SmoothRep.{max u v w} A G} (v : (heckeInvariantsFunctor A U).obj V) :
    ((heckeTensorAdjunction A hU).counit.app V).hom.hom
        (BalancedTensorProduct.tmul A _ v (MonoidAlgebra.single ((1 : G) : G ⧸ U) 1)) =
      Subtype.val (p := (· ∈ invariants (V.obj.ρ.comp U.subtype))) v :=
  (heckeTensorAdjunction_counit_app_hom_tmul A hU V v _).trans <|
    (ofMulActionQuotientMapEquiv_symm_apply_single ..).trans (by simp)

end Adjunction

variable [SeparatelyContinuousMul G] [CompactSpace U]

/-- **The invariants of a level are right exact** as a functor to right `H(G, U; A)`-modules, for
`U` compact of pro-order invertible in `A`. -/
theorem preservesFiniteColimits_heckeInvariantsFunctor (hU : HasUnitProOrder A U) :
    PreservesFiniteColimits (heckeInvariantsFunctor.{w} A U) :=
  have := preservesFiniteColimits_invariantsFunctor.{w} U hU
  have := preservesFiniteColimits_of_natIso (heckeInvariantsFunctorCompRestrictScalarsIso A U).symm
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
