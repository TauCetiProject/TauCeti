/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.RepresentationTheory.Coinvariants
public import TauCeti.RepresentationTheory.Smooth.Res
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Coinvariants of smooth representations

Let `G` be a topological group with separately continuous multiplication and `N` a normal
subgroup. The `N`-coinvariants `V_N` of a smooth representation `V` of `G` form a smooth
representation of the quotient group `G ⧸ N` in the quotient topology: the stabilizer of a class
`mk v` contains the image of the stabilizer of `v`. This gives a functor from smooth
representations of `G` to smooth representations of `G ⧸ N`. Restricting along a continuous
homomorphism `M →ₜ* G ⧸ N` (`TauCeti.SmoothRep.resFunctor`) gives the Jacquet functor for a
Levi factor `M` of a parabolic subgroup `P = M ⋉ N`, taking `G = P`.

## Main definitions

* `TauCeti.SmoothRep.quotientToCoinvariantsFunctor`: the functor
  `SmoothRep A G ⥤ SmoothRep A (G ⧸ N)` sending `V` to `V_N`.
* `TauCeti.SmoothRep.quotientToCoinvariantsMkQ`: the projection `V ⟶ V_N`, as a morphism of
  smooth representations of `G`.

## Main results

* `Representation.instIsSmoothToCoinvariants`: coinvariants of a smooth representation are smooth.
* `TauCeti.SmoothRep.quotientToCoinvariantsFunctor_obj_obj`,
  `TauCeti.SmoothRep.quotientToCoinvariantsFunctor_comp_ι`,
  `TauCeti.SmoothRep.quotientToCoinvariantsFunctor_map_hom_hom_apply_mk`: the functor agrees with
  Mathlib's `Rep.quotientToCoinvariantsFunctor`.
* `TauCeti.SmoothRep.quotientToCoinvariantsMkQ_hom_hom_apply`,
  `TauCeti.SmoothRep.quotientToCoinvariantsMkQ_naturality`: the projection sends `v` to its class
  and is natural in `V`.
* `TauCeti.SmoothRep.quotientToCoinvariantsDesc`: the universal property of the projection. A
  morphism from `V` to the restriction of a representation of `G ⧸ N` factors through `V_N`.
* `TauCeti.SmoothRep.quotientToCoinvariantsFunctor_hom_ext`: the factorization is unique.
* `TauCeti.SmoothRep.quotientToCoinvariantsAdjunction`: the functor of coinvariants is left adjoint
  to restriction along `G → G ⧸ N`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §3.1.
* C. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften **335**, Springer (2006), §2.4.
-/

public section


open CategoryTheory Representation

namespace Representation

variable {k G V : Type*} [CommRing k] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup V] [Module k V] (ρ : Representation k G V) (S : Subgroup G) [S.Normal]

/-- The `S`-coinvariants of a smooth representation of `G`, as a representation of `G`, are
smooth: the quotient map onto them is a surjective intertwining map. -/
instance instIsSmoothToCoinvariants [IsSmooth ρ] : IsSmooth (ρ.toCoinvariants S) :=
  IsSmooth.of_surjective (ρ := ρ) (ρ.toCoinvariantsMkQ S) (Coinvariants.mk_surjective _)

end Representation

namespace TauCeti

namespace SmoothRep

universe w u v

variable (A : Type u) [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] (N : Subgroup G) [N.Normal]

/-- **Coinvariants as a functor of smooth representations.** For a normal subgroup `N`, the functor
sending a smooth representation `V` of `G` to its `N`-coinvariants `V_N`, a smooth representation
of `G ⧸ N`. It lifts Mathlib's `Rep.quotientToCoinvariantsFunctor`. -/
-- The definition is exposed because the statements below need it: the class `Coinvariants.mk _ v`
-- has the type of a vector of `(quotientToCoinvariantsFunctor A N).obj V` only after unfolding.
@[expose] noncomputable def quotientToCoinvariantsFunctor :
    SmoothRep.{w} A G ⥤ SmoothRep.{w} A (G ⧸ N) :=
  ObjectProperty.lift _ (ι A G ⋙ Rep.quotientToCoinvariantsFunctor A N)
    fun V ↦ inferInstanceAs (IsSmooth (V.obj.ρ.quotientToCoinvariants N))

/-- The representation underlying the coinvariants of `V` is Mathlib's
`Rep.quotientToCoinvariants`. -/
@[simp]
theorem quotientToCoinvariantsFunctor_obj_obj (V : SmoothRep.{w} A G) :
    ((quotientToCoinvariantsFunctor A N).obj V).obj = V.obj.quotientToCoinvariants N :=
  (rfl)

/-- Taking coinvariants of smooth representations and then forgetting smoothness is taking
coinvariants in `Rep`. -/
theorem quotientToCoinvariantsFunctor_comp_ι :
    quotientToCoinvariantsFunctor.{w} A N ⋙ ι A (G ⧸ N) =
      ι A G ⋙ Rep.quotientToCoinvariantsFunctor A N :=
  (rfl)

/-- On the class of `v`, the functor of coinvariants applies the underlying map of `f` to `v`. -/
@[simp]
theorem quotientToCoinvariantsFunctor_map_hom_hom_apply_mk {V W : SmoothRep.{w} A G} (f : V ⟶ W)
    (v : V.obj) :
    ((quotientToCoinvariantsFunctor A N).map f).hom.hom
        (Coinvariants.mk (V.obj.ρ.comp N.subtype) v) =
      Coinvariants.mk (W.obj.ρ.comp N.subtype) (f.hom.hom v) :=
  -- By definition, the functor applies `Coinvariants.map` to the restriction of `f` to `N`.
  (DFunLike.congr_fun (Rep.hom_ofHom _) _).trans
    (Coinvariants.map_mk (Rep.resMap N.subtype f.hom).hom v)

/-- **The projection `V ⟶ V_N`.** It is a morphism of smooth representations of `G`, where the
target is the coinvariants restricted along the quotient map `G → G ⧸ N`. -/
noncomputable def quotientToCoinvariantsMkQ (V : SmoothRep.{w} A G) :
    V ⟶ (resFunctor.{w} A (Subgroup.quotientMkContinuousMonoidHom N)).obj
      ((quotientToCoinvariantsFunctor A N).obj V) :=
  -- The restriction of the coinvariants along `mk'` is the `G`-representation `toCoinvariants`.
  ObjectProperty.homMk (Rep.toCoinvariantsMkQ V.obj N)

/-- The projection sends `v` to its class in the coinvariants. This is not a `simp` lemma, because
`simp` first rewrites the restricted representation in the type of its left side. -/
theorem quotientToCoinvariantsMkQ_hom_hom_apply (V : SmoothRep.{w} A G) (v : V.obj) :
    (quotientToCoinvariantsMkQ A N V).hom.hom v = Coinvariants.mk (V.obj.ρ.comp N.subtype) v :=
  (rfl)

variable {A N}

/-- The projection `V ⟶ V_N` followed by the restriction of `f` sends `v` to the value of `f` at the
class of `v`. -/
theorem quotientToCoinvariantsMkQ_comp_map_hom_hom_apply {V : SmoothRep.{w} A G}
    {W : SmoothRep.{w} A (G ⧸ N)} (f : (quotientToCoinvariantsFunctor A N).obj V ⟶ W) (v : V.obj) :
    (quotientToCoinvariantsMkQ A N V ≫
        (resFunctor.{w} A (Subgroup.quotientMkContinuousMonoidHom N)).map f).hom.hom v =
      f.hom.hom (Coinvariants.mk (V.obj.ρ.comp N.subtype) v) := by
  rw [ObjectProperty.FullSubcategory.comp_hom, Rep.hom_comp, IntertwiningMap.comp_apply,
    resFunctor_map_hom, quotientToCoinvariantsMkQ_hom_hom_apply]
  exact Rep.resMap_hom_apply _ f.hom _

variable (A N) in
/-- The projection `V ⟶ V_N` is natural in `V`. -/
@[reassoc]
theorem quotientToCoinvariantsMkQ_naturality {V W : SmoothRep.{w} A G} (f : V ⟶ W) :
    f ≫ quotientToCoinvariantsMkQ A N W =
      quotientToCoinvariantsMkQ A N V ≫
        (resFunctor.{w} A (Subgroup.quotientMkContinuousMonoidHom N)).map
          ((quotientToCoinvariantsFunctor A N).map f) :=
  ObjectProperty.hom_ext _ <| Rep.hom_ext <| IntertwiningMap.ext <| LinearMap.ext fun v ↦
    (quotientToCoinvariantsMkQ_hom_hom_apply A N W (f.hom.hom v)).trans <|
      (quotientToCoinvariantsFunctor_map_hom_hom_apply_mk A N f v).symm.trans
        (quotientToCoinvariantsMkQ_comp_map_hom_hom_apply _ v).symm

/-- Two morphisms out of the coinvariants `V_N` are equal if they agree after the projection
`V ⟶ V_N`. -/
@[ext]
theorem quotientToCoinvariantsFunctor_hom_ext {V : SmoothRep.{w} A G}
    {W : SmoothRep.{w} A (G ⧸ N)} {f g : (quotientToCoinvariantsFunctor A N).obj V ⟶ W}
    (h : quotientToCoinvariantsMkQ A N V ≫
        (resFunctor.{w} A (Subgroup.quotientMkContinuousMonoidHom N)).map f =
      quotientToCoinvariantsMkQ A N V ≫
        (resFunctor.{w} A (Subgroup.quotientMkContinuousMonoidHom N)).map g) : f = g := by
  ext v
  induction v using Coinvariants.induction_on with | _ v
  have hv := congr(($h).hom.hom v)
  rw [quotientToCoinvariantsMkQ_comp_map_hom_hom_apply,
    quotientToCoinvariantsMkQ_comp_map_hom_hom_apply] at hv
  exact hv

/-- **The universal property of the coinvariants.** A morphism from `V` to the restriction of a
smooth representation `W` of `G ⧸ N` factors through the projection `V ⟶ V_N`. -/
noncomputable def quotientToCoinvariantsDesc {V : SmoothRep.{w} A G} {W : SmoothRep.{w} A (G ⧸ N)}
    (f : V ⟶ (resFunctor.{w} A (Subgroup.quotientMkContinuousMonoidHom N)).obj W) :
    (quotientToCoinvariantsFunctor A N).obj V ⟶ W :=
  ObjectProperty.homMk ((Rep.quotientToCoinvariantsHomEquiv N V.obj W.obj).symm f.hom)

/-- The morphism out of the coinvariants induced by `f` sends the class of `v` to `f v`. -/
@[simp]
theorem quotientToCoinvariantsDesc_hom_hom_apply_mk {V : SmoothRep.{w} A G}
    {W : SmoothRep.{w} A (G ⧸ N)}
    (f : V ⟶ (resFunctor.{w} A (Subgroup.quotientMkContinuousMonoidHom N)).obj W)
    (v : V.obj) :
    (quotientToCoinvariantsDesc f).hom.hom (Coinvariants.mk (V.obj.ρ.comp N.subtype) v) =
      f.hom.hom v :=
  Rep.quotientToCoinvariantsHomEquiv_symm_apply_hom_mk N V.obj W.obj f.hom v

/-- The projection `V ⟶ V_N` followed by the morphism induced by `f` is `f`. Together with
`quotientToCoinvariantsFunctor_hom_ext`, this characterizes the induced morphism. -/
@[reassoc (attr := simp)]
theorem quotientToCoinvariantsMkQ_desc {V : SmoothRep.{w} A G} {W : SmoothRep.{w} A (G ⧸ N)}
    (f : V ⟶ (resFunctor.{w} A (Subgroup.quotientMkContinuousMonoidHom N)).obj W) :
    quotientToCoinvariantsMkQ A N V ≫
      (resFunctor.{w} A (Subgroup.quotientMkContinuousMonoidHom N)).map
        (quotientToCoinvariantsDesc f) = f :=
  ObjectProperty.hom_ext _ <| Rep.hom_ext <| IntertwiningMap.ext <| LinearMap.ext fun v ↦
    (quotientToCoinvariantsMkQ_comp_map_hom_hom_apply _ v).trans
      (quotientToCoinvariantsDesc_hom_hom_apply_mk f v)

variable (A N)

/-- **Coinvariants are left adjoint to restriction** along the quotient map `G → G ⧸ N`. This is the
adjunction `Rep.quotientToCoinvariantsAdjunction` for all representations, restricted to the smooth
ones. The unit is the projection `V ⟶ V_N`, and the counit is the morphism induced by the
identity. -/
noncomputable def quotientToCoinvariantsAdjunction :
    quotientToCoinvariantsFunctor.{w} A N ⊣
      resFunctor.{w} A (Subgroup.quotientMkContinuousMonoidHom N) :=
  -- Both functors commute with the inclusion into all representations by definition.
  (Rep.quotientToCoinvariantsAdjunction A N).restrictFullyFaithful
    (ObjectProperty.fullyFaithfulι _) (ObjectProperty.fullyFaithfulι _) (Iso.refl _) (Iso.refl _)

variable {A N}

/-- The unit of the adjunction is the projection `V ⟶ V_N`. -/
@[simp]
theorem quotientToCoinvariantsAdjunction_unit_app (V : SmoothRep.{w} A G) :
    (quotientToCoinvariantsAdjunction A N).unit.app V = quotientToCoinvariantsMkQ A N V := by
  -- The comparison isomorphisms of the restricted adjunction are identities.
  have h : (Rep.quotientToCoinvariantsAdjunction A N).unit.app V.obj ≫
      (Rep.resFunctor (QuotientGroup.mk' N)).map
        (𝟙 ((Rep.quotientToCoinvariantsFunctor A N).obj V.obj)) ≫ 𝟙 _ =
      Rep.toCoinvariantsMkQ V.obj N := by
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact (Category.comp_id _).trans (Rep.quotientToCoinvariantsAdjunction_unit_app N V.obj)
  exact ObjectProperty.hom_ext _ <|
    (Adjunction.map_restrictFullyFaithful_unit_app (L := quotientToCoinvariantsFunctor A N)
      (R := resFunctor A (Subgroup.quotientMkContinuousMonoidHom N))
      (Rep.quotientToCoinvariantsAdjunction A N) (ObjectProperty.fullyFaithfulι _)
      (ObjectProperty.fullyFaithfulι _) (Iso.refl _) (Iso.refl _) V).trans h

/-- The adjunction sends a morphism out of `V_N` to its composite with the projection `V ⟶ V_N`. -/
@[simp]
theorem quotientToCoinvariantsAdjunction_homEquiv_apply {V : SmoothRep.{w} A G}
    {W : SmoothRep.{w} A (G ⧸ N)} (f : (quotientToCoinvariantsFunctor A N).obj V ⟶ W) :
    (quotientToCoinvariantsAdjunction A N).homEquiv V W f =
      quotientToCoinvariantsMkQ A N V ≫
        (resFunctor.{w} A (Subgroup.quotientMkContinuousMonoidHom N)).map f := by
  rw [Adjunction.homEquiv_unit, quotientToCoinvariantsAdjunction_unit_app]

/-- The inverse of the adjunction is the morphism given by the universal property. -/
@[simp]
theorem quotientToCoinvariantsAdjunction_homEquiv_symm_apply {V : SmoothRep.{w} A G}
    {W : SmoothRep.{w} A (G ⧸ N)}
    (f : V ⟶ (resFunctor.{w} A (Subgroup.quotientMkContinuousMonoidHom N)).obj W) :
    ((quotientToCoinvariantsAdjunction A N).homEquiv V W).symm f =
      quotientToCoinvariantsDesc f := by
  rw [Equiv.symm_apply_eq, quotientToCoinvariantsAdjunction_homEquiv_apply,
    quotientToCoinvariantsMkQ_desc]

/-- The counit of the adjunction is the morphism induced by the identity. -/
@[simp]
theorem quotientToCoinvariantsAdjunction_counit_app (W : SmoothRep.{w} A (G ⧸ N)) :
    (quotientToCoinvariantsAdjunction A N).counit.app W =
      quotientToCoinvariantsDesc
        (𝟙 ((resFunctor.{w} A (Subgroup.quotientMkContinuousMonoidHom N)).obj W)) := by
  rw [← Adjunction.homEquiv_symm_id, quotientToCoinvariantsAdjunction_homEquiv_symm_apply]

instance : (quotientToCoinvariantsFunctor.{w} A N).IsLeftAdjoint :=
  (quotientToCoinvariantsAdjunction A N).isLeftAdjoint

end SmoothRep

end TauCeti
