/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import TauCeti.RepresentationTheory.Smooth.Coinvariants
public import TauCeti.RepresentationTheory.Smooth.Res.Exact
import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms
import TauCeti.Topology.Algebra.Group.Quotient.Basic

/-!
# The Jacquet functor

Let `P` be a topological group, `N` a normal subgroup and `φ : M → P` a continuous homomorphism, for
instance the inclusion of a Levi factor of a parabolic subgroup `P = M ⋉ N`. The **Jacquet module**
of a smooth representation `V` of `P` is the quotient `V_N = V / V(N)`, where `V(N)` is spanned by
the vectors `n v - v` for `n` in `N`, with the action of `M` through `φ`. This is the unnormalised
functor, which exists over every commutative ring of coefficients. For a representation of a group
`G` containing `P`, first restrict to `P`.

## Main definitions

* `TauCeti.SmoothRep.jacquetFunctor`: the functor `V ↦ V_N` from smooth representations of `P` to
  smooth representations of `M`.
* `TauCeti.SmoothRep.jacquetMk`: the projection `V ⟶ V_N`, a morphism of representations of `M`.
* `Subgroup.jacquetObjIso`: a surjective `M`-equivariant map out of `V` with kernel `V(N)`
  identifies `V_N` with its target.

## Main results

* `TauCeti.SmoothRep.jacquetMk_surjective`, `TauCeti.SmoothRep.jacquetMk_eq_zero_iff`: the
  projection is surjective with kernel `V(N)`.
* `Subgroup.isZero_jacquetFunctor_obj_iff`: the Jacquet module is zero exactly when the coinvariants
  are.
* `TauCeti.SmoothRep.preservesColimitsOfSize_jacquetFunctor`,
  `TauCeti.SmoothRep.preservesFiniteColimits_jacquetFunctor`: the Jacquet functor preserves
  colimits. In particular it is right exact and commutes with direct sums.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §3.2.
-/

public section

open CategoryTheory Limits Representation

namespace TauCeti.SmoothRep

universe w u v v'

variable (A : Type u) [CommRing A] {P : Type v} [Group P] [TopologicalSpace P]
  [SeparatelyContinuousMul P] {M : Type v'} [Group M] [TopologicalSpace M]

variable (N : Subgroup P) [N.Normal] (φ : M →ₜ* P)

/-- **The (unnormalised) Jacquet functor** `V ↦ V_N`, from smooth representations of `P` to smooth
representations of `M`: the coinvariants of the normal subgroup `N`, on which `M` acts through
`φ : M → P`. For a parabolic subgroup `P = M ⋉ N` take for `φ` the inclusion of the Levi factor. -/
@[expose] noncomputable def jacquetFunctor : SmoothRep.{w} A P ⥤ SmoothRep.{w} A M :=
  quotientToCoinvariantsFunctor A N ⋙ resFunctor A ((QuotientTopGroup.mk N).comp φ)

/-- **The projection of a representation onto its Jacquet module**, as a morphism of smooth
representations of `M`. -/
noncomputable def jacquetMk (V : SmoothRep.{w} A P) :
    (resFunctor A φ).obj V ⟶ (jacquetFunctor A N φ).obj V :=
  (resFunctor A φ).map (quotientToCoinvariantsMkQ A N V)

/-- The Jacquet functor is the composite of the functor of `N`-coinvariants and of restriction along
`M → P → P ⧸ N`. -/
theorem jacquetFunctor_eq : jacquetFunctor.{w} A N φ =
    quotientToCoinvariantsFunctor A N ⋙ resFunctor A ((QuotientTopGroup.mk N).comp φ) :=
  rfl

variable {A}

/-- The projection onto the Jacquet module sends a vector to its class. This is not a `simp`
lemma, because `simp` first rewrites the restricted representation in the type of its left side. -/
theorem jacquetMk_hom_hom_apply (V : SmoothRep.{w} A P) (v : V.obj) :
    (jacquetMk A N φ V).hom.hom v = Coinvariants.mk (V.obj.ρ.comp N.subtype) v :=
  quotientToCoinvariantsMkQ_hom_hom_apply A N V v

/-- `M` acts on the Jacquet module through representatives. -/
@[simp]
theorem jacquetFunctor_obj_obj_ρ_apply_mk (V : SmoothRep.{w} A P) (m : M) (v : V.obj) :
    ((jacquetFunctor A N φ).obj V).obj.ρ m (Coinvariants.mk (V.obj.ρ.comp N.subtype) v) =
      Coinvariants.mk (V.obj.ρ.comp N.subtype) (V.obj.ρ (φ m) v) :=
  (rfl)

/-- The action of `M` on the Jacquet module is that of `P` on the coinvariants, through `φ`. This is
not a `simp` lemma, because it would rewrite the left side of the `simp` lemma
`TauCeti.SmoothRep.jacquetFunctor_obj_obj_ρ_apply_mk`. -/
theorem jacquetFunctor_obj_obj_ρ (V : SmoothRep.{w} A P) :
    ((jacquetFunctor A N φ).obj V).obj.ρ = (V.obj.ρ.toCoinvariants N).comp (φ : M →* P) :=
  MonoidHom.ext fun m ↦ Coinvariants.hom_ext <| LinearMap.ext fun v ↦
    jacquetFunctor_obj_obj_ρ_apply_mk N φ V m v

/-- The Jacquet functor applies a morphism to representatives. -/
@[simp]
theorem jacquetFunctor_map_hom_hom_apply_mk {V W : SmoothRep.{w} A P} (f : V ⟶ W) (v : V.obj) :
    ((jacquetFunctor A N φ).map f).hom.hom (Coinvariants.mk (V.obj.ρ.comp N.subtype) v) =
      Coinvariants.mk (W.obj.ρ.comp N.subtype) (f.hom.hom v) :=
  quotientToCoinvariantsFunctor_map_hom_hom_apply_mk A N f v

/-- The projection onto the Jacquet module is surjective. -/
theorem jacquetMk_surjective (V : SmoothRep.{w} A P) :
    Function.Surjective (jacquetMk A N φ V).hom.hom := fun x ↦
  let ⟨v, hv⟩ := Coinvariants.mk_surjective _ x
  ⟨v, (jacquetMk_hom_hom_apply N φ V v).trans hv⟩

/-- **The kernel of the projection onto the Jacquet module** is `V(N)`, the span of the vectors
`n v - v` for `n` in `N`. -/
theorem jacquetMk_eq_zero_iff (V : SmoothRep.{w} A P) (v : V.obj) :
    (jacquetMk A N φ V).hom.hom v = 0 ↔ v ∈ Coinvariants.ker (V.obj.ρ.comp N.subtype) := by
  rw [jacquetMk_hom_hom_apply]
  exact Coinvariants.mk_eq_zero _

/-- The Jacquet module of `V` is the zero representation if and only if the module of
`N`-coinvariants of `V` is zero. This does not depend on `φ`. -/
theorem _root_.Subgroup.isZero_jacquetFunctor_obj_iff (V : SmoothRep.{w} A P) :
    IsZero ((jacquetFunctor A N φ).obj V) ↔
      Subsingleton (Coinvariants (V.obj.ρ.comp N.subtype)) := by
  rw [← (ObjectProperty.ι _).isZero_obj_iff, ObjectProperty.ι_obj]
  -- The module underlying the Jacquet module is by definition the module of coinvariants.
  exact Rep.isZero_iff _

/-- For the trivial subgroup `N`, the projection onto the Jacquet module is bijective. -/
theorem jacquetMk_bijective_bot (V : SmoothRep.{w} A P) :
    Function.Bijective (jacquetMk A (⊥ : Subgroup P) φ V).hom.hom := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv ↦ ?_, jacquetMk_surjective ⊥ φ V⟩
  have hker : Coinvariants.ker (V.obj.ρ.comp (⊥ : Subgroup P).subtype) ≤ ⊥ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨n, x⟩, rfl⟩
    simp [Subsingleton.elim n 1]
  exact hker ((jacquetMk_eq_zero_iff ⊥ φ V v).1 hv)

/-- The projection onto the Jacquet module is natural. -/
@[reassoc]
theorem jacquetMk_naturality {V W : SmoothRep.{w} A P} (f : V ⟶ W) :
    (resFunctor A φ).map f ≫ jacquetMk A N φ W =
      jacquetMk A N φ V ≫ (jacquetFunctor A N φ).map f :=
  congrArg (resFunctor A φ).map (quotientToCoinvariantsMkQ_naturality A N f)

/-- Two morphisms out of a Jacquet module are equal if they agree after the projection. -/
@[ext]
theorem jacquetFunctor_hom_ext {V : SmoothRep.{w} A P} {W : SmoothRep.{w} A M}
    {f g : (jacquetFunctor A N φ).obj V ⟶ W}
    (h : jacquetMk A N φ V ≫ f = jacquetMk A N φ V ≫ g) : f = g :=
  ObjectProperty.hom_ext _ <| Rep.hom_ext <| IntertwiningMap.ext <| LinearMap.ext fun x ↦ by
    obtain ⟨v, rfl⟩ := jacquetMk_surjective N φ V x
    exact congrArg (fun k ↦ k.hom.hom v) h

section ObjIso

variable {V : SmoothRep.{w} A P} {W : SmoothRep.{w} A M} (T : V.obj →ₗ[A] W.obj)
  (hTN : ∀ (n : N) v, T (V.obj.ρ n v) = T v)
  (hker : ∀ v, T v = 0 → v ∈ Coinvariants.ker (V.obj.ρ.comp N.subtype))
  (hsurj : Function.Surjective T)

omit [N.Normal] in
/-- The linear map underlying `Subgroup.jacquetObjIso`. -/
private noncomputable def jacquetObjLift : Coinvariants (V.obj.ρ.comp N.subtype) →ₗ[A] W.obj :=
  Coinvariants.lift _ T fun n ↦ LinearMap.ext fun v ↦ by
    rw [LinearMap.comp_apply, MonoidHom.comp_apply, N.subtype_apply, hTN]

omit [SeparatelyContinuousMul P] [N.Normal] in
private theorem jacquetObjLift_mk (v : V.obj) :
    jacquetObjLift N T hTN (Coinvariants.mk (V.obj.ρ.comp N.subtype) v) = T v := by
  rw [jacquetObjLift, Coinvariants.lift_mk]

omit [SeparatelyContinuousMul P] [N.Normal] in
include hker hsurj in
private theorem jacquetObjLift_bijective : Function.Bijective (jacquetObjLift N T hTN) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun w ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective _ x
    exact (Coinvariants.mk_eq_zero _).2 (hker v ((jacquetObjLift_mk N T hTN v).symm.trans hx))
  · obtain ⟨v, rfl⟩ := hsurj w
    exact ⟨_, jacquetObjLift_mk N T hTN v⟩

omit [N.Normal] in
/-- The linear equivalence underlying `Subgroup.jacquetObjIso`. -/
private noncomputable def jacquetObjEquiv : Coinvariants (V.obj.ρ.comp N.subtype) ≃ₗ[A] W.obj :=
  .ofBijective (jacquetObjLift N T hTN) (jacquetObjLift_bijective N T hTN hker hsurj)

omit [SeparatelyContinuousMul P] [N.Normal] in
private theorem jacquetObjEquiv_mk (v : V.obj) :
    jacquetObjEquiv N T hTN hker hsurj (Coinvariants.mk (V.obj.ρ.comp N.subtype) v) = T v := by
  rw [jacquetObjEquiv, LinearEquiv.ofBijective_apply, jacquetObjLift_mk]

variable (hT : ∀ m v, T (V.obj.ρ (φ m) v) = W.obj.ρ m (T v))

/-- **Recognition of the Jacquet module.** A surjective linear map `T : V → W` which is equivariant
for `M` and constant on the orbits of `N`, and whose kernel is contained in `V(N)`, identifies the
Jacquet module `V_N` with `W`. -/
noncomputable def _root_.Subgroup.jacquetObjIso : (jacquetFunctor A N φ).obj V ≅ W :=
  mkIso (jacquetObjEquiv N T hTN hker hsurj) fun m ↦ LinearMap.ext fun x ↦ by
    obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective _ x
    refine (congrArg (jacquetObjEquiv N T hTN hker hsurj)
      (jacquetFunctor_obj_obj_ρ_apply_mk N φ V m v)).trans ?_
    exact (jacquetObjEquiv_mk N T hTN hker hsurj _).trans <| (hT m v).trans <|
      (congrArg (W.obj.ρ m) (jacquetObjEquiv_mk N T hTN hker hsurj v)).symm

/-- The isomorphism `Subgroup.jacquetObjIso` sends the class of `v` to `T v`. -/
@[simp]
theorem _root_.Subgroup.jacquetObjIso_hom_hom_hom_apply_mk (v : V.obj) :
    (N.jacquetObjIso φ T hTN hker hsurj hT).hom.hom.hom
      (Coinvariants.mk (V.obj.ρ.comp N.subtype) v) = T v := by
  rw [Subgroup.jacquetObjIso]
  exact (mkIso_hom_hom_hom_apply _ _ _).trans (jacquetObjEquiv_mk N T hTN hker hsurj v)

/-- The inverse of `Subgroup.jacquetObjIso` sends `T v` to the class of `v`. -/
@[simp]
theorem _root_.Subgroup.jacquetObjIso_inv_hom_hom_apply (v : V.obj) :
    (N.jacquetObjIso φ T hTN hker hsurj hT).inv.hom.hom (T v) =
      Coinvariants.mk (V.obj.ρ.comp N.subtype) v := by
  rw [Subgroup.jacquetObjIso]
  exact (mkIso_inv_hom_hom_apply _ _ _).trans <|
    (LinearEquiv.symm_apply_eq _).2 (jacquetObjEquiv_mk N T hTN hker hsurj v).symm

end ObjIso

/-! The remaining results hold for taking coinvariants and for restriction, and `jacquetFunctor` is
by definition the composite of the two. -/

/-- **The Jacquet functor is additive.** -/
instance additive_jacquetFunctor : (jacquetFunctor.{w} A N φ).Additive :=
  inferInstanceAs (quotientToCoinvariantsFunctor A N ⋙ resFunctor A _).Additive

/-- **The Jacquet functor is `A`-linear.** -/
instance linear_jacquetFunctor : (jacquetFunctor.{w} A N φ).Linear A :=
  inferInstanceAs ((quotientToCoinvariantsFunctor A N ⋙ resFunctor A _).Linear A)

/-- **The Jacquet functor preserves colimits**, over every commutative ring. -/
instance preservesColimitsOfSize_jacquetFunctor :
    PreservesColimitsOfSize.{w, w} (jacquetFunctor.{w} A N φ) :=
  have : PreservesColimitsOfSize.{w, w} (quotientToCoinvariantsFunctor.{w} A N) :=
    (quotientToCoinvariantsAdjunction A N).leftAdjoint_preservesColimits
  have := preservesColimitsOfSize_resFunctor.{w} A ((QuotientTopGroup.mk N).comp φ)
  comp_preservesColimits (quotientToCoinvariantsFunctor A N) (resFunctor A _)

/-- **The Jacquet functor is right exact**, over every commutative ring. -/
instance preservesFiniteColimits_jacquetFunctor :
    PreservesFiniteColimits (jacquetFunctor.{w} A N φ) :=
  PreservesColimitsOfSize.preservesFiniteColimits _

end TauCeti.SmoothRep
