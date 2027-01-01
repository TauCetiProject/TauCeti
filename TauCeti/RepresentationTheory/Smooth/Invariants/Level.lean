/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.RelativeNorm
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Smooth.CompactInduction.Frobenius
public import TauCeti.RepresentationTheory.Smooth.Invariants.Inflation
public import TauCeti.RepresentationTheory.Smooth.Res.Exact
public import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Trivial
import TauCeti.RepresentationTheory.Stabilizer
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup
import TauCeti.Topology.Algebra.Group.OpenQuotient

/-!
# Invariants under the kernel of a quotient of a subgroup

Let `U` be a subgroup of a topological group `G`, let `φ : U → Q` be an open quotient map, and let
`V` be a smooth representation of `G` over a commutative ring `A`. The invariants `V^{ker φ}` are a
smooth representation of `Q`, on which `φ x` acts as `x`. This file studies the functor
`V ↦ V^{ker φ}`, with values in the smooth representations of `Q` or in all of them.
The basic example is the quotient `U → U ⧸ N` by a normal subgroup, for which it is the functor of
invariants under `N`.

The functor is left exact, and it is exact if `ker φ` is compact and has invertible pro-order in
`A`. If `U` is open, the functor to smooth representations of `Q` has a left adjoint, inflation from
`Q` to `U` followed by compact induction from `U` to `G`. If moreover `Q` is discrete, then every
representation of `Q` is smooth, and the left adjoint sends the trivial representation of `Q` to the
permutation representation `A[G ⧸ U]`.

Now let `U' ≤ U` be another subgroup with an open quotient map `φ' : U' → Q'`, and let
`f : Q' →* Q` be a homomorphism with `f ∘ φ' = φ` on `U'`. Then `ker φ' ≤ ker φ`, and there is an
inclusion `V^{ker φ} ⊆ V^{ker φ'}`, compatible with `f`. If `U'` is the preimage of a subgroup `S`
of `Q` and `φ'` is the restriction of `φ`, it is an equality of representations of `S`.

## Main definitions

* `TauCeti.SmoothRep.smoothLevelInvariantsFunctor`: the functor `V ↦ V^{ker φ}` from smooth
  representations of `G` to smooth representations of `Q`.
* `TauCeti.SmoothRep.smoothLevelInvariantsFunctorTopIso`: for `U = G`, this is the functor
  `kerInvariantsFunctor` of invariants under the kernel of `G → Q`.
* `TauCeti.SmoothRep.smoothLevelInvariantsSubtype`: the inclusion `V^{ker φ} → V` of the values of
  `smoothLevelInvariantsFunctor`, a linear map. Its image consists of the vectors fixed by `ker φ`
  (`TauCeti.SmoothRep.mem_range_smoothLevelInvariantsSubtype_iff`).
* `TauCeti.SmoothRep.smoothLevelInvariantsLift`: maps of smooth representations of `Q` into
  `V^{ker φ}`, from a linear map to `V`.
* `TauCeti.SmoothRep.smoothLevelInvariantsAdjunction`: for open `U`, the adjunction between
  inflation from `Q` to `U` followed by compact induction to `G`, and
  `smoothLevelInvariantsFunctor`.
* `TauCeti.SmoothRep.levelInvariantsFunctor`: the functor `V ↦ V^{ker φ}` from smooth
  representations of `G` to representations of `Q`, by forgetting smoothness.
* `TauCeti.SmoothRep.levelInvariantsSubtype`: the inclusion `V^{ker φ} → V`, a linear map.
* `TauCeti.SmoothRep.levelInvariantsLift`, `TauCeti.SmoothRep.levelInvariantsHom`: maps of
  representations of `Q` into `V^{ker φ}`, from a linear map to `V` and from a `U`-invariant vector.
* `TauCeti.SmoothRep.levelInvariantsAdjunction`: for open `U` and discrete `Q`, the adjunction
  between inflation from `Q` to `U` followed by compact induction to `G`, and
  `levelInvariantsFunctor`.
* `TauCeti.SmoothRep.levelInvariantsAdjunctionTrivialIso`: the left adjoint sends the trivial
  representation to `A[G ⧸ U]`.
* `TauCeti.SmoothRep.levelInvariantsTrivialIso`: the invariants of a trivial representation.
* `TauCeti.SmoothRep.levelInvariantsInclusion`: the inclusion `V^{ker φ} ⊆ V^{ker φ'}`, natural in
  `V`, compatible with `f` and transitive (`TauCeti.SmoothRep.levelInvariantsInclusion_comp_app`).
* `TauCeti.SmoothRep.levelInvariantsIso`: the equality `V^{ker φ'} = V^{ker φ}` for the preimage of
  a subgroup of `Q`, as a natural isomorphism.

## Main results

* `TauCeti.SmoothRep.preservesFiniteColimits_levelInvariantsFunctor`: exactness for a compact kernel
  of invertible pro-order.
* `TauCeti.SmoothRep.moduleFinite_levelInvariantsFunctor_obj`: finiteness for admissible `V` and
  a compact kernel, if `U` is open and `Q` is discrete.
* `TauCeti.SmoothRep.coe_relNorm_levelInvariantsFunctor_obj`: the relative norm on `V^{ker φ}` for a
  subgroup of `Q`, as a sum of translates by elements of `U`.

## References

* C. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, §2.5.
-/

public section

open CategoryTheory CategoryTheory.Limits Representation

universe w u v v₁ v₂ v₃

namespace TauCeti.SmoothRep

section Functor

variable (A : Type u) [CommRing A] {G : Type v} [Group G] [TopologicalSpace G] {U : Subgroup G}
  {Q : Type v₁} [Group Q] [TopologicalSpace Q] (φ : U →ₜ* Q) (hφ : IsOpenQuotientMap φ)

/-- **The invariants under the kernel of a quotient of a subgroup, as smooth representations.** For
an open quotient map `φ : U → Q` on a subgroup `U` of `G`, this functor sends a smooth
representation `V` of `G` to the smooth representation `V^{ker φ}` of `Q`, on which `φ x` acts
as `x`. -/
-- The definition is exposed because a vector of `(smoothLevelInvariantsFunctor A φ hφ).obj V` has
-- the type of an invariant vector of `V` only after unfolding.
@[expose] noncomputable def smoothLevelInvariantsFunctor :
    SmoothRep.{w} A G ⥤ SmoothRep.{w} A Q :=
  resFunctor A (⟨U.subtype, continuous_subtypeVal⟩ : U →ₜ* G) ⋙ kerInvariantsFunctor A φ hφ

/-- The invariants under the kernel of `φ : U → Q`, as smooth representations, are the restriction
to `U` followed by the functor `kerInvariantsFunctor` for `φ`. -/
theorem smoothLevelInvariantsFunctor_def :
    smoothLevelInvariantsFunctor.{w} A φ hφ =
      resFunctor A (⟨U.subtype, continuous_subtypeVal⟩ : U →ₜ* G) ⋙ kerInvariantsFunctor A φ hφ :=
  (rfl)

/-- On invariant vectors, `smoothLevelInvariantsFunctor` applies the underlying map of `f`. -/
@[simp↓]
theorem coe_smoothLevelInvariantsFunctor_map_hom_hom_apply {V W : SmoothRep.{w} A G} (f : V ⟶ W)
    (v : ((smoothLevelInvariantsFunctor A φ hφ).obj V).obj) :
    Subtype.val (((smoothLevelInvariantsFunctor A φ hφ).map f).hom.hom v) =
      f.hom.hom (Subtype.val v) :=
  (rfl)

/-- The element `φ x` of `Q` acts on the smooth representation `V^{ker φ}` as `x` acts on `V`. -/
@[simp↓]
theorem coe_smoothLevelInvariantsFunctor_obj_ρ_apply (V : SmoothRep.{w} A G) (x : U)
    (v : ((smoothLevelInvariantsFunctor A φ hφ).obj V).obj) :
    Subtype.val (((smoothLevelInvariantsFunctor A φ hφ).obj V).obj.ρ (φ x) v) =
      V.obj.ρ (x : G) (Subtype.val v) :=
  -- By definition the functor is `Rep.kerInvariants` of the restriction of `V` to `U`, on which `x`
  -- acts as `(x : G)` acts on `V`.
  (Rep.coe_kerInvariants_ρ_apply (φ : U →* Q) hφ.surjective _ x v).trans
    congr($(resFunctor_obj_obj_ρ_apply ⟨U.subtype, continuous_subtypeVal⟩ V x) (Subtype.val v))

/-- The inclusion of the smooth representation `V^{ker φ}` in `V`, as an `A`-linear map. -/
noncomputable def smoothLevelInvariantsSubtype (V : SmoothRep.{w} A G) :
    ((smoothLevelInvariantsFunctor A φ hφ).obj V).obj →ₗ[A] V.obj :=
  (invariants ((V.obj.ρ.comp U.subtype).comp (φ : U →* Q).ker.subtype)).subtype

/-- The linear map `smoothLevelInvariantsSubtype` does not change the vector of `V`. -/
@[simp]
theorem smoothLevelInvariantsSubtype_apply (V : SmoothRep.{w} A G)
    (v : ((smoothLevelInvariantsFunctor A φ hφ).obj V).obj) :
    smoothLevelInvariantsSubtype A φ hφ V v = Subtype.val v :=
  (rfl)

variable {A φ hφ} in
/-- Vectors of the smooth representation `V^{ker φ}` are equal if they are equal in `V`. -/
theorem smoothLevelInvariantsFunctor_obj_ext {V : SmoothRep.{w} A G}
    {v w : ((smoothLevelInvariantsFunctor A φ hφ).obj V).obj}
    (h : (Subtype.val v : V.obj) = Subtype.val w) : v = w :=
  Subtype.ext h

/-- The inclusion of `V^{ker φ}` in `V` is injective. -/
theorem smoothLevelInvariantsSubtype_injective (V : SmoothRep.{w} A G) :
    Function.Injective (smoothLevelInvariantsSubtype A φ hφ V) :=
  Submodule.subtype_injective _

/-- The vectors of `V^{ker φ}` are fixed by the elements of `U` in the kernel of `φ`. -/
theorem ρ_smoothLevelInvariantsSubtype_apply (V : SmoothRep.{w} A G) {x : U} (hx : φ x = 1)
    (v : ((smoothLevelInvariantsFunctor A φ hφ).obj V).obj) :
    V.obj.ρ (x : G) (smoothLevelInvariantsSubtype A φ hφ V v) =
      smoothLevelInvariantsSubtype A φ hφ V v := by
  rw [smoothLevelInvariantsSubtype_apply]
  refine (coe_smoothLevelInvariantsFunctor_obj_ρ_apply A φ hφ V x v).symm.trans ?_
  rw [hx, map_one, one_apply_eq_self]

variable {A φ hφ} in
/-- A vector of `V` is in `V^{ker φ}` exactly when the elements of `U` in the kernel of `φ`
fix it. -/
theorem mem_range_smoothLevelInvariantsSubtype_iff {V : SmoothRep.{w} A G} {v : V.obj} :
    v ∈ LinearMap.range (smoothLevelInvariantsSubtype A φ hφ V) ↔
      ∀ x : U, φ x = 1 → V.obj.ρ (x : G) v = v := by
  refine ⟨?_, fun h ↦ ⟨⟨v, fun x ↦ ?_⟩, smoothLevelInvariantsSubtype_apply A φ hφ V _⟩⟩
  · rintro ⟨w, rfl⟩ x hx
    exact ρ_smoothLevelInvariantsSubtype_apply A φ hφ V hx w
  · exact congr($(resFunctor_obj_obj_ρ_apply ⟨U.subtype, continuous_subtypeVal⟩ V x.val) v).trans
      (h x (MonoidHom.mem_ker.1 x.property))

/-- Taking invariants under the kernel, as smooth representations, is additive. -/
instance additive_smoothLevelInvariantsFunctor :
    (smoothLevelInvariantsFunctor.{w} A φ hφ).Additive :=
  inferInstanceAs (_ ⋙ _).Additive

/-- Taking invariants under the kernel, as smooth representations, is `A`-linear. -/
instance linear_smoothLevelInvariantsFunctor :
    (smoothLevelInvariantsFunctor.{w} A φ hφ).Linear A :=
  inferInstanceAs ((_ ⋙ _).Linear A)

/-- Invariants under the kernel, as smooth representations, are left exact. -/
instance preservesFiniteLimits_smoothLevelInvariantsFunctor :
    PreservesFiniteLimits (smoothLevelInvariantsFunctor.{w} A φ hφ) :=
  inferInstanceAs (PreservesFiniteLimits (_ ⋙ _))

variable {A φ} in
/-- Invariants under the kernel, as smooth representations, are right exact, if the kernel is
compact and has invertible pro-order in `A`. -/
theorem preservesFiniteColimits_smoothLevelInvariantsFunctor [SeparatelyContinuousMul G]
    [CompactSpace (φ : U →* Q).ker] (hN : HasUnitProOrder A (φ : U →* Q).ker) :
    PreservesFiniteColimits (smoothLevelInvariantsFunctor.{w} A φ hφ) :=
  have : SeparatelyContinuousMul Q := hφ.isQuotientMap.separatelyContinuousMul
  have := preservesFiniteColimits_kerInvariantsFunctor.{w} hφ hN
  inferInstanceAs (PreservesFiniteColimits (_ ⋙ _))

/-- **The invariants under the kernel of a quotient of a subgroup.** For an open quotient map
`φ : U → Q` on a subgroup `U` of `G`, this is the functor that sends a smooth representation
`V` of `G` to the representation `V^{ker φ}` of `Q`, on which `φ x` acts as `x`. It is
`smoothLevelInvariantsFunctor` without the smoothness of `V^{ker φ}`. -/
-- The definition is exposed because a vector of `(levelInvariantsFunctor A φ hφ).obj V` has the
-- type of an invariant vector of `V` only after unfolding.
@[expose] noncomputable def levelInvariantsFunctor : SmoothRep.{w} A G ⥤ Rep.{w} A Q :=
  smoothLevelInvariantsFunctor A φ hφ ⋙ ι A Q

/-- The functor `levelInvariantsFunctor` is `smoothLevelInvariantsFunctor`, followed by the
inclusion of the smooth representations of `Q` in all representations. In particular the values of
the two functors have the same vectors, by definition. -/
theorem smoothLevelInvariantsFunctor_comp_ι :
    smoothLevelInvariantsFunctor.{w} A φ hφ ⋙ ι A Q = levelInvariantsFunctor A φ hφ :=
  (rfl)

/-- On invariant vectors, `levelInvariantsFunctor` applies the underlying map of `f`. -/
@[simp]
theorem coe_levelInvariantsFunctor_map_hom_apply {V W : SmoothRep.{w} A G} (f : V ⟶ W)
    (v : (levelInvariantsFunctor A φ hφ).obj V) :
    Subtype.val (((levelInvariantsFunctor A φ hφ).map f).hom v) = f.hom.hom (Subtype.val v) :=
  coe_smoothLevelInvariantsFunctor_map_hom_hom_apply A φ hφ f v

/-- The element `φ x` of `Q` acts on `V^{ker φ}` as `x` acts on `V`. -/
@[simp]
theorem coe_levelInvariantsFunctor_obj_ρ_apply (V : SmoothRep.{w} A G) (x : U)
    (v : (levelInvariantsFunctor A φ hφ).obj V) :
    Subtype.val (((levelInvariantsFunctor A φ hφ).obj V).ρ (φ x) v) =
      V.obj.ρ (x : G) (Subtype.val v) :=
  coe_smoothLevelInvariantsFunctor_obj_ρ_apply A φ hφ V x v

/-- The inclusion of `V^{ker φ}` in `V`, as an `A`-linear map. -/
noncomputable def levelInvariantsSubtype (V : SmoothRep.{w} A G) :
    (levelInvariantsFunctor A φ hφ).obj V →ₗ[A] V.obj :=
  -- The two representations agree by `smoothLevelInvariantsFunctor_comp_ι`.
  smoothLevelInvariantsSubtype A φ hφ V

/-- The linear map `levelInvariantsSubtype` does not change the vector of `V`. -/
@[simp]
theorem levelInvariantsSubtype_apply (V : SmoothRep.{w} A G)
    (v : (levelInvariantsFunctor A φ hφ).obj V) :
    levelInvariantsSubtype A φ hφ V v = Subtype.val v :=
  smoothLevelInvariantsSubtype_apply A φ hφ V v

/-- The relative norm of a vector of `V^{ker φ}` for `S ≤ Q` is the sum of its translates by lifts
to `U` of representatives of `Q ⧸ S`. -/
theorem coe_relNorm_levelInvariantsFunctor_obj {S : Subgroup Q} [Fintype (Q ⧸ S)]
    {V : SmoothRep.{w} A G} {u : Q ⧸ S → U} (hu : ∀ q, φ (u q) = q.out)
    (v : (levelInvariantsFunctor A φ hφ).obj V) :
    (Subtype.val (relNorm ((levelInvariantsFunctor A φ hφ).obj V).ρ S v) : V.obj) =
      ∑ q : Q ⧸ S, V.obj.ρ (u q : G) (Subtype.val v) := by
  rw [relNorm_apply, ← levelInvariantsSubtype_apply, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← hu, levelInvariantsSubtype_apply, coe_levelInvariantsFunctor_obj_ρ_apply]

/-- Taking invariants under the kernel is additive. -/
instance additive_levelInvariantsFunctor : (levelInvariantsFunctor.{w} A φ hφ).Additive :=
  inferInstanceAs (smoothLevelInvariantsFunctor A φ hφ ⋙ ι A Q).Additive

/-- Taking invariants under the kernel is `A`-linear. -/
instance linear_levelInvariantsFunctor : (levelInvariantsFunctor.{w} A φ hφ).Linear A :=
  inferInstanceAs ((smoothLevelInvariantsFunctor A φ hφ ⋙ ι A Q).Linear A)

/-- Invariants under the kernel are left exact. -/
instance preservesFiniteLimits_levelInvariantsFunctor :
    PreservesFiniteLimits (levelInvariantsFunctor.{w} A φ hφ) :=
  inferInstanceAs (PreservesFiniteLimits (smoothLevelInvariantsFunctor A φ hφ ⋙ ι A Q))

variable {A φ} in
/-- Invariants under the kernel are right exact, if the kernel is compact and has invertible
pro-order in `A`. -/
theorem preservesFiniteColimits_levelInvariantsFunctor [SeparatelyContinuousMul G]
    [CompactSpace (φ : U →* Q).ker]
    (hN : HasUnitProOrder A (φ : U →* Q).ker) :
    PreservesFiniteColimits (levelInvariantsFunctor.{w} A φ hφ) :=
  have : SeparatelyContinuousMul Q := hφ.isQuotientMap.separatelyContinuousMul
  have := preservesFiniteColimits_smoothLevelInvariantsFunctor.{w} hφ hN
  inferInstanceAs (PreservesFiniteColimits (smoothLevelInvariantsFunctor A φ hφ ⋙ ι A Q))

variable {A φ hφ} in
/-- Vectors of `V^{ker φ}` are equal if they are equal in `V`. -/
theorem levelInvariantsFunctor_obj_ext {V : SmoothRep.{w} A G}
    {v w : (levelInvariantsFunctor A φ hφ).obj V} (h : (Subtype.val v : V.obj) = Subtype.val w) :
    v = w :=
  Subtype.ext h

variable {A φ hφ} in
/-- Morphisms into `V^{ker φ}` are equal if their values are equal in `V`. -/
theorem levelInvariantsFunctor_hom_ext {M : Rep.{w} A Q} {V : SmoothRep.{w} A G}
    {f g : M ⟶ (levelInvariantsFunctor A φ hφ).obj V}
    (h : ∀ m : M, (Subtype.val (f.hom m) : V.obj) = Subtype.val (g.hom m)) : f = g :=
  Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun m ↦ levelInvariantsFunctor_obj_ext (h m)))

/-- A linear map `f : M → V` from a representation `M` of `Q` that intertwines the actions of
`x ∈ U` on `V` and of `φ x` on `M` takes values in `V^{ker φ}`, and is a map of representations of
`Q` into it. -/
noncomputable def levelInvariantsLift {M : Rep.{w} A Q} {V : SmoothRep.{w} A G}
    (f : M →ₗ[A] V.obj) (hf : ∀ (x : U) (m : M), f (M.ρ (φ x) m) = V.obj.ρ x (f m)) :
    M ⟶ (levelInvariantsFunctor A φ hφ).obj V :=
  Rep.resKerInvariantsHomEquiv (φ : U →* Q) hφ.surjective M
    (Rep.res U.subtype V.obj) (Rep.ofHom ⟨f, fun x ↦ LinearMap.ext (hf x)⟩)

/-- The lift `levelInvariantsLift` of `f` has the same values as `f`. -/
@[simp]
theorem coe_levelInvariantsLift_hom_apply {M : Rep.{w} A Q} {V : SmoothRep.{w} A G}
    (f : M →ₗ[A] V.obj) (hf : ∀ (x : U) (m : M), f (M.ρ (φ x) m) = V.obj.ρ x (f m))
    (m : M) : Subtype.val ((levelInvariantsLift A φ hφ f hf).hom m) = f m :=
  Rep.coe_resKerInvariantsHomEquiv_apply_hom_apply (φ : U →* Q) hφ.surjective _ m

variable {A φ hφ} in
/-- Morphisms of smooth representations into `V^{ker φ}` are equal if their values are equal
in `V`. -/
theorem smoothLevelInvariantsFunctor_hom_ext {M : SmoothRep.{w} A Q} {V : SmoothRep.{w} A G}
    {f g : M ⟶ (smoothLevelInvariantsFunctor A φ hφ).obj V}
    (h : ∀ m : M.obj, (Subtype.val (f.hom.hom m) : V.obj) = Subtype.val (g.hom.hom m)) : f = g :=
  hom_ext_apply fun m ↦ smoothLevelInvariantsFunctor_obj_ext (h m)

/-- The lift `levelInvariantsLift` for a smooth representation `M` of `Q`, as a morphism of smooth
representations. -/
noncomputable def smoothLevelInvariantsLift {M : SmoothRep.{w} A Q} {V : SmoothRep.{w} A G}
    (f : M.obj →ₗ[A] V.obj)
    (hf : ∀ (x : U) (m : M.obj), f (M.obj.ρ (φ x) m) = V.obj.ρ x (f m)) :
    M ⟶ (smoothLevelInvariantsFunctor A φ hφ).obj V :=
  -- The target is the value of `levelInvariantsFunctor` by `smoothLevelInvariantsFunctor_comp_ι`.
  ObjectProperty.homMk (levelInvariantsLift A φ hφ f hf)

/-- The lift `smoothLevelInvariantsLift` of `f` has the same values as `f`. -/
@[simp↓]
theorem coe_smoothLevelInvariantsLift_hom_hom_apply {M : SmoothRep.{w} A Q}
    {V : SmoothRep.{w} A G} (f : M.obj →ₗ[A] V.obj)
    (hf : ∀ (x : U) (m : M.obj), f (M.obj.ρ (φ x) m) = V.obj.ρ x (f m)) (m : M.obj) :
    Subtype.val ((smoothLevelInvariantsLift A φ hφ f hf).hom.hom m) = f m :=
  -- By definition the left side is a value of `levelInvariantsLift`.
  coe_levelInvariantsLift_hom_apply A φ hφ f hf m

/-- A `U`-invariant vector `v` of `V`, as the morphism from the trivial representation of `Q` to
`V^{ker φ}` that sends `1` to `v`. -/
noncomputable def levelInvariantsHom {V : SmoothRep.{u} A G} (v : V.obj)
    (hv : U ≤ V.obj.ρ.stabilizer v) :
    Rep.trivial A Q A ⟶ (levelInvariantsFunctor A φ hφ).obj V :=
  levelInvariantsLift A φ hφ (LinearMap.toSpanSingleton A V.obj v) fun x a ↦ by
    have hx : V.obj.ρ (x : G) v = v := mem_stabilizer.1 (hv x.property)
    simp [hx]

/-- The morphism `levelInvariantsHom` attached to `v` sends `1` to `v`. -/
@[simp]
theorem coe_levelInvariantsHom_hom_one {V : SmoothRep.{u} A G} (v : V.obj)
    (hv : U ≤ V.obj.ρ.stabilizer v) :
    Subtype.val ((levelInvariantsHom A φ hφ v hv).hom 1) = v :=
  (coe_levelInvariantsLift_hom_apply A φ hφ _ _ _).trans (one_smul A v)

variable {A φ hφ} in
/-- Morphisms from the trivial representation of `Q` to `V^{ker φ}` are equal if their values at `1`
are equal in `V`. -/
theorem trivial_hom_levelInvariantsFunctor_ext {V : SmoothRep.{u} A G}
    {f g : Rep.trivial A Q A ⟶ (levelInvariantsFunctor A φ hφ).obj V}
    (h : (Subtype.val (f.hom 1) : V.obj) = Subtype.val (g.hom 1)) : f = g := by
  refine (Rep.trivialHomEquivInvariants _).injective (Subtype.ext ?_)
  rw [Rep.coe_trivialHomEquivInvariants_apply, Rep.coe_trivialHomEquivInvariants_apply]
  exact levelInvariantsFunctor_obj_ext h

/-! ### The whole group as the subgroup -/

section Top

variable {ρ : G →ₜ* Q} (hρ : IsOpenQuotientMap ρ)

/-- The invariants of a smooth representation of `G` under the kernel of `ρ : G → Q` do not change
if `G` is seen as a subgroup of itself. -/
noncomputable def smoothLevelInvariantsFunctorTopIso :
    kerInvariantsFunctor.{w} A ρ hρ ≅
      smoothLevelInvariantsFunctor A _ hρ.comp_subgroupSubtype_top :=
  have := isIso_kerInvariantsFunctorToRes.{w} A ρ hρ hρ.comp_subgroupSubtype_top _ rfl
    fun x hx ↦ ⟨⟨x, Subgroup.mem_top x⟩, by
      simpa [TauCeti.ContinuousMonoidHom.mk_subtype_eq_subgroupSubtype] using hx, rfl⟩
  -- The target is the target of `kerInvariantsFunctorToRes` by `smoothLevelInvariantsFunctor_def`.
  -- The instance is given explicitly because its search does not unfold the functor.
  @asIso _ _ _ _ (kerInvariantsFunctorToRes A ρ hρ hρ.comp_subgroupSubtype_top _ rfl)
    this

/-- The isomorphism `smoothLevelInvariantsFunctorTopIso` does not change the vector of `V`. -/
@[simp↓]
theorem coe_smoothLevelInvariantsFunctorTopIso_hom_app_hom_hom_apply (V : SmoothRep.{w} A G)
    (v : ((kerInvariantsFunctor A ρ hρ).obj V).obj) :
    Subtype.val (((smoothLevelInvariantsFunctorTopIso A hρ).hom.app V).hom.hom v) =
      (Subtype.val v : V.obj) :=
  coe_kerInvariantsFunctorToRes_app_hom_hom_apply A ρ hρ _ _ rfl V v

/-- The inverse of `smoothLevelInvariantsFunctorTopIso` does not change the vector of `V`. -/
@[simp↓]
theorem coe_smoothLevelInvariantsFunctorTopIso_inv_app_hom_hom_apply (V : SmoothRep.{w} A G)
    (v : ((smoothLevelInvariantsFunctor A _ hρ.comp_subgroupSubtype_top).obj V).obj) :
    Subtype.val (p := (· ∈ invariants (V.obj.ρ.comp (ρ : G →* Q).ker.subtype)))
      (((smoothLevelInvariantsFunctorTopIso A hρ).inv.app V).hom.hom v) = Subtype.val v := by
  have hv := congr(($((smoothLevelInvariantsFunctorTopIso A hρ).inv_hom_id_app V)).hom.hom v)
  rw [comp_hom_hom_apply, id_hom_hom_apply] at hv
  exact (coe_smoothLevelInvariantsFunctorTopIso_hom_app_hom_hom_apply A hρ V _).symm.trans
    (congrArg Subtype.val hv)

end Top

/-! ### Trivial coefficients -/

section Trivial

variable (W : Type w) [AddCommGroup W] [Module A W]

/-- For the trivial representation of `G` on `W`, all of `W` is invariant under `ker φ`, and `Q`
acts trivially on it. -/
noncomputable def levelInvariantsTrivialIso :
    Rep.trivial A Q W ≅ (levelInvariantsFunctor A φ hφ).obj (of (trivial A G W)) :=
  -- The restriction to `U` of the trivial representation of `G` is by definition trivial.
  Rep.mkIso (ρ := trivial A Q W)
    (σ := ((levelInvariantsFunctor A φ hφ).obj (of (trivial A G W))).ρ)
    (.mk (invariantsTrivialEquiv (A := A) (V := W) (φ : U →* Q).ker).symm fun q ↦ by
      obtain ⟨x, rfl⟩ := hφ.surjective q
      exact LinearMap.ext fun w ↦ levelInvariantsFunctor_obj_ext
        (coe_levelInvariantsFunctor_obj_ρ_apply A φ hφ (of (trivial A G W)) x _).symm)

/-- The isomorphism `levelInvariantsTrivialIso` does not change the vector of `W`. -/
@[simp]
theorem coe_levelInvariantsTrivialIso_hom_hom_apply (w : W) :
    Subtype.val ((levelInvariantsTrivialIso A φ hφ W).hom.hom w) = w :=
  coe_invariantsTrivialEquiv_symm_apply (A := A) (φ : U →* Q).ker w

/-- The inverse of `levelInvariantsTrivialIso` does not change the vector of `W`. -/
@[simp]
theorem levelInvariantsTrivialIso_inv_hom_apply
    (v : (levelInvariantsFunctor A φ hφ).obj (of (trivial A G W))) :
    (levelInvariantsTrivialIso A φ hφ W).inv.hom v = Subtype.val v :=
  have h := invariantsTrivialEquiv_apply (A := A) (V := W) (φ : U →* Q).ker
  h v

end Trivial

/-! ### Change of the subgroup -/

section Change

variable {A φ} {U' : Subgroup G}

section Inclusion

variable {Q' : Type v₂} [Group Q'] [TopologicalSpace Q']
  {φ' : U' →ₜ* Q'} (hφ' : IsOpenQuotientMap φ')
  (hU : U' ≤ U) (f : Q' →* Q) (hf : ∀ x, f (φ' x) = φ (Subgroup.inclusion hU x))

include hf in
/-- The inclusion of `V^{ker φ}` in `V` intertwines the action of `φ' x`, through `f`, with that of
`x ∈ U'`. -/
private theorem levelInvariantsSubtype_res_ρ_apply (V : SmoothRep.{w} A G) (x : U')
    (v : (levelInvariantsFunctor A φ hφ).obj V) :
    levelInvariantsSubtype A φ hφ V
        ((Rep.res f ((levelInvariantsFunctor A φ hφ).obj V)).ρ (φ' x) v) =
      V.obj.ρ (x : G) (levelInvariantsSubtype A φ hφ V v) :=
  (congrArg (fun q ↦ Subtype.val (((levelInvariantsFunctor A φ hφ).obj V).ρ q v)) (hf x)).trans
    (coe_levelInvariantsFunctor_obj_ρ_apply A φ hφ V _ v)

/-- The inclusion `V^{ker φ} ⊆ V^{ker φ'}`, for `U' ≤ U` and quotients `φ : U → Q` and
`φ' : U' → Q'` with a homomorphism `f : Q' →* Q` such that `f ∘ φ' = φ` on `U'`. It is a natural
map of representations of `Q'`. -/
noncomputable def levelInvariantsInclusion :
    levelInvariantsFunctor A φ hφ ⋙ Rep.resFunctor f ⟶ levelInvariantsFunctor A φ' hφ' where
  app V := levelInvariantsLift A φ' hφ' (M := Rep.res f ((levelInvariantsFunctor A φ hφ).obj V))
    (levelInvariantsSubtype A φ hφ V) (levelInvariantsSubtype_res_ρ_apply hφ hU f hf V)
  -- Both composites apply the underlying map of the morphism to a vector.
  naturality _ _ g := levelInvariantsFunctor_hom_ext fun v ↦
    (coe_levelInvariantsLift_hom_apply A φ' hφ' _ _ _).trans
      (congrArg g.hom.hom (coe_levelInvariantsLift_hom_apply A φ' hφ' _ _ v)).symm

/-- The inclusion `levelInvariantsInclusion` does not change the vector of `V`. This is a `simp↓`
lemma because `simp` rewrites the functor objects in the type of its left-hand side. -/
@[simp↓]
theorem coe_levelInvariantsInclusion_app_hom_apply (V : SmoothRep.{w} A G)
    (v : (levelInvariantsFunctor A φ hφ).obj V) :
    Subtype.val (((levelInvariantsInclusion hφ hφ' hU f hf).app V).hom v) = Subtype.val v :=
  coe_levelInvariantsLift_hom_apply A φ' hφ'
    (M := Rep.res f ((levelInvariantsFunctor A φ hφ).obj V)) (levelInvariantsSubtype A φ hφ V)
      (levelInvariantsSubtype_res_ρ_apply hφ hU f hf V) v

/-- The inclusion of `V^{ker φ}` in itself is the identity. Restriction along the identity of `Q` is
by definition the identity functor. -/
@[simp]
theorem levelInvariantsInclusion_refl_app (V : SmoothRep.{w} A G) :
    (levelInvariantsInclusion hφ hφ le_rfl (MonoidHom.id Q) fun _ ↦ rfl).app V =
      𝟙 ((levelInvariantsFunctor A φ hφ).obj V) :=
  levelInvariantsFunctor_hom_ext
    (coe_levelInvariantsInclusion_app_hom_apply hφ hφ le_rfl (MonoidHom.id Q) (fun _ ↦ rfl) V)

/-- For `U'' ≤ U' ≤ U`, the composite of the inclusions `V^{ker φ} ⊆ V^{ker φ'} ⊆ V^{ker φ''}` is
the inclusion attached to the composite homomorphism. -/
@[reassoc (attr := simp)]
theorem levelInvariantsInclusion_comp_app {U'' : Subgroup G} {Q'' : Type v₃} [Group Q'']
    [TopologicalSpace Q''] {φ'' : U'' →ₜ* Q''} (hφ'' : IsOpenQuotientMap φ'')
    (hU' : U'' ≤ U') (f' : Q'' →* Q')
    (hf' : ∀ x, f' (φ'' x) = φ' (Subgroup.inclusion hU' x)) (V : SmoothRep.{w} A G) :
    Rep.resMap f' ((levelInvariantsInclusion hφ hφ' hU f hf).app V) ≫
        (levelInvariantsInclusion hφ' hφ'' hU' f' hf').app V =
      (levelInvariantsInclusion hφ hφ'' (hU'.trans hU) (f.comp f') fun x ↦
        (congrArg f (hf' x)).trans (hf _)).app V :=
  levelInvariantsFunctor_hom_ext fun v ↦
    -- Neither inclusion, nor restriction along `f'`, changes the vector of `V`.
    ((coe_levelInvariantsInclusion_app_hom_apply hφ' hφ'' hU' f' hf' V _).trans
      (coe_levelInvariantsInclusion_app_hom_apply hφ hφ' hU f hf V v)).trans
        (coe_levelInvariantsInclusion_app_hom_apply hφ hφ'' _ _ _ V v).symm

end Inclusion

variable {S : Subgroup Q} {φ' : U' →ₜ* S} (hφ' : IsOpenQuotientMap φ')
  (hU : U' ≤ U) (hS : ∀ x, (φ' x : Q) = φ (Subgroup.inclusion hU x))
  (hU' : ∀ x : U, φ x ∈ S → (x : G) ∈ U')

/-- If `U'` is the preimage under `φ : U → Q` of a subgroup `S` of `Q`, and `φ' : U' → S` is the
restriction of `φ`, then `V^{ker φ'} = V^{ker φ}` as representations of `S`, naturally in `V`. -/
noncomputable def levelInvariantsIso :
    levelInvariantsFunctor A φ' hφ' ≅ levelInvariantsFunctor A φ hφ ⋙ Rep.resFunctor S.subtype where
  hom :=
    { app V :=
        let f : (levelInvariantsFunctor A φ' hφ').obj V →ₗ[A]
            (levelInvariantsFunctor A φ hφ).obj V :=
          -- A vector fixed by `ker φ'` is fixed by `ker φ`, which is contained in `U'`.
          (levelInvariantsSubtype A φ' hφ' V).codRestrict
              (invariants ((V.obj.ρ.comp U.subtype).comp
                (φ : U →* Q).ker.subtype)) fun v x ↦ by
          have hx : φ (x : U) = 1 := x.property
          exact v.property ⟨⟨x, hU' x (hx ▸ S.one_mem)⟩, Subtype.ext ((hS _).trans hx)⟩
        Rep.ofHom ⟨f, fun q ↦ by
          obtain ⟨x, rfl⟩ := hφ'.surjective q
          refine LinearMap.ext fun v ↦ levelInvariantsFunctor_obj_ext (V := V) ?_
          exact (coe_levelInvariantsFunctor_obj_ρ_apply A φ' hφ' V x v).trans
            ((congrArg (fun q ↦ Subtype.val (((levelInvariantsFunctor A φ hφ).obj V).ρ q (f v)))
              (hS x)).trans (coe_levelInvariantsFunctor_obj_ρ_apply A φ hφ V _ (f v))).symm⟩
      -- Both composites apply the underlying map of the morphism to a vector.
      naturality _ _ _ := rfl }
  inv := levelInvariantsInclusion hφ hφ' hU S.subtype hS
  -- Neither map changes the underlying vector of `V`.
  hom_inv_id := NatTrans.ext (funext fun V ↦ levelInvariantsFunctor_hom_ext fun _ ↦
    coe_levelInvariantsInclusion_app_hom_apply hφ hφ' hU S.subtype hS V _)
  inv_hom_id := NatTrans.ext (funext fun V ↦ Rep.hom_ext (IntertwiningMap.ext
    (LinearMap.ext fun v ↦ levelInvariantsFunctor_obj_ext (φ := φ) (hφ := hφ) (V := V)
      (coe_levelInvariantsInclusion_app_hom_apply hφ hφ' hU S.subtype hS V v))))

/-- The isomorphism `levelInvariantsIso` does not change the vector of `V`. This is a `simp↓` lemma
because `simp` rewrites the functor objects in the type of its left-hand side. -/
@[simp↓]
theorem coe_levelInvariantsIso_hom_app_hom_apply (V : SmoothRep.{w} A G)
    (v : (levelInvariantsFunctor A φ' hφ').obj V) :
    Subtype.val (((levelInvariantsIso hφ hφ' hU hS hU').hom.app V).hom v) = Subtype.val v :=
  (rfl)

/-- The inverse of `levelInvariantsIso` is the inclusion `levelInvariantsInclusion`. -/
@[simp]
theorem levelInvariantsIso_inv :
    (levelInvariantsIso (A := A) hφ hφ' hU hS hU').inv =
      levelInvariantsInclusion hφ hφ' hU S.subtype hS :=
  (rfl)

end Change

end Functor

/-! ### Admissible representations -/

section Admissible

variable (A : Type u) [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  {U : OpenSubgroup G} {Q : Type v₁} [Group Q] [TopologicalSpace Q]
  (φ : (U : Subgroup G) →ₜ* Q) (hφ : IsOpenQuotientMap φ)

/-- If `U` is open, `Q` is discrete, `ker φ` is compact and `V` is admissible, then `V^{ker φ}` is
finitely generated: `ker φ` is a compact open subgroup of `G`. -/
theorem moduleFinite_levelInvariantsFunctor_obj [DiscreteTopology Q]
    [CompactSpace (φ : (U : Subgroup G) →* Q).ker] (V : SmoothRep.{w} A G)
    [IsAdmissible V.obj.ρ] : Module.Finite A ((levelInvariantsFunctor A φ hφ).obj V) := by
  obtain ⟨K, hKφ⟩ := φ.exists_compactOpenSubgroup_eq_map_ker
  have hf := IsAdmissible.finite_invariants (ρ := V.obj.ρ) K.toOpenSubgroup K.isCompact
  rw [hKφ, ← invariants_comp_comp_subtype] at hf
  exact hf

end Admissible

/-! ### The left adjoint, for an open subgroup -/

section SmoothAdjunction

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {U : Subgroup G} {Q : Type v₁} [Group Q] [TopologicalSpace Q]
  {φ : U →ₜ* Q} (hφ : IsOpenQuotientMap φ) (hU : IsOpen (U : Set G))

/-- **The adjunction for the smooth representation on the invariants under `ker φ`**, for a quotient
`Q` of an open subgroup `U`: the functor `smoothLevelInvariantsFunctor` is right adjoint to
inflation from `Q` to `U` followed by compact induction from `U` to `G`. -/
noncomputable def smoothLevelInvariantsAdjunction :
    resFunctor.{max v w} A φ ⋙ cIndFunctor.{u, v, w} A U ⊣
      smoothLevelInvariantsFunctor.{max v w} A φ hφ :=
  (resKerInvariantsAdjunction A φ hφ).comp (cIndResAdjunction hU)

/-- Under the adjunction, a `G`-map `f : c-Ind_U^G M ⟶ V` corresponds to the map `M ⟶ V^{ker φ}`
that sends `m` to the value of `f` at the function supported on `U` with value `m` at `1`. -/
theorem coe_smoothLevelInvariantsAdjunction_homEquiv_apply_hom_hom_apply
    {M : SmoothRep.{max v w} A Q} {V : SmoothRep.{max v w} A G}
    (f : (cIndFunctor.{u, v, w} A U).obj ((resFunctor.{max v w} A φ).obj M) ⟶ V) (m : M.obj) :
    Subtype.val (((smoothLevelInvariantsAdjunction hφ hU).homEquiv M V f).hom.hom m) =
      f.hom.hom ((cIndUnit hU ((resFunctor.{max v w} A φ).obj M)).hom.hom m) := by
  have h : (smoothLevelInvariantsAdjunction hφ hU).homEquiv M V f =
      (resKerInvariantsAdjunction A φ hφ).homEquiv M _ ((cIndResAdjunction hU).homEquiv _ V f) :=
    DFunLike.congr_fun (congrFun (congrFun (Adjunction.comp_homEquiv
      (resKerInvariantsAdjunction.{max v w} A φ hφ) (cIndResAdjunction.{u, v, w} hU)) M) V) f
  -- `rw` cannot use `h` and the lemmas on values: it does not see through the composite functor
  -- `smoothLevelInvariantsFunctor` in the types.
  refine (congrArg (fun g : M ⟶ (smoothLevelInvariantsFunctor A φ hφ).obj V ↦
    Subtype.val (g.hom.hom m)) h).trans ?_
  refine (coe_resKerInvariantsAdjunction_homEquiv_apply_hom_hom_apply A φ hφ _ m).trans ?_
  refine congr(($(cIndResAdjunction_homEquiv_apply hU f)).hom.hom m).trans ?_
  exact (comp_hom_hom_apply _ _ _).trans (resFunctor_map_hom_hom_apply _ f _)

end SmoothAdjunction

section Adjunction

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  {U : OpenSubgroup G} {Q : Type v₁} [Group Q] [TopologicalSpace Q]
  {φ : (U : Subgroup G) →ₜ* Q} (hφ : IsOpenQuotientMap φ)

/-- **The adjunction for the invariants under `ker φ`**, for a discrete quotient `Q` of an open
subgroup `U`: the functor `levelInvariantsFunctor` is right adjoint to inflation from `Q` to `U`
followed by compact induction from `U` to `G`. Every representation of `Q` is smooth, so the
inverse of the inclusion `ι A Q` regards it as a smooth representation. -/
noncomputable def levelInvariantsAdjunction [SeparatelyContinuousMul G] [DiscreteTopology Q] :
    (ι.{max v w} A Q).inv ⋙ resFunctor.{max v w} A φ ⋙ cIndFunctor.{u, v, w} A (U : Subgroup G) ⊣
      levelInvariantsFunctor.{max v w} A φ hφ :=
  (ι.{max v w} A Q).asEquivalence.symm.toAdjunction.comp
    (smoothLevelInvariantsAdjunction hφ U.isOpen)

/-- Under the adjunction, a `G`-map `f : c-Ind_U^G M ⟶ V` corresponds to the map `M ⟶ V^{ker φ}`
that sends `m` to the value of `f` at the function supported on `U` with value `m` at `1`. The
isomorphism `counitInv` regards `m` as a vector of the smooth representation attached to `M`. -/
theorem coe_levelInvariantsAdjunction_homEquiv_apply_hom_apply [SeparatelyContinuousMul G]
    [DiscreteTopology Q] {M : Rep.{max v w} A Q} {V : SmoothRep.{max v w} A G}
    (f : ((ι.{max v w} A Q).inv ⋙ resFunctor.{max v w} A φ ⋙
      cIndFunctor.{u, v, w} A (U : Subgroup G)).obj M ⟶ V)
    (m : M) :
    Subtype.val (((levelInvariantsAdjunction hφ).homEquiv M V f).hom m) =
      f.hom.hom ((cIndUnit U.isOpen
        ((resFunctor.{max v w} A φ).obj ((ι.{max v w} A Q).inv.obj M))).hom.hom
          (((ι.{max v w} A Q).asEquivalence.counitInv.app M).hom m)) := by
  have h : (levelInvariantsAdjunction hφ).homEquiv M V f =
      (ι.{max v w} A Q).asEquivalence.counitInv.app M ≫ (ι A Q).map
        ((smoothLevelInvariantsAdjunction hφ U.isOpen).homEquiv ((ι A Q).inv.obj M) V f) := by
    have h₁ := congr($(Adjunction.comp_homEquiv (ι.{max v w} A Q).asEquivalence.symm.toAdjunction
      (smoothLevelInvariantsAdjunction hφ U.isOpen)) M V f)
    exact h₁.trans (Adjunction.homEquiv_unit _ _ _ _)
  rw [h]
  -- The left side is a composite of morphisms, which acts on vectors as the composite of functions.
  exact coe_smoothLevelInvariantsAdjunction_homEquiv_apply_hom_hom_apply hφ U.isOpen
    (M := (ι.{max v w} A Q).inv.obj M) (V := V) f
      (((ι.{max v w} A Q).asEquivalence.counitInv.app M).hom m)

end Adjunction

/-! The trivial representation `A` lives in the universe of `A`, so `G` does too. -/

section AdjunctionTrivial

variable {A : Type u} [CommRing A] {G : Type u} [Group G] [TopologicalSpace G]
  {U : OpenSubgroup G} {Q : Type v₁} [Group Q] [TopologicalSpace Q]
  {φ : (U : Subgroup G) →ₜ* Q} (hφ : IsOpenQuotientMap φ)

/-- The inflation to `U` of the trivial representation of `Q` is trivial. The coefficients are
lifted to match `cIndTrivialIso`. -/
private noncomputable def inflationTrivialIso [DiscreteTopology Q] :
    (resFunctor.{u} A φ).obj ((ι.{u} A Q).inv.obj (Rep.trivial A Q A)) ≅
      of (trivial A (U : Subgroup G) (ULift.{u} A)) :=
  (resFunctor.{u} A φ).mapIso (Y := of (trivial A Q A))
    ((ι.{u} A Q).preimageIso ((ι.{u} A Q).asEquivalence.counitIso.app (Rep.trivial A Q A))) ≪≫
      mkIso ULift.moduleEquiv.symm fun _ ↦ rfl

/-- The isomorphism `inflationTrivialIso` is the identity on vectors, up to the isomorphism
`counitInv` that regards a representation of `Q` as smooth. -/
private theorem inflationTrivialIso_hom_counitInv [DiscreteTopology Q] (a : A) :
    (inflationTrivialIso (A := A) (φ := φ)).hom.hom.hom
      (((ι.{u} A Q).asEquivalence.counitInv.app (Rep.trivial A Q A)).hom a) = ULift.up a := by
  have h : (ι.{u} A Q).map ((ι.{u} A Q).preimage (Y := of (trivial A Q A))
      ((ι.{u} A Q).asEquivalence.counit.app (Rep.trivial A Q A))) =
        (ι.{u} A Q).asEquivalence.counit.app (Rep.trivial A Q A) := (ι.{u} A Q).map_preimage _
  -- Restriction along `φ` does not change the underlying map.
  exact congrArg ULift.up ((congrArg (fun g ↦ g.hom
      (((ι.{u} A Q).asEquivalence.counitInv.app (Rep.trivial A Q A)).hom a)) h).trans
    congr(($((ι.{u} A Q).asEquivalence.counitIso.inv_hom_id_app (Rep.trivial A Q A))).hom a))

/-- The left adjoint of the invariants under `ker φ` sends the trivial representation of `Q` to the
permutation representation `A[G ⧸ U]`. -/
noncomputable def levelInvariantsAdjunctionTrivialIso [SeparatelyContinuousMul G]
    [DiscreteTopology Q] :
    ((ι.{u} A Q).inv ⋙ resFunctor.{u} A φ ⋙ cIndFunctor.{u, u, u} A (U : Subgroup G)).obj
      (Rep.trivial A Q A) ≅ of (ofMulAction A G (G ⧸ (U : Subgroup G))) :=
  (cIndFunctor.{u, u, u} A (U : Subgroup G)).mapIso inflationTrivialIso ≪≫
    cIndTrivialIso A U

/-- The adjunct of the isomorphism `levelInvariantsAdjunctionTrivialIso` sends `1` to the identity
coset `U`. -/
theorem coe_levelInvariantsAdjunction_homEquiv_trivialIso_hom_hom_one [SeparatelyContinuousMul G]
    [DiscreteTopology Q] :
    (Subtype.val (((levelInvariantsAdjunction hφ).homEquiv _ _
        (levelInvariantsAdjunctionTrivialIso (A := A) (φ := φ)).hom).hom (1 : A)) :
          MonoidAlgebra A (G ⧸ (U : Subgroup G))) =
      MonoidAlgebra.single ((1 : G) : G ⧸ (U : Subgroup G)) (1 : A) := by
  refine (coe_levelInvariantsAdjunction_homEquiv_apply_hom_apply hφ (M := Rep.trivial A Q A)
    (levelInvariantsAdjunctionTrivialIso (A := A) (φ := φ)).hom (1 : A)).trans ?_
  let x := ((ι.{u} A Q).asEquivalence.counitInv.app (Rep.trivial A Q A)).hom (1 : A)
  -- The identity-coset embedding is natural, here for `inflationTrivialIso`.
  have h : ((cIndFunctor.{u, u, u} A (U : Subgroup G)).map
      (inflationTrivialIso (A := A) (φ := φ)).hom).hom.hom ((cIndUnit U.isOpen _).hom.hom x) =
        (cIndUnit U.isOpen (of (trivial A (U : Subgroup G) (ULift.{u} A)))).hom.hom (ULift.up 1) :=
    congr(($(cIndUnit_naturality U.isOpen (inflationTrivialIso (A := A) (φ := φ)).hom)).hom.hom
      x).symm.trans (congrArg (cIndUnit U.isOpen _).hom.hom (inflationTrivialIso_hom_counitInv 1))
  exact (congrArg (cIndTrivialIso A U).hom.hom.hom (h.trans (cIndUnit_hom_hom_apply _ _ _))).trans
    (cIndTrivialIso_hom_compactInductionUnit A U (ULift.up 1))

end AdjunctionTrivial

end TauCeti.SmoothRep
