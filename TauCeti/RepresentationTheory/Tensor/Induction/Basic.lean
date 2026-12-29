/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Res
public import TauCeti.GroupTheory.Perm.WreathProduct.Monomial
public import TauCeti.LinearAlgebra.PiTensorProduct.Slot.Sum
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Basic

/-!
# Tensor induction of representations

Let a group `D` act linearly on an `R`-module `M`, and let `ι` be an index type. The permutation
wreath product `(ι → D) ⋊ Equiv.Perm ι` acts on the indexed tensor power `⨂[R] i : ι, M`: its
base coordinate at `i` acts on the `i`-th tensor factor, and its top permutation reindexes the
factors. On pure tensors the action is

```text
(a, σ) • (⨂ₜ i, m i) = ⨂ₜ i, a i • m (σ⁻¹ i).
```

This construction is functorial in the `D`-representation. Composing it with the monomial
homomorphism attached to a transversal of `U ≤ G` gives tensor induction from `U` to `G`.
The underlying representations and intertwining maps work over every commutative semiring. The
bundled `Rep` functors use a commutative ring, because the empty indexed tensor product need not be
an additive group over a semiring. Characteristic two is needed only later, when tensor induction
is applied to the sign-free Evens norm.

An endomorphism of `M` commuting with `D`, applied in one tensor factor at a time and summed (the
slot sum of `TauCeti.PiTensorProduct.slotSum`), commutes with the wreath-product action, because
the slot sum does not depend on how the factors are indexed. Likewise a grading of `M` preserved
by `D` gives a total-degree grading of the tensor power preserved by the wreath product. These are
the differential and the grading of the tensor induction of a complex.

## Main definitions

* `Representation.wreathTensor`: the wreath-product representation on an indexed tensor power.
* `Representation.IntertwiningMap.wreathTensor` and `Representation.Equiv.wreathTensor`: the
  intertwining map, or the equivalence, acting in every tensor factor.
* `Rep.wreathTensorFunctor`: its functorial form on representation categories.
* `Subgroup.tensorInducedRepresentation`: tensor induction along a chosen transversal.
* `Subgroup.tensorInductionFunctor`: tensor induction along a subgroup with a chosen transversal.
* `Representation.IntertwiningMap.tensorInducedSlotSum`: the slot sum of an intertwining
  endomorphism, as an intertwining endomorphism of tensor induction.

## Main results

* `Representation.slotSum_comp_wreathTensor`: the slot sum of an endomorphism commuting with the
  action commutes with the wreath-product action.
* `Representation.isHomogeneous_wreathTensor`: the wreath-product action preserves the total
  degree of a tensor power of a graded module whose grading the action preserves.

## References

* L. Evens, "A generalization of the transfer map in the cohomology of groups",
  *Transactions of the American Mathematical Society* 108 (1963), §§2–5.
-/

public section

open CategoryTheory
open scoped TensorProduct

universe u v w x y z

namespace Representation

variable {R : Type u} {D : Type v} {M : Type w}
variable [CommSemiring R] [Group D] [AddCommMonoid M] [Module R M]

/-- The representation of the permutation wreath product on an indexed tensor power. The base
group acts coordinatewise and the top symmetric group permutes the tensor factors. -/
noncomputable def wreathTensor (ρ : Representation R D M) (ι : Type x) :
    Representation R (TauCeti.WreathProduct D ι) (⨂[R] _ : ι, M) where
  toFun a := PiTensorProduct.map (fun i ↦ ρ (a.left i)) ∘ₗ
    (PiTensorProduct.reindex R (fun _ : ι ↦ M) a.right).toLinearMap
  map_one' := by
    ext m
    simp
    congr 1
  map_mul' a b := by
    ext m
    simp [TauCeti.PermutationWreathProduct.mul_left]
    congr 1

/-- The wreath-product action on a pure tensor applies the base coordinate after reindexing by
the inverse of the top permutation. -/
@[simp]
theorem wreathTensor_apply_tprod (ρ : Representation R D M) (ι : Type x)
    (a : TauCeti.WreathProduct D ι) (m : ι → M) :
    ρ.wreathTensor ι a (PiTensorProduct.tprod R m) =
      PiTensorProduct.tprod R fun i ↦ ρ (a.left i) (m (a.right.symm i)) := by
  simp [wreathTensor]

/-- The base subgroup of the wreath product acts independently in each tensor factor.

This derived normal form is an explicit rewrite lemma rather than a simp lemma, since
`wreathTensor_apply_tprod` already simplifies its left-hand side. -/
theorem wreathTensor_inl_apply_tprod (ρ : Representation R D M) (ι : Type x)
    (a : ι → D) (m : ι → M) :
    ρ.wreathTensor ι (SemidirectProduct.inl a) (PiTensorProduct.tprod R m) =
      PiTensorProduct.tprod R fun i ↦ ρ (a i) (m i) := by
  rw [wreathTensor_apply_tprod]
  congr 1

/-- The top symmetric subgroup of the wreath product acts by reindexing tensor factors.

This derived normal form is an explicit rewrite lemma rather than a simp lemma, since
`wreathTensor_apply_tprod` already proves it by simplification. -/
theorem wreathTensor_inr_apply_tprod (ρ : Representation R D M) (ι : Type x)
    (σ : Equiv.Perm ι) (m : ι → M) :
    ρ.wreathTensor ι (SemidirectProduct.inr σ) (PiTensorProduct.tprod R m) =
      PiTensorProduct.tprod R fun i ↦ m (σ.symm i) := by
  simp

/-- The wreath-product action is reindexing by the top permutation followed by the base coordinates
in every tensor factor. -/
theorem wreathTensor_apply (ρ : Representation R D M) (ι : Type x)
    (a : TauCeti.WreathProduct D ι) :
    ρ.wreathTensor ι a = PiTensorProduct.map (fun i ↦ ρ (a.left i)) ∘ₗ
      (PiTensorProduct.reindex R (fun _ : ι ↦ M) a.right).toLinearMap :=
  (rfl)

/-- The slot sum of an endomorphism commuting with the action of `D` commutes with the
wreath-product action: it commutes with the base coordinates factor by factor, and the slot sum
does not depend on how the tensor factors are indexed. -/
theorem slotSum_comp_wreathTensor {ι : Type x} [Fintype ι] [DecidableEq ι]
    (ρ : Representation R D M) {f : Module.End R M} (hf : ∀ g, f ∘ₗ ρ g = ρ g ∘ₗ f)
    (a : TauCeti.WreathProduct D ι) :
    TauCeti.PiTensorProduct.slotSum ι (fun _ ↦ f) ∘ₗ ρ.wreathTensor ι a =
      ρ.wreathTensor ι a ∘ₗ TauCeti.PiTensorProduct.slotSum ι (fun _ ↦ f) := by
  rw [wreathTensor_apply, ← LinearMap.comp_assoc,
    TauCeti.PiTensorProduct.slotSum_comp_map _ fun i ↦ hf _, LinearMap.comp_assoc,
    TauCeti.PiTensorProduct.slotSum_comp_reindex (fun _ : ι ↦ f) a.right,
    LinearMap.comp_assoc]

/-- If every element of `D` acts by a map preserving the degrees of a grading of `M`, then the
wreath-product action preserves the total degree of the tensor power. -/
theorem isHomogeneous_wreathTensor {ι : Type x} [Fintype ι] {A : Type*} [AddCommMonoid A]
    {ℳ : A → Submodule R M} (ρ : Representation R D M)
    (hρ : ∀ g, LinearMap.IsHomogeneous (ρ g) ℳ ℳ 0) (a : TauCeti.WreathProduct D ι) :
    LinearMap.IsHomogeneous (ρ.wreathTensor ι a)
      (TauCeti.PiTensorProduct.totalDegreePiece ι (fun _ ↦ ℳ))
      (TauCeti.PiTensorProduct.totalDegreePiece ι (fun _ ↦ ℳ)) 0 := by
  have h := (TauCeti.PiTensorProduct.isHomogeneous_map fun i ↦ hρ (a.left i)).comp
    (TauCeti.PiTensorProduct.isHomogeneous_reindex (ℳ := fun _ ↦ ℳ) a.right)
  rwa [Finset.sum_const_zero, add_zero, ← wreathTensor_apply] at h

variable {N : Type y} [AddCommMonoid N] [Module R N]
variable {ρ : Representation R D M} {τ : Representation R D N}

/-- Applying an intertwining map in every tensor factor intertwines the corresponding
wreath-product representations. -/
noncomputable def IntertwiningMap.wreathTensor (f : ρ.IntertwiningMap τ) (ι : Type x) :
    (ρ.wreathTensor ι).IntertwiningMap (τ.wreathTensor ι) where
  toLinearMap := PiTensorProduct.map fun _ ↦ f.toLinearMap
  isIntertwining' a := by
    ext m
    simp [wreathTensor_apply_tprod, f.isIntertwining]

/-- The tensor of an intertwining map acts factorwise on pure tensors. -/
@[simp]
theorem IntertwiningMap.wreathTensor_apply_tprod (f : ρ.IntertwiningMap τ) (ι : Type x)
    (m : ι → M) :
    f.wreathTensor ι (PiTensorProduct.tprod R m) =
      PiTensorProduct.tprod R fun i ↦ f (m i) := by
  simp [IntertwiningMap.wreathTensor]

/-- The underlying linear map applies the intertwining map in every tensor factor. -/
@[simp] theorem IntertwiningMap.wreathTensor_toLinearMap
    (f : ρ.IntertwiningMap τ) (ι : Type x) :
    (f.wreathTensor ι).toLinearMap = PiTensorProduct.map fun _ ↦ f.toLinearMap := by
  apply PiTensorProduct.ext
  ext m
  simp

/-- Tensoring the identity intertwining map gives the identity map. -/
@[simp]
theorem IntertwiningMap.wreathTensor_id (ι : Type x) :
    (IntertwiningMap.id ρ).wreathTensor ι = IntertwiningMap.id (ρ.wreathTensor ι) := by
  apply IntertwiningMap.ext
  exact PiTensorProduct.map_id

/-- Tensoring a composite of intertwining maps gives the composite of their tensors. -/
@[simp]
theorem IntertwiningMap.wreathTensor_comp {P : Type z} [AddCommMonoid P] [Module R P]
    {υ : Representation R D P} (g : τ.IntertwiningMap υ) (f : ρ.IntertwiningMap τ)
    (ι : Type x) :
    (g.comp f).wreathTensor ι = (g.wreathTensor ι).comp (f.wreathTensor ι) := by
  apply IntertwiningMap.ext
  exact PiTensorProduct.map_comp _ _

/-- Applying an equivalence of representations in every tensor factor gives an equivalence of the
corresponding wreath-product representations. -/
noncomputable def Equiv.wreathTensor (e : ρ.Equiv τ) (ι : Type x) :
    (ρ.wreathTensor ι).Equiv (τ.wreathTensor ι) :=
  .mk (PiTensorProduct.congr fun _ ↦ e.toLinearEquiv)
    (e.toIntertwiningMap.wreathTensor ι).isIntertwining'

/-- The tensor of an equivalence acts factorwise on pure tensors. -/
@[simp]
theorem Equiv.wreathTensor_apply_tprod (e : ρ.Equiv τ) (ι : Type x) (m : ι → M) :
    e.wreathTensor ι (PiTensorProduct.tprod R m) = PiTensorProduct.tprod R fun i ↦ e (m i) :=
  PiTensorProduct.congr_tprod _ m

/-- The intertwining map underlying the tensor of an equivalence is the tensor of the underlying
intertwining map. -/
@[simp]
theorem Equiv.toIntertwiningMap_wreathTensor (e : ρ.Equiv τ) (ι : Type x) :
    (e.wreathTensor ι).toIntertwiningMap = e.toIntertwiningMap.wreathTensor ι :=
  (rfl)

/-- Tensoring the identity equivalence gives the identity equivalence. -/
@[simp]
theorem Equiv.wreathTensor_refl (ι : Type x) :
    (Equiv.refl ρ).wreathTensor ι = Equiv.refl (ρ.wreathTensor ι) := by
  ext z
  simp [← coe_toIntertwiningMap]

/-- The inverse of the tensor of an equivalence is the tensor of the inverse. -/
@[simp]
theorem Equiv.wreathTensor_symm (e : ρ.Equiv τ) (ι : Type x) :
    (e.wreathTensor ι).symm = e.symm.wreathTensor ι :=
  (rfl)

/-- Tensoring a composite of equivalences gives the composite of their tensors. -/
@[simp]
theorem Equiv.wreathTensor_trans {P : Type z} [AddCommMonoid P] [Module R P]
    {υ : Representation R D P} (e : ρ.Equiv τ) (e' : τ.Equiv υ) (ι : Type x) :
    (e.trans e').wreathTensor ι = (e.wreathTensor ι).trans (e'.wreathTensor ι) := by
  ext z
  simp [← coe_toIntertwiningMap]

end Representation

namespace Rep

variable (R : Type u) (D : Type v) (ι : Type x)
variable [CommRing R] [Group D]

/-- Apply an intertwining map in every factor of a wreath-product tensor representation. -/
noncomputable def wreathTensorMap {A B : Rep.{w} R D} (f : A ⟶ B) :
    Rep.of (A.ρ.wreathTensor ι) ⟶ Rep.of (B.ρ.wreathTensor ι) :=
  Rep.ofHom (Representation.IntertwiningMap.wreathTensor
    (ρ := A.ρ) (τ := B.ρ) f.hom ι)

/-- Tensoring a representation morphism applies it in every factor of a pure tensor. -/
@[simp]
theorem wreathTensorMap_hom_apply_tprod {A B : Rep.{w} R D} (f : A ⟶ B) (m : ι → A.V) :
    (wreathTensorMap R D ι f).hom (PiTensorProduct.tprod R m) =
      PiTensorProduct.tprod R fun i ↦ f.hom (m i) :=
  Representation.IntertwiningMap.wreathTensor_apply_tprod f.hom ι m

/-- Tensoring an identity morphism gives the identity morphism. -/
@[simp]
theorem wreathTensorMap_id (A : Rep.{w} R D) :
    wreathTensorMap R D ι (𝟙 A) = 𝟙 (Rep.of (A.ρ.wreathTensor ι)) := by
  apply Rep.hom_ext
  exact Representation.IntertwiningMap.wreathTensor_id (R := R) (ρ := A.ρ) ι

/-- Tensoring representation morphisms preserves composition. -/
@[simp]
theorem wreathTensorMap_comp {A B C : Rep.{w} R D} (f : A ⟶ B) (g : B ⟶ C) :
    wreathTensorMap R D ι (f ≫ g) =
      wreathTensorMap R D ι f ≫ wreathTensorMap R D ι g := by
  apply Rep.hom_ext
  exact Representation.IntertwiningMap.wreathTensor_comp
    (R := R) (D := D) (ρ := A.ρ) (τ := B.ρ) (υ := C.ρ) g.hom f.hom ι

/-- Tensor power with its wreath-product action, functorial in the representation of the base
group. -/
@[expose] noncomputable def wreathTensorFunctor :
    Rep.{w} R D ⥤ Rep.{max u w x} R (TauCeti.WreathProduct D ι) where
  obj A := Rep.of (A.ρ.wreathTensor ι)
  map f := wreathTensorMap R D ι f
  map_id A := wreathTensorMap_id R D ι A
  map_comp f g := wreathTensorMap_comp R D ι f g

/-- The wreath tensor functor sends a representation to its indexed tensor power with the
wreath-product action. -/
@[simp]
theorem wreathTensorFunctor_obj (A : Rep.{w} R D) :
    (wreathTensorFunctor R D ι).obj A = Rep.of (A.ρ.wreathTensor ι) :=
  rfl

/-- The wreath tensor functor applies a representation morphism in every tensor factor. -/
@[simp]
theorem wreathTensorFunctor_map {A B : Rep.{w} R D} (f : A ⟶ B) :
    (wreathTensorFunctor R D ι).map f = wreathTensorMap R D ι f :=
  rfl

end Rep

namespace Subgroup

open TauCeti

variable {R : Type u} {G : Type v}

section

variable [CommSemiring R] [Group G]

/-- The representation obtained by tensor induction from a subgroup with a chosen transversal. -/
noncomputable def tensorInducedRepresentation (U : Subgroup G) (s : U.LeftTransversal)
    {M : Type w} [AddCommMonoid M] [Module R M] (ρ : Representation R U M) :
    Representation R G (⨂[R] _ : G ⧸ U, M) :=
  (ρ.wreathTensor (G ⧸ U)).comp (U.monomialHom s)

/-- The tensor-induced action is the wreath tensor action pulled back along the monomial
homomorphism. -/
theorem tensorInducedRepresentation_apply (U : Subgroup G) (s : U.LeftTransversal)
    {M : Type w} [AddCommMonoid M] [Module R M] (ρ : Representation R U M)
    (g : G) (z : ⨂[R] _ : G ⧸ U, M) :
    U.tensorInducedRepresentation s ρ g z =
      ρ.wreathTensor (G ⧸ U) (U.monomialHom s g) z := (rfl)

/-- The action of tensor induction on a pure tensor. The factor at the coset `x` is acted on by
the transversal word at `x`, while the tensor coordinates are translated by `g⁻¹`. -/
@[simp]
theorem tensorInducedRepresentation_apply_tprod (U : Subgroup G) (s : U.LeftTransversal)
    {M : Type w} [AddCommMonoid M] [Module R M] (ρ : Representation R U M)
    (g : G) (m : (G ⧸ U) → M) :
    U.tensorInducedRepresentation s ρ g (PiTensorProduct.tprod R m) =
      PiTensorProduct.tprod R fun x ↦
        ρ ((U.monomialHom s g).left x) (m (g⁻¹ • x)) := by
  rw [tensorInducedRepresentation, MonoidHom.comp_apply,
    Representation.wreathTensor_apply_tprod]
  congr 1
  funext x
  rw [← Equiv.Perm.coe_inv, Subgroup.monomialHom_right_inv]

/-- Tensor induction preserves equivariant pairings: the factorwise pairing
`PiTensorProduct.map₂` of a `U`-equivariant bilinear map is equivariant for the tensor-induced
actions of `G`. -/
theorem map₂_tensorInducedRepresentation (U : Subgroup G) (s : U.LeftTransversal)
    {M : Type w} {N : Type x} {P : Type y} [AddCommMonoid M] [Module R M] [AddCommMonoid N]
    [Module R N] [AddCommMonoid P] [Module R P] {ρ : Representation R U M}
    {τ : Representation R U N} {σ : Representation R U P} (f : M →ₗ[R] N →ₗ[R] P)
    (hf : ∀ u m n, f (ρ u m) (τ u n) = σ u (f m n)) (g : G) (a : ⨂[R] _ : G ⧸ U, M)
    (b : ⨂[R] _ : G ⧸ U, N) :
    PiTensorProduct.map₂ (fun _ ↦ f) (U.tensorInducedRepresentation s ρ g a)
        (U.tensorInducedRepresentation s τ g b) =
      U.tensorInducedRepresentation s σ g (PiTensorProduct.map₂ (fun _ ↦ f) a b) := by
  induction a using PiTensorProduct.induction_on with
  | smul_tprod r a =>
    induction b using PiTensorProduct.induction_on with
    | smul_tprod t b =>
      simp only [map_smul, LinearMap.smul_apply, tensorInducedRepresentation_apply_tprod,
        PiTensorProduct.map₂_tprod_tprod, hf]
    | add b c hb hc => simp only [map_add, hb, hc]
  | add a c ha hc => simp only [map_add, LinearMap.add_apply, ha, hc]

end

variable [CommRing R] [Group G]

/-- **Tensor induction from a subgroup**: tensor the representation over the left cosets and
restrict the resulting wreath-product representation along the monomial homomorphism associated
to a chosen transversal. -/
@[expose] noncomputable def tensorInductionFunctor (U : Subgroup G) (s : U.LeftTransversal) :
    Rep.{w} R U ⥤ Rep.{max u v w} R G :=
  Rep.wreathTensorFunctor R U (G ⧸ U) ⋙ Rep.resFunctor (U.monomialHom s)

/-- On objects, tensor induction is the tensor-power representation restricted along the
monomial homomorphism determined by the transversal. -/
@[simp]
theorem tensorInductionFunctor_obj (U : Subgroup G) (s : U.LeftTransversal)
    (A : Rep.{w} R U) :
    (U.tensorInductionFunctor (R := R) s).obj A =
      Rep.of (U.tensorInducedRepresentation s A.ρ) := by
  rw [tensorInductionFunctor, Functor.comp_obj, Rep.wreathTensorFunctor_obj,
    tensorInducedRepresentation]

/-- On morphisms, tensor induction applies the representation morphism in every factor of a pure
tensor. -/
@[simp]
theorem tensorInductionFunctor_map_hom_apply_tprod (U : Subgroup G) (s : U.LeftTransversal)
    {A B : Rep.{w} R U} (f : A ⟶ B) (m : G ⧸ U → A.V) :
    ((U.tensorInductionFunctor (R := R) s).map f).hom (PiTensorProduct.tprod R m) =
      PiTensorProduct.tprod R fun x ↦ f.hom (m x) :=
  Rep.wreathTensorMap_hom_apply_tprod R U (G ⧸ U) f m

end Subgroup

namespace Representation.IntertwiningMap

variable {R : Type u} {G : Type v} [CommSemiring R] [Group G]
  {U : Subgroup G} {M : Type w} {N : Type y}
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  {ρ : Representation R U M} {τ : Representation R U N}

/-- Tensoring an intertwining map in every factor intertwines tensor induction along the
same transversal. -/
noncomputable def tensorInduced (f : ρ.IntertwiningMap τ) (s : U.LeftTransversal) :
    (U.tensorInducedRepresentation s ρ).IntertwiningMap
      (U.tensorInducedRepresentation s τ) where
  toLinearMap := PiTensorProduct.map fun _ ↦ f.toLinearMap
  isIntertwining' g := (f.wreathTensor (G ⧸ U)).isIntertwining' (U.monomialHom s g)

/-- The underlying linear map of tensor induction applies the intertwining map in each factor. -/
@[simp] theorem tensorInduced_toLinearMap (f : ρ.IntertwiningMap τ) (s : U.LeftTransversal) :
    (f.tensorInduced s).toLinearMap = PiTensorProduct.map fun _ ↦ f.toLinearMap := (rfl)

/-- The tensor-induced intertwining map acts factorwise on pure tensors. -/
@[simp] theorem tensorInduced_apply_tprod (f : ρ.IntertwiningMap τ) (s : U.LeftTransversal)
    (m : G ⧸ U → M) :
    f.tensorInduced s (PiTensorProduct.tprod R m) =
      PiTensorProduct.tprod R fun i ↦ f (m i) :=
  f.wreathTensor_apply_tprod (G ⧸ U) m

/-- Tensor induction of the identity intertwining map is the identity map. -/
@[simp] theorem tensorInduced_id (s : U.LeftTransversal) :
    (IntertwiningMap.id ρ).tensorInduced s =
      IntertwiningMap.id (U.tensorInducedRepresentation s ρ) := by
  apply IntertwiningMap.ext
  -- Restriction along `monomialHom` changes the action, not the underlying linear map:
  -- `tensorInduced` and `wreathTensor` both reduce to the same `PiTensorProduct.map`.
  -- The identity maps also have definitionally equal `toLinearMap` projections.
  have h := congrArg IntertwiningMap.toLinearMap
    (IntertwiningMap.wreathTensor_id (ρ := ρ) (G ⧸ U))
  exact h

/-- Tensor induction of a composite intertwining map is the composite of the induced maps. -/
@[simp] theorem tensorInduced_comp {P : Type z} [AddCommMonoid P] [Module R P]
    {υ : Representation R U P} (g : τ.IntertwiningMap υ) (f : ρ.IntertwiningMap τ)
    (s : U.LeftTransversal) :
    (g.comp f).tensorInduced s = (g.tensorInduced s).comp (f.tensorInduced s) := by
  apply IntertwiningMap.ext
  -- Restriction along `monomialHom` changes the action, not the underlying linear maps:
  -- `tensorInduced` and `wreathTensor` both reduce to the same `PiTensorProduct.map`.
  -- Composition also has definitionally equal `toLinearMap` projections in both cases.
  have h := congrArg IntertwiningMap.toLinearMap
    (IntertwiningMap.wreathTensor_comp g f (G ⧸ U))
  exact h

/-- The slot sum of an intertwining endomorphism, which applies it in one coset factor at a time,
is an intertwining endomorphism of tensor induction. In characteristic two it is the differential
of the tensor induction of a complex. -/
noncomputable def tensorInducedSlotSum [Fintype (G ⧸ U)] [DecidableEq (G ⧸ U)]
    (f : ρ.IntertwiningMap ρ) (s : U.LeftTransversal) :
    (U.tensorInducedRepresentation s ρ).IntertwiningMap (U.tensorInducedRepresentation s ρ) where
  toLinearMap := TauCeti.PiTensorProduct.slotSum (G ⧸ U) (fun _ ↦ f.toLinearMap)
  isIntertwining' g := ρ.slotSum_comp_wreathTensor f.isIntertwining' (U.monomialHom s g)

/-- The underlying linear map of the tensor-induced slot sum is the slot sum. -/
@[simp] theorem tensorInducedSlotSum_toLinearMap [Fintype (G ⧸ U)] [DecidableEq (G ⧸ U)]
    (f : ρ.IntertwiningMap ρ) (s : U.LeftTransversal) :
    (f.tensorInducedSlotSum s).toLinearMap =
      TauCeti.PiTensorProduct.slotSum (G ⧸ U) (fun _ ↦ f.toLinearMap) := (rfl)

end Representation.IntertwiningMap
