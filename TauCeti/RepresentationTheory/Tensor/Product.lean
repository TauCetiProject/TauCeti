/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# The tensor product of two modules with the diagonal action

For abelian groups `X` and `U` on which a monoid `G` acts by additive maps, the type synonym
`TauCeti.DiagonalTensorProduct G X U` of `X ⊗[ℤ] U` carries the diagonal action
`g • (x ⊗ u) = (g • x) ⊗ (g • u)`. It is the module `Representation.asModule` of Mathlib's tensor
product representation `Representation.tprod`. It is a type synonym because on `X ⊗[ℤ] U` itself
a scalar action of `G` is the action on the left factor only.

For `X = X_*(S)` the cocharacter lattice of a torus `S` over a field `K` and `U = (Kˢ)ˣ`, written
additively, this is the Galois module of the points `S(Kˢ)`. When an element `g` acts trivially
on `X`, a basis of `X` indexed by a finite type `ι` identifies the product with `ι → U`
compatibly with `g` (`Module.Basis.diagonalTensorProductAddEquiv_smul_of_forall_smul_eq`). This
is the step from Hilbert 90 for a finite power of the units to Hilbert 90 for a torus split by a
Galois extension `E/K`, with `g` in the subgroup fixing `E`.

For a submonoid `S` of `G` that acts trivially on a finite free `ℤ`-module `X`, the `S`-invariants
of the product are `X ⊗[ℤ] U^S` (`TauCeti.DiagonalTensorProduct.tensorFixedPointsAddEquiv`). For
the torus this is the step from the invariants of `(Kˢ)ˣ` to the points `S(E) = X ⊗ Eˣ`. The
isomorphism commutes with each `g : G` that acts on `U^S` compatibly with its action on `U`
(`TauCeti.DiagonalTensorProduct.coe_tensorFixedPointsAddEquiv_map`).

When `G` carries a topology and acts continuously on the discrete modules `X` and `U`, the
product with the discrete topology is again a discrete `G`-module
(`TauCeti.DiagonalTensorProduct.continuousSMul`).

The type synonym, its diagonal action and the discreteness instance follow the diagonal action on
tensor powers `TauCeti.DiagonalTensorPower` and its instance
`TauCeti.DiagonalTensorPower.continuousSMul`. The compatibility of the basis coordinates with an
element acting trivially on `X` uses `Module.Basis.equivFinsuppOfBasisLeft_lTensor_apply`.

## Main definitions

* `TauCeti.DiagonalTensorProduct G X U`: the tensor product `X ⊗[ℤ] U` with the diagonal action.
* `TauCeti.DiagonalTensorProduct.equiv`: its identification with `X ⊗[ℤ] U`.
* `Module.Basis.diagonalTensorProductAddEquiv`: the identification with `ι → U` given by a
  basis of `X` indexed by a finite type `ι`.
* `TauCeti.DiagonalTensorProduct.fixedPointsAddEquivPi`: the invariants under a submonoid acting
  trivially on `X`, in a basis of `X`: `(X ⊗[ℤ] U)^S ≃+ (ι → U^S)`.
* `TauCeti.DiagonalTensorProduct.tensorFixedPointsAddEquiv`: for `X` finite free and a submonoid
  `S` acting trivially on `X`, `X ⊗[ℤ] U^S ≃+ (X ⊗[ℤ] U)^S`.

## Main results

* `TauCeti.DiagonalTensorProduct.smul_tmul`: the action is diagonal on pure tensors.
* `Module.Basis.diagonalTensorProductAddEquiv_smul_of_forall_smul_eq`: the identification with
  `ι → U` commutes with every element that acts trivially on `X`.
* `Module.Basis.mem_fixedPoints_addSubgroup_iff_diagonalTensorProductAddEquiv`: a tensor is
  invariant under a submonoid acting trivially on `X` if and only if its coordinates are.
* `TauCeti.DiagonalTensorProduct.coe_tensorFixedPointsAddEquiv_tmul`: the isomorphism
  `X ⊗[ℤ] U^S ≃+ (X ⊗[ℤ] U)^S` sends `x ⊗ u` to `x ⊗ u`.
* `TauCeti.DiagonalTensorProduct.coe_tensorFixedPointsAddEquiv_map`: this isomorphism turns
  `x ⊗ u ↦ (g • x) ⊗ (g • u)` on `X ⊗[ℤ] U^S` into the diagonal action of `g`.
* `TauCeti.DiagonalTensorProduct.continuousSMul`: the product of two discrete `G`-modules is a
  discrete `G`-module.

## References

* J.-P. Serre, *Galois Cohomology*, Springer (1997), Chapter I, §2.2, for discrete `G`-modules
  and their tensor products with the diagonal action.
-/

public section

namespace TauCeti

open TensorProduct

universe u v w

variable (G : Type u) (X : Type v) (U : Type w) [Monoid G] [AddCommGroup X] [AddCommGroup U]
  [DistribMulAction G X] [DistribMulAction G U]

/-- **The tensor product `X ⊗[ℤ] U` with the diagonal action**: for abelian groups `X` and `U`
with actions of a monoid `G` by additive maps, `G` acts on `X ⊗[ℤ] U` by
`g • (x ⊗ u) = (g • x) ⊗ (g • u)` (`TauCeti.DiagonalTensorProduct.smul_tmul`). It is the module
`Representation.asModule` of the tensor product representation `Representation.tprod`. It is a
type synonym because on `X ⊗[ℤ] U` itself a scalar action of `G` is the action on the left factor
only, and it records `G` so that the diagonal action is an instance only for `G`. -/
def DiagonalTensorProduct : Type (max v w) :=
  (Representation.tprod (DistribMulAction.toModuleEnd ℤ (S := G) X)
    (DistribMulAction.toModuleEnd ℤ (S := G) U)).asModule

namespace DiagonalTensorProduct

/-- The additive group of `DiagonalTensorProduct G X U` is that of `X ⊗[ℤ] U`. -/
instance : AddCommGroup (DiagonalTensorProduct G X U) :=
  inferInstanceAs (AddCommGroup (X ⊗[ℤ] U))

/-- The identification of the tensor product `X ⊗[ℤ] U` with `DiagonalTensorProduct G X U`. -/
def equiv : (X ⊗[ℤ] U) ≃+ DiagonalTensorProduct G X U := AddEquiv.refl _

variable {G X U}

/-! ### The diagonal action -/

section Action

/-- **The diagonal action** of `G` on `X ⊗[ℤ] U`: the tensor product representation
`Representation.tprod` of the actions on `X` and on `U`. -/
noncomputable instance : DistribMulAction G (DiagonalTensorProduct G X U) :=
  -- the body of `DiagonalTensorProduct` is not exposed, so the action is transported with
  -- `inferInstanceAs` rather than given directly by `DistribMulAction.compHom`
  letI : DistribMulAction G (X ⊗[ℤ] U) := DistribMulAction.compHom (X ⊗[ℤ] U)
    (Representation.tprod (DistribMulAction.toModuleEnd ℤ X) (DistribMulAction.toModuleEnd ℤ U))
  inferInstanceAs (DistribMulAction G (X ⊗[ℤ] U))

/-- The action of `g` on `X ⊗[ℤ] U` is `TensorProduct.map` of its actions on the two factors. -/
theorem smul_def (g : G) (t : DiagonalTensorProduct G X U) :
    g • t = equiv G X U (TensorProduct.map (DistribMulAction.toModuleEnd ℤ X g)
      (DistribMulAction.toModuleEnd ℤ U g) ((equiv G X U).symm t)) := by
  rw [← Representation.tprod_apply]
  -- the instance is `DistribMulAction.compHom` of the tensor product representation
  rfl

/-- **The action on `X ⊗[ℤ] U` is diagonal**: `g • (x ⊗ u) = (g • x) ⊗ (g • u)`. -/
@[simp]
theorem smul_tmul (g : G) (x : X) (u : U) :
    g • equiv G X U (x ⊗ₜ u) = equiv G X U ((g • x) ⊗ₜ (g • u)) := by
  simp [smul_def]

end Action

/-! ### The identification given by a basis -/

section Basis

variable {ι : Type*} [Finite ι] [DecidableEq ι]

/-- **The identification of `X ⊗[ℤ] U` with `ι → U` given by a basis** `b` of `X` indexed by a
finite type `ι`: `x ⊗ u` goes to `fun i ↦ b.repr x i • u`
(`Module.Basis.diagonalTensorProductAddEquiv_tmul`). -/
noncomputable def _root_.Module.Basis.diagonalTensorProductAddEquiv (b : Module.Basis ι ℤ X) :
    DiagonalTensorProduct G X U ≃+ (ι → U) :=
  (equiv G X U).symm.trans ((TensorProduct.equivFinsuppOfBasisLeft b).toAddEquiv.trans
    (Finsupp.linearEquivFunOnFinite ℤ U ι).toAddEquiv)

/-- The identification given by a basis `b` sends `x ⊗ u` to `fun i ↦ b.repr x i • u`. -/
@[simp]
theorem _root_.Module.Basis.diagonalTensorProductAddEquiv_tmul (b : Module.Basis ι ℤ X) (x : X)
    (u : U) :
    b.diagonalTensorProductAddEquiv (G := G) (equiv G X U (x ⊗ₜ u)) =
      fun i ↦ b.repr x i • u := by
  ext i
  simp [Module.Basis.diagonalTensorProductAddEquiv,
    TensorProduct.equivFinsuppOfBasisLeft_apply_tmul]

/-- **The identification given by a basis commutes with every element acting trivially on `X`**:
for a basis `b` of `X` indexed by a finite type `ι` and `g : G` with `g • x = x` for every
`x : X`, `b.diagonalTensorProductAddEquiv (g • t) = g • b.diagonalTensorProductAddEquiv t`, with
`G` acting coordinatewise on `ι → U`. -/
theorem _root_.Module.Basis.diagonalTensorProductAddEquiv_smul_of_forall_smul_eq
    (b : Module.Basis ι ℤ X) {g : G} (hg : ∀ x : X, g • x = x) (t : DiagonalTensorProduct G X U) :
    b.diagonalTensorProductAddEquiv (g • t) = g • b.diagonalTensorProductAddEquiv t := by
  -- `g` acts on `X` as the identity, so it acts on `X ⊗[ℤ] U` through the right factor only
  have h : DistribMulAction.toModuleEnd ℤ X g = LinearMap.id := LinearMap.ext hg
  ext i
  rw [smul_def, h, ← LinearMap.lTensor_def]
  simp [Module.Basis.diagonalTensorProductAddEquiv,
    Module.Basis.equivFinsuppOfBasisLeft_lTensor_apply]

end Basis

/-! ### Discreteness -/

section Topology

/-- The discrete topology on `DiagonalTensorProduct G X U`. -/
instance : TopologicalSpace (DiagonalTensorProduct G X U) := ⊥

/-- The topology on `DiagonalTensorProduct G X U` is discrete. -/
instance : DiscreteTopology (DiagonalTensorProduct G X U) := ⟨rfl⟩

variable [TopologicalSpace G] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X]
  [TopologicalSpace U] [DiscreteTopology U] [ContinuousSMul G U]

/-- **The tensor product of two discrete `G`-modules is a discrete `G`-module**: the diagonal
action on `X ⊗[ℤ] U` with the discrete topology is continuous when the actions on the discrete
modules `X` and `U` are. -/
instance continuousSMul : ContinuousSMul G (DiagonalTensorProduct G X U) := by
  refine ⟨continuous_prod_of_discrete_right.2 fun t ↦ ?_⟩
  obtain ⟨s, rfl⟩ := (equiv G X U).surjective t
  induction s using TensorProduct.inductionOn with
  | tmul x u =>
    -- the orbit map of `x ⊗ u` factors through `g ↦ (g • x, g • u)` to the discrete space `X × U`
    simp only [smul_tmul]
    exact (continuous_of_discreteTopology (f := fun p : X × U ↦ equiv G X U (p.1 ⊗ₜ p.2))).comp
      ((continuous_id.smul continuous_const).prodMk (continuous_id.smul continuous_const))
  | add s s' hs hs' =>
    simp only [map_add, smul_add]
    exact hs.add hs'

end Topology

/-! ### Invariants under elements acting trivially on `X` -/

section FixedPoints

variable {S : Submonoid G}

section Basis

variable {ι : Type*} [Finite ι] [DecidableEq ι]

/-- **A tensor is invariant if and only if its coordinates are**: for a basis `b` of `X` indexed
by a finite type `ι` and a submonoid `S` of `G` that acts trivially on `X`, an element `t` of
`X ⊗[ℤ] U` is fixed by `S` if and only if each coordinate
`b.diagonalTensorProductAddEquiv t i` is fixed by `S`. -/
theorem _root_.Module.Basis.mem_fixedPoints_addSubgroup_iff_diagonalTensorProductAddEquiv
    (b : Module.Basis ι ℤ X) (hS : ∀ g ∈ S, ∀ x : X, g • x = x)
    {t : DiagonalTensorProduct G X U} :
    t ∈ FixedPoints.addSubgroup S (DiagonalTensorProduct G X U) ↔
      ∀ i, b.diagonalTensorProductAddEquiv t i ∈ FixedPoints.addSubgroup S U := by
  simp only [FixedPoints.mem_addSubgroup, Submonoid.smul_def]
  refine ⟨fun h i g ↦ ?_, fun h g ↦ b.diagonalTensorProductAddEquiv.injective ?_⟩
  · rw [← Pi.smul_apply,
      ← b.diagonalTensorProductAddEquiv_smul_of_forall_smul_eq (hS g g.property), h g]
  · rw [b.diagonalTensorProductAddEquiv_smul_of_forall_smul_eq (hS g g.property)]
    ext i
    exact h i g

/-- **The invariants of `X ⊗[ℤ] U` in a basis**: for a basis `b` of `X` indexed by a finite type
`ι` and a submonoid `S` of `G` that acts trivially on `X`, `b.diagonalTensorProductAddEquiv`
identifies the `S`-invariants of `X ⊗[ℤ] U` with `ι → U^S`. -/
noncomputable def fixedPointsAddEquivPi (b : Module.Basis ι ℤ X)
    (hS : ∀ g ∈ S, ∀ x : X, g • x = x) :
    FixedPoints.addSubgroup S (DiagonalTensorProduct G X U) ≃+
      (ι → FixedPoints.addSubgroup S U) where
  toFun t i := ⟨b.diagonalTensorProductAddEquiv (t : DiagonalTensorProduct G X U) i,
    (b.mem_fixedPoints_addSubgroup_iff_diagonalTensorProductAddEquiv hS).1 t.property i⟩
  invFun f := ⟨(b.diagonalTensorProductAddEquiv (G := G)).symm fun i ↦ (f i : U),
    (b.mem_fixedPoints_addSubgroup_iff_diagonalTensorProductAddEquiv hS).2 fun i ↦ by simp⟩
  left_inv t := by ext; simp
  right_inv f := by ext; simp
  map_add' s t := by ext; simp

/-- The coordinates of an invariant tensor are its coordinates in the basis `b`. -/
@[simp]
theorem coe_fixedPointsAddEquivPi_apply (b : Module.Basis ι ℤ X)
    (hS : ∀ g ∈ S, ∀ x : X, g • x = x)
    (t : FixedPoints.addSubgroup S (DiagonalTensorProduct G X U)) (i : ι) :
    (fixedPointsAddEquivPi b hS t i : U) =
      b.diagonalTensorProductAddEquiv (t : DiagonalTensorProduct G X U) i := by
  simp [fixedPointsAddEquivPi]

/-- The invariant tensor with invariant coordinates `f` is
`b.diagonalTensorProductAddEquiv.symm f`. -/
@[simp]
theorem coe_fixedPointsAddEquivPi_symm_apply (b : Module.Basis ι ℤ X)
    (hS : ∀ g ∈ S, ∀ x : X, g • x = x) (f : ι → FixedPoints.addSubgroup S U) :
    ((fixedPointsAddEquivPi b hS).symm f : DiagonalTensorProduct G X U) =
      b.diagonalTensorProductAddEquiv.symm fun i ↦ (f i : U) := by
  simp [fixedPointsAddEquivPi]

end Basis

variable [Module.Free ℤ X] [Module.Finite ℤ X]

/-- **The invariants of `X ⊗[ℤ] U` are `X ⊗[ℤ] U^S`**: for a finite free `ℤ`-module `X` and a
submonoid `S` of `G` that acts trivially on `X`, the map `x ⊗ u ↦ x ⊗ u` is an isomorphism from
`X ⊗[ℤ] U^S` onto the `S`-invariants of `X ⊗[ℤ] U` with the diagonal action
(`TauCeti.DiagonalTensorProduct.coe_tensorFixedPointsAddEquiv_tmul`). -/
noncomputable def tensorFixedPointsAddEquiv (hS : ∀ g ∈ S, ∀ x : X, g • x = x) :
    X ⊗[ℤ] FixedPoints.addSubgroup S U ≃+
      FixedPoints.addSubgroup S (DiagonalTensorProduct G X U) := by
  classical
  exact ((TensorProduct.equivFinsuppOfBasisLeft (Module.Free.chooseBasis ℤ X)).toAddEquiv.trans
    (Finsupp.linearEquivFunOnFinite ℤ _ _).toAddEquiv).trans
      (fixedPointsAddEquivPi (Module.Free.chooseBasis ℤ X) hS).symm

/-- `TauCeti.DiagonalTensorProduct.tensorFixedPointsAddEquiv` sends `x ⊗ u` to `x ⊗ u`. -/
@[simp]
theorem coe_tensorFixedPointsAddEquiv_tmul (hS : ∀ g ∈ S, ∀ x : X, g • x = x) (x : X)
    (u : FixedPoints.addSubgroup S U) :
    (tensorFixedPointsAddEquiv hS (x ⊗ₜ u) : DiagonalTensorProduct G X U) =
      equiv G X U (x ⊗ₜ (u : U)) := by
  classical
  apply (Module.Free.chooseBasis ℤ X).diagonalTensorProductAddEquiv.injective
  ext i
  simp [tensorFixedPointsAddEquiv, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul]

/-- **`TauCeti.DiagonalTensorProduct.tensorFixedPointsAddEquiv` is equivariant**: let `g : G` and
let `f` be an additive map of `U^S` that is the action of `g` on `U`, read on the invariants. Then
`g` acting by `x ⊗ u ↦ (g • x) ⊗ f u` on `X ⊗[ℤ] U^S` corresponds to the diagonal action of `g` on
`X ⊗[ℤ] U`. For `S` a normal subgroup, `f` is the action of `g` on `U^S`. -/
theorem coe_tensorFixedPointsAddEquiv_map (hS : ∀ g ∈ S, ∀ x : X, g • x = x) (g : G)
    (f : FixedPoints.addSubgroup S U →ₗ[ℤ] FixedPoints.addSubgroup S U)
    (hf : ∀ u, (f u : U) = g • (u : U)) (t : X ⊗[ℤ] FixedPoints.addSubgroup S U) :
    (tensorFixedPointsAddEquiv hS (TensorProduct.map (DistribMulAction.toModuleEnd ℤ X g) f t) :
        DiagonalTensorProduct G X U) =
      g • (tensorFixedPointsAddEquiv hS t : DiagonalTensorProduct G X U) := by
  induction t using TensorProduct.inductionOn with
  | tmul x u => simp [hf]
  | add s t hs ht => simp only [map_add, AddSubgroup.coe_add, smul_add, hs, ht]

end FixedPoints

end DiagonalTensorProduct

end TauCeti
