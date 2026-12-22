/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.Algebra.Group.Basic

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
compatibly with `g` (`TauCeti.DiagonalTensorProduct.basisAddEquiv_smul_of_forall_smul_eq`). This
is the step from Hilbert 90 for a finite power of the units to Hilbert 90 for a torus split by a
Galois extension `E/K`, with `g` in the subgroup fixing `E`.

When `G` carries a topology and acts continuously on the discrete modules `X` and `U`, the
product with the discrete topology is again a discrete `G`-module
(`TauCeti.DiagonalTensorProduct.continuousSMul`).

## Main definitions

* `TauCeti.DiagonalTensorProduct G X U`: the tensor product `X ⊗[ℤ] U` with the diagonal action.
* `TauCeti.DiagonalTensorProduct.equiv`: its identification with `X ⊗[ℤ] U`.
* `TauCeti.DiagonalTensorProduct.basisAddEquiv`: the identification with `ι → U` given by a basis
  of `X` indexed by a finite type `ι`.

## Main results

* `TauCeti.DiagonalTensorProduct.smul_tmul`: the action is diagonal on pure tensors.
* `TauCeti.DiagonalTensorProduct.basisAddEquiv_smul_of_forall_smul_eq`: the identification with
  `ι → U` commutes with every element that acts trivially on `X`.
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
(`TauCeti.DiagonalTensorProduct.basisAddEquiv_tmul`). -/
noncomputable def basisAddEquiv (b : Module.Basis ι ℤ X) :
    DiagonalTensorProduct G X U ≃+ (ι → U) :=
  (equiv G X U).symm.trans ((TensorProduct.equivFinsuppOfBasisLeft b).toAddEquiv.trans
    (Finsupp.linearEquivFunOnFinite ℤ U ι).toAddEquiv)

/-- The identification given by a basis `b` sends `x ⊗ u` to `fun i ↦ b.repr x i • u`. -/
@[simp]
theorem basisAddEquiv_tmul (b : Module.Basis ι ℤ X) (x : X) (u : U) :
    basisAddEquiv (G := G) b (equiv G X U (x ⊗ₜ u)) = fun i ↦ b.repr x i • u := by
  ext i
  simp [basisAddEquiv, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul]

/-- **The identification given by a basis commutes with every element acting trivially on `X`**:
for a basis `b` of `X` indexed by a finite type `ι` and `g : G` with `g • x = x` for every
`x : X`, `basisAddEquiv b (g • t) = g • basisAddEquiv b t`, with `G` acting coordinatewise on
`ι → U`. -/
theorem basisAddEquiv_smul_of_forall_smul_eq (b : Module.Basis ι ℤ X) {g : G}
    (hg : ∀ x : X, g • x = x) (t : DiagonalTensorProduct G X U) :
    basisAddEquiv b (g • t) = g • basisAddEquiv b t := by
  obtain ⟨s, rfl⟩ := (equiv G X U).surjective t
  induction s using TensorProduct.inductionOn with
  | tmul x u =>
    ext i
    simp [hg, smul_comm g (b.repr x i) u]
  | add s s' hs hs' => simp only [map_add, smul_add, hs, hs']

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

end DiagonalTensorProduct

end TauCeti
