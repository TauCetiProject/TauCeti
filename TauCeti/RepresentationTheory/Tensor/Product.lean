/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.RepresentationTheory.Tensor.Invariants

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

For a group `G` and a subgroup `S` that acts trivially on a projective `ℤ`-module `X`, the
`S`-invariants of the product are `X ⊗[ℤ] U^S`
(`TauCeti.DiagonalTensorProduct.tensorFixedPointsAddEquiv`). This is main's
`Representation.trivialTprodInvariantsEquiv` for the action of `S` on `U`. For the torus this is
the step from the invariants of `(Kˢ)ˣ` to the points `S(E) = X ⊗ Eˣ`. The isomorphism commutes
with each `g : G` that acts on `U^S` compatibly with its action on `U`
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
* `TauCeti.DiagonalTensorProduct.tensorFixedPointsAddEquiv`: for `X` projective and a subgroup
  `S` acting trivially on `X`, `X ⊗[ℤ] U^S ≃+ (X ⊗[ℤ] U)^S`.

## Main results

* `TauCeti.DiagonalTensorProduct.smul_tmul`: the action is diagonal on pure tensors.
* `Module.Basis.diagonalTensorProductAddEquiv_smul_of_forall_smul_eq`: the identification with
  `ι → U` commutes with every element that acts trivially on `X`.
* `TauCeti.DiagonalTensorProduct.coe_tensorFixedPointsAddEquiv_apply`: the isomorphism
  `X ⊗[ℤ] U^S ≃+ (X ⊗[ℤ] U)^S` is the tensor product of the inclusion `U^S → U` with `X`.
* `TauCeti.DiagonalTensorProduct.coe_tensorFixedPointsAddEquiv_tmul`: the isomorphism
  `X ⊗[ℤ] U^S ≃+ (X ⊗[ℤ] U)^S` sends `x ⊗ u` to `x ⊗ u`.
* `TauCeti.DiagonalTensorProduct.coe_tensorFixedPointsAddEquiv_map`: for `e : V →ₗ[ℤ] U^S` and
  `f : V →ₗ[ℤ] V` with `e (f v) = g • e v`, this isomorphism after `e` turns
  `x ⊗ v ↦ (g • x) ⊗ f v` on `X ⊗[ℤ] V` into the diagonal action of `g`.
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

section Monoid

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

end DiagonalTensorProduct

end Monoid

/-! ### Invariants under a subgroup acting trivially on `X` -/

namespace DiagonalTensorProduct

variable {G X U : Type*} [Group G] [AddCommGroup X] [AddCommGroup U] [DistribMulAction G X]
  [DistribMulAction G U] {S : Subgroup G} [Module.Projective ℤ X]

/-- **The invariants of `X ⊗[ℤ] U` are `X ⊗[ℤ] U^S`**: for a projective `ℤ`-module `X` and a
subgroup `S` of `G` that acts trivially on `X`, the map `x ⊗ u ↦ x ⊗ u` is an isomorphism from
`X ⊗[ℤ] U^S` onto the `S`-invariants of `X ⊗[ℤ] U` with the diagonal action
(`TauCeti.DiagonalTensorProduct.coe_tensorFixedPointsAddEquiv_tmul`). It is
`Representation.trivialTprodInvariantsEquiv` for the action of `S` on `U`. -/
noncomputable def tensorFixedPointsAddEquiv (hS : ∀ g ∈ S, ∀ x : X, g • x = x) :
    X ⊗[ℤ] FixedPoints.addSubgroup S U ≃+
      FixedPoints.addSubgroup S (DiagonalTensorProduct G X U) := by
  let ρ : Representation ℤ S U := (DistribMulAction.toModuleEnd ℤ U).comp S.subtype
  -- on `X`, the action of `g ∈ S` is the trivial representation
  have hX (g : S) : DistribMulAction.toModuleEnd ℤ X (g : G) = Representation.trivial ℤ S X g :=
    LinearMap.ext (hS g g.property)
  have hmem (t : X ⊗[ℤ] U) : equiv G X U t ∈ FixedPoints.addSubgroup S _ ↔
      t ∈ ((Representation.trivial ℤ S X).tprod ρ).invariants := by
    rw [FixedPoints.mem_addSubgroup, Representation.mem_invariants]
    refine forall_congr' fun g ↦ ?_
    rw [Subgroup.smul_def, smul_def, AddEquiv.symm_apply_apply, (equiv G X U).injective.eq_iff]
    simp [ρ, hX]
  exact (ρ.trivialTprodInvariantsEquiv (V := X)).toAddEquiv.trans
    { toFun t := ⟨equiv G X U t, (hmem t).2 t.property⟩
      invFun t := ⟨(equiv G X U).symm t, (hmem _).1 t.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }

/-- `TauCeti.DiagonalTensorProduct.tensorFixedPointsAddEquiv` is the tensor product of the
inclusion `U^S → U` with the identity of `X`. -/
theorem coe_tensorFixedPointsAddEquiv_apply (hS : ∀ g ∈ S, ∀ x : X, g • x = x)
    (t : X ⊗[ℤ] FixedPoints.addSubgroup S U) :
    (tensorFixedPointsAddEquiv hS t : DiagonalTensorProduct G X U) =
      equiv G X U ((FixedPoints.addSubgroup S U).subtype.toIntLinearMap.lTensor X t) :=
  congrArg (equiv G X U) (Representation.coe_trivialTprodInvariantsEquiv_apply (V := X)
    ((DistribMulAction.toModuleEnd ℤ U).comp S.subtype) t)

/-- `TauCeti.DiagonalTensorProduct.tensorFixedPointsAddEquiv` sends `x ⊗ u` to `x ⊗ u`. -/
@[simp]
theorem coe_tensorFixedPointsAddEquiv_tmul (hS : ∀ g ∈ S, ∀ x : X, g • x = x) (x : X)
    (u : FixedPoints.addSubgroup S U) :
    (tensorFixedPointsAddEquiv hS (x ⊗ₜ u) : DiagonalTensorProduct G X U) =
      equiv G X U (x ⊗ₜ (u : U)) := by
  simp [coe_tensorFixedPointsAddEquiv_apply]

/-- **`TauCeti.DiagonalTensorProduct.tensorFixedPointsAddEquiv` is equivariant**: let `g : G`, let
`e : V →ₗ[ℤ] U^S`, and let `f` be an endomorphism of `V` with `e (f v) = g • e v` in `U`. Then the
image of `TensorProduct.map (g • ·) f t` under `e` and the isomorphism is `g •` the image of `t`.
For `e` the identity of `U^S`, `f` is the action of `g` on `U`, read on the invariants. -/
theorem coe_tensorFixedPointsAddEquiv_map (hS : ∀ g ∈ S, ∀ x : X, g • x = x) (g : G)
    {V : Type*} [AddCommGroup V] (e : V →ₗ[ℤ] FixedPoints.addSubgroup S U) (f : V →ₗ[ℤ] V)
    (hf : ∀ v, (e (f v) : U) = g • (e v : U)) (t : X ⊗[ℤ] V) :
    (tensorFixedPointsAddEquiv hS
        (e.lTensor X (TensorProduct.map (DistribMulAction.toModuleEnd ℤ X g) f t)) :
        DiagonalTensorProduct G X U) =
      g • (tensorFixedPointsAddEquiv hS (e.lTensor X t) : DiagonalTensorProduct G X U) := by
  simp only [coe_tensorFixedPointsAddEquiv_apply, smul_def, AddEquiv.symm_apply_apply,
    ← LinearMap.comp_apply, LinearMap.lTensor_comp_map]
  congr 3
  ext v
  simp [hf]

end DiagonalTensorProduct

end TauCeti
