/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.RepresentationTheory.Rep.Basic
public import TauCeti.RepresentationTheory.Rep.MonomialBasis
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Basic
import TauCeti.Algebra.Group.Action.End

/-!
# The representation of a group permuting the factors of a tensor power

Let a group `G` act on a type `ι`, and let `M` be a `k`-module. Then `G` permutes the factors of the
tensor power `⨂[k] _ : ι, M`, through the permutation representation
`PiTensorProduct.reindexRepresentation`. This file defines the resulting object of `Rep k G`, its
functoriality in `M`, and the diagonal `b j ↦ ⨂ₜ i, b j` of a basis `b` of `M`. The diagonal depends
on the basis; it is not `m ↦ ⨂ₜ i, m`, which is not additive.

The representation is not the diagonal action of `GL n` on a tensor power, which is
`TauCeti.tensorPowerRep`.

## Main definitions

* `TauCeti.factorPermRep k G ι M`: the representation of `G` on `⨂[k] _ : ι, M`.
* `TauCeti.factorPermMap`: the morphism of tensor powers induced by a linear map.
* `TauCeti.factorPermDiagonal`: for a basis `b` of `M`, the morphism `M ⟶ ⨂[k] _ : ι, M` from the
  trivial representation with `b j ↦ ⨂ₜ i, b j`.
* `TauCeti.factorPermRetraction`: the retraction of this diagonal which kills the tensors of the
  nonconstant words in `b`.
-/

public section

noncomputable section

universe u v w x

open CategoryTheory MulAction Module
open scoped TensorProduct

namespace TauCeti

section Basic

variable (k : Type u) (G : Type v) (ι : Type w) (M : Type x) [CommRing k] [Group G] [MulAction G ι]
  [AddCommGroup M] [Module k M]

/-- The tensor power `⨂[k] _ : ι, M` as a representation of a group `G` acting on `ι`: `g` moves
the factor in the slot `i` to the slot `g • i`. -/
abbrev factorPermRep : Rep.{max u w x} k G :=
  Rep.of ((PiTensorProduct.reindexRepresentation k M ι).comp (toPermHom G ι))

variable {M}

/-- A group element permutes the factors of a pure tensor. -/
theorem factorPermRep_ρ_tprod (g : G) (x : ι → M) :
    (factorPermRep k G ι M).ρ g (⨂ₜ[k] i, x i) = ⨂ₜ[k] i, x (g⁻¹ • i) := by
  rw [Rep.of_ρ, MonoidHom.comp_apply, PiTensorProduct.reindexRepresentation_apply,
    LinearEquiv.coe_toLinearMap, PiTensorProduct.reindex_tprod]
  simp only [toPermHom_apply, toPerm_symm_apply]

/-- A diagonal tensor is invariant. -/
theorem factorPermRep_ρ_tprod_const (g : G) (m : M) :
    (factorPermRep k G ι M).ρ g (⨂ₜ[k] _ : ι, m) = ⨂ₜ[k] _ : ι, m :=
  factorPermRep_ρ_tprod k G ι g _

/-- A group element permutes the basis of the tensor power given by the words in a basis of `M`. -/
theorem factorPermRep_ρ_piTensorProduct [Finite ι] {J : Type*} (b : Basis J k M) (g : G)
    (w : ι → J) :
    (factorPermRep k G ι M).ρ g (Basis.piTensorProduct (fun _ : ι ↦ b) w) =
      Basis.piTensorProduct (fun _ : ι ↦ b) fun i ↦ w (g⁻¹ • i) := by
  rw [Basis.piTensorProduct_apply, Basis.piTensorProduct_apply, factorPermRep_ρ_tprod]

variable {k}

section Map

variable {N P : Type x} [AddCommGroup N] [Module k N] [AddCommGroup P] [Module k P]

/-- The map of tensor powers induced by a linear map, as a morphism of representations. -/
def factorPermMap (f : M →ₗ[k] N) : factorPermRep k G ι M ⟶ factorPermRep k G ι N :=
  Rep.ofHom <| (PiTensorProduct.map fun _ : ι ↦ f).intertwiningMap_of_isIntertwiningMap _ _
    fun g z ↦ by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, PiTensorProduct.reindexRepresentation_apply,
        PiTensorProduct.reindexRepresentation_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.coe_toLinearMap, toPermHom_apply]
      exact PiTensorProduct.map_reindex (f := fun _ : ι ↦ f) (toPerm g) z

/-- The morphism `factorPermMap f` applies `f` in every factor. -/
@[simp]
theorem factorPermMap_hom_apply (f : M →ₗ[k] N) (z : ⨂[k] _ : ι, M) :
    (factorPermMap G ι f).hom z = PiTensorProduct.map (fun _ : ι ↦ f) z :=
  (rfl)

/-- The map of tensor powers induced by the identity is the identity. -/
@[simp]
theorem factorPermMap_id : factorPermMap G ι (LinearMap.id : M →ₗ[k] M) = 𝟙 _ := by
  ext z
  simp only [LinearMap.compMultilinearMap_apply, Representation.IntertwiningMap.coe_toLinearMap]
  rw [factorPermMap_hom_apply, PiTensorProduct.map_id, LinearMap.id_apply, Rep.id_apply]

/-- The map of tensor powers induced by a composite is the composite. -/
@[reassoc]
theorem factorPermMap_comp (g : N →ₗ[k] P) (f : M →ₗ[k] N) :
    factorPermMap G ι (g ∘ₗ f) = factorPermMap G ι f ≫ factorPermMap G ι g := by
  ext z
  simp only [LinearMap.compMultilinearMap_apply, Representation.IntertwiningMap.coe_toLinearMap]
  rw [Rep.comp_apply, factorPermMap_hom_apply, factorPermMap_hom_apply, factorPermMap_hom_apply,
    PiTensorProduct.map_comp, LinearMap.comp_apply]

end Map

end Basic

section Diagonal

variable {k M : Type u} (G : Type v) (ι : Type u) [CommRing k] [Group G] [MulAction G ι]
  [AddCommGroup M] [Module k M] {J : Type*} (b : Basis J k M)

/-- **The diagonal of a basis.** For a basis `b` of `M`, the morphism from `M` with the trivial
action to its tensor power which sends `b j` to `⨂ₜ i, b j`. -/
def factorPermDiagonal : Rep.trivial k G M ⟶ factorPermRep k G ι M :=
  Rep.ofHom <| (b.constr k fun j ↦ ⨂ₜ[k] _ : ι, b j).intertwiningMap_of_isIntertwiningMap _ _
    fun g v ↦ by
      have h : (factorPermRep k G ι M).ρ g ∘ₗ b.constr k (fun j ↦ ⨂ₜ[k] _ : ι, b j) =
          b.constr k fun j ↦ ⨂ₜ[k] _ : ι, b j :=
        b.ext fun j ↦ by
          rw [LinearMap.comp_apply, Basis.constr_basis, factorPermRep_ρ_tprod]
      rw [Representation.trivial_apply, ← LinearMap.comp_apply, h]

/-- The diagonal sends the basis vector `b j` to the diagonal tensor `⨂ₜ i, b j`. -/
@[simp]
theorem factorPermDiagonal_hom_basis (j : J) :
    (factorPermDiagonal G ι b).hom (b j) = ⨂ₜ[k] _ : ι, b j :=
  -- By definition, the underlying linear map is `b.constr k` of the diagonal tensors.
  b.constr_basis k _ j

/-- The diagonal sends the basis vector `b j` to the basis vector of the tensor power at the
constant word `j`. -/
theorem factorPermDiagonal_hom_eq_piTensorProduct [Finite ι] (j : J) :
    (factorPermDiagonal G ι b).hom (b j) =
      Basis.piTensorProduct (fun _ : ι ↦ b) (Function.const ι j) := by
  rw [factorPermDiagonal_hom_basis, Basis.piTensorProduct_apply]
  simp only [Function.const_apply]

variable [Finite ι] [Nonempty ι]

/-- **The retraction onto the constant words.** For a basis `b` of `M`, the morphism from the tensor
power to `M` with the trivial action which sends `⨂ₜ i, b j` to `b j` and the tensors of the
nonconstant words in `b` to zero. -/
def factorPermRetraction : factorPermRep k G ι M ⟶ Rep.trivial k G M :=
  letI := arrowAction (G := G) (A := ι) (B := J)
  Rep.monomialRetraction (factorPermDiagonal G ι b) b
    (Basis.piTensorProduct fun _ : ι ↦ b) Function.const_injective
    (factorPermDiagonal_hom_eq_piTensorProduct G ι b)
    fun g w ↦ ⟨1, by
      rw [one_smul, factorPermRep_ρ_piTensorProduct, arrowAction_smul_eq_comp, Function.comp_def]⟩

/-- The retraction onto the constant words is a retraction of the diagonal. -/
@[reassoc (attr := simp)]
theorem factorPermDiagonal_comp_factorPermRetraction :
    factorPermDiagonal G ι b ≫ factorPermRetraction G ι b = 𝟙 _ := by
  rw [factorPermRetraction, Rep.comp_monomialRetraction]

/-- The retraction sends the diagonal tensor `⨂ₜ i, b j` to `b j`. -/
@[simp]
theorem factorPermRetraction_hom_tprod_basis (j : J) :
    (factorPermRetraction G ι b).hom (⨂ₜ[k] _ : ι, b j) = b j := by
  rw [← factorPermDiagonal_hom_basis G ι b j, ← Rep.comp_apply,
    factorPermDiagonal_comp_factorPermRetraction, Rep.id_apply]

/-- The retraction kills the tensors of the nonconstant words in `b`. -/
theorem factorPermRetraction_hom_tprod_of_notMem {w : ι → J}
    (hw : w ∉ Set.range (Function.const ι)) :
    (factorPermRetraction G ι b).hom (⨂ₜ[k] i, b (w i)) = 0 := by
  let := arrowAction (G := G) (A := ι) (B := J)
  rw [factorPermRetraction, ← Basis.piTensorProduct_apply (fun _ : ι ↦ b) w,
    Rep.monomialRetraction_hom_of_notMem (hx := hw)]

/-- The coordinates of the retraction are the coordinates at the constant words. -/
theorem repr_factorPermRetraction_hom (z : ⨂[k] _ : ι, M) (j : J) :
    b.repr ((factorPermRetraction G ι b).hom z) j =
      (Basis.piTensorProduct fun _ : ι ↦ b).repr z (Function.const ι j) := by
  let := arrowAction (G := G) (A := ι) (B := J)
  rw [factorPermRetraction]
  -- The module `M` is the carrier of `Rep.trivial k G M` by definition.
  exact Rep.repr_monomialRetraction_hom (factorPermDiagonal G ι b) b
    (Basis.piTensorProduct fun _ : ι ↦ b) _ _ _ z j

end Diagonal

end TauCeti
