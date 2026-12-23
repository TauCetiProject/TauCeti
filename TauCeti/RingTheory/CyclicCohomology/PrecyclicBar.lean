/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import TauCeti.AlgebraicTopology.CyclicObject.Precyclic
public import TauCeti.Logic.Equiv.Fin.Rotate
public import TauCeti.RingTheory.CyclicCohomology.Cochain

/-!
# The cyclic bar construction of a nonunital algebra

Let `A` be an associative algebra over a commutative ring `R`, not necessarily unital. The tensor
powers `A^{⊗(n+1)}`, with the Hochschild faces

```text
dᵢ(a₀ ⊗ ⋯ ⊗ aₙ₊₁) = a₀ ⊗ ⋯ ⊗ aᵢ aᵢ₊₁ ⊗ ⋯ ⊗ aₙ₊₁   (i ≤ n),
dₙ₊₁(a₀ ⊗ ⋯ ⊗ aₙ₊₁) = aₙ₊₁ a₀ ⊗ a₁ ⊗ ⋯ ⊗ aₙ
```

and the rotations `t(a₀ ⊗ ⋯ ⊗ aₙ) = aₙ ⊗ a₀ ⊗ ⋯ ⊗ aₙ₋₁`, form a precyclic `R`-module. The
degeneracies of the cyclic bar construction insert the unit of `A`, so they are not available here,
and a homomorphism of algebras need not preserve units to induce a morphism.

## Main definitions

* `TauCeti.precyclicBar`: the precyclic `R`-module of `A`.
* `TauCeti.precyclicBarMap`: the morphism induced by a homomorphism of nonunital algebras.
-/

public section

open CategoryTheory PiTensorProduct
open scoped TensorProduct

namespace TauCeti

universe v u

variable (R : Type u) [CommRing R] (A : Type v) [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

omit [IsScalarTower R A A] [SMulCommClass R A A] in
private lemma hom_asHom_pow_tprod {n : ℕ} (k : ℕ) (a : Fin (n + 1) → A) :
    (End.of (ModuleCat.ofHom (reindex R (fun _ ↦ A) (finRotate (n + 1))).toLinearMap) ^ k).asHom.hom
      (tprod R a) = tprod R (a ∘ (finRotate (n + 1) ^ k).symm) := by
  induction k with
  | zero => simp [Equiv.Perm.one_def]
  | succ k ih =>
    rw [pow_succ', End.mul_asHom, ModuleCat.hom_comp, LinearMap.comp_apply, ih,
      pow_succ' (finRotate _), Equiv.Perm.mul_def, Equiv.symm_trans, Equiv.coe_trans,
      ← Function.comp_assoc]
    exact reindex_tprod (R := R) (s := fun _ ↦ A) _ _

/-- The precyclic `R`-module of a nonunital associative `R`-algebra `A`, with term `A^{⊗(n+1)}` in
degree `n`, the Hochschild faces and the rotations. -/
-- The body is exposed so that the terms are the tensor powers.
@[expose, implicit_reducible]
def precyclicBar : PrecyclicObject (ModuleCat.{max u v} R) where
  obj n := .of R (⨂[R] _ : Fin (n + 1), A)
  δ i := ModuleCat.ofHom (lift (hochschildCoface R A _ i (tprod R)))
  t n := .of (ModuleCat.ofHom (reindex R (fun _ ↦ A) (finRotate (n + 1))).toLinearMap)
  δ_comp_δ h := by
    ext a
    simp [hochschildFace_hochschildFace h]
  t_pow n := by
    ext a
    refine (hom_asHom_pow_tprod R A (n + 1) a).trans ?_
    simp [Equiv.Perm.one_def, Fin.finRotate_pow_self]
  t_comp_δ_zero n := by
    ext a
    have h := hochschildFace_zero_comp_finRotate_symm a
    simp only [Function.comp_def] at h
    simp [h, -finRotate_symm_apply]
  t_comp_δ_succ i := by
    ext a
    have h := hochschildFace_succ_comp_finRotate_symm i a
    simp only [Function.comp_def] at h
    simp [h, -finRotate_symm_apply]

namespace precyclicBar

variable {R A} {n : ℕ}

/-- Morphisms out of a term of the precyclic bar construction agree if they agree on pure
tensors. -/
lemma hom_ext {M : ModuleCat.{max u v} R} {f g : (precyclicBar R A).obj n ⟶ M}
    (h : ∀ a : Fin (n + 1) → A, f.hom (tprod R a) = g.hom (tprod R a)) : f = g :=
  ModuleCat.hom_ext (PiTensorProduct.ext (MultilinearMap.ext h))

/-- The faces of the precyclic bar construction on pure tensors. -/
@[simp]
lemma δ_tprod (i : Fin (n + 2)) (a : Fin (n + 2) → A) :
    ((precyclicBar R A).δ i).hom (tprod R a) = tprod R (hochschildFace i a) :=
  (lift.tprod _).trans (hochschildCoface_apply ..)

/-- The rotation of the precyclic bar construction on pure tensors. -/
@[simp]
lemma t_tprod (a : Fin (n + 1) → A) :
    ((precyclicBar R A).t n).asHom.hom (tprod R a) = tprod R (a ∘ (finRotate (n + 1)).symm) :=
  reindex_tprod _ _

end precyclicBar

variable {R A} {B : Type v} [NonUnitalRing B] [Module R B] [IsScalarTower R B B]
  [SMulCommClass R B B] {D : Type v} [NonUnitalRing D] [Module R D] [IsScalarTower R D D]
  [SMulCommClass R D D]

omit [IsScalarTower R A A] [SMulCommClass R A A] [IsScalarTower R B B] [SMulCommClass R B B] in
private lemma ofHom_map_tprod (f : A →ₙₐ[R] B) (n : ℕ) (a : Fin (n + 1) → A) :
    (ModuleCat.ofHom (PiTensorProduct.map fun _ : Fin (n + 1) ↦ (f : A →ₗ[R] B))).hom
      (tprod R a) = tprod R (f ∘ a) :=
  map_tprod _ _

/-- The morphism of precyclic modules induced by a homomorphism of nonunital algebras. -/
def precyclicBarMap (f : A →ₙₐ[R] B) : precyclicBar R A ⟶ precyclicBar R B where
  app n := ModuleCat.ofHom (PiTensorProduct.map fun _ ↦ (f : A →ₗ[R] B))
  comm_δ i := precyclicBar.hom_ext fun a ↦ by
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      precyclicBar.δ_tprod, ofHom_map_tprod, ofHom_map_tprod, precyclicBar.δ_tprod,
      comp_hochschildFace]
  comm_t n := precyclicBar.hom_ext fun a ↦ by
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      precyclicBar.t_tprod, ofHom_map_tprod, ofHom_map_tprod, precyclicBar.t_tprod,
      Function.comp_assoc]

/-- `precyclicBarMap f` applies `f` to each entry of a pure tensor. -/
@[simp]
lemma precyclicBarMap_app_tprod (f : A →ₙₐ[R] B) (n : ℕ) (a : Fin (n + 1) → A) :
    ((precyclicBarMap f).app n).hom (tprod R a) = tprod R (f ∘ a) :=
  ofHom_map_tprod f n a

@[simp]
lemma precyclicBarMap_id : precyclicBarMap (NonUnitalAlgHom.id R A) = 𝟙 _ :=
  PrecyclicObject.hom_ext fun n ↦ precyclicBar.hom_ext fun a ↦ by
    rw [precyclicBarMap_app_tprod, PrecyclicObject.id_app, ModuleCat.hom_id, LinearMap.id_apply,
      NonUnitalAlgHom.coe_id, Function.id_comp]

@[reassoc]
lemma precyclicBarMap_comp (f : A →ₙₐ[R] B) (g : B →ₙₐ[R] D) :
    precyclicBarMap (g.comp f) = precyclicBarMap f ≫ precyclicBarMap g :=
  PrecyclicObject.hom_ext fun n ↦ precyclicBar.hom_ext fun a ↦ by
    rw [PrecyclicObject.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply,
      precyclicBarMap_app_tprod, precyclicBarMap_app_tprod, precyclicBarMap_app_tprod,
      NonUnitalAlgHom.coe_comp, Function.comp_assoc]

end TauCeti
