/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import TauCeti.Algebra.Homology.Homotopy
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import TauCeti.AlgebraicTopology.CyclicObject.Precyclic
public import TauCeti.Logic.Equiv.Fin.Rotate
public import TauCeti.RingTheory.CyclicCohomology.ConnesOperator
import TauCeti.RepresentationTheory.Symmetric.TensorAction.Basic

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
* `TauCeti.precyclicBar.desc`: the linear equivalence between multilinear cochains and morphisms out
  of a term. Faces, rotations and boundaries of the precyclic module are read on cochains as the
  cofaces, rotations and coboundaries of the cohomological theory.
* `TauCeti.precyclicBar.barContraction`: the contraction of the bar complex of a unital algebra.

## Main results

* `TauCeti.precyclicBar.quasiIso_barComplexMap`: every morphism between the precyclic bar
  constructions of unital algebras induces a quasi-isomorphism of bar complexes.
* `TauCeti.precyclicBar.connesB_desc`: Connes' operator on cochains is the transpose of the operator
  `(1 - T) s N` on the precyclic bar construction of a unital algebra.

## References

* J.-L. Loday, *Cyclic Homology*, §§1.1, 2.1.
-/

public section

open CategoryTheory PiTensorProduct
open scoped TensorProduct

namespace TauCeti

universe v u

variable (R : Type u) [CommRing R] (A : Type v) [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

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
    -- In `Module.End`, the rotation is the value of `reindexRepresentation` at `finRotate`.
    apply (ModuleCat.endRingEquiv _).injective
    have h := map_pow (reindexRepresentation R A (Fin (n + 1))) (finRotate (n + 1)) (n + 1)
    rw [Fin.finRotate_pow_self, map_one, reindexRepresentation_apply] at h
    rw [map_pow, map_one]
    exact h.symm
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

/-- The signed cyclic operator on pure tensors. -/
@[simp]
lemma cyclicOperator_tprod (a : Fin (n + 1) → A) :
    ((precyclicBar R A).cyclicOperator n).asHom.hom (tprod R a) =
      (-1 : ℤ) ^ n • tprod R (a ∘ (finRotate (n + 1)).symm) := by
  rw [PrecyclicObject.cyclicOperator_asHom, ModuleCat.hom_zsmul, LinearMap.smul_apply, t_tprod]

/-- The powers of the signed cyclic operator on pure tensors. -/
lemma cyclicOperator_pow_tprod (j : ℕ) (a : Fin (n + 1) → A) :
    (((precyclicBar R A).cyclicOperator n).asHom.hom ^ j) (tprod R a) =
      (-1 : ℤ) ^ (n * j) • tprod R (a ∘ (finRotate (n + 1) ^ j).symm) := by
  induction j with
  | zero => simp [← Equiv.Perm.inv_def]
  | succ j ih =>
    have h : (finRotate (n + 1) ^ (j + 1)).symm =
        (finRotate (n + 1)).symm.trans (finRotate (n + 1) ^ j).symm :=
      Equiv.ext fun _ ↦ by simp [pow_succ', Equiv.Perm.mul_def]
    rw [pow_succ', mul_apply_eq_comp, ih, map_zsmul, cyclicOperator_tprod, smul_smul, ← pow_add,
      ← mul_add_one, h, Equiv.coe_trans, Function.comp_assoc]

/-- The cyclic norm on pure tensors is the signed sum of the rotations. -/
lemma cyclicNorm_tprod (a : Fin (n + 1) → A) :
    ((precyclicBar R A).cyclicNorm n).asHom.hom (tprod R a) =
      ∑ j ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (n * j) • tprod R (a ∘ (finRotate (n + 1) ^ j).symm) := by
  rw [PrecyclicObject.cyclicNorm_asHom_hom, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ cyclicOperator_pow_tprod j a

/-! ### Morphisms out of the terms and multilinear cochains -/

/-- The linear equivalence between multilinear cochains and morphisms out of a term of the precyclic
bar construction: a cochain `φ` gives the morphism with the values of `φ` on pure tensors. -/
def desc {M : ModuleCat.{max u v} R} :
    MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M ≃ₗ[R]
      ((precyclicBar R A).obj n ⟶ M) :=
  lift.trans (ModuleCat.homLinearEquiv (M := (precyclicBar R A).obj n)).symm

variable {M : ModuleCat.{max u v} R}
  (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M)

/-- `desc φ` is `φ` on pure tensors. -/
@[simp]
lemma desc_tprod (a : Fin (n + 1) → A) : (desc φ).hom (tprod R a) = φ a := by
  rw [desc, LinearEquiv.trans_apply, ModuleCat.homLinearEquiv_symm_apply, AddEquiv.invFun_eq_symm,
    ModuleCat.homAddEquiv_symm_apply_hom, lift.tprod]

/-- The cochain of a morphism out of a term of the precyclic bar construction consists of its values
on pure tensors. -/
@[simp]
lemma desc_symm_apply (f : (precyclicBar R A).obj n ⟶ M) :
    desc.symm f = f.hom.compMultilinearMap (tprod R) :=
  (LinearEquiv.symm_apply_eq _).2 (hom_ext fun a ↦ by simp)

/-- Composing `desc φ` with a morphism applies that morphism to the values of `φ`. -/
@[reassoc]
lemma desc_comp {N : ModuleCat.{max u v} R} (f : M ⟶ N) :
    desc φ ≫ f = desc (f.hom.compMultilinearMap φ) :=
  hom_ext fun a ↦ by simp

/-- Precomposition with a face is the corresponding Hochschild coface of multilinear cochains. -/
@[reassoc (attr := simp)]
lemma δ_comp_desc (i : Fin (n + 2)) :
    (precyclicBar R A).δ i ≫ desc φ = desc (hochschildCoface R A M i φ) :=
  hom_ext fun a ↦ by simp

/-- Precomposition with the rotation rotates the arguments of a multilinear cochain. -/
@[reassoc (attr := simp)]
lemma t_comp_desc :
    ((precyclicBar R A).t n).asHom ≫ desc φ = desc (φ.domDomCongr (finRotate (n + 1)).symm) :=
  hom_ext fun a ↦ by simp [Function.comp_def]

/-- Precomposition with the signed cyclic operator is the cyclic operator on multilinear cochains.
-/
@[reassoc (attr := simp)]
lemma cyclicOperator_comp_desc :
    ((precyclicBar R A).cyclicOperator n).asHom ≫ desc φ = desc (cyclicOperator R A M n φ) :=
  hom_ext fun a ↦ by simp [-finRotate_symm_apply]

/-- Precomposition with the cyclic norm is the cyclic norm on multilinear cochains. -/
@[reassoc (attr := simp)]
lemma cyclicNorm_comp_desc :
    ((precyclicBar R A).cyclicNorm n).asHom ≫ desc φ = desc (cyclicNorm R A M n φ) :=
  hom_ext fun a ↦ by simp [cyclicNorm_tprod, cyclicNorm_apply]

/-- The Hochschild boundary of the precyclic bar construction is dual to the Hochschild coboundary
of multilinear cochains. -/
@[reassoc (attr := simp)]
lemma hochschildBoundary_comp_desc :
    (precyclicBar R A).hochschildBoundary n ≫ desc φ =
      desc (hochschildCoboundary R A M n φ) :=
  hom_ext fun a ↦ by simp [PrecyclicObject.hochschildBoundary_def]

/-- The bar boundary of the precyclic bar construction is dual to the bar coboundary of multilinear
cochains. -/
@[reassoc (attr := simp)]
lemma barBoundary_comp_desc :
    (precyclicBar R A).barBoundary n ≫ desc φ = desc (barCoboundary R A M n φ) :=
  hom_ext fun a ↦ by
    simp [PrecyclicObject.barBoundary_def, barCoboundary_apply, hochschildFace_castSucc]

/-- The Hochschild boundary of a pure tensor is the value of the Hochschild coboundary of the
universal cochain `PiTensorProduct.tprod`. -/
lemma hochschildBoundary_tprod (a : Fin (n + 2) → A) :
    ((precyclicBar R A).hochschildBoundary n).hom (tprod R a) =
      hochschildCoboundary R A ((precyclicBar R A).obj n) n (tprod R) a := by
  simp [PrecyclicObject.hochschildBoundary_def]

/-- The bar boundary of a pure tensor is the value of the bar coboundary of the universal cochain
`PiTensorProduct.tprod`. -/
lemma barBoundary_tprod (a : Fin (n + 2) → A) :
    ((precyclicBar R A).barBoundary n).hom (tprod R a) =
      barCoboundary R A ((precyclicBar R A).obj n) n (tprod R) a := by
  simp [PrecyclicObject.barBoundary_def, barCoboundary_apply, hochschildFace_castSucc]

end precyclicBar

section Map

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

/-- Precomposition with `precyclicBarMap f` is the pullback of multilinear cochains along `f`. -/
@[reassoc (attr := simp)]
lemma precyclicBarMap_app_comp_desc (f : A →ₙₐ[R] B) {n : ℕ} {M : ModuleCat.{max u v} R}
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ B) M) :
    (precyclicBarMap f).app n ≫ precyclicBar.desc φ =
      precyclicBar.desc (φ.compLinearMap fun _ ↦ (f : A →ₗ[R] B)) :=
  precyclicBar.hom_ext fun a ↦ by simp [Function.comp_def]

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

end Map

/-! ### The bar complex of a unital algebra -/

namespace precyclicBar

variable (R : Type u) [CommRing R] (A : Type v) [Ring A] [Algebra R A]

/-- For a unital algebra, the bar complex `(A^{⊗(n+1)}, b')` is contractible, through the operator
`a₀ ⊗ ⋯ ⊗ aₙ ↦ 1 ⊗ a₀ ⊗ ⋯ ⊗ aₙ`. -/
def barContraction : Homotopy (𝟙 (precyclicBar R A).barComplex) 0 :=
  .mkChainComplex _
    (fun n ↦ desc (TauCeti.barContraction R A ((precyclicBar R A).obj (n + 1)) n (tprod R)))
    (hom_ext fun a ↦ by
      have h := congr($(barContraction_barCoboundary_zero (R := R) (A := A)
        (M := (precyclicBar R A).obj 0) (tprod R)) a)
      rw [barContraction_apply, ← barBoundary_tprod] at h
      simp [h])
    (fun n ↦ hom_ext fun a ↦ by
      have h := congr($(barCoboundary_barContraction_add_barContraction_barCoboundary
        (R := R) (A := A) (M := (precyclicBar R A).obj (n + 1)) (tprod R)) a)
      rw [_root_.add_apply, barContraction_apply, ← barBoundary_tprod] at h
      rw [PrecyclicObject.barComplex_d, PrecyclicObject.barComplex_d, barBoundary_comp_desc]
      simpa using h.symm)

variable {R A}

/-- The contraction of the bar complex inserts the unit in front of a pure tensor. -/
-- The types of the linear map are given as terms of the precyclic module, to which `simp` rewrites
-- the terms of the bar complex.
@[simp]
lemma barContraction_hom_tprod (n : ℕ) (a : Fin (n + 1) → A) :
    ModuleCat.Hom.hom (A := (precyclicBar R A).obj n) (B := (precyclicBar R A).obj (n + 1))
      ((barContraction R A).hom n (n + 1)) (tprod R a) = tprod R (Fin.cons (1 : A) a) := by
  rw [barContraction, Homotopy.mkChainComplex_hom_succ, desc_tprod, barContraction_apply]

/-- Connes' operator on cochains is the transpose of `(1 - T) s N`. -/
@[reassoc]
lemma connesB_desc {m : ℕ} {M : ModuleCat.{max u v} R}
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 2) ↦ A) M) :
    ((precyclicBar R A).cyclicNorm m).asHom ≫ (barContraction R A).hom m (m + 1) ≫
        (1 - (precyclicBar R A).cyclicOperator (m + 1)).asHom ≫ desc φ =
      desc (connesB R A M m φ) := by
  have h : (1 - (precyclicBar R A).cyclicOperator (m + 1)).asHom ≫ desc φ =
      desc (φ - cyclicOperator R A M (m + 1) φ) := by
    simp [End.sub_asHom, End.one_asHom, Preadditive.sub_comp]
  have hs : (barContraction R A).hom m (m + 1) ≫ desc (φ - cyclicOperator R A M (m + 1) φ) =
      desc (TauCeti.barContraction R A M m (φ - cyclicOperator R A M (m + 1) φ)) :=
    hom_ext fun a ↦ by
      -- The term of degree `m` of the bar complex is by definition that of `precyclicBar R A`.
      rw [desc_tprod, TauCeti.barContraction_apply]
      exact (congrArg _ (barContraction_hom_tprod m a)).trans (desc_tprod _ _)
  rw [h, hs, cyclicNorm_comp_desc, connesB_apply]

variable {B : Type v} [Ring B] [Algebra R B]

/-- Every morphism between the precyclic bar constructions of unital algebras induces a
quasi-isomorphism of bar complexes, since both complexes are contractible. The morphism need not
come from a unital homomorphism of algebras. -/
instance quasiIso_barComplexMap (f : precyclicBar R A ⟶ precyclicBar R B) :
    QuasiIso (PrecyclicObject.barComplexMap f) :=
  HomologicalComplex.quasiIso_of_acyclic _ (barContraction R A).acyclic
    (barContraction R B).acyclic

end precyclicBar

end TauCeti
