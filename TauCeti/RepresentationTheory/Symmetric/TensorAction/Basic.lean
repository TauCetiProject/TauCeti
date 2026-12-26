/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.Algebra.Group.Action.End
public import TauCeti.GroupTheory.Perm.FiberSubgroup
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power
import TauCeti.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.PiTensorProduct.Basic
import TauCeti.LinearAlgebra.PiTensorProduct.Basis.Basic

/-!
# Permuting tensor factors

This file defines the symmetric-group action on a power of a module by permuting its tensor
factors. Mathlib's `Representation.asAlgebraHom` then extends the action linearly to the group
algebra, which is the action used by Young symmetrizers.

The construction reuses `PiTensorProduct.reindex`; the convention is
`σ • (⨂ₜ i, m i) = ⨂ₜ i, m (σ⁻¹ i)`.

## Main definitions

* `PiTensorProduct.reindexRepresentation` is the permutation action for an arbitrary index type
  and module.
* `permTensorAction` specializes it to `(Fin n → R)^{⊗d}`.
* `permTensorActionAlgHom` is its `Representation.asAlgebraHom` extension to `R[S_d]`.
* `TauCeti.wordPermutationEquivTensorPower` identifies the permutation module on basis words
  with the tensor power for any basis and finite factor index. Open the scope `TauCeti.TensorWord`
  for the inverse-precomposition action on words.
* `TauCeti.tensorPowerBasis` is the monomial basis of `(Rⁿ)^{⊗d}`, on which the action is a
  reindexing.

## Main results

* `TauCeti.finrank_tensorPower` is the dimension count `dim (Rⁿ)^{⊗d} = nᵈ` that the monomial
  basis supplies.
* `Matrix.piTensorProductMap_tensorPowerBasis` and
  `Matrix.toMatrix_piTensorProductMap_tensorPowerBasis`: in the monomial basis, a matrix `A` acting
  in every tensor factor has the Kronecker power `Matrix.kroneckerPower (Fin d) A` as its matrix.
* `Module.Basis.toMatrix_reindexRepresentation`: in the basis of tensor products of basis
  vectors, a permutation of the tensor factors has a factor-permutation matrix
  `Matrix.permMatrixHom` as its matrix.
* `TauCeti.toMatrix_permTensorAction`: in the monomial basis, a permutation of the tensor factors
  has a factor-permutation matrix `Matrix.permMatrixHom` as its matrix.
* `PiTensorProduct.repr_reindexRepresentation_asAlgebraHom_piTensorProduct`: for a basis of `M`,
  the coefficient of `v_J` in `a • v_I` is the sum of the coefficients of `a` at the permutations
  carrying the word `I` to the word `J`; `TauCeti.repr_permTensorActionAlgHom_tensorPowerBasis` is
  the case of the monomial basis.
* `PiTensorProduct.map_reindex_range_reindexRepresentation_asAlgebraHom` transports the image of
  a group-algebra element along any equivalence of tensor-factor index types.
-/

public section

open scoped TensorProduct

universe u v w

namespace PiTensorProduct

variable (R : Type u) (M : Type v) (ι : Type w)
variable [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The representation of the permutation group of `ι` on the `ι`-indexed tensor power,
acting by reindexing the tensor factors. -/
noncomputable def reindexRepresentation :
    Representation R (Equiv.Perm ι) (⨂[R] _ : ι, M) where
  toFun σ := (reindex R (fun _ : ι => M) σ).toLinearMap
  map_one' := by
    simpa only [Equiv.Perm.one_def, Module.End.one_eq_id,
      LinearEquiv.refl_toLinearMap] using
      congrArg LinearEquiv.toLinearMap
        (reindex_refl (R := R) (s := fun _ : ι => M))
  map_mul' σ τ := (reindex_perm_comp R M σ τ).symm

/-- The permutation representation acts by `PiTensorProduct.reindex`. -/
@[simp]
theorem reindexRepresentation_apply (σ : Equiv.Perm ι) :
    reindexRepresentation R M ι σ = (reindex R (fun _ : ι => M) σ).toLinearMap :=
  (rfl)

/-- Permuting factors commutes with applying the same linear map in every tensor factor. -/
theorem commute_reindexRepresentation_map (σ : Equiv.Perm ι) (f : M →ₗ[R] M) :
    Commute (reindexRepresentation R M ι σ) (map fun _ : ι => f) := by
  apply LinearMap.ext
  intro x
  simpa only [mul_apply_eq_comp, reindexRepresentation_apply,
    LinearEquiv.coe_toLinearMap] using
    (map_reindex (f := fun _ : ι => f) σ x).symm

/-- Every element of the group algebra commutes with applying the same linear map in every
tensor factor. -/
theorem commute_reindexRepresentation_asAlgebraHom_map
    (a : MonoidAlgebra R (Equiv.Perm ι)) (f : M →ₗ[R] M) :
    Commute ((reindexRepresentation R M ι).asAlgebraHom a) (map fun _ : ι => f) := by
  induction a using MonoidAlgebra.induction_on with
  | of σ =>
    simpa only [Representation.asAlgebraHom_of] using commute_reindexRepresentation_map R M ι σ f
  | add a b ha hb => simpa only [map_add] using ha.add_left hb
  | smul r a ha => simpa only [map_smul] using ha.smul_left r

/-- The group-algebra action on a pure tensor is the corresponding finite linear combination
of reindexed pure tensors. -/
theorem reindexRepresentation_asAlgebraHom_apply_tprod
    (a : MonoidAlgebra R (Equiv.Perm ι)) (m : ι → M) :
    (reindexRepresentation R M ι).asAlgebraHom a (tprod R m) =
      a.coeff.sum fun σ r => r • tprod R (fun i => m (σ.symm i)) := by
  classical
  simp [Representation.asAlgebraHom_def, MonoidAlgebra.lift_apply, Finsupp.sum,
    LinearMap.sum_apply]

/-- Relabeling tensor factors along an equivalence transports the image of a group-algebra
element onto the image of its transport to the permutation group of the new index type. -/
theorem map_reindex_range_reindexRepresentation_asAlgebraHom {κ : Type*} (e : ι ≃ κ)
    (a : MonoidAlgebra R (Equiv.Perm ι)) :
    (LinearMap.range ((reindexRepresentation R M ι).asAlgebraHom a)).map
        (reindex R (fun _ => M) e : (⨂[R] _ : ι, M) →ₗ[R] (⨂[R] _ : κ, M)) =
      LinearMap.range ((reindexRepresentation R M κ).asAlgebraHom
        (MonoidAlgebra.domCongr R R e.permCongrHom a)) := by
  have h :
      (reindex R (fun _ => M) e).toLinearMap ∘ₗ
          (reindexRepresentation R M ι).asAlgebraHom a =
        (reindexRepresentation R M κ).asAlgebraHom
            (MonoidAlgebra.domCongr R R e.permCongrHom a) ∘ₗ
          (reindex R (fun _ => M) e).toLinearMap := by
    induction a using MonoidAlgebra.induction_on with
    | of σ =>
      ext f
      simp [MonoidAlgebra.of_apply, Equiv.permCongrHom_coe, Equiv.permCongr_def,
        ← Equiv.trans_assoc]
    | add a b ha hb => simp [ha, hb, LinearMap.comp_add, LinearMap.add_comp]
    | smul r a ha => simp [ha, LinearMap.comp_smul, LinearMap.smul_comp]
  rw [← LinearMap.range_comp, h]
  exact LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)

/-- **The matrix of a factor permutation.** For a basis `b` of `M` indexed by `κ`, a permutation
`σ` of the factors of the `ι`-indexed tensor power of `M` has the matrix
`Matrix.permMatrixHom (Equiv.piCongrLeft' _ σ)` in the basis of tensor products of vectors of `b`:
the entry at `(i, j)` is `1` when `i = j ∘ σ⁻¹`, and `0` otherwise. -/
theorem _root_.Module.Basis.toMatrix_reindexRepresentation {R : Type u} {M : Type v} {ι : Type w}
    {κ : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (b : Module.Basis κ R M) (σ : Equiv.Perm ι) :
    LinearMap.toMatrix (Basis.piTensorProduct fun _ : ι ↦ b) (Basis.piTensorProduct fun _ : ι ↦ b)
        (reindexRepresentation R M ι σ) =
      Matrix.permMatrixHom (Equiv.piCongrLeft' (fun _ ↦ κ) σ) := by
  let B := Basis.piTensorProduct fun _ : ι ↦ b
  have h : reindexRepresentation R M ι σ =
      (B.equiv B (Equiv.piCongrLeft' (fun _ ↦ κ) σ)).toLinearMap := by
    refine B.ext fun j ↦ ?_
    rw [LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply]
    simp [B, Basis.piTensorProduct_apply]
  rw [h, Module.Basis.toMatrix_basis_equiv_eq_toMatrix_toPEquiv_symm, Matrix.permMatrixHom_apply,
    Equiv.Perm.inv_def]

variable {R M ι} in
/-- **The matrix entries of the group-algebra action in a tensor power basis.** For a basis `b` of
`M`, the coefficient of the basis tensor `v_J` in `a • v_I` is the sum of the coefficients of `a` at
the permutations `σ` carrying the word `I` to the word `J`, that is with `J ∘ σ = I`. -/
theorem repr_reindexRepresentation_asAlgebraHom_piTensorProduct {κ : Type*} [Fintype ι]
    [DecidableEq ι] [DecidableEq κ] (b : Module.Basis κ R M) (a : MonoidAlgebra R (Equiv.Perm ι))
    (I J : ι → κ) :
    (Basis.piTensorProduct fun _ : ι => b).repr
        ((reindexRepresentation R M ι).asAlgebraHom a
          ((Basis.piTensorProduct fun _ : ι => b) I)) J =
      ∑ σ : Equiv.Perm ι with (∀ k, J (σ k) = I k), a.coeff σ := by
  simp [Representation.asAlgebraHom_def, MonoidAlgebra.lift_apply, Finsupp.sum_fintype,
    LinearMap.sum_apply, -Basis.piTensorProduct_apply, Basis.piTensorProduct_repr_reindex,
    Finsupp.single_apply, funext_iff, eq_comm, Finset.sum_filter]

end PiTensorProduct

namespace TauCeti

variable (R : Type u) (n d : ℕ)
variable [CommSemiring R]

/-- The symmetric-group action on `(Fin n → R)^{⊗d}` by permutation of tensor factors. -/
noncomputable def permTensorAction :
    Representation R (Equiv.Perm (Fin d)) (⨂[R] _ : Fin d, Fin n → R) :=
  PiTensorProduct.reindexRepresentation R (Fin n → R) (Fin d)

/-- The symmetric-group action on `(Fin n → R)^{⊗d}` is the reindexing representation for the
index type `Fin d`. -/
theorem permTensorAction_def :
    permTensorAction R n d = PiTensorProduct.reindexRepresentation R (Fin n → R) (Fin d) :=
  (rfl)

/-- A permutation acts on `(Fin n → R)^{⊗d}` by `PiTensorProduct.reindex`. -/
@[simp]
theorem permTensorAction_apply (σ : Equiv.Perm (Fin d)) :
    permTensorAction R n d σ =
      (PiTensorProduct.reindex R (fun _ : Fin d => Fin n → R) σ).toLinearMap :=
  (rfl)

/-- The group-algebra action of `R[S_d]` on `(Fin n → R)^{⊗d}` induced by factor
permutations. -/
noncomputable def permTensorActionAlgHom :
    MonoidAlgebra R (Equiv.Perm (Fin d)) →ₐ[R]
      Module.End R (⨂[R] _ : Fin d, Fin n → R) :=
  (permTensorAction R n d).asAlgebraHom

/-- The group-algebra action of `R[S_d]` is the linear extension of `permTensorAction`. -/
theorem permTensorActionAlgHom_def :
    permTensorActionAlgHom R n d = (permTensorAction R n d).asAlgebraHom :=
  (rfl)

/-- A single permutation, viewed in the group algebra, acts by `permTensorAction`. -/
theorem permTensorActionAlgHom_of (σ : Equiv.Perm (Fin d)) :
    permTensorActionAlgHom R n d (MonoidAlgebra.of R (Equiv.Perm (Fin d)) σ) =
      permTensorAction R n d σ := by
  rw [permTensorActionAlgHom_def, Representation.asAlgebraHom_of]

/-- The group-algebra action of `a ∈ R[S_d]` is the coefficient-weighted sum of the permutation
actions. -/
theorem permTensorActionAlgHom_eq_sum (a : MonoidAlgebra R (Equiv.Perm (Fin d))) :
    permTensorActionAlgHom R n d a = ∑ σ, a.coeff σ • permTensorAction R n d σ := by
  simp [permTensorActionAlgHom_def, Representation.asAlgebraHom_def, MonoidAlgebra.lift_apply,
    Finsupp.sum_fintype]

/-- The group-algebra action on a pure tensor of `(Fin n → R)^{⊗d}` is the corresponding finite
linear combination of reindexed pure tensors. -/
@[simp]
theorem permTensorActionAlgHom_apply_tprod (a : MonoidAlgebra R (Equiv.Perm (Fin d)))
    (m : Fin d → (Fin n → R)) :
    permTensorActionAlgHom R n d a (PiTensorProduct.tprod R m) =
      a.coeff.sum fun σ r => r • PiTensorProduct.tprod R fun i => m (σ.symm i) := by
  rw [permTensorActionAlgHom_def, permTensorAction_def]
  exact PiTensorProduct.reindexRepresentation_asAlgebraHom_apply_tprod R (Fin n → R) (Fin d) a m

/-- Relabeling the tensor factors along `finCongr h`, for `h : m = d`, transports the image of
`a ∈ R[S_m]` onto the image of its transport to `R[S_d]`. -/
theorem map_reindex_range_permTensorAction_asAlgebraHom {m : ℕ} (h : m = d)
    (a : MonoidAlgebra R (Equiv.Perm (Fin m))) :
    (LinearMap.range ((permTensorAction R n m).asAlgebraHom a)).map
        (PiTensorProduct.reindex R (fun _ => Fin n → R) (finCongr h) :
          (⨂[R] _ : Fin m, Fin n → R) →ₗ[R] (⨂[R] _ : Fin d, Fin n → R)) =
      LinearMap.range ((permTensorAction R n d).asAlgebraHom
        (MonoidAlgebra.domCongr R R (finCongr h).permCongrHom a)) := by
  simpa only [permTensorAction_def] using
    PiTensorProduct.map_reindex_range_reindexRepresentation_asAlgebraHom R (Fin n → R) (Fin m)
      (finCongr h) a

/-- The monomial basis of `(Rⁿ)^{⊗d}`: the basis vector at `f : Fin d → Fin n` is the pure tensor
whose `i`-th factor is the `f i`-th standard basis vector of `Rⁿ`. -/
noncomputable def tensorPowerBasis :
    Module.Basis (Fin d → Fin n) R (⨂[R] _ : Fin d, Fin n → R) :=
  Basis.piTensorProduct fun _ => Pi.basisFun R (Fin n)

/-- The monomial basis is the tensor product of the standard bases.  The definition is not
exposed, so this is its defining equation, used to compare it with the `Basis.piTensorProduct`
spelling of the weight theory. -/
theorem tensorPowerBasis_def :
    tensorPowerBasis R n d = Basis.piTensorProduct fun _ : Fin d => Pi.basisFun R (Fin n) :=
  (rfl)

@[simp]
theorem tensorPowerBasis_apply (f : Fin d → Fin n) :
    tensorPowerBasis R n d f = PiTensorProduct.tprod R fun i => Pi.single (f i) (1 : R) := by
  classical
  rw [tensorPowerBasis, Basis.piTensorProduct_apply]
  simp

/-- A diagonal tensor operator can take a distinct-letter basis tensor to any basis tensor. -/
theorem exists_map_tensorPowerBasis_eq {w : Fin d → Fin n} (hw : Function.Injective w)
    (J : Fin d → Fin n) :
    ∃ f : (Fin n → R) →ₗ[R] (Fin n → R),
      PiTensorProduct.map (fun _ : Fin d => f) (tensorPowerBasis R n d w) =
        tensorPowerBasis R n d J := by
  classical
  let f := (Pi.basisFun R (Fin n)).constr R
    (Function.extend w (fun i => (Pi.basisFun R (Fin n)) (J i)) (fun _ => 0))
  have hf (i : Fin d) : f (Pi.single (w i) 1) = Pi.single (J i) 1 := by
    rw [← Pi.basisFun_apply R (Fin n), Module.Basis.constr_basis]
    simpa only [Pi.basisFun_apply] using
      hw.extend_apply (fun i => (Pi.basisFun R (Fin n)) (J i)) (fun _ => 0) i
  refine ⟨f, ?_⟩
  simp only [tensorPowerBasis_apply, PiTensorProduct.map_tprod, hf]

/-- **The dimension of `(Rⁿ)^{⊗d}` is `nᵈ`**, read off the monomial basis
`TauCeti.tensorPowerBasis`, whose index type is `Fin d → Fin n`. -/
theorem finrank_tensorPower [StrongRankCondition R] :
    Module.finrank R (⨂[R] _ : Fin d, Fin n → R) = n ^ d := by
  rw [Module.finrank_eq_card_basis (tensorPowerBasis R n d), Fintype.card_fun]
  simp

/-- **A matrix acting diagonally on the monomial basis of `(Rⁿ)^{⊗d}`.** Applying `A` in every
tensor factor sends the basis tensor `e_u` to `∑ v, (∏ i, A (v i) (u i)) • e_v`, so its matrix in
the monomial basis is the Kronecker power of `A`. -/
theorem _root_.Matrix.piTensorProductMap_tensorPowerBasis {R : Type u} [CommSemiring R] {n d : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (u : Fin d → Fin n) :
    PiTensorProduct.map (fun _ : Fin d => A.mulVecLin) (tensorPowerBasis R n d u) =
      ∑ v, A.kroneckerPower (Fin d) v u • tensorPowerBasis R n d v := by
  have hcol : ∀ i, A.mulVecLin (Pi.single (u i) (1 : R)) =
      ∑ c, A c (u i) • Pi.single c (1 : R) := fun i => by
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, ← (Pi.basisFun R (Fin n)).sum_repr
      (A.col (u i))]
    simp [Matrix.col_apply]
  simp only [tensorPowerBasis_apply, PiTensorProduct.map_tprod, hcol,
    MultilinearMap.map_sum_finset, MultilinearMap.map_smul_univ]
  simp

/-- **The matrix of `A^{⊗d}` in the monomial basis is the Kronecker power of `A`.** The matrix of
`A` acting in every tensor factor of `(Rⁿ)^{⊗d}`, in the basis `TauCeti.tensorPowerBasis`, is
`Matrix.kroneckerPower (Fin d) A`. -/
theorem _root_.Matrix.toMatrix_piTensorProductMap_tensorPowerBasis {R : Type u} [CommSemiring R]
    {n d : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    LinearMap.toMatrix (tensorPowerBasis R n d) (tensorPowerBasis R n d)
        (PiTensorProduct.map fun _ : Fin d => A.mulVecLin) =
      A.kroneckerPower (Fin d) := by
  rw [tensorPowerBasis_def]
  exact A.toMatrix_piTensorProductMap_mulVecLin

-- These two derived normal forms remain explicit rewrite lemmas: `simpNF` detects each as already
-- provable from the underlying tensor-action rules, so adding them to the simp set is redundant.
/-- A permutation acts on the monomial basis of `(Rⁿ)^{⊗d}` by precomposing the index function
with its inverse. -/
theorem permTensorAction_tensorPowerBasis (σ : Equiv.Perm (Fin d)) (f : Fin d → Fin n) :
    permTensorAction R n d σ (tensorPowerBasis R n d f) =
      tensorPowerBasis R n d fun i => f (σ.symm i) := by
  simp

/-- **The matrix of a factor permutation in the monomial basis.** In the basis
`TauCeti.tensorPowerBasis`, the permutation `σ` of the tensor factors of `(Rⁿ)^{⊗d}` has the
factor-permutation matrix `Matrix.permMatrixHom (Equiv.piCongrLeft' _ σ)` as its matrix: the entry
at `(i, j)` is `1` when `i = j ∘ σ⁻¹`, and `0` otherwise. -/
theorem toMatrix_permTensorAction (σ : Equiv.Perm (Fin d)) :
    LinearMap.toMatrix (tensorPowerBasis R n d) (tensorPowerBasis R n d)
        (permTensorAction R n d σ) =
      Matrix.permMatrixHom (Equiv.piCongrLeft' (fun _ ↦ Fin n) σ) := by
  rw [permTensorAction_def, tensorPowerBasis_def]
  exact Module.Basis.toMatrix_reindexRepresentation _ σ

/-- A group-algebra basis element acts on a monomial basis vector by precomposition and
scaling. -/
theorem permTensorActionAlgHom_single_tensorPowerBasis (ρ : Equiv.Perm (Fin d)) (r : R)
    (f : Fin d → Fin n) :
    permTensorActionAlgHom R n d (MonoidAlgebra.single ρ r) (tensorPowerBasis R n d f) =
      r • tensorPowerBasis R n d fun i => f (ρ.symm i) := by
  rw [permTensorActionAlgHom_def, Representation.asAlgebraHom_single, LinearMap.smul_apply,
    permTensorAction_tensorPowerBasis]

/-- The group-algebra action on a monomial basis vector is the coefficient-weighted sum of the
precomposed monomial basis vectors. -/
theorem permTensorActionAlgHom_apply_tensorPowerBasis
    (a : MonoidAlgebra R (Equiv.Perm (Fin d))) (f : Fin d → Fin n) :
    permTensorActionAlgHom R n d a (tensorPowerBasis R n d f) =
      ∑ σ ∈ a.coeff.support,
        a.coeff σ • tensorPowerBasis R n d fun i => f (σ.symm i) := by
  rw [tensorPowerBasis_apply, permTensorActionAlgHom_apply_tprod, Finsupp.sum]
  exact Finset.sum_congr rfl fun σ _ => by rw [tensorPowerBasis_apply]

/-- **The matrix entries of the group-algebra action in the monomial basis.** The coefficient of
the basis tensor `v_J` in `a • v_I` is the sum of the coefficients of `a` at the permutations `σ`
carrying the word `I` to the word `J`, that is with `J ∘ σ = I`. -/
theorem repr_permTensorActionAlgHom_tensorPowerBasis (a : MonoidAlgebra R (Equiv.Perm (Fin d)))
    (I J : Fin d → Fin n) :
    (tensorPowerBasis R n d).repr (permTensorActionAlgHom R n d a (tensorPowerBasis R n d I)) J =
      ∑ σ : Equiv.Perm (Fin d) with (∀ k, J (σ k) = I k), a.coeff σ := by
  rw [permTensorActionAlgHom_def, permTensorAction_def, tensorPowerBasis_def]
  convert PiTensorProduct.repr_reindexRepresentation_asAlgebraHom_piTensorProduct
    (Pi.basisFun R (Fin n)) a I J

namespace TensorWord

/-- Place permutations act on words by inverse precomposition. -/
scoped instance mulAction (ι κ : Type*) : MulAction (Equiv.Perm ι) (ι → κ) :=
  arrowAction

/-- The letter at a given place of a permuted word. -/
@[simp]
theorem smul_apply {ι κ : Type*} (σ : Equiv.Perm ι) (I : ι → κ) (t : ι) :
    (σ • I) t = I (σ.symm t) := by
  simpa only [Equiv.Perm.smul_def, Equiv.Perm.inv_def] using
    arrowAction_smul_apply σ I t

/-- The stabilizer permutes the positions of each letter independently. -/
theorem stabilizer_eq_fiberSubgroup {α ι : Type*} (I : α → ι) :
    MulAction.stabilizer (Equiv.Perm α) I = fiberSubgroup I := by
  ext σ
  rw [MulAction.mem_stabilizer_iff, ← comp_symm_eq_self_iff_mem_fiberSubgroup]
  simp only [funext_iff, smul_apply, Function.comp_apply]

end TensorWord

open scoped TensorWord

section WordBasis

variable {M κ : Type*} (ι : Type*) [Finite ι] [AddCommMonoid M] [Module R M]
  (b : Module.Basis κ R M)

variable {R ι} in
/-- Place permutations act on the product basis by inverse precomposition on words. -/
theorem _root_.PiTensorProduct.reindexRepresentation_piTensorProduct_apply
    (σ : Equiv.Perm ι) (I : ι → κ) :
    PiTensorProduct.reindexRepresentation R M ι σ ((Basis.piTensorProduct fun _ : ι => b) I) =
      (Basis.piTensorProduct fun _ : ι => b) (σ • I) := by
  simp [Basis.piTensorProduct_apply]

private noncomputable def wordLinearEquiv :
    MonoidAlgebra R (ι → κ) ≃ₗ[R] (⨂[R] _ : ι, M) :=
  (MonoidAlgebra.coeffLinearEquiv R).trans (Basis.piTensorProduct fun _ : ι => b).repr.symm

/-- A tensor power with a chosen basis is the permutation representation on basis words.
Specialize to `ι := Fin d` and `b := Pi.basisFun R (Fin n)` for `permTensorAction R n d`. -/
noncomputable def wordPermutationEquivTensorPower :
    (Representation.ofMulAction R (Equiv.Perm ι) (ι → κ)).Equiv
      (PiTensorProduct.reindexRepresentation R M ι) :=
  .mk (wordLinearEquiv R ι b) fun σ ↦ by
    apply MonoidAlgebra.lhom_ext'
    intro I
    apply LinearMap.ext_ring
    simp [wordLinearEquiv, Basis.piTensorProduct_apply, Function.comp_def]

/-- A word in the permutation module goes to its tensor basis vector, with its coefficient. -/
@[simp]
theorem wordPermutationEquivTensorPower_single (I : ι → κ) (r : R) :
    wordPermutationEquivTensorPower R ι b (MonoidAlgebra.single I r) =
      r • (Basis.piTensorProduct fun _ : ι => b) I := by
  rw [wordPermutationEquivTensorPower, Representation.Equiv.mk_apply]
  simp [wordLinearEquiv]

/-- The forward word comparison has precisely the permutation-module coefficients. -/
@[simp↓]
theorem repr_wordPermutationEquivTensorPower (v : MonoidAlgebra R (ι → κ)) (I : ι → κ) :
    (Basis.piTensorProduct fun _ : ι => b).repr (wordPermutationEquivTensorPower R ι b v) I =
      v.coeff I := by
  rw [wordPermutationEquivTensorPower, Representation.Equiv.mk_apply]
  simp [wordLinearEquiv]

/-- The inverse word comparison reads the tensor-basis coordinates. -/
@[simp]
theorem coeff_wordPermutationEquivTensorPower_symm (v : ⨂[R] _ : ι, M) (I : ι → κ) :
    ((wordPermutationEquivTensorPower R ι b).symm v).coeff I =
      (Basis.piTensorProduct fun _ : ι => b).repr v I := by
  rw [← repr_wordPermutationEquivTensorPower R ι b, Representation.Equiv.apply_symm_apply]

end WordBasis

end TauCeti
