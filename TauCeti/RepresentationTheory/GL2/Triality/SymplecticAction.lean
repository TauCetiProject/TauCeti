/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GL2.Triality.Action
public import TauCeti.RepresentationTheory.GL2.Triality.SymplecticForm
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The triality action is symplectic on the determinant-one locus

The triality representation of `GL₂(R) ≀ S₃` on `M₂(R) ⊗[R] R²` scales the triality symplectic
form `B ⊗ ∧` by a character: a triple `(g₀, g₁, g₂)` scales the determinant pairing by
`det g₀ * det g₂` and the area form by `det g₁`, while permutations of the three tensor factors
preserve the form. On the rank-one tensors `x₀ x₂ᵀ ⊗ x₁` the form is the product of the area forms
of the three factors (`TauCeti.GL2Triality.symplecticForm_vecMulVec_tmul`), and a matrix scales
the area form by its determinant (`Matrix.mulVec_area_fin_two`), so this is visible factor by
factor.

The character is the product of the determinants of the three matrices. Its kernel is the
semidirect product `S₃ ⋉ H`, where `H` is the group of triples whose determinants multiply to one,
and it is exactly the set of elements of the wreath product preserving the form. For scalar
triples `(a, b, c)` this kernel condition reads `(a * b * c) ^ 2 = 1`, not `a * b * c = 1`.

## Main definitions

* `TauCeti.GL2Triality.multiplier`: the character `GL₂(R) ≀ S₃ →* Rˣ` sending an element to the
  product of the determinants of its three matrices.
* `TauCeti.GL2Triality.prodDet`: the product-determinant homomorphism `GL₂(R)³ →* Rˣ`.
* `TauCeti.GL2Triality.prodDetOneSubgroup`: its kernel `H`, the triples whose determinants
  multiply to one.

## Main results

* `TauCeti.GL2Triality.mem_ker_multiplier_iff`: the kernel of the multiplier is `S₃ ⋉ H`.
* `TauCeti.GL2Triality.compl₁₂_symplecticForm_representation`: the triality representation scales
  the triality form by the multiplier.
* `TauCeti.GL2Triality.compl₁₂_symplecticForm_representation_eq_iff`: an element preserves the
  triality form exactly when it lies in the kernel of the multiplier.

## References

* Gal Dor, *Exotic Monoidal Structures and Abstractly Automorphic Representations for GL(2)*,
  Forum of Mathematics, Pi 11 (2023), e20, Constructions 2.7 and 2.9.
-/

public section

namespace TauCeti.GL2Triality

open Matrix TensorProduct

variable {R : Type*} [CommRing R]

section Multiplier

variable (R)

/-- The similitude character of the triality action: an element of `GL₂(R) ≀ S₃` is sent to the
product of the determinants of its three matrices. Its kernel is `S₃ ⋉ H`, where `H` is the group
of triples of invertible matrices whose determinants multiply to one. -/
noncomputable def multiplier : WreathProduct (GL (Fin 2) R) (Fin 3) →* Rˣ :=
  (WreathProduct.baseProd Rˣ (Fin 3)).comp (WreathProduct.map Matrix.GeneralLinearGroup.det)

variable {R}

/-- The multiplier is the product of the determinants of the three matrices. -/
@[simp]
theorem multiplier_apply (w : WreathProduct (GL (Fin 2) R) (Fin 3)) :
    multiplier R w = ∏ k, Matrix.GeneralLinearGroup.det (w.left k) := by
  simp [multiplier]

/-- On a triple of invertible matrices the multiplier is the product of their determinants. -/
theorem multiplier_inl (g : Fin 3 → GL (Fin 2) R) :
    multiplier R (SemidirectProduct.inl g) = ∏ k, Matrix.GeneralLinearGroup.det (g k) := by
  simp

/-- Permutations of the three tensor factors have trivial multiplier. -/
theorem multiplier_inr (σ : Equiv.Perm (Fin 3)) :
    multiplier R (SemidirectProduct.inr σ) = 1 := by
  simp

variable (R) in
/-- The product-determinant homomorphism `GL₂(R)³ →* Rˣ`: the restriction of the multiplier to the
triples of invertible matrices. -/
noncomputable def prodDet : (Fin 3 → GL (Fin 2) R) →* Rˣ :=
  (multiplier R).comp SemidirectProduct.inl

/-- The product-determinant homomorphism is the product of the determinants of the three
matrices. -/
@[simp]
theorem prodDet_apply (g : Fin 3 → GL (Fin 2) R) :
    prodDet R g = ∏ k, Matrix.GeneralLinearGroup.det (g k) :=
  multiplier_inl g

variable (R) in
/-- The group `H` of triples of invertible matrices whose determinants multiply to one: the kernel
of the product-determinant homomorphism. -/
noncomputable def prodDetOneSubgroup : Subgroup (Fin 3 → GL (Fin 2) R) :=
  (prodDet R).ker

/-- A triple lies in `H` exactly when the determinants of its three matrices multiply to one. -/
@[simp]
theorem mem_prodDetOneSubgroup_iff {g : Fin 3 → GL (Fin 2) R} :
    g ∈ prodDetOneSubgroup R ↔ ∏ k, Matrix.GeneralLinearGroup.det (g k) = 1 := by
  rw [prodDetOneSubgroup, MonoidHom.mem_ker, prodDet_apply]

/-- An element of `GL₂(R) ≀ S₃` lies in the kernel of the multiplier exactly when its triple of
matrices lies in `H`, whatever its permutation: the kernel is `S₃ ⋉ H`. -/
theorem mem_ker_multiplier_iff {w : WreathProduct (GL (Fin 2) R) (Fin 3)} :
    w ∈ (multiplier R).ker ↔ w.left ∈ prodDetOneSubgroup R := by
  rw [MonoidHom.mem_ker, multiplier_apply, mem_prodDetOneSubgroup_iff]

/-- A triple of invertible matrices lies in the kernel of the multiplier exactly when it lies
in `H`. -/
theorem inl_mem_ker_multiplier_iff {g : Fin 3 → GL (Fin 2) R} :
    SemidirectProduct.inl g ∈ (multiplier R).ker ↔ g ∈ prodDetOneSubgroup R := by
  rw [mem_ker_multiplier_iff, SemidirectProduct.left_inl]

end Multiplier

/-- The triality representation scales the triality form by the multiplier: a triple
`(g₀, g₁, g₂)` scales it by `det g₀ * det g₁ * det g₂`, and permutations of the tensor factors
preserve it. -/
theorem compl₁₂_symplecticForm_representation (w : WreathProduct (GL (Fin 2) R) (Fin 3)) :
    (symplecticForm R).compl₁₂ (representation R w) (representation R w) =
      (multiplier R w : R) • symplecticForm R := by
  refine linearMap_ext_vecMulVec_tmul fun a b c ↦ linearMap_ext_vecMulVec_tmul fun a' b' c' ↦ ?_
  simp only [LinearMap.compl₁₂_apply, LinearMap.smul_apply, representation_vecMulVec_tmul]
  -- Both sides are products over the three tensor factors; the action applies `w.left k` to the
  -- factor in position `w.right⁻¹ k`.
  refine (symplecticForm_vecMulVec_tmul
    (fun k ↦ (w.left k : Matrix (Fin 2) (Fin 2) R) *ᵥ ![a, b, c] (w.right⁻¹ k))
    (fun k ↦ (w.left k : Matrix (Fin 2) (Fin 2) R) *ᵥ ![a', b', c'] (w.right⁻¹ k))).trans ?_
  rw [smul_eq_mul, symplecticForm_tmul_tmul, detFinTwoBilin_apply_entries, multiplier_apply,
    Units.coe_prod]
  simp only [mulVec_area_fin_two, Finset.prod_mul_distrib, Matrix.GeneralLinearGroup.val_det_apply]
  rw [Equiv.prod_comp w.right⁻¹
    fun k ↦ ![a, b, c] k 0 * ![a', b', c'] k 1 - ![a, b, c] k 1 * ![a', b', c'] k 0]
  simp only [Fin.prod_univ_three, vecMulVec_apply, cons_val_zero, cons_val_one, cons_val_two,
    tail_cons, head_cons]
  ring

/-- The triality representation scales the triality form by the multiplier, evaluated on a pair
of vectors. -/
@[simp]
theorem symplecticForm_representation_apply (w : WreathProduct (GL (Fin 2) R) (Fin 3))
    (x y : Matrix (Fin 2) (Fin 2) R ⊗[R] (Fin 2 → R)) :
    symplecticForm R (representation R w x) (representation R w y) =
      multiplier R w * symplecticForm R x y := by
  simpa using LinearMap.congr_fun₂ (compl₁₂_symplecticForm_representation w) x y

/-- An element of `GL₂(R) ≀ S₃` preserves the triality form exactly when it lies in the kernel
of the multiplier, that is, in `S₃ ⋉ H`. -/
theorem compl₁₂_symplecticForm_representation_eq_iff
    (w : WreathProduct (GL (Fin 2) R) (Fin 3)) :
    (symplecticForm R).compl₁₂ (representation R w) (representation R w) = symplecticForm R ↔
      w ∈ (multiplier R).ker := by
  rw [compl₁₂_symplecticForm_representation, MonoidHom.mem_ker]
  refine ⟨fun h ↦ Units.ext ?_, fun h ↦ by rw [h, Units.val_one, one_smul]⟩
  -- The vectors `E₀₀ ⊗ e₀` and `E₁₁ ⊗ e₁` pair to one, which detects the scalar.
  have := LinearMap.congr_fun₂ h (vecMulVec (Pi.single 0 1) (Pi.single 0 1) ⊗ₜ Pi.single 0 1)
    (vecMulVec (Pi.single 1 1) (Pi.single 1 1) ⊗ₜ Pi.single 1 1)
  simpa [symplecticForm_tmul_tmul, detFinTwoBilin_apply_entries, vecMulVec_apply] using this

end TauCeti.GL2Triality
