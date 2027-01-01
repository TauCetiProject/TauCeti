/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CyclicCohomology.Normalized.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Module.BigOperators

/-!
# Normalized Hochschild chains and their mixed operators

Normalized chains are the quotient of the tensor power of `A` by the span of tensors
having a unit in a noninitial slot. Their universal property identifies linear maps out
of them with normalized multilinear cochains, with arbitrary module coefficients.
In particular normalization does not kill degree-zero scalar chains. On the ground ring
every normalized chain of positive degree vanishes.

The Hochschild boundary `b` and Connes' boundary `B` descend to this quotient. Their
transposes are exactly the existing normalized cochain operators, so the cochain identities
give `b² = B² = bB + Bb = 0` on chains. On a tensor, `B` is the signed sum of cyclic
rotations with an initial unit. These are the operators used for periodic Chern chains.
The map `bPred` is `b` with values in the preceding degree, extended by zero to degree zero, for
identities which hold in all degrees. Maps that are multilinear and normalized in each of two tuples
extend to bilinear maps of normalized chains, `lift₂`.
Linear maps of normalized chains commuting with `b` assemble into a chain map, `chainMapOfComm`.
Since `B` sends cycles to cycles and boundaries to boundaries, it descends to normalized
Hochschild homology as `homologyB : HH_n(A/R) → HH_{n+1}(A/R)`, computed on representing cycles
by the map `cyclesB` on cycles (`homologyB_homologyπ`, `homologyB_homologyπ_of_chain`), and it
squares to zero there (`homologyB_homologyB`).

This file uses the quotient-by-degeneracies model. Its identification with the tensor product
having factors `A / R1` is in `Normalized.TensorCoordinates`. The homology of
`TauCeti.normalizedHochschildChains.chainComplex` is identified with the Hochschild homology of
`A` with coefficients in `A` by `TauCeti.hochschildHomologySelfIso`, in
`TauCeti.RingTheory.CyclicCohomology.Normalized.HochschildHomology`.

## References

* J.-L. Loday, *Cyclic Homology*, §§1.1 and 2.1.
* A. Connes, *Noncommutative Geometry*, Chapter III, §1.

The construction uses `PiTensorProduct.lift` and `Submodule.liftQ`; the mixed identities
are transposed from `TauCeti.RingTheory.CyclicCohomology.Normalized.Basic`.
-/

public section

noncomputable section

namespace TauCeti

open PiTensorProduct
open scoped TensorProduct

section Quotient

variable (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] [One A]

/-- The span of tensors with a unit in a noninitial slot. -/
def degenerateHochschildChains (n : ℕ) :
    Submodule R (⨂[R] (_ : Fin (n + 1)), A) :=
  Submodule.span R {t | ∃ (a : Fin (n + 1) → A) (i : Fin (n + 1)),
    i ≠ 0 ∧ a i = 1 ∧ tprod R a = t}

variable {R A} in
/-- A pure tensor with a unit in a noninitial slot is degenerate. -/
theorem tprod_mem_degenerateHochschildChains {n : ℕ} (a : Fin (n + 1) → A) (i : Fin (n + 1))
    (hi : i ≠ 0) (ha : a i = 1) : tprod R a ∈ degenerateHochschildChains R A n :=
  Submodule.subset_span ⟨a, i, hi, ha, rfl⟩

/-- A linear map kills all degenerate tensors exactly when its multilinear cochain is
normalized. -/
theorem degenerateHochschildChains_le_ker_iff {M : Type*} [AddCommGroup M] [Module R M]
    {n : ℕ} (f : (⨂[R] (_ : Fin (n + 1)), A) →ₗ[R] M) :
    degenerateHochschildChains R A n ≤ f.ker ↔
      f.compMultilinearMap (tprod R) ∈ normalizedHochschildCochains R A M n := by
  rw [degenerateHochschildChains, Submodule.span_le, mem_normalizedHochschildCochains_iff]
  exact ⟨fun h a i hi ha ↦ h ⟨a, i, hi, ha, rfl⟩,
    fun h _ ⟨a, i, hi, ha, ht⟩ ↦ ht ▸ h a i hi ha⟩

/-- Normalized Hochschild chains, as tensors modulo degenerate tensors. -/
abbrev normalizedHochschildChains (n : ℕ) :=
  (⨂[R] (_ : Fin (n + 1)), A) ⧸ degenerateHochschildChains R A n

namespace normalizedHochschildChains

/-- The universal normalized multilinear tensor. -/
def tensor (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) (normalizedHochschildChains R A n) :=
  (degenerateHochschildChains R A n).mkQ.compMultilinearMap (tprod R)

/-- The universal normalized tensor is the class of the pure tensor. -/
theorem tensor_apply {n : ℕ} (a : Fin (n + 1) → A) :
    tensor R A n a = Submodule.Quotient.mk (tprod R a) :=
  (rfl)

/-- A tensor with a noninitial unit is zero in normalized chains. -/
theorem tensor_eq_zero {n : ℕ} (a : Fin (n + 1) → A) (i : Fin (n + 1))
    (hi : i ≠ 0) (ha : a i = 1) : tensor R A n a = 0 :=
  Submodule.Quotient.mk_eq_zero _ |>.2 (tprod_mem_degenerateHochschildChains a i hi ha)

/-- Inserting a unit in a noninitial slot makes a normalized tensor zero. -/
@[simp]
theorem tensor_update_one {n : ℕ} (a : Fin (n + 1) → A) (i : Fin (n + 1)) (hi : i ≠ 0) :
    tensor R A n (Function.update a i 1) = 0 :=
  tensor_eq_zero R A _ i hi (Function.update_self _ _ _)

/-- The universal tensor is a normalized cochain with values in normalized chains. -/
theorem tensor_mem_normalizedHochschildCochains (n : ℕ) :
    tensor R A n ∈ normalizedHochschildCochains R A (normalizedHochschildChains R A n) n :=
  (mem_normalizedHochschildCochains_iff).2 (tensor_eq_zero R A)

variable {R A} {M : Type*} [AddCommGroup M] [Module R M]

/-- Linear maps on normalized chains are determined by their values on tensors. -/
@[ext]
theorem hom_ext {n : ℕ} {f g : normalizedHochschildChains R A n →ₗ[R] M}
    (h : ∀ a, f (tensor R A n a) = g (tensor R A n a)) : f = g := by
  apply LinearMap.ext
  intro x
  obtain ⟨t, rfl⟩ := (degenerateHochschildChains R A n).mkQ_surjective x
  exact LinearMap.congr_fun (PiTensorProduct.ext (MultilinearMap.ext h) :
    f ∘ₗ (degenerateHochschildChains R A n).mkQ =
      g ∘ₗ (degenerateHochschildChains R A n).mkQ) t

/-- Extend a normalized cochain uniquely to a linear map on normalized chains. -/
def lift {n : ℕ} (φ : normalizedHochschildCochains R A M n) :
    normalizedHochschildChains R A n →ₗ[R] M :=
  (degenerateHochschildChains R A n).liftQ (PiTensorProduct.lift φ.val)
    ((degenerateHochschildChains_le_ker_iff R A _).2 (by
      simpa only [← PiTensorProduct.lift_symm, LinearEquiv.symm_apply_apply] using φ.property))

/-- The extension evaluates on tensors as the original cochain. -/
@[simp]
theorem lift_tensor {n : ℕ} (φ : normalizedHochschildCochains R A M n)
    (a : Fin (n + 1) → A) : lift φ (tensor R A n a) = φ.val a :=
  PiTensorProduct.lift.tprod _

variable (R A M) in
/-- The universal property of normalized chains, with arbitrary module coefficients. -/
def cochainEquiv (n : ℕ) : (normalizedHochschildChains R A n →ₗ[R] M) ≃ₗ[R]
    normalizedHochschildCochains R A M n where
  toFun f := ⟨f.compMultilinearMap (tensor R A n),
    f.compMultilinearMap_mem_normalizedHochschildCochains
      (tensor_mem_normalizedHochschildCochains R A n)⟩
  invFun := lift
  left_inv _ := hom_ext fun a ↦ lift_tensor _ a
  right_inv φ := Subtype.ext (MultilinearMap.ext (lift_tensor φ))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The universal-property equivalence is evaluation on normalized tensors. -/
@[simp]
theorem cochainEquiv_apply {n : ℕ} (f : normalizedHochschildChains R A n →ₗ[R] M) :
    (cochainEquiv R A M n f).val = f.compMultilinearMap (tensor R A n) := (rfl)

/-- The inverse universal-property equivalence is the extension of a normalized cochain. -/
@[simp]
theorem cochainEquiv_symm_apply {n : ℕ} (φ : normalizedHochschildCochains R A M n) :
    (cochainEquiv R A M n).symm φ = lift φ := (rfl)

section Bilinear

variable {A' : Type*} [AddCommGroup A'] [Module R A'] [One A'] {m n : ℕ}

/-- Bilinear maps on normalized chains are determined by their values on pairs of tensors. -/
theorem hom_ext₂ {f g : normalizedHochschildChains R A m →ₗ[R]
      normalizedHochschildChains R A' n →ₗ[R] M}
    (h : ∀ a a', f (tensor R A m a) (tensor R A' n a') = g (tensor R A m a) (tensor R A' n a')) :
    f = g :=
  hom_ext fun a ↦ hom_ext fun a' ↦ h a a'

/-- Extend a map that is multilinear and normalized in each of two tuples to a bilinear map on
normalized chains. -/
def lift₂ (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 1) ↦ A)
      (MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A') M))
    (hφ : ∀ a i, i ≠ 0 → a i = 1 → φ a = 0)
    (hφ' : ∀ a a' i, i ≠ 0 → a' i = 1 → φ a a' = 0) :
    normalizedHochschildChains R A m →ₗ[R] normalizedHochschildChains R A' n →ₗ[R] M :=
  lift ⟨(cochainEquiv R A' M n).symm.toLinearMap.compMultilinearMap
      (φ.codRestrict (normalizedHochschildCochains R A' M n)
        fun a ↦ mem_normalizedHochschildCochains_iff.2 (hφ' a)),
    mem_normalizedHochschildCochains_iff.2 fun a i hi ha ↦ by
      have h : φ.codRestrict (normalizedHochschildCochains R A' M n)
          (fun a ↦ mem_normalizedHochschildCochains_iff.2 (hφ' a)) a = 0 :=
        Subtype.ext (by rw [MultilinearMap.codRestrict_apply_coe, hφ a i hi ha, Submodule.coe_zero])
      rw [LinearMap.compMultilinearMap_apply, h, map_zero]⟩

/-- The bilinear extension evaluates on a pair of tensors as the original map. -/
@[simp]
theorem lift₂_tensor_tensor (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 1) ↦ A)
      (MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A') M))
    (hφ : ∀ a i, i ≠ 0 → a i = 1 → φ a = 0)
    (hφ' : ∀ a a' i, i ≠ 0 → a' i = 1 → φ a a' = 0) (a : Fin (m + 1) → A)
    (a' : Fin (n + 1) → A') :
    lift₂ φ hφ hφ' (tensor R A m a) (tensor R A' n a') = φ a a' := by
  simp [lift₂]

end Bilinear

end normalizedHochschildChains

/-- There are no degenerate tensors in degree zero. -/
@[simp]
theorem degenerateHochschildChains_zero : degenerateHochschildChains R A 0 = ⊥ := by
  simp [degenerateHochschildChains]

namespace normalizedHochschildChains

/-- Normalization preserves the full algebra in degree zero. -/
def zeroEquiv : normalizedHochschildChains R A 0 ≃ₗ[R] A :=
  ((degenerateHochschildChains R A 0).quotEquivOfEqBot
    (degenerateHochschildChains_zero R A)).trans (PiTensorProduct.subsingletonEquiv (0 : Fin 1))

/-- The degree-zero identification sends a one-factor tensor to its entry. -/
@[simp]
theorem zeroEquiv_tensor (a : Fin 1 → A) : zeroEquiv R A (tensor R A 0 a) = a 0 := by
  simp [zeroEquiv, tensor, Submodule.quotEquivOfEqBot_apply_mk]

/-- The inverse degree-zero identification is the one-factor tensor. -/
@[simp]
theorem zeroEquiv_symm_apply (a : A) :
    (zeroEquiv R A).symm a = tensor R A 0 (fun _ ↦ a) := by
  apply (zeroEquiv R A).injective
  simp

/-- Connes' boundary on normalized chains, raising degree by one. -/
def B (n : ℕ) : normalizedHochschildChains R A n →ₗ[R]
    normalizedHochschildChains R A (n + 1) :=
  lift ⟨connesB R A _ n (tensor R A (n + 1)),
    connesB_mem_normalizedHochschildCochains
      (tensor_mem_normalizedHochschildCochains R A (n + 1))⟩

/-- Connes' boundary is the signed cyclic sum with an inserted initial unit. -/
theorem B_tensor (n : ℕ) (a : Fin (n + 1) → A) :
    B R A n (tensor R A n a) =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n * k) •
        tensor R A (n + 1) (Fin.cons 1 (a ∘ (finRotate (n + 1) ^ k).symm)) := by
  rw [B, lift_tensor]
  exact connesB_apply_of_mem_normalizedHochschildCochains
    (tensor_mem_normalizedHochschildCochains R A (n + 1)) a

/-- Connes' boundary kills a tensor with a unit in any slot, including the initial slot. -/
theorem B_tensor_eq_zero_of_eq_one {n : ℕ} (a : Fin (n + 1) → A) (i : Fin (n + 1))
    (ha : a i = 1) : B R A n (tensor R A n a) = 0 := by
  rw [B, lift_tensor]
  exact connesB_apply_eq_zero_of_mem_normalizedHochschildCochains
    (tensor_mem_normalizedHochschildCochains R A (n + 1)) a i ha

/-- On a constant tensor of even degree, Connes' boundary inserts an initial unit and
multiplies by the number of factors. -/
theorem B_tensor_const {n : ℕ} (hn : Even n) (a : A) :
    B R A n (tensor R A n (fun _ ↦ a)) =
      (n + 1) • tensor R A (n + 1) (Fin.cons 1 (fun _ ↦ a)) := by
  rw [B_tensor]
  simp [Function.comp_def, (hn.mul_right _).neg_one_pow]

variable {R A} {M : Type*} [AddCommGroup M] [Module R M]

/-- The transpose of the normalized Connes boundary is Connes' cochain operator. -/
theorem _root_.LinearMap.comp_normalizedHochschild_B_tensor {n : ℕ}
    (f : normalizedHochschildChains R A (n + 1) →ₗ[R] M) :
    (f ∘ₗ B R A n).compMultilinearMap (tensor R A n) =
      connesB R A M n (f.compMultilinearMap (tensor R A (n + 1))) := by
  ext a
  rw [connesB_apply_of_mem_normalizedHochschildCochains
    (f.compMultilinearMap_mem_normalizedHochschildCochains
      (tensor_mem_normalizedHochschildCochains R A (n + 1)))]
  simp [B_tensor]

variable (R A)

/-- Connes' normalized boundary squares to zero. -/
@[simp]
theorem B_B (n : ℕ) : B R A (n + 1) ∘ₗ B R A n = 0 := by
  apply hom_ext
  intro a
  have hB : (B R A (n + 1)).compMultilinearMap (tensor R A (n + 1)) =
      connesB R A _ (n + 1) (tensor R A (n + 2)) := by
    simpa using (LinearMap.id : normalizedHochschildChains R A (n + 2) →ₗ[R] _)
      |>.comp_normalizedHochschild_B_tensor
  have h := MultilinearMap.congr_fun
    ((B R A (n + 1)).comp_normalizedHochschild_B_tensor) a
  simpa only [hB, connesB_connesB, zero_apply,
    LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.zero_apply] using h

end normalizedHochschildChains

end Quotient

section GroundRing

variable (R : Type*) [CommRing R]

/-- On the ground ring the normalized chains vanish in positive degrees: for `n ≥ 1`,
`a₀ ⊗ a₁ ⊗ ⋯ ⊗ aₙ = a₁ • (a₀ ⊗ 1 ⊗ a₂ ⊗ ⋯ ⊗ aₙ)` is degenerate. -/
instance (n : ℕ) : Subsingleton (normalizedHochschildChains R R (n + 1)) :=
  have h : (LinearMap.id : normalizedHochschildChains R R (n + 1) →ₗ[R] _) = 0 :=
    (normalizedHochschildChains.cochainEquiv R R _ (n + 1)).injective (Subsingleton.elim _ _)
  ⟨fun x y ↦ (LinearMap.congr_fun h x).trans (LinearMap.congr_fun h y).symm⟩

end GroundRing

namespace normalizedHochschildChains

section Operators

variable (R A : Type*) [CommRing R] [NonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- The Hochschild boundary on normalized chains, lowering degree by one. -/
def b (n : ℕ) : normalizedHochschildChains R A (n + 1) →ₗ[R]
    normalizedHochschildChains R A n :=
  lift ⟨hochschildCoboundary R A _ n (tensor R A n),
    hochschildCoboundary_mem_normalizedHochschildCochains
      (tensor_mem_normalizedHochschildCochains R A n)⟩

/-- The Hochschild boundary on normalized chains of degree `n`, with values in degree `n - 1`. It is
zero in degree zero. -/
def bPred : ∀ n : ℕ, normalizedHochschildChains R A n →ₗ[R] normalizedHochschildChains R A (n - 1)
  | 0 => 0
  | n + 1 => b R A n

/-- The Hochschild boundary vanishes in degree zero. -/
@[simp]
theorem bPred_zero : bPred R A 0 = 0 := (rfl)

/-- In positive degrees, `bPred` is the Hochschild boundary `b`. -/
@[simp]
theorem bPred_succ (n : ℕ) : bPred R A (n + 1) = b R A n := (rfl)

/-- On tensors the normalized Hochschild boundary is the alternating sum of multiplication
faces, with the last face multiplying the last and first arguments in that order. -/
theorem b_tensor (n : ℕ) (a : Fin (n + 2) → A) :
    b R A n (tensor R A (n + 1) a) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • tensor R A n (hochschildFace i a) := by
  rw [b, lift_tensor, hochschildCoboundary_apply]

/-- The three multiplication faces of the Hochschild boundary on a normalized degree-two
tensor. The cyclic face multiplies the last entry by the first. -/
theorem b_tensor_pair (a₀ x y : A) :
    b R A 1 (tensor R A 2 (Fin.cons a₀ (Fin.cons x (fun _ : Fin 1 ↦ y)))) =
      tensor R A 1 (Fin.cons (a₀ * x) (fun _ ↦ y)) -
      tensor R A 1 (Fin.cons a₀ (fun _ ↦ x * y)) +
      tensor R A 1 (Fin.cons (y * a₀) (fun _ ↦ x)) := by
  rw [b, lift_tensor, hochschildCoboundary_one_apply]
  have h_pair (u v : A) : (![u, v] : Fin 2 → A) = Fin.cons u (fun _ ↦ v) := by
    funext i
    fin_cases i <;> rfl
  simp only [h_pair]
  -- The numerical indices of the common input tuple now evaluate definitionally.
  rfl

/-- On a constant idempotent tensor, the Hochschild boundary is zero in odd chain degree
and the same constant tensor in even chain degree. -/
theorem b_tensor_const {n : ℕ} {e : A} (he : IsIdempotentElem e) :
    b R A n (tensor R A (n + 1) (fun _ ↦ e)) =
      if Even n then 0 else tensor R A n (fun _ ↦ e) := by
  rw [b, lift_tensor]
  exact hochschildCoboundary_apply_const_of_isIdempotentElem _ he

/-- The boundary of the even-degree word `1 ⊗ e ⊗ ⋯ ⊗ e` for an idempotent `e`. -/
theorem b_tensor_cons_one {e : A} (he : IsIdempotentElem e) (k : ℕ) :
    b R A (2 * k + 1) (tensor R A (2 * k + 2) (Fin.cons 1 (fun _ ↦ e))) =
      2 • tensor R A (2 * k + 1) (fun _ ↦ e) -
        tensor R A (2 * k + 1) (Fin.cons 1 (fun _ ↦ e)) := by
  have hfirst : hochschildFace (0 : Fin (2 * k + 3)) (Fin.cons 1 (fun _ ↦ e)) =
      fun _ ↦ e := by
    exact hochschildFace_zero_cons_one _
  have hlast : hochschildFace (Fin.last (2 * k + 2)) (Fin.cons 1 (fun _ ↦ e)) =
      fun _ ↦ e := by
    rw [hochschildFace_last]
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  have hmiddle (i : Fin (2 * k + 1)) :
      hochschildFace i.succ.castSucc (Fin.cons 1 (fun _ ↦ e)) =
        Fin.cons 1 (fun _ ↦ e) := by
    rw [hochschildFace_succ_castSucc_cons, hochschildFace_const_of_isIdempotentElem he]
  rw [b_tensor, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [Fin.val_castSucc, Fin.val_succ, Fin.castSucc_zero, hmiddle, hfirst, hlast,
    Fin.val_zero, pow_zero, one_smul, Fin.val_last]
  have heven : Even (2 * k + 2) := ⟨k + 1, by omega⟩
  have hpow : (-1 : ℤ) ^ (2 * k + 2) = 1 := heven.neg_one_pow
  rw [hpow, one_smul]
  simp_rw [pow_succ, mul_neg_one, neg_smul]
  rw [Finset.sum_neg_distrib, ← Finset.sum_smul, Fin.sum_neg_one_pow]
  rw [ite_eq_right (Nat.not_even_two_mul_add_one k), one_smul]
  simp only [two_smul]
  abel

variable {R A} {M : Type*} [AddCommGroup M] [Module R M]

/-- The transpose of the normalized boundary is the Hochschild coboundary. -/
theorem _root_.LinearMap.comp_normalizedHochschild_b_tensor {n : ℕ}
    (f : normalizedHochschildChains R A n →ₗ[R] M) :
    (f ∘ₗ b R A n).compMultilinearMap (tensor R A (n + 1)) =
      hochschildCoboundary R A M n (f.compMultilinearMap (tensor R A n)) := by
  ext a
  simp [b_tensor, hochschildCoboundary_apply]

variable (R A)

/-- The two normalized boundaries anticommute in positive degree. -/
theorem b_B_add_B_b (n : ℕ) :
    b R A (n + 1) ∘ₗ B R A (n + 1) + B R A n ∘ₗ b R A n = 0 := by
  apply hom_ext
  intro a
  have hb : (b R A (n + 1)).compMultilinearMap (tensor R A (n + 2)) =
      hochschildCoboundary R A _ (n + 1) (tensor R A (n + 1)) := by
    simpa using (LinearMap.id : normalizedHochschildChains R A (n + 1) →ₗ[R] _)
      |>.comp_normalizedHochschild_b_tensor
  have hB : (B R A n).compMultilinearMap (tensor R A n) =
      connesB R A _ n (tensor R A (n + 1)) := by
    simpa using (LinearMap.id : normalizedHochschildChains R A (n + 1) →ₗ[R] _)
      |>.comp_normalizedHochschild_B_tensor
  have h₁ := MultilinearMap.congr_fun ((b R A (n + 1)).comp_normalizedHochschild_B_tensor) a
  have h₂ := MultilinearMap.congr_fun ((B R A n).comp_normalizedHochschild_b_tensor) a
  have h := MultilinearMap.congr_fun
    (hochschildCoboundary_connesB_add_connesB_hochschildCoboundary (tensor R A (n + 1))) a
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply] at h₁ h₂
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply]
  rw [h₁, h₂, hb, hB]
  exact (add_comm _ _).trans (by simpa only [add_apply, zero_apply] using h)

/-- The two normalized boundaries anticommute in positive degree, pointwise. -/
theorem b_B_add_B_b_apply (n : ℕ) (x : normalizedHochschildChains R A (n + 1)) :
    b R A (n + 1) (B R A (n + 1) x) + B R A n (b R A n x) = 0 := by
  simpa using LinearMap.congr_fun (b_B_add_B_b R A n) x

/-- The mixed identity at degree zero, where the outgoing Hochschild boundary is zero. -/
@[simp]
theorem b_B_zero : b R A 0 ∘ₗ B R A 0 = 0 := by
  apply hom_ext
  intro a
  have hb : (b R A 0).compMultilinearMap (tensor R A 1) =
      hochschildCoboundary R A _ 0 (tensor R A 0) := by
    simpa using (LinearMap.id : normalizedHochschildChains R A 0 →ₗ[R] _)
      |>.comp_normalizedHochschild_b_tensor
  have h := MultilinearMap.congr_fun ((b R A 0).comp_normalizedHochschild_B_tensor) a
  simpa only [hb, connesB_hochschildCoboundary_zero, zero_apply,
    LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.zero_apply] using h

end Operators

section Commutative

variable (R A : Type*) [CommRing R] [NonAssocCommRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- For commutative multiplication, the boundary into degree zero vanishes. -/
@[simp]
theorem b_zero_eq_zero : b R A 0 = 0 := by
  apply hom_ext
  intro a
  rw [LinearMap.zero_apply, b_tensor, Fin.sum_univ_two]
  have h : hochschildFace 0 a = hochschildFace 1 a := by
    have hlast : (1 : Fin 2) = Fin.last 1 := rfl
    rw [hlast, hochschildFace_last, ← Fin.castSucc_zero, hochschildFace_castSucc,
      Fin.castSucc_zero]
    funext j
    rw [Fin.fin_one_eq_zero j]
    have hz : ((0 : Fin 1) : ℕ) = ((0 : Fin 2) : ℕ) := rfl
    rw [Fin.contractNth_apply_of_eq _ _ _ _ hz, Fin.cons_zero]
    exact mul_comm _ _
  simp only [h, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
    add_neg_cancel]

end Commutative

section Associative

variable (R A : Type*) [CommRing R] [Ring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- The normalized Hochschild boundary squares to zero. -/
@[simp]
theorem b_b (n : ℕ) : b R A n ∘ₗ b R A (n + 1) = 0 := by
  apply hom_ext
  intro a
  have hb : (b R A n).compMultilinearMap (tensor R A (n + 1)) =
      hochschildCoboundary R A _ n (tensor R A n) := by
    simpa using (LinearMap.id : normalizedHochschildChains R A n →ₗ[R] _)
      |>.comp_normalizedHochschild_b_tensor
  have h := MultilinearMap.congr_fun ((b R A n).comp_normalizedHochschild_b_tensor) a
  simpa only [hb, hochschildCoboundary_hochschildCoboundary, zero_apply,
    LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.zero_apply] using h

open CategoryTheory in
/-- The native chain complex of normalized Hochschild chains with boundary `b`. -/
def chainComplex : ChainComplex (ModuleCat R) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of R (normalizedHochschildChains R A n))
    (fun n ↦ ModuleCat.ofHom (b R A n)) fun n ↦ by
      apply ModuleCat.hom_ext
      exact b_b R A n

open CategoryTheory in
/-- Identify the degree-`n` term of the native complex with normalized chains. -/
def chainComplexXIso (n : ℕ) :
    (chainComplex R A).X n ≅ ModuleCat.of R (normalizedHochschildChains R A n) := Iso.refl _

open CategoryTheory in
/-- The normalized Hochschild complex of `R` over itself vanishes in positive degrees. -/
theorem isZero_chainComplex_self_X_succ (R : Type*) [CommRing R] (n : ℕ) :
    Limits.IsZero ((chainComplex R R).X (n + 1)) :=
  (ModuleCat.isZero_of_subsingleton (.of R (normalizedHochschildChains R R (n + 1)))).of_iso
    (chainComplexXIso R R (n + 1))

open CategoryTheory in
/-- Under the term identifications, the differential of the native complex is `b`. -/
@[reassoc, elementwise]
theorem chainComplex_d (n : ℕ) :
    (chainComplex R A).d (n + 1) n ≫ (chainComplexXIso R A n).hom =
      (chainComplexXIso R A (n + 1)).hom ≫ ModuleCat.ofHom (b R A n) := by
  simp [chainComplex, chainComplexXIso]

open CategoryTheory in
/-- Cycles of the normalized Hochschild complex are determined by their underlying chains. -/
theorem cycles_ext {n : ℕ} {z₁ z₂ : (chainComplex R A).cycles n}
    (h : (chainComplexXIso R A n).hom ((chainComplex R A).iCycles n z₁) =
      (chainComplexXIso R A n).hom ((chainComplex R A).iCycles n z₂)) : z₁ = z₂ :=
  (chainComplex R A).moduleCat_iCycles_injective n
    ((chainComplexXIso R A n).toLinearEquiv.injective h)

section Homology

open CategoryTheory CategoryTheory.Limits

/-- Connes' boundary applied to the underlying chain of a cycle, as a morphism into the native
complex in the next degree. -/
private def cyclesBAux (n : ℕ) : (chainComplex R A).cycles n ⟶ (chainComplex R A).X (n + 1) :=
  (chainComplex R A).iCycles n ≫ (chainComplexXIso R A n).hom ≫ ModuleCat.ofHom (B R A n) ≫
    (chainComplexXIso R A (n + 1)).inv

private theorem cyclesB_cond (n : ℕ) :
    cyclesBAux R A n ≫ (chainComplex R A).d (n + 1) n = 0 := by
  rw [← cancel_mono (chainComplexXIso R A n).hom, zero_comp]
  ext z
  simp only [cyclesBAux, Category.assoc, ConcreteCategory.comp_apply, ModuleCat.hom_ofHom,
    ModuleCat.hom_zero, LinearMap.zero_apply]
  rw [chainComplex_d_apply, Iso.inv_hom_id_apply]
  cases n with
  | zero => exact LinearMap.congr_fun (b_B_zero R A) _
  | succ m =>
    have hz := congrArg (chainComplexXIso R A m).hom
      ((chainComplex R A).moduleCat_d_iCycles_apply (m + 1) m z)
    rw [chainComplex_d_apply, map_zero] at hz
    have h := b_B_add_B_b_apply R A m
      ((chainComplexXIso R A (m + 1)).hom ((chainComplex R A).iCycles (m + 1) z))
    rw [hz, map_zero, add_zero] at h
    simpa using h

/-- Connes' boundary sends normalized Hochschild cycles to cycles. -/
def cyclesB (n : ℕ) : (chainComplex R A).cycles n ⟶ (chainComplex R A).cycles (n + 1) :=
  (chainComplex R A).liftCycles (cyclesBAux R A n) n (ChainComplex.next_nat_succ n)
    (cyclesB_cond R A n)

/-- The underlying chain of `cyclesB z` is Connes' boundary of the underlying chain of `z`. -/
theorem iCycles_cyclesB (n : ℕ) (z : (chainComplex R A).cycles n) :
    (chainComplexXIso R A (n + 1)).hom ((chainComplex R A).iCycles (n + 1) (cyclesB R A n z)) =
      B R A n ((chainComplexXIso R A n).hom ((chainComplex R A).iCycles n z)) := by
  have h := ConcreteCategory.congr_hom ((chainComplex R A).liftCycles_i (cyclesBAux R A n) n
    (ChainComplex.next_nat_succ n) (cyclesB_cond R A n)) z
  simp only [ConcreteCategory.comp_apply] at h
  rw [cyclesB, h]
  simp [cyclesBAux]

private theorem toCycles_cyclesB (n : ℕ) :
    (chainComplex R A).toCycles (n + 1) n ≫ cyclesB R A n =
      ((chainComplexXIso R A (n + 1)).hom ≫ ModuleCat.ofHom (-B R A (n + 1)) ≫
        (chainComplexXIso R A (n + 2)).inv) ≫ (chainComplex R A).toCycles (n + 2) (n + 1) := by
  rw [← cancel_mono ((chainComplex R A).iCycles (n + 1)),
    ← cancel_mono (chainComplexXIso R A (n + 1)).hom]
  ext y
  simp only [Category.assoc, ConcreteCategory.comp_apply]
  rw [iCycles_cyclesB, (chainComplex R A).moduleCat_iCycles_toCycles_apply,
    (chainComplex R A).moduleCat_iCycles_toCycles_apply, chainComplex_d_apply,
    chainComplex_d_apply, Iso.inv_hom_id_apply]
  have h := b_B_add_B_b_apply R A n ((chainComplexXIso R A (n + 1)).hom y)
  rw [add_eq_zero_iff_neg_eq] at h
  simp only [ModuleCat.hom_ofHom, LinearMap.neg_apply, map_neg]
  exact h.symm

/-- **Connes' operator on normalized Hochschild homology**, `B : HH_n(A/R) → HH_{n+1}(A/R)`,
induced by Connes' boundary on normalized chains, which anticommutes with the Hochschild
boundary. -/
def homologyB (n : ℕ) :
    (chainComplex R A).homology n →ₗ[R] (chainComplex R A).homology (n + 1) :=
  (CokernelCofork.IsColimit.desc' ((chainComplex R A).homologyIsCokernel (n + 1) n
    (ChainComplex.prev ℕ n)) (cyclesB R A n ≫ (chainComplex R A).homologyπ (n + 1)) (by
      rw [← Category.assoc, toCycles_cyclesB, Category.assoc,
        HomologicalComplex.toCycles_comp_homologyπ, comp_zero])).val.hom

/-- Connes' operator on homology factors the descent of `cyclesB` through the cokernel
`homologyπ`; this is the defining property of the cokernel descent in `homologyB`. -/
theorem homologyπ_homologyB (n : ℕ) :
    (chainComplex R A).homologyπ n ≫ ModuleCat.ofHom (homologyB R A n) =
      cyclesB R A n ≫ (chainComplex R A).homologyπ (n + 1) :=
  Cofork.IsColimit.π_desc ((chainComplex R A).homologyIsCokernel (n + 1) n _)

/-- Connes' operator on the homology class of a cycle is the class of `cyclesB` of that cycle. -/
@[simp]
theorem homologyB_homologyπ (n : ℕ) (z : (chainComplex R A).cycles n) :
    homologyB R A n ((chainComplex R A).homologyπ n z) =
      (chainComplex R A).homologyπ (n + 1) (cyclesB R A n z) :=
  ConcreteCategory.congr_hom (homologyπ_homologyB R A n) z

/-- Connes' operator on homology is computed by `B` on any representing cycles. -/
theorem homologyB_homologyπ_of_chain {n : ℕ} {z : (chainComplex R A).cycles n}
    {w : (chainComplex R A).cycles (n + 1)}
    (h : (chainComplexXIso R A (n + 1)).hom ((chainComplex R A).iCycles (n + 1) w) =
      B R A n ((chainComplexXIso R A n).hom ((chainComplex R A).iCycles n z))) :
    homologyB R A n ((chainComplex R A).homologyπ n z) =
      (chainComplex R A).homologyπ (n + 1) w := by
  rw [homologyB_homologyπ]
  congr 1
  exact cycles_ext R A (by rw [iCycles_cyclesB, h])

/-- Connes' operator squares to zero on normalized Hochschild homology. -/
@[simp]
theorem homologyB_comp_homologyB (n : ℕ) : homologyB R A (n + 1) ∘ₗ homologyB R A n = 0 := by
  ext x
  obtain ⟨z, rfl⟩ := (chainComplex R A).moduleCat_homologyπ_surjective n x
  rw [LinearMap.comp_apply, homologyB_homologyπ, homologyB_homologyπ, LinearMap.zero_apply]
  have hw0 : cyclesB R A (n + 1) (cyclesB R A n z) = 0 := cycles_ext R A (by
    rw [iCycles_cyclesB, iCycles_cyclesB, ← LinearMap.comp_apply, B_B, LinearMap.zero_apply,
      map_zero, map_zero])
  rw [hw0, map_zero]

/-- Connes' operator squares to zero on normalized Hochschild homology, on elements. -/
@[simp]
theorem homologyB_homologyB (n : ℕ) (x : (chainComplex R A).homology n) :
    homologyB R A (n + 1) (homologyB R A n x) = 0 := by
  rw [← LinearMap.comp_apply, homologyB_comp_homologyB, LinearMap.zero_apply]

end Homology

end Associative

section ChainMapOfComm

universe u v

variable {R : Type u} {A A' : Type v} [CommRing R] [Ring A] [Ring A'] [Module R A] [Module R A']
  [IsScalarTower R A A] [SMulCommClass R A A] [IsScalarTower R A' A'] [SMulCommClass R A' A']
  (φ : ∀ n, normalizedHochschildChains R A n →ₗ[R] normalizedHochschildChains R A' n)
  (hφ : ∀ n, b R A' n ∘ₗ φ (n + 1) = φ n ∘ₗ b R A n)

open CategoryTheory

/-- The chain map of normalized Hochschild complexes given in degree `n` by a linear map `φ n` of
normalized chains, for maps `φ n` that commute with the Hochschild boundary. -/
def chainMapOfComm : chainComplex R A ⟶ chainComplex R A' :=
  ChainComplex.ofHom (fun n ↦ (chainComplexXIso R A n).hom ≫ ModuleCat.ofHom (φ n) ≫
    (chainComplexXIso R A' n).inv) fun n ↦ by
      rw [← cancel_mono (chainComplexXIso R A' n).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [chainComplex_d_assoc, chainComplex_d, Iso.inv_hom_id_assoc]
      congr 1
      exact ModuleCat.hom_ext (hφ n)

/-- The degree-`n` component of `chainMapOfComm φ hφ` is `φ n`. -/
theorem chainMapOfComm_f (n : ℕ) :
    (chainMapOfComm φ hφ).f n ≫ (chainComplexXIso R A' n).hom =
      (chainComplexXIso R A n).hom ≫ ModuleCat.ofHom (φ n) := by
  simp [chainMapOfComm, ChainComplex.ofHom]

/-- The degree-`n` component of `chainMapOfComm φ hφ` is `φ n`, on elements. -/
theorem chainMapOfComm_f_apply (n : ℕ) (x : (chainComplex R A).X n) :
    (chainComplexXIso R A' n).hom ((chainMapOfComm φ hφ).f n x) =
      φ n ((chainComplexXIso R A n).hom x) := by
  rw [← ConcreteCategory.comp_apply, chainMapOfComm_f, ConcreteCategory.comp_apply,
    ModuleCat.ofHom_apply]

/-- The underlying chain of the image of a cycle under `chainMapOfComm φ hφ` is the image of its
underlying chain under `φ n`. -/
theorem iCycles_cyclesMap_chainMapOfComm (n : ℕ) (z : (chainComplex R A).cycles n) :
    (chainComplexXIso R A' n).hom ((chainComplex R A').iCycles n
      (HomologicalComplex.cyclesMap (chainMapOfComm φ hφ) n z)) =
      φ n ((chainComplexXIso R A n).hom ((chainComplex R A).iCycles n z)) := by
  rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, chainMapOfComm_f_apply]

end ChainMapOfComm

section CommutativeComplex

variable (R A : Type*) [CommRing R] [CommRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

open CategoryTheory in
/-- For commutative multiplication, every normalized one-chain is a cycle. -/
theorem d_one_chainComplexXIso_inv (t : normalizedHochschildChains R A 1) :
    (chainComplex R A).d 1 0 ((chainComplexXIso R A 1).inv t) = 0 := by
  rw [← (chainComplexXIso R A 0).toLinearEquiv.map_eq_zero_iff, Iso.toLinearEquiv_apply,
    chainComplex_d_apply, Iso.inv_hom_id_apply, b_zero_eq_zero]
  exact LinearMap.zero_apply t

end CommutativeComplex

end normalizedHochschildChains

end TauCeti
