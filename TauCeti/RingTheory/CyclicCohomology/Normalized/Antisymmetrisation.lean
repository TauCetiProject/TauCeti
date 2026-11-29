/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Alternating.Basic
public import TauCeti.RingTheory.CyclicCohomology.Normalized.Chains
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.GroupTheory.Perm.Basic

/-!
# Antisymmetrised normalized Hochschild cycles

The signed permutation sum of a tensor, alternating over all entries after the first, is
a cycle for any commutative algebra. A transposition pairs the terms of each interior
face, and rotating the permuted entries matches the first and last faces with opposite
boundary signs.

## References

* V. Ginzburg, *Lectures on noncommutative geometry*, arXiv:math/0506603, §9.2.
-/

public section

open Equiv Function

noncomputable section

namespace TauCeti.normalizedHochschildChains

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

/-- The normalized antisymmetrised chain, alternating in the entries after the coefficient. -/
def antisymmetrisedChain (n : ℕ) (a₀ : A) :
    A [⋀^Fin n]→ₗ[R] normalizedHochschildChains R A n :=
  ((tensor R A n).curryLeft a₀).alternatization

/-- The antisymmetrised chain is the signed sum over all orders of its noninitial entries. -/
theorem antisymmetrisedChain_apply (n : ℕ) (a₀ : A) (a : Fin n → A) :
    antisymmetrisedChain R A n a₀ a =
      ∑ σ : Perm (Fin n), σ.sign • tensor R A n (Fin.cons a₀ (a ∘ σ)) := by
  simp only [antisymmetrisedChain, MultilinearMap.alternatization_apply,
    MultilinearMap.domDomCongr_apply, MultilinearMap.curryLeft_apply]
  simp only [Function.comp_def]

private theorem contractNth_mul_comp_swap (n : ℕ) (j : Fin n) (a : Fin (n + 1) → A) :
    Fin.contractNth j.castSucc (· * ·) (a ∘ swap j.castSucc j.succ) =
      Fin.contractNth j.castSucc (· * ·) a := by
  funext k
  rcases lt_trichotomy k j with h | rfl | h
  · have h₁ : k.castSucc ≠ j.castSucc := by
      exact fun he ↦ h.ne (Fin.castSucc_injective _ he)
    have h₂ : k.castSucc ≠ j.succ := by
      intro he
      have hv := congrArg Fin.val he
      simp only [Fin.val_castSucc, Fin.val_succ] at hv
      omega
    have hk : (k : ℕ) < (j.castSucc : ℕ) := h
    simp only [Fin.contractNth_apply_of_lt _ _ _ _ hk, Function.comp_apply,
      swap_apply_of_ne_of_ne h₁ h₂]
  · have hk : (k : ℕ) = (k.castSucc : ℕ) := rfl
    simp only [Fin.contractNth_apply_of_eq _ _ _ _ hk, Function.comp_apply, swap_apply_left,
      swap_apply_right, mul_comm]
  · have h₁ : k.succ ≠ j.castSucc := by
      intro he
      have hv := congrArg Fin.val he
      simp only [Fin.val_castSucc, Fin.val_succ] at hv
      omega
    have h₂ : k.succ ≠ j.succ := by
      exact fun he ↦ h.ne' (Fin.succ_injective _ he)
    have hk : (j.castSucc : ℕ) < (k : ℕ) := h
    simp only [Fin.contractNth_apply_of_gt _ _ _ _ hk, Function.comp_apply,
      swap_apply_of_ne_of_ne h₁ h₂]

private theorem innerFace_sum_eq_zero (n : ℕ) (a₀ : A) (a : Fin (n + 1) → A) (j : Fin n) :
    (∑ σ : Perm (Fin (n + 1)), σ.sign •
      tensor R A n (hochschildFace j.succ.castSucc (Fin.cons a₀ (a ∘ σ)))) = 0 := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    apply sum_sign_smul_eq_zero_of_mul_swap _ j.castSucc j.succ (by
      simp [Fin.ext_iff])
    intro σ
    rw [hochschildFace_succ_castSucc_cons, hochschildFace_succ_castSucc_cons,
      hochschildFace_castSucc, hochschildFace_castSucc]
    exact congrArg (fun w ↦ tensor R A (n + 1) (Fin.cons a₀ w))
      (contractNth_mul_comp_swap A (n + 1) j (a ∘ σ))

private theorem firstFace_rotate (n : ℕ) (a₀ : A) (a : Fin (n + 1) → A) :
    hochschildFace 0 (Fin.cons a₀ (a ∘ (finRotate (n + 1)).symm)) =
      hochschildFace (Fin.last (n + 1)) (Fin.cons a₀ a) := by
  rw [← Fin.castSucc_zero, hochschildFace_castSucc, Fin.castSucc_zero, Fin.contractNth_zero_cons,
    hochschildFace_last]
  have hlast : (Fin.last (n + 1)) = (Fin.last n).succ := rfl
  simp only [Fin.cons_zero, Fin.cons_succ, hlast, Function.comp_apply,
    Fin.finRotate_symm_zero, mul_comm a₀]
  congr 1
  funext i
  simp only [Fin.tail, Function.comp_apply, Fin.finRotate_symm_succ]

private theorem lastFace_sum_eq (n : ℕ) (a₀ : A) (a : Fin (n + 1) → A) :
    (∑ σ : Perm (Fin (n + 1)), σ.sign •
      tensor R A n (hochschildFace (Fin.last (n + 1)) (Fin.cons a₀ (a ∘ σ)))) =
      (-1 : ℤ) ^ n • ∑ σ : Perm (Fin (n + 1)), σ.sign •
        tensor R A n (hochschildFace 0 (Fin.cons a₀ (a ∘ σ))) := by
  have h := Fintype.sum_equiv (Equiv.mulRight (finRotate (n + 1)).symm)
    (fun σ : Perm (Fin (n + 1)) ↦
      (-1 : ℤ) ^ n • (σ.sign •
        tensor R A n (hochschildFace (Fin.last (n + 1)) (Fin.cons a₀ (a ∘ σ)))))
    (fun σ : Perm (Fin (n + 1)) ↦
      σ.sign • tensor R A n (hochschildFace 0 (Fin.cons a₀ (a ∘ σ)))) (by
        intro σ
        rw [Equiv.coe_mulRight, Perm.sign_mul]
        have hs : Perm.sign ((finRotate (n + 1)).symm) = (-1 : ℤˣ) ^ n := by
          rw [Perm.sign_symm, sign_finRotate]
          simp
        rw [hs]
        have hface : hochschildFace 0
            (Fin.cons a₀ (a ∘ (σ * (finRotate (n + 1)).symm))) =
            hochschildFace (Fin.last (n + 1)) (Fin.cons a₀ (a ∘ σ)) :=
          firstFace_rotate A n a₀ (a ∘ σ)
        dsimp only
        rw [hface]
        simp [Units.smul_def, mul_zsmul, zsmul_comm])
  have hinv (x : normalizedHochschildChains R A n) :
      (-1 : ℤ) ^ n • ((-1 : ℤ) ^ n • x) = x := by
    rw [← mul_zsmul, ← mul_pow]
    simp
  rw [Finset.sum_zsmul] at h
  rw [← h, hinv]

/-- The antisymmetrised tensor has zero normalized Hochschild boundary. -/
theorem b_antisymmetrisedChain (n : ℕ) (a₀ : A) (a : Fin (n + 1) → A) :
    b R A n (antisymmetrisedChain R A (n + 1) a₀ a) = 0 := by
  have heq :
      b R A n (antisymmetrisedChain R A (n + 1) a₀ a) =
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • ∑ σ : Perm (Fin (n + 1)), σ.sign •
          tensor R A n (hochschildFace i (Fin.cons a₀ (a ∘ σ))) := by
    rw [antisymmetrisedChain_apply, map_sum]
    simp only [Units.smul_def, map_zsmul, b_tensor]
    simp_rw [← Finset.sum_zsmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    exact zsmul_comm _ _ _
  rw [heq, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [Fin.val_castSucc, Fin.castSucc_zero, Fin.val_zero, pow_zero, one_smul, Fin.val_last]
  simp only [innerFace_sum_eq_zero, zsmul_zero, Finset.sum_const_zero, add_zero]
  rw [lastFace_sum_eq]
  rw [← mul_zsmul, pow_succ', mul_assoc, ← mul_pow]
  simp


open CategoryTheory CategoryTheory.Limits

private def antisymmetrisedToTerm (n : ℕ) (a₀ : A) :
    A [⋀^Fin n]→ₗ[R] (chainComplex R A).X n :=
  (chainComplexXIso R A n).inv.hom.compAlternatingMap (antisymmetrisedChain R A n a₀)

private theorem d_antisymmetrisedToTerm (n m : ℕ) (a₀ : A) (a : Fin n → A) :
    (chainComplex R A).d n m (antisymmetrisedToTerm R A n a₀ a) = 0 := by
  by_cases h : m + 1 = n
  · subst n
    have hd := ConcreteCategory.congr_hom (chainComplex_d R A m)
      (antisymmetrisedToTerm R A (m + 1) a₀ a)
    simp only [ConcreteCategory.comp_apply] at hd
    apply (chainComplexXIso R A m).toLinearEquiv.injective
    -- Read the differential in the chosen chain coordinates.
    change (chainComplexXIso R A m).hom ((chainComplex R A).d (m + 1) m
      (antisymmetrisedToTerm R A (m + 1) a₀ a)) = (chainComplexXIso R A m).hom 0
    rw [hd, map_zero]
    rw [antisymmetrisedToTerm, LinearMap.compAlternatingMap_apply]
    simp [b_antisymmetrisedChain]
  · rw [(chainComplex R A).shape _ _ h]
    simp

/-- The antisymmetrised tensor in the cycle module of the native normalized Hochschild complex. -/
def antisymmetrisedCycle (n : ℕ) (a₀ : A) : A [⋀^Fin n]→ₗ[R] (chainComplex R A).cycles n :=
  ((chainComplex R A).sc n).moduleCatCyclesIso.inv.hom.compAlternatingMap
    ((antisymmetrisedToTerm R A n a₀).codRestrict
      ((chainComplex R A).sc n).g.hom.ker fun a ↦ LinearMap.mem_ker.mpr
        (d_antisymmetrisedToTerm R A n ((ComplexShape.down ℕ).next n) a₀ a))

/-- The underlying tensor of an antisymmetrised cycle is the signed permutation sum. -/
theorem iCycles_antisymmetrisedCycle (n : ℕ) (a₀ : A) (a : Fin n → A) :
    (chainComplexXIso R A n).hom ((chainComplex R A).iCycles n
        (antisymmetrisedCycle R A n a₀ a)) =
      antisymmetrisedChain R A n a₀ a := by
  rw [antisymmetrisedCycle, LinearMap.compAlternatingMap_apply]
  rw [HomologicalComplex.iCycles, ShortComplex.moduleCatCyclesIso_inv_iCycles_apply]
  simp [antisymmetrisedToTerm]

/-- The homology class of the antisymmetrised tensor, alternating in the noninitial entries. -/
def antisymmetrisedClass (n : ℕ) (a₀ : A) : A [⋀^Fin n]→ₗ[R] (chainComplex R A).homology n :=
  ((chainComplex R A).homologyπ n).hom.compAlternatingMap (antisymmetrisedCycle R A n a₀)

/-- The antisymmetrised homology class is represented by the antisymmetrised cycle. -/
theorem antisymmetrisedClass_apply (n : ℕ) (a₀ : A) (a : Fin n → A) :
    antisymmetrisedClass R A n a₀ a =
      (chainComplex R A).homologyπ n (antisymmetrisedCycle R A n a₀ a) := by
  rw [antisymmetrisedClass, LinearMap.compAlternatingMap_apply]

/-- In degree zero there are no entries to permute. -/
@[simp]
theorem antisymmetrisedChain_zero (a₀ : A) (a : Fin 0 → A) :
    antisymmetrisedChain R A 0 a₀ a = tensor R A 0 (Fin.cons a₀ a) := by
  rw [antisymmetrisedChain_apply, Fintype.sum_unique]
  simp

/-- In degree one the antisymmetrised chain is the original normalized tensor. -/
@[simp]
theorem antisymmetrisedChain_one (a₀ : A) (a : Fin 1 → A) :
    antisymmetrisedChain R A 1 a₀ a = tensor R A 1 (Fin.cons a₀ a) := by
  rw [antisymmetrisedChain_apply, Fintype.sum_unique]
  simp


private theorem b_tensor_pair (a₀ x y : A) :
    b R A 1 (tensor R A 2 (Fin.cons a₀ (Fin.cons x (fun _ : Fin 1 ↦ y)))) =
      tensor R A 1 (Fin.cons (a₀ * x) (fun _ ↦ y)) -
      tensor R A 1 (Fin.cons a₀ (fun _ ↦ x * y)) +
      tensor R A 1 (Fin.cons (a₀ * y) (fun _ ↦ x)) := by
  let a : Fin 3 → A := Fin.cons a₀ (Fin.cons x (fun _ : Fin 1 ↦ y))
  -- Name the common tuple to evaluate its three faces with the public face formulas.
  change b R A 1 (tensor R A 2 a) = _
  have h₀ : hochschildFace 0 a = Fin.cons (a₀ * x) (fun _ ↦ y) := by
    dsimp only [a]
    rw [← Fin.castSucc_zero, hochschildFace_castSucc, Fin.castSucc_zero,
      Fin.contractNth_zero_cons]
    rfl
  have h₁ : hochschildFace 1 a = Fin.cons a₀ (fun _ ↦ x * y) := by
    have hi : (1 : Fin 3) = (0 : Fin 1).succ.castSucc := rfl
    dsimp only [a]
    rw [hi, hochschildFace_succ_castSucc_cons, hochschildFace_castSucc, Fin.castSucc_zero,
      Fin.contractNth_zero_cons]
    congr 1
    funext i
    fin_cases i
    rfl
  have h₂ : hochschildFace 2 a = Fin.cons (a₀ * y) (fun _ ↦ x) := by
    have hi : (2 : Fin 3) = Fin.last 2 := rfl
    dsimp only [a]
    rw [hi, hochschildFace_last]
    congr 1
    · change y * a₀ = a₀ * y
      exact mul_comm _ _
    · funext i
      fin_cases i
      rfl
  rw [b_tensor, Fin.sum_univ_three, h₀, h₁, h₂]
  norm_num [sub_eq_add_neg]

/-- The degree-one homology classes satisfy the Leibniz relation, with multiplication
by the corresponding factor on the initial coefficient. -/
theorem antisymmetrisedClass_one_mul (a₀ x y : A) :
    antisymmetrisedClass R A 1 a₀ (fun _ ↦ x * y) =
      antisymmetrisedClass R A 1 (a₀ * x) (fun _ ↦ y) +
        antisymmetrisedClass R A 1 (a₀ * y) (fun _ ↦ x) := by
  simp only [antisymmetrisedClass_apply, ← map_add]
  apply ((chainComplex R A).moduleCat_homologyπ_eq_iff (ChainComplex.prev ℕ 1) _ _).mpr
  let u := tensor R A 2 (Fin.cons a₀ (Fin.cons x (fun _ : Fin 1 ↦ y)))
  refine ⟨-(chainComplexXIso R A 2).inv u, ?_⟩
  have hd := ConcreteCategory.congr_hom (chainComplex_d R A 1) ((chainComplexXIso R A 2).inv u)
  simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply] at hd
  apply (chainComplexXIso R A 1).toLinearEquiv.injective
  -- Identify each degree-one cycle with its underlying normalized tensor.
  change (chainComplexXIso R A 1).hom _ = (chainComplexXIso R A 1).hom _
  simp only [map_neg, map_sub, map_add]
  rw [iCycles_antisymmetrisedCycle R A 1 a₀ (fun _ ↦ x * y),
    iCycles_antisymmetrisedCycle R A 1 (a₀ * x) (fun _ ↦ y),
    iCycles_antisymmetrisedCycle R A 1 (a₀ * y) (fun _ ↦ x)]
  simp only [antisymmetrisedChain_one]
  rw [hd, ModuleCat.ofHom_apply]
  dsimp only [u]
  rw [b_tensor_pair]
  abel

end TauCeti.normalizedHochschildChains
