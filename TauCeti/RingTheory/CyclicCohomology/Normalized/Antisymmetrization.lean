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
# Antisymmetrized normalized Hochschild cycles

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

section Chain

variable (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] [One A]

/-- The normalized antisymmetrized chain, alternating in the entries after the coefficient. -/
def antisymmetrizedChain (n : ℕ) (a₀ : A) :
    A [⋀^Fin n]→ₗ[R] normalizedHochschildChains R A n :=
  ((tensor R A n).curryLeft a₀).alternatization

/-- The antisymmetrized chain is the signed sum over all orders of its noninitial entries. -/
theorem antisymmetrizedChain_apply (n : ℕ) (a₀ : A) (a : Fin n → A) :
    antisymmetrizedChain R A n a₀ a =
      ∑ σ : Perm (Fin n), σ.sign • tensor R A n (Fin.cons a₀ (a ∘ σ)) := by
  simp only [antisymmetrizedChain, MultilinearMap.alternatization_apply,
    MultilinearMap.domDomCongr_apply, MultilinearMap.curryLeft_apply]
  simp only [Function.comp_def]

/-- In degree zero there are no entries to permute. -/
@[simp]
theorem antisymmetrizedChain_zero (a₀ : A) (a : Fin 0 → A) :
    antisymmetrizedChain R A 0 a₀ a = tensor R A 0 (Fin.cons a₀ a) := by
  rw [antisymmetrizedChain_apply, Fintype.sum_unique]
  simp

/-- In degree one the antisymmetrized chain is the original normalized tensor. -/
@[simp]
theorem antisymmetrizedChain_one (a₀ : A) (a : Fin 1 → A) :
    antisymmetrizedChain R A 1 a₀ a = tensor R A 1 (Fin.cons a₀ a) := by
  rw [antisymmetrizedChain_apply, Fintype.sum_unique]
  simp

end Chain

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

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
      (Fin.contractNth_castSucc_comp_swap (· * ·) mul_comm j (a ∘ σ))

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

/-- The antisymmetrized tensor has zero normalized Hochschild boundary. -/
@[simp]
theorem b_antisymmetrizedChain (n : ℕ) (a₀ : A) (a : Fin (n + 1) → A) :
    b R A n (antisymmetrizedChain R A (n + 1) a₀ a) = 0 := by
  have heq :
      b R A n (antisymmetrizedChain R A (n + 1) a₀ a) =
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • ∑ σ : Perm (Fin (n + 1)), σ.sign •
          tensor R A n (hochschildFace i (Fin.cons a₀ (a ∘ σ))) := by
    rw [antisymmetrizedChain_apply, map_sum]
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

private def antisymmetrizedToTerm (n : ℕ) (a₀ : A) :
    A [⋀^Fin n]→ₗ[R] (chainComplex R A).X n :=
  (chainComplexXIso R A n).inv.hom.compAlternatingMap (antisymmetrizedChain R A n a₀)

private theorem d_antisymmetrizedToTerm (n m : ℕ) (a₀ : A) (a : Fin n → A) :
    (chainComplex R A).d n m (antisymmetrizedToTerm R A n a₀ a) = 0 := by
  by_cases h : m + 1 = n
  · subst n
    have hd := ConcreteCategory.congr_hom (chainComplex_d R A m)
      (antisymmetrizedToTerm R A (m + 1) a₀ a)
    simp only [ConcreteCategory.comp_apply] at hd
    apply (chainComplexXIso R A m).toLinearEquiv.injective
    -- Read the differential in the chosen chain coordinates.
    change (chainComplexXIso R A m).hom ((chainComplex R A).d (m + 1) m
      (antisymmetrizedToTerm R A (m + 1) a₀ a)) = (chainComplexXIso R A m).hom 0
    rw [hd, map_zero]
    rw [antisymmetrizedToTerm, LinearMap.compAlternatingMap_apply]
    simp
  · rw [(chainComplex R A).shape _ _ h]
    simp

/-- The antisymmetrized tensor in the cycle module of the native normalized Hochschild complex. -/
def antisymmetrizedCycle (n : ℕ) (a₀ : A) : A [⋀^Fin n]→ₗ[R] (chainComplex R A).cycles n :=
  ((chainComplex R A).sc n).moduleCatCyclesIso.inv.hom.compAlternatingMap
    ((antisymmetrizedToTerm R A n a₀).codRestrict
      ((chainComplex R A).sc n).g.hom.ker fun a ↦ LinearMap.mem_ker.mpr
        (d_antisymmetrizedToTerm R A n ((ComplexShape.down ℕ).next n) a₀ a))

/-- The underlying tensor of an antisymmetrized cycle is the signed permutation sum.
Apply this before simplifying the categorical morphism coercions. -/
@[simp↓]
theorem iCycles_antisymmetrizedCycle (n : ℕ) (a₀ : A) (a : Fin n → A) :
    (chainComplexXIso R A n).hom ((chainComplex R A).iCycles n
        (antisymmetrizedCycle R A n a₀ a)) =
      antisymmetrizedChain R A n a₀ a := by
  rw [antisymmetrizedCycle, LinearMap.compAlternatingMap_apply]
  rw [HomologicalComplex.iCycles, ShortComplex.moduleCatCyclesIso_inv_iCycles_apply]
  simp [antisymmetrizedToTerm]

/-- The homology class of the antisymmetrized tensor, alternating in the noninitial entries. -/
def antisymmetrizedClass (n : ℕ) (a₀ : A) : A [⋀^Fin n]→ₗ[R] (chainComplex R A).homology n :=
  ((chainComplex R A).homologyπ n).hom.compAlternatingMap (antisymmetrizedCycle R A n a₀)

/-- The antisymmetrized homology class is represented by the antisymmetrized cycle. -/
theorem antisymmetrizedClass_apply (n : ℕ) (a₀ : A) (a : Fin n → A) :
    antisymmetrizedClass R A n a₀ a =
      (chainComplex R A).homologyπ n (antisymmetrizedCycle R A n a₀ a) := by
  rw [antisymmetrizedClass, LinearMap.compAlternatingMap_apply]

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
    · simp only [Fin.cons_last, Fin.cons_zero, mul_comm]
    · funext i
      fin_cases i
      rfl
  rw [b_tensor, Fin.sum_univ_three, h₀, h₁, h₂]
  norm_num [sub_eq_add_neg]

/-- The degree-one homology classes satisfy the Leibniz relation, with multiplication
by the corresponding factor on the initial coefficient. -/
theorem antisymmetrizedClass_one_mul (a₀ x y : A) :
    antisymmetrizedClass R A 1 a₀ (fun _ ↦ x * y) =
      antisymmetrizedClass R A 1 (a₀ * x) (fun _ ↦ y) +
        antisymmetrizedClass R A 1 (a₀ * y) (fun _ ↦ x) := by
  simp only [antisymmetrizedClass_apply, ← map_add]
  apply ((chainComplex R A).moduleCat_homologyπ_eq_iff (ChainComplex.prev ℕ 1) _ _).mpr
  let u := tensor R A 2 (Fin.cons a₀ (Fin.cons x (fun _ : Fin 1 ↦ y)))
  refine ⟨-(chainComplexXIso R A 2).inv u, ?_⟩
  have hd := ConcreteCategory.congr_hom (chainComplex_d R A 1) ((chainComplexXIso R A 2).inv u)
  simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply] at hd
  apply (chainComplexXIso R A 1).toLinearEquiv.injective
  -- Identify each degree-one cycle with its underlying normalized tensor.
  change (chainComplexXIso R A 1).hom _ = (chainComplexXIso R A 1).hom _
  simp only [map_neg, map_sub, map_add]
  rw [iCycles_antisymmetrizedCycle R A 1 a₀ (fun _ ↦ x * y),
    iCycles_antisymmetrizedCycle R A 1 (a₀ * x) (fun _ ↦ y),
    iCycles_antisymmetrizedCycle R A 1 (a₀ * y) (fun _ ↦ x)]
  simp only [antisymmetrizedChain_one]
  rw [hd, ModuleCat.ofHom_apply]
  dsimp only [u]
  rw [b_tensor_pair]
  abel

end TauCeti.normalizedHochschildChains
