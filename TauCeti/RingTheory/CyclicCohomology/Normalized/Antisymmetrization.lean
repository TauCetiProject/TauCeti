/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Alternating.Basic
public import TauCeti.RingTheory.CyclicCohomology.Normalized.Chains
public import TauCeti.RingTheory.CyclicCohomology.Normalized.CoefficientAction
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Logic.Equiv.Fin.Rotate
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.GroupTheory.Perm.Fin

/-!
# Antisymmetrized normalized Hochschild cycles

Antisymmetrization supplies the differential-forms-to-homology direction of the
Hochschild–Kostant–Rosenberg comparison. For a commutative algebra the signed
permutation tensors give cycles and homology classes alternating in the entries
after the initial coefficient. In every degree the classes are linear in the initial
coefficient for the zeroth-factor action (`zerothFactorHomologyAction_antisymmetrizedClass`).

For any `A` with a unit, Connes' boundary `B` sends the antisymmetrization of
`a₀ ⊗ a₁ ⊗ ⋯ ⊗ aₙ` to that of `1 ⊗ a₀ ⊗ ⋯ ⊗ aₙ` (`B_antisymmetrizedChain`); this is the chain-level
input to the comparison of `B` with the de Rham differential under the HKR map.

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

/-- In degree two the antisymmetrized chain is the difference of the two orders of its
noninitial entries. -/
@[simp]
theorem antisymmetrizedChain_two (a₀ : A) (a : Fin 2 → A) :
    antisymmetrizedChain R A 2 a₀ a =
      tensor R A 2 ![a₀, a 0, a 1] - tensor R A 2 ![a₀, a 1, a 0] := by
  have huniv : (Finset.univ : Finset (Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  obtain ⟨b, c, rfl⟩ : ∃ b c, a = ![b, c] :=
    ⟨a 0, a 1, by simp [funext_iff, Fin.forall_fin_two]⟩
  rw [antisymmetrizedChain_apply, huniv, Finset.sum_pair (by decide)]
  simp [sub_eq_add_neg]

/-- An antisymmetrized chain with a unit among its noninitial entries vanishes. -/
theorem antisymmetrizedChain_eq_zero_of_eq_one {n : ℕ} (a₀ : A) (a : Fin n → A) (i : Fin n)
    (hi : a i = 1) : antisymmetrizedChain R A n a₀ a = 0 := by
  rw [antisymmetrizedChain_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rw [tensor_eq_zero R A _ (σ.symm i).succ (Fin.succ_ne_zero _) (by simp [hi])]
  exact smul_zero (Perm.sign σ)

/-- **Connes' boundary of an antisymmetrized chain**: `B` sends the antisymmetrization of
`a₀ ⊗ a₁ ⊗ ⋯ ⊗ aₙ` to the antisymmetrization of `1 ⊗ a₀ ⊗ a₁ ⊗ ⋯ ⊗ aₙ`. -/
@[simp]
theorem B_antisymmetrizedChain (n : ℕ) (a₀ : A) (a : Fin n → A) :
    B R A n (antisymmetrizedChain R A n a₀ a) =
      antisymmetrizedChain R A (n + 1) 1 (Fin.cons a₀ a) := by
  -- The cyclic rotations of the words `a₀ a_σ(1) ⋯ a_σ(n)` run once through all orderings of
  -- `a₀, …, aₙ` (`Equiv.Perm.finRotatePowEquiv`), and the sign `(-1)^(nk)` of the `k`-th rotation
  -- is the sign of the `k`-th power of the cyclic permutation of `n + 1` letters.
  rw [antisymmetrizedChain_apply, antisymmetrizedChain_apply, map_sum,
    ← (Perm.finRotatePowEquiv n).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, map_zsmul, B_tensor, ← Fin.sum_univ_eq_sum_range, ← Finset.sum_zsmul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Perm.sign_finRotatePowEquiv, Perm.finRotatePowEquiv_apply, Perm.coe_mul, ← comp_assoc,
    ← Fin.cons_comp_perm]
  simp [mul_smul, Units.smul_def]

end Chain

section Ring

variable (R A : Type*) [CommRing R] [Ring A] [Algebra R A]

/-- Multiplying the zeroth factor of an antisymmetrized chain multiplies its coefficient. -/
@[simp]
theorem zerothFactorMul_antisymmetrizedChain (n : ℕ) (x a₀ : A) (a : Fin n → A) :
    zerothFactorMul R A n x (antisymmetrizedChain R A n a₀ a) =
      antisymmetrizedChain R A n (x * a₀) a := by
  rw [antisymmetrizedChain_apply, antisymmetrizedChain_apply, map_sum]
  simp only [Units.smul_def, map_zsmul, zerothFactorMul_tensor, Fin.cons_zero, Fin.tail_cons]

end Ring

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
      (Fin.contractNth_castSucc_comp_swap (· * ·) j (a ∘ σ) (mul_comm _ _))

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

/-- A cycle whose underlying chain is the antisymmetrized chain represents the antisymmetrized
class. -/
theorem antisymmetrizedClass_eq_homologyπ_of_chain {n : ℕ} {a₀ : A} {a : Fin n → A}
    {z : (chainComplex R A).cycles n}
    (h : (chainComplexXIso R A n).hom ((chainComplex R A).iCycles n z) =
      antisymmetrizedChain R A n a₀ a) :
    antisymmetrizedClass R A n a₀ a = (chainComplex R A).homologyπ n z := by
  rw [antisymmetrizedClass_apply]
  congr 1
  exact cycles_ext R A (by rw [iCycles_antisymmetrizedCycle, h])

/-- An antisymmetrized class with a unit among its noninitial entries vanishes. -/
theorem antisymmetrizedClass_eq_zero_of_eq_one {n : ℕ} (a₀ : A) (a : Fin n → A) (i : Fin n)
    (hi : a i = 1) : antisymmetrizedClass R A n a₀ a = 0 := by
  refine (antisymmetrizedClass_eq_homologyπ_of_chain R A ?_).trans (map_zero _)
  rw [map_zero, map_zero, antisymmetrizedChain_eq_zero_of_eq_one R A a₀ a i hi]

/-- **Antisymmetrized classes are linear in the coefficient**: the zeroth-factor action of `x`
sends `ε(a₀; a)` to `ε(x a₀; a)`. -/
theorem zerothFactorHomologyAction_antisymmetrizedClass (n : ℕ) (x a₀ : A) (a : Fin n → A) :
    zerothFactorHomologyAction R A n x (antisymmetrizedClass R A n a₀ a) =
      antisymmetrizedClass R A n (x * a₀) a := by
  rw [antisymmetrizedClass_apply, zerothFactorHomologyAction_homologyπ]
  refine (antisymmetrizedClass_eq_homologyπ_of_chain R A ?_).symm
  rw [iCycles_zerothFactorChainMap, iCycles_antisymmetrizedCycle,
    zerothFactorMul_antisymmetrizedChain]

end TauCeti.normalizedHochschildChains
