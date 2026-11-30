/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CyclicCohomology.Normalized.Antisymmetrization
public import TauCeti.RingTheory.CyclicCohomology.Normalized.TailInsertion
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# The Leibniz relation for antisymmetrized Hochschild classes

For a commutative algebra `A` over `R`, the antisymmetrized Hochschild classes
`ε(a₀; a₁, …, aₙ)`, the classes of `∑_σ sgn(σ) a₀ ⊗ a_σ(1) ⊗ ⋯ ⊗ a_σ(n)`, satisfy the Leibniz rule
in every noninitial slot:

`ε(a₀; …, x y, …) = ε(a₀ x; …, y, …) + ε(a₀ y; …, x, …)`.

This is the relation `a₀ d(xy) = a₀ x dy + a₀ y dx` of Kähler forms, needed for the
antisymmetrization map to descend to exterior powers of Kähler differentials.

The antisymmetrized chain with first noninitial entry `x` is the signed tail insertion of `x`
into the antisymmetrized chain of the remaining entries
(`antisymmetrizedChain_cons`). Signed tail insertion anticommutes with the Hochschild boundary
(`b_comp_signedTailInsertion`), so the degree-one relation, in which the defect is the boundary
of `a₀ ⊗ x ⊗ y`, propagates to the last slot in every degree, and alternation moves it to any
slot.

## Main results

* `TauCeti.normalizedHochschildChains.antisymmetrizedChain_cons`: antisymmetrization by insertion.
* `TauCeti.normalizedHochschildChains.exists_antisymmetrizedChain_snoc_mul_sub_eq_b`: the Leibniz
  defect in the last slot is a boundary.
* `TauCeti.normalizedHochschildChains.antisymmetrizedClass_snoc_mul`,
  `TauCeti.normalizedHochschildChains.antisymmetrizedClass_update_mul`: the Leibniz rule for the
  homology classes, in the last slot and in any slot.

## References

* V. Ginzburg, *Lectures on noncommutative geometry*, arXiv:math/0506603, §9.2.
-/

public section

open Equiv Function

noncomputable section

namespace TauCeti.normalizedHochschildChains

section Chain

variable (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] [One A]

/-- The permutation of `Fin (n + 1)` placing `0` at `p` and acting by `τ` on the other entries. -/
private def insertPerm {n : ℕ} (p : Fin (n + 1)) (τ : Perm (Fin n)) : Perm (Fin (n + 1)) :=
  Perm.decomposeFin.symm (0, τ) * p.cycleRange

private theorem insertPerm_apply_self {n : ℕ} (p : Fin (n + 1)) (τ : Perm (Fin n)) :
    insertPerm p τ p = 0 := by
  simp [insertPerm]

private theorem insertPerm_apply_succAbove {n : ℕ} (p : Fin (n + 1)) (τ : Perm (Fin n))
    (i : Fin n) : insertPerm p τ (p.succAbove i) = (τ i).succ := by
  simp [insertPerm]

private theorem sign_insertPerm {n : ℕ} (p : Fin (n + 1)) (τ : Perm (Fin n)) :
    Perm.sign (insertPerm p τ) = (-1) ^ (p : ℕ) * Perm.sign τ := by
  simp [insertPerm, mul_comm]

private theorem cons_comp_insertPerm {α : Type*} {n : ℕ} (x : α) (a : Fin n → α)
    (p : Fin (n + 1)) (τ : Perm (Fin n)) :
    Fin.cons x a ∘ insertPerm p τ = p.insertNth x (a ∘ τ) := by
  funext j
  refine Fin.succAboveCases p ?_ (fun i ↦ ?_) j
  · simp [insertPerm_apply_self]
  · simp [insertPerm_apply_succAbove]

private theorem insertPerm_bijective (n : ℕ) :
    Bijective fun q : Fin (n + 1) × Perm (Fin n) ↦ insertPerm q.1 q.2 := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun q q' h ↦ ?_, by simp [Fintype.card_perm, Nat.factorial_succ]⟩
  have hp : q.1 = q'.1 := by
    have h0 := congrArg (fun σ : Perm (Fin (n + 1)) ↦ σ q.1) h
    simp only [insertPerm_apply_self] at h0
    exact (insertPerm q'.1 q'.2).injective (h0.symm.trans (insertPerm_apply_self _ _).symm)
  have hτ : q.2 = q'.2 := by
    ext i
    have hi := congrArg (fun σ : Perm (Fin (n + 1)) ↦ σ (q.1.succAbove i)) h
    simp only [insertPerm_apply_succAbove, hp] at hi
    exact congrArg Fin.val (Fin.succ_injective _ hi)
  exact Prod.ext hp hτ

/-- The antisymmetrized chain with first noninitial entry `x` is the signed tail insertion of `x`
into the antisymmetrized chain of the remaining entries. -/
theorem antisymmetrizedChain_cons (n : ℕ) (a₀ x : A) (a : Fin n → A) :
    antisymmetrizedChain R A (n + 1) a₀ (Fin.cons x a) =
      signedTailInsertion R A n x (antisymmetrizedChain R A n a₀ a) := by
  rw [antisymmetrizedChain_apply, antisymmetrizedChain_apply, map_sum]
  simp only [Units.smul_def, map_zsmul, signedTailInsertion_tensor, Fin.insertNth_succ_cons]
  simp_rw [← Finset.sum_zsmul, smul_smul]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  refine (Fintype.sum_bijective _ (insertPerm_bijective n) _ _ fun q ↦ ?_).symm
  rw [cons_comp_insertPerm, sign_insertPerm, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one, mul_comm]

end Chain

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

/-- **The Leibniz defect is a boundary.** In the last noninitial slot,
`ε(a₀; a, x y) - ε(a₀ x; a, y) - ε(a₀ y; a, x)` is the Hochschild boundary of a chain. -/
theorem exists_antisymmetrizedChain_snoc_mul_sub_eq_b (n : ℕ) (a₀ x y : A) (a : Fin n → A) :
    ∃ h, antisymmetrizedChain R A (n + 1) a₀ (Fin.snoc a (x * y)) -
        antisymmetrizedChain R A (n + 1) (a₀ * x) (Fin.snoc a y) -
        antisymmetrizedChain R A (n + 1) (a₀ * y) (Fin.snoc a x) = b R A (n + 1) h := by
  induction n with
  | zero =>
    refine ⟨-tensor R A 2 (Fin.cons a₀ (Fin.cons x fun _ : Fin 1 ↦ y)), ?_⟩
    have hsnoc (w : A) : (Fin.snoc a w : Fin 1 → A) = fun _ ↦ w :=
      funext fun i ↦ by fin_cases i; rfl
    rw [map_neg, b_tensor_pair, hsnoc, hsnoc, hsnoc, antisymmetrizedChain_one,
      antisymmetrizedChain_one, antisymmetrizedChain_one, mul_comm y a₀]
    abel
  | succ n ih =>
    obtain ⟨z, a, rfl⟩ : ∃ z a', a = Fin.cons z a' := ⟨a 0, Fin.tail a, (Fin.cons_self_tail a).symm⟩
    obtain ⟨h, hh⟩ := ih a
    refine ⟨-signedTailInsertion R A (n + 2) z h, ?_⟩
    have hb := LinearMap.congr_fun (b_comp_signedTailInsertion R A (n + 1) z) h
    rw [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.comp_apply] at hb
    rw [map_neg, hb, neg_neg, ← hh, map_sub, map_sub]
    simp only [← Fin.cons_snoc_eq_snoc_cons, antisymmetrizedChain_cons]

open CategoryTheory

private theorem antisymmetrizedClass_eq_of_sub_eq_b (n : ℕ) (a₀ c₁ c₂ : A)
    (u v w : Fin (n + 1) → A) (h : normalizedHochschildChains R A (n + 2))
    (hh : antisymmetrizedChain R A (n + 1) a₀ u - antisymmetrizedChain R A (n + 1) c₁ v -
      antisymmetrizedChain R A (n + 1) c₂ w = b R A (n + 1) h) :
    antisymmetrizedClass R A (n + 1) a₀ u =
      antisymmetrizedClass R A (n + 1) c₁ v + antisymmetrizedClass R A (n + 1) c₂ w := by
  simp only [antisymmetrizedClass_apply, ← map_add]
  apply ((chainComplex R A).moduleCat_homologyπ_eq_iff (ChainComplex.prev ℕ (n + 1)) _ _).mpr
  refine ⟨(chainComplexXIso R A (n + 2)).inv h, ?_⟩
  have hd := ConcreteCategory.congr_hom (chainComplex_d R A (n + 1))
    ((chainComplexXIso R A (n + 2)).inv h)
  simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply] at hd
  apply (chainComplexXIso R A (n + 1)).toLinearEquiv.injective
  -- Identify each cycle with its underlying normalized chain.
  change (chainComplexXIso R A (n + 1)).hom _ = (chainComplexXIso R A (n + 1)).hom _
  simp only [map_sub, map_add]
  rw [iCycles_antisymmetrizedCycle, iCycles_antisymmetrizedCycle, iCycles_antisymmetrizedCycle,
    hd, ModuleCat.ofHom_apply, ← hh, sub_sub]

/-- **The Leibniz rule in the last slot**:
`ε(a₀; a, x y) = ε(a₀ x; a, y) + ε(a₀ y; a, x)` in Hochschild homology. -/
theorem antisymmetrizedClass_snoc_mul (n : ℕ) (a₀ x y : A) (a : Fin n → A) :
    antisymmetrizedClass R A (n + 1) a₀ (Fin.snoc a (x * y)) =
      antisymmetrizedClass R A (n + 1) (a₀ * x) (Fin.snoc a y) +
        antisymmetrizedClass R A (n + 1) (a₀ * y) (Fin.snoc a x) := by
  obtain ⟨h, hh⟩ := exists_antisymmetrizedChain_snoc_mul_sub_eq_b R A n a₀ x y a
  exact antisymmetrizedClass_eq_of_sub_eq_b R A n a₀ _ _ _ _ _ h hh

private theorem update_comp_swap_last {α : Type*} {n : ℕ} (a : Fin (n + 1) → α)
    (i : Fin (n + 1)) (w : α) :
    update a i w ∘ swap i (Fin.last n) = Fin.snoc (Fin.init (a ∘ swap i (Fin.last n))) w := by
  funext j
  cases j using Fin.lastCases with
  | last => simp
  | cast j =>
    rw [comp_apply, Fin.snoc_castSucc, Fin.init, comp_apply]
    by_cases hj : j.castSucc = i
    · subst hj
      rw [swap_apply_left, update_of_ne (Fin.castSucc_lt_last j).ne']
    · have hne : swap i (Fin.last n) j.castSucc ≠ i := fun h ↦ (Fin.castSucc_lt_last j).ne
        (by rw [swap_apply_eq_iff, swap_apply_left] at h; exact h)
      rw [update_of_ne hne]

/-- **The Leibniz rule in every slot**: with the `i`-th noninitial entry replaced,
`ε(a₀; …, x y, …) = ε(a₀ x; …, y, …) + ε(a₀ y; …, x, …)` in Hochschild homology. -/
theorem antisymmetrizedClass_update_mul (n : ℕ) (a₀ x y : A) (a : Fin (n + 1) → A)
    (i : Fin (n + 1)) :
    antisymmetrizedClass R A (n + 1) a₀ (update a i (x * y)) =
      antisymmetrizedClass R A (n + 1) (a₀ * x) (update a i y) +
        antisymmetrizedClass R A (n + 1) (a₀ * y) (update a i x) := by
  have hperm (c w : A) : antisymmetrizedClass R A (n + 1) c (update a i w) =
      Perm.sign (swap i (Fin.last n)) • antisymmetrizedClass R A (n + 1) c
        (Fin.snoc (Fin.init (a ∘ swap i (Fin.last n))) w) := by
    rw [← update_comp_swap_last, AlternatingMap.map_perm, smul_smul, Int.units_mul_self,
      one_smul]
  rw [hperm, hperm, hperm, antisymmetrizedClass_snoc_mul, smul_add]

end TauCeti.normalizedHochschildChains
