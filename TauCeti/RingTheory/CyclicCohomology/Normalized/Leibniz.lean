/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CyclicCohomology.Normalized.Antisymmetrization
public import TauCeti.RingTheory.CyclicCohomology.Normalized.TailInsertion
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.GroupTheory.Perm.Basic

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
* `TauCeti.normalizedHochschildChains.antisymmetrizedClass_one_mul`: the degree-one case.

## References

* V. Ginzburg, *Lectures on noncommutative geometry*, arXiv:math/0506603, §9.2.
-/

public section

open Equiv Function

noncomputable section

namespace TauCeti.normalizedHochschildChains

section Chain

variable (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] [One A]

/-- The antisymmetrized chain with first noninitial entry `x` is the signed tail insertion of `x`
into the antisymmetrized chain of the remaining entries. -/
theorem antisymmetrizedChain_cons (n : ℕ) (a₀ x : A) (a : Fin n → A) :
    antisymmetrizedChain R A (n + 1) a₀ (Fin.cons x a) =
      signedTailInsertion R A n x (antisymmetrizedChain R A n a₀ a) := by
  rw [antisymmetrizedChain_apply, antisymmetrizedChain_apply, map_sum,
    sum_sign_smul_cons_comp_eq_sum_insertNth (fun u ↦ tensor R A (n + 1) (Fin.cons a₀ u)) x a]
  simp only [Units.smul_def, map_zsmul, signedTailInsertion_tensor, Fin.insertNth_succ_cons]
  simp_rw [← Finset.sum_zsmul, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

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

/-- **The Leibniz rule in the last slot**:
`ε(a₀; a, x y) = ε(a₀ x; a, y) + ε(a₀ y; a, x)` in Hochschild homology. -/
theorem antisymmetrizedClass_snoc_mul (n : ℕ) (a₀ x y : A) (a : Fin n → A) :
    antisymmetrizedClass R A (n + 1) a₀ (Fin.snoc a (x * y)) =
      antisymmetrizedClass R A (n + 1) (a₀ * x) (Fin.snoc a y) +
        antisymmetrizedClass R A (n + 1) (a₀ * y) (Fin.snoc a x) := by
  obtain ⟨h, hh⟩ := exists_antisymmetrizedChain_snoc_mul_sub_eq_b R A n a₀ x y a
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

/-- The degree-one homology classes satisfy the Leibniz relation, with multiplication
by the corresponding factor on the initial coefficient. -/
theorem antisymmetrizedClass_one_mul (a₀ x y : A) :
    antisymmetrizedClass R A 1 a₀ (fun _ ↦ x * y) =
      antisymmetrizedClass R A 1 (a₀ * x) (fun _ ↦ y) +
        antisymmetrizedClass R A 1 (a₀ * y) (fun _ ↦ x) := by
  have hsnoc (w : A) : (Fin.snoc Fin.elim0 w : Fin 1 → A) = fun _ ↦ w :=
    funext fun i ↦ by fin_cases i; rfl
  simpa only [hsnoc] using antisymmetrizedClass_snoc_mul R A 0 a₀ x y Fin.elim0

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
    have hcomp : update a i w ∘ swap i (Fin.last n) =
        Fin.snoc (Fin.init (a ∘ swap i (Fin.last n))) w := by
      rw [update_comp_equiv, symm_swap, swap_apply_left]
      conv_lhs => rw [← Fin.snoc_init_self (a ∘ swap i (Fin.last n))]
      rw [Fin.update_snoc_last]
    rw [← hcomp, AlternatingMap.map_perm, smul_smul, Int.units_mul_self, one_smul]
  rw [hperm, hperm, hperm, antisymmetrizedClass_snoc_mul, smul_add]

end TauCeti.normalizedHochschildChains
