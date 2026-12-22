/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.HochschildCohomology.CupProduct.Basic
public import TauCeti.RingTheory.HochschildCohomology.Determinant
import Mathlib.GroupTheory.Perm.Sign

/-!
# Cup products of derivations and determinant cocycles

Let `A` be a commutative `k`-algebra and `D₁, …, Dₙ` derivations of `A`. Their cup product
`D₁ ∪ ⋯ ∪ Dₙ` is the Hochschild cocycle `(a₁, …, aₙ) ↦ D₁(a₁) ⋯ Dₙ(aₙ)`. The determinant cocycle
`(a₁, …, aₙ) ↦ det (Dⱼ aᵢ)` of `TauCeti.detCochain` is the signed sum over the permutations `σ` of
the cup products `D_{σ(1)} ∪ ⋯ ∪ D_{σ(n)}`.

Two derivations anticommute up to a coboundary: `D₁ ∪ D₂ + D₂ ∪ D₁` is the coboundary of
`-D₁ ∘ D₂`. Permuting the factors of `D₁ ∪ ⋯ ∪ Dₙ` therefore multiplies its class by the sign of
the permutation, and the determinant cocycle is cohomologous to `n! · (D₁ ∪ ⋯ ∪ Dₙ)`.

## Main definitions

* `TauCeti.cupDerivations`: the cup product `D₁ ∪ ⋯ ∪ Dₙ` of derivations.

## Main results

* `TauCeti.cupDerivations_append`: concatenating families of derivations multiplies their cup
  products.
* `TauCeti.detCochain_eq_sum_cupDerivations`: the determinant cochain is the signed sum of cup
  products.
* `TauCeti.cupDerivations_comp_perm_sub_mem`: permuting the factors multiplies the class by the
  sign.
* `TauCeti.detCochain_sub_factorial_smul_cupDerivations_mem`: the determinant cocycle represents
  `n!` times the class of the cup product.

## References

* B. Antieau and G. Vezzosi, *A remark on the Hochschild–Kostant–Rosenberg theorem in
  characteristic p*, arXiv:1710.06039, Ann. Sc. Norm. Super. Pisa Cl. Sci. (2020), proof of
  Lemma 3.5 (the factor `n!`).
* V. Ginzburg, *Lectures on noncommutative geometry*, arXiv:math/0506603, §§6.6 and 9.2.
* G. Hochschild, B. Kostant and A. Rosenberg, *Differential forms on regular affine algebras*,
  Trans. Amer. Math. Soc. 102 (1962), §5.
-/

public section

namespace TauCeti

section Cochain

variable {k A : Type*} [CommSemiring k] [CommRing A] [Algebra k A] {n : ℕ}

/-- The iterated cup product `D₁ ∪ ⋯ ∪ Dₙ` of derivations of a commutative algebra: the Hochschild
cochain `(a₁, …, aₙ) ↦ D₁(a₁) ⋯ Dₙ(aₙ)`. -/
noncomputable def cupDerivations (derivs : Fin n → Derivation k A A) : (Fin n → A) →ₘₗ[k] A :=
  (MultilinearMap.mkPiAlgebra k (Fin n) A).compLinearMap fun i ↦ (derivs i).toLinearMap

@[simp]
lemma cupDerivations_apply (derivs : Fin n → Derivation k A A) (a : Fin n → A) :
    cupDerivations derivs a = ∏ i, derivs i (a i) := by
  simp [cupDerivations]

/-- The cup product of derivations obeys the Leibniz rule in each argument. -/
lemma cupDerivations_update_mul (derivs : Fin n → Derivation k A A) (a : Fin n → A) (i : Fin n)
    (x y : A) :
    cupDerivations derivs (Function.update a i (x * y)) =
      x * cupDerivations derivs (Function.update a i y) +
        y * cupDerivations derivs (Function.update a i x) := by
  have h (z : A) : cupDerivations derivs (Function.update a i z) =
      derivs i z * ∏ j ∈ Finset.univ.erase i, derivs j (a j) := by
    rw [cupDerivations_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      Function.update_self]
    exact congrArg _ (Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  rw [h, h, h, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

/-- The cup product of derivations is a normalized cochain. -/
lemma cupDerivations_mem_normalized (derivs : Fin n → Derivation k A A) :
    cupDerivations derivs ∈ hochschildBimoduleNormalizedCochains k A A n := by
  rw [mem_hochschildBimoduleNormalizedCochains]
  intro a i hi
  rw [cupDerivations_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- The cup product of derivations is a Hochschild cocycle. -/
lemma cupDerivations_mem_cocycles (derivs : Fin n → Derivation k A A) :
    cupDerivations derivs ∈ hochschildBimoduleCocycles k A A n :=
  mem_hochschildBimoduleCocycles_iff.mpr <|
    hochschildBimoduleCoboundary_eq_zero_of_update_mul _ (cupDerivations_update_mul derivs)

/-- **The determinant cochain is the signed sum of cup products**
`∑_σ sgn(σ) D_{σ(1)} ∪ ⋯ ∪ D_{σ(n)}`. -/
theorem detCochain_eq_sum_cupDerivations (derivs : Fin n → Derivation k A A) :
    detCochain derivs =
      ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • cupDerivations (derivs ∘ σ) := by
  ext a
  rw [detCochain_apply, ← Matrix.det_transpose, Matrix.det_apply, sum_apply]
  simp [Units.smul_def]

/-- Two derivations anticommute up to a coboundary: the coboundary of the composite `D₁ ∘ D₂` is
`-(D₁ ∪ D₂ + D₂ ∪ D₁)`. -/
lemma hochschildBimoduleCoboundary_derivation_comp (D₁ D₂ : Derivation k A A) :
    hochschildBimoduleCoboundary k A A 1 (MultilinearMap.ofSubsingleton (RingHom.id k) A A 0
        (D₁.toLinearMap ∘ₗ D₂.toLinearMap)) =
      -(cupDerivations ![D₁, D₂] + cupDerivations ![D₂, D₁]) := by
  ext a
  rw [hochschildBimoduleCoboundary_ofSubsingleton]
  simp only [LinearMap.comp_apply, Derivation.coeFn_coe,
    Derivation.leibniz, map_add, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    neg_apply, add_apply, cupDerivations_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

end Cochain

section Class

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] {n : ℕ}

/-- Concatenating two families of derivations multiplies their iterated cup products, so
`TauCeti.cupDerivations` is the iterated cup product of cochains. -/
theorem cupDerivations_append {p q : ℕ} (derivs : Fin p → Derivation k A A)
    (derivs' : Fin q → Derivation k A A) :
    cupDerivations (Fin.append derivs derivs') =
      hochschildCupProduct k A p q (p + q) rfl (cupDerivations derivs)
        (cupDerivations derivs') := by
  ext a
  simp [hochschildCupProduct_apply, Fin.prod_univ_add]

/-- Interchanging two neighbouring derivations changes the sign of the class of their cup
product, with the other factors written out before and after them. -/
private lemma cupDerivations_append_append_add_mem {p q : ℕ} (l : Fin p → Derivation k A A)
    (D₁ D₂ : Derivation k A A) (r : Fin q → Derivation k A A) :
    cupDerivations (Fin.append (Fin.append l ![D₁, D₂]) r) +
        cupDerivations (Fin.append (Fin.append l ![D₂, D₁]) r) ∈
      hochschildBimoduleCoboundaries k A A (p + 2 + q) := by
  simp only [cupDerivations_append, ← LinearMap.add_apply, ← map_add]
  refine hochschildCupProduct_mem_hochschildBimoduleCoboundaries_of_left _
    (hochschildCupProduct_mem_hochschildBimoduleCoboundaries_of_right _
      (cupDerivations_mem_cocycles l) ?_) (cupDerivations_mem_cocycles r)
  rw [← neg_mem_iff, ← hochschildBimoduleCoboundary_derivation_comp]
  exact mem_hochschildBimoduleCoboundaries_succ_iff.2 ⟨_, rfl⟩

/-- A family indexed by `Fin (p + 2 + q)` is the concatenation of its first `p` entries, its
entries at `p` and `p + 1`, and its last `q` entries. -/
private lemma eq_append_append {X : Type*} {p q : ℕ} (f : Fin (p + 2 + q) → X) :
    f = Fin.append (Fin.append (fun t ↦ f (Fin.castAdd q (Fin.castAdd 2 t)))
      ![f (Fin.castAdd q (Fin.natAdd p 0)), f (Fin.castAdd q (Fin.natAdd p 1))])
      fun t ↦ f (Fin.natAdd (p + 2) t) := by
  ext1 t
  induction t using Fin.addCases with
  | left t =>
    induction t using Fin.addCases with
    | left t => simp
    | right t => fin_cases t <;> simp
  | right t => simp

/-- Interchanging two neighbouring derivations changes the sign of the class of their cup
product. -/
private lemma cupDerivations_comp_swap_add_mem {p q : ℕ} (hn : n = p + 2 + q)
    (derivs : Fin n → Derivation k A A) {i j : Fin n} (hi : (i : ℕ) = p) (hj : (j : ℕ) = p + 1) :
    cupDerivations (derivs ∘ Equiv.swap i j) + cupDerivations derivs ∈
      hochschildBimoduleCoboundaries k A A n := by
  subst hn
  have hfix (t : Fin (p + 2 + q)) (ht : (t : ℕ) < p ∨ p + 2 ≤ t) :
      derivs (Equiv.swap i j t) = derivs t :=
    congrArg derivs <| Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by omega))
      (Fin.ne_of_val_ne (by omega))
  have hi' : Fin.castAdd q (Fin.natAdd p 0) = i := Fin.ext (by simp [hi])
  have hj' : Fin.castAdd q (Fin.natAdd p 1) = j := Fin.ext (by simp [hj])
  convert cupDerivations_append_append_add_mem
    (fun t ↦ derivs (Fin.castAdd q (Fin.castAdd 2 t))) (derivs j) (derivs i)
    (fun t ↦ derivs (Fin.natAdd (p + 2) t)) using 3
  · rw [eq_append_append (derivs ∘ Equiv.swap i j), hi', hj']
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    congr 2 <;> funext t <;> exact hfix _ (by simp)
  · rw [← hi', ← hj']
    exact eq_append_append derivs

/-- **Permuting derivations multiplies the class of their cup product by the sign**:
`D_{σ(1)} ∪ ⋯ ∪ D_{σ(n)} - sgn(σ) (D₁ ∪ ⋯ ∪ Dₙ)` is a Hochschild coboundary. -/
theorem cupDerivations_comp_perm_sub_mem (derivs : Fin n → Derivation k A A)
    (σ : Equiv.Perm (Fin n)) :
    cupDerivations (derivs ∘ σ) - Equiv.Perm.sign σ • cupDerivations derivs ∈
      hochschildBimoduleCoboundaries k A A n := by
  cases n with
  | zero => simp [Subsingleton.elim σ 1]
  | succ n =>
    induction (Equiv.Perm.mclosure_swap_castSucc_succ n).ge (Submonoid.mem_top σ) using
      Submonoid.closure_induction_right with
    | one => simp
    | mul_right τ _ s hs ih =>
      obtain ⟨i, rfl⟩ := hs
      have h := sub_mem (cupDerivations_comp_swap_add_mem (p := i) (q := n - 1 - i) (by omega)
        (derivs ∘ τ) i.val_castSucc i.val_succ) ih
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (Fin.castSucc_lt_succ (i := i)).ne,
        mul_neg_one, Units.neg_smul, sub_neg_eq_add, Equiv.Perm.coe_mul, ← Function.comp_assoc]
      convert h using 1
      abel

/-- **The determinant cocycle represents `n!` times the cup product**:
`⟨D₁, …, Dₙ⟩ - n! · (D₁ ∪ ⋯ ∪ Dₙ)` is a Hochschild coboundary. -/
theorem detCochain_sub_factorial_smul_cupDerivations_mem (derivs : Fin n → Derivation k A A) :
    detCochain derivs - n.factorial • cupDerivations derivs ∈
      hochschildBimoduleCoboundaries k A A n := by
  have h : detCochain derivs - n.factorial • cupDerivations derivs =
      ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ •
        (cupDerivations (derivs ∘ σ) - Equiv.Perm.sign σ • cupDerivations derivs) := by
    simp [smul_sub, smul_smul, detCochain_eq_sum_cupDerivations, Fintype.card_perm]
  rw [h]
  refine sum_mem fun σ _ ↦ ?_
  rw [Units.smul_def]
  exact zsmul_mem (cupDerivations_comp_perm_sub_mem derivs σ) _

end Class

end TauCeti
