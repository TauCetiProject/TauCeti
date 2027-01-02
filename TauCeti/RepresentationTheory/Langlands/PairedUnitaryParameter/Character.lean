/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import TauCeti.RepresentationTheory.Langlands.PairedUnitaryParameter.Basic
import TauCeti.Data.Fin.Rev

/-!
# The character of a paired unitary parameter

The maximal split torus of the quasi-split unitary group of rank `N` has the cocharacter lattice
`{x ∈ ℤ ^ N | xᵢ + x_{N+1-i} = 0}`. The permutations that commute with the reversal
`i ↦ N + 1 - i` act on it; they form the relative Weyl group. The Satake transform describes the
spherical Hecke algebra of the group by the invariants of this action in the group algebra of the
lattice. This file studies only these invariants, and not the Hecke algebra.

A paired parameter `α` defines the character `x ↦ ∏ αᵢ ^ xᵢ` of the lattice, with one factor for
every pair `{i, N + 1 - i}`, and by linearity a character of the group algebra. We show that its
values at invariant elements do not change if the pairs are permuted or if `α` is inverted.

The character is defined by the same formula on all of `ℤ ^ N`, and the group algebra of the lattice
is described inside the group algebra of `ℤ ^ N` by a condition on the support.

## Main definitions

* `TauCeti.pairedUnitaryCharacter α`: the character of `ℤ ^ N` that `α` defines.
* `TauCeti.pairedUnitaryEval α`: the character of the group algebra of `ℤ ^ N` that `α` defines.

## Main results

* `TauCeti.pairedUnitaryCharacter_unitaryBaseChange`: if `αᵢ = dᵢ / d_{N+1-i}`, then the character
  of the lattice is `x ↦ ∏ i, dᵢ ^ xᵢ`, with one factor for every index.
* `TauCeti.pairedUnitaryEval_comp`, `TauCeti.pairedUnitaryEval_inv`: permutations of the pairs and
  inversion do not change the values at invariant elements.

## References

* Y. Liu, Y. Tian, L. Xiao, W. Zhang, X. Zhu, *On the Beilinson–Bloch–Kato conjecture for
  Rankin–Selberg motives*, Invent. Math. 228 (2022), 107–375, §3.1, Construction 3.1.8.
-/

public section

namespace TauCeti

variable {N : ℕ} {L : Type*}

section CommMonoid

variable [CommMonoid L] {α : Fin N → Lˣ} {x : Fin N → ℤ}

/-- The character `x ↦ ∏ i < i.rev, αᵢ ^ xᵢ` of `ℤ ^ N` that a tuple `α` defines. The product
contains one factor for every pair `{i, i.rev}`. If `α` is a paired parameter and
`xᵢ + x_{rev i} = 0`, then the two indices of a pair give the same factor. -/
def pairedUnitaryCharacter (α : Fin N → Lˣ) : Multiplicative (Fin N → ℤ) →* Lˣ where
  toFun x := ∏ i with i < i.rev, α i ^ x.toAdd i
  map_one' := by simp
  map_mul' x y := by simp [zpow_add, Finset.prod_mul_distrib]

/-- The values of the character of a tuple. -/
theorem pairedUnitaryCharacter_ofAdd (α : Fin N → Lˣ) (x : Fin N → ℤ) :
    pairedUnitaryCharacter α (.ofAdd x) = ∏ i with i < i.rev, α i ^ x i :=
  (rfl)

/-- On the image of `d` under base change the character of the cocharacter lattice is
`x ↦ ∏ i, dᵢ ^ xᵢ`. -/
theorem pairedUnitaryCharacter_unitaryBaseChange (d : Fin N → Lˣ)
    (hx : ∀ i, x i + x i.rev = 0) :
    pairedUnitaryCharacter (unitaryBaseChange N L d) (.ofAdd x) = ∏ i, d i ^ x i := by
  have hneg : ∏ i with i.rev < i, d i ^ x i = ∏ i with i < i.rev, (d i.rev ^ x i)⁻¹ :=
    Finset.prod_bij' (fun i _ ↦ i.rev) (fun i _ ↦ i.rev) (by simp) (by simp) (by simp) (by simp)
      (by simp [fun i ↦ eq_neg_of_add_eq_zero_right (hx i)])
  have hnot : ∏ i with ¬ i < i.rev, d i ^ x i = ∏ i with i.rev < i, d i ^ x i := by
    refine (Finset.prod_subset (fun i ↦ by simpa using le_of_lt) fun i hi hi' ↦ ?_).symm
    have h := hx i
    rw [Finset.mem_filter_univ, not_lt] at hi hi'
    rw [le_antisymm hi hi'] at h
    rw [show x i = 0 by omega, zpow_zero]
  rw [pairedUnitaryCharacter_ofAdd, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun i : Fin N ↦ i < i.rev), hnot, hneg, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [unitaryBaseChange_apply, div_zpow, div_eq_mul_inv]

/-- The character of a paired parameter is equivariant for the permutations that commute with the
reversal. -/
theorem pairedUnitaryCharacter_comp (hα : α ∈ pairedUnitaryParameters N L)
    {σ : Equiv.Perm (Fin N)} (hσ : Commute σ Fin.revPerm) (hx : ∀ i, x i + x i.rev = 0) :
    pairedUnitaryCharacter (α ∘ σ) (.ofAdd (x ∘ σ)) = pairedUnitaryCharacter α (.ofAdd x) := by
  rw [← range_unitaryBaseChange] at hα
  obtain ⟨d, rfl⟩ := hα
  have hσ' := Fin.commute_revPerm_iff.1 hσ
  have h : unitaryBaseChange N L d ∘ σ = unitaryBaseChange N L (d ∘ σ) :=
    funext fun i ↦ by simp [hσ']
  rw [h, pairedUnitaryCharacter_unitaryBaseChange _ hx,
    pairedUnitaryCharacter_unitaryBaseChange _ fun i ↦ by simp [hσ', hx]]
  exact Equiv.prod_comp σ fun i ↦ d i ^ x i

/-- The character of `α⁻¹` at the reverse of `x` is the character of `α` at `x`. The tuple `α` need
not be a paired parameter. -/
theorem pairedUnitaryCharacter_inv (α : Fin N → Lˣ) (hx : ∀ i, x i + x i.rev = 0) :
    pairedUnitaryCharacter α⁻¹ (.ofAdd (x ∘ Fin.rev)) = pairedUnitaryCharacter α (.ofAdd x) := by
  simp [pairedUnitaryCharacter_ofAdd, fun i ↦ eq_neg_of_add_eq_zero_right (hx i)]

end CommMonoid

section CommSemiring

variable [CommSemiring L] {α : Fin N → Lˣ} {f : AddMonoidAlgebra L (Fin N → ℤ)}

/-- The evaluation of an element of the group algebra of `ℤ ^ N` at a tuple of units `α`, by the
character `TauCeti.pairedUnitaryCharacter α`. -/
noncomputable def pairedUnitaryEval (α : Fin N → Lˣ) :
    AddMonoidAlgebra L (Fin N → ℤ) →ₐ[L] L :=
  AddMonoidAlgebra.lift L L _ ((Units.coeHom L).comp (pairedUnitaryCharacter α))

/-- The evaluation as a sum over the support. -/
theorem pairedUnitaryEval_apply (α : Fin N → Lˣ) (f : AddMonoidAlgebra L (Fin N → ℤ)) :
    pairedUnitaryEval α f =
      ∑ x ∈ f.coeff.support, f.coeff x * pairedUnitaryCharacter α (.ofAdd x) := by
  simp [pairedUnitaryEval, AddMonoidAlgebra.lift_apply, Finsupp.sum]

/-- The evaluation of a monomial. -/
@[simp]
theorem pairedUnitaryEval_single (α : Fin N → Lˣ) (x : Fin N → ℤ) (a : L) :
    pairedUnitaryEval α (.single x a) = a * pairedUnitaryCharacter α (.ofAdd x) := by
  simp [pairedUnitaryEval]

/-- If a permutation `σ` of the coordinates fixes `f` and carries the character of `α` to the
character of `β` on the support of `f`, then `f` has the same value at `α` and at `β`. -/
private theorem pairedUnitaryEval_eq_of_forall {β : Fin N → Lˣ} (σ : Equiv.Perm (Fin N))
    (hf : ∀ x, f.coeff (x ∘ σ) = f.coeff x)
    (h : ∀ x ∈ f.coeff.support,
      pairedUnitaryCharacter β (.ofAdd (x ∘ σ)) = pairedUnitaryCharacter α (.ofAdd x)) :
    pairedUnitaryEval β f = pairedUnitaryEval α f := by
  rw [pairedUnitaryEval_apply, pairedUnitaryEval_apply]
  refine (Finset.sum_bijective (· ∘ σ) (σ.arrowCongr (.refl ℤ)).symm.bijective (fun x ↦ ?_)
    fun x hx ↦ ?_).symm
  · rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, hf]
  · rw [hf, h x hx]

/-- **Permutations of the pairs do not change the character of the invariants.** Let `f` be an
element of the group algebra of the lattice `{x | xᵢ + x_{rev i} = 0}`, and let `σ` be a permutation
that commutes with the reversal and fixes `f`. Then `f` has the same value at a paired parameter `α`
and at `α ∘ σ`. -/
theorem pairedUnitaryEval_comp (hα : α ∈ pairedUnitaryParameters N L)
    {σ : Equiv.Perm (Fin N)} (hσ : Commute σ Fin.revPerm)
    (hsupp : ∀ x ∈ f.coeff.support, ∀ i, x i + x i.rev = 0)
    (hf : ∀ x, f.coeff (x ∘ σ) = f.coeff x) :
    pairedUnitaryEval (α ∘ σ) f = pairedUnitaryEval α f :=
  pairedUnitaryEval_eq_of_forall σ hf fun x hx ↦ pairedUnitaryCharacter_comp hα hσ (hsupp x hx)

/-- **Inversion does not change the character of the invariants.** Let `f` be an element of the
group algebra of the lattice `{x | xᵢ + x_{rev i} = 0}` that is fixed by the reversal. Then `f` has
the same value at a tuple of units `α` and at `α⁻¹`. In particular this holds for a paired
parameter. -/
theorem pairedUnitaryEval_inv (α : Fin N → Lˣ)
    (hsupp : ∀ x ∈ f.coeff.support, ∀ i, x i + x i.rev = 0)
    (hf : ∀ x, f.coeff (x ∘ Fin.rev) = f.coeff x) :
    pairedUnitaryEval α⁻¹ f = pairedUnitaryEval α f :=
  pairedUnitaryEval_eq_of_forall Fin.revPerm hf fun x hx ↦
    pairedUnitaryCharacter_inv α (hsupp x hx)

end CommSemiring

end TauCeti
