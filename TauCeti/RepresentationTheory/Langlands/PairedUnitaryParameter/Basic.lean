/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.GroupTheory.Perm.Basic
import TauCeti.Data.Fin.Rev
import TauCeti.GroupTheory.Perm.Involution
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Paired parameters of unramified unitary groups

Let `E / F` be an unramified quadratic extension of nonarchimedean local fields. An unramified
representation of the quasi-split unitary group of rank `N` over `F` has Satake parameters that come
in pairs: they form a tuple of units `α = (α₁, …, α_N)` with `αᵢ α_{N+1-i} = 1`, and the middle
entry is `1` if `N` is odd. These are the eigenvalues of the parameter of its base change to
`GL_N(E)`. Only the tuples are studied here, over any ring of coefficients.

The polynomial `P = ∏ i, (X - C (α i))` of such a tuple is reciprocal: `P (t) = (-t) ^ N P (t⁻¹)`.
It does not change under inversion of the entries or under a permutation. Over a domain it
determines the tuple up to the permutations that commute with the reversal `i ↦ N + 1 - i`. These
permutations form the relative Weyl group of the unitary group.

Conversely, a reciprocal polynomial need not split into linear factors, and then it is not the
polynomial of a paired parameter. An example is `X ^ 2 - 3 X + 1` over `ℚ`; see
`TauCeti.Examples.RepresentationTheory.Langlands.PairedUnitaryParameter`.

## Main definitions

* `TauCeti.pairedUnitaryParameters N L`: the group of paired parameters of rank `N` over `L`.
* `TauCeti.unitaryBaseChange N L`: the homomorphism `d ↦ (i ↦ dᵢ / d_{N+1-i})`.

## Main results

* `TauCeti.range_unitaryBaseChange`: the paired parameters are the image of `unitaryBaseChange`.
* `TauCeti.reverse_prod_X_sub_C_of_mem_pairedUnitaryParameters`,
  `TauCeti.aeval_prod_X_sub_C_of_mem_pairedUnitaryParameters`: the polynomial is reciprocal.
* `TauCeti.prod_X_sub_C_inv_of_mem_pairedUnitaryParameters`: inversion does not change the
  polynomial.
* `TauCeti.prod_X_sub_C_eq_iff_exists_perm_of_mem_pairedUnitaryParameters`: over a domain the
  polynomial determines the parameter up to the permutations that commute with the reversal.

## References

* Y. Liu, Y. Tian, L. Xiao, W. Zhang, X. Zhu, *On the Beilinson–Bloch–Kato conjecture for
  Rankin–Selberg motives*, Invent. Math. 228 (2022), 107–375, §3.1, Definition 3.1.3 and
  Construction 3.1.8.
-/

public section

open Matrix Polynomial

namespace TauCeti

variable {N : ℕ} {L M : Type*}

section CommMonoid

variable [CommMonoid L] [CommMonoid M]

variable (N L) in
/-- The group of **paired unitary parameters** of rank `N` over `L`: the tuples of units
`α = (α₁, …, α_N)` with `αᵢ α_{N+1-i} = 1`, whose middle entry is `1` if `N` is odd. In terms of
`Fin N` the index `N + 1 - i` is `i.rev`, and the middle index is the one with `i.rev = i`. -/
def pairedUnitaryParameters : Subgroup (Fin N → Lˣ) where
  carrier := {α | (∀ i, α i * α i.rev = 1) ∧ ∀ i, i.rev = i → α i = 1}
  one_mem' := ⟨fun _ ↦ one_mul 1, fun _ _ ↦ rfl⟩
  mul_mem' ha hb := ⟨fun i ↦ by
    rw [Pi.mul_apply, Pi.mul_apply, mul_mul_mul_comm, ha.1, hb.1, one_mul],
    fun i hi ↦ by rw [Pi.mul_apply, ha.2 i hi, hb.2 i hi, one_mul]⟩
  inv_mem' ha := ⟨fun i ↦ by rw [Pi.inv_apply, Pi.inv_apply, ← mul_inv, ha.1, inv_one],
    fun i hi ↦ by rw [Pi.inv_apply, ha.2 i hi, inv_one]⟩

/-- A tuple is a paired parameter if and only if opposite entries are inverse to each other and an
entry at a fixed point of the reversal is `1`. -/
theorem mem_pairedUnitaryParameters_iff {α : Fin N → Lˣ} :
    α ∈ pairedUnitaryParameters N L ↔
      (∀ i, α i * α i.rev = 1) ∧ ∀ i, i.rev = i → α i = 1 :=
  Iff.rfl

/-- In even rank there is no middle entry, so the condition is that opposite entries are inverse to
each other. -/
theorem mem_pairedUnitaryParameters_iff_of_even (hN : Even N) {α : Fin N → Lˣ} :
    α ∈ pairedUnitaryParameters N L ↔ ∀ i, α i * α i.rev = 1 :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun i hi ↦ absurd hi.symm (Fin.ne_rev_of_even i hN)⟩⟩

/-- In odd rank `2 * m + 1` the middle entry has index `m`. -/
theorem mem_pairedUnitaryParameters_two_mul_add_one_iff {m : ℕ} {α : Fin (2 * m + 1) → Lˣ} :
    α ∈ pairedUnitaryParameters (2 * m + 1) L ↔
      (∀ i, α i * α i.rev = 1) ∧ α ⟨m, by omega⟩ = 1 := by
  refine and_congr_right fun _ ↦ ⟨fun h ↦ h _ Fin.rev_mid, fun h i hi ↦ ?_⟩
  rwa [(Fin.rev_eq_self_iff_eq_mid i).1 hi]

variable {α : Fin N → Lˣ}

/-- Opposite entries of a paired parameter are inverse to each other. -/
theorem apply_rev_of_mem_pairedUnitaryParameters (hα : α ∈ pairedUnitaryParameters N L)
    (i : Fin N) : α i.rev = (α i)⁻¹ :=
  eq_inv_of_mul_eq_one_right (hα.1 i)

/-- Reversing a paired parameter inverts it. -/
theorem comp_rev_of_mem_pairedUnitaryParameters (hα : α ∈ pairedUnitaryParameters N L) :
    α ∘ Fin.rev = α⁻¹ :=
  funext (apply_rev_of_mem_pairedUnitaryParameters hα)

/-- The product of the entries of a paired parameter is `1`. -/
theorem prod_eq_one_of_mem_pairedUnitaryParameters (hα : α ∈ pairedUnitaryParameters N L) :
    ∏ i, α i = 1 :=
  Finset.prod_involution (fun i _ ↦ i.rev) (fun i _ ↦ hα.1 i)
    (fun i _ h hi ↦ h (hα.2 i hi)) (fun _ _ ↦ Finset.mem_univ _) fun i _ ↦ i.rev_rev

/-- The permutations that commute with the reversal act on the paired parameters. They permute the
pairs `{i, i.rev}` and exchange the two entries of a pair. -/
theorem comp_mem_pairedUnitaryParameters (hα : α ∈ pairedUnitaryParameters N L)
    {σ : Equiv.Perm (Fin N)} (hσ : Commute σ Fin.revPerm) :
    α ∘ σ ∈ pairedUnitaryParameters N L := by
  have h := Fin.commute_revPerm_iff.1 hσ
  refine ⟨fun i ↦ ?_, fun i hi ↦ hα.2 _ (by rw [← h, hi])⟩
  rw [Function.comp_apply, Function.comp_apply, h, hα.1]

/-- A homomorphism of coefficients maps paired parameters to paired parameters. -/
theorem map_comp_mem_pairedUnitaryParameters (f : L →* M)
    (hα : α ∈ pairedUnitaryParameters N L) :
    Units.map f ∘ α ∈ pairedUnitaryParameters N M :=
  ⟨fun i ↦ by rw [Function.comp_apply, Function.comp_apply, ← map_mul, hα.1, map_one],
    fun i hi ↦ by rw [Function.comp_apply, hα.2 i hi, map_one]⟩

variable (N L) in
/-- The homomorphism `(d₁, …, d_N) ↦ (d₁ / d_N, d₂ / d_{N-1}, …, d_N / d₁)`. On diagonal matrices it
is `d ↦ d * θ d` for the pinned automorphism `θ` of `GL_N`
(`TauCeti.twistedNorm_typeAGraphAutomorphism_diagGL`), which describes unramified base change from
the unitary group of rank `N` to `GL_N`. -/
def unitaryBaseChange : (Fin N → Lˣ) →* (Fin N → Lˣ) where
  toFun d i := d i / d i.rev
  map_one' := funext fun _ ↦ div_one 1
  map_mul' d e := funext fun i ↦ mul_div_mul_comm (d i) (e i) (d i.rev) (e i.rev)

/-- The entries of `unitaryBaseChange N L d`. -/
@[simp]
theorem unitaryBaseChange_apply (d : Fin N → Lˣ) (i : Fin N) :
    unitaryBaseChange N L d i = d i / d i.rev :=
  (rfl)

/-- The paired parameters are the tuples with entries `dᵢ / d_{N+1-i}`. -/
theorem range_unitaryBaseChange :
    (unitaryBaseChange N L).range = pairedUnitaryParameters N L := by
  ext α
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨fun i ↦ by simp, fun i hi ↦ by simp [hi]⟩
  · refine fun hα ↦ ⟨fun i ↦ if i < i.rev then α i else 1, funext fun i ↦ ?_⟩
    rw [unitaryBaseChange_apply, Fin.rev_rev]
    rcases lt_trichotomy i i.rev with h | h | h
    · rw [ite_eq_left h, ite_eq_right h.not_gt, div_one]
    · rw [← h, div_self', hα.2 i h.symm]
    · rw [ite_eq_right h.not_gt, ite_eq_left h, one_div,
        apply_rev_of_mem_pairedUnitaryParameters hα, inv_inv]

end CommMonoid

section CommRing

variable [CommRing L] {α β : Fin N → Lˣ}

/-- Inverting the entries of a paired parameter does not change its polynomial. -/
theorem prod_X_sub_C_inv_of_mem_pairedUnitaryParameters
    (hα : α ∈ pairedUnitaryParameters N L) :
    ∏ i, (X - C (↑(α i)⁻¹ : L)) = ∏ i, (X - C (α i : L)) := by
  simp_rw [← apply_rev_of_mem_pairedUnitaryParameters hα]
  exact Equiv.prod_comp Fin.revPerm fun i ↦ X - C (α i : L)

/-- **The polynomial of a paired parameter is reciprocal.** The polynomial
`P = ∏ i, (X - C (α i))` satisfies `X ^ N * P (X⁻¹) = (-1) ^ N * P`. -/
theorem reverse_prod_X_sub_C_of_mem_pairedUnitaryParameters
    (hα : α ∈ pairedUnitaryParameters N L) :
    (∏ i, (X - C (α i : L))).reverse = (-1) ^ N * ∏ i, (X - C (α i : L)) := by
  have hinv : (diagonal fun i ↦ (α i : L))⁻¹ = diagonal fun i ↦ (↑(α i)⁻¹ : L) :=
    inv_eq_left_inv (by simp [diagonal_mul_diagonal])
  have h := reverse_charpoly_of_charpoly_inv_eq (A := diagonal fun i ↦ (α i : L))
    (by rw [det_diagonal, ← Units.coe_prod, prod_eq_one_of_mem_pairedUnitaryParameters hα,
      Units.val_one])
    (by rw [hinv, charpoly_diagonal, charpoly_diagonal,
      prod_X_sub_C_inv_of_mem_pairedUnitaryParameters hα])
  rwa [charpoly_diagonal, Fintype.card_fin] at h

/-- **The functional equation of the polynomial of a paired parameter.** The polynomial
`P = ∏ i, (X - C (α i))` satisfies `P (t) = (-t) ^ N * P (t⁻¹)` for every unit `t` of a commutative
algebra, for example for the variable `T` of the Laurent polynomials. -/
theorem aeval_prod_X_sub_C_of_mem_pairedUnitaryParameters {A : Type*} [CommRing A] [Algebra L A]
    (hα : α ∈ pairedUnitaryParameters N L) {t s : A} (hts : t * s = 1) :
    aeval t (∏ i, (X - C (α i : L))) = (-t) ^ N * aeval s (∏ i, (X - C (α i : L))) := by
  conv_lhs => rw [← prod_X_sub_C_inv_of_mem_pairedUnitaryParameters hα]
  have h (i : Fin N) : t - algebraMap L A ↑(α i)⁻¹ =
      -t * (s - algebraMap L A (α i)) * algebraMap L A ↑(α i)⁻¹ := by
    have hα' : algebraMap L A (α i) * algebraMap L A ↑(α i)⁻¹ = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    linear_combination (-t) * hα' + algebraMap L A ↑(α i)⁻¹ * hts
  have h1 : ∏ i, algebraMap L A ↑(α i)⁻¹ = 1 := by
    rw [← map_prod, ← Units.coe_prod, Finset.prod_inv_distrib,
      prod_eq_one_of_mem_pairedUnitaryParameters hα, inv_one, Units.val_one, map_one]
  simp only [map_prod, map_sub, aeval_X, aeval_C]
  rw [Finset.prod_congr rfl fun i _ ↦ h i, Finset.prod_mul_distrib, h1, mul_one,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **The polynomial determines a paired parameter up to permutations of the pairs.** Over a domain
two paired parameters have the same polynomial if and only if they differ by a permutation that
commutes with the reversal. -/
theorem prod_X_sub_C_eq_iff_exists_perm_of_mem_pairedUnitaryParameters [IsDomain L]
    (hα : α ∈ pairedUnitaryParameters N L) (hβ : β ∈ pairedUnitaryParameters N L) :
    ∏ i, (X - C (α i : L)) = ∏ i, (X - C (β i : L)) ↔
      ∃ σ : Equiv.Perm (Fin N), Commute σ Fin.revPerm ∧ α ∘ σ = β := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hm := congrArg roots h
    rw [roots_prod_X_sub_C_map, roots_prod_X_sub_C_map] at hm
    refine Equiv.Perm.exists_commute_comp_eq_of_map_univ_eq (s := fun a ↦ a⁻¹)
      (fun i ↦ by simp) (fun i ↦ ?_) (fun i ↦ ?_) (fun i hi ↦ ?_)
      (Multiset.map_injective Units.val_injective (by
        rw [Multiset.map_map, Multiset.map_map]
        exact hm))
    · simpa using apply_rev_of_mem_pairedUnitaryParameters hα i
    · simpa using apply_rev_of_mem_pairedUnitaryParameters hβ i
    · rw [Fin.revPerm_apply] at hi
      rw [hα.2 i hi, hβ.2 i hi]
  · rintro ⟨σ, -, rfl⟩
    exact (Equiv.prod_comp σ fun i ↦ X - C (α i : L)).symm

end CommRing

end TauCeti
