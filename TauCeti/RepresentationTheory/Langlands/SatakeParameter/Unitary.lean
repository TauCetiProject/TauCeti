/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.InvariantForm.Hermitian
public import TauCeti.RepresentationTheory.Langlands.SatakeParameter.Basic
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Inversion
import TauCeti.RepresentationTheory.HeckeOperator.Adjoint
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing

/-!
# The Satake parameters of a unitary representation

Let `ρ` be a complex representation of `GL_n(K)`, `K` the fraction field of a discrete valuation
ring `R` with finite residue field, with an invariant sesquilinear form `B` such that `B (v, v) ≠ 0`
for `v ≠ 0`; for instance, a unitary representation with its inner product. If `ρ` has the Satake
parameter `t`, then the multiset of eigenvalues of `t` is stable under `α ↦ (conj α)⁻¹`. In other
words, `t` is conjugate to the inverse of its conjugate transpose.

The reason is that the Hecke operators `[K₀ η_j K₀]` and `[K₀ η_j⁻¹ K₀]` are adjoint for `B` on the
vectors fixed by `K₀ = GL_n(R)`, while `[K₀ η_j⁻¹ K₀] = ρ(η_n)⁻¹ [K₀ η_{n - j} K₀]`. On eigenvalues
this is the identity `conj (e_j) = conj (e_n) e_{n - j}` between the elementary symmetric functions
of the eigenvalues of `t`.

## Main results

* `Representation.HasSatakeParameter.isRoot_charpoly_inv_conj`: the symmetry of the eigenvalues.

## References

* P. Cartier, *Representations of `p`-adic groups: a survey*, in *Automorphic Forms,
  Representations and L-functions*, Proc. Sympos. Pure Math. 33 (1979), Part 1, 111–155.
-/

public section

open ComplexConjugate HeckeRing.GLn IsLocalRing Matrix TauCeti

namespace Representation

/-- If `conj (e_j(z)) = conj (e_n(z)) e_{n - j}(z)` for every `j`, the multiset of the `zᵢ` is
stable under `α ↦ (conj α)⁻¹`: this is the statement for the zeros of `∏ᵢ (X - zᵢ)`. -/
private theorem prod_inv_conj_sub_eq_zero {n : ℕ} {z : Fin n → ℂ}
    (h : ∀ j ≤ n, conj ((Finset.univ.val.map z).esymm j) =
      conj ((Finset.univ.val.map z).esymm n) * (Finset.univ.val.map z).esymm (n - j))
    {α : ℂ} (hα0 : α ≠ 0) (hα : ∏ i, (α - z i) = 0) : ∏ i, ((conj α)⁻¹ - z i) = 0 := by
  have hP (x : ℂ) : ∏ i, (x - z i) = ∑ j ∈ Finset.range (n + 1),
      (-1) ^ j * ((Finset.univ.val.map z).esymm j * x ^ (n - j)) := by
    have hx := congrArg (Polynomial.eval x) (Finset.univ.val.map z).prod_X_sub_X_eq_sum_esymm
    rw [Multiset.map_map, Finset.prod_map_val, Multiset.card_map, Finset.card_val,
      Finset.card_univ, Fintype.card_fin] at hx
    simpa only [Polynomial.eval_prod, Polynomial.eval_finsetSum, Function.comp_apply,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C] using hx
  have hw : conj α ≠ 0 := (map_ne_zero _).2 hα0
  have key : ∏ i, ((conj α)⁻¹ - z i) =
      (-(conj α)⁻¹) ^ n * (Finset.univ.val.map z).esymm n * conj (∏ i, (α - z i)) := by
    rw [hP, hP, map_sum, Finset.mul_sum, ← Finset.sum_flip]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have he := congrArg conj (h (n - j) (n.sub_le j))
    rw [map_mul, Complex.conj_conj, Complex.conj_conj, Nat.sub_sub_self hj] at he
    have hsign : (-1 : ℂ) ^ (n - j) = (-1) ^ n * (-1) ^ j := by
      rw [← pow_add, ← Nat.sub_add_cancel hj, Nat.add_sub_cancel, add_assoc, pow_add _ (n - j),
        Even.neg_one_pow ⟨j, rfl⟩, mul_one]
    have hpow : (conj α)⁻¹ ^ j = (conj α)⁻¹ ^ n * conj α ^ (n - j) := by
      rw [← pow_sub_mul_pow _ hj, mul_right_comm, ← mul_pow, inv_mul_cancel₀ hw, one_pow, one_mul]
    rw [Nat.sub_sub_self hj, hsign, hpow, he, neg_pow (conj α)⁻¹]
    simp only [map_mul, map_pow, map_neg, map_one]
    ring
  rw [key, hα, map_zero, mul_zero]

variable {R K V : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Finite (ResidueField R)] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup V] [Module ℂ V] {n : ℕ} {ρ : Representation ℂ (GL (Fin n) K) V}
  {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} {t : GL (Fin n) ℂ}

/-- The Hecke eigenvalues for a representation with an invariant sesquilinear form `B` satisfy
`conj (e_j(z)) = conj (e_n(z)) e_{n - j}(z)`. -/
private theorem conj_esymm_eq (hB : ρ.IsInvariantSesqForm B) (hB0 : ∀ v, B v v = 0 → v = 0)
    {z : Fin n → ℂˣ} (h : ρ.HasSatakeParameter R (GeneralLinearGroup.diagonal z)) {j : ℕ}
    (hj : j ≤ n) :
    conj ((Finset.univ.val.map fun i ↦ (z i : ℂ)).esymm j) =
      conj ((Finset.univ.val.map fun i ↦ (z i : ℂ)).esymm n) *
        (Finset.univ.val.map fun i ↦ (z i : ℂ)).esymm (n - j) := by
  obtain ⟨ϖ, π, hϖ, hπ⟩ := IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit R K
  obtain ⟨v, hv, hv0⟩ := h.exists_mem_weightSpace_ne_zero
  have hT {i : ℕ} (hi : i ≤ n) := h.doubleCosetOperator_minusculeDiag_apply hϖ hπ hi hv
  have hq : (√(Nat.card (ResidueField R)) : ℂ) ≠ 0 :=
    Complex.ofReal_sqrt_ne_zero (Nat.cast_pos.2 Nat.card_pos)
  have hn : ρ (minusculeDiag π n n) v =
      (Finset.univ.val.map fun i ↦ (z i : ℂ)).esymm n • v := by
    rw [minusculeDiag_of_le π le_rfl, ← doubleCosetOperator_minusculeDiag_apply_of_le ρ π le_rfl hv,
      hT le_rfl, Nat.sub_self, mul_zero, pow_zero, one_mul]
  have hadj := ρ.sesqForm_doubleCosetOperator_left_eq_right_inv hB
    (relIndex_conjAct_inv_minusculeDiag (R := R) π n j) hv hv
  -- move `ρ (η_n)⁻¹` to the first variable
  rw [doubleCosetOperator_inv_minusculeDiag_apply ρ π j hv, ← hB.apply (minusculeDiag π n n) v,
    self_inv_apply, hn, hT hj, hT (n.sub_le j)] at hadj
  simp only [map_smulₛₗ, LinearMap.smul_apply, map_mul, map_pow, Complex.conj_ofReal, smul_eq_mul,
    RingHom.id_apply] at hadj
  rw [Nat.sub_sub_self hj, mul_comm (n - j) j] at hadj
  refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (j * (n - j)) hq) fun h ↦ hv0 (hB0 v h)) ?_
  linear_combination hadj

/-- **The eigenvalues of the Satake parameter of a unitary representation** are stable under
`α ↦ (conj α)⁻¹`. The form `B` may be any invariant sesquilinear form with `B (v, v) ≠ 0` for
`v ≠ 0`. -/
theorem HasSatakeParameter.isRoot_charpoly_inv_conj (h : ρ.HasSatakeParameter R t)
    (hB : ρ.IsInvariantSesqForm B) (hB0 : ∀ v, B v v = 0 → v = 0) {α : ℂ}
    (hα : t.val.charpoly.IsRoot α) : t.val.charpoly.IsRoot (conj α)⁻¹ := by
  obtain ⟨z, hz, ht⟩ := h.exists_diagonal
  simp only [ht, Polynomial.IsRoot, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] at hα ⊢
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 hα
  refine prod_inv_conj_sub_eq_zero (fun j hj ↦ conj_esymm_eq hB hB0 hz hj) ?_ hα
  rw [sub_eq_zero.1 hi]
  exact (z i).ne_zero

end Representation
