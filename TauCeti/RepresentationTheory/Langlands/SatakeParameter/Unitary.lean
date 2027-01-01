/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.InvariantForm.Hermitian
public import TauCeti.RepresentationTheory.Langlands.SatakeParameter.Basic
import TauCeti.Analysis.Complex.Polynomial.ConjugateReflection
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Inversion
import TauCeti.RepresentationTheory.HeckeOperator.Adjoint
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing

/-!
# The Satake parameters of a unitary representation

Let `ρ` be a complex representation of `GL_n(K)`, `K` the fraction field of a discrete valuation
ring `R` with finite residue field, with an invariant sesquilinear form `B` such that `B (v, v) ≠ 0`
for `v ≠ 0`; for instance, a unitary representation with its inner product. If `ρ` has the Satake
parameter `t`, then the multiset of eigenvalues of `t` is stable under `α ↦ (conj α)⁻¹`.

The reason is that the Hecke operators `[K₀ η_j K₀]` and `[K₀ η_j⁻¹ K₀]` are adjoint for `B` on the
vectors fixed by `K₀ = GL_n(R)`, while `[K₀ η_j⁻¹ K₀] = ρ(η_n)⁻¹ [K₀ η_{n - j} K₀]`. On eigenvalues
this is the identity `conj (e_j) = conj (e_n) e_{n - j}` between the elementary symmetric functions
of the eigenvalues of `t`, which says that the characteristic polynomial of `t` is a multiple of its
conjugate reflection.

## Main results

* `Representation.HasSatakeParameter.roots_charpoly_map_inv_conj`: the symmetry of the multiset of
  eigenvalues, and `Representation.HasSatakeParameter.isRoot_charpoly_inv_conj` for a single one.

## References

* P. Cartier, *Representations of `p`-adic groups: a survey*, in *Automorphic Forms,
  Representations and L-functions*, Proc. Sympos. Pure Math. 33 (1979), Part 1, 111–155.
-/

public section

open ComplexConjugate HeckeRing.GLn IsLocalRing Matrix TauCeti

namespace Representation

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
    (minusculeDiag_def π n j ▸ relIndex_conjAct_inv_integralGL_eq (R := R) _) hv hv
  -- move `ρ (η_n)⁻¹` to the first variable
  rw [doubleCosetOperator_inv_minusculeDiag_apply ρ π j hv, ← hB.apply (minusculeDiag π n n) v,
    self_inv_apply, hn, hT hj, hT (n.sub_le j)] at hadj
  simp only [map_smulₛₗ, LinearMap.smul_apply, map_mul, map_pow, Complex.conj_ofReal, smul_eq_mul,
    RingHom.id_apply] at hadj
  rw [Nat.sub_sub_self hj, mul_comm (n - j) j] at hadj
  refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (j * (n - j)) hq) fun h ↦ hv0 (hB0 v h)) ?_
  linear_combination hadj

/-- **The multiset of eigenvalues of the Satake parameter of a unitary representation** is stable
under `α ↦ (conj α)⁻¹`. The form `B` may be any invariant sesquilinear form with `B (v, v) ≠ 0` for
`v ≠ 0`. -/
theorem HasSatakeParameter.roots_charpoly_map_inv_conj (h : ρ.HasSatakeParameter R t)
    (hB : ρ.IsInvariantSesqForm B) (hB0 : ∀ v, B v v = 0 → v = 0) :
    t.val.charpoly.roots.map (fun α ↦ (conj α)⁻¹) = t.val.charpoly.roots := by
  obtain ⟨z, hz, ht⟩ := h.exists_diagonal
  set s : Multiset ℂ := Finset.univ.val.map fun i ↦ (z i : ℂ)
  have hs : s.card = n := by simp [s]
  have hP : t.val.charpoly = (s.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
    simp only [ht, s, Finset.prod_eq_multiset_prod, Multiset.map_map, Function.comp_def]
  have hdeg : t.val.charpoly.natDegree = n := by simp
  refine Polynomial.roots_map_inv_conj_of_reflect_map_conj_eq_C_mul (N := n)
    (c := (-1) ^ n * conj (s.esymm n)) hdeg.le ?_
  ext k
  rw [Polynomial.coeff_reflect, Polynomial.coeff_map, Polynomial.coeff_C_mul]
  rcases lt_or_ge n k with hk | hk
  · rw [Polynomial.revAt_eq_self_of_lt hk,
      Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hk), map_zero, mul_zero]
  have hsign : (-1 : ℂ) ^ n * (-1) ^ (n - k) = (-1) ^ k := by
    rw [← pow_add, show n + (n - k) = k + 2 * (n - k) by omega, pow_add, pow_mul]
    simp
  rw [Polynomial.revAt_le hk, hP, Multiset.prod_X_sub_C_coeff _ (by omega),
    Multiset.prod_X_sub_C_coeff _ (by omega), hs, Nat.sub_sub_self hk, map_mul,
    conj_esymm_eq hB hB0 hz hk]
  simp only [map_pow, map_neg, map_one]
  linear_combination -(conj (s.esymm n) * s.esymm (n - k)) * hsign

/-- The eigenvalues of the Satake parameter of a unitary representation come in pairs `α`,
`(conj α)⁻¹`. -/
theorem HasSatakeParameter.isRoot_charpoly_inv_conj (h : ρ.HasSatakeParameter R t)
    (hB : ρ.IsInvariantSesqForm B) (hB0 : ∀ v, B v v = 0 → v = 0) {α : ℂ}
    (hα : t.val.charpoly.IsRoot α) : t.val.charpoly.IsRoot (conj α)⁻¹ := by
  have h0 := t.val.charpoly_monic.ne_zero
  rw [← Polynomial.mem_roots h0, ← h.roots_charpoly_map_inv_conj hB hB0]
  exact Multiset.mem_map_of_mem _ ((Polynomial.mem_roots h0).2 hα)

end Representation
