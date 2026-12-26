/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.Stable
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.BaseChange
import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.Eigenpolynomial

/-!
# The Macdonald symmetric functions `P_λ(q, t)`

Let `R` be a commutative domain and `q t : R`. For a partition `λ` of `n`, the Macdonald symmetric
function `P_λ(q, t)` is the symmetric function of degree `n`, in infinitely many variables, of the
form

`P_λ = m_λ + ∑_{μ ◁ λ} c_{λμ} m_μ`,

where `m_μ` is the monomial symmetric function and `μ ◁ λ` means that `λ` strictly dominates `μ`,
whose polynomial in `n` variables is an eigenvector of Macdonald's difference operator `D_n^1`.
It exists and is unique as soon as the eigenvalue `∑_{i < n} q^{λᵢ} t^{n-1-i}` of `D_n^1` at `λ`
(`TauCeti.Macdonald.eigenvalue`) differs by a unit from the eigenvalue at each `μ ◁ λ`. All results
below on `P_λ` assume this, except `P_(1ⁿ) = e_n`, where the condition is vacuous. Over a field in
which `q` and `t` are algebraically independent, such as `ℚ(q, t)`, it holds for every `λ`, by
`TauCeti.Macdonald.eigenvalue_one_injOn` and `TauCeti.Macdonald.isUnit_eigenvalue_one_sub_of_injOn`.

If `t` is a unit, then `P_λ` is an eigenvector of Macdonald's operator `E`, and its polynomial in
any number `N` of variables is a joint eigenvector of all the operators `D_N^r`: it is the
Macdonald polynomial in `N` variables, and it is zero exactly when `λ` has more than `N` parts. So
the Macdonald polynomials in different numbers of variables are the specializations of one
symmetric function.

## Main definitions

* `TauCeti.Macdonald.stableP q t λ`: the Macdonald symmetric function `P_λ(q, t)`.
* `TauCeti.Macdonald.stablePBasis`: the `P_λ(q, t)`, for the partitions `λ` of `n`, as a basis of
  the symmetric functions of degree `n`.

## Main results

* `TauCeti.Macdonald.stableMsymmBasis_repr_stableP_self`,
  `TauCeti.Macdonald.stableMsymmBasis_repr_stableP_eq_zero`,
  `TauCeti.Macdonald.difference_one_stableSymmetricProj_self_stableP`: the defining properties.
* `TauCeti.Macdonald.eq_stableP`: uniqueness.
* `TauCeti.Macdonald.stableDifference_stableP`: `P_λ` is an eigenvector of `E`.
* `TauCeti.Macdonald.difference_stableSymmetricProj_stableP`,
  `TauCeti.Macdonald.eq_stableSymmetricProj_stableP`,
  `TauCeti.Macdonald.stableSymmetricProj_stableP_eq_zero_iff`: in `N` variables `P_λ` is the
  Macdonald polynomial, a joint eigenvector of the `D_N^r`, and it is zero exactly when `λ` has
  more than `N` parts.
* `TauCeti.Macdonald.stableSymmetricMap_stableP`: compatibility with a change of coefficients.
* `TauCeti.Macdonald.stableP_ones`: `P_(1ⁿ) = e_n`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter VI,
  Section 4, (4.7) and its proof for the construction of `P_λ` as an eigenvector, and the
  discussion that follows it for its specialization to finitely many variables and for
  `P_(1ⁿ) = e_n`; (4.15) for the eigenvalues of the operators `D_N^r`.
-/

public section

open Finset MvPolynomial YoungDiagram

namespace TauCeti.Macdonald

variable {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} {q t : R} {lam : n.Partition}

/-- The properties that characterize `P_λ(q, t)`: `f` is `m_λ` plus dominance-lower terms, and its
polynomial in `n` variables is an eigenvector of `D_n^1`. -/
private def IsMacdonald (q t : R) (lam : n.Partition) (f : stableSymmetricSubmodule R n) : Prop :=
  (stableMsymmBasis R n).repr f lam = 1 ∧
    (∀ ν, ¬ lam.Dominates ν → (stableMsymmBasis R n).repr f ν = 0) ∧
    ∃ e : R, difference q t 1 (stableSymmetricProj R n n f : MvPolynomial (Fin n) R) =
      algebraMap R _ e * algebraMap _ _ (stableSymmetricProj R n n f : MvPolynomial (Fin n) R)

open Classical in
/-- **The Macdonald symmetric function `P_λ(q, t)`**: the symmetric function of degree `n` that is
`m_λ` plus a combination of the `m_μ` with `μ` strictly dominated by `λ`, and whose polynomial in
`n` variables is an eigenvector of Macdonald's difference operator `D_n^1`. It exists and is unique
when the eigenvalue of `D_n^1` at `λ` differs by a unit from those at the partitions strictly
dominated by `λ`: see `TauCeti.Macdonald.stableMsymmBasis_repr_stableP_self`,
`TauCeti.Macdonald.stableMsymmBasis_repr_stableP_eq_zero` and
`TauCeti.Macdonald.difference_one_stableSymmetricProj_self_stableP` for these properties, and
`TauCeti.Macdonald.eq_stableP` for the uniqueness. In general this chooses a symmetric function with
these properties whenever one exists, and is `0` when none exists. -/
noncomputable def stableP (q t : R) (lam : n.Partition) : stableSymmetricSubmodule R n :=
  if h : ∃ f, IsMacdonald q t lam f then h.choose else 0

omit [IsDomain R] in
/-- In `N` variables, a symmetric function that is `m_λ` plus dominance-lower terms has the form in
which the Macdonald polynomials are characterized. -/
private theorem exists_coe_stableSymmetricProj_eq (N : ℕ) {f : stableSymmetricSubmodule R n}
    (h1 : (stableMsymmBasis R n).repr f lam = 1)
    (h0 : ∀ ν, ¬ lam.Dominates ν → (stableMsymmBasis R n).repr f ν = 0) :
    ∃ c : n.Partition → R, c lam = 1 ∧ (∀ ν, c ν ≠ 0 → lam.Dominates ν) ∧
      (stableSymmetricProj R n N f : MvPolynomial (Fin N) R) = ∑ ν, c ν • msymm (Fin N) R ν :=
  ⟨_, h1, fun ν ↦ not_imp_comm.1 (h0 ν), coe_stableSymmetricProj_eq_sum_smul_msymm N f⟩

section Separated

variable (hsep : ∀ ν : n.Partition, lam.StrictlyDominates ν →
  IsUnit (eigenvalue q t n 1 lam - eigenvalue q t n 1 ν))
include hsep

private theorem isMacdonald_stableP : IsMacdonald q t lam (stableP q t lam) := by
  -- Lift the Macdonald polynomial in `n` variables.
  obtain ⟨_, ⟨⟨c, hc1, hc, rfl⟩, he⟩, -⟩ :=
    existsUnique_difference_one_eq_of_forall_isUnit_sub (N := n) fun ν _ ↦ hsep ν
  have hrepr (ν : n.Partition) :
      (stableMsymmBasis R n).repr (∑ μ, c μ • stableMsymm R μ) ν = c ν := by
    simp_rw [← stableMsymmBasis_apply, Module.Basis.repr_sum_self]
  have hproj : (stableSymmetricProj R n n (∑ μ, c μ • stableMsymm R μ) :
      MvPolynomial (Fin n) R) = ∑ μ, c μ • msymm (Fin n) R μ := by simp
  have h : ∃ f, IsMacdonald q t lam f :=
    ⟨∑ μ, c μ • stableMsymm R μ, (hrepr lam).trans hc1,
      fun ν hν ↦ (hrepr ν).trans (not_imp_comm.1 (hc ν) hν), by rwa [hproj]⟩
  rw [stableP, dite_eq_left h]
  exact h.choose_spec

/-- **`P_λ` is monic**: its coordinate at `m_λ` is `1`. -/
theorem stableMsymmBasis_repr_stableP_self :
    (stableMsymmBasis R n).repr (stableP q t lam) lam = 1 :=
  (isMacdonald_stableP hsep).1

/-- **`P_λ` is triangular for the dominance order**: its coordinate at `m_ν` vanishes unless `λ`
dominates `ν`. -/
theorem stableMsymmBasis_repr_stableP_eq_zero {ν : n.Partition} (hν : ¬ lam.Dominates ν) :
    (stableMsymmBasis R n).repr (stableP q t lam) ν = 0 :=
  (isMacdonald_stableP hsep).2.1 ν hν

/-- **Uniqueness of `P_λ`**: a symmetric function of degree `n` that is `m_λ` plus a combination of
the `m_ν` with `ν` strictly dominated by `λ`, and whose polynomial in `n` variables is an
eigenvector of `D_n^1`, is `P_λ`. -/
theorem eq_stableP {f : stableSymmetricSubmodule R n}
    (h1 : (stableMsymmBasis R n).repr f lam = 1)
    (h0 : ∀ ν, ¬ lam.Dominates ν → (stableMsymmBasis R n).repr f ν = 0)
    (he : ∃ e : R, difference q t 1 (stableSymmetricProj R n n f : MvPolynomial (Fin n) R) =
      algebraMap R _ e * algebraMap _ _ (stableSymmetricProj R n n f : MvPolynomial (Fin n) R)) :
    f = stableP q t lam := by
  obtain ⟨h1', h0', he'⟩ := isMacdonald_stableP hsep
  exact stableSymmetricProj_injective le_rfl <| Subtype.ext <|
    (existsUnique_difference_one_eq_of_forall_isUnit_sub fun ν _ ↦ hsep ν).unique
      ⟨exists_coe_stableSymmetricProj_eq n h1 h0, he⟩
      ⟨exists_coe_stableSymmetricProj_eq n h1' h0', he'⟩

/-- **In `n` variables `P_λ` is an eigenvector of `D_n^1`**, with eigenvalue
`∑_{i < n} q^{λᵢ} t^{n-1-i}`. For a unit `t`, see
`TauCeti.Macdonald.difference_stableSymmetricProj_stableP` for all the operators in any number of
variables. -/
theorem difference_one_stableSymmetricProj_self_stableP :
    difference q t 1 (stableSymmetricProj R n n (stableP q t lam) : MvPolynomial (Fin n) R) =
      algebraMap R _ (eigenvalue q t n 1 lam) *
        algebraMap _ _ (stableSymmetricProj R n n (stableP q t lam) : MvPolynomial (Fin n) R) := by
  obtain ⟨h1, h0, e, he⟩ := isMacdonald_stableP hsep
  obtain ⟨c, hc1, hc, hP⟩ := exists_coe_stableSymmetricProj_eq n h1 h0
  rw [hP] at he ⊢
  rw [he, eq_eigenvalue_of_difference_sum_smul_msymm_eq_mul lam.card_parts_le hc1 hc he]

omit hsep in
/-- **`P_λ` is an eigenvector of Macdonald's operator `E`**:
`E P_λ = (∑_{i < n} (q^{λᵢ} - 1) t^{-(i+1)}) P_λ`, for a unit `t`. -/
theorem stableDifference_stableP {t : Rˣ} (hsep : ∀ ν : n.Partition, lam.StrictlyDominates ν →
      IsUnit (eigenvalue q (t : R) n 1 lam - eigenvalue q (t : R) n 1 ν)) :
    stableDifference q t n (stableP q (t : R) lam) =
      (∑ i ∈ range n, (q ^ (ofPartition lam).rowLen i - 1) * (↑t⁻¹ : R) ^ (i + 1)) •
        stableP q (t : R) lam := by
  rw [stableDifference_eq_smul_iff le_rfl, ← eigenvalue_one_eq_pow_mul_sum_add]
  exact difference_one_stableSymmetricProj_self_stableP hsep

/-- **`P_λ` vanishes in `N` variables exactly when `λ` has more than `N` parts.** -/
theorem stableSymmetricProj_stableP_eq_zero_iff {N : ℕ} :
    stableSymmetricProj R n N (stableP q t lam) = 0 ↔ N < lam.parts.card := by
  refine ⟨fun h ↦ not_le.1 fun hN ↦ ?_, fun h ↦ ?_⟩
  · have h1 := stableMsymmBasis_repr_stableP_self hsep
    simp [stableMsymmBasis_repr_apply _ lam hN, h] at h1
  · obtain ⟨c, -, hc, hP⟩ := exists_coe_stableSymmetricProj_eq N
      (stableMsymmBasis_repr_stableP_self hsep) fun ν ↦ stableMsymmBasis_repr_stableP_eq_zero hsep
    exact Subtype.ext (hP.trans (sum_smul_msymm_eq_zero_of_dominates (by simpa using h) hc))

omit [IsDomain R] in
/-- The separation hypothesis in `n` variables implies the one in `N` variables. -/
private theorem isUnit_eigenvalue_one_sub (ht : IsUnit t) {N : ℕ} {ν : n.Partition}
    (hν : ν.parts.card ≤ N) (hlam : lam.StrictlyDominates ν) :
    IsUnit (eigenvalue q t N 1 lam - eigenvalue q t N 1 ν) :=
  (isUnit_eigenvalue_one_sub_iff ht
    ((Nat.Partition.strictlyDominates_iff.1 hlam).1.card_parts_le.trans hν) hν
    lam.card_parts_le ν.card_parts_le).2 (hsep ν hlam)

/-- **The Macdonald polynomial in `N` variables is the specialization of `P_λ`**, for a unit `t`: a
polynomial `P = ∑_ν c_ν m_ν` in `N` variables with `c_λ = 1` and `c_ν = 0` unless `λ` dominates `ν`
that is an eigenvector of `D_N^1` is the polynomial of `P_λ` in `N` variables. -/
theorem eq_stableSymmetricProj_stableP (ht : IsUnit t) {N : ℕ} {P : MvPolynomial (Fin N) R}
    (hP : ∃ c : n.Partition → R, c lam = 1 ∧ (∀ ν, c ν ≠ 0 → lam.Dominates ν) ∧
      P = ∑ ν, c ν • msymm (Fin N) R ν)
    (he : ∃ e : R, difference q t 1 P = algebraMap R _ e * algebraMap _ _ P) :
    P = stableSymmetricProj R n N (stableP q t lam) := by
  obtain ⟨t, rfl⟩ := ht
  exact (existsUnique_difference_one_eq_of_forall_isUnit_sub fun ν ↦
    isUnit_eigenvalue_one_sub hsep t.isUnit).unique ⟨hP, he⟩
      ⟨exists_coe_stableSymmetricProj_eq N (stableMsymmBasis_repr_stableP_self hsep)
        fun ν ↦ stableMsymmBasis_repr_stableP_eq_zero hsep,
      _, difference_one_stableSymmetricProj_of_stableDifference_eq_smul N
        (stableDifference_stableP hsep)⟩

/-- **In every number of variables `P_λ` is a joint eigenvector of Macdonald's difference
operators**, for a unit `t`: the eigenvalue of `D_N^r` is
`e_r(q^{λ₀} t^{N-1}, q^{λ₁} t^{N-2}, …, q^{λ_{N-1}})`. When `λ` has more than `N` parts both sides
are zero. -/
theorem difference_stableSymmetricProj_stableP (ht : IsUnit t) (N r : ℕ) :
    difference q t r (stableSymmetricProj R n N (stableP q t lam) : MvPolynomial (Fin N) R) =
      algebraMap R _ (eigenvalue q t N r lam) *
        algebraMap _ _ (stableSymmetricProj R n N (stableP q t lam) : MvPolynomial (Fin N) R) := by
  by_cases hN : lam.parts.card ≤ N
  swap
  · simp [(stableSymmetricProj_stableP_eq_zero_iff hsep).2 (not_le.1 hN)]
  -- The joint eigenvector of all the `D_N^r` is one of `D_N^1`, so it is `P_λ` in `N` variables.
  obtain ⟨Q, ⟨hQ, hQe⟩, -⟩ := existsUnique_macdonald_of_forall_exists_isUnit_sub (S := Set.univ)
    fun ν hν hlam ↦ ⟨1, Set.mem_univ _, isUnit_eigenvalue_one_sub hsep ht hν hlam⟩
  rw [← eq_stableSymmetricProj_stableP hsep ht hQ (hQe 1 trivial)]
  obtain ⟨e, he⟩ := hQe r trivial
  obtain ⟨c, hc1, hc, rfl⟩ := hQ
  rw [he, eq_eigenvalue_of_difference_sum_smul_msymm_eq_mul hN hc1 hc he]

/-- **Changing the coefficients sends `P_λ(q, t)` to `P_λ(φ q, φ t)`**, for a homomorphism `φ` of
domains that need not be injective. -/
theorem stableSymmetricMap_stableP {S : Type*} [CommRing S] [IsDomain S] (φ : R →+* S) :
    stableSymmetricMap φ n (stableP q t lam) = stableP (φ q) (φ t) lam := by
  refine eq_stableP
    (fun ν hν ↦ by simpa only [map_sub, map_eigenvalue] using (hsep ν hν).map φ) ?_
    (fun ν hν ↦ ?_) ⟨φ (eigenvalue q t n 1 lam), ?_⟩
  · rw [stableMsymmBasis_repr_stableSymmetricMap, stableMsymmBasis_repr_stableP_self hsep, map_one]
  · rw [stableMsymmBasis_repr_stableSymmetricMap, stableMsymmBasis_repr_stableP_eq_zero hsep hν,
      map_zero]
  · have h := difference_one_stableSymmetricProj_self_stableP hsep
    rw [IsScalarTower.algebraMap_apply R (MvPolynomial (Fin n) R), ← map_mul] at h
    rw [coe_stableSymmetricProj_stableSymmetricMap, ← algebraMap_map_eq_difference_map φ h.symm]
    simp [IsScalarTower.algebraMap_apply S (MvPolynomial (Fin n) S)]

end Separated

/-- **`P_(1ⁿ)` is the elementary symmetric function `e_n`**, for all `q` and `t`. -/
@[simp]
theorem stableP_ones (q t : R) (n : ℕ) :
    stableP q t (Nat.Partition.ones n) = stableEsymm R n := by
  have he := difference_esymm (N := n) q t 1 n
  rw [← coe_stableSymmetricProj_stableEsymm] at he
  refine (eq_stableP (fun ν hν ↦ ?_) (by simp) (fun ν hν ↦ ?_) ⟨_, he⟩).symm
  · obtain ⟨h, hne⟩ := Nat.Partition.strictlyDominates_iff.1 hν
    exact absurd (Nat.Partition.ones_dominates_iff.1 h).symm hne
  · have hne : Nat.Partition.ones n ≠ ν := by
      rintro rfl
      exact hν (Nat.Partition.dominates_refl _)
    simp [hne]

section Basis

variable (hsep : ∀ lam ν : n.Partition, lam.StrictlyDominates ν →
  IsUnit (eigenvalue q t n 1 lam - eigenvalue q t n 1 ν))

include hsep in
/-- The `P_λ` are unitriangular in the `m_μ`, so their determinant is a unit. -/
private theorem isUnit_det_stableP : IsUnit ((stableMsymmBasis R n).det (stableP q t)) := by
  -- In the dual of the dominance order `μ ≤ ν` means that `μ` dominates `ν`.
  let _ : PartialOrder n.Partition :=
    @OrderDual.instPartialOrder _ TauCeti.DominanceOrder.partitionPartialOrder
  rw [Module.Basis.det_apply, Matrix.det_eq_prod_diag_of_apply_eq_zero_of_not_le fun μ ν h ↦ ?_]
  · simp [Module.Basis.toMatrix_apply, fun μ ↦ stableMsymmBasis_repr_stableP_self (hsep μ)]
  · exact stableMsymmBasis_repr_stableP_eq_zero (hsep ν) h

/-- **The Macdonald basis of the symmetric functions of degree `n`**: the `P_λ(q, t)`, for all
partitions `λ` of `n`, when the eigenvalues of `D_n^1` at comparable partitions differ by units. The
basis vectors are read off by `TauCeti.Macdonald.stablePBasis_apply`. -/
noncomputable def stablePBasis : Module.Basis n.Partition R (stableSymmetricSubmodule R n) :=
  have h := (Module.Basis.is_basis_iff_det _).2 (isUnit_det_stableP hsep)
  .mk h.1 h.2.ge

/-- The vectors of the Macdonald basis are the Macdonald symmetric functions. -/
@[simp]
theorem stablePBasis_apply (lam : n.Partition) : stablePBasis hsep lam = stableP q t lam := by
  simp [stablePBasis]

end Basis

end TauCeti.Macdonald
