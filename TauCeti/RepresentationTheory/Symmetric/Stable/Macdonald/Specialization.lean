/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Stable.Macdonald.Basis

/-!
# The Macdonald symmetric functions at `t = q` and at `t = 1`

The Macdonald symmetric function `P_λ(q, t)` specializes to two classical bases of the ring of
symmetric functions: to the Schur function at `t = q` and to the monomial symmetric function at
`t = 1`,

`P_λ(q, q) = s_λ` and `P_λ(q, 1) = m_λ`.

There are two ways to read these equations, and we prove both. In the first, the parameters of
`TauCeti.Macdonald.stableMacdonaldP` are themselves `q, q` or `q, 1`. The hypothesis is the one that
characterizes `P_λ`: the eigenvalues of Macdonald's first difference operator `D_n^1` at these
parameters separate `λ` by units from the partitions that it strictly dominates. Over a field it
holds, by `TauCeti.Macdonald.isUnit_eigenvalue_one_sub_of_injOn`, for `q` transcendental over a
nontrivial commutative ring, which at `t = 1` must have characteristic zero
(`TauCeti.Macdonald.eigenvalue_one_q_q_injOn`, `TauCeti.Macdonald.eigenvalue_one_t_one_injOn`).

In the second, `q` and `t` are generic and the coefficients of `P_λ(q, t)` in the monomial symmetric
functions are rational functions, which must be shown to have no pole before they are evaluated. As
in `TauCeti.Macdonald.exists_map_eq_and_map_eq_schurPoly`, let `q` be an element and `t` a unit of a
domain `A` with a homomorphism `φ : A →+* B` to the domain over which the generic `P_λ` is
considered, and a local homomorphism `ψ : A →+* k` to a field, the specialization. Regularity
together with the value says that `φ` maps the symmetric function `P_λ(q, t)` over `A` to the
generic `P_λ`, and `ψ` maps it to `s_λ` or `m_λ`. For `t = q` over `ℚ(q, t)`, the ring `A` is the
localization of `ℚ[q, t]` at the prime ideal `(t - q)`, `φ` is its inclusion in `ℚ(q, t)`, and `ψ`
is the evaluation at `t = q` with values in `ℚ(q)`. For `t = 1` the prime ideal is `(t - 1)`.

## Main results

* `TauCeti.Macdonald.stableMacdonaldP_q_q`: `P_λ(q, q) = s_λ`.
* `TauCeti.Macdonald.stableMacdonaldP_t_one`: `P_λ(q, 1) = m_λ`.
* `TauCeti.Macdonald.stableSymmetricMap_stableMacdonaldP_eq_and_eq_stableSchur`: `P_λ` is regular
  at `t = q`, with value `s_λ`.
* `TauCeti.Macdonald.stableSymmetricMap_stableMacdonaldP_eq_and_eq_stableMsymm`: `P_λ` is regular
  at `t = 1`, with value `m_λ`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VI, §4, (4.14), p. 324.
-/

public section

open Finset MvPolynomial YoungDiagram

namespace TauCeti.Macdonald

variable {n : ℕ}

section Domain

variable {R : Type*} [CommRing R] [IsDomain R]

/-- **The Macdonald symmetric functions at `t = q` are the Schur functions**: `P_λ(q, q) = s_λ`,
when the eigenvalues `∑_{i < n} q^{λ_i + n - 1 - i}` of `D_n^1` separate `λ` by units from the
partitions that it strictly dominates. -/
theorem stableMacdonaldP_q_q {q : Rˣ} {lam : n.Partition}
    (hsep : ∀ ν, lam.StrictlyDominates ν →
      IsUnit (eigenvalue (q : R) (q : R) n 1 lam - eigenvalue (q : R) (q : R) n 1 ν)) :
    stableMacdonaldP (q : R) q lam = stableSchur R lam :=
  (eq_stableMacdonaldP hsep (by simp) (fun μ hμ ↦ dominates_of_kostkaNumber_ne_zero fun h ↦
    hμ (by simp [h])) (stableDifference_q_q_stableSchur q lam)).symm

/-- **The Macdonald symmetric functions at `t = 1` are the monomial symmetric functions**:
`P_λ(q, 1) = m_λ`, when the eigenvalues `∑_{i < n} q^{λ_i}` of `D_n^1` separate `λ` by units from
the partitions that it strictly dominates. -/
theorem stableMacdonaldP_t_one {q : R} {lam : n.Partition}
    (hsep : ∀ ν, lam.StrictlyDominates ν →
      IsUnit (eigenvalue q 1 n 1 lam - eigenvalue q 1 n 1 ν)) :
    stableMacdonaldP q 1 lam = stableMsymm R lam := by
  refine (eq_stableMacdonaldP (by simpa using hsep) (by simp) (fun μ hμ ↦ ?_)
    (stableDifference_t_one_stableMsymm q lam)).symm
  obtain rfl : μ = lam := by simpa [Finsupp.single_apply] using hμ
  exact μ.dominates_refl

end Domain

section Regularity

variable {S k A B : Type*} [CommRing S] [Field k] [Algebra S k]
variable [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]

/-- **The Macdonald symmetric functions are regular at `t = q`, with value the Schur functions.**
Let `q` be an element and `t` a unit of a domain `A`, and let `ψ : A →+* k` be a local homomorphism
to a field with `ψ t = ψ q` transcendental. Then the symmetric function `P_λ(q, t)` over `A` is
mapped to `P_λ(φ q, φ t)` by every homomorphism `φ` to a domain, and to the Schur function `s_λ` by
`ψ`.

When `φ` is the inclusion of `A` in its fraction field, this says that the coefficients of
`P_λ(φ q, φ t)` have no pole at the specialization `ψ`, and that its value there is `s_λ`. -/
theorem stableSymmetricMap_stableMacdonaldP_eq_and_eq_stableSchur (φ : A →+* B) (ψ : A →+* k)
    [IsLocalHom ψ] {q : A} {t : Aˣ} (hqt : ψ t = ψ q) (hq : Transcendental S (ψ q))
    (lam : n.Partition) :
    stableSymmetricMap φ n (stableMacdonaldP q t lam) =
        stableMacdonaldP (φ q) (Units.map φ t) lam ∧
      stableSymmetricMap ψ n (stableMacdonaldP q t lam) = stableSchur k lam := by
  have : Nontrivial S := (algebraMap S k).domain_nontrivial
  have hu : ψ q = (Units.map (ψ : A →* k) t : k) := by simp [hqt]
  have hsep (ν : n.Partition) (h : lam.StrictlyDominates ν) :
      IsUnit (eigenvalue (ψ q) (ψ q) n 1 lam - eigenvalue (ψ q) (ψ q) n 1 ν) :=
    isUnit_eigenvalue_one_sub_of_injOn (eigenvalue_one_q_q_injOn hq) ν.card_parts_le h
  have hsepA (ν : n.Partition) (h : lam.StrictlyDominates ν) :
      IsUnit (eigenvalue q (t : A) n 1 lam - eigenvalue q (t : A) n 1 ν) := by
    rw [← isUnit_eigenvalue_sub_map_iff ψ, hqt]
    exact hsep ν h
  refine ⟨stableSymmetricMap_stableMacdonaldP hsepA φ, ?_⟩
  rw [stableSymmetricMap_stableMacdonaldP hsepA ψ]
  rw [hu] at hsep ⊢
  exact stableMacdonaldP_q_q hsep

/-- **The Macdonald symmetric functions are regular at `t = 1`, with value the monomial symmetric
functions.** Let `q` be an element and `t` a unit of a domain `A`, and let `ψ : A →+* k` be a local
homomorphism to a field with `ψ t = 1` and `ψ q` transcendental over a ring of characteristic zero.
Then the symmetric function `P_λ(q, t)` over `A` is mapped to `P_λ(φ q, φ t)` by every homomorphism
`φ` to a domain, and to the monomial symmetric function `m_λ` by `ψ`.

When `φ` is the inclusion of `A` in its fraction field, this says that the coefficients of
`P_λ(φ q, φ t)` have no pole at the specialization `ψ`, and that its value there is `m_λ`. -/
theorem stableSymmetricMap_stableMacdonaldP_eq_and_eq_stableMsymm [CharZero S] (φ : A →+* B)
    (ψ : A →+* k) [IsLocalHom ψ] {q : A} {t : Aˣ} (ht : ψ t = 1) (hq : Transcendental S (ψ q))
    (lam : n.Partition) :
    stableSymmetricMap φ n (stableMacdonaldP q t lam) =
        stableMacdonaldP (φ q) (Units.map φ t) lam ∧
      stableSymmetricMap ψ n (stableMacdonaldP q t lam) = stableMsymm k lam := by
  have hu : Units.map (ψ : A →* k) t = 1 := Units.ext (by simpa using ht)
  have hsep (ν : n.Partition) (h : lam.StrictlyDominates ν) :
      IsUnit (eigenvalue (ψ q) 1 n 1 lam - eigenvalue (ψ q) 1 n 1 ν) :=
    isUnit_eigenvalue_one_sub_of_injOn (eigenvalue_one_t_one_injOn hq) ν.card_parts_le h
  have hsepA (ν : n.Partition) (h : lam.StrictlyDominates ν) :
      IsUnit (eigenvalue q (t : A) n 1 lam - eigenvalue q (t : A) n 1 ν) := by
    rw [← isUnit_eigenvalue_sub_map_iff ψ, ht]
    exact hsep ν h
  refine ⟨stableSymmetricMap_stableMacdonaldP hsepA φ, ?_⟩
  rw [stableSymmetricMap_stableMacdonaldP hsepA ψ, hu]
  exact stableMacdonaldP_t_one hsep

end Regularity

end TauCeti.Macdonald
