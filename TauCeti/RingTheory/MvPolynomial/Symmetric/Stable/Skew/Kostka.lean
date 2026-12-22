/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Skew.Monomial

/-!
# Products of a Schur function with `h_μ` and `e_μ`

The product of a Schur function `s_ν` with the complete homogeneous product `h_μ`, or with the
elementary product `e_μ`, of a partition `μ` expands in the Schur functions with skew Kostka
numbers as coefficients:

`s_ν h_μ = ∑_λ K_(λ/ν, μ) s_λ` and `s_ν e_μ = ∑_λ K_(λᵗ/νᵗ, μ) s_λ`,

the sums running over the partitions `λ` of `|ν| + |μ|`. Here `K_(λ/ν, μ)`
(`TauCeti.skewKostkaNumber`) is the number of semistandard tableaux of shape `λ/ν` and content `μ`;
it is `0` unless `ν ≤ λ`. When `μ` has a single part these are the two Pieri rules, and when `ν` is
empty they are the expansions `TauCeti.stableHsymmPart_eq_sum_kostkaNumber_smul_stableSchur` and
`TauCeti.stableEsymmPart_eq_sum_kostkaNumber_conjugate_smul_stableSchur` of `h_μ` and `e_μ`.

Over a commutative ring the coefficients are read off by the Hall inner product. Pairing with `h_μ`
gives the coordinate at the monomial symmetric function `m_μ`, so `⟨h_μ, s_(λ/ν)⟩ = K_(λ/ν, μ)`,
and `s_(λ/ν)` is adjoint to multiplication by `s_ν`, so this is also `⟨s_λ, s_ν h_μ⟩`. The
involution `ω` is an isometry that exchanges `h_μ` with `e_μ` and transposes skew shapes, which
gives the second family. The coefficients are natural numbers, so both expansions hold over every
commutative semiring.

## Main results

* `TauCeti.SymmetricFunction.hallInner_of_stableHsymmPart_skewSchur`,
  `TauCeti.SymmetricFunction.hallInner_of_stableEsymmPart_skewSchur`:
  `⟨h_μ, s_(λ/ν)⟩ = K_(λ/ν, μ)` and `⟨e_μ, s_(λ/ν)⟩ = K_(λᵗ/νᵗ, μ)`.
* `TauCeti.SymmetricFunction.stableSchurBasis_repr_of_stableSchur_mul_of_stableHsymmPart_apply`,
  `TauCeti.SymmetricFunction.stableSchurBasis_repr_of_stableSchur_mul_of_stableEsymmPart_apply`:
  the Schur coordinates of `s_ν h_μ` and `s_ν e_μ`, in every degree.
* `TauCeti.SymmetricFunction.of_stableSchur_mul_of_stableHsymmPart`,
  `TauCeti.SymmetricFunction.of_stableSchur_mul_of_stableEsymmPart`: the expansions of `s_ν h_μ`
  and `s_ν e_μ` in the ring of symmetric functions;
  `TauCeti.stableSymmetricMul_stableSchur_stableHsymmPart`,
  `TauCeti.stableSymmetricMul_stableSchur_stableEsymmPart`: the same in degree `|ν| + |μ|`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 5.
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999),
  Section 7.15: Corollary 7.15.3 and (7.59) for `s_ν e_μ`, and (7.61) for
  `⟨h_μ, s_(λ/ν)⟩ = K_(λ/ν, μ)`.
* D. Grinberg, V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356v7, Theorem 2.7.1: the
  Pieri rules, of which these expansions are the iterated form.
* Axiom Math, *EnumerativeCombinatorics*, https://github.com/AxiomMath/EnumerativeCombinatorics,
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0, by Colin Defant), file
  `EnumerativeCombinatorics/SymmetricFunction/Schur/SkewAdjoint.lean`: the Lean theorems
  `EnumerativeCombinatorics.hallInner_hsymmPartFun_skewSchurFun` and
  `EnumerativeCombinatorics.schurFun_mul_esymmPartFun`, of which
  `TauCeti.SymmetricFunction.hallInner_of_stableHsymmPart_skewSchur` and
  `TauCeti.SymmetricFunction.of_stableSchur_mul_of_stableEsymmPart` are the counterparts here.
-/

public section

open DirectSum YoungDiagram

namespace TauCeti

namespace SymmetricFunction

variable {R : Type*} [CommRing R] {n : ℕ}

/-- **Pairing `h_μ` with a skew Schur function gives a skew Kostka number**: `⟨h_μ, s_(λ/ν)⟩` is
the number of semistandard tableaux of shape `λ/ν` and content `μ`. This holds for diagrams `ν` and
`λ` of any sizes: both sides vanish unless `ν ≤ λ` and `|λ| = |ν| + |μ|`. -/
@[simp]
theorem hallInner_of_stableHsymmPart_skewSchur (μ : n.Partition) (inner outer : YoungDiagram) :
    hallInner R (of _ n (stableHsymmPart R μ)) (skewSchur R inner outer) =
      (skewKostkaNumber inner outer (ofPartition μ).rowLen : R) := by
  rw [hallInner_of_left, stableHallInner_stableHsymmPart_left,
    stableMsymmBasis_repr_skewSchur_apply]

/-- **Pairing `e_μ` with a skew Schur function gives the skew Kostka number of the transposed
shape**: `⟨e_μ, s_(λ/ν)⟩` is the number of semistandard tableaux of shape `λᵗ/νᵗ` and content `μ`.
This holds for diagrams `ν` and `λ` of any sizes. -/
@[simp]
theorem hallInner_of_stableEsymmPart_skewSchur (μ : n.Partition) (inner outer : YoungDiagram) :
    hallInner R (of _ n (stableEsymmPart R μ)) (skewSchur R inner outer) =
      (skewKostkaNumber inner.transpose outer.transpose (ofPartition μ).rowLen : R) := by
  rw [← omega_of_stableHsymmPart, hallInner_omega_left, omega_skewSchur,
    hallInner_of_stableHsymmPart_skewSchur]

/-- **The Schur coordinates of `s_ν h_μ` are skew Kostka numbers**: the coordinate of `s_ν h_μ` at
`s_λ` is `K_(λ/ν, μ)`, for partitions `λ` of every `k`; both sides vanish unless
`k = |ν| + |μ|`. -/
@[simp]
theorem stableSchurBasis_repr_of_stableSchur_mul_of_stableHsymmPart_apply {m k : ℕ}
    (ν : m.Partition) (μ : n.Partition) (lam : k.Partition) :
    (stableSchurBasis R k).repr
        ((of _ m (stableSchur R ν) * of _ n (stableHsymmPart R μ) : SymmetricFunction R) k) lam =
      (skewKostkaNumber (ofPartition ν) (ofPartition lam) (ofPartition μ).rowLen : R) := by
  rw [← hallInner_of_stableSchur_left, ← hallInner_skew, ← skewSchur_ofPartition, hallInner_comm,
    hallInner_of_stableHsymmPart_skewSchur]

/-- **The Schur coordinates of `s_ν e_μ` are skew Kostka numbers of transposed shapes**: the
coordinate of `s_ν e_μ` at `s_λ` is `K_(λᵗ/νᵗ, μ)`, for partitions `λ` of every `k`; both sides
vanish unless `k = |ν| + |μ|`. -/
@[simp]
theorem stableSchurBasis_repr_of_stableSchur_mul_of_stableEsymmPart_apply {m k : ℕ}
    (ν : m.Partition) (μ : n.Partition) (lam : k.Partition) :
    (stableSchurBasis R k).repr
        ((of _ m (stableSchur R ν) * of _ n (stableEsymmPart R μ) : SymmetricFunction R) k) lam =
      (skewKostkaNumber (ofPartition ν).transpose (ofPartition lam).transpose
        (ofPartition μ).rowLen : R) := by
  rw [← hallInner_of_stableSchur_left, ← hallInner_skew, ← skewSchur_ofPartition, hallInner_comm,
    hallInner_of_stableEsymmPart_skewSchur]

end SymmetricFunction

section CommSemiring

variable {R : Type*} [CommSemiring R] {m n : ℕ}

/-- If the Schur coordinates of `s_ν y` over `ℤ` are natural numbers `c_λ`, where `y` is a symmetric
function of degree `n` with natural coefficients, then `s_ν y = ∑_λ c_λ s_λ` over every commutative
semiring. -/
private theorem stableSymmetricMul_stableSchur_eq_sum_of_int (ν : m.Partition)
    (y : stableSymmetricSubmodule ℕ n) (c : (m + n).Partition → ℕ)
    (h : ∀ lam, (stableSchurBasis ℤ (m + n)).repr
      ((of _ m (stableSchur ℤ ν) * of _ n (stableSymmetricMap (Nat.castRingHom ℤ) n y) :
        SymmetricFunction ℤ) (m + n)) lam = c lam) :
    stableSymmetricMul R m n (stableSchur R ν) (stableSymmetricMap (Nat.castRingHom R) n y) =
      ∑ lam, (c lam : R) • stableSchur R lam := by
  simp only [of_mul_of, of_eq_same, gMul_mul_stableSymmetricSubmodule] at h
  simpa using stableSymmetricMap_natCastRingHom_eq_sum_smul_stableSchur (R := R) (S := ℤ)
    (x := stableSymmetricMul ℕ m n (stableSchur ℕ ν) y) <|
    (stableSchurBasis ℤ (m + n)).ext_elem fun lam => by simp [h, Finsupp.single_apply]

/-- **`s_ν h_μ = ∑_λ K_(λ/ν, μ) s_λ`** in degree `m + n`: the product of the Schur function of a
partition `ν` of `m` with the complete homogeneous product of a partition `μ` of `n` expands in the
Schur functions of the partitions `λ` of `m + n`, the coefficient of `s_λ` being the number of
semistandard tableaux of shape `λ/ν` and content `μ`. -/
theorem stableSymmetricMul_stableSchur_stableHsymmPart (ν : m.Partition) (μ : n.Partition) :
    stableSymmetricMul R m n (stableSchur R ν) (stableHsymmPart R μ) =
      ∑ lam : (m + n).Partition,
        (skewKostkaNumber (ofPartition ν) (ofPartition lam) (ofPartition μ).rowLen : R) •
          stableSchur R lam := by
  simpa only [stableSymmetricMap_stableHsymmPart] using
    stableSymmetricMul_stableSchur_eq_sum_of_int (R := R) ν (stableHsymmPart ℕ μ) _ fun lam => by
      rw [stableSymmetricMap_stableHsymmPart,
        SymmetricFunction.stableSchurBasis_repr_of_stableSchur_mul_of_stableHsymmPart_apply]

/-- **`s_ν e_μ = ∑_λ K_(λᵗ/νᵗ, μ) s_λ`** in degree `m + n`: the product of the Schur function of a
partition `ν` of `m` with the elementary product of a partition `μ` of `n` expands in the Schur
functions of the partitions `λ` of `m + n`, the coefficient of `s_λ` being the number of
semistandard tableaux of the transposed shape `λᵗ/νᵗ` and content `μ`. -/
theorem stableSymmetricMul_stableSchur_stableEsymmPart (ν : m.Partition) (μ : n.Partition) :
    stableSymmetricMul R m n (stableSchur R ν) (stableEsymmPart R μ) =
      ∑ lam : (m + n).Partition,
        (skewKostkaNumber (ofPartition ν).transpose (ofPartition lam).transpose
          (ofPartition μ).rowLen : R) • stableSchur R lam := by
  simpa only [stableSymmetricMap_stableEsymmPart] using
    stableSymmetricMul_stableSchur_eq_sum_of_int (R := R) ν (stableEsymmPart ℕ μ) _ fun lam => by
      rw [stableSymmetricMap_stableEsymmPart,
        SymmetricFunction.stableSchurBasis_repr_of_stableSchur_mul_of_stableEsymmPart_apply]

namespace SymmetricFunction

/-- **`s_ν h_μ = ∑_λ K_(λ/ν, μ) s_λ`** in the ring of symmetric functions, for a partition `ν` of
`m` and a partition `μ` of `n`: the sum runs over the partitions `λ` of `m + n`, and `K_(λ/ν, μ)` is
the number of semistandard tableaux of shape `λ/ν` and content `μ`. -/
theorem of_stableSchur_mul_of_stableHsymmPart (ν : m.Partition) (μ : n.Partition) :
    (of _ m (stableSchur R ν) * of _ n (stableHsymmPart R μ) : SymmetricFunction R) =
      ∑ lam : (m + n).Partition,
        (skewKostkaNumber (ofPartition ν) (ofPartition lam) (ofPartition μ).rowLen : R) •
          of _ (m + n) (stableSchur R lam) := by
  rw [of_mul_of, gMul_mul_stableSymmetricSubmodule, stableSymmetricMul_stableSchur_stableHsymmPart]
  simp only [← lof_eq_of R, map_sum, map_smul]

/-- **`s_ν e_μ = ∑_λ K_(λᵗ/νᵗ, μ) s_λ`** in the ring of symmetric functions, for a partition `ν` of
`m` and a partition `μ` of `n`: the sum runs over the partitions `λ` of `m + n`, and
`K_(λᵗ/νᵗ, μ)` is the number of semistandard tableaux of the transposed shape `λᵗ/νᵗ` and content
`μ`. -/
theorem of_stableSchur_mul_of_stableEsymmPart (ν : m.Partition) (μ : n.Partition) :
    (of _ m (stableSchur R ν) * of _ n (stableEsymmPart R μ) : SymmetricFunction R) =
      ∑ lam : (m + n).Partition,
        (skewKostkaNumber (ofPartition ν).transpose (ofPartition lam).transpose
          (ofPartition μ).rowLen : R) • of _ (m + n) (stableSchur R lam) := by
  rw [of_mul_of, gMul_mul_stableSymmetricSubmodule, stableSymmetricMul_stableSchur_stableEsymmPart]
  simp only [← lof_eq_of R, map_sum, map_smul]

end SymmetricFunction

end CommSemiring

end TauCeti
