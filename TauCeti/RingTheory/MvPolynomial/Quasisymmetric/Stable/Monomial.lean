/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Basis
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Monomial
import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Symmetric

/-!
# Products and symmetric functions in the monomial quasisymmetric functions

This file expands, in the monomial quasisymmetric functions `M_α` of the ring `QSym_R` of
quasisymmetric functions over a commutative semiring `R`, two kinds of elements: products of two
of them, and symmetric functions.

**The product rule.** `M_α M_β = ∑_γ c_(αβ)^γ M_γ`, where `c_(αβ)^γ` is the number of
quasi-shuffles of `α` and `β` with weight `γ` (`Composition.quasiShuffles`): the pairs of strictly
increasing maps `f : Fin α.length → Fin γ.length` and `g : Fin β.length → Fin γ.length` such that
each part of `γ` is the sum of the parts of `α` and of `β` sent to it. For example,
`M_(1) M_(1) = M_(2) + 2 M_(1,1)`. So the quasi-shuffle counts are the structure constants of
`QSym_R` in the monomial basis.

**Symmetric functions.** The inclusion `ι : Λ_R → QSym_R` sends the monomial symmetric function
`m_μ` of a partition `μ` of `n` to the sum of the `M_α` over the compositions `α` of `n` whose
parts, rearranged, are those of `μ`; for example `ι(m_(2,1)) = M_(2,1) + M_(1,2)`. Summing over
`μ`, `ι(h_n)` is the sum of all the `M_α` with `α` a composition of `n`. Over a commutative ring,
the coordinate of `ι(f)` at `M_α` is therefore the coordinate of `f` at `m_μ`, for `μ` the
partition formed by the parts of `α`.

These are the stable forms of the identities in a finite alphabet,
`TauCeti.monomialQuasisymmetric_mul`, `TauCeti.msymm_eq_sum_monomialQuasisymmetric` and
`TauCeti.hsymm_eq_sum_monomialQuasisymmetric`.

## Main results

In the namespace `TauCeti.QuasisymmetricFunction`:

* `of_stableMonomialQuasisymmetric_mul_of_stableMonomialQuasisymmetric`: the product rule
  `M_α M_β = ∑_γ c_(αβ)^γ M_γ` in `QSym_R`.
* `monomialBasis_repr_of_stableMonomialQuasisymmetric_mul_of_stableMonomialQuasisymmetric`: the
  coordinate of `M_α M_β` at `M_γ` is the number of quasi-shuffles of `α` and `β` with weight `γ`.
  Its companion `..._of_ne` says that the coordinates at compositions of any other degree vanish.

In the namespace `TauCeti`:

* `stableSymmetricToQuasisymmetric_stableMsymm`: `ι(m_μ) = ∑_α M_α` over the compositions `α`
  whose parts, rearranged, form `μ`.
* `stableSymmetricToQuasisymmetric_stableHsymm_eq_sum_stableMonomialQuasisymmetric`:
  `ι(h_n) = ∑_α M_α` over all compositions `α` of `n`.
* `stableMonomialQuasisymmetricBasis_repr_stableSymmetricToQuasisymmetric`: the monomial
  coordinates of `ι(f)` are the monomial coordinates of `f`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.19.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, §5.1, for the product rule and the
  inclusion of `Λ` in `QSym`.
* M. E. Hoffman, *Quasi-shuffle products*, J. Algebraic Combin. 11 (2000), 49–68.
-/

public section

namespace TauCeti

section CommSemiring

variable {R : Type*} [CommSemiring R] {m n : ℕ}

namespace QuasisymmetricFunction

/-- **The product rule for the monomial quasisymmetric functions**: in `QSym_R`, `M_α M_β` is the
sum of the `M_γ` over the compositions `γ` of `n + m`, each counted as many times as there are
quasi-shuffles of `α` and `β` with weight `γ` (`Composition.quasiShuffles`). For example,
`M_(1) M_(1) = M_(2) + 2 M_(1,1)`. -/
theorem of_stableMonomialQuasisymmetric_mul_of_stableMonomialQuasisymmetric (α : Composition n)
    (β : Composition m) :
    (DirectSum.of _ n (stableMonomialQuasisymmetric R α) *
        DirectSum.of _ m (stableMonomialQuasisymmetric R β) : QuasisymmetricFunction R) =
      ∑ γ : Composition (n + m),
        (α.quasiShuffles β γ).card • DirectSum.of _ (n + m) (stableMonomialQuasisymmetric R γ) :=
  ext_specialization fun d => by simp [monomialQuasisymmetric_mul]

/-- **The structure constants of `QSym_R` in the monomial basis**: the coordinate of `M_α M_β` at
`M_γ` is the number of quasi-shuffles of `α` and `β` with weight `γ`. -/
theorem monomialBasis_repr_of_stableMonomialQuasisymmetric_mul_of_stableMonomialQuasisymmetric
    (α : Composition n) (β : Composition m) (γ : Composition (n + m)) :
    (monomialBasis R).repr (DirectSum.of _ n (stableMonomialQuasisymmetric R α) *
        DirectSum.of _ m (stableMonomialQuasisymmetric R β)) ⟨n + m, γ⟩ =
      (α.quasiShuffles β γ).card := by
  rw [of_stableMonomialQuasisymmetric_mul_of_stableMonomialQuasisymmetric, map_sum]
  simp only [map_nsmul, monomialBasis_repr_of_stableMonomialQuasisymmetric]
  simp [Finsupp.single_apply]

/-- **The monomial coordinates of `M_α M_β` outside degree `n + m` vanish**: the coordinate of
`M_α M_β` at `M_γ`, for a composition `γ` of `k ≠ n + m`, is zero. -/
theorem monomialBasis_repr_of_stableMonomialQuasisymmetric_mul_of_stableMonomialQuasisymmetric_of_ne
    (α : Composition n) (β : Composition m) {k : ℕ} (γ : Composition k) (hk : k ≠ n + m) :
    (monomialBasis R).repr (DirectSum.of _ n (stableMonomialQuasisymmetric R α) *
        DirectSum.of _ m (stableMonomialQuasisymmetric R β)) ⟨k, γ⟩ = 0 := by
  rw [of_stableMonomialQuasisymmetric_mul_of_stableMonomialQuasisymmetric, map_sum]
  simp only [map_nsmul, monomialBasis_repr_of_stableMonomialQuasisymmetric]
  simp [hk.symm]

end QuasisymmetricFunction

/-- **The monomial symmetric function in the monomial quasisymmetric functions**:
`ι(m_μ) = ∑_α M_α`, the sum over the compositions `α` of `n` whose parts, rearranged, form the
partition `μ`. For example `ι(m_(2,1)) = M_(2,1) + M_(1,2)`. -/
@[simp]
theorem stableSymmetricToQuasisymmetric_stableMsymm (μ : n.Partition) :
    stableSymmetricToQuasisymmetric R n (stableMsymm R μ) =
      ∑ α : Composition n with Nat.Partition.ofComposition n α = μ,
        stableMonomialQuasisymmetric R α :=
  stableQuasisymmetricSubmodule_ext fun d => by simp [msymm_eq_sum_monomialQuasisymmetric]

/-- **The complete homogeneous symmetric function in the monomial quasisymmetric functions**:
`ι(h_n) = ∑_α M_α`, the sum over all compositions `α` of `n`. For example
`ι(h_2) = M_(2) + M_(1,1)`. -/
theorem stableSymmetricToQuasisymmetric_stableHsymm_eq_sum_stableMonomialQuasisymmetric
    (n : ℕ) :
    stableSymmetricToQuasisymmetric R n (stableHsymm R n) =
      ∑ α : Composition n, stableMonomialQuasisymmetric R α :=
  stableQuasisymmetricSubmodule_ext fun d => by simp [hsymm_eq_sum_monomialQuasisymmetric]

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R] {n : ℕ}

/-- **The monomial coordinates of a symmetric function, as a quasisymmetric function**: the
coordinate of `ι(f)` at `M_α` is the coordinate of `f` at `m_μ`, for `μ` the partition formed by
the parts of `α`. -/
@[simp]
theorem stableMonomialQuasisymmetricBasis_repr_stableSymmetricToQuasisymmetric
    (f : stableSymmetricSubmodule R n) (α : Composition n) :
    (stableMonomialQuasisymmetricBasis R n).repr (stableSymmetricToQuasisymmetric R n f) α =
      (stableMsymmBasis R n).repr f (Nat.Partition.ofComposition n α) := by
  conv_lhs => rw [← (stableMsymmBasis R n).sum_repr f]
  simp [Finsupp.single_apply]

end CommRing

end TauCeti
