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
of them, and symmetric functions. It also determines which quasisymmetric functions are symmetric.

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

**The image of `ι`.** Over any commutative semiring `R`, an element of `QSym_R` is in the image of
`ι` exactly when its coordinates at `M_α` and `M_β` agree whenever `α` and `β` have the same
multiset of parts.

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
* `mem_range_stableSymmetricToQuasisymmetric_iff`,
  `SymmetricFunction.mem_range_toQuasisymmetricFunction_iff`: the image of `ι`, in each degree and
  in `QSym_R`, consists of the quasisymmetric functions whose coordinates at `M_α` and `M_β` agree
  for any two compositions `α` and `β` with the same multiset of parts.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.19; Proposition 7.19.2 for the
  characterization of the symmetric functions among the quasisymmetric functions.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, §5.1, for the product rule and the
  inclusion of `Λ` in `QSym`.
* M. E. Hoffman, *Quasi-shuffle products*, J. Algebraic Combin. 11 (2000), 49–68.
* C. Defant, *Enumerative Combinatorics* (AxiomMath/EnumerativeCombinatorics, Apache-2.0),
  `EnumerativeCombinatorics/SymmetricFunction/QuasiSymmetric.lean` at commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`: the characterization of the image of `ι` in degree `n`
  follows `EnumerativeCombinatorics.mem_symmetricFunctionsDeg_iff_monomialQSym_coeff`.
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

/-- **The symmetric functions among the quasisymmetric functions of degree `n`**: a quasisymmetric
function of degree `n` is symmetric, that is, in the image of `ι`, exactly when its coordinates at
`M_α` and `M_β` agree for any two compositions `α` and `β` of `n` with the same multiset of
parts. -/
theorem mem_range_stableSymmetricToQuasisymmetric_iff {f : stableQuasisymmetricSubmodule R n} :
    f ∈ LinearMap.range (stableSymmetricToQuasisymmetric R n) ↔
      ∀ α β : Composition n,
        Nat.Partition.ofComposition n α = Nat.Partition.ofComposition n β →
          (stableMonomialQuasisymmetricBasis R n).repr f α =
            (stableMonomialQuasisymmetricBasis R n).repr f β := by
  constructor
  · rintro ⟨g, rfl⟩ α β h
    -- The coordinate at `M_γ` is a coefficient of a symmetric polynomial, so it only depends on the
    -- partition of the exponents, which is formed by the parts of `γ`.
    have key (γ : Composition n) :
        (stableMonomialQuasisymmetricBasis R n).repr (stableSymmetricToQuasisymmetric R n g) γ =
          (stableSymmetricProj R n n g : MvPolynomial (Fin n) R).coeff
            (partWeight (Fin n) (Nat.Partition.ofComposition n γ)) := by
      have hφ := Fin.strictMono_castLE γ.length_le
      rw [stableMonomialQuasisymmetricBasis_repr_apply _ γ hφ,
        stableQuasisymmetricProj_stableSymmetricToQuasisymmetric,
        coeff_eq_coeff_partWeight
          (mem_symmetricHomogeneousSubmodule.mp (stableSymmetricProj R n n g).prop).1
          (γ.degree_sum_single_blocksFun _),
        ← Nat.Partition.ofComposition_ofFinsupp, γ.ofFinsupp_sum_single hφ]
    rw [key, key, h]
  · intro h
    obtain ⟨c, hc⟩ := (Function.factorsThrough_iff _).mp fun α β => h α β
    refine ⟨∑ μ, c μ • stableMsymm R μ,
      (stableMonomialQuasisymmetricBasis R n).ext_elem fun α => ?_⟩
    simp [hc, Finsupp.single_apply]

namespace SymmetricFunction

/-- **The symmetric functions among the quasisymmetric functions**: a quasisymmetric function is
in the image of `ι : Λ_R → QSym_R` exactly when its coordinates at `M_α` and `M_β` agree for any
two compositions `α` and `β` with the same multiset of parts. For example `M_(2,1)` is not in the
image over a nontrivial `R`, since its coordinates at `M_(2,1)` and `M_(1,2)` are `1` and `0`. -/
theorem mem_range_toQuasisymmetricFunction_iff {x : QuasisymmetricFunction R} :
    x ∈ (toQuasisymmetricFunction R).range ↔
      ∀ (n : ℕ) (α β : Composition n),
        Nat.Partition.ofComposition n α = Nat.Partition.ofComposition n β →
          (QuasisymmetricFunction.monomialBasis R).repr x ⟨n, α⟩ =
            (QuasisymmetricFunction.monomialBasis R).repr x ⟨n, β⟩ := by
  simp only [QuasisymmetricFunction.monomialBasis_repr_apply,
    ← mem_range_stableSymmetricToQuasisymmetric_iff]
  rw [AlgHom.mem_range, coe_toQuasisymmetricFunction, ← LinearMap.mem_range, DirectSum.range_lmap]
  simp [Submodule.mem_pi]

end SymmetricFunction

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
