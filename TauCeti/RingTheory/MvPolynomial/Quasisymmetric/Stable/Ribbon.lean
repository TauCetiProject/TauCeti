/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Schur
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.SkewSchur
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.InverseDescent
import TauCeti.RingTheory.NoncommSymmetricFunction.Pairing

/-!
# The fundamental coordinates of a symmetric function are ribbon coefficients

Let `R` be a commutative ring and `ι : Λ_R → QSym_R` the inclusion of the symmetric functions into
the quasisymmetric functions. The coordinate of `ι(f)` at the fundamental quasisymmetric function
`F_α` is the Hall inner product `⟨f, r_α⟩` of `f` with the ribbon Schur function of the composition
`α`. So for `f` homogeneous of degree `n`,

`ι(f) = ∑_α ⟨f, r_α⟩ F_α`,

the sum over all compositions `α` of `n`. For example `ι(h_2) = F_(2)`, since `r_(2) = h_2` and
`r_(1,1) = e_2` have inner products `1` and `0` with `h_2`.

This is the adjunction `⟨π(a), f⟩ = ⟨a, ι(f)⟩` between `ι` and the projection `π : NSym → Λ_R` of
the noncommutative symmetric functions, read at the ribbon basis `R_α` of `NSym`, which is dual to
the `F_α` and is sent to the `r_α`.

For `f` a skew Schur function the same coordinates count standard skew tableaux by descent
composition (`TauCeti.SymmetricFunction.fundamentalBasis_repr_toQuasisymmetricFunction_skewSchur`),
so `⟨s_(λ/μ), r_α⟩` is the number of standard tableaux of shape `λ/μ` with descent composition `α`.
For `f = r_α` they are the numbers `⟨r_α, r_β⟩`, which count the permutations `σ` by the descent
compositions `α` of `σ⁻¹` and `β` of `σ`. Writing `comp(σ)` for the descent composition of `σ`, this
is the expansion

`ι(r_α) = ∑_(σ : comp(σ⁻¹) = α) F_(comp(σ))`.

For example the permutations of three letters with `comp(σ⁻¹) = (2, 1)` are `0 2 1` and `2 0 1`, so
`ι(r_(2,1)) = F_(2,1) + F_(1,2)`.

## Main results

* `TauCeti.SymmetricFunction.fundamentalBasis_repr_toQuasisymmetricFunction`: the coordinate of
  `ι(f)` at `F_α` is `⟨f, r_α⟩`, for `f` in `Λ_R`.
* `TauCeti.stableFundamentalQuasisymmetricBasis_repr_stableSymmetricToQuasisymmetric`: the same for
  `f` homogeneous of degree `n`, in the quasisymmetric functions of degree `n`.
* `TauCeti.stableSymmetricToQuasisymmetric_eq_sum_hallInner_smul_stableFundamentalQuasisymmetric`:
  `ι(f) = ∑_α ⟨f, r_α⟩ F_α` for `f` homogeneous of degree `n`, and
  `TauCeti.SymmetricFunction.toQuasisymmetricFunction_of_eq_sum_hallInner_smul`, the same expansion
  in the ring of quasisymmetric functions.
* `YoungDiagram.hallInner_skewSchur_ribbonSchur`,
  `Nat.Partition.hallInner_of_stableSchur_ribbonSchur`: the Hall inner products of the skew Schur
  functions and of the Schur functions with `r_α` count the standard tableaux with descent
  composition `α`.
* `Composition.toQuasisymmetricFunction_ribbonSchur`:
  `ι(r_α) = ∑_(σ : comp(σ⁻¹) = α) F_(comp(σ))`.

## References

* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356, §5.4,
  Corollary 5.4.3 and Theorem 5.4.10(b).
* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984).
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.23, Corollary 7.23.4 (the expansion of
  `ι(r_α)`) and Corollary 7.23.6 (the expansion of `ι(f)`).
* C. Defant, *Enumerative Combinatorics* (AxiomMath/EnumerativeCombinatorics, Apache-2.0),
  `EnumerativeCombinatorics/SymmetricFunction/QuasiSymmetric/BorderStripSchur.lean` at commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`: the expansion of `ι(f)` is the statement
  `EnumerativeCombinatorics.eq_sum_hallInner_borderStrip_smul_fundamentalQSym`, proved there over
  `ℚ` through the Cauchy identity. The expansion of `ι(r_α)` is
  `EnumerativeCombinatorics.skewSchurFun_borderStrip`, proved there from the linear extensions of
  the ribbon and here from the values `⟨r_α, r_β⟩`.
-/

public section

namespace TauCeti

variable {R : Type*} [CommRing R] {n : ℕ}

namespace SymmetricFunction

/-- **The fundamental coordinates of a symmetric function are its inner products with the ribbon
Schur functions**: for a composition `α` of `n`, the coordinate of `ι(f)` at `F_α` is `⟨f, r_α⟩`. It
is not a `simp` lemma, since `simp` first reduces the coordinate to the component of `f` of degree
`n`, where `TauCeti.stableFundamentalQuasisymmetricBasis_repr_stableSymmetricToQuasisymmetric`
applies. -/
theorem fundamentalBasis_repr_toQuasisymmetricFunction (f : SymmetricFunction R)
    (α : Composition n) :
    (QuasisymmetricFunction.fundamentalBasis R).repr (toQuasisymmetricFunction R f) ⟨n, α⟩ =
      hallInner R f (ribbonSchur R α) := by
  rw [hallInner_comm, ← NoncommSymmetricFunction.toSymmetricFunction_ribbon,
    NoncommSymmetricFunction.hallInner_toSymmetricFunction,
    NoncommSymmetricFunction.pairing_ribbon]

end SymmetricFunction

/-- **The fundamental coordinates of a symmetric function of degree `n`**: the coordinate of `ι(f)`
at `F_α` is the Hall inner product `⟨f, r_α⟩` with the ribbon Schur function of `α`. -/
@[simp]
theorem stableFundamentalQuasisymmetricBasis_repr_stableSymmetricToQuasisymmetric
    (f : stableSymmetricSubmodule R n) (α : Composition n) :
    (stableFundamentalQuasisymmetricBasis R n).repr (stableSymmetricToQuasisymmetric R n f) α =
      SymmetricFunction.hallInner R (DirectSum.of _ n f) (SymmetricFunction.ribbonSchur R α) := by
  simp [← SymmetricFunction.fundamentalBasis_repr_toQuasisymmetricFunction]

/-- **The ribbon expansion of a symmetric function**: for `f` of degree `n`,
`ι(f) = ∑_α ⟨f, r_α⟩ F_α`, the sum over all compositions `α` of `n`. -/
theorem stableSymmetricToQuasisymmetric_eq_sum_hallInner_smul_stableFundamentalQuasisymmetric
    (f : stableSymmetricSubmodule R n) :
    stableSymmetricToQuasisymmetric R n f =
      ∑ α : Composition n,
        SymmetricFunction.hallInner R (DirectSum.of _ n f) (SymmetricFunction.ribbonSchur R α) •
          stableFundamentalQuasisymmetric R α := by
  simpa using ((stableFundamentalQuasisymmetricBasis R n).sum_repr
    (stableSymmetricToQuasisymmetric R n f)).symm

namespace SymmetricFunction

/-- **The ribbon expansion of a symmetric function, in the ring of quasisymmetric functions**: for
`f` of degree `n`, the image `ι(f)` is `∑_α ⟨f, r_α⟩ F_α`, the sum over all compositions `α` of
`n`. -/
theorem toQuasisymmetricFunction_of_eq_sum_hallInner_smul (f : stableSymmetricSubmodule R n) :
    toQuasisymmetricFunction R (DirectSum.of _ n f) =
      ∑ α : Composition n, hallInner R (DirectSum.of _ n f) (ribbonSchur R α) •
        DirectSum.of _ n (stableFundamentalQuasisymmetric R α) := by
  rw [toQuasisymmetricFunction_of,
    stableSymmetricToQuasisymmetric_eq_sum_hallInner_smul_stableFundamentalQuasisymmetric]
  simp only [map_sum, DirectSum.of_smul]

/-- **The ribbon expansion of a ribbon Schur function**: for a composition `α` of `n`, the image
`ι(r_α)` is `∑_β ⟨r_α, r_β⟩ F_β`, the sum over all compositions `β` of `n`. -/
theorem _root_.Composition.toQuasisymmetricFunction_ribbonSchur_eq_sum_hallInner_smul
    (α : Composition n) :
    toQuasisymmetricFunction R (ribbonSchur R α) =
      ∑ β : Composition n, hallInner R (ribbonSchur R α) (ribbonSchur R β) •
        DirectSum.of _ n (stableFundamentalQuasisymmetric R β) := by
  rw [← of_ribbonSchur_apply α, toQuasisymmetricFunction_of_eq_sum_hallInner_smul]

/-! ### Ribbon coefficients that count tableaux and permutations -/

open Finset

/-- **The ribbon coefficients of a skew Schur function count standard tableaux**: for Young diagrams
`μ` and `λ` and a composition `α` of `|λ| - |μ|`, the Hall inner product `⟨s_(λ/μ), r_α⟩` is the
number, cast to the coefficient ring `R`, of standard tableaux of shape `λ/μ` with descent
composition `α`. -/
theorem _root_.YoungDiagram.hallInner_skewSchur_ribbonSchur (inner outer : YoungDiagram)
    (α : Composition (outer.card - inner.card)) :
    hallInner R (skewSchur R inner outer) (ribbonSchur R α) =
      #{T : SkewStandardYoungTableau inner outer | T.descentComposition = α} := by
  rw [← fundamentalBasis_repr_toQuasisymmetricFunction,
    fundamentalBasis_repr_toQuasisymmetricFunction_skewSchur]

/-- **The ribbon coefficients of a Schur function count standard tableaux**: for a partition `ν` and
a composition `α` of `n`, the Hall inner product `⟨s_ν, r_α⟩` is the number, cast to the coefficient
ring `R`, of standard Young tableaux of shape `ν` with descent composition `α`. -/
theorem _root_.Nat.Partition.hallInner_of_stableSchur_ribbonSchur (ν : n.Partition)
    (α : Composition n) :
    hallInner R (DirectSum.of _ n (stableSchur R ν)) (ribbonSchur R α) =
      #{T : StandardYoungTableau (YoungDiagram.ofPartition ν) |
        Composition.ofDescentSet n T.descents = α} := by
  rw [← fundamentalBasis_repr_toQuasisymmetricFunction,
    ν.toQuasisymmetricFunction_of_stableSchur]
  simp [← stableFundamentalQuasisymmetricBasis_apply, Finsupp.single_apply, eq_comm (a := α)]

/-- **The fundamental expansion of a ribbon Schur function**: for a composition `α` of `n`, the
image `ι(r_α)` is the sum of the fundamental quasisymmetric functions of the descent compositions of
the permutations `σ` of `Fin n` for which `σ⁻¹` has descent composition `α`. -/
theorem _root_.Composition.toQuasisymmetricFunction_ribbonSchur (α : Composition n) :
    toQuasisymmetricFunction R (ribbonSchur R α) =
      ∑ σ ∈ {σ : Equiv.Perm (Fin n) | Composition.ofDescentSet n (descentSet ⇑σ⁻¹) = α},
        DirectSum.of _ n
          (stableFundamentalQuasisymmetric R (Composition.ofDescentSet n (descentSet σ))) := by
  rw [α.toQuasisymmetricFunction_ribbonSchur_eq_sum_hallInner_smul,
    ← sum_fiberwise' _ (fun σ : Equiv.Perm (Fin n) => Composition.ofDescentSet n (descentSet σ))
      fun β => DirectSum.of (fun i => stableQuasisymmetricSubmodule R i) n
        (stableFundamentalQuasisymmetric R β)]
  refine sum_congr rfl fun β _ => ?_
  rw [hallInner_comm, hallInner_ribbonSchur_eq_natCard_perm_descentSet_eq_and_inv_eq,
    Nat.cast_smul_eq_nsmul, sum_const, filter_filter, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  simp only [and_comm]

end SymmetricFunction

end TauCeti
