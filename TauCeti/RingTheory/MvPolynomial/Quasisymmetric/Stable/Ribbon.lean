/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Fundamental
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Skew.Ribbon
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
composition (`TauCeti.SymmetricFunction.fundamentalBasis_repr_toQuasisymmetricFunction_skewSchur`).

## Main results

* `TauCeti.SymmetricFunction.fundamentalBasis_repr_toQuasisymmetricFunction`: the coordinate of
  `ι(f)` at `F_α` is `⟨f, r_α⟩`, for `f` in `Λ_R`.
* `TauCeti.stableFundamentalQuasisymmetricBasis_repr_stableSymmetricToQuasisymmetric`: the same for
  `f` homogeneous of degree `n`, in the quasisymmetric functions of degree `n`.
* `TauCeti.stableSymmetricToQuasisymmetric_eq_sum_hallInner_smul_stableFundamentalQuasisymmetric`:
  `ι(f) = ∑_α ⟨f, r_α⟩ F_α` for `f` homogeneous of degree `n`.
* `TauCeti.SymmetricFunction.toQuasisymmetricFunction_eq_sum_hallInner`: the same expansion in
  the rings `Λ_R` and `QSym_R`.

## References

* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356, §5.4,
  Corollary 5.4.3 and Theorem 5.4.10(b).
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.23, Corollary 7.23.6.
* C. Defant, *Enumerative Combinatorics* (AxiomMath/EnumerativeCombinatorics, Apache-2.0),
  `EnumerativeCombinatorics/SymmetricFunction/QuasiSymmetric/BorderStripSchur.lean` at commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`: the expansion of `ι(f)` is the statement
  `EnumerativeCombinatorics.eq_sum_hallInner_borderStrip_smul_fundamentalQSym`, proved there over
  `ℚ` through the Cauchy identity.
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

/-- **The fundamental expansion of a homogeneous symmetric function**: for `f` of degree `n`,
`ι(f) = ∑_α ⟨f, r_α⟩ F_α` in the ring of quasisymmetric functions. -/
theorem toQuasisymmetricFunction_eq_sum_hallInner (f : stableSymmetricSubmodule R n) :
    toQuasisymmetricFunction R (DirectSum.of _ n f) =
      ∑ α : Composition n, hallInner R (DirectSum.of _ n f) (ribbonSchur R α) •
        DirectSum.of _ n (stableFundamentalQuasisymmetric R α) := by
  rw [toQuasisymmetricFunction_of,
    stableSymmetricToQuasisymmetric_eq_sum_hallInner_smul_stableFundamentalQuasisymmetric, map_sum]
  simp only [DirectSum.of_smul]

end SymmetricFunction

end TauCeti
