/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Fundamental
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Skew.Ribbon
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic
import TauCeti.RingTheory.NoncommSymmetricFunction.Pairing
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.InverseDescent
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Schur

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

Gessel's expansion identifies the coordinate of `ι(s_λ)` at `F_α` with the number of standard
tableaux of shape `λ` and descent composition `α`. Via Robinson–Schensted, the coordinate of
`ι(r_α)` at `F_β` counts permutations with inverse descent composition `α` and descent
composition `β`.

## Main results

* `TauCeti.SymmetricFunction.fundamentalBasis_repr_toQuasisymmetricFunction`: the coordinate of
  `ι(f)` at `F_α` is `⟨f, r_α⟩`, for `f` in `Λ_R`.
* `TauCeti.stableFundamentalQuasisymmetricBasis_repr_stableSymmetricToQuasisymmetric`: the same for
  `f` homogeneous of degree `n`, in the quasisymmetric functions of degree `n`.
* `TauCeti.stableSymmetricToQuasisymmetric_eq_sum_hallInner_smul_stableFundamentalQuasisymmetric`:
  `ι(f) = ∑_α ⟨f, r_α⟩ F_α` for `f` homogeneous of degree `n`.
* `TauCeti.SymmetricFunction.toQuasisymmetricFunction_eq_sum_hallInner`: the same expansion in
  the rings `Λ_R` and `QSym_R`.
* `Composition.toQuasisymmetricFunction_ribbonSchur`:
  `ι(r_α) = ∑_{σ : comp(σ⁻¹) = α} F_(comp σ)`.
* `Nat.Partition.hallInner_of_stableSchur_ribbonSchur`: `⟨s_λ, r_α⟩` counts standard
  tableaux of shape `λ` and descent composition `α`.

## References

* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984).
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356, §5.4,
  Corollary 5.4.3 and Theorem 5.4.10(b).
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.23, Corollaries 7.23.4 and 7.23.6.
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

open Finset _root_.DirectSum in
open Classical in
/-- **The fundamental expansion of a ribbon Schur function**: `ι(r_α)` is the sum of `F_(comp σ)`
over the permutations `σ` with `comp(σ⁻¹) = α`. -/
theorem _root_.Composition.toQuasisymmetricFunction_ribbonSchur {n : ℕ} (α : Composition n) :
    toQuasisymmetricFunction R (ribbonSchur R α) =
      ∑ σ ∈ univ.filter
          (fun σ : Equiv.Perm (Fin n) =>
            Composition.ofDescentSet n (descentSet ⇑σ⁻¹) = α),
        of _ n (stableFundamentalQuasisymmetric R
          (Composition.ofDescentSet n (descentSet σ))) := by
  rw [← of_ribbonSchur_apply α, toQuasisymmetricFunction_eq_sum_hallInner]
  have hcount (β : Composition n) :
      hallInner R (ribbonSchur R α) (ribbonSchur R β) =
        (#{σ : Equiv.Perm (Fin n) |
            Composition.ofDescentSet n (descentSet σ) = β ∧
              Composition.ofDescentSet n (descentSet ⇑σ⁻¹) = α} : R) := by
    rw [hallInner_comm, hallInner_ribbonSchur_eq_natCard_perm_descentSet_eq_and_inv_eq,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [of_ribbonSchur_apply, hcount, Nat.cast_smul_eq_nsmul]
  simpa only [Finset.filter_filter, and_comm] using
    (TauCeti.sum_card_filter_nsmul_eq_sum_comp
      (s := {σ : Equiv.Perm (Fin n) | Composition.ofDescentSet n (descentSet ⇑σ⁻¹) = α})
      (t := (univ : Finset (Composition n)))
      (g := fun σ => Composition.ofDescentSet n (descentSet σ))
      (fun _ _ => mem_univ _) fun β =>
        of (fun d => ↥(stableQuasisymmetricSubmodule R d)) n
          (stableFundamentalQuasisymmetric R β))

open Finset _root_.DirectSum in
open Classical in
/-- **The Hall inner product `⟨s_λ, r_α⟩` counts standard tableaux by descent composition**: for a
partition `λ` of `n` and a composition `α` of `n`, it is the number of standard Young tableaux of
shape `λ` whose descent composition is `α`. -/
theorem _root_.Nat.Partition.hallInner_of_stableSchur_ribbonSchur {n : ℕ} (μ : n.Partition)
    (α : Composition n) :
    hallInner R (of _ n (stableSchur R μ)) (ribbonSchur R α) =
      (#{T : StandardYoungTableau (YoungDiagram.ofPartition μ) |
          Composition.ofDescentSet n T.descents = α} : R) := by
  rw [← fundamentalBasis_repr_toQuasisymmetricFunction,
    Nat.Partition.toQuasisymmetricFunction_of_stableSchur]
  simp [Finsupp.single_apply, sum_boole, eq_comm]

end SymmetricFunction

end TauCeti
