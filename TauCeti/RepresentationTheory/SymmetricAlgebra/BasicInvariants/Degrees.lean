/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.RepresentationTheory.SymmetricAlgebra.BasicInvariants.Basic
public import TauCeti.RingTheory.GradedAlgebra.Quotient
public import TauCeti.RingTheory.GradedAlgebra.Subalgebra
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import TauCeti.RepresentationTheory.SymmetricAlgebra.Degrees
import TauCeti.RingTheory.GradedAlgebra.Cotangent

/-!
# The degrees of a system of basic invariants

Let `f` be a system of basic invariants of degrees `d` of a representation `ρ` of `G`, and let `A`
be the invariant algebra. Over a field, the number of basic invariants is the Krull dimension of
`A`; for a finite group acting on a finite-dimensional space `V` and the invariant polynomial
functions on `V`, it is `dim V`. Over a nontrivial coefficient ring, if the system is finite, the
Hilbert series of `A` is `∏ᵢ (1 - t ^ d i)⁻¹`.

Over a nontrivial coefficient ring any two finite systems have the same multiset of degrees. Let
`A₊` be the ideal of invariants with zero constant term. For `n ≠ 0`, the classes of the `f i` with
`d i = n` are a basis of the degree-`n` part of `A₊ ⧸ A₊²`, the image in `A ⧸ A₊²` of the invariants
of degree `n`. So if finitely many `i` have `d i = n`, their number is the rank of this part, in
whose definition `f` does not occur; and no `d i` is zero
(`Representation.IsBasicInvariants.degree_pos`).

## Main results

* `Representation.IsBasicInvariants.ringKrullDim_eq_add_card` and
  `Representation.IsBasicInvariants.ringKrullDim_eq`: the Krull dimension of the invariant algebra
  over a Noetherian ring, and over a field.
* `Representation.IsBasicInvariants.natCard_eq_finrank` and
  `Representation.IsBasicInvariants.natCard_eq_finrank_of_dual`: for a finite group acting on a
  vector space, `Nat.card` of the index type is the `finrank` of the space. For a finite-dimensional
  space this says that the number of basic invariants is its dimension.
* `Representation.IsBasicInvariants.mk_finrank_mul_prod_one_sub_X_pow`: the Hilbert series of the
  invariant algebra, for a finite system of basic invariants.
* `Representation.IsBasicInvariants.natCard_subtype_eq_finrank_quotientPiece`: the number of basic
  invariants of degree `n`, in terms of `A₊ ⧸ A₊²`; if there are infinitely many, both sides of the
  equality are `0`.
* `Representation.IsBasicInvariants.map_univ_eq`: over a nontrivial ring, two finite systems of
  basic invariants have the same multiset of degrees.

## References

* T. A. Springer, *Regular elements of finite reflection groups*, Invent. Math. 25 (1974),
  Proposition 2.3, for the degrees not depending on the system.
-/

public section

open TauCeti.SymmetricAlgebra TauCeti.GradedAlgebra

namespace Representation

namespace IsBasicInvariants

variable {R K G M V ι κ : Type*}

/-- **The Krull dimension of the invariant algebra.** Over a Noetherian commutative ring `R`, a
system of basic invariants indexed by `ι` makes the Krull dimension of the invariant algebra that of
`R` plus the cardinality of `ι`. -/
theorem ringKrullDim_eq_add_card [CommRing R] [IsNoetherianRing R] [Monoid G] [AddCommMonoid M]
    [Module R M] {ρ : Representation R G M} {f : ι → ρ.symmetricAlgebraInvariants} {d : ι → ℕ}
    (h : ρ.IsBasicInvariants f d) :
    ringKrullDim ρ.symmetricAlgebraInvariants = ringKrullDim R + ENat.card ι := by
  rw [← ringKrullDim_eq_of_ringEquiv h.aevalEquiv.toRingEquiv,
    MvPolynomial.ringKrullDim_of_isNoetherianRing]

/-- **Over a field, the Krull dimension of the invariant algebra is the number of basic
invariants.** -/
theorem ringKrullDim_eq [Field K] [Monoid G] [AddCommMonoid M] [Module K M]
    {ρ : Representation K G M} {f : ι → ρ.symmetricAlgebraInvariants} {d : ι → ℕ}
    (h : ρ.IsBasicInvariants f d) :
    ringKrullDim ρ.symmetricAlgebraInvariants = ENat.card ι := by
  rw [h.ringKrullDim_eq_add_card, ringKrullDim_eq_zero_of_field, zero_add]

/-- For a finite group acting on a vector space `M`, the index type `ι` of a system of basic
invariants of `Sym M` satisfies `Nat.card ι = finrank M`. So for finite-dimensional `M` the system
has `dim M` members; for infinite-dimensional `M` both sides are `0`. -/
theorem natCard_eq_finrank [Field K] [Group G] [Finite G] [AddCommGroup M] [Module K M]
    {ρ : Representation K G M} {f : ι → ρ.symmetricAlgebraInvariants} {d : ι → ℕ}
    (h : ρ.IsBasicInvariants f d) : Nat.card ι = Module.finrank K M :=
  ρ.card_eq_finrank_of_bijective_aeval_symmetricAlgebraInvariants h.bijective_aeval

/-- **The number of basic invariants is the dimension of a finite-dimensional space.** For a finite
group acting on a vector space `V`, the index type `ι` of a system of basic invariants of the
polynomial functions on `V` satisfies `Nat.card ι = finrank V`. So for finite-dimensional `V` the
system has `dim V` members. For infinite-dimensional `V` both sides are `0`, and the system can have
more than `dim V` members. -/
theorem natCard_eq_finrank_of_dual [Field K] [Group G] [Finite G] [AddCommGroup V] [Module K V]
    {ρ : Representation K G V} {f : ι → ρ.dual.symmetricAlgebraInvariants} {d : ι → ℕ}
    (h : ρ.dual.IsBasicInvariants f d) : Nat.card ι = Module.finrank K V := by
  rw [h.natCard_eq_finrank, Subspace.dual_finrank_eq]

variable [CommRing R] [Nontrivial R] [Monoid G] [AddCommMonoid M] [Module R M]
  {ρ : Representation R G M} {f : ι → ρ.symmetricAlgebraInvariants} {d : ι → ℕ}

/-- **The Hilbert series of the invariant algebra** is `∏ᵢ (1 - t ^ d i)⁻¹` for a finite system of
basic invariants of degrees `d`: the series `∑ₙ dim (Sym(M)^G ∩ Symⁿ M) tⁿ`, with coefficients cast
into any commutative ring `S`, is the inverse of `∏ᵢ (1 - t ^ d i)`. -/
theorem mk_finrank_mul_prod_one_sub_X_pow [Fintype ι] (S : Type*) [CommRing S]
    (h : ρ.IsBasicInvariants f d) :
    PowerSeries.mk (fun n ↦ (Module.finrank R
        ↥(Subalgebra.toSubmodule ρ.symmetricAlgebraInvariants ⊓ homogeneousSubmodule R M n) : S)) *
      ∏ i, (1 - PowerSeries.X ^ d i) = 1 :=
  ρ.mk_finrank_symmetricAlgebraInvariants_inf_homogeneousSubmodule_mul_prod_one_sub_X_pow S
    h.homogeneous h.bijective_aeval

/-- **The degrees of basic invariants, read off from `A₊ ⧸ A₊²`.** Let `A₊` be the ideal of
invariants with zero constant term. For `n ≠ 0`, the number of basic invariants of degree `n` is
the rank of the degree-`n` part of `A₊ ⧸ A₊²`, that is, of the image in `A ⧸ A₊²` of the invariants
homogeneous of degree `n`. When there are infinitely many basic invariants of degree `n`, both sides
are `0`. -/
theorem natCard_subtype_eq_finrank_quotientPiece (h : ρ.IsBasicInvariants f d) {n : ℕ}
    (hn : n ≠ 0) :
    Nat.card {i // d i = n} = Module.finrank R
      (quotientPiece (ρ.symmetricAlgebraInvariants.grading (homogeneousSubmodule R M))
        ((HomogeneousIdeal.irrelevant (homogeneousSubmodule R M)).toIdeal.under
          ρ.symmetricAlgebraInvariants ^ 2) n) := by
  let := Subalgebra.gradedAlgebra ρ.isHomogeneous_symmetricAlgebraInvariants
  rw [← Subalgebra.toIdeal_irrelevant_grading]
  exact (finrank_quotientPiece_irrelevant_sq_eq_natCard _
    (fun i ↦ (Subalgebra.mem_grading_iff _ _).2 (h.homogeneous i)) h.bijective_aeval
    (fun i ↦ (h.degree_pos i).ne') hn).symm

/-- **The degrees of basic invariants are intrinsic** over a nontrivial ring: two finite systems of
basic invariants of the same representation have the same multiset of degrees. -/
theorem map_univ_eq [Fintype ι] [Fintype κ] (h : ρ.IsBasicInvariants f d)
    {f' : κ → ρ.symmetricAlgebraInvariants} {d' : κ → ℕ} (h' : ρ.IsBasicInvariants f' d') :
    Finset.univ.val.map d = Finset.univ.val.map d' :=
  ρ.map_univ_eq_of_bijective_aeval_symmetricAlgebraInvariants h.homogeneous h.bijective_aeval
    h'.homogeneous h'.bijective_aeval

end IsBasicInvariants

end Representation
