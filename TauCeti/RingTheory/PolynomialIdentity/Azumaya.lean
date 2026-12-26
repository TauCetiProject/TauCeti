/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Azumaya.Defs
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.Algebra.CentralSimple.Degree
public import TauCeti.RingTheory.PolynomialIdentity.StandardPolynomial
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.Algebra.Azumaya.LocalSplitting
import TauCeti.Algebra.CentralSimple.Opposite
import TauCeti.Algebra.FreeAlgebra
import TauCeti.RingTheory.Flat.Annihilator
import TauCeti.RingTheory.PolynomialIdentity.AmitsurLevitzki

/-!
# The standard identity of an Azumaya algebra

By the Amitsur–Levitzki theorem the `d × d` matrices over a commutative ring satisfy the standard
polynomial `S_{2d}`. An Azumaya algebra `R` over a commutative ring `A` is a form of a matrix
algebra for the étale topology, and we deduce that it satisfies `S_{2d}` as soon as its rank is at
most `d²` at every prime of `A`
(`TauCeti.isPolynomialIdentity_standardPolynomial_of_isAzumaya`). The rank need not be constant.

Over a field this says that a finite-dimensional central simple algebra of degree `d` satisfies
`S_{2d}` (`TauCeti.isPolynomialIdentity_standardPolynomial_two_mul_deg`). For instance the
quaternions over `ℝ` satisfy `S_4`.

At a prime `p` where `R` has rank `e²`, some étale `A`-algebra `B` whose spectrum meets the fibre
over `p` satisfies `B ⊗[A] R ≃ M_e(B)`. So an evaluation of `S_{2d}` in `R` vanishes in `B ⊗[A] R`,
and an element of `R` which vanishes in this way near every maximal ideal is zero.
-/

public section

open FreeAlgebra
open scoped TensorProduct

universe u v

namespace TauCeti

/-- **Azumaya algebras satisfy the standard identity of matrices.** If the Azumaya algebra `R` over
the commutative ring `A` has rank at most `d²` at every prime of `A`, for instance constant rank
`d²`, then the standard polynomial `S_{2d}` is a polynomial identity of `R`. -/
theorem isPolynomialIdentity_standardPolynomial_of_isAzumaya {A : Type u} {R : Type v}
    [CommRing A] [Ring R] [Algebra A R] [IsAzumaya A R] {d : ℕ}
    (hrank : ∀ p : PrimeSpectrum A, Module.rankAtStalk R p ≤ d * d) :
    (standardPolynomial A (2 * d)).IsPolynomialIdentity R := by
  refine isPolynomialIdentity_iff.2 fun x ↦
    eq_zero_of_forall_exists_flat_one_tmul_eq_zero.{u} (R := A) fun P hP ↦ ?_
  let p : PrimeSpectrum A := ⟨P, hP.isPrime⟩
  obtain ⟨e, he⟩ := IsAzumaya.isSquare_rankAtStalk R p
  obtain ⟨B, _, _, _, hp, ⟨θ⟩⟩ := IsAzumaya.exists_etale_algEquiv_matrix_of_rankAtStalk_eq he
  have hed : e ≤ d := Nat.mul_self_le_mul_self_iff.1 (he ▸ hrank p)
  have hB : (standardPolynomial A (2 * d)).IsPolynomialIdentity (B ⊗[A] R) :=
    (θ.restrictScalars A).isPolynomialIdentity_iff.2
      (isPolynomialIdentity_standardPolynomial_of_two_mul_le (by simpa using hed))
  refine ⟨B, _, _, inferInstance, hp, ?_⟩
  rw [← Algebra.TensorProduct.includeRight_apply, hom_map_lift, hB.lift_eq_zero]

/-- A finite-dimensional central simple algebra of degree `d` over a field, that is, of dimension
`d²`, satisfies the standard polynomial `S_{2d}`. -/
theorem isPolynomialIdentity_standardPolynomial_two_mul_deg (K : Type u) (D : Type v) [Field K]
    [Ring D] [Algebra K D] [Algebra.IsCentral K D] [IsSimpleRing D] [FiniteDimensional K D] :
    (standardPolynomial K (2 * Algebra.deg K D)).IsPolynomialIdentity D := by
  have := IsSimpleRing.isAzumaya K D
  refine isPolynomialIdentity_standardPolynomial_of_isAzumaya fun p ↦ ?_
  rw [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id, ← sq, Algebra.deg_sq]

end TauCeti
