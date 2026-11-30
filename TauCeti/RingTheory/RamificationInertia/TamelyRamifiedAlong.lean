/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RamificationInertia.Ramification
public import TauCeti.RingTheory.RamificationInertia.Unramified

/-!
# Algebras unramified or tamely ramified along a principal divisor

Let `S` be an `R`-algebra and `a ∈ R`. The primes `Q` of `S` that are minimal over `aS` and lie
over a prime `P` minimal over `aR` are the generic points of the components of the preimage of
the divisor `V(a)` that dominate a component of `V(a)`. Following the affine form of Stacks,
Section 58.31, we say that `S` is

* *unramified along `a`* (`TauCeti.Algebra.IsUnramifiedAlong R S a`) if at every such `Q` the
  ramification index of `Q` over `R` is one and the residue field extension `κ(Q) / κ(P)` is
  separable;
* *tamely ramified along `a`* (`TauCeti.Algebra.IsTamelyRamifiedAlong R S a`) if at every such
  `Q` the residue field extension is separable and the ramification index is invertible in
  `κ(P)`.

Ramification indices are Mathlib's `Ideal.ramificationIdx`, the length of `S_Q / P S_Q`. In the
situation of Stacks, where `R` is Noetherian, `a` is a nonzerodivisor with `R / aR` reduced and `S`
is the normalization of `R` in a finite étale `R_a`-algebra, the local rings `R_P` and `S_Q` are
discrete valuation rings and these are Stacks' conditions at the codimension-one points of `V(a)`.
The definitions carry none of these hypotheses.

## Main results

* `TauCeti.Algebra.IsUnramifiedAlong.isTamelyRamifiedAlong`: unramified algebras are tamely
  ramified.
* `TauCeti.Algebra.isUnramifiedAlong_iff_isUnramifiedAt`: for `S` essentially of finite type, `S`
  is unramified along `a` iff it is unramified over `R` at every such prime `Q`.

## References

* [Stacks Project, Section 58.31](https://stacks.math.columbia.edu/tag/0BSE).
-/

public section

namespace TauCeti.Algebra

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] (a : R)

/-- `S` is **unramified along `a`**: every prime `Q` of `S` minimal over `aS` and lying over a
prime `P` minimal over `aR` has ramification index one over `R` and separable residue field
extension `κ(Q) / κ(P)`. This is the affine form, along the principal divisor `V(a)`, of Stacks'
notion of a cover unramified in codimension one. -/
def IsUnramifiedAlong : Prop :=
  ∀ (Q : Ideal S) [Q.IsPrime], Q ∈ (Ideal.span {algebraMap R S a}).minimalPrimes →
    Q.under R ∈ (Ideal.span {a}).minimalPrimes →
      Q.ramificationIdx R = 1 ∧
        letI := Localization.AtPrime.algebraOfLiesOver (Q.under R) Q
        Algebra.IsSeparable (Q.under R).ResidueField Q.ResidueField

/-- `S` is **tamely ramified along `a`**: every prime `Q` of `S` minimal over `aS` and lying over
a prime `P` minimal over `aR` has separable residue field extension `κ(Q) / κ(P)` and a
ramification index over `R` invertible in `κ(P)`. This is the affine form, along the principal
divisor `V(a)`, of Stacks' notion of a cover tamely ramified in codimension one. -/
def IsTamelyRamifiedAlong : Prop :=
  ∀ (Q : Ideal S) [Q.IsPrime], Q ∈ (Ideal.span {algebraMap R S a}).minimalPrimes →
    Q.under R ∈ (Ideal.span {a}).minimalPrimes →
      (letI := Localization.AtPrime.algebraOfLiesOver (Q.under R) Q;
        Algebra.IsSeparable (Q.under R).ResidueField Q.ResidueField) ∧
        IsUnit ((Q.ramificationIdx R : ℕ) : (Q.under R).ResidueField)

variable {R S a}

/-- Unfolds `IsUnramifiedAlong` to its defining condition on primes. -/
theorem isUnramifiedAlong_def :
    IsUnramifiedAlong R S a ↔
      ∀ (Q : Ideal S) [Q.IsPrime], Q ∈ (Ideal.span {algebraMap R S a}).minimalPrimes →
        Q.under R ∈ (Ideal.span {a}).minimalPrimes →
          Q.ramificationIdx R = 1 ∧
            letI := Localization.AtPrime.algebraOfLiesOver (Q.under R) Q
            Algebra.IsSeparable (Q.under R).ResidueField Q.ResidueField :=
  Iff.rfl

/-- Unfolds `IsTamelyRamifiedAlong` to its defining condition on primes. -/
theorem isTamelyRamifiedAlong_def :
    IsTamelyRamifiedAlong R S a ↔
      ∀ (Q : Ideal S) [Q.IsPrime], Q ∈ (Ideal.span {algebraMap R S a}).minimalPrimes →
        Q.under R ∈ (Ideal.span {a}).minimalPrimes →
          (letI := Localization.AtPrime.algebraOfLiesOver (Q.under R) Q;
            Algebra.IsSeparable (Q.under R).ResidueField Q.ResidueField) ∧
            IsUnit ((Q.ramificationIdx R : ℕ) : (Q.under R).ResidueField) :=
  Iff.rfl

/-- Any algebra structure between the localizations compatible with that of `R` is the one given by
`Localization.AtPrime.algebraOfLiesOver`, used in the definitions. -/
private theorem algebra_eq_algebraOfLiesOver (Q : Ideal S) [Q.IsPrime]
    [alg : Algebra (Localization.AtPrime (Q.under R)) (Localization.AtPrime Q)]
    [IsScalarTower R (Localization.AtPrime (Q.under R)) (Localization.AtPrime Q)] :
    Localization.AtPrime.algebraOfLiesOver (Q.under R) Q = alg :=
  Algebra.algebra_ext _ _ <| RingHom.ext_iff.mp (Localization.AtPrime.algebraMap_eq _ Q).symm

section Elim

variable (Q : Ideal S) [Q.IsPrime] (hQ : Q ∈ (Ideal.span {algebraMap R S a}).minimalPrimes)
  (hP : Q.under R ∈ (Ideal.span {a}).minimalPrimes)
include hQ hP

/-- Along an unramified divisor, the relevant primes have ramification index one. -/
theorem IsUnramifiedAlong.ramificationIdx_eq_one (h : IsUnramifiedAlong R S a) :
    Q.ramificationIdx R = 1 :=
  (h Q hQ hP).1

/-- Along an unramified divisor, the relevant primes have separable residue field extensions, for
any algebra structure between the localizations compatible with that of `R`. -/
theorem IsUnramifiedAlong.isSeparable (h : IsUnramifiedAlong R S a)
    [Algebra (Localization.AtPrime (Q.under R)) (Localization.AtPrime Q)]
    [IsScalarTower R (Localization.AtPrime (Q.under R)) (Localization.AtPrime Q)] :
    Algebra.IsSeparable (Q.under R).ResidueField Q.ResidueField :=
  algebra_eq_algebraOfLiesOver (R := R) Q ▸ (h Q hQ hP).2

/-- Along a tamely ramified divisor, the relevant primes have separable residue field extensions,
for any algebra structure between the localizations compatible with that of `R`. -/
theorem IsTamelyRamifiedAlong.isSeparable (h : IsTamelyRamifiedAlong R S a)
    [Algebra (Localization.AtPrime (Q.under R)) (Localization.AtPrime Q)]
    [IsScalarTower R (Localization.AtPrime (Q.under R)) (Localization.AtPrime Q)] :
    Algebra.IsSeparable (Q.under R).ResidueField Q.ResidueField :=
  algebra_eq_algebraOfLiesOver (R := R) Q ▸ (h Q hQ hP).1

/-- Along a tamely ramified divisor, the relevant primes have ramification indices invertible in
the residue field below. -/
theorem IsTamelyRamifiedAlong.isUnit_ramificationIdx (h : IsTamelyRamifiedAlong R S a) :
    IsUnit ((Q.ramificationIdx R : ℕ) : (Q.under R).ResidueField) :=
  (h Q hQ hP).2

end Elim

/-- An algebra unramified along `a` is tamely ramified along `a`. -/
theorem IsUnramifiedAlong.isTamelyRamifiedAlong (h : IsUnramifiedAlong R S a) :
    IsTamelyRamifiedAlong R S a := fun Q _ hQ hP ↦
  ⟨(h Q hQ hP).2, by rw [(h Q hQ hP).1, Nat.cast_one]; exact isUnit_one⟩

/-- For `S` essentially of finite type over `R`, `S` is unramified along `a` iff it is unramified
over `R` at every prime minimal over `aS` lying over a prime minimal over `aR`. -/
theorem isUnramifiedAlong_iff_isUnramifiedAt [Algebra.EssFiniteType R S] :
    IsUnramifiedAlong R S a ↔
      ∀ (Q : Ideal S) [Q.IsPrime], Q ∈ (Ideal.span {algebraMap R S a}).minimalPrimes →
        Q.under R ∈ (Ideal.span {a}).minimalPrimes → Algebra.IsUnramifiedAt R Q := by
  simp only [isUnramifiedAlong_def,
    Ideal.isUnramifiedAt_iff_ramificationIdx_eq_one_and_isSeparable_residueField]

end TauCeti.Algebra
