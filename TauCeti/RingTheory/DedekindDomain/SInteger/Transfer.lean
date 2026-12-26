/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.LocallyFree.Transfer
public import TauCeti.RingTheory.DedekindDomain.SInteger.Inclusion
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Transfer.BaseChange

/-!
# The transfer on projective `K₀` of rings of `S`-integers

Let `R ⊆ B` be Dedekind domains with `B` integral over `R`, with fraction fields `K ⊆ L`, let `S` be
a set of height-one primes of `R`, and let `T` be the set of primes of `B` above `S`. When `𝒪_{L,T}`
is a finite `𝒪_{K,S}`-module, for instance when `L / K` is finite and separable, restriction of
scalars defines a transfer `K₀(𝒪_{L,T}) → K₀(𝒪_{K,S})`. In terms of the rank and the Steinitz class
it is

```text
(n, c) ↦ ([L : K] n, N(c) · st(𝒪_{L,T})ⁿ),
```

and it commutes with enlarging `S`, because the square of the four rings of integers is a pushout
(`IsDedekindDomain.isPushout_integer_primesAbove`). As for any finite torsion-free extension of
Dedekind domains, the hypotheses `hfin` and `hproj` that define the transfer follow from finiteness,
by `RingHom.finite_toModule_algebraMap` and `RingHom.projective_toModule_algebraMap`.

## Main results

* `IsDedekindDomain.rankSteinitz_finiteProjectiveModulesK0Restrict_integer`: the transfer in
  rank–Steinitz coordinates.
* `IsDedekindDomain.map_inclusion_finiteProjectiveModulesK0Restrict`: the transfer commutes with
  enlarging `S`.

## References

* C. A. Weibel, *The K-book: an introduction to algebraic K-theory*, Chapter II, Exercise 2.2, and
  Chapter V, 6.6.3–6.6.4.
-/

public section

open IsDedekindDomain.HeightOneSpectrum TauCeti TauCeti.FiniteProjectiveModules

universe u

namespace IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type u) [Field K] [Algebra R K]
  [IsFractionRing R K] {B : Type*} [CommRing B] [IsDedekindDomain B] [Algebra R B]
  [Algebra.IsIntegral R B] (L : Type u) [Field L] [Algebra B L] [IsFractionRing B L] [Algebra K L]
  [Algebra R L] [IsScalarTower R K L] [IsScalarTower R B L] {S S' : Set (HeightOneSpectrum R)}
  (hfin : letI := (algebraMap (S.integer K) ((primesAbove R B S).integer L)).toModule
    Module.Finite (S.integer K) ((primesAbove R B S).integer L))
  (hproj : letI := (algebraMap (S.integer K) ((primesAbove R B S).integer L)).toModule
    Module.Projective (S.integer K) ((primesAbove R B S).integer L))

/-- **The transfer for `S`-integers in rank–Steinitz coordinates.** Restriction of scalars
`K₀(𝒪_{L,T}) → K₀(𝒪_{K,S})` is `(n, c) ↦ ([L : K] n, N(c) · st(𝒪_{L,T})ⁿ)`, for every
integer `n`. -/
theorem rankSteinitz_finiteProjectiveModulesK0Restrict_integer
    [Module.Finite (S.integer K) ((primesAbove R B S).integer L)]
    (x : SplitK0.{u} (finiteProjectiveModules ((primesAbove R B S).integer L)).FullSubcategory) :
    rankSteinitz (S.integer K)
        ((algebraMap (S.integer K)
          ((primesAbove R B S).integer L)).finiteProjectiveModulesK0Restrict hfin hproj x) =
      ((Module.finrank K L : ℤ) * (rankSteinitz _ x).1,
        Additive.ofMul (ClassGroup.relNorm (S.integer K) (rankSteinitz _ x).2.toMul *
          Module.steinitzClass (S.integer K) ((primesAbove R B S).integer L) ^
            (rankSteinitz _ x).1)) := by
  rw [rankSteinitz_finiteProjectiveModulesK0Restrict, finrank_integer_primesAbove]

/-- **The transfer for `S`-integers commutes with enlarging `S`.** For `S ⊆ S'` with `T`, `T'` the
primes of `B` above them, transferring from `𝒪_{L,T}` to `𝒪_{K,S}` and then extending scalars to
`𝒪_{K,S'}` is extending scalars to `𝒪_{L,T'}` and then transferring to `𝒪_{K,S'}`. -/
theorem map_inclusion_finiteProjectiveModulesK0Restrict (h : S ⊆ S')
    (hfin' : letI := (algebraMap (S'.integer K) ((primesAbove R B S').integer L)).toModule
      Module.Finite (S'.integer K) ((primesAbove R B S').integer L))
    (hproj' : letI := (algebraMap (S'.integer K) ((primesAbove R B S').integer L)).toModule
      Module.Projective (S'.integer K) ((primesAbove R B S').integer L))
    (x : SplitK0.{u} (finiteProjectiveModules ((primesAbove R B S).integer L)).FullSubcategory) :
    SplitK0.map.{u, u} (Subalgebra.inclusion (Set.integer_mono K h) :
          S.integer K →+* S'.integer K).finiteProjectiveModulesExtendScalars
        ((algebraMap (S.integer K)
          ((primesAbove R B S).integer L)).finiteProjectiveModulesK0Restrict hfin hproj x) =
      (algebraMap (S'.integer K)
          ((primesAbove R B S').integer L)).finiteProjectiveModulesK0Restrict hfin' hproj'
        (SplitK0.map.{u, u} (Subalgebra.inclusion (Set.integer_mono L (primesAbove_mono R B h)) :
          (primesAbove R B S).integer L →+*
            (primesAbove R B S').integer L).finiteProjectiveModulesExtendScalars x) := by
  -- the inclusions as algebra structures
  let : Algebra (S.integer K) (S'.integer K) :=
    (Subalgebra.inclusion (Set.integer_mono K h)).toAlgebra
  let : Algebra ((primesAbove R B S).integer L) ((primesAbove R B S').integer L) :=
    (Subalgebra.inclusion (Set.integer_mono L (primesAbove_mono R B h))).toAlgebra
  let : Algebra (S.integer K) ((primesAbove R B S').integer L) :=
    ((algebraMap (S'.integer K) ((primesAbove R B S').integer L)).comp
      (algebraMap (S.integer K) (S'.integer K))).toAlgebra
  have : IsScalarTower R (S.integer K) (S'.integer K) := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (S.integer K) (S'.integer K) ((primesAbove R B S').integer L) :=
    .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (S.integer K) ((primesAbove R B S).integer L)
      ((primesAbove R B S').integer L) :=
    .of_algebraMap_eq' (algebraMap_integer_primesAbove_comp_inclusion K L h)
  have := isPushout_integer_primesAbove K L (B := B) (S := S) (S' := S')
  exact RingHom.map_extendScalars_finiteProjectiveModulesK0Restrict _ _ hfin hproj hfin' hproj' x

end IsDedekindDomain
