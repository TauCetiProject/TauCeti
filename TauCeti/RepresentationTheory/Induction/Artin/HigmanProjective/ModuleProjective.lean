/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.Artin.HigmanProjective
public import TauCeti.RepresentationTheory.NormSplit.Higman

/-!
# Multiplicative functions that are trivial on modules projective over `𝔽_ℓ[Δ]`

Let `Δ` be a finite group, `z` a central element of `Δ`, `ℓ` a prime and `R` a ring, and consider
the finite `R[Δ]`-modules killed by `ℓ` on which `z` fixes no nonzero vector. An `R[Δ]`-module `P`
killed by `ℓ` is a module over `𝔽_ℓ[Δ]`, `𝔽_ℓ = ZMod ℓ`, through the action of `Δ` alone, and `P`
is *projective over `𝔽_ℓ[Δ]`* if this module is projective. This forgets the action of `R`.

`TauCeti.eq_one_of_multiplicative_of_eq_one_of_higman` proves that a function `φ` on these
modules with values in `ℚ≥0`, multiplicative in short exact sequences, is identically `1` once it is
`1` on the modules that satisfy Higman's criterion. This file states the same conclusion under the
hypothesis that `φ` is `1` on the modules that are projective over `𝔽_ℓ[Δ]`. A module that
satisfies Higman's criterion is projective over `𝔽_ℓ[Δ]`
(`TauCeti.isHigmanProjective_iff_moduleProjective_of_smul_eq`), so the hypothesis here implies the
one there.

Projectivity over `𝔽_ℓ[Δ]` is asked of every `ZMod ℓ[Δ]`-module structure on `P` in which `Δ` acts
as in the `R[Δ]`-module structure; there is at most one, and
`TauCeti.zmodGroupAlgebraModule` constructs it on a module killed by `ℓ`.

## Main results

* `TauCeti.eq_one_of_multiplicative_of_eq_one_of_moduleProjective`: `φ = 1` on the class, when
  `φ = 1` on the modules of the class that are projective over `𝔽_ℓ[Δ]`.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Springer GTM 42 (1977), Theorem 35.
* D. G. Higman, *Modules with a group of operators*, Duke Math. J. 21 (1954), 369–376.
* The formal proof of the generalized Riemann hypothesis, lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0), file
  `grh/src/Lib/General/Algebra/CartanMap.lean`, for the statement
  (`New.DiscreteModule.IsMultiplicative.eq_one_of_eq_one_on_isHigmanProjective`), there in the
  form with Higman's criterion.
-/

public section

open CategoryTheory
open scoped MonoidAlgebra

namespace TauCeti

universe u v

/-- **Multiplicative functions of finite modules that are trivial on projective modules.**

Let `Δ` be a finite group, `z` a central element of `Δ`, `ℓ` a prime and `R` a ring. Consider the
finite `R[Δ]`-modules killed by `ℓ` on which `z` fixes no nonzero vector. Let `φ` assign to every
`R[Δ]`-module a nonnegative rational number, multiplicative in the short exact sequences whose
middle term is such a module, and equal to `1` on those such modules `P` that are projective over
`𝔽_ℓ[Δ]`: projective for a `ZMod ℓ[Δ]`-module structure in which `Δ` acts as in the
`R[Δ]`-module structure. Then `φ M = 1` for every such module `M`.

This is `TauCeti.eq_one_of_multiplicative_of_eq_one_of_higman` with the hypothesis on projective
modules in place of the modules that satisfy Higman's criterion. -/
theorem eq_one_of_multiplicative_of_eq_one_of_moduleProjective {R : Type u} [Ring R] {Δ : Type}
    [Group Δ] [Finite Δ] {z : Δ} (hz : ∀ g : Δ, z * g = g * z) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (φ : ModuleCat.{v} R[Δ] → ℚ≥0)
    (h_mul : ∀ S : ShortComplex (ModuleCat.{v} R[Δ]), S.ShortExact → Finite S.X₂ →
      (∀ m : S.X₂, ℓ • m = 0) → (∀ m : S.X₂, MonoidAlgebra.of R Δ z • m = m → m = 0) →
      φ S.X₂ = φ S.X₁ * φ S.X₃)
    (h_proj : ∀ P : ModuleCat.{v} R[Δ], Finite P → (∀ m : P, ℓ • m = 0) →
      (∀ m : P, MonoidAlgebra.of R Δ z • m = m → m = 0) → ∀ [Module (ZMod ℓ)[Δ] P],
      (∀ (g : Δ) (m : P), MonoidAlgebra.of (ZMod ℓ) Δ g • m = MonoidAlgebra.of R Δ g • m) →
      Module.Projective (ZMod ℓ)[Δ] P → φ P = 1)
    (M : ModuleCat.{v} R[Δ]) [Finite M] (hℓM : ∀ m : M, ℓ • m = 0)
    (hzM : ∀ m : M, MonoidAlgebra.of R Δ z • m = m → m = 0) : φ M = 1 := by
  have := Fact.mk hℓ
  have := Fintype.ofFinite Δ
  refine eq_one_of_multiplicative_of_eq_one_of_higman hz hℓ φ h_mul
    (fun P hP hℓP hzP hH ↦ ?_) M hℓM hzM
  let := AddCommGroup.zmodModule hℓP
  let := zmodGroupAlgebraModule R Δ P ℓ
  have := isScalarTower_zmodGroupAlgebraModule R Δ P ℓ
  have hsmul := zmodGroupAlgebraModule_of_smul R Δ P ℓ
  exact h_proj P hP hℓP hzP hsmul
    ((isHigmanProjective_iff_moduleProjective_of_smul_eq fun g m ↦ (hsmul g m).symm).1 hH)

end TauCeti
