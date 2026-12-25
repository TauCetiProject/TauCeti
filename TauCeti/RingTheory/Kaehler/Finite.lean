/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.RingTheory.Ideal.Cotangent

/-!
# Finiteness of derivations into a quotient

Let `P → S` be a surjection of `R`-algebras with kernel `I`. The conormal sequence

`I/I² → S ⊗[P] Ω[P⁄R] → Ω[S⁄R] → 0`

is exact (`KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange`), so `S ⊗[P] Ω[P⁄R]` is a
finite `S`-module as soon as `I` is finitely generated and `Ω[S⁄R]` is finite over `S`. This holds
even though `Ω[P⁄R]` itself is usually far from finite, for instance for a power series ring `P`.

For a field `k` this bounds the derivations `P → k`: they are the `k`-linear forms on
`k ⊗[P] Ω[P⁄R]`, so they form a finite-dimensional `k`-vector space whenever `P → k` is surjective
with finitely generated kernel and `Ω[k⁄R]` is finite over `k`, for instance when `k` is
essentially of finite type over `R`. For a Noetherian local `R`-algebra `P` with residue field
`k` this is the finite-dimensionality of the space `Der_R(P, k)` of tangent vectors, which sits
in the exact sequence `0 → Der_R(k, k) → Der_R(P, k) → Hom_k(𝔪/𝔪², k)`; it is the finiteness of
the tangent space of the functor `h_P` of a complete local coefficient algebra in deformation
theory (Stacks, Example 90.11.11 (06IC)).

## Main results

* `KaehlerDifferential.finite_tensorProduct_of_surjective`: `S ⊗[P] Ω[P⁄R]` is finite over `S` for
  a surjection `P → S` with finitely generated kernel and `Ω[S⁄R]` finite over `S`.
* `KaehlerDifferential.finiteDimensional_derivation_of_surjective`: `Derivation R P k` is
  finite-dimensional over a field `k` for a surjection `P → k` with finitely generated kernel and
  `Ω[k⁄R]` finite over `k`.
-/

public section

open scoped TensorProduct

namespace KaehlerDifferential

variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]

/-- For a surjection `P → S` of `R`-algebras with finitely generated kernel, `S ⊗[P] Ω[P⁄R]` is a
finite `S`-module once `Ω[S⁄R]` is: it is an extension of `Ω[S⁄R]` by a quotient of the finite
conormal module `I/I²`. -/
theorem finite_tensorProduct_of_surjective {S : Type*} [CommRing S] [Algebra P S] [Algebra R S]
    [IsScalarTower R P S] (h : Function.Surjective (algebraMap P S))
    (hI : (RingHom.ker (algebraMap P S)).FG) [Module.Finite S Ω[S⁄R]] :
    Module.Finite S (S ⊗[P] Ω[P⁄R]) := by
  have : Module.Finite P S := .of_surjective (Algebra.linearMap P S) h
  have : Module.Finite P (RingHom.ker (algebraMap P S)) := Module.Finite.iff_fg.mpr hI
  have : Module.Finite P (RingHom.ker (algebraMap P S)).Cotangent :=
    .of_surjective _ (Ideal.toCotangent_surjective _)
  have : Module.Finite P Ω[S⁄R] := .trans S _
  have : Module.Finite P (S ⊗[P] Ω[P⁄R]) :=
    .of_exact (g := (mapBaseChange R P S).restrictScalars P)
      (exact_kerCotangentToTensor_mapBaseChange R P S h) (mapBaseChange_surjective R P S h)
  exact .of_restrictScalars_finite P S _

/-- For a surjection `P → k` of `R`-algebras onto a field `k` with `Ω[k⁄R]` finite over `k`, for
instance `k` essentially of finite type over `R`, and with finitely generated kernel, the
`R`-derivations `P → k` form a finite-dimensional `k`-vector space.
For a Noetherian local `R`-algebra `P` with residue field `k` these are the tangent vectors of `P`
over `R`. -/
theorem finiteDimensional_derivation_of_surjective {k : Type*} [Field k] [Algebra P k]
    [Algebra R k] [IsScalarTower R P k] [Module.Finite k Ω[k⁄R]]
    (h : Function.Surjective (algebraMap P k)) (hI : (RingHom.ker (algebraMap P k)).FG) :
    FiniteDimensional k (Derivation R P k) := by
  have := finite_tensorProduct_of_surjective (R := R) h hI
  -- Precomposition with the universal derivation, as a `k`-linear map; it is surjective, since
  -- every derivation factors through `Ω[P⁄R]`.
  let compD : (Ω[P⁄R] →ₗ[P] k) →ₗ[k] Derivation R P k :=
    { toFun f := f.compDer (D R P)
      map_add' f g := by ext; simp
      map_smul' c f := by ext; simp }
  refine Module.Finite.of_surjective (compD ∘ₗ (LinearMap.liftBaseChangeEquiv k).symm.toLinearMap)
    fun δ ↦ ⟨LinearMap.liftBaseChangeEquiv k δ.liftKaehlerDifferential, ?_⟩
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    LinearEquiv.symm_apply_apply]
  exact δ.liftKaehlerDifferential_comp

end KaehlerDifferential
