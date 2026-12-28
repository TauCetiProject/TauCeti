/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Kaehler.TensorProduct

/-!
# Extending derivations via retractions of Kähler base change

Let `k → R → S` be a tower of commutative rings and `N` an `S`-module. Given any `S`-linear map
`ρ : Ω[S⁄k] →ₗ[S] S ⊗[R] Ω[R⁄k]`, composing `ρ` with the `S`-linear extension
`LinearMap.liftBaseChange S D.liftKaehlerDifferential` of a derivation `D : Derivation k R N`
produces a derivation `Derivation.extendOfRetraction ρ D : Derivation k S N`.

Whenever `ρ` is a retraction of `KaehlerDifferential.mapBaseChange k R S`, the resulting
derivation extends `D` along `algebraMap R S`. Both `Derivation.extendOfFormallyEtale` (where
`ρ` is the inverse of `tensorKaehlerEquivOfFormallyEtale`) and derivation lifting along formally
smooth algebras build on this construction.

## Main definitions

* `Derivation.extendOfRetraction`: induces a `k`-derivation `Derivation k S N` from
  `ρ : Ω[S⁄k] →ₗ[S] S ⊗[R] Ω[R⁄k]` and `D : Derivation k R N`.

A single retraction lifts all derivations at once, linearly over `S`
(`TauCeti.Derivation.exists_linear_extend_of_retraction`).

## Main results

* `Derivation.extendOfRetraction_apply`: evaluation formula on any element of `S`.
* `Derivation.extendOfRetraction_algebraMap`: agrees with `D` on `R` whenever `ρ` retracts
  `KaehlerDifferential.mapBaseChange k R S`.
-/

public section

open TensorProduct

namespace Derivation

section Retraction

variable {k R S N : Type*} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
  [AddCommGroup N] [Module S N] [Module R N] [Module k N]
  [IsScalarTower R S N] [IsScalarTower k R N]

/-- Given an `S`-linear map `ρ : Ω[S⁄k] →ₗ[S] S ⊗[R] Ω[R⁄k]` (in particular, a retraction of
`KaehlerDifferential.mapBaseChange k R S`), every `k`-derivation `D : Derivation k R N` into an
`S`-module `N` induces a `k`-derivation `Derivation k S N`. -/
noncomputable def extendOfRetraction
    (ρ : Ω[S⁄k] →ₗ[S] S ⊗[R] Ω[R⁄k]) (D : Derivation k R N) : Derivation k S N :=
  haveI := IsScalarTower.to₁₃₄ k R S N
  ((LinearMap.liftBaseChange S D.liftKaehlerDifferential).comp ρ).compDer
    (KaehlerDifferential.D k S)

/-- Evaluation formula for `extendOfRetraction ρ D` on an element `s : S`. -/
theorem extendOfRetraction_apply
    (ρ : Ω[S⁄k] →ₗ[S] S ⊗[R] Ω[R⁄k]) (D : Derivation k R N) (s : S) :
    extendOfRetraction ρ D s =
      LinearMap.liftBaseChange S D.liftKaehlerDifferential (ρ (KaehlerDifferential.D k S s)) :=
  (rfl)

/-- `extendOfRetraction ρ D` agrees with `D` on the image of `R` whenever `ρ` retracts
`KaehlerDifferential.mapBaseChange k R S`. -/
@[simp]
theorem extendOfRetraction_algebraMap
    {ρ : Ω[S⁄k] →ₗ[S] S ⊗[R] Ω[R⁄k]}
    (hρ : ρ ∘ₗ KaehlerDifferential.mapBaseChange k R S = LinearMap.id)
    (D : Derivation k R N) (r : R) :
    extendOfRetraction ρ D (algebraMap R S r) = D r := by
  have h : ρ (KaehlerDifferential.D k S (algebraMap R S r)) =
      1 ⊗ₜ[R] KaehlerDifferential.D k R r := by
    simpa [KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D] using
      LinearMap.congr_fun hρ (1 ⊗ₜ[R] KaehlerDifferential.D k R r)
  simp [extendOfRetraction_apply, h]

/-- A retraction of Kähler base change gives simultaneous lifts, linear over `S` in the
derivation. Taking `N = S` gives lifts on affine charts for the Katz–Oda construction
(1968, §3, as cited in the Gauss–Manin roadmap §3.3). See also Katz, *Nilpotent connections
and the monodromy theorem* (1970), §3.4, pp. 184–185, for the local choice of lifts. -/
theorem _root_.TauCeti.Derivation.exists_linear_extend_of_retraction
    {ρ : Ω[S⁄k] →ₗ[S] S ⊗[R] Ω[R⁄k]}
    (hρ : ρ ∘ₗ KaehlerDifferential.mapBaseChange k R S = LinearMap.id) :
    letI := IsScalarTower.to₁₃₄ k R S N
    ∃ σ : Derivation k R N →ₗ[S] Derivation k S N, ∀ D r, σ D (algebraMap R S r) = D r := by
  let _ := IsScalarTower.to₁₃₄ k R S N
  let e : Derivation k R N →ₗ[S] (Ω[R⁄k] →ₗ[R] N) :=
    { toFun := (KaehlerDifferential.linearMapEquivDerivation k R).symm
      map_add' := map_add _
      map_smul' := by
        intro s D
        ext r
        simp }
  refine ⟨(KaehlerDifferential.linearMapEquivDerivation k S).toLinearMap ∘ₗ
    ρ.lcomp S N ∘ₗ (LinearMap.liftBaseChangeEquiv S).toLinearMap ∘ₗ e, ?_⟩
  intro D r
  simpa only [e, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    KaehlerDifferential.linearMapEquivDerivation_apply_apply,
    KaehlerDifferential.linearMapEquivDerivation_symm_apply, LinearMap.lcomp_apply,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.liftBaseChange, extendOfRetraction_apply] using
    extendOfRetraction_algebraMap hρ D r

end Retraction

end Derivation
