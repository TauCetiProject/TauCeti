/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.RingTheory.Smooth.Basic
import Mathlib.Algebra.Exact.Basic
import TauCeti.RingTheory.Kaehler.BaseChange

/-!
# Lifting derivations along formally smooth algebras

Let `k → R → S` be a tower of commutative rings with `S` formally smooth over `R`. Because
`H¹(L_{S/R}) = 0` and `Ω[S⁄R]` is a projective `S`-module, the first fundamental exact sequence
`0 → S ⊗[R] Ω[R⁄k] → Ω[S⁄k] → Ω[S⁄R] → 0` splits: the base-change map
`KaehlerDifferential.mapBaseChange k R S` admits an `S`-linear retraction `ρ`.

Composing `ρ` with the `S`-linear extension `LinearMap.liftBaseChange S D.liftKaehlerDifferential`
of a derivation `D : Derivation k R N` into an `S`-module `N` produces an extension of `D` to
`Derivation k S N`. Taking `N = S` and composing `D : Derivation k R R` with `Algebra.linearMap R S`
yields a compatible lift `P : Derivation.couple k R S` with base component `D`.

## Main definitions

* `Derivation.extendOfRetraction`: extends `D : Derivation k R N` to `Derivation k S N` using an
  `S`-linear retraction of `KaehlerDifferential.mapBaseChange k R S`.

## Main results

* `KaehlerDifferential.exists_retraction_mapBaseChange`: existence of an `S`-linear retraction of
  `KaehlerDifferential.mapBaseChange k R S` when `S` is formally smooth over `R`.
* `Derivation.extendOfRetraction_algebraMap`: `extendOfRetraction ρ D` agrees with `D` on `R`.
* `Derivation.exists_extend_of_formallySmooth`: every `k`-derivation `R → N` into an `S`-module
  extends along a formally smooth `R`-algebra `S`.
* `Derivation.Compatible.exists_lift_of_formallySmooth`: every `D : Derivation k R R` admits a
  compatible lift `P : Derivation.couple k R S` with `P.val.2 = D`.

## References

* N. M. Katz and T. Oda, *On the differentiation of de Rham cohomology classes with respect to
  parameters*, §3.
* Stacks Project, Tag 00TI.
-/

public section

open TensorProduct

namespace KaehlerDifferential

/-- In a tower `k → R → S` with `S` formally smooth over `R`, the base-change map
`S ⊗[R] Ω[R⁄k] → Ω[S⁄k]` admits an `S`-linear retraction. -/
theorem exists_retraction_mapBaseChange
    (k R S : Type*) [CommRing k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
    [Algebra.FormallySmooth R S] :
    ∃ ρ : Ω[S⁄k] →ₗ[S] S ⊗[R] Ω[R⁄k],
      ρ ∘ₗ KaehlerDifferential.mapBaseChange k R S = LinearMap.id := by
  have hexact := KaehlerDifferential.exact_mapBaseChange_map k R S
  have hinj := TauCeti.injective_mapBaseChange_of_subsingleton_h1Cotangent k R S
  have hsurj := KaehlerDifferential.map_surjective k R S
  exact ((hexact.split_tfae hinj hsurj).out 1 2).mp
    (Module.projective_lifting_property (KaehlerDifferential.map k R S S) LinearMap.id hsurj)

end KaehlerDifferential

namespace Derivation

section FormallySmooth

variable {k R S N : Type*} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
  [AddCommGroup N] [Module S N] [Module R N] [Module k N]
  [IsScalarTower R S N] [IsScalarTower k R N]

/-- Given an `S`-linear retraction `ρ : Ω[S⁄k] →ₗ[S] S ⊗[R] Ω[R⁄k]` of
`KaehlerDifferential.mapBaseChange k R S`, every `k`-derivation `D : Derivation k R N` into an
`S`-module `N` extends to a `k`-derivation `Derivation k S N`. -/
noncomputable def extendOfRetraction
    (ρ : Ω[S⁄k] →ₗ[S] S ⊗[R] Ω[R⁄k]) (D : Derivation k R N) : Derivation k S N :=
  haveI := IsScalarTower.to₁₃₄ k R S N
  ((LinearMap.liftBaseChange S D.liftKaehlerDifferential).comp ρ).compDer
    (KaehlerDifferential.D k S)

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
  simp [extendOfRetraction, h]

/-- Along a formally smooth algebra `R → S`, every `k`-derivation `D : Derivation k R N` into an
`S`-module `N` extends to a `k`-derivation `P : Derivation k S N` satisfying
`P (algebraMap R S r) = D r` for all `r : R`. -/
theorem exists_extend_of_formallySmooth [Algebra.FormallySmooth R S] (D : Derivation k R N) :
    ∃ P : Derivation k S N, ∀ r : R, P (algebraMap R S r) = D r := by
  obtain ⟨ρ, hρ⟩ := KaehlerDifferential.exists_retraction_mapBaseChange k R S
  exact ⟨extendOfRetraction ρ D, extendOfRetraction_algebraMap hρ D⟩

/-- Along a formally smooth algebra `R → S`, every `k`-derivation `D : Derivation k R R` lifts
to a compatible derivation pair `P : Derivation.couple k R S` with base component `D`. -/
theorem Compatible.exists_lift_of_formallySmooth [Algebra.FormallySmooth R S]
    (D : Derivation k R R) :
    ∃ P : Derivation.couple k R S, P.val.2 = D := by
  obtain ⟨P, hP⟩ := exists_extend_of_formallySmooth (S := S) ((Algebra.linearMap R S).compDer D)
  exact ⟨Compatible.mk P D (funext fun r ↦ by simpa using hP r), rfl⟩

end FormallySmooth

end Derivation
