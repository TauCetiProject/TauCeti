/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.AdicCompletion.Algebra

/-!
# Coefficient change on adic completions of polynomial rings

Let `φ : R →+* R'` be a ring homomorphism, and let `f` and `f'` be polynomials over `R` and `R'`
with `f' ∣ f.map φ`. Then `Polynomial.map φ` sends the ideal `(f)` of `R[X]` into the ideal `(f')`
of `R'[X]`, so it induces a ring homomorphism `Polynomial.adicCompletionMap φ h` from the `(f)`-adic
completion of `R[X]` to the `(f')`-adic completion of `R'[X]`. It is `AdicCompletion.mapₐ` for
`Polynomial.map φ`, viewed as a homomorphism of `ℤ`-algebras. Modulo `(f') ^ k` it is the map
`R[X] ⧸ (f) ^ k → R'[X] ⧸ (f') ^ k` induced by `Polynomial.map φ`. It is continuous for the adic
topologies of the extended ideals and functorial in `φ`.

## Main definitions

* `Polynomial.adicCompletionMap φ h`: for `f' ∣ f.map φ`, coefficient change from the `(f)`-adic
  completion of `R[X]` to the `(f')`-adic completion of `R'[X]`.

## Main results

* `Polynomial.adicCompletionMap_of`, `Polynomial.evalₐ_adicCompletionMap`: coefficient change
  extends `Polynomial.map φ`, and modulo `(f') ^ k` it is the map induced by `Polynomial.map φ`.
* `Polynomial.continuous_adicCompletionMap`: coefficient change is continuous for the adic
  topologies of the extended ideals.
* `Polynomial.adicCompletionMap_id`, `Polynomial.adicCompletionMap_adicCompletionMap`: coefficient
  change along the identity is the identity, and coefficient changes compose.
-/

public section

namespace Polynomial

variable {R R' R'' : Type*} [CommRing R] [CommRing R'] [CommRing R''] {f : R[X]} {f' : R'[X]}

/-- Coefficient change on adic completions of polynomial rings: for `φ : R →+* R'` and
`f' ∣ f.map φ`, the map from the `(f)`-adic completion of `R[X]` to the `(f')`-adic completion of
`R'[X]` induced by `Polynomial.map φ`. -/
noncomputable def adicCompletionMap (φ : R →+* R') (h : f' ∣ f.map φ) :
    AdicCompletion (Ideal.span {f}) R[X] →+* AdicCompletion (Ideal.span {f'}) R'[X] :=
  (AdicCompletion.mapₐ (mapRingHom φ).toIntAlgHom <| by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, Ideal.mem_span_singleton]
    simpa using h).toRingHom

/-- The polynomial equation of coefficient change. -/
@[simp]
theorem adicCompletionMap_of (φ : R →+* R') (h : f' ∣ f.map φ) (p : R[X]) :
    adicCompletionMap φ h (AdicCompletion.of _ _ p) = AdicCompletion.of _ _ (p.map φ) := by
  simp [adicCompletionMap]

/-- The coordinate equation of coefficient change: modulo `(f') ^ k`, it is the map
`R[X] ⧸ (f) ^ k → R'[X] ⧸ (f') ^ k` induced by `Polynomial.map φ`. -/
theorem evalₐ_adicCompletionMap (φ : R →+* R') (h : f' ∣ f.map φ) (k : ℕ)
    (z : AdicCompletion (Ideal.span {f}) R[X]) :
    AdicCompletion.evalₐ _ k (adicCompletionMap φ h z) =
      Ideal.quotientMap _ (mapRingHom φ) (by
        rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem,
          Ideal.mem_comap, Ideal.mem_span_singleton]
        simpa using pow_dvd_pow_of_dvd h k) (AdicCompletion.evalₐ _ k z) := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ k z)
  simp [adicCompletionMap, AdicCompletion.evalₐ_mapₐ, ← hp]

/-- Coefficient change is continuous for the adic topologies of the extended ideals. -/
theorem continuous_adicCompletionMap (φ : R →+* R') (h : f' ∣ f.map φ) :
    @Continuous _ _
      ((Ideal.span {f}).map
        (algebraMap R[X] (AdicCompletion (Ideal.span {f}) R[X]))).adicTopology
      ((Ideal.span {f'}).map
        (algebraMap R'[X] (AdicCompletion (Ideal.span {f'}) R'[X]))).adicTopology
      (adicCompletionMap φ h) :=
  AdicCompletion.continuous_mapₐ _ _

/-- Coefficient change along the identity is the identity. -/
@[simp]
theorem adicCompletionMap_id (h : f ∣ f.map (RingHom.id R)) :
    adicCompletionMap (RingHom.id R) h = RingHom.id _ :=
  RingHom.ext fun z ↦ AdicCompletion.ext_evalₐ fun k ↦ by
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ k z)
    simp [evalₐ_adicCompletionMap, ← hp]

/-- Coefficient changes compose. -/
@[simp]
theorem adicCompletionMap_adicCompletionMap (ψ : R' →+* R'') (φ : R →+* R') {f'' : R''[X]}
    (h₂ : f'' ∣ f'.map ψ) (h₁ : f' ∣ f.map φ) (z : AdicCompletion (Ideal.span {f}) R[X]) :
    adicCompletionMap ψ h₂ (adicCompletionMap φ h₁ z) =
      adicCompletionMap (ψ.comp φ)
        (h₂.trans (by simpa [Polynomial.map_map] using Polynomial.map_dvd ψ h₁)) z :=
  AdicCompletion.ext_evalₐ fun k ↦ by
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ k z)
    simp [evalₐ_adicCompletionMap, ← hp, Polynomial.map_map]

end Polynomial
