/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.Etale.Field
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.IsSepClosed
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.Flat.Localization
import TauCeti.RingTheory.Etale.Splitting
import TauCeti.RingTheory.Localization.Reduced

/-!
# Étale algebras over perfect fields

An algebra over a perfect field is étale exactly when it is finite and reduced. This permits
finite affine quotients to be recognized as finite étale schemes from their coordinate algebras.

Counting points detects reducedness. Every `k`-algebra map from a finite algebra `A` to a domain
`L` kills the nilradical of `A`, so when `A` is not reduced it has fewer than `finrank k A` such
points. When `k` is perfect and `A` is reduced, `A` is étale, and an étale algebra has exactly
`finrank k A` points in a separably closed field. For the quotient of a polynomial ring by an
ideal, whose points are the common zeros of the ideal, this says that a zero-dimensional ideal over
a perfect field has as many geometric points as the dimension of its quotient exactly when it is
radical.

## Main results

* `TauCeti.algebraEtale_of_isReduced`: a finite reduced algebra over a perfect field is étale.
* `TauCeti.algebraEtale_iff_finite_and_isReduced`: an algebra over a perfect field is étale if and
  only if it is finite and reduced.
* `TauCeti.card_algHom_lt_finrank_of_not_isReduced`: a finite algebra over a field that is not
  reduced has fewer `k`-algebra maps to any domain than its dimension.
* `TauCeti.card_algHom_eq_finrank_iff_isReduced`: a finite algebra over a perfect field has as
  many `k`-algebra maps to a separably closed field as its dimension if and only if it is reduced.
* `TauCeti.card_algHom_eq_finrank_of_isReduced`: a finite reduced algebra over a domain with
  perfect fraction field has as many geometric generic points as its rank.
-/

public section

namespace TauCeti

/- Mathlib's Artinian decomposition `IsArtinianRing.equivPi` gives finite field-extension factors,
which are separable over the perfect base field; `Algebra.Etale.iff_exists_algEquiv_prod` recognizes
such a product as étale. -/
/-- A finite reduced algebra over a perfect field is étale. -/
theorem algebraEtale_of_isReduced (k A : Type*) [Field k] [PerfectField k] [CommRing A]
    [Algebra k A] [Module.Finite k A] [IsReduced A] : Algebra.Etale k A := by
  have : IsArtinianRing A := .of_finite k A
  let _ (m : MaximalSpectrum A) : Field (A ⧸ m.asIdeal) := Ideal.Quotient.field _
  -- Each factor `A ⧸ m` is finite over `k` as a quotient of `A`, and separable as `k` is perfect.
  exact (Algebra.Etale.iff_exists_algEquiv_prod k A).mpr
    ⟨_, inferInstance, _, _, _, (IsArtinianRing.equivPi A).restrictScalars k,
      fun _ ↦ ⟨inferInstance, inferInstance⟩⟩

/- Étale algebras over any field are finite and reduced by Mathlib's unramified theory. The converse
is `algebraEtale_of_isReduced`. -/
/-- An algebra over a perfect field is étale if and only if it is finite and reduced. -/
theorem algebraEtale_iff_finite_and_isReduced {k A : Type*} [Field k] [PerfectField k]
    [CommRing A] [Algebra k A] : Algebra.Etale k A ↔ Module.Finite k A ∧ IsReduced A :=
  ⟨fun _ ↦ ⟨Algebra.FormallyUnramified.finite_of_free k A,
    Algebra.FormallyUnramified.isReduced_of_field k A⟩, fun ⟨_, _⟩ ↦ algebraEtale_of_isReduced k A⟩

open Module TensorProduct

variable (k A : Type*) [Field k] [CommRing A] [Algebra k A]

/-- **A non-reduced algebra has fewer points than its dimension.** If a finite algebra `A` over a
field `k` is not reduced, it has fewer `k`-algebra maps to any domain `L` than `finrank k A`:
they all factor through the quotient of `A` by its nilradical, which has smaller dimension. -/
theorem card_algHom_lt_finrank_of_not_isReduced (L : Type*) [CommRing L] [IsDomain L] [Algebra k L]
    [Module.Finite k A] (h : ¬ IsReduced A) :
    Nat.card (A →ₐ[k] L) < finrank k A := by
  let N := nilradical A
  have hN : N ≠ ⊥ := fun hN ↦ h (nilradical_eq_bot_iff.mp hN)
  -- Every map to the domain `L` kills the nilradical, so it factors through `A ⧸ N`, and
  -- distinct maps have distinct factorizations.
  have hφ (φ : A →ₐ[k] L) : ∀ x ∈ N, φ x = 0 := fun _ hx ↦ ((mem_nilradical.mp hx).map φ).eq_zero
  have hinj : Function.Injective fun φ : A →ₐ[k] L ↦ Ideal.Quotient.liftₐ N φ (hφ φ) := by
    intro φ ψ hφψ
    rw [← Ideal.Quotient.liftₐ_comp N φ (hφ φ), ← Ideal.Quotient.liftₐ_comp N ψ (hφ ψ)]
    exact congrArg (AlgHom.comp · (Ideal.Quotient.mkₐ k N)) hφψ
  have hle := (Nat.card_le_card_of_injective _ hinj).trans
    (card_algHom_le_finrank k (A ⧸ N) L)
  -- The nilradical is nonzero, so the quotient `A ⧸ N` has smaller dimension.
  have hq := Submodule.finrank_quotient (R := k) N
  have hNk : N.restrictScalars k ≠ ⊥ := by rwa [Ne, Submodule.restrictScalars_eq_bot_iff]
  have h1 : 1 ≤ finrank k N := Submodule.one_le_finrank_iff.mpr hNk
  have h2 : finrank k N ≤ finrank k A := Submodule.finrank_le (N.restrictScalars k)
  omega

variable (L : Type*) [Field L] [Algebra k L] [IsSepClosed L]

/-- **The points of a finite algebra over a perfect field count its dimension exactly when it is
reduced.** For a finite algebra `A` over a perfect field `k` and a separably closed field `L`, the
number of `k`-algebra maps `A → L` equals `finrank k A` if and only if `A` is reduced. -/
theorem card_algHom_eq_finrank_iff_isReduced [PerfectField k] [Module.Finite k A] :
    Nat.card (A →ₐ[k] L) = finrank k A ↔ IsReduced A := by
  refine ⟨fun h ↦ ?_, fun _ ↦ ?_⟩
  · by_contra hA
    exact (card_algHom_lt_finrank_of_not_isReduced k A L hA).ne h
  · have := algebraEtale_of_isReduced k A
    exact Algebra.Etale.card_algHom_eq_finrank k A L

/-- **The rank of a finite reduced algebra is the number of its geometric generic points.** Let `D`
be a domain with perfect fraction field, and `A` a finite reduced `D`-algebra. Then the rank of `A`
over `D` is the number of `D`-algebra maps from `A` to a separably closed field `L` containing `D`.
Such maps see only the generic fibre of `A`, which is étale. -/
theorem card_algHom_eq_finrank_of_isReduced (D A L : Type*) [CommRing D] [IsDomain D]
    [PerfectField (FractionRing D)] [CommRing A] [Algebra D A] [Module.Finite D A] [IsReduced A]
    [Field L] [IsSepClosed L] [Algebra D L] [FaithfulSMul D L] :
    Nat.card (A →ₐ[D] L) = finrank D A := by
  let K := FractionRing D
  let _ : Algebra K L := FractionRing.liftAlgebra D L
  have : IsReduced (A ⊗[D] K) :=
    IsLocalization.isReduced (Algebra.algebraMapSubmonoid A (nonZeroDivisors D)) _
  have : IsReduced (K ⊗[D] A) :=
    isReduced_of_injective _ (Algebra.TensorProduct.comm D K A).injective
  rw [Nat.card_congr (AlgHom.liftEquiv D K A L),
    (card_algHom_eq_finrank_iff_isReduced K (K ⊗[D] A) L).mpr this]
  exact (TensorProduct.isBaseChange D A K).finrank_eq

end TauCeti
