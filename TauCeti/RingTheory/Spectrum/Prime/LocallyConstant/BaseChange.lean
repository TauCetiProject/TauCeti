/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Spectrum.Prime.LocallyConstant.Basic

/-!
# Base change of clopen coefficient factors

A coefficient map carries the idempotent of a labelled clopen fibre to the idempotent of its
inverse image. It therefore induces a map of the corresponding quotient rings, compatible with
the coefficient maps. In geometric terms, restricting to a clopen piece commutes with arbitrary
base change, including over nonreduced rings.
-/

public section

open PrimeSpectrum

namespace LocallyConstant

variable {R S k α : Type*} [CommRing R] [CommRing S] [CommSemiring k]
  [Algebra k R] [Algebra k S]

/-- The map of coefficient rings on corresponding labelled clopen fibres induced by an
algebra map. The target label function is the pullback of the source label function. -/
noncomputable def fiberRingMap (f : LocallyConstant (PrimeSpectrum R) α) (φ : R →ₐ[k] S)
    {g : LocallyConstant (PrimeSpectrum S) α}
    (hg : g = f.comap ⟨PrimeSpectrum.comap (φ : R →+* S),
      continuous_comap (φ : R →+* S)⟩) (a : α) : f.fiberRing a →ₐ[k] g.fiberRing a :=
  Ideal.quotientMapₐ _ φ <| by
    rw [Ideal.span_le]
    rintro x (rfl : x = _)
    simp only [SetLike.mem_coe, Ideal.mem_comap, map_sub, map_one]
    have he := map_fiberIdempotent_comap (φ : R →+* S) f a
    simp only [AlgHom.coe_toRingHom] at he
    rw [← hg] at he
    rw [he]
    exact Ideal.subset_span (Set.mem_singleton _)

/-- The induced map on a clopen factor commutes with the original coefficient maps. -/
-- Rewrite before simp normalizes the quotient algebra map to `Ideal.Quotient.mk`.
@[simp↓]
theorem fiberRingMap_algebraMap (f : LocallyConstant (PrimeSpectrum R) α) (φ : R →ₐ[k] S)
    {g : LocallyConstant (PrimeSpectrum S) α}
    (hg : g = f.comap ⟨PrimeSpectrum.comap (φ : R →+* S),
      continuous_comap (φ : R →+* S)⟩) (a : α) (x : R) :
    f.fiberRingMap φ hg a (algebraMap R (f.fiberRing a) x) =
      algebraMap S (g.fiberRing a) (φ x) :=
  Ideal.quotient_map_mkₐ _ _ _

end LocallyConstant
