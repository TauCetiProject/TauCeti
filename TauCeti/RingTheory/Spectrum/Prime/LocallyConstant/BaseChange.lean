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
base change, including over nonreduced rings. An algebra whose spectrum lies in a single fibre
is an algebra over the corresponding fibre ring. The fibre rings of distinct labels have zero
tensor product, since their fibres are disjoint.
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
    simp only [SetLike.mem_coe, Ideal.mem_comap]
    rw [map_sub, map_one, map_fiberIdempotent_comap, ← hg]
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

/-- An algebra whose spectrum maps into the fibre over `a` is an algebra over the fibre ring: the
structure map factors through it. -/
theorem nonempty_algHom_fiberRing [Algebra R S] (f : LocallyConstant (PrimeSpectrum R) α) {a : α}
    (h : ∀ q : PrimeSpectrum S, f (q.comap (algebraMap R S)) = a) :
    Nonempty (f.fiberRing a →ₐ[R] S) := by
  -- The image of the fibre idempotent is the fibre idempotent of the constant pullback, so `1`.
  have he : algebraMap R S (fiberIdempotent f.isLocallyConstant a) = 1 := by
    rw [map_fiberIdempotent_comap, fiberIdempotent_eq_one_iff]
    exact h
  refine ⟨Ideal.Quotient.liftₐ _ (Algebra.ofId R S) fun x hx ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  simp [he]

open scoped TensorProduct in
/-- The fibre rings of distinct labels have zero tensor product over the coefficient ring. -/
theorem subsingleton_fiberRing_tensorProduct (f : LocallyConstant (PrimeSpectrum R) α) {a b : α}
    (hab : a ≠ b) : Subsingleton (f.fiberRing a ⊗[R] f.fiberRing b) := by
  let e := fiberIdempotent f.isLocallyConstant
  -- the idempotent of `a` maps to `1` in the first factor and to `0` in the second
  have h1 : algebraMap R (f.fiberRing a) (e a) = 1 := by
    rw [Ideal.Quotient.algebraMap_eq, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
    exact Ideal.mem_span_singleton'.2 ⟨-1, by ring⟩
  have h0 : algebraMap R (f.fiberRing b) (e a) = 0 := by
    rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
    refine Ideal.mem_span_singleton'.2 ⟨e a, ?_⟩
    rw [mul_sub, mul_one, fiberIdempotent_mul_fiberIdempotent_of_ne _ hab, sub_zero]
  refine subsingleton_of_zero_eq_one ?_
  calc (0 : f.fiberRing a ⊗[R] f.fiberRing b) = 1 ⊗ₜ algebraMap R (f.fiberRing b) (e a) := by
        rw [h0, TensorProduct.tmul_zero]
    _ = algebraMap R (f.fiberRing a) (e a) ⊗ₜ 1 := by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          TensorProduct.smul_tmul]
    _ = 1 := by rw [h1, Algebra.TensorProduct.one_def]

end LocallyConstant
