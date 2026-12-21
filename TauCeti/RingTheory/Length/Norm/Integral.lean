/-
Copyright (c) 2026 GromovWitten Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GromovWitten Contributors, Codex
-/
module

public import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import TauCeti.RingTheory.Length.Norm.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Orders of integral elements of a fraction field

A nonzero integral element of the fraction field of a Noetherian domain of dimension at most
one has nonnegative order of vanishing. If its inverse is integral too, its order is zero.
This is the algebraic step in proper pushforward of principal divisors when the image of a
codimension-one point is the generic point (Fulton, *Intersection Theory*, Proposition 1.4).

Adapted from Paul-Lez/GromovWitten, `GromovWitten/Algebra/OrdFracIntegral.lean` (Apache 2.0).
-/

public section

open Multiplicative

namespace TauCeti

variable (R : Type*) [CommRing R] [Nontrivial R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- A nonzero integral element of a fraction field has nonnegative order of vanishing. -/
theorem exists_ordFrac_eq_ofAdd_natCast_of_isIntegral {x : K} (hx : IsIntegral R x)
    (hx0 : x ≠ 0) : ∃ n : ℕ, Ring.ordFrac R x = Multiplicative.ofAdd (n : ℤ) := by
  have : IsDomain R := .of_faithfulSMul R K
  let B := Algebra.adjoin R {x}
  have : Module.Finite R B := Algebra.finite_adjoin_simple_of_isIntegral hx
  let b : B := ⟨x, Algebra.self_mem_adjoin_singleton R x⟩
  have hb : b ≠ 0 := fun h ↦ hx0 (congrArg Subtype.val h)
  have hfin := Module.length_ne_top_iff.2 (isFiniteLength_quotient_span_singleton (A := R) hb)
  refine ⟨(Module.length R (B ⧸ Ideal.span {b})).toNat, ?_⟩
  simpa [Algebra.norm_self, b] using
    (ordFrac_norm_eq_coe_of_length_eq (K := K) (L := K) hb (ENat.natCast_toNat hfin).symm)

/-- A nonzero fraction-field element integral together with its inverse has order zero. -/
theorem ordFrac_eq_one_of_isIntegral_of_inv {x : K} (hx : IsIntegral R x)
    (hinv : IsIntegral R x⁻¹) (hx0 : x ≠ 0) : Ring.ordFrac R x = 1 := by
  obtain ⟨n, hn⟩ := exists_ordFrac_eq_ofAdd_natCast_of_isIntegral R hx hx0
  obtain ⟨m, hm⟩ := exists_ordFrac_eq_ofAdd_natCast_of_isIntegral R hinv (inv_ne_zero hx0)
  have hmul : Ring.ordFrac R x * Ring.ordFrac R x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
  rw [hn, hm, ← WithZero.coe_mul, ← ofAdd_add] at hmul
  have hsum : (n : ℤ) + (m : ℤ) = 0 := ofAdd_eq_one.mp (WithZero.coe_inj.mp hmul)
  have hn0 : n = 0 := by omega
  simp [hn, hn0]

end TauCeti
