/-
Copyright (c) 2027 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.Derivation.Projective
public import TauCeti.RingTheory.Derivation.FormallySmooth

/-!
# Derivative ideals under smooth base change

For a base algebra with projective Kähler differentials, extending ideals along a formally
smooth algebra map commutes with taking derivative ideals.
-/

public section

open Function

namespace Ideal

variable {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra A B] [Algebra k B] [IsScalarTower k A B]
  [Module.Projective A Ω[A⁄k]] [Algebra.FormallySmooth A B]

/-- Taking the derivative ideal commutes with a formally smooth extension of scalars
when the base has projective differentials. -/
theorem map_derivativeIdeal_of_formallySmooth (I : Ideal A) :
    (I.derivativeIdeal k).map (algebraMap A B) =
      (I.map (algebraMap A B)).derivativeIdeal k := by
  refine le_antisymm ?_ (I.derivativeIdeal_map_le k)
  rw [map_le_iff_le_comap, derivativeIdeal_le_iff]
  refine ⟨map_le_iff_le_comap.mp (le_derivativeIdeal k _), fun D x hx ↦ ?_⟩
  obtain ⟨E, hE⟩ := Derivation.exists_extend_of_formallySmooth (S := B)
    ((Algebra.linearMap A B).compDer D)
  have he : E (algebraMap A B x) = algebraMap A B (D x) := hE x
  rw [mem_comap, ← he]
  exact apply_mem_derivativeIdeal k E (mem_map_of_mem (algebraMap A B) hx)

/-- Taking iterated derivative ideals commutes with a formally smooth extension of scalars
when the base has projective differentials. -/
theorem map_iterate_derivativeIdeal_of_formallySmooth (I : Ideal A) (n : ℕ) :
    ((derivativeIdeal k)^[n] I).map (algebraMap A B) =
      (derivativeIdeal k)^[n] (I.map (algebraMap A B)) := by
  exact (show Function.Semiconj (Ideal.map (algebraMap A B))
    (Ideal.derivativeIdeal k) (Ideal.derivativeIdeal k) from
    map_derivativeIdeal_of_formallySmooth).iterate_right n I

end Ideal
