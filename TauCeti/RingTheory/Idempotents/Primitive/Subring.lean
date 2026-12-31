/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Idempotents
public import TauCeti.RingTheory.Idempotents.Primitive.Basic
import Mathlib.RingTheory.Artinian.Ring
import TauCeti.RingTheory.Idempotents.Primitive.Decomposition

/-!
# Primitive idempotents of subrings of Artinian rings

A commutative ring `A` that embeds in a commutative Artinian ring `C` need not be Artinian, but `1`
is still a sum of finitely many orthogonal primitive idempotents of `A`. For instance `A` may be a
finite torsion-free algebra over a domain `R`, and `C` its extension of scalars to the fraction
field of `R`.

## Main results

* `TauCeti.exists_completeOrthogonalIdempotents_isPrimitiveIdempotent_of_injective`: the
  decomposition of `1`.
-/

public section

namespace TauCeti

/-- **Decomposition of `1` into primitive idempotents.** If the commutative ring `A` embeds in a
commutative Artinian ring, then `1 ∈ A` is a sum of finitely many orthogonal primitive
idempotents. -/
theorem exists_completeOrthogonalIdempotents_isPrimitiveIdempotent_of_injective {A C : Type*}
    [CommRing A] [CommRing C] [IsArtinianRing C] {ι : A →+* C} (hι : Function.Injective ι) :
    ∃ (n : ℕ) (e : Fin n → A), CompleteOrthogonalIdempotents e ∧
      ∀ i, IsPrimitiveIdempotent (e i) := by
  classical
  have := Fintype.ofFinite (MaximalSpectrum C)
  -- For each of the finitely many maximal ideals `m` of `C`, some primitive idempotent of `A` is
  -- `1` modulo `m`.
  choose e he h1 using fun m : MaximalSpectrum C ↦ exists_isPrimitiveIdempotent_map_eq_one hι
    ((Ideal.Quotient.mk m.asIdeal).comp ι) fun a ha ↦ IsIdempotentElem.iff_eq_zero_or_one.1
      (ha.map _)
  let s : Finset A := Finset.univ.image e
  have hs (x : s) : IsPrimitiveIdempotent (x : A) := by
    obtain ⟨m, -, hm⟩ := Finset.mem_image.1 x.property
    exact hm ▸ he m
  have horth : OrthogonalIdempotents ((↑) : s → A) :=
    ⟨fun x ↦ (hs x).isIdempotentElem, fun x y hxy ↦
      (hs x).mul_eq_zero_of_ne (hs y) (Commute.all _ _) (Subtype.coe_injective.ne hxy)⟩
  -- Their sum is an idempotent outside every maximal ideal of `C`, so it is `1`.
  have hunit : IsUnit (ι (∑ x : s, (x : A))) := by
    by_contra h
    obtain ⟨m, hm, hmem⟩ := exists_max_ideal_of_mem_nonunits h
    have hsum : e ⟨m, hm⟩ * ∑ x : s, (x : A) = e ⟨m, hm⟩ :=
      horth.mul_sum_of_mem (i := ⟨e ⟨m, hm⟩, Finset.mem_image_of_mem e (Finset.mem_univ _)⟩)
        (Finset.mem_univ _)
    have hq := congrArg ((Ideal.Quotient.mk m).comp ι) hsum
    rw [map_mul, h1 ⟨m, hm⟩, one_mul, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 hmem]
      at hq
    exact zero_ne_one hq
  have hcomplete : ∑ x : s, (x : A) = 1 := hι <| by
    rw [map_one]
    exact (IsIdempotentElem.iff_eq_one_of_isUnit hunit).1
      ((horth.isIdempotentElem_sum (s := Finset.univ)).map ι)
  exact ⟨_, _, (CompleteOrthogonalIdempotents.equiv s.equivFin.symm).2 ⟨horth, hcomplete⟩,
    fun i ↦ hs _⟩

end TauCeti
