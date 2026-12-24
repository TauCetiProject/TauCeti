/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.RingTheory.Henselian
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.Jacobson.Polynomial

/-!
# Transporting simple-root lifts along ring maps

A polynomial over a ring (not necessarily commutative or monic) has a unique root in the image of a
ring map congruent to a given approximate root when its coefficients, the approximate root, and an
inverse of the derivative modulo the ideal lie in the image of a commutative ring that is henselian
along the preimage of the ideal. This transports simple-root lifts from individual subrings to
their directed unions.
-/

public section

open Polynomial

namespace TauCeti.HenselianRing

/-- Transport a simple-root lift along a ring map `ι : R →+* S`, for an ideal `I` of `S` such
that `R` is henselian along `I.comap ι`. The polynomial coefficients, the approximate root and an
inverse of the derivative modulo `I` must lie in the image; the polynomial need not be monic, `S`
need not be commutative or henselian, and `ι` need not be injective. The resulting root lies in
`Set.range ι` and is unique in `Set.range ι` modulo `I`. -/
theorem existsUnique_mem_range_isRoot_of_lifts {R S : Type*} [CommRing R] [Ring S] {ι : R →+* S}
    {I : Ideal S} [HenselianRing R (I.comap ι)] {f : S[X]} (hlift : f ∈ Polynomial.lifts ι)
    {a b : S} (hfa : f.eval a ∈ I) (hu : f.derivative.eval a * b - 1 ∈ I)
    (ha : a ∈ Set.range ι) (hb : b ∈ Set.range ι) :
    ∃! x : S, x ∈ Set.range ι ∧ f.IsRoot x ∧ x - a ∈ I := by
  obtain ⟨a₀, rfl⟩ := ha
  obtain ⟨b₀, rfl⟩ := hb
  obtain ⟨g, rfl⟩ := (mem_lifts f).mp hlift
  have hga : g.eval a₀ ∈ I.comap ι := by
    simpa [Ideal.mem_comap] using hfa
  have hunit : IsUnit (Ideal.Quotient.mk (I.comap ι) (g.derivative.eval a₀)) := by
    refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk _ b₀, ?_⟩
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (I.comap ι)), Ideal.Quotient.eq]
    simpa [Ideal.mem_comap, derivative_map] using hu
  obtain ⟨x, hx, hxa⟩ := _root_.HenselianRing.exists_isRoot (f := g) hga hunit
  have hxa' : ι x - ι a₀ ∈ I := by simpa [Ideal.mem_comap] using hxa
  have := isLocalHom_of_le_jacobson (HenselianRing.jac (R := R) (I := I.comap ι))
  have hder : IsUnit (g.derivative.eval x) := by
    apply isUnit_of_map_unit (Ideal.Quotient.mk (I.comap ι))
    simpa [← eval_map_apply, Ideal.Quotient.eq.mpr hxa] using hunit
  refine ⟨ι x, ⟨⟨x, rfl⟩, by simp [IsRoot.def, hx.eq_zero], hxa'⟩, ?_⟩
  rintro _ ⟨⟨y, rfl⟩, hy, hya⟩
  have hyx : y - x ∈ I.comap ι := by
    simpa [Ideal.mem_comap] using I.sub_mem hya hxa'
  have hker : y - x ∈ RingHom.ker ι :=
    (g.eval_sub_eval_mem_iff_sub_mem (HenselianRing.jac hyx) hder).mp (by
      simpa [RingHom.mem_ker, ← eval_map_apply, hx.eq_zero] using hy.eq_zero)
  exact sub_eq_zero.mp (by simpa [RingHom.mem_ker] using hker)

end TauCeti.HenselianRing
