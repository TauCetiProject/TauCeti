/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# Uniqueness from a uniform denominator

Two maps out of a `p`-adic completion into a ring in which `p` is invertible need not be
determined by density. It suffices that their difference, after multiplication by a fixed
nonzero divisor, takes values in a `p`-adically separated subring. This applies level by
level to maps from crystalline to de Rham period rings.
-/

public section

open Ideal

namespace AdicCompletion

/-- Maps on a `p`-adic completion that agree on the base ring coincide if one denominator
`c` clears all their differences into the image of `u`, presented as `S ⧸ ker u`. -/
theorem ringHom_ext_of_bounded_difference {D S E : Type*} [CommRing D] [CommRing S] [CommRing E]
    (p : ℕ) (u : S →+* E)
    [IsHausdorff (span {(p : S ⧸ RingHom.ker u)}) (S ⧸ RingHom.ker u)]
    {f g : AdicCompletion (span {(p : D)}) D →+* E}
    (he : ∀ d : D, f (algebraMap D _ d) = g (algebraMap D _ d))
    {c : E} (hc : IsLeftRegular c) (hb : ∀ x, ∃ b, c * (f x - g x) = u b) :
    f = g := by
  refine RingHom.ext fun x ↦ ?_
  obtain ⟨b, h⟩ := hb x
  have hzero : Ideal.Quotient.mk (RingHom.ker u) b = 0 := by
    refine IsHausdorff.eq_zero_of_forall_pow_dvd (p : S ⧸ RingHom.ker u) fun k ↦ ?_
    obtain ⟨d, y, hy⟩ := exists_algebraMap_pow_dvd_sub x k
    obtain ⟨b', h'⟩ := hb y
    refine ⟨Ideal.Quotient.mk _ b', ?_⟩
    apply (RingHom.kerLift_injective u)
    simp only [map_mul, map_pow, map_natCast, RingHom.kerLift_mk, ← h, ← h']
    rw [map_natCast] at hy
    simp only [sub_eq_iff_eq_add.mp hy, map_add, he, map_mul, map_pow, map_natCast]
    ring
  rw [Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker, ← h] at hzero
  exact sub_eq_zero.mp (hc (hzero.trans (mul_zero c).symm))

end AdicCompletion
