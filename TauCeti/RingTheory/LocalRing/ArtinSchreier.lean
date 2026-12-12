/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.LocalRing.Defs
import TauCeti.RingTheory.Idempotents.FrobeniusFixed
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Artin–Schreier roots in a local ring

A local ring has no idempotents other than zero and one. The fixed-root criterion for such
rings shows that a Frobenius-fixed element is the image of a prime-field element.
-/

public section

namespace IsLocalRing

variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- In a local ring the roots of `X ^ p - X` are the images of the prime-field elements. -/
theorem exists_zmod_eq_of_pow_eq_self (f : ZMod p →+* R) (r : R) (hr : r ^ p = r) :
    ∃ c : ZMod p, f c = r := by
  let : CharP R p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2
    (by simpa only [map_natCast, map_zero] using congrArg f (ZMod.natCast_self p))
  obtain ⟨c, hc⟩ := (TauCeti.pow_char_eq_self_iff_mem_range_zmodCast
    (fun _ he ↦ he.eq_zero_or_eq_one_of_isLocalRing)).mp hr
  let g : ZMod p →+* R := ZMod.castHom dvd_rfl R
  exact ⟨c, (DFunLike.congr_fun (Subsingleton.elim f g) c).trans hc⟩

end IsLocalRing
