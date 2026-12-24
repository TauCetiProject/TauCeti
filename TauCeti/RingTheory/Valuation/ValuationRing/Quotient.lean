/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Valuation.ValuationRing

/-!
# Quotients under surjections from valuation rings

If an ideal has nonzero image under a surjection from a ring with total divisibility,
it contains the kernel. Thus the surjection identifies the quotients by the ideal and
its image. In particular, reduction to a coarser valuation's residue field preserves
the quotient by any element that remains nonzero there.
-/

public section

namespace Ideal

variable {R S : Type*} [CommRing R] [PreValuationRing R] [CommRing S]

/-- A surjection from a ring with total divisibility induces an isomorphism modulo any
ideal whose image is nonzero. -/
theorem quotientMap_bijective_of_map_ne_bot (I : Ideal R) {f : R →+* S}
    (hf : Function.Surjective f) (hI : I.map f ≠ ⊥) :
    Function.Bijective (quotientMap (I.map f) f le_comap_map) := by
  refine ⟨quotientMap_injective' ?_, quotientMap_surjective hf⟩
  rw [comap_map_of_surjective' _ hf, sup_le_iff]
  exact ⟨le_rfl, (Std.Total.total (r := (· ≤ ·)) I (RingHom.ker f)).resolve_left
    ((map_eq_bot_iff_le_ker f).not.mp hI)⟩

end Ideal
