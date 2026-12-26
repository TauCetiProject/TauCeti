/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# Faithful flatness modulo an ideal after completing the target

Let `i : R →+* B` be a ring homomorphism and `I` an ideal of `R` whose extension `IB` is finitely
generated. Completing `B` along `IB` does not change `B ⧸ IB`, so faithful flatness of
`R ⧸ I → B ⧸ IB` passes to the completion (`AdicCompletion.faithfullyFlat_quotientMap`).
-/

public section

open Ideal

namespace AdicCompletion

/-- If `R/I → B/IB` is faithfully flat and `IB` is finitely generated, the map remains
faithfully flat modulo `I` after completing `B` along `IB`. -/
theorem faithfullyFlat_quotientMap {R B : Type*} [CommRing R] [CommRing B]
    (i : R →+* B) (I : Ideal R) (hI : (I.map i).FG)
    (h : (quotientMap (I.map i) i le_comap_map).FaithfullyFlat) :
    (quotientMap (I.map ((algebraMap B (AdicCompletion (I.map i) B)).comp i))
      ((algebraMap B _).comp i) le_comap_map).FaithfullyFlat := by
  let j := algebraMap B (AdicCompletion (I.map i) B)
  have H := h.comp (.of_bijective (quotientMap_algebraMap_bijective_one hI))
  have aux {K : Ideal (AdicCompletion (I.map i) B)} (hK : K = (I.map i).map j)
      {hIK : I ≤ K.comap (j.comp i)} : (quotientMap K (j.comp i) hIK).FaithfullyFlat := by
    subst K
    convert H using 1
    ext x
    simp only [j, RingHom.comp_apply, Ideal.quotientMap_mk]
  exact aux (map_map i j).symm

end AdicCompletion
