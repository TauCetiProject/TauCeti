/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# A closed equivalence relation on Cantor space with a connected quotient

The continuous surjection `Real.fromBinary` sends a sequence of bits to its binary value
in the unit interval. Its kernel is closed by `TauCeti.isClosed_ker_fromBinary`.
The induced map `TauCeti.quotientKerFromBinaryHomeomorph` identifies the quotient with
the interval. Thus `TauCeti.not_totallyDisconnectedSpace_quotient_ker_fromBinary`
gives a quotient of a profinite space by a closed relation that is not profinite.

## References

* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343, Remark 2.8,
  on presentations of compact Hausdorff spaces by profinite equivalence relations.
-/

public section

namespace TauCeti

open unitInterval

/-- Equality of binary values is a closed relation on Cantor space. -/
theorem isClosed_ker_fromBinary :
    IsClosed {p : (ℕ → Bool) × (ℕ → Bool) | Setoid.ker Real.fromBinary p.1 p.2} := by
  simp only [Setoid.ker_def]
  exact isClosed_eq (Real.fromBinary_continuous.comp continuous_fst)
    (Real.fromBinary_continuous.comp continuous_snd)

/-- Binary value induces a homeomorphism from the quotient by its kernel to the interval. -/
noncomputable def quotientKerFromBinaryHomeomorph :
    Quotient (Setoid.ker Real.fromBinary) ≃ₜ I :=
  Topology.IsQuotientMap.homeomorph
    (f := (⟨Real.fromBinary, Real.fromBinary_continuous⟩ : C(ℕ → Bool, I)))
    (Real.fromBinary_continuous.isClosedMap.isQuotientMap
      Real.fromBinary_continuous Real.fromBinary_surjective)

/-- The homeomorphism sends the class of a bit sequence to its binary value. -/
@[simp] theorem quotientKerFromBinaryHomeomorph_apply_mk (x : ℕ → Bool) :
    quotientKerFromBinaryHomeomorph (Quotient.mk _ x) = Real.fromBinary x := by
  rw [quotientKerFromBinaryHomeomorph]
  -- The forward map is the quotient lift, which computes on representatives by definition.
  rfl

/-- The quotient by equality of binary values is not totally disconnected. -/
theorem not_totallyDisconnectedSpace_quotient_ker_fromBinary :
    ¬ TotallyDisconnectedSpace (Quotient (Setoid.ker Real.fromBinary)) := by
  intro h
  have : TotallyDisconnectedSpace I := quotientKerFromBinaryHomeomorph.totallyDisconnectedSpace
  exact not_subsingleton I subsingleton_of_preconnected_totallyDisconnected

end TauCeti
