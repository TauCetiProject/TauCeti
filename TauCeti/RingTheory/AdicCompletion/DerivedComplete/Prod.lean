/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Prod
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module.Basic

/-!
# Derived completeness of a product of rings

If `A` is derived `I`-complete and `B` is derived `J`-complete, the ring `A × B` is derived
`I × J`-complete (`TauCeti.IsDerivedComplete.idealProd`).
-/

public section

namespace TauCeti

variable {A B : Type*} [CommRing A] [CommRing B]

/-- If `A` is derived `I`-complete and `B` is derived `J`-complete, then `A × B` is derived
`I × J`-complete. -/
theorem IsDerivedComplete.idealProd {I : Ideal A} {J : Ideal B} (hA : IsDerivedComplete I A)
    (hB : IsDerivedComplete J B) : IsDerivedComplete (I.prod J) (A × B) := by
  let _ : Algebra (A × B) A := (RingHom.fst A B).toAlgebra
  let _ : Algebra (A × B) B := (RingHom.snd A B).toAlgebra
  have hI : IsDerivedComplete (I.prod J) A :=
    isDerivedComplete_map_iff.1 ((Ideal.map_fst_prod I J).symm ▸ hA)
  have hJ : IsDerivedComplete (I.prod J) B :=
    isDerivedComplete_map_iff.1 ((Ideal.map_snd_prod I J).symm ▸ hB)
  -- `r : A × B` acts on `A` by `r.1` and on `B` by `r.2`, by definition of `RingHom.toAlgebra`, so
  -- `r • (a, b)` unfolds to `(r.1 * a, r.2 * b)`, the product in `A × B`.
  exact (hI.prod hJ).of_linearEquiv { AddEquiv.refl (A × B) with map_smul' := fun _ _ ↦ rfl }

end TauCeti
