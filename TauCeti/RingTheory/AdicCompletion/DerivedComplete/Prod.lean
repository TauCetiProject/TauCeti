/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Prod
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete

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
  exact .of_exact (g := (⟨⟨fun a ↦ (a, 0), fun _ _ ↦ by simp⟩, fun r a ↦
      Prod.ext rfl (mul_zero r.2).symm⟩ : A →ₗ[A × B] A × B)) (g' := Algebra.linearMap (A × B) B)
    (fun _ _ h ↦ congrArg Prod.fst h)
    (fun x ↦ ⟨fun hx ↦ ⟨x.1, Prod.ext rfl hx.symm⟩, fun ⟨a, ha⟩ ↦ ha ▸ rfl⟩)
    Prod.snd_surjective hI hJ

end TauCeti
