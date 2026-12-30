/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Flat.CompletelyFlat
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor.Pi
import TauCeti.RingTheory.Flat.CompletelyFlat.Torsion
import TauCeti.RingTheory.Flat.Pi

/-!
# Complete flatness of products of modules

Let `I` be an ideal of a commutative ring `A`. A finite product of `A`-modules is `I`-completely
flat exactly when every factor is. It is `I`-completely faithfully flat exactly when moreover the
product of the reductions `A/I ⊗ M i` is faithfully flat over `A/I`; no single factor has to be
completely faithfully flat.

The last condition can be tested on the maximal ideals of `A` that contain `I`: see
`Module.faithfullyFlat_pi_quotient_tensorProduct_iff`.

## Main results

* `TauCeti.DerivedDeRham.isCompletelyFlatModule_pi_iff`,
  `TauCeti.DerivedDeRham.isCompletelyFaithfullyFlatModule_pi_iff`: the two criteria for a finite
  product.
* `TauCeti.DerivedDeRham.IsCompletelyFlatModule.of_pi`: complete flatness passes to each
  factor of an arbitrary product by retraction.
-/

public section

open CategoryTheory TensorProduct

universe u

namespace TauCeti.DerivedDeRham

variable {A : Type u} [CommRing A] {I : Ideal A}

/-- Each factor of an `I`-completely flat product of modules is `I`-completely flat. -/
theorem IsCompletelyFlatModule.of_pi {ι : Type u} {B : ι → Type u}
    [∀ i, AddCommGroup (B i)] [∀ i, Module A (B i)]
    (h : IsCompletelyFlatModule A I (ModuleCat.of A (∀ i, B i))) (i : ι) :
    IsCompletelyFlatModule A I (ModuleCat.of A (B i)) := by
  classical
  let r : Retract (ModuleCat.of A (B i)) (ModuleCat.of A (∀ i, B i)) :=
    ⟨ModuleCat.ofHom (LinearMap.single A B i), ModuleCat.ofHom (LinearMap.proj i),
      by ext; simp⟩
  exact h.of_retract r

variable {ι : Type} [Finite ι] {M : ι → ModuleCat.{u} A}

/-- A finite product of modules is completely flat exactly when every factor is. -/
theorem isCompletelyFlatModule_pi_iff :
    IsCompletelyFlatModule A I (ModuleCat.of A (∀ i, M i)) ↔
      ∀ i, IsCompletelyFlatModule A I (M i) := by
  simp only [isCompletelyFlatModule_iff, forall_and, ModuleCat.isZero_Tor_pi_iff]
  exact and_congr ⟨fun h i n hn ↦ h n hn i, fun h n hn i ↦ h i n hn⟩
    Module.flat_tensorProduct_pi_iff

/-- A finite product of modules is completely faithfully flat exactly when every factor is
completely flat and the product of the reductions is faithfully flat. -/
theorem isCompletelyFaithfullyFlatModule_pi_iff :
    IsCompletelyFaithfullyFlatModule A I (ModuleCat.of A (∀ i, M i)) ↔
      (∀ i, IsCompletelyFlatModule A I (M i)) ∧
        Module.FaithfullyFlat (A ⧸ I) (∀ i, (A ⧸ I) ⊗[A] M i) := by
  rw [isCompletelyFaithfullyFlatModule_iff, isCompletelyFlatModule_pi_iff]
  exact and_congr_right fun _ ↦ Module.faithfullyFlat_tensorProduct_pi_iff

end TauCeti.DerivedDeRham
