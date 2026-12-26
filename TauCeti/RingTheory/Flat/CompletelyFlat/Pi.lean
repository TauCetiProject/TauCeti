/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Flat.CompletelyFlat
import TauCeti.RingTheory.Flat.CompletelyFlat.Torsion

/-!
# Complete flatness of the factors of a product

Each factor is a retract of the product. The higher Tor groups against modules killed by
the ideal therefore vanish for each factor if they vanish for the product.
-/

public section

open CategoryTheory Limits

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
  refine isCompletelyFlatModule_iff_forall_isTorsionBySet.2 fun N hN n hn ↦ ?_
  exact (isCompletelyFlatModule_iff_forall_isTorsionBySet.1 h N hN n hn).of_mono
    ((r.map (Tor (ModuleCat.{u} A) n)).app N).i

end TauCeti.DerivedDeRham
