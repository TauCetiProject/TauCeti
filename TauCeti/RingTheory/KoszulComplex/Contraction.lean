/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.Basic
import TauCeti.Algebra.Homology.Homotopy

/-!
# The Koszul complex of a functional attaining one

Left exterior multiplication by any preimage of one contracts the complex.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.koszulComplex

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  (φ : Module.Dual R M) (m : M) (h : φ m = 1)

/-- A vector pairing to one gives a homotopy from the identity to zero. -/
def homotopyOfEqOne : Homotopy (𝟙 (koszulComplex φ)) 0 :=
  (Homotopy.ofEq (by rw [h, one_smul])).trans (smulHomotopy φ m)

/-- The components are left multiplication by the chosen vector. -/
@[simp] theorem homotopyOfEqOne_hom (n : ℕ) :
    (homotopyOfEqOne φ m h).hom n (n + 1) = ModuleCat.ofHom (ExteriorAlgebra.wedgeLeft m n) := by
  simp only [homotopyOfEqOne, Homotopy.trans_hom, Homotopy.ofEq_hom, smulHomotopy_hom]
  exact zero_add (ModuleCat.ofHom (ExteriorAlgebra.wedgeLeft m n))

include h in
/-- If the functional attains one, its Koszul complex is exact in every degree. -/
theorem exactAt_of_eq_one (n : ℕ) : (koszulComplex φ).ExactAt n :=
  (homotopyOfEqOne φ m h).acyclic n

end TauCeti.koszulComplex
