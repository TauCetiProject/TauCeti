/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.CartierDescent.Kernel
public import TauCeti.RingTheory.Derivation.PCurvature.Cartier

/-!
# Cartier descent in coordinates: injectivity

Let `A` be an `R`-algebra of prime characteristic `p`, with Frobenius image `A' = R[A ^ p]`. Assume
that `Ω[A⁄R]` has a basis of exact differentials `d (s i)` and that the `s i` generate `A` over
`A'`, as for a polynomial ring. For any connection on an `A`-module `M`,
`TauCeti.ModuleConnection.cartierComparison_injective` proves that the Cartier comparison
from the scalar extension of the horizontal sections is injective. This requires neither
flatness nor vanishing of the `p`-curvature. The converse for the canonical connection is in
`TauCeti.RingTheory.Connection.CartierDescent.Kernel`.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Theorem 5.1.
-/

public section

namespace TauCeti.ModuleConnection

variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] {p : ℕ} [Fact p.Prime] [CharP A p]
  {b : Module.Basis ι A Ω[A⁄R]} {s : ι → A} (hb : ∀ i, KaehlerDifferential.D R A (s i) = b i)
  (hs : Algebra.adjoin (frobeniusImage R A p) (Set.range s) = ⊤)
include hb hs

/-- The Cartier comparison map is injective when the coordinates generate the algebra over
the Frobenius image and their differentials form a basis. -/
theorem cartierComparison_injective {M : Type*} [AddCommGroup M]
    [Module A M] [Module R M] [IsScalarTower R A M]
    (c : ModuleConnection (KaehlerDifferential.D R A) M) :
    Function.Injective (c.cartierComparison p) := by
  rw [cartierComparison_def]
  classical
  exact liftBaseChange_injective_of_apply_eq_zero (b.dualDerivation_apply_of_kaehlerD_eq hb) hs
    (E := fun i ↦ (c.evalDerivation (b.dualDerivation i)).toAddMonoidHom)
    (fun i a m ↦ c.evalDerivation_leibniz _ a m)
    (c.horizontalSectionsOverFrobenius p).injective_subtype
    fun i m ↦ c.evalDerivation_apply_eq_zero_of_apply_eq_zero _
      (c.apply_horizontalSectionsOverFrobenius p m)

end TauCeti.ModuleConnection
