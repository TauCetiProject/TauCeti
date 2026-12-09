/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.OrderedEval
public import TauCeti.RingTheory.MvPolynomial.WeightFiltration
public import TauCeti.Data.Finsupp.Weight

/-!
# Ordered evaluation and natural weight filtrations

Ordered evaluation in an integer-filtered algebra respects natural polynomial weight bounds.
-/

public section

namespace TauCeti

variable {R B : Type*} [CommSemiring R] [Semiring B] [Algebra R B]
  {F : ℤ → Submodule R B} [SetLike.GradedMonoid F] {m : ℕ} {w : Fin m → ℕ}
  (hF : Monotone F)
include hF

/-- Ordered evaluation at elements `b t ∈ F (w t)` of a polynomial of weight at most `D` lies
in `F D`. -/
theorem orderedProdEval_mem_of_mem_weightFiltration (b : ∀ t, F (w t))
    {q : MvPolynomial (Fin m) R} {D : ℕ} (hq : q ∈ MvPolynomial.weightFiltration R w D) :
    orderedProdEval (fun t ↦ (b t : B)) q ∈ F D :=
  orderedProdEval_mem_of_weight_le F hF (w := fun t ↦ (w t : ℤ)) (fun t ↦ (b t).property)
    fun d hd ↦ by
      have hcast : Finsupp.weight (fun t ↦ (w t : ℤ)) d = (Finsupp.weight w d : ℤ) :=
        Finsupp.weight_comp (Nat.castAddMonoidHom ℤ) w d
      rw [hcast]
      exact_mod_cast MvPolynomial.mem_weightFiltration_iff.mp hq d hd

end TauCeti
