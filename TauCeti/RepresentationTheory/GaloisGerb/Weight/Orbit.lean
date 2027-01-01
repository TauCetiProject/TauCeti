/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GaloisGerb.Weight.Basic
public import Mathlib.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.Galois.OpenSubgroup

/-!
# Rank of a gerb representation supported on one orbit

For a finite Galois extension and weights in the orbit of `x`,
`finrank_eq_finrank_fixedField_mul_of_weights_subset` expresses the dimension as the
degree of the stabilizer fixed field times the dimension at `x`.

## References

* P. Scholze, *p-adic geometry, ICM 2018*,
  Construction 9.3, for the context of global isocrystals.
-/

public section

open Module MulAction

namespace GroupExtension.GerbRep

variable {F K X E : Type*} [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    [DecidableEq X] {ρ : Representation ℤ (K ≃ₐ[F] K) X} (V : GerbRep S ρ)

/-- Over a finite Galois extension, if every weight is in the orbit of `x`, the dimension
is the degree of the fixed field of its stabilizer times the dimension at `x`. -/
theorem finrank_eq_finrank_fixedField_mul_of_weights_subset [FiniteDimensional F K]
    [IsGalois F K] (x : X) :
    letI := MulAction.compHom X ρ
    (∀ y ∈ V.weights, y ∈ orbit (K ≃ₐ[F] K) x) →
      finrank K V.toEquivariant =
        finrank F (IntermediateField.fixedField (stabilizer (K ≃ₐ[F] K) x)) *
          finrank K (V.grading.piece x) := by
  let := MulAction.compHom X ρ
  intro h
  rw [IntermediateField.finrank_fixedField_stabilizer_of_isOpen (isOpen_discrete _),
    Nat.card_coe_set_eq]
  exact V.finrank_eq_ncard_orbit_mul_of_weights_subset x h

end GroupExtension.GerbRep
