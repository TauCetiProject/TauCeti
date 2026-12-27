/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Seminormal.Basic
public import TauCeti.Algebra.DualNumber.Polynomial
import TauCeti.RingTheory.Polynomial.Cusp
import TauCeti.RingTheory.Polynomial.Nilpotent
import TauCeti.RingTheory.Nilpotent.Reduced

/-!
# An equalizer with nonreduced codomain

The equalizer of evaluation at ε and at zero in the dual numbers is the subring
generated over the coefficient ring by X² and X³ (`Polynomial.eqLocus_aeval_eps_zero`).
For a nontrivial reduced coefficient ring it fails to be seminormal
(`Polynomial.not_isSeminormalRing_eqLocus_aeval_eps_zero`). Over ℚ the source
polynomial ring is seminormal, so the example detects the need for reducedness
of the codomain.

## References

* K. Kedlaya and R. Liu, *Relative p-adic Hodge theory II: imperfect period rings*,
  Definition 1.4.1, p. 19, for seminormality.
* Tau Ceti, `DualNumber.aeval_eps` and `Polynomial.mem_adjoin_X_sq_X_pow_three_iff`.
-/

public section

namespace Polynomial

/-- Evaluation at ε and at zero in the dual numbers agree exactly on the cusp subring. -/
theorem eqLocus_aeval_eps_zero (R : Type*) [CommRing R] :
    (aeval (R := R) (DualNumber.eps : DualNumber R)).toRingHom.eqLocus
      (aeval (R := R) (0 : DualNumber R)).toRingHom =
    (Algebra.adjoin R {(X : R[X]) ^ 2, X ^ 3}).toSubring := by
  ext p
  rw [RingHom.mem_eqLocus, Subalgebra.mem_toSubring, mem_adjoin_X_sq_X_pow_three_iff]
  -- The two ring homomorphisms are the underlying maps of the evaluation algebra maps.
  change aeval (DualNumber.eps : DualNumber R) p = aeval (0 : DualNumber R) p ↔ p.coeff 1 = 0
  rw [DualNumber.aeval_eps, ← coeff_zero_eq_aeval_zero', TrivSqZeroExt.algebraMap_eq_inl]
  constructor
  · intro h
    simpa using congrArg TrivSqZeroExt.snd h
  · intro h
    ext <;> simp [h]

/-- For nontrivial reduced coefficients, the equalizer of evaluation at ε and at zero
is not seminormal. Its elements X³ and X² have no common square–cube root in the subring. -/
theorem not_isSeminormalRing_eqLocus_aeval_eps_zero (R : Type*) [CommRing R]
    [Nontrivial R] [IsReduced R] :
    ¬ TauCeti.IsSeminormalRing ((aeval (R := R) (DualNumber.eps : DualNumber R)).toRingHom.eqLocus
      (aeval (R := R) (0 : DualNumber R)).toRingHom) := by
  rw [eqLocus_aeval_eps_zero]
  intro h
  let S := (Algebra.adjoin R {(X : R[X]) ^ 2, X ^ 3}).toSubring
  have hx : (X : R[X]) ^ 3 ∈ S := Algebra.subset_adjoin (by simp)
  have hy : (X : R[X]) ^ 2 ∈ S := Algebra.subset_adjoin (by simp)
  obtain ⟨z, hz₃, hz₂⟩ := h.exists_eq_pow (⟨_, hx⟩ : S) (⟨_, hy⟩ : S) (by
    apply Subtype.ext
    simp only [Subring.coe_pow, ← pow_mul])
  have hz : (X : R[X]) = z.val := TauCeti.eq_of_sq_eq_sq_of_pow_three_eq
    (by simpa only [Subring.coe_pow] using congrArg Subtype.val hz₂)
    (by simpa only [Subring.coe_pow] using congrArg Subtype.val hz₃)
  have hm : (X : R[X]) ∈ S := hz ▸ z.property
  exact (one_ne_zero : (1 : R) ≠ 0) (by simpa using mem_adjoin_X_sq_X_pow_three_iff.mp hm)

end Polynomial
