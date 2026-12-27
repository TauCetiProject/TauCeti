/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.DeRham.Cartier.Lift
import TauCeti.RingTheory.Derivation.PCurvature.RankOne

/-!
# The local Cartier calculation on one-forms

Katz's calculation (1972, Calculation 3.5.5) on one-forms reduces to Hochschild's identity
on the coordinate basis. The derivation on coefficients need not be relative. Only the
values of the two contractions on the basis enter the formula.
-/

public section

open TauCeti.KaehlerDeRham

namespace Derivation

variable {k R B σ : Type*} [CommRing k] [CommRing R] [CommRing B] [Algebra k B] [Algebra R B]

/-- Evaluate the local Cartier lift against two linear forms taking the values of `P`
and its `p`-fold iterate on the coordinates. For a second lift `Q` killing the coordinates,
these are the contractions by `P - Q` and `P^p - Q^p` on the basis of coordinate differentials. -/
theorem iterate_cartierLiftOneForm_sub (P : Derivation k B B) {p : ℕ} [Fact p.Prime] [CharP B p]
    {b : Module.Basis σ B Ω[B⁄R]} {x : σ → B} {u v : Ω[B⁄R] →ₗ[B] B}
    (hu : ∀ i, u (b i) = P (x i)) (hv : ∀ i, v (b i) = P^[p] (x i)) (ω : Ω[B⁄R]) :
    P^[p - 1] (u (cartierLiftOneForm p b x ω)) - v (cartierLiftOneForm p b x ω) =
      -(u ω) ^ p := by
  have hω : ω ∈ Submodule.span B (Set.range b) := by rw [b.span_eq]; exact Submodule.mem_top
  induction hω using Submodule.span_induction with
  | mem _ hi =>
    obtain ⟨i, rfl⟩ := hi
    simpa only [cartierLiftOneForm_apply_basis, LinearMap.map_smul, smul_eq_mul, hu, hv] using
      P.iterate_pow_mul_sub_pow_mul_iterate p (x i)
  | zero => simp [iterate_map_zero, (Fact.out : p.Prime).ne_zero]
  | add a c _ _ ha hc =>
    rw [map_add, map_add, map_add, iterate_map_add, add_sub_add_comm, ha, hc, map_add,
      add_pow_char, neg_add]
  | smul a c _ hc =>
    have ha := P.map_pow_eq_zero_of_natCast_eq_zero (CharP.cast_eq_zero B p) a
    simp only [map_smulₛₗ, frobenius_def, RingHom.id_apply, smul_eq_mul]
    rw [P.iterate_apply_mul_of_apply_eq_zero ha, ← mul_sub, hc, mul_neg, mul_pow]

end Derivation
