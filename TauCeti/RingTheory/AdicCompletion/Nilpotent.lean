/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Module.Submodule.Pointwise.IdealSpanSingletonPow

/-!
# Completeness for a terminating adic filtration

If a power of an ideal annihilates a module, its adic filtration terminates and every Cauchy
sequence is eventually constant. In particular, the quotients `M / IᵏM` are `I`-adically complete
(`TauCeti.isAdicComplete_quotient_pow_smul_top`), and quotients by powers of an ideal are complete
for the image ideal, so Mathlib's completeness criterion makes these pairs henselian. For a
principal ideal `(r)` it is enough that a power of `r` kills every element of the module
(`TauCeti.isAdicComplete_of_forall_pow_smul_eq_zero`).
-/

public section

namespace TauCeti

variable {R : Type*} [CommRing R] {I : Ideal R}
  {M : Type*} [AddCommGroup M] [Module R M]

/-- A module annihilated by a power of `I` is `I`-adically complete. -/
theorem isAdicComplete_of_pow_smul_eq_bot {k : ℕ}
    (hk : I ^ k • (⊤ : Submodule R M) = ⊥) : IsAdicComplete I M where
  haus' x hx := by simpa [hk] using hx k
  prec' f hf := by
    refine ⟨f k, fun n ↦ ?_⟩
    rcases le_total n k with h | h
    · exact hf h
    · have heq : f k = f n := by simpa [hk] using hf h
      rw [heq]

/-- A module killed by a power of `r` is complete for `(r)`. -/
theorem isAdicComplete_of_forall_pow_smul_eq_zero {r : R} {n : ℕ} (h : ∀ x : M, r ^ n • x = 0) :
    IsAdicComplete (Ideal.span {r}) M := by
  refine isAdicComplete_of_pow_smul_eq_bot (k := n) ?_
  rw [Submodule.ideal_span_singleton_pow_smul, Submodule.eq_bot_iff]
  intro y hy
  obtain ⟨x, -, rfl⟩ := Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.mp hy
  exact h x

/-- The quotient `M / IᵏM` is `I`-adically complete. -/
instance isAdicComplete_quotient_pow_smul_top (k : ℕ) :
    IsAdicComplete I (M ⧸ (I ^ k • ⊤ : Submodule R M)) :=
  isAdicComplete_of_pow_smul_eq_bot (k := k) <| le_bot_iff.1 <|
    Submodule.smul_le.2 fun r hr x _ ↦ by
      simpa using Module.isTorsionBySet_quotient_ideal_smul M (I ^ k) (x := x) (a := ⟨r, hr⟩)

end TauCeti
