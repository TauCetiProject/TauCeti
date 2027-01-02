/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Completeness for a terminating adic filtration

If a power of an ideal annihilates a module, its adic filtration terminates and every Cauchy
sequence is eventually constant. In particular, the quotients `M / IᵏM` are `I`-adically complete
(`TauCeti.isAdicComplete_quotient_pow_smul_top`), and quotients by powers of an ideal are complete
for the image ideal (`TauCeti.isAdicComplete_map_mk_pow`), so Mathlib's completeness criterion
makes these pairs henselian.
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

/-- The quotient `M / IᵏM` is `I`-adically complete. -/
instance isAdicComplete_quotient_pow_smul_top (k : ℕ) :
    IsAdicComplete I (M ⧸ (I ^ k • ⊤ : Submodule R M)) :=
  isAdicComplete_of_pow_smul_eq_bot (k := k) <| le_bot_iff.1 <|
    Submodule.smul_le.2 fun r hr x _ ↦ by
      simpa using Module.isTorsionBySet_quotient_ideal_smul M (I ^ k) (x := x) (a := ⟨r, hr⟩)

/-- The quotient ring `R ⧸ Iᵏ` is complete for the image of `I`. -/
instance isAdicComplete_map_mk_pow (k : ℕ) :
    IsAdicComplete (I.map (Ideal.Quotient.mk (I ^ k))) (R ⧸ I ^ k) :=
  isAdicComplete_of_pow_smul_eq_bot (k := k) <| by
    rw [← Ideal.map_pow, Ideal.map_quotient_self, Submodule.bot_smul]

end TauCeti
