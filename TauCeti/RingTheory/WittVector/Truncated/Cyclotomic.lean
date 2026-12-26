/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Truncated.Teichmuller
public import TauCeti.RingTheory.WittVector.Truncated.Verschiebung

import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import TauCeti.Algebra.Regular.NatCast
import TauCeti.Algebra.Ring.GeomSum

/-!
# Cyclotomic sums in truncated Witt rings

If `z` satisfies the `p`-th cyclotomic polynomial, the sum of the first `p` powers of
its Teichmüller representative is `V(1)`. We compute ghost components over the universal
ring `ℤ[X]/(Φ_p)` so that the identity also applies to rings with `p`-torsion.
-/

public section

namespace TruncatedWittVector

open Finset Polynomial

/-- If `1 + z + ⋯ + z^(p-1) = 0`, then `1 + [z] + ⋯ + [z]^(p-1) = V(1)` at each positive
length, where `[z]` is the Teichmüller representative. -/
theorem geom_sum_teichmuller_eq_verschiebung_one {p : ℕ} [Fact p.Prime]
    {A : Type*} [CommRing A] {z : A} (hz : ∑ j ∈ range p, z ^ j = 0) (r : ℕ) :
    ∑ j ∈ range p, teichmuller p (r + 1) z ^ j = verschiebung r 1 := by
  let ζ := AdjoinRoot.root (cyclotomic p ℤ)
  have hζ : ∑ j ∈ range p, ζ ^ j = 0 := by
    have h : aeval ζ (cyclotomic p ℤ) = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    simpa only [cyclotomic_prime, map_sum, map_pow, aeval_X] using h
  have hsum : ∑ j ∈ range p, teichmuller p (r + 1) ζ ^ j = verschiebung r 1 := by
    have := (cyclotomic.monic p ℤ).free_adjoinRoot
    have := HasUniqueDiv.of_isTorsionFree ℤ (AdjoinRoot (cyclotomic p ℤ))
    apply ghostComponents_injective
      (TauCeti.natCast_mem_nonZeroDivisors (Fact.out : p.Prime).ne_zero)
    funext i
    dsimp only
    simp only [map_sum, map_pow, ← wittVector_truncate_teichmuller,
      ghostComponent_wittVector_truncate, WittVector.ghostComponent_teichmuller]
    cases i using Fin.cases with
    | zero => simpa only [Fin.val_zero, pow_zero, pow_one, ghostComponent_zero,
        verschiebung_coeff_zero] using hζ
    | succ i =>
      simp [Fin.val_succ, pow_succ', pow_mul, TauCeti.pow_eq_one_of_geom_sum_eq_zero hζ]
  have heval : (cyclotomic p ℤ).eval₂ (algebraMap ℤ A) z = 0 := by
    rw [← aeval_def, cyclotomic_prime]
    simpa only [map_sum, map_pow, aeval_X] using hz
  simpa only [map_sum, map_pow, map_teichmuller, ζ, AdjoinRoot.lift_root, map_verschiebung,
    map_one] using congrArg (map (r + 1) (AdjoinRoot.lift _ _ heval)) hsum

end TruncatedWittVector
