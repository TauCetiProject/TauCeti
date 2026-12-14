/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed.Units

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.RingTheory.RootsOfUnity.Rat

/-!
# Compatible systems of roots of unity in absolutely integrally closed rings

In any absolutely integrally closed commutative ring `A`, every cyclotomic polynomial `Φ_n`
(`n ≠ 0`) has a root, which is a unit; combining this with `ℕ`-rootability of `Aˣ` produces a
compatible system of roots of unity `χ : Multiplicative ℚ →* Aˣ` with `χ (ofAdd 1) = 1` and
`χ (ofAdd (n : ℚ)⁻¹)` a root of `Φ_n`.

## Main results

* `TauCeti.IsAbsolutelyIntegrallyClosed.exists_monoidHom_rat_isRoot_cyclotomic`: in any absolutely
  integrally closed commutative ring `A` and for any `n ≠ 0`, there exists a compatible system
  `χ : Multiplicative ℚ →* Aˣ` with `χ (ofAdd 1) = 1` and `χ (ofAdd (n : ℚ)⁻¹)` a root of `Φ_n`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/ProjectiveLine/ChernClass.lean` (`New.Variety.compatibleRootsOfUnity`).
-/

public section

open Multiplicative

namespace TauCeti.IsAbsolutelyIntegrallyClosed

/-- In an absolutely integrally closed ring `A`, for any `n ≠ 0` there is a compatible system
`χ : Multiplicative ℚ →* Aˣ` with `χ (ofAdd 1) = 1` and `χ (ofAdd (n : ℚ)⁻¹)` a root of `Φ_n`. -/
theorem exists_monoidHom_rat_isRoot_cyclotomic {A : Type*}
    [CommRing A] [TauCeti.IsAbsolutelyIntegrallyClosed A] {n : ℕ} (hn : n ≠ 0) :
    ∃ χ : Multiplicative ℚ →* Aˣ,
      χ (ofAdd 1) = 1 ∧ (Polynomial.cyclotomic n A).IsRoot (χ (ofAdd (n : ℚ)⁻¹) : A) := by
  nontriviality A
  obtain ⟨ζ, hζ⟩ := exists_root (Polynomial.cyclotomic n A) (Polynomial.cyclotomic.monic n A)
    (by rw [Polynomial.natDegree_cyclotomic]; exact Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn))
  let u : Aˣ := Units.ofPowEqOne ζ n
    (Polynomial.isRoot_of_unity_of_root_cyclotomic (Nat.mem_divisors_self n hn) hζ) hn
  obtain ⟨r, hr⟩ := TauCeti.exists_monoidHom_rat_apply_ofAdd_one u
  have hroot : (Polynomial.cyclotomic n A).IsRoot ((r ^ n) (ofAdd (n : ℚ)⁻¹) : A) := by
    simpa [MonoidHom.pow_apply, r.apply_inv_natCast_pow hn, hr, u] using hζ
  exact ⟨r ^ n, apply_ofAdd_one_eq_one_of_isRoot_cyclotomic hroot, hroot⟩

end TauCeti.IsAbsolutelyIntegrallyClosed
