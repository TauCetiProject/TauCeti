/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.LocalRing.Defs
import TauCeti.LinearAlgebra.Dual.MulLeft
import TauCeti.RingTheory.Jacobson.Spectrum
import TauCeti.RingTheory.LocalRing.Residue

/-!
# Characters of a local algebra factor through left multiplication

Let `B` be a local algebra over a field `k`, not necessarily commutative, and `t` a nonzero element
of `B`. The kernel of a `k`-algebra map `z : B → k` consists of the nonunits, so `z` factors
through left multiplication by `t`: `z b = γ (t * b)` for a `k`-linear functional `γ`. This is a
case of `TauCeti.exists_dual_mul_eq`, which holds for functionals on any `k`-algebra that vanish on
the nonunits.

## Main results

* `TauCeti.IsLocalRing.exists_dual_mul_eq_algHom`: a `k`-algebra map `B → k` on a local algebra `B`
  is `b ↦ γ (t * b)` for some functional `γ`.

## References

Adapted from `New.Variety.exists_dual_mul_eq` in `src/Lib/Shimura/Deformation/TangentCount.lean`
of leanprover-community/riemann-hypothesis
(<https://github.com/leanprover-community/riemann-hypothesis>, commit `bc0e48a9c6`, Apache 2.0).
-/

public section

namespace TauCeti

variable {k B : Type*} [Field k] [Ring B] [Algebra k B] {t : B}

/-- Let `B` be a local algebra over a field `k`, not necessarily commutative, `t` a nonzero element
of `B` and `z : B →ₐ[k] k`. Then there is a `k`-linear functional `γ` on `B` with
`γ (t * b) = z b` for every `b`. -/
theorem IsLocalRing.exists_dual_mul_eq_algHom [IsLocalRing B] (ht : t ≠ 0) (z : B →ₐ[k] k) :
    ∃ γ : Module.Dual k B, ∀ b, γ (t * b) = z b :=
  -- The nonunits of a local ring form its Jacobson radical, which every character kills.
  exists_dual_mul_eq ht z.toLinearMap fun _ hm ↦
    z.apply_eq_zero_of_mem_jacobson (mem_jacobson_iff_not_isUnit.mpr hm)

end TauCeti
