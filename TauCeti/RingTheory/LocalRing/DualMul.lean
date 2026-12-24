/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.Ideal.Nonunits
public import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Functionals vanishing on the nonunits factor through left multiplication

Let `B` be an algebra over a field `k`, not necessarily commutative, and `t` a nonzero element of
`B`. An element `a` with `t * a = 0` is not a unit, since otherwise `t = 0`. So every `k`-linear
functional `l` on `B` that vanishes on the nonunits vanishes on the kernel of left multiplication
by `t`, and therefore factors through it: `l b = γ (t * b)` for a functional `γ`. When `B` is
local this applies to a `k`-algebra map `B → k`, whose kernel consists of the nonunits.

## Main results

* `TauCeti.exists_dual_mul_eq`: a functional vanishing on the nonunits is `b ↦ γ (t * b)` for
  some functional `γ`.
* `TauCeti.IsLocalRing.exists_dual_mul_eq_algHom`: the same for a `k`-algebra map `B → k` on a
  local algebra `B`.

## References

Adapted from `New.Variety.exists_dual_mul_eq` in `src/Lib/Shimura/Deformation/TangentCount.lean`
of leanprover-community/riemann-hypothesis
(<https://github.com/leanprover-community/riemann-hypothesis>, commit `bc0e48a9c6`, Apache 2.0).
-/

public section

namespace TauCeti

variable {k B : Type*} [Field k] [Ring B] [Algebra k B] {t : B}

/-- Let `B` be an algebra over a field `k`, `t` a nonzero element of `B` and `l` a `k`-linear
functional on `B` that vanishes on the nonunits. Then there is a functional `γ` with
`γ (t * b) = l b` for every `b`. For commutative local `B`, the nonunits are the elements of the
maximal ideal, by `IsLocalRing.mem_maximalIdeal`. -/
theorem exists_dual_mul_eq (ht : t ≠ 0) (l : Module.Dual k B)
    (hl : ∀ m ∈ nonunits B, l m = 0) : ∃ γ : Module.Dual k B, ∀ b, γ (t * b) = l b := by
  -- `l` vanishes on the kernel of left multiplication by `t`, which consists of nonunits.
  have h_ker : l ∈ (LinearMap.mulLeft k t).ker.dualAnnihilator :=
    (Submodule.mem_dualAnnihilator l).mpr fun a ha ↦ by
      rw [LinearMap.mem_ker, LinearMap.mulLeft_apply] at ha
      exact hl a (mem_nonunits_iff.mpr fun hu ↦ ht (hu.mul_left_eq_zero.mp ha))
  obtain ⟨γ, hγ⟩ := (LinearMap.mulLeft k t).range_dualMap_eq_dualAnnihilator_ker.ge h_ker
  refine ⟨γ, fun b ↦ ?_⟩
  rw [← hγ, LinearMap.dualMap_apply, LinearMap.mulLeft_apply]

/-- Let `B` be a local algebra over a field `k`, not necessarily commutative, `t` a nonzero element
of `B` and `z : B →ₐ[k] k`. Then there is a `k`-linear functional `γ` on `B` with
`γ (t * b) = z b` for every `b`. -/
theorem IsLocalRing.exists_dual_mul_eq_algHom [IsLocalRing B] (ht : t ≠ 0) (z : B →ₐ[k] k) :
    ∃ γ : Module.Dual k B, ∀ b, γ (t * b) = z b := by
  refine exists_dual_mul_eq ht z.toLinearMap fun m hm ↦ ?_
  by_contra hzm
  rw [AlgHom.toLinearMap_apply] at hzm
  -- If `z m ≠ 0`, then `z` kills `1 - (z m)⁻¹ • m`, so locality makes `(z m)⁻¹ • m` a unit.
  have h_unit : IsUnit ((Units.mk0 (z m) hzm)⁻¹ • m) :=
    (IsLocalRing.isUnit_or_isUnit_one_sub_self _).resolve_right fun hu ↦
      (hu.map z).ne_zero (by simp [Units.smul_def, hzm])
  exact hm ((isUnit_smul_iff _ m).mp h_unit)

end TauCeti
