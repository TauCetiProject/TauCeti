/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Functionals on a local algebra that factor through a multiplication

Let `B` be a local algebra over a field `k` and `t` a nonzero element of `B`. Every element `a`
with `t * a = 0` lies in the maximal ideal, since otherwise it is a unit and `t = 0`. So every
`k`-linear functional `l` on `B` that vanishes on the maximal ideal vanishes on the kernel of
multiplication by `t`, and therefore factors through it: `l b = γ (t * b)` for a functional `γ`.
This applies to a `k`-algebra map `B → k`, whose kernel is the maximal ideal.

## Main results

* `TauCeti.IsLocalRing.exists_dual_mul_eq`: a functional vanishing on the maximal ideal is
  `b ↦ γ (t * b)` for some functional `γ`.
* `TauCeti.IsLocalRing.exists_dual_mul_eq_algHom`: the same for a `k`-algebra map `B → k`.

## References

Adapted from `New.Variety.exists_dual_mul_eq` in `src/Lib/Shimura/Deformation/TangentCount.lean`
of leanprover-community/riemann-hypothesis
(<https://github.com/leanprover-community/riemann-hypothesis>, commit `bc0e48a9c6`, Apache 2.0).
-/

public section

namespace TauCeti.IsLocalRing

open _root_.IsLocalRing

variable {k B : Type*} [Field k] [CommRing B] [Algebra k B] [IsLocalRing B] {t : B}

/-- Let `B` be a local algebra over a field `k`, `t` a nonzero element of `B` and `l` a
`k`-linear functional on `B` that vanishes on the maximal ideal. Then there is a functional `γ`
with `γ (t * b) = l b` for every `b`. -/
theorem exists_dual_mul_eq (ht : t ≠ 0) (l : Module.Dual k B)
    (hl : ∀ m ∈ maximalIdeal B, l m = 0) : ∃ γ : Module.Dual k B, ∀ b, γ (t * b) = l b := by
  -- `l` vanishes on the kernel of multiplication by `t`, which is in the maximal ideal.
  have h_ker : l ∈ (LinearMap.mulLeft k t).ker.dualAnnihilator :=
    (Submodule.mem_dualAnnihilator l).mpr fun a ha ↦ by
      rw [LinearMap.mem_ker, LinearMap.mulLeft_apply] at ha
      exact hl a ((mem_maximalIdeal a).mpr
        (mem_nonunits_iff.mpr fun hu ↦ ht (hu.mul_left_eq_zero.mp ha)))
  obtain ⟨γ, hγ⟩ := (LinearMap.mulLeft k t).range_dualMap_eq_dualAnnihilator_ker.ge h_ker
  refine ⟨γ, fun b ↦ ?_⟩
  rw [← hγ, LinearMap.dualMap_apply, LinearMap.mulLeft_apply]

/-- Let `B` be a local algebra over a field `k`, `t` a nonzero element of `B` and `z : B →ₐ[k] k`.
Then there is a `k`-linear functional `γ` on `B` with `γ (t * b) = z b` for every `b`. -/
theorem exists_dual_mul_eq_algHom (ht : t ≠ 0) (z : B →ₐ[k] k) :
    ∃ γ : Module.Dual k B, ∀ b, γ (t * b) = z b :=
  exists_dual_mul_eq ht z.toLinearMap fun _ hm ↦ RingHom.mem_ker.mp
    ((ker_eq_maximalIdeal z.toRingHom fun c ↦ ⟨algebraMap k B c, z.commutes c⟩).ge hm)

end TauCeti.IsLocalRing
