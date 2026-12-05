/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.RepresentationTheory.Irreducible.ScalarGenerators
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
import TauCeti.LinearAlgebra.Eigenspace.Involution
import TauCeti.LinearAlgebra.FixedSubmodule
import TauCeti.LinearAlgebra.Trace.Idempotent
import TauCeti.RepresentationTheory.Intertwining

/-!
# Reflections in the irreducible representations of a dihedral group

In an irreducible representation of `DihedralGroup n` over a field `k` of dimension other than one,
no reflection `sr a` acts by a scalar. Otherwise the adjacent reflection `sr (a + 1)` commutes with
the whole image, since the two reflections generate the group, so it acts by `±1` by Schur's lemma.
Then both generators act by scalars and the representation is a line.

In a two-dimensional irreducible representation, every reflection is therefore an involution other
than `±1`, and both of its eigenspaces for the eigenvalues `1` and `-1` are lines: an involution
with a trivial `±1`-eigenspace is `∓1`. Its trace is `0`, as for the representation
`AddChar.dihedralRep ψ` induced from a character of the rotations (`AddChar.trace_dihedralRep_sr`).
None of this depends on the characteristic of `k`; in characteristic `2` the two eigenspaces are
the same line. Over a field of characteristic zero, a two-dimensional irreducible representation
thus has character value `0` at every reflection, and a reflection fixes a line in it.

## Main results

* `Representation.IsIrreducible.finrank_eq_one_of_sr_eq_smul_one`: an irreducible representation of
  `DihedralGroup n` in which a reflection acts by a scalar is one-dimensional.
* `Representation.IsIrreducible.finrank_eigenspace_sr_eq_one`: in a two-dimensional irreducible
  representation, the `1`- and `-1`-eigenspaces of every reflection are lines.
* `Representation.IsIrreducible.trace_sr_eq_zero`: in a two-dimensional irreducible representation,
  every reflection has trace `0`.
-/

public section

open Module DihedralGroup

namespace Representation.IsIrreducible

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {n : ℕ}
  {ρ : Representation k (DihedralGroup n) V}

/-- **In an irreducible representation of a dihedral group of dimension other than one, no
reflection acts by a scalar.** If `sr a` acts by a scalar, the adjacent reflection `sr (a + 1)`
commutes with the image, as the two generate `DihedralGroup n`
(`TauCeti.closure_dihedralSr_add_one`), so it acts by `±1`
(`Representation.IsIrreducible.eq_one_or_eq_neg_one_of_mul_self_eq_one`). Both
generators then act by scalars. -/
theorem finrank_eq_one_of_sr_eq_smul_one (h : ρ.IsIrreducible) {a : ZMod n} {c : k}
    (hc : ρ (sr a) = c • 1) : finrank k V = 1 := by
  have hS := TauCeti.closure_dihedralSr_add_one a
  have hint := (isIntertwiningMap_iff_of_closure_eq_top ρ ρ hS (ρ (sr (a + 1)))).2 <| by
    rintro g (rfl | rfl) v
    · rw [hc, LinearMap.smul_apply, one_apply_eq_self, map_smul, LinearMap.smul_apply,
        one_apply_eq_self]
    · rfl
  -- `sr (a + 1)` is an involutive equivariant endomorphism, hence `±1` by Schur's lemma
  let T : IntertwiningMap ρ ρ :=
    (ρ (sr (a + 1))).intertwiningMap_of_isIntertwiningMap ρ ρ hint.isIntertwining
  have hT : T * T = 1 := DFunLike.ext _ _ fun v ↦ by
    simp [T, ← mul_apply_eq_comp, ← map_mul]
  refine h.finrank_eq_one_of_closure_eq_top hS ?_
  rintro s (rfl | rfl)
  · exact ⟨c, hc⟩
  · rcases h.eq_one_or_eq_neg_one_of_mul_self_eq_one hT with h1 | h1
    · exact ⟨1, LinearMap.ext fun v ↦ by simpa [T] using DFunLike.congr_fun h1 v⟩
    · exact ⟨-1, LinearMap.ext fun v ↦ by simpa [T] using DFunLike.congr_fun h1 v⟩

/-- **In a two-dimensional irreducible representation of a dihedral group, the eigenspaces of a
reflection are lines.** For `μ * μ = 1`, the `μ`-eigenspace of `sr a` is neither `⊥`, since then
`sr a` would act by `-μ` (`Module.End.eq_neg_smul_one_of_eigenspace_eq_bot`), nor everything,
since then `sr a` would act by `μ`; neither is possible by
`Representation.IsIrreducible.finrank_eq_one_of_sr_eq_smul_one`. This holds in every
characteristic. -/
theorem finrank_eigenspace_sr_eq_one (h : ρ.IsIrreducible) (hV : finrank k V = 2) (a : ZMod n)
    {μ : k} (hμ : μ * μ = 1) : finrank k (Module.End.eigenspace (ρ (sr a)) μ) = 1 := by
  have := Module.finite_of_finrank_eq_succ hV
  have hinv : Function.Involutive (ρ (sr a)) := fun v ↦ by
    rw [← mul_apply_eq_comp, ← map_mul, sr_mul_self, map_one, one_apply_eq_self]
  have h0 : Module.End.eigenspace (ρ (sr a)) μ ≠ ⊥ := fun hb ↦ by
    have := h.finrank_eq_one_of_sr_eq_smul_one
      (Module.End.eq_neg_smul_one_of_eigenspace_eq_bot hinv hμ hb)
    omega
  have htop : Module.End.eigenspace (ρ (sr a)) μ ≠ ⊤ := fun ht ↦ by
    have := h.finrank_eq_one_of_sr_eq_smul_one (a := a) (c := μ) <| by
      simpa only [Module.End.eigenspace_def, LinearMap.ker_eq_top, sub_eq_zero,
        Algebra.algebraMap_eq_smul_one] using ht
    omega
  have hpos := mt Submodule.finrank_eq_zero.1 h0
  have hlt := Submodule.finrank_lt htop
  omega

/-- **In a two-dimensional irreducible representation of a dihedral group, every reflection has
trace `0`.** Its `1`-eigenspace is a line
(`Representation.IsIrreducible.finrank_eigenspace_sr_eq_one`), and
`2 dim ker (1 - σ) = dim V + tr σ` for an involution `σ`
(`TauCeti.LinearMap.two_mul_finrank_ker_one_sub_of_sq_eq_one`). This holds in every
characteristic. -/
theorem trace_sr_eq_zero (h : ρ.IsIrreducible) (hV : finrank k V = 2) (a : ZMod n) :
    LinearMap.trace k V (ρ (sr a)) = 0 := by
  have := Module.finite_of_finrank_eq_succ hV
  have htr := TauCeti.LinearMap.two_mul_finrank_ker_one_sub_of_sq_eq_one
    (σ := ρ (sr a)) (by rw [sq, ← map_mul, sr_mul_self, map_one])
  rw [Module.End.ker_one_sub_eq_eigenspace_one, h.finrank_eigenspace_sr_eq_one hV a (one_mul 1),
    hV] at htr
  push_cast at htr
  linear_combination -htr

end Representation.IsIrreducible
