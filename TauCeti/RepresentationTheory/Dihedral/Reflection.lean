/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.RepresentationTheory.Subrepresentation.Eigenvector
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
import TauCeti.LinearAlgebra.Eigenspace.Involution
import TauCeti.LinearAlgebra.Eigenspace.Trace
import TauCeti.RepresentationTheory.Intertwining

/-!
# Reflections in the irreducible representations of a dihedral group

In an irreducible representation of `DihedralGroup n` over a field `k` of dimension other than one,
no reflection `sr a` acts by a scalar. Otherwise the adjacent reflection `sr (a + 1)` commutes with
the whole image, since the two reflections generate the group, so it acts by `±1` by Schur's lemma.
Then both generators act by scalars and the representation is a line.

In a two-dimensional irreducible representation, every reflection is therefore an involution that
is not a scalar, so both of its eigenspaces for the eigenvalues `1` and `-1` are lines and its trace
is `0` (`Module.End.finrank_eigenspace_eq_one_of_involutive_of_finrank_eq_two`,
`Module.End.trace_eq_zero_of_involutive_of_finrank_eq_two`). The trace is the same as for the
representation `AddChar.dihedralRep ψ` induced from a character of the rotations
(`AddChar.trace_dihedralRep_sr`).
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
  -- `sr (a + 1)` is an involution commuting with the image, hence `±1` by Schur's lemma
  have hpm := h.eq_one_or_eq_neg_one_of_commute_of_mul_self_eq_one
    (fun g ↦ LinearMap.ext (hint.isIntertwining g)) (by rw [← map_mul, sr_mul_self, map_one])
  have := h.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine h.finrank_eq_one_of_closure_eq_top hS hv ?_
  rintro s (rfl | rfl)
  · exact ⟨c, by rw [hc, LinearMap.smul_apply, one_apply_eq_self]⟩
  · rcases hpm with h1 | h1
    · exact ⟨1, by rw [h1, one_apply_eq_self, one_smul]⟩
    · exact ⟨-1, by rw [h1, LinearMap.neg_apply, one_apply_eq_self, neg_one_smul]⟩

/-- **In a two-dimensional irreducible representation of a dihedral group, the eigenspaces of a
reflection are lines.** The reflection `sr a` is an involution, and it is not a scalar by
`Representation.IsIrreducible.finrank_eq_one_of_sr_eq_smul_one`, so for `μ * μ = 1` its
`μ`-eigenspace is a line (`Module.End.finrank_eigenspace_eq_one_of_involutive_of_finrank_eq_two`).
This holds in every characteristic. -/
theorem finrank_eigenspace_sr_eq_one (h : ρ.IsIrreducible) (hV : finrank k V = 2) (a : ZMod n)
    {μ : k} (hμ : μ * μ = 1) : finrank k (Module.End.eigenspace (ρ (sr a)) μ) = 1 :=
  Module.End.finrank_eigenspace_eq_one_of_involutive_of_finrank_eq_two
    (fun v ↦ by simpa only [inv_sr] using ρ.self_inv_apply (sr a) v) hV
    (fun _ hc ↦ by have := h.finrank_eq_one_of_sr_eq_smul_one hc; omega) hμ

/-- **In a two-dimensional irreducible representation of a dihedral group, every reflection has
trace `0`.** The reflection `sr a` is an involution, and it is not a scalar by
`Representation.IsIrreducible.finrank_eq_one_of_sr_eq_smul_one`, so its trace is `0`
(`Module.End.trace_eq_zero_of_involutive_of_finrank_eq_two`). This holds in every
characteristic. -/
theorem trace_sr_eq_zero (h : ρ.IsIrreducible) (hV : finrank k V = 2) (a : ZMod n) :
    LinearMap.trace k V (ρ (sr a)) = 0 :=
  Module.End.trace_eq_zero_of_involutive_of_finrank_eq_two
    (fun v ↦ by simpa only [inv_sr] using ρ.self_inv_apply (sr a) v) hV
    (fun _ hc ↦ by have := h.finrank_eq_one_of_sr_eq_smul_one hc; omega)

end Representation.IsIrreducible
