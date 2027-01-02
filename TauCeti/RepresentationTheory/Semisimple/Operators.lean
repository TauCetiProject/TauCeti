/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.LinearAlgebra.JordanChevalley.Functoriality

/-!
# Semisimplicity of operators in representations

This file transfers semisimplicity through the operator identities supplied by a representation.
In particular, a conjugate of a positive power acts semisimply whenever the original group
element does; this is used for the diagonal cusp blocks in induced representations.
-/

public section

namespace Representation

open LinearMap.GeneralLinearGroup

/-- Conjugating a power of a group element with semisimple action preserves semisimplicity. -/
theorem isSemisimple_conj_pow {K G V : Type*} [Field K] [Group G]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : Representation K G V) {g : G} (hg : Module.End.IsSemisimple (ρ g))
    (δ : G) (n : ℕ) :
    Module.End.IsSemisimple (ρ (δ * g ^ n * δ⁻¹)) := by
  have hg' : IsSemisimple (ρ.asGroupHom g) := by
    simpa only [isSemisimple_def, Representation.asGroupHom_apply] using hg
  have h : IsSemisimple (ρ.asGroupHom (δ * g ^ n * δ⁻¹)) := by
    rw [map_mul, map_mul, map_pow, map_inv]
    exact (isSemisimple_conj_iff (ρ.asGroupHom g ^ n) (ρ.asGroupHom δ)).mpr (hg'.pow n)
  simpa only [isSemisimple_def, Representation.asGroupHom_apply] using h

end Representation
