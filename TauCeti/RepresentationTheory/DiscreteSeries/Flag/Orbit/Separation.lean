/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.Flag.Orbit
import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact

/-!
# Unitary matrices outside the open orbit

Let `ε` be a sign vector and `o` an order. A unitary matrix with no nonzero entry between indices of
opposite signs lies in `U(ε)`, hence in the open orbit `U(ε) B` of the flags of `o`. By compactness
of the unitary group, every unitary matrix outside the open orbit has an entry between opposite
signs whose absolute value is at least some `r > 0` that depends only on `ε` and `o`.

## Main results

* `TauCeti.DiscreteSeries.exists_pos_forall_exists_le_norm_of_notMem_openFlagOrbit`: the lower
  bound for an entry between opposite signs.

## Provenance

Adapted from `New.Orbital.exists_entry_large_outside_orbit` in
`src/Lib/DiscreteSeries/Character/OpenOrbitIntegral.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean).
-/

public section

open Matrix

namespace TauCeti.DiscreteSeries

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A unitary matrix without nonzero entries between indices of opposite signs lies in the open
orbit. -/
private theorem mem_openFlagOrbit_of_forall_eq_zero {ε : n → ℤˣ} (o : n → ℤ)
    {u : Matrix.unitaryGroup n ℂ} (hu : ∀ i j, ε i ≠ ε j → (u : Matrix n n ℂ) i j = 0) :
    (u : Matrix n n ℂ) ∈ openFlagOrbit ε o := by
  have hmem : Unitary.toUnits u ∈ Fock.unitaryGroup ε := Fock.maxCompact_le_unitaryGroup ε
    (Fock.mem_maxCompact_iff_mem_unitaryGroup_and_mem_blockDiagonalSubalgebra.2
      ⟨u.property, Fock.mem_blockDiagonalSubalgebra_iff_apply_eq_zero.2 hu⟩)
  simpa using coe_mul_mem_openFlagOrbit hmem (one_mem (blockTriangularGroup ℂ o))

/-- **Unitary matrices outside the open orbit.** There is `r > 0`, depending on the signs `ε` and
the order `o`, such that every unitary matrix `u` outside the open orbit `U(ε) B` has an entry
`u i j` with `ε i ≠ ε j` and `r ≤ ‖u i j‖`. -/
theorem exists_pos_forall_exists_le_norm_of_notMem_openFlagOrbit (ε : n → ℤˣ) (o : n → ℤ) :
    ∃ r : ℝ, 0 < r ∧ ∀ u : Matrix.unitaryGroup n ℂ, (u : Matrix n n ℂ) ∉ openFlagOrbit ε o →
      ∃ i j, ε i ≠ ε j ∧ r ≤ ‖(u : Matrix n n ℂ) i j‖ := by
  -- `Z u` consists of the entries of `u` between opposite signs, with the maximum norm.
  let Z (u : Matrix.unitaryGroup n ℂ) (p : n × n) : ℂ :=
    if ε p.1 ≠ ε p.2 then (u : Matrix n n ℂ) p.1 p.2 else 0
  have hZ : Continuous Z := continuous_pi fun p ↦ by
    by_cases hp : ε p.1 = ε p.2
    · simpa [Z, hp] using continuous_const
    · simpa [Z, hp] using continuous_subtypeVal.matrix_elem p.1 p.2
  have hcompact : IsCompact {u : Matrix.unitaryGroup n ℂ | (u : Matrix n n ℂ) ∈
      openFlagOrbit ε o}ᶜ :=
    ((isOpen_openFlagOrbit ε o).preimage continuous_subtypeVal).isClosed_compl.isCompact
  obtain ⟨r, hr, h⟩ := hcompact.exists_forall_le' (f := fun u ↦ ‖Z u‖) hZ.norm.continuousOn
    (a := 0) fun u hu ↦ norm_pos_iff.2 fun h0 ↦ hu <|
      mem_openFlagOrbit_of_forall_eq_zero o fun i j hij ↦ by
        simpa [Z, hij] using congrFun h0 (i, j)
  refine ⟨r, hr, fun u hu ↦ ?_⟩
  by_contra! hsmall
  refine (h u hu).not_gt ((pi_norm_lt_iff hr).2 fun p ↦ ?_)
  by_cases hp : ε p.1 = ε p.2
  · simpa [Z, hp] using hr
  · simpa [Z, hp] using hsmall p.1 p.2 hp

end TauCeti.DiscreteSeries
