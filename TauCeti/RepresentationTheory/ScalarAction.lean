/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.Ideal.Colon

/-!
# Elements acting by scalars

If an element `g` acts in a representation `ρ` on `V` by a scalar `c`, then `ρ g = 1` as soon as
`c - 1` annihilates `V`. On `V = k ⧸ (p)` this says: `ρ g = 1` when `p ∣ c - 1`.

## Main results

* `Representation.eq_one_of_sub_one_mem_annihilator`: an element acting by a scalar `c` with
  `c - 1` in the annihilator of `V` acts trivially.
* `Representation.eq_one_of_dvd_sub_one`: on `k ⧸ (p)`, an element acting by a scalar `c` with
  `p ∣ c - 1` acts trivially.
-/

public section

namespace Representation

variable {k G V : Type*} [CommRing k] [Monoid G] [AddCommGroup V] [Module k V]

/-- An element acting by a scalar `c` with `c - 1` in the annihilator of `V` acts trivially. -/
theorem eq_one_of_sub_one_mem_annihilator {ρ : Representation k G V} {g : G} {c : k}
    (hρ : ∀ v, ρ g v = c • v) (hc : c - 1 ∈ Module.annihilator k V) : ρ g = 1 :=
  LinearMap.ext fun v ↦ by
    have := Module.mem_annihilator.1 hc v
    rwa [sub_smul, one_smul, sub_eq_zero, ← hρ] at this

/-- On `k ⧸ (p)`, an element acting by a scalar `c` with `p ∣ c - 1` acts trivially. -/
theorem eq_one_of_dvd_sub_one {p : k} {ρ : Representation k G (k ⧸ Ideal.span {p})} {g : G}
    {c : k} (hρ : ∀ v, ρ g v = c • v) (hc : p ∣ c - 1) : ρ g = 1 :=
  eq_one_of_sub_one_mem_annihilator hρ <| by
    rw [Ideal.annihilator_quotient]
    exact Ideal.mem_span_singleton.2 hc

end Representation
