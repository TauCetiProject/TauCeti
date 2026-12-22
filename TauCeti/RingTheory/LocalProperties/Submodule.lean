/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Maximal

/-!
# Checking membership in a submodule near each maximal ideal

Membership in a submodule is a local property. Mathlib states this with localizations
(`Submodule.mem_of_localization_maximal`). Here it is stated with elements only: `x` lies in `L` as
soon as, for every maximal ideal `m`, some multiple `r • x` with `r ∉ m` lies in `L`
(`Submodule.mem_of_forall_isMaximal_exists_smul_mem`). This form needs no localized module, which is
convenient for rings with extra structure, such as a `δ`-structure, that need not localize.
-/

public section

/-- **Membership in a submodule is local**: `x ∈ L` if for each maximal ideal `m` there is `r ∉ m`
with `r • x ∈ L`. -/
theorem Submodule.mem_of_forall_isMaximal_exists_smul_mem {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] (L : Submodule R M) {x : M}
    (h : ∀ m : Ideal R, m.IsMaximal → ∃ r ∉ m, r • x ∈ L) : x ∈ L := by
  by_contra hx
  have hne : L.colon {x} ≠ ⊤ := fun ht ↦ hx <| by
    have h1 : (1 : R) • x ∈ L := mem_colon_singleton.mp (ht ▸ mem_top)
    rwa [one_smul] at h1
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨r, hr, hrx⟩ := h m hm
  exact hr (hle (mem_colon_singleton.mpr hrx))
