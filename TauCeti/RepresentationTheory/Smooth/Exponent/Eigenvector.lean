/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Exponent.UOperator

import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists

/-!
# Joint `U`-operator eigenvectors from nonvanishing exponents

An exponent `ℓ : V →ₗ[K] W` for `(C, T, ξ)` acts on `V^C` as a joint `ξ`-eigenmap for the
`U`-operators (`Representation.IsExponent.map_invariantsUOperator`). Over an arbitrary field `K`
and target `K`-module `W`, Fitting decomposition on a minimal stable subspace extracts a nonzero
joint `ξ`-eigenvector from any finite-dimensional `U_T`-stable subspace `S ≤ V^C` on which the
`U_t` commute and `ℓ` does not vanish.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995).
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/LocalGL/Iwahori/SortedExponents.lean`
  (`New.exists_sorted_isIwahoriEigen_of_diagGL_smul`).
-/

public section

namespace Representation

section SmoothExponent
variable {K G V W : Type*} [Field K] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {ρ : Representation K G V} [IsSmooth ρ]
  {C : Subgroup G} [CompactSpace C] {hC : TauCeti.HasUnitProOrder K C}
  {T : Submonoid G} {ξ : T →* K} {ℓ : V →ₗ[K] W}

/-- An exponent `ℓ` for `(C, T, ξ)` nonvanishing on a finite-dimensional `U_T`-stable subspace
`S ≤ V^C` with commuting `U`-operators yields a nonzero joint `ξ`-eigenvector in `S`. -/
theorem IsExponent.exists_invariantsUOperator_eigenvector (hℓ : IsExponent ρ C hC T ξ ℓ)
    {S : Submodule K (invariants (ρ.comp C.subtype))} [Module.Finite K S]
    (hS : ∀ t : T, ∀ v ∈ S, ρ.invariantsUOperator C hC t v ∈ S)
    (hcomm : ∀ s t : T, ∀ v ∈ S, ρ.invariantsUOperator C hC s (ρ.invariantsUOperator C hC t v) =
      ρ.invariantsUOperator C hC t (ρ.invariantsUOperator C hC s v))
    (hℓ_ne : ∃ v ∈ S, ℓ v ≠ 0) :
    ∃ y ∈ S, y ≠ 0 ∧ ∀ t : T, ρ.invariantsUOperator C hC t y = ξ t • y :=
  TauCeti.exists_mem_ne_zero_forall_apply_eq_smul_of_linearMap hS hcomm
    (L := ℓ.comp (invariants (ρ.comp C.subtype)).subtype) hℓ_ne
    (fun t v _ ↦ hℓ.map_invariantsUOperator t v)

/-- For a subrepresentation `W₀` with finite-dimensional `C`-invariants on which the `U_t` commute,
any `x ∈ W₀` with `ℓ x ≠ 0` yields a nonzero `y ∈ W₀ ∩ V^C` with `U_t y = ξ t • y` for all `t`. -/
theorem IsExponent.exists_uOperator_eigenvector_of_subrepresentation
    (hℓ : IsExponent ρ C hC T ξ ℓ) (W₀ : Subrepresentation ρ)
    [Module.Finite K (W₀.toSubmodule.submoduleOf (invariants (ρ.comp C.subtype)))]
    (hcomm : ∀ s t : T, ∀ v ∈ W₀, v ∈ invariants (ρ.comp C.subtype) →
      ρ.uOperator C hC s (ρ.uOperator C hC t v) = ρ.uOperator C hC t (ρ.uOperator C hC s v))
    {x : V} (hxW : x ∈ W₀) (hx_ne : ℓ x ≠ 0) :
    ∃ y ∈ W₀, y ≠ 0 ∧ y ∈ invariants (ρ.comp C.subtype) ∧
      ∀ t : T, ρ.uOperator C hC t y = ξ t • y := by
  let S : Submodule K (invariants (ρ.comp C.subtype)) :=
    W₀.toSubmodule.submoduleOf (invariants (ρ.comp C.subtype))
  have hmem : ∀ v : invariants (ρ.comp C.subtype), v ∈ S ↔ (v : V) ∈ W₀ := fun v ↦ by
    simp only [S, Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype,
      Subrepresentation.mem_toSubmodule]
  obtain ⟨y, hyS, hy_ne, hy_eig⟩ := hℓ.exists_invariantsUOperator_eigenvector
    (S := S)
    (fun t v hv ↦ (hmem _).mpr <| by
      rw [coe_invariantsUOperator_apply]
      exact ρ.uOperator_apply_mem_subrepresentation C hC W₀ t ((hmem v).mp hv))
    (fun s t v hv ↦ Subtype.ext <| by
      simp only [coe_invariantsUOperator_apply]
      exact hcomm s t v.val ((hmem v).mp hv) v.property)
    ⟨⟨_, smoothAverage_apply_mem_invariants (ρ.comp C.subtype) hC x⟩,
      (hmem _).mpr <| Subrepresentation.mem_res.mp <|
        smoothAverage_apply_mem (ρ.comp C.subtype) hC (W₀.res C.subtype)
          (Subrepresentation.mem_res.mpr hxW),
      by rwa [hℓ.map_smoothAverage]⟩
  exact ⟨y.val, (hmem y).mp hyS, fun h0 ↦ hy_ne (Subtype.ext h0), y.property, fun t ↦ by
    simpa only [coe_invariantsUOperator_apply, SetLike.val_smul] using
      congrArg Subtype.val (hy_eig t)⟩

end SmoothExponent

end Representation
