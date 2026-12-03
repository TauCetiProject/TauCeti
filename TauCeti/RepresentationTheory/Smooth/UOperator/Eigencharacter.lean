/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.MonoidLocalization.Away
public import TauCeti.RepresentationTheory.Smooth.UOperator.Basic

import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists

/-!
# Joint eigencharacters of `U`-operators on subrepresentations

Let `ρ` be a smooth representation of a topological group `G` on a vector space `V` over an
algebraically closed field `K`, let `C ≤ G` be a compact subgroup of invertible pro-order, and let
`T : Submonoid G` be a submonoid whose pairs split `C` so that `t ↦ U_t` defines a monoid
homomorphism `ρ.uOperatorHom C hC T hT : T →* Module.End K V^C`. Given a subrepresentation `W` with
finite-dimensional `C`-invariants `W ∩ V^C` and a nonzero `x ∈ W ∩ V^C` with prescribed
`U_{u i}`-eigenvalues `τ i`, simultaneous diagonalization extracts a joint `U_T`-eigencharacter
`χ : T →* K` and nonzero eigenvector `y ∈ W ∩ V^C` with `χ (u i) = τ i`. When `T` is parametrized
by a commutative monoid `M` localized away from `s : M` into a commutative group `H` and `U_{φ s}`
has trivial kernel on `W ∩ V^C`, `χ` lifts to a unit-valued character `ξ : H →* Kˣ`.

## Main results

* `Representation.invariantsUOperator_mem_submoduleOf`: `invariantsUOperator` preserves
  `W.toSubmodule.submoduleOf V^C` for any subrepresentation `W`.
* `Representation.exists_eigencharacter_uOperator_of_mem_subrepresentation`: extracts a joint
  `U_T`-eigencharacter `χ : T →* K` and nonzero `y ∈ W ∩ V^C` with `χ (u i) = τ i`.
* `Representation.exists_units_eigencharacter_uOperator_of_injective`: lifts the eigencharacter to
  `ξ : H →* Kˣ` along an `AwayMap s H` when `U_{φ s}` has trivial kernel on `W ∩ V^C`.
* `Representation.exists_units_eigencharacter_uOperator_of_apply_eq_smul`: specialization when
  `φ (u i)` conjugates `C` into `C` and satisfies `ρ (φ (u i)) x = τ i • x`.

## Provenance

* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/LocalGL/Iwahori/SortedExponents.lean`
  (`New.exists_sorted_isIwahoriEigen_of_diagGL_smul`), generalized from pro-`p` Iwahori invariants
  of `GL_N(F)` over `ℂ` to an arbitrary compact subgroup `C`, subrepresentation `W`, commutative
  monoid localization `AwayMap`, and algebraically closed field `K`.
-/

public section

namespace Representation

section Subrepresentation

variable {A G V : Type*} [CommRing A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module A V]
  (ρ : Representation A G V) [IsSmooth ρ]
  (C : Subgroup G) [CompactSpace C] (hC : TauCeti.HasUnitProOrder A C)

/-- The `U`-operator `invariantsUOperator C hC t` preserves the `C`-invariants
`W.toSubmodule.submoduleOf V^C` of every subrepresentation `W`. -/
theorem invariantsUOperator_mem_submoduleOf (W : Subrepresentation ρ) (t : G)
    {v : invariants (ρ.comp C.subtype)}
    (hv : v ∈ W.toSubmodule.submoduleOf (invariants (ρ.comp C.subtype))) :
    ρ.invariantsUOperator C hC t v ∈ W.toSubmodule.submoduleOf (invariants (ρ.comp C.subtype)) := by
  rw [Submodule.submoduleOf, Submodule.mem_comap] at hv ⊢
  simpa [coe_invariantsUOperator_apply] using ρ.uOperator_apply_mem_subrepresentation C hC W t hv

end Subrepresentation

section Eigencharacter

variable {K G V ι : Type*} [Field K] [IsAlgClosed K] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module K V]
  (ρ : Representation K G V) [IsSmooth ρ]
  (C : Subgroup G) [CompactSpace C] (hC : TauCeti.HasUnitProOrder K C)

/-- **Joint `U_t`-eigencharacter on a subrepresentation with prescribed eigenvalues.**
Let `W` be a subrepresentation of `ρ` with finite-dimensional `C`-invariants, and let `x ∈ W ∩ V^C`
be a nonzero vector satisfying `U_{u i} x = τ i • x` for a family `u : ι → T`. If the operators
`U_t` (`t ∈ T`) form a pairwise-commuting family via `uOperatorHom`, then `W ∩ V^C` contains a
nonzero joint `U_T`-eigenvector `y` with monoid eigencharacter `χ : T →* K` satisfying
`χ (u i) = τ i` for every `i`. -/
theorem exists_eigencharacter_uOperator_of_mem_subrepresentation
    (T : Submonoid G)
    (hT : ∀ t ∈ T, ∀ t' ∈ T, ∀ c ∈ C,
      ∃ a b : G, c = a * b ∧ t * a * t⁻¹ ∈ C ∧ t'⁻¹ * b * t' ∈ C)
    (hcomm : ∀ t t' : T, Commute (ρ.uOperatorHom C hC T hT t) (ρ.uOperatorHom C hC T hT t'))
    (W : Subrepresentation ρ)
    [FiniteDimensional K (W.toSubmodule.submoduleOf (invariants (ρ.comp C.subtype)))]
    (u : ι → T) (τ : ι → K) {x : V} (hxW : x ∈ W) (hxC : x ∈ invariants (ρ.comp C.subtype))
    (hx_ne : x ≠ 0) (hτ : ∀ i : ι, ρ.uOperator C hC (u i) x = τ i • x) :
    ∃ (χ : T →* K) (y : V), y ∈ W ∧ y ∈ invariants (ρ.comp C.subtype) ∧ y ≠ 0 ∧
      (∀ t : T, ρ.uOperator C hC t y = χ t • y) ∧ ∀ i : ι, χ (u i) = τ i := by
  let S : Submodule K (invariants (ρ.comp C.subtype)) :=
    W.toSubmodule.submoduleOf (invariants (ρ.comp C.subtype))
  let E : Submodule K (invariants (ρ.comp C.subtype)) :=
    ⨅ i : ι, (ρ.uOperatorHom C hC T hT (u i)).eigenspace (τ i)
  let M : Submodule K (invariants (ρ.comp C.subtype)) := S ⊓ E
  have hM_fin : FiniteDimensional K M := Submodule.finiteDimensional_of_le inf_le_left
  have hxM : (⟨x, hxC⟩ : invariants (ρ.comp C.subtype)) ∈ M := by
    refine ⟨hxW, (Submodule.mem_iInf _).mpr fun i ↦ Module.End.mem_eigenspace_iff.mpr ?_⟩
    exact Subtype.ext (by simpa [uOperatorHom_apply, coe_invariantsUOperator_apply] using hτ i)
  have hM_nontriv : Nontrivial M :=
    ⟨⟨⟨⟨x, hxC⟩, hxM⟩, 0, fun h ↦ hx_ne (congrArg (fun z : M ↦ (z.val : V)) h)⟩⟩
  have hM_maps (t : T) : Set.MapsTo (ρ.uOperatorHom C hC T hT t) M M := by
    rintro v ⟨hvS, hvE⟩
    refine ⟨by simpa [uOperatorHom_apply] using ρ.invariantsUOperator_mem_submoduleOf C hC W t hvS,
      (Submodule.mem_iInf _).mpr fun i ↦ Module.End.mem_eigenspace_iff.mpr ?_⟩
    have hvi : ρ.uOperatorHom C hC T hT (u i) v = τ i • v :=
      Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hvE i)
    calc ρ.uOperatorHom C hC T hT (u i) (ρ.uOperatorHom C hC T hT t v)
        = ρ.uOperatorHom C hC T hT t (ρ.uOperatorHom C hC T hT (u i) v) :=
          LinearMap.congr_fun (hcomm (u i) t).eq v
      _ = τ i • ρ.uOperatorHom C hC T hT t v := by rw [hvi, map_smul]
  let f : T → Module.End K M := fun t ↦ (ρ.uOperatorHom C hC T hT t).restrict (hM_maps t)
  have hf_comm : Pairwise fun t t' : T ↦ Commute (f t) (f t') :=
    fun t t' _ ↦ LinearMap.restrict_commute (hcomm t t') (hM_maps t) (hM_maps t')
  obtain ⟨χ₀, v, hv_ne, hv_eig⟩ :=
    TauCeti.exists_jointEigenvector_of_pairwise_commute_of_isAlgClosed f hf_comm
  have hv_apply (t : T) : ρ.uOperatorHom C hC T hT t v.val = χ₀ t • v.val :=
    congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp (hv_eig t))
  have hv_val_ne : v.val ≠ 0 := Submodule.coe_eq_zero.not.mpr hv_ne
  let χ : T →* K :=
    { toFun := χ₀
      map_one' := smul_left_injective K hv_val_ne (by simpa using (hv_apply 1).symm)
      map_mul' := fun t t' ↦ smul_left_injective K hv_val_ne (by
        dsimp only
        rw [← hv_apply (t * t'), map_mul, mul_apply_eq_comp, hv_apply t', map_smul,
          hv_apply t, smul_smul, mul_comm]) }
  refine ⟨χ, v.val.val, v.property.left, v.val.property, Subtype.coe_ne_coe.mpr hv_val_ne,
    fun t ↦ ?_, fun i ↦ ?_⟩
  · simpa [uOperatorHom_apply, coe_invariantsUOperator_apply, χ] using
      congrArg Subtype.val (hv_apply t)
  · have hvi : ρ.uOperatorHom C hC T hT (u i) v.val = τ i • v.val :=
      Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp v.property.right i)
    exact smul_left_injective K hv_val_ne ((hv_apply (u i)).symm.trans hvi)

/-- **Unit-valued eigencharacter on a localized commutative monoid.**
Given a commutative monoid `M` mapping into `G` via `φ : M →* G` whose pairs split `C`, an element
`s : M` such that `U_{φ s}` has trivial kernel on `W ∩ V^C`, and a localization `F : AwayMap s H`
into a commutative group `H`, the joint `U`-eigencharacter extends to a unit-valued character
`ξ : H →* Kˣ`. -/
theorem exists_units_eigencharacter_uOperator_of_injective
    {M H : Type*} [CommMonoid M] [CommGroup H]
    (φ : M →* G)
    (hφ : ∀ m m' : M, ∀ c ∈ C,
      ∃ a b : G, c = a * b ∧ φ m * a * (φ m)⁻¹ ∈ C ∧ (φ m')⁻¹ * b * φ m' ∈ C)
    (s : M) (F : Submonoid.LocalizationMap.AwayMap s H)
    (W : Subrepresentation ρ)
    [FiniteDimensional K (W.toSubmodule.submoduleOf (invariants (ρ.comp C.subtype)))]
    (hs : ∀ v ∈ W, v ∈ invariants (ρ.comp C.subtype) → ρ.uOperator C hC (φ s) v = 0 → v = 0)
    (u : ι → M) (τ : ι → K) {x : V} (hxW : x ∈ W) (hxC : x ∈ invariants (ρ.comp C.subtype))
    (hx_ne : x ≠ 0) (hτ : ∀ i : ι, ρ.uOperator C hC (φ (u i)) x = τ i • x) :
    ∃ (ξ : H →* Kˣ) (y : V), y ∈ W ∧ y ∈ invariants (ρ.comp C.subtype) ∧ y ≠ 0 ∧
      (∀ m : M, ρ.uOperator C hC (φ m) y = (ξ (F m) : K) • y) ∧
      ∀ i : ι, (ξ (F (u i)) : K) = τ i := by
  let T' : Submonoid G := MonoidHom.mrange φ
  have hT' : ∀ t ∈ T', ∀ t' ∈ T', ∀ c ∈ C,
      ∃ a b : G, c = a * b ∧ t * a * t⁻¹ ∈ C ∧ t'⁻¹ * b * t' ∈ C := by
    rintro _ ⟨m, rfl⟩ _ ⟨m', rfl⟩ c hc
    exact hφ m m' c hc
  have hcomm : ∀ t t' : T',
      Commute (ρ.uOperatorHom C hC T' hT' t) (ρ.uOperatorHom C hC T' hT' t') := by
    rintro ⟨_, m, rfl⟩ ⟨_, m', rfl⟩
    have hmul : (⟨φ m, ⟨m, rfl⟩⟩ : T') * ⟨φ m', ⟨m', rfl⟩⟩ =
        ⟨φ m', ⟨m', rfl⟩⟩ * ⟨φ m, ⟨m, rfl⟩⟩ :=
      Subtype.ext (by rw [Submonoid.coe_mul, Submonoid.coe_mul, ← map_mul, ← map_mul, mul_comm])
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, hmul]
  let u' : ι → T' := fun i ↦ φ.mrangeRestrict (u i)
  obtain ⟨χ, y, hyW, hyC, hy_ne, hy_eig, hy_τ⟩ :=
    ρ.exists_eigencharacter_uOperator_of_mem_subrepresentation C hC T' hT' hcomm W u' τ
      hxW hxC hx_ne hτ
  let χM : M →* K := χ.comp φ.mrangeRestrict
  have hχs : IsUnit (χM s) := by
    refine isUnit_iff_ne_zero.mpr fun h0 ↦ hy_ne (hs y hyW hyC ?_)
    have hs_eq : χ (φ.mrangeRestrict s) = 0 := h0
    simpa [hs_eq] using hy_eig (φ.mrangeRestrict s)
  let ξ : H →* Kˣ := (Submonoid.LocalizationMap.AwayMap.lift s F hχs).toHomUnits
  refine ⟨ξ, y, hyW, hyC, hy_ne, fun m ↦ ?_, fun i ↦ ?_⟩
  · have hlift : (ξ (F m) : K) = χM m := Submonoid.LocalizationMap.AwayMap.lift_eq s F hχs m
    simpa [hlift, χM] using hy_eig (φ.mrangeRestrict m)
  · have hlift : (ξ (F (u i)) : K) = χM (u i) :=
      Submonoid.LocalizationMap.AwayMap.lift_eq s F hχs (u i)
    simpa [hlift, χM, u'] using hy_τ i

/-- Specialization of `exists_units_eigencharacter_uOperator_of_injective` when each `φ (u i)`
conjugates `C` into `C` and acts on `x` directly by `ρ (φ (u i)) x = τ i • x`. -/
theorem exists_units_eigencharacter_uOperator_of_apply_eq_smul
    {M H : Type*} [CommMonoid M] [CommGroup H]
    (φ : M →* G)
    (hφ : ∀ m m' : M, ∀ c ∈ C,
      ∃ a b : G, c = a * b ∧ φ m * a * (φ m)⁻¹ ∈ C ∧ (φ m')⁻¹ * b * φ m' ∈ C)
    (s : M) (F : Submonoid.LocalizationMap.AwayMap s H)
    (W : Subrepresentation ρ)
    [FiniteDimensional K (W.toSubmodule.submoduleOf (invariants (ρ.comp C.subtype)))]
    (hs : ∀ v ∈ W, v ∈ invariants (ρ.comp C.subtype) → ρ.uOperator C hC (φ s) v = 0 → v = 0)
    (u : ι → M) (τ : ι → K) {x : V} (hxW : x ∈ W) (hxC : x ∈ invariants (ρ.comp C.subtype))
    (hx_ne : x ≠ 0)
    (hnorm : ∀ i : ι, ∀ c ∈ C, (φ (u i))⁻¹ * c * φ (u i) ∈ C)
    (hτ : ∀ i : ι, ρ (φ (u i)) x = τ i • x) :
    ∃ (ξ : H →* Kˣ) (y : V), y ∈ W ∧ y ∈ invariants (ρ.comp C.subtype) ∧ y ≠ 0 ∧
      (∀ m : M, ρ.uOperator C hC (φ m) y = (ξ (F m) : K) • y) ∧
      ∀ i : ι, (ξ (F (u i)) : K) = τ i :=
  ρ.exists_units_eigencharacter_uOperator_of_injective C hC φ hφ s F W hs u τ hxW hxC hx_ne
    fun i ↦ (ρ.uOperator_apply_of_forall_mem C hC (hnorm i) hxC).trans (hτ i)

end Eigencharacter

end Representation
