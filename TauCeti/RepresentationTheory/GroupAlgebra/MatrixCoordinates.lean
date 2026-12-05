/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic
import TauCeti.Data.Matrix.Basic

/-!
# Matrix representations of a monoid algebra over an `O`-algebra

Let `O` be a commutative ring, `R` a commutative `O`-algebra, and `U x : R[G] → M_σ(R)` (`x ∈ Y`)
algebra maps extending matrices `u x g` over `O`, read over `R`. This file transfers coordinates of
the `u x g - 1` in finitely many `u x (gen i) - 1` to elements of `R[G]`, and builds elements of
`R[G]` that separate blocks from characters.

## Main results

* `TauCeti.map_single_one_eq_mapMatrix`: such a `U x` sends `g` to the image of `u x g` under
  `(Algebra.ofId O R).mapMatrix`.
* `TauCeti.exists_mem_span_forall_map_eq_sub_augmentation`: given coordinates `z g` of every
  `u x g - 1` in the `u x (gen i) - 1`, every `v ∈ R[G]` acts under every `U x` as an element of
  the left ideal spanned by the `gen i - 1`, plus its augmentation.
* `TauCeti.exists_mem_span_forall_map_eq_linearCombination`: the combinations
  `∑_g θ_g (u x g - 1)`, read over `R`, are the images of one element of that left ideal.
* `TauCeti.exists_forall_map_eq_zero_and_forall_map_eq_one`: if `γ x` acts on the block `ψ x`
  (`x` in a finite type) by a scalar `y x` with `y x - 1` a unit and trivially on every character
  `η t`, some element of `R[G]` is `0` on every `ψ x` and `1` on every `η t`.

## Implementation notes

The element separating the blocks from the characters is the product, over `x`, of the
`(y x - 1)⁻¹ (y x - γ x)`.

## Provenance

The element separating the blocks from the characters follows
`New.Selmer.exists_character_projector`, and the combinations follow
`New.Selmer.det_polyAction_rowValue`, in the file `src/New/Congruences/FirstOrder/RibetLemma.lean`
of grh-lean (https://github.com/lsernau/grh-lean, at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).
Here the representations enter through algebra maps `U x` on `R[G]` characterized on `G`, and the
coordinates of the `u x g - 1` are used directly instead of rows over `R[G]`.
-/

public section

open Matrix MonoidAlgebra

namespace TauCeti

variable {O R Y G σ ι : Type*} [CommRing O] [CommRing R] [Algebra O R] [Monoid G] [Fintype σ]
  [DecidableEq σ] {u : Y → G → Matrix σ σ O} {U : Y → R[G] →ₐ[R] Matrix σ σ R}

/-- If `U x : R[G] → M_σR` extends the matrices `u x g` over `O`, read over `R`, then `U x` sends
`g` to the image of `u x g` under the `O`-algebra homomorphism `(Algebra.ofId O R).mapMatrix`. -/
theorem map_single_one_eq_mapMatrix
    (hU : ∀ x g, U x (single g 1) = (u x g).map (algebraMap O R)) (x : Y) (g : G) :
    U x (single g 1) = (Algebra.ofId O R).mapMatrix (u x g) := by
  rw [hU, map_algebraMap_eq_mapMatrix]

/-- **Coordinates in the generators.** Let `U x : R[G] → M_σR` extend the matrices `u x g` over
`O`, and let `z g` give coordinates of every `u x g - 1` in the `u x (gen i) - 1`, for all
`x`. Then every `v ∈ R[G]` acts under every `U x` as an element of the left ideal spanned by the
`gen i - 1`, plus its augmentation. -/
theorem exists_mem_span_forall_map_eq_sub_augmentation [Fintype ι]
    (hU : ∀ x g, U x (single g 1) = (u x g).map (algebraMap O R)) {gen : ι → G}
    {z : G → ι → O} (hz : ∀ g x, u x g - 1 = ∑ i, z g i • (u x (gen i) - 1)) (v : R[G]) :
    ∃ v' ∈ Submodule.span R[G] (Set.range fun i ↦ single (gen i) (1 : R) - 1),
      ∀ x, U x v' = U x v - augmentation R G v • 1 := by
  induction v using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add v v' hv hv' =>
    obtain ⟨w, hw, hwv⟩ := hv
    obtain ⟨w', hw', hwv'⟩ := hv'
    refine ⟨w + w', add_mem hw hw', fun x ↦ ?_⟩
    rw [map_add, hwv, hwv', map_add]
    rw [map_add, add_smul]
    abel
  | single g c =>
    refine ⟨c • ∑ i, z g i • (single (gen i) 1 - 1), Submodule.smul_of_tower_mem _ c
      (sum_mem fun i _ ↦ Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)),
      fun x ↦ ?_⟩
    have hΦ := map_single_one_eq_mapMatrix hU x
    calc U x (c • ∑ i, z g i • (single (gen i) 1 - 1))
        = c • (Algebra.ofId O R).mapMatrix (∑ i, z g i • (u x (gen i) - 1)) := by
          simp only [map_smul, map_sum, AlgHom.map_smul_of_tower, map_sub, map_one, hΦ]
      _ = U x (single g c) - augmentation _ G (single g c) • 1 := by
          rw [← hz, map_sub, map_one, augmentation_single]
          rw [← MonoidAlgebra.smul_of, map_smul, MonoidAlgebra.of_apply, hΦ, smul_sub]

/-- The combinations `∑_g θ_g (u x g - 1)`, extended to `R`, are the images of one element of the
left ideal spanned by the `gen i - 1`. -/
theorem exists_mem_span_forall_map_eq_linearCombination [Fintype ι]
    (hU : ∀ x g, U x (single g 1) = (u x g).map (algebraMap O R)) {gen : ι → G}
    {z : G → ι → O} (hz : ∀ g x, u x g - 1 = ∑ i, z g i • (u x (gen i) - 1)) (θ : G →₀ O) :
    ∃ v ∈ Submodule.span R[G] (Set.range fun i ↦ single (gen i) (1 : R) - 1),
      ∀ x, U x v = (Finsupp.linearCombination O (fun g ↦ u x g - 1) θ).map (algebraMap O R) := by
  obtain ⟨v, hv, hUv⟩ := exists_mem_span_forall_map_eq_sub_augmentation hU hz
    (Finsupp.linearCombination O (fun g ↦ single g (1 : R) - 1) θ)
  refine ⟨v, hv, fun x ↦ ?_⟩
  have haug :
      augmentation R G (Finsupp.linearCombination O (fun g ↦ single g (1 : R) - 1) θ) = 0 := by
    simp [Finsupp.linearCombination_apply, Finsupp.sum, ← algebraMap_smul R]
  -- Both `U x` and the entrywise image over `R` are `O`-linear, so they commute with the
  -- combination.
  have hU' := Finsupp.apply_linearCombination O ((U x).restrictScalars O).toLinearMap
    (fun g ↦ single g (1 : R) - 1) θ
  have hΨ' := Finsupp.apply_linearCombination O (Algebra.ofId O R).mapMatrix.toLinearMap
    (fun g ↦ u x g - 1) θ
  simp only [AlgHom.toLinearMap_apply, AlgHom.restrictScalars_apply, Function.comp_def, map_sub,
    map_one] at hU' hΨ'
  rw [hUv x, haug, zero_smul, sub_zero]
  rw [hU', map_algebraMap_eq_mapMatrix, hΨ']
  simp only [hU, ← map_algebraMap_eq_mapMatrix]

/-- An element of `R[G]` that is `0` on every block `ψ x`, `x ∈ 𝓧` finite, and `1` on every
character `η t`, when `γ x` acts on `ψ x` by a scalar `y x` with `y x - 1` a unit and trivially on
every character: the product of the `(y x - 1)⁻¹ (y x - γ x)`. -/
theorem exists_forall_map_eq_zero_and_forall_map_eq_one {r T : Type*} [Fintype r]
    [DecidableEq r] {𝓧 : Type*} [Finite 𝓧]
    (ψ : 𝓧 → R[G] →ₐ[R] Matrix r r R) (η : T → R[G] →ₐ[R] R) (γ : 𝓧 → G) (y : 𝓧 → O)
    (hψγ : ∀ x, ψ x (single (γ x) 1) = y x • 1) (hy : ∀ x, IsUnit (y x - 1))
    (hηγ : ∀ x t, η t (single (γ x) 1) = 1) :
    ∃ k : R[G], (∀ x, ψ x k = 0) ∧ ∀ t, η t k = 1 := by
  have := Fintype.ofFinite 𝓧
  choose c hc using fun x ↦ (hy x).exists_left_inv
  let v (x : 𝓧) : R[G] := c x • (y x • 1 - single (γ x) 1)
  refine ⟨(Finset.univ.toList.map v).prod, fun x ↦ ?_, fun t ↦ ?_⟩
  · rw [map_list_prod]
    refine List.prod_eq_zero (List.mem_map.2 ⟨v x, List.mem_map.2 ⟨x, by simp, rfl⟩, ?_⟩)
    simp [v, hψγ, AlgHom.map_smul_of_tower]
  · rw [map_list_prod, List.map_map]
    refine List.prod_eq_one fun a ha ↦ ?_
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
    calc η t (v x) = c x • (y x • (1 : R) - 1) := by
          simp [v, hηγ, AlgHom.map_smul_of_tower]
      _ = (c x * (y x - 1)) • 1 := by rw [mul_smul, sub_smul, one_smul]
      _ = 1 := by rw [hc, one_smul]

end TauCeti
