/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Sphere.Equator
public import TauCeti.Topology.Dimension.SphereExtension
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.Analysis.InnerProductSpace.Hemisphere

/-!
# Vaserstein's stable-value dimension

Vaserstein measures the dimension of a space `X` by the largest `d` for which some continuous map
`X → ℝᵈ` has `0` as a stable value, that is, for which some system of `d` real equations on `X`
has a solution that survives every small perturbation. This file defines that dimension,
`TauCeti.stableValueDimension X`, with values in `ℕ∞`, and shows that it is the Lebesgue covering
dimension of every nonempty compact normal space.

The same number is the largest `d` for which some continuous map from `X` to the sphere `Sᵈ` is
essential relative to the equator `Sᵈ⁻¹`: no map `X → Sᵈ⁻¹` agrees with it on the preimage of the
equator. For example the half circle `t ↦ (cos πt, sin πt)` on `[0, 1]` is essential relative to
the equator `S⁰`, although it is null-homotopic. Projecting the sphere along its axis onto the
closed unit ball `Bᵈ`, which carries the equator to the boundary, turns essential maps to `Sᵈ` into
essential maps to `Bᵈ`, and conversely each map to `Bᵈ` lifts to the upper hemisphere.

The empty space is an exception. No map from it has a stable value, and Vaserstein's convention
gives it the dimension `∞`, while its covering dimension is `⊥`.

## Main definitions

* `TauCeti.stableValueDimension X`: the supremum of all `d` such that some continuous map
  `X → ℝᵈ` has `0` as a stable value, and `⊤` for the empty space.

## Main results

* `TauCeti.natCast_le_stableValueDimension_iff`: for nonempty `X`, the dimension is at least `d`
  exactly when some continuous map `X → ℝᵈ` has `0` as a stable value.
* `TauCeti.finrank_le_stableValueDimension_iff`: the same for maps to any finite-dimensional real
  normed space.
* `IsHomeomorph.stableValueDimension_eq`: homeomorphic spaces have the same stable-value dimension.
* `TauCeti.exists_isStableValue_zero_iff`, `TauCeti.exists_isEssentialRel_sphere_iff` and
  `TauCeti.exists_isEssentialRel_sphereEquator_iff`: for compact normal `X`, stable zeros of maps
  to a space of dimension `d`, essential maps to its unit ball and essential maps to `Sᵈ` relative
  to the equator exist exactly when `d ≤ dim X`.
* `TauCeti.stableValueDimension_eq_coveringDimension`: for a nonempty compact normal space, the
  stable-value dimension is the covering dimension.

## References

* L. N. Vaserstein, *Stable rank of rings and dimensionality of topological spaces*, Funct. Anal.
  Appl. 5 (1971), 102–110, §2 (the dimensions `d(X)` and `d'(X)` and Theorem 5).
* R. Engelking, *Dimension Theory*, North-Holland, 1978, Theorem 3.2.10 and Problem 3.2.E.
-/

public section

open Metric Module Set
open scoped RealInnerProductSpace

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-! ### Stable zeros, essential maps and covering dimension -/

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Some continuous map from a compact normal space `X` to a finite-dimensional real normed space
`E` has `0` as a stable value exactly when the covering dimension of `X` is at least the dimension
of `E`. -/
theorem exists_isStableValue_zero_iff [CompactSpace X] [NormalSpace X] :
    (∃ f : C(X, E), f.IsStableValue 0) ↔ (finrank ℝ E : WithBot ℕ∞) ≤ coveringDimension X := by
  rw [← not_iff_not, not_exists, not_le]
  exact (tfae_coveringDimension_lt_finrank X E).out 2 1

/-- Some continuous map from a compact normal space `X` to the closed unit ball of a
finite-dimensional real normed space `E` is essential relative to the unit sphere exactly when the
covering dimension of `X` is at least the dimension of `E`. -/
theorem exists_isEssentialRel_sphere_iff [CompactSpace X] [NormalSpace X] :
    (∃ f : C(X, closedBall (0 : E) 1), f.IsEssentialRel ((↑) ⁻¹' sphere (0 : E) 1)) ↔
      (finrank ℝ E : WithBot ℕ∞) ≤ coveringDimension X := by
  rw [← not_iff_not, not_exists, not_le]
  exact (tfae_coveringDimension_lt_finrank X E).out 3 1

end Normed

/-! ### Maps to a sphere, relative to the equator -/

section Equator

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Essential maps to spheres and to balls.** For a point `p` of the unit sphere of a real inner
product space, some continuous map from `X` to the unit sphere is essential relative to the equator
orthogonal to `p` exactly when some continuous map from `X` to the closed unit ball of `p⊥` is
essential relative to the unit sphere of `p⊥`. -/
theorem exists_isEssentialRel_sphereEquator_iff_exists_closedBall (p : sphere (0 : V) 1) :
    (∃ a : C(X, sphere (0 : V) 1), a.IsEssentialRel (sphereEquator (p : V))) ↔
      ∃ f : C(X, closedBall (0 : (ℝ ∙ (p : V))ᗮ) 1),
        f.IsEssentialRel ((↑) ⁻¹' sphere (0 : (ℝ ∙ (p : V))ᗮ) 1) := by
  constructor
  · -- Project the sphere orthogonally onto the unit ball of `p⊥`.
    rintro ⟨a, ha⟩
    refine ⟨⟨fun x ↦ ⟨(ℝ ∙ (p : V))ᗮ.orthogonalProjectionOnto (a x : V), mem_closedBall_zero_iff.2
      ((Submodule.norm_orthogonalProjectionOnto_apply_le _ _).trans
        (norm_eq_of_mem_sphere (a x)).le)⟩, by fun_prop⟩,
      ContinuousMap.isEssentialRel_iff.2 fun ⟨g, hg, hgf⟩ ↦
        ContinuousMap.isEssentialRel_iff.1 ha ?_⟩
    refine ⟨⟨fun x ↦ orthogonalSphereToEquator (p : V) ⟨g x, hg x⟩, by fun_prop⟩,
      fun x ↦ (orthogonalSphereToEquator (p : V) _).property, fun x hx ↦ Subtype.ext ?_⟩
    have hax := Submodule.mem_orthogonal_singleton_iff_inner_left.2 (mem_sphereEquator.1 hx)
    have hgx := hgf x (mem_sphere_zero_iff_norm.2
      ((Submodule.norm_orthogonalProjectionOnto_apply _ hax).trans (norm_eq_of_mem_sphere (a x))))
    simp [hgx, Submodule.starProjection_eq_self_iff.2 hax]
  · -- Lift the unit ball of `p⊥` to the closed hemisphere around `p`.
    rintro ⟨f, hf⟩
    refine ⟨⟨fun x ↦ (hemisphereHomeomorph p).symm (f x), by fun_prop⟩,
      ContinuousMap.isEssentialRel_iff.2 fun ⟨b, hb, hba⟩ ↦
        ContinuousMap.isEssentialRel_iff.1 hf ?_⟩
    refine ⟨⟨fun x ↦ ⟨(orthogonalSphereHomeomorphEquator (p : V)).symm ⟨b x, hb x⟩,
      sphere_subset_closedBall (Subtype.property _)⟩, by fun_prop⟩,
      fun x ↦ ((orthogonalSphereHomeomorphEquator (p : V)).symm ⟨b x, hb x⟩).property,
      fun x hx ↦ Subtype.ext (Subtype.ext ?_)⟩
    have hx1 : ‖(f x : (ℝ ∙ (p : V))ᗮ)‖ = 1 := mem_sphere_zero_iff_norm.1 hx
    have hbx := hba x (mem_sphereEquator.2 ((norm_hemisphereHomeomorph_apply_eq_one_iff p _).1
      (by rwa [Homeomorph.apply_symm_apply])))
    simp only [ContinuousMap.coe_mk, coe_orthogonalSphereHomeomorphEquator_symm_apply, hbx,
      coe_hemisphereHomeomorph_symm_apply, hx1]
    simp

/-- Let `V` be a real inner product space of dimension `d + 1` and `u` a nonzero vector. Some
continuous map from a compact normal space `X` to the unit sphere `Sᵈ` of `V` is essential relative
to the equator `Sᵈ⁻¹` orthogonal to `u` exactly when the covering dimension of `X` is at
least `d`. -/
theorem exists_isEssentialRel_sphereEquator_iff [CompactSpace X] [NormalSpace X] {u : V}
    (hu : u ≠ 0) {d : ℕ} (hV : finrank ℝ V = d + 1) :
    (∃ a : C(X, sphere (0 : V) 1), a.IsEssentialRel (sphereEquator u)) ↔
      (d : WithBot ℕ∞) ≤ coveringDimension X := by
  have : Fact (finrank ℝ V = d + 1) := ⟨hV⟩
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ hV
  -- Replace `u` by the unit vector in the same direction, which has the same equator.
  let p : sphere (0 : V) 1 :=
    ⟨NormedSpace.normalize u, mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hu)⟩
  have hp : sphereEquator u = sphereEquator (p : V) := by
    ext q
    simp [p, NormedSpace.normalize, real_inner_smul_right, hu]
  rw [hp, exists_isEssentialRel_sphereEquator_iff_exists_closedBall p,
    exists_isEssentialRel_sphere_iff,
    Submodule.finrank_orthogonal_span_singleton (n := d) (ne_zero_of_mem_unit_sphere p)]

end Equator

/-! ### The stable-value dimension -/

open Classical in
/-- Vaserstein's **stable-value dimension** of `X`: the supremum of all `d` such that some
continuous map `X → ℝᵈ` has `0` as a stable value. No map from the empty space has a stable value,
and its dimension is `⊤` by convention. The norm on `ℝᵈ` is the supremum norm; any other norm
defines the same stable values, and `ℝᵈ` can be replaced by any real normed space of dimension `d`,
see `finrank_le_stableValueDimension_iff`. -/
noncomputable def stableValueDimension (X : Type*) [TopologicalSpace X] : ℕ∞ :=
  if IsEmpty X then ⊤ else ⨆ (d : ℕ) (_ : ∃ f : C(X, Fin d → ℝ), f.IsStableValue 0), (d : ℕ∞)

/-- The stable-value dimension of the empty space is `⊤`, whereas its covering dimension is `⊥`. -/
@[simp]
theorem stableValueDimension_of_isEmpty [IsEmpty X] : stableValueDimension X = ⊤ :=
  ite_eq_left ‹_›

/-- For a nonempty space, the stable-value dimension is the supremum in its definition. -/
theorem stableValueDimension_of_nonempty [Nonempty X] :
    stableValueDimension X =
      ⨆ (d : ℕ) (_ : ∃ f : C(X, Fin d → ℝ), f.IsStableValue 0), (d : ℕ∞) :=
  ite_eq_right (not_isEmpty_iff.2 ‹_›)

/-- For a nonempty space, the stable-value dimension is at least `d` exactly when some continuous
map `X → ℝᵈ` has `0` as a stable value. -/
theorem natCast_le_stableValueDimension_iff [Nonempty X] {d : ℕ} :
    (d : ℕ∞) ≤ stableValueDimension X ↔ ∃ f : C(X, Fin d → ℝ), f.IsStableValue 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ stableValueDimension_of_nonempty (X := X) ▸ le_iSup₂_of_le d h le_rfl⟩
  -- Some `e ≥ d` admits a map with stable value `0`: otherwise the supremum is less than `d`.
  obtain ⟨e, ⟨f, hf⟩, hde⟩ : ∃ e, (∃ f : C(X, Fin e → ℝ), f.IsStableValue 0) ∧ d ≤ e := by
    rcases d with _ | k
    · exact ⟨0, ⟨0, ContinuousMap.isStableValue_iff.2
        ⟨1, one_pos, fun _ _ ↦ ⟨Classical.arbitrary X, Subsingleton.elim _ _⟩⟩⟩, le_rfl⟩
    · by_contra! hlt
      rw [stableValueDimension_of_nonempty] at h
      have := h.trans (iSup₂_le fun e he ↦ Nat.cast_le.2 (Nat.le_of_lt_succ (hlt e he)))
      exact absurd (Nat.cast_le.1 this) (by omega)
  exact ⟨_, hf.comp_injective (Fin.castLE_injective hde)⟩

/-- For a nonempty space `X` and a finite-dimensional real normed space `E`, the stable-value
dimension of `X` is at least the dimension of `E` exactly when some continuous map `X → E` has `0`
as a stable value. -/
theorem finrank_le_stableValueDimension_iff [Nonempty X] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    (finrank ℝ E : ℕ∞) ≤ stableValueDimension X ↔ ∃ f : C(X, E), f.IsStableValue 0 := by
  let e : E ≃L[ℝ] (Fin (finrank ℝ E) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  rw [natCast_le_stableValueDimension_iff]
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨e.symm.toHomeomorph.toContinuousMap.comp f, ?_⟩,
    fun ⟨f, hf⟩ ↦ ⟨e.toHomeomorph.toContinuousMap.comp f, ?_⟩⟩
  · simpa using e.symm.comp_isStableValue_iff.2 hf
  · simpa using e.comp_isStableValue_iff.2 hf

/-- The stable-value dimension is invariant under homeomorphisms. -/
theorem _root_.IsHomeomorph.stableValueDimension_eq {Y : Type*} [TopologicalSpace Y] {f : X → Y}
    (hf : IsHomeomorph f) : stableValueDimension X = stableValueDimension Y := by
  let e := hf.homeomorph f
  cases isEmpty_or_nonempty X
  · have := e.symm.isEmpty
    simp
  · have := e.symm.nonempty
    refine ENat.eq_of_forall_natCast_le_iff fun d ↦ ?_
    simp_rw [natCast_le_stableValueDimension_iff]
    exact ⟨fun ⟨g, hg⟩ ↦ ⟨g.comp e.symm.toContinuousMap, e.symm.comp_right_isStableValue_iff.2 hg⟩,
      fun ⟨g, hg⟩ ↦ ⟨g.comp e.toContinuousMap, e.comp_right_isStableValue_iff.2 hg⟩⟩

/-- **Vaserstein's dimension is the covering dimension.** For a nonempty compact normal space `X`,
the largest `d` such that some continuous map `X → ℝᵈ` has `0` as a stable value is the Lebesgue
covering dimension of `X`, both being infinite if there is no largest `d`. -/
theorem stableValueDimension_eq_coveringDimension [CompactSpace X] [NormalSpace X] [Nonempty X] :
    (stableValueDimension X : WithBot ℕ∞) = coveringDimension X := by
  obtain ⟨n, hn⟩ := WithBot.ne_bot_iff_exists.1
    (coveringDimension_eq_bot_iff.not.2 (not_isEmpty_iff.2 ‹Nonempty X›))
  rw [← hn, WithBot.coe_inj]
  refine ENat.eq_of_forall_natCast_le_iff fun d ↦ ?_
  rw [natCast_le_stableValueDimension_iff, exists_isStableValue_zero_iff, finrank_fin_fun, ← hn]
  norm_cast

end TauCeti
