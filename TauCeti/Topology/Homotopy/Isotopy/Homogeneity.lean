/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Isotopy.PointMotion
public import Mathlib.LinearAlgebra.Dimension.Basic
import TauCeti.Geometry.Manifold.Connected

/-!
# Homogeneity of connected topological manifolds

For any two points `p` and `q` of a preconnected open subset `W` of a finite-dimensional
Hausdorff topological manifold `M`, some ambient isotopy of `M` which fixes every point outside a
compact subset of `W` at all times carries `p` to `q`. In particular the homeomorphisms of a
connected manifold that are ambient isotopic to the identity act transitively on it.

Near a point, `TauCeti.AmbientIsotopy.exists_final_eq_of_mem_nhds` moves it to every point of a
neighbourhood by a supported ambient isotopy. Supported ambient isotopies compose and invert, so
the points reachable from a given point form an open and closed subset of `W`. This is the
topological counterpart of `TauCeti.exists_diffeotopy_final_apply_eq_of_isPreconnected`.

## Main results

* `TauCeti.AmbientIsotopy.exists_final_eq_of_isPreconnected`: a point of a preconnected open set
  `W` is carried to any other point of `W` by an ambient isotopy fixing everything outside a
  compact subset of `W`.
* `TauCeti.AmbientIsotopy.exists_final_eq`: a point of a connected manifold is carried to any
  other point by a compactly supported ambient isotopy.
* `TauCeti.AmbientIsotopy.exists_final_comp_eq_of_isPreconnected`: in real dimension greater than
  one, two finite configurations of distinct labelled points of a preconnected open set `W` are
  matched by an ambient isotopy fixing everything outside a compact subset of `W`.

The configuration version matches the labels one at a time: after matching a finite subset, the
next label is moved inside `W` minus the already matched target points, which is still
preconnected in real dimension greater than one
(`TauCeti.isPreconnected_sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank`). It is the topological
counterpart of `TauCeti.exists_diffeotopy_final_comp_eq_of_isPreconnected`, and in particular
realizes every permutation of a finite set of points by a homeomorphism isotopic to the identity.

## References

* J. W. Milnor, *Topology from the Differentiable Viewpoint* (1965), §4, Homogeneity Lemma.
-/

public section

open Set Topology

namespace TauCeti.AmbientIsotopy

variable {Y : Type*} [TopologicalSpace Y]

/-- If an ambient isotopy fixes a point at time `t`, so does its inverse. -/
theorem symm_apply_eq_self {Φ : AmbientIsotopy Y} {t : unitInterval} {y : Y}
    (h : Φ.toContinuousMap (t, y) = y) : Φ.symm.toContinuousMap (t, y) = y := by
  conv_lhs => rw [← h]
  exact Φ.symm_apply_apply_slice t y

/-- An ambient isotopy fixing every point outside `K ⊆ W` at all times maps `W` into itself at
the final time. -/
theorem mapsTo_final_of_forall_not_mem {Φ : AmbientIsotopy Y} {K W : Set Y} (hKW : K ⊆ W)
    (hΦK : ∀ t x, x ∉ K → Φ.toContinuousMap (t, x) = x) : MapsTo Φ.final W W := by
  intro x hx
  by_cases hxK : x ∈ K
  · by_contra hy
    have hyK : Φ.final x ∉ K := fun h ↦ hy (hKW h)
    have h := Φ.finalHomeomorph.injective (a₁ := Φ.final x) (a₂ := x) (by
      simpa only [finalHomeomorph_apply, final_apply] using hΦK 1 _ hyK)
    exact hyK (by rw [h]; exact hxK)
  · simpa only [final_apply, hΦK 1 x hxK] using hx

/-- **Homogeneity lemma.** For two points `p` and `q` of a preconnected open subset `W` of a
finite-dimensional Hausdorff topological manifold, some ambient isotopy fixing every point outside
a compact subset of `W` at all times has final map sending `p` to `q`. -/
theorem exists_final_eq_of_isPreconnected
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] {W : Set M} (hW : IsOpen W)
    (hWc : IsPreconnected W)
    {p q : M} (hp : p ∈ W) (hq : q ∈ W) :
    ∃ Φ : AmbientIsotopy M, ∃ K : Set M, IsCompact K ∧ K ⊆ W ∧ Φ.final p = q ∧
      ∀ t x, x ∉ K → Φ.toContinuousMap (t, x) = x := by
  refine hWc.induction₂ (fun a b ↦ ∃ Φ : AmbientIsotopy M, ∃ K : Set M, IsCompact K ∧ K ⊆ W ∧
    Φ.final a = b ∧ ∀ t x, x ∉ K → Φ.toContinuousMap (t, x) = x)
    (fun a ha ↦ nhdsWithin_le_nhds ?_) ?_ ?_ hp hq
  · obtain ⟨U, hU, haU, K, hK, hKW, hmove⟩ := exists_final_eq_of_mem_nhds (E := E) (hW.mem_nhds ha)
    filter_upwards [hU.mem_nhds haU] with b hb
    obtain ⟨Φ, hΦ, hfix⟩ := hmove b hb
    exact ⟨Φ, K, hK, hKW, hΦ, hfix⟩
  · rintro a b c - - - ⟨Φ, K, hK, hKW, hab, hΦK⟩ ⟨Ψ, L, hL, hLW, hbc, hΨL⟩
    refine ⟨Φ.trans Ψ, K ∪ L, hK.union hL, union_subset hKW hLW, by simp [hab, hbc],
      fun t x hx ↦ ?_⟩
    rw [mem_union, not_or] at hx
    rw [trans_apply, hΦK t x hx.1, hΨL t x hx.2]
  · rintro a b - - ⟨Φ, K, hK, hKW, hab, hΦK⟩
    exact ⟨Φ.symm, K, hK, hKW, by rw [← hab, symm_final_final],
      fun t x hx ↦ symm_apply_eq_self (hΦK t x hx)⟩

/-- **Homogeneity lemma.** For two points `p` and `q` of a connected finite-dimensional Hausdorff
topological manifold, some ambient isotopy fixing every point outside a compact set at all times
has final map sending `p` to `q`. -/
theorem exists_final_eq
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [PreconnectedSpace M]
    (p q : M) :
    ∃ Φ : AmbientIsotopy M, ∃ K : Set M, IsCompact K ∧ Φ.final p = q ∧
      ∀ t x, x ∉ K → Φ.toContinuousMap (t, x) = x := by
  obtain ⟨Φ, K, hK, -, hpq, hfix⟩ :=
    exists_final_eq_of_isPreconnected (E := E) isOpen_univ isPreconnected_univ (mem_univ p)
      (mem_univ q)
  exact ⟨Φ, K, hK, hpq, hfix⟩

/-- **Moving finite configurations.** In a finite-dimensional Hausdorff topological manifold of
real dimension greater than one, two configurations indexed by a finite set, each injective on
that set and contained in a preconnected open set `W`, are matched by an ambient isotopy fixing
every point outside a compact subset of `W` at all times. Source and target may overlap. -/
theorem exists_final_eqOn_of_isPreconnected {ι : Type*}
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] (hdim : 1 < Module.rank ℝ E)
    {W : Set M} (hW : IsOpen W) (hWc : IsPreconnected W) (s : Finset ι) {f g : ι → M}
    (hf : InjOn f s) (hg : InjOn g s) (hfW : MapsTo f s W) (hgW : MapsTo g s W) :
    ∃ Φ : AmbientIsotopy M, ∃ K : Set M, IsCompact K ∧ K ⊆ W ∧ EqOn (Φ.final ∘ f) g s ∧
      ∀ t x, x ∉ K → Φ.toContinuousMap (t, x) = x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨refl M, ∅, isCompact_empty, empty_subset _, by simp, fun _ _ _ ↦ refl_apply _⟩
  | @insert a s has ih =>
    have hs : (s : Set ι) ⊆ (↑(insert a s) : Set ι) := by simp
    obtain ⟨Φ, K, hK, hKW, hΦ, hΦK⟩ :=
      ih (hf.mono hs) (hg.mono hs) (hfW.mono_left hs) (hgW.mono_left hs)
    let P : Set M := g '' (s : Set ι)
    have hP : P.Finite := s.finite_toSet.image g
    have hfaW : Φ.final (f a) ∈ W := mapsTo_final_of_forall_not_mem hKW hΦK (hfW (by simp))
    have hfaP : Φ.final (f a) ∉ P := by
      rintro ⟨i, hi, heq⟩
      have hai := hf (by simp : a ∈ (↑(insert a s) : Set ι)) (hs hi)
        (Φ.finalHomeomorph.injective (by
          simpa only [finalHomeomorph_apply, Function.comp_apply] using
            heq.symm.trans (hΦ hi).symm))
      exact has (hai ▸ hi)
    have hgaP : g a ∉ P := by
      rintro ⟨i, hi, heq⟩
      exact has (hg (hs hi) (by simp) heq ▸ hi)
    obtain ⟨Ψ, L, hL, hLW, hΨ, hΨL⟩ := exists_final_eq_of_isPreconnected (E := E)
      (hW.sdiff hP.isClosed)
      (isPreconnected_sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank hdim hW hWc hP.isClosed
        hP.isDiscrete)
      ⟨hfaW, hfaP⟩ ⟨hgW (by simp), hgaP⟩
    refine ⟨Φ.trans Ψ, K ∪ L, hK.union hL, union_subset hKW (hLW.trans sdiff_subset), ?_,
      fun t x hx ↦ ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simpa using hΨ
      · have hΦi : Φ.final (f i) = g i := hΦ hi
        simp only [Function.comp_apply, final_trans, hΦi]
        simpa only [final_apply] using hΨL 1 (g i) fun hiL ↦ (hLW hiL).2 ⟨i, hi, rfl⟩
    · rw [mem_union, not_or] at hx
      rw [trans_apply, hΦK t x hx.1, hΨL t x hx.2]

/-- **Moving finite ordered configurations.** In a finite-dimensional Hausdorff topological
manifold of real dimension greater than one, two finite ordered configurations of distinct points
of a preconnected open set `W` are related by an ambient isotopy fixing every point outside a
compact subset of `W` at all times. -/
theorem exists_final_comp_eq_of_isPreconnected {ι : Type*} [Finite ι]
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] (hdim : 1 < Module.rank ℝ E)
    {W : Set M} (hW : IsOpen W) (hWc : IsPreconnected W) {f g : ι → M}
    (hf : Function.Injective f) (hg : Function.Injective g) (hfW : ∀ i, f i ∈ W)
    (hgW : ∀ i, g i ∈ W) :
    ∃ Φ : AmbientIsotopy M, ∃ K : Set M, IsCompact K ∧ K ⊆ W ∧ Φ.final ∘ f = g ∧
      ∀ t x, x ∉ K → Φ.toContinuousMap (t, x) = x := by
  classical
  cases nonempty_fintype ι
  obtain ⟨Φ, K, hK, hKW, hΦ, hΦK⟩ := exists_final_eqOn_of_isPreconnected hdim hW hWc
    Finset.univ hf.injOn hg.injOn (fun i _ ↦ hfW i) (fun i _ ↦ hgW i)
  exact ⟨Φ, K, hK, hKW, funext fun i ↦ hΦ (by simp), hΦK⟩

end TauCeti.AmbientIsotopy
