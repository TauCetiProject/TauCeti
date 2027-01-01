/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.Topology.Algebra.Module.Bounded

/-!
# Bounded torsion in homology for a strict map

The theorem `Topology.IsStrictMap.eventually_pow_smul_homology_eq_zero` compares a short
complex with a strict linear map. The image of each cycle lies in the range of the map.
By bounded lifting, the images under `j` of scaled cycles lift through `f` to elements
of `Set.range i`. Thus each such image lies in `f '' Set.range i`. Injectivity of `j`
then makes the scaled cycles boundaries.

## References

* `Topology.IsStrictMap.eventually_pow_smul_inter_range_subset_image` and
  `CategoryTheory.ShortComplex.le_annihilator_homology_iff` in Tau Ceti.
* AI assistance: OpenAI Codex.
-/

public section

open Filter Pointwise Topology CategoryTheory

universe u v

namespace Topology.IsStrictMap

/-- Let `f` be a strict linear map and `S` a short complex of `R`-modules. Suppose `i` has
neighbourhood image at zero and `j` is injective with bounded image. If `j ∘ S.f = f ∘ i`
and `j` sends cycles into the range of `f`, then all sufficiently large powers of a scalar
whose image in `A` is topologically nilpotent annihilate `S.homology`. -/
theorem eventually_pow_smul_homology_eq_zero
    {R : Type u} [CommRing R]
    {A : Type*} [Ring A] [TopologicalSpace A] [Algebra R A]
    {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [Module A M]
    {N : Type*} [AddCommGroup N] [TopologicalSpace N] [Module A N]
    [Module R N] [IsScalarTower R A N]
    {f : M →ₗ[A] N} (hf : IsStrictMap f) (S : ShortComplex (ModuleCat.{v} R))
    (i : S.X₁ → M) (j : S.X₂ →ₗ[R] N) (hj : Function.Injective j)
    (hcomm : ∀ x, j (S.f.hom x) = f (i x))
    (hcycles : ∀ x, S.g.hom x = 0 → j x ∈ f.range)
    (hi : Set.range i ∈ 𝓝 0) (hb : TauCeti.IsModuleBounded A (Set.range j))
    {w : R} (hw : IsTopologicallyNilpotent (algebraMap R A w)) :
    ∀ᶠ n : ℕ in atTop, ∀ z : S.homology, w ^ n • z = 0 := by
  filter_upwards [hf.eventually_pow_smul_inter_range_subset_image hw hb hi]
    with n hn
  rw [← Module.mem_annihilator, ← Ideal.span_singleton_le_iff_mem,
    S.le_annihilator_homology_iff, Submodule.ideal_span_singleton_smul]
  intro z hz
  obtain ⟨x, hx, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz
  have hx' : j x ∈ Set.range j ∩ (f.range : Set N) :=
    ⟨Set.mem_range_self x, hcycles x (LinearMap.mem_ker.mp hx)⟩
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hn (Set.smul_mem_smul_set hx')
  rw [← map_pow, IsScalarTower.algebraMap_smul A, ← map_smul j] at hy
  exact ⟨y, hj ((hcomm y).trans hy)⟩

end Topology.IsStrictMap
