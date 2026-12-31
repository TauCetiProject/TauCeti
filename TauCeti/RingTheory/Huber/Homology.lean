/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.RingTheory.Huber.OpenMapping

/-!
# Bounded torsion in homology over a Tate algebra

The theorem `CategoryTheory.ShortComplex.eventually_pow_smul_homology_eq_zero_of_isTateRing`
compares a short complex of modules over a commutative ring `R` with an exact pair of linear
maps over a Tate `R`-algebra `A`. The first comparison has neighbourhood image and the
middle comparison is injective with bounded image. The comparisons respect boundaries and
send cycles to cycles. Under the open mapping hypotheses on the ambient modules and maps,
all sufficiently large powers of a scalar with topologically nilpotent image in `A` kill
the homology of the short complex.

## References

* P. Scholze, *Perfectoid spaces*, Publications Mathématiques de l'IHÉS 116 (2012),
  §6, proof of Proposition 6.10(iii).
* `LinearMap.eventually_pow_smul_inter_ker_subset_image_of_isTateRing` and
  `CategoryTheory.ShortComplex.le_annihilator_homology_iff` in Tau Ceti.
* AI assistance: OpenAI Codex (gpt-6.2-sol, medium).
-/

public section

open Filter Pointwise Topology TauCeti.Huber

namespace CategoryTheory.ShortComplex

universe u v

/-- Let `S` be a short complex of `R`-modules and `f, g` an exact pair over a Tate
`R`-algebra. Assume `f` is continuous at zero and `g` is continuous. The source of
`f` is complete and first countable, the middle module is completely metrisable and
the last module is `T₁`. Suppose the image of `i` is a neighbourhood of zero, `j` is
injective with bounded image, `j ∘ S.f = f ∘ i`, and `j` takes cycles into the kernel
of `g`. If `w` has topologically nilpotent image in `A`, all sufficiently large powers
of `w` annihilate `S.homology`. -/
theorem eventually_pow_smul_homology_eq_zero_of_isTateRing
    {R : Type u} [CommRing R] (S : ShortComplex (ModuleCat.{v} R))
    {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
    [Algebra R A]
    {M : Type*} [AddCommGroup M] [UniformSpace M] [IsUniformAddGroup M] [CompleteSpace M]
    [(𝓝 (0 : M)).IsCountablyGenerated] [Module A M] [ContinuousSMul A M] [Module R M]
    {N : Type*} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [TopologicalSpace.IsCompletelyMetrizableSpace N] [Module A N] [ContinuousConstSMul A N]
    [Module R N] [IsScalarTower R A N]
    {P : Type*} [AddCommGroup P] [TopologicalSpace P] [T1Space P] [Module A P]
    (f : M →ₗ[A] N) (g : N →ₗ[A] P) (hex : Function.Exact f g)
    (hf : ContinuousAt (f : M → N) 0) (hg : Continuous g)
    (i : S.X₁ →ₗ[R] M) (j : S.X₂ →ₗ[R] N) (hj : Function.Injective j)
    (hcomm : ∀ x, j (S.f.hom x) = f (i x))
    (hcycles : ∀ x, S.g.hom x = 0 → g (j x) = 0)
    (hi : Set.range i ∈ 𝓝 0) (hb : TauCeti.IsModuleBounded A (Set.range j))
    {w : R} (hw : IsTopologicallyNilpotent (algebraMap R A w)) :
    ∀ᶠ n : ℕ in atTop, ∀ z : S.homology, w ^ n • z = 0 := by
  filter_upwards [f.eventually_pow_smul_inter_ker_subset_image_of_isTateRing hex hf hg hw hb hi]
    with n hn
  rw [← Module.mem_annihilator, ← Ideal.span_singleton_le_iff_mem,
    S.le_annihilator_homology_iff, Submodule.ideal_span_singleton_smul]
  intro z hz
  obtain ⟨x, hx, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz
  have hx' : j x ∈ Set.range j ∩ (g.ker : Set N) :=
    ⟨Set.mem_range_self x, LinearMap.mem_ker.mpr (hcycles x (LinearMap.mem_ker.mp hx))⟩
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hn (Set.smul_mem_smul_set hx')
  rw [← map_pow, IsScalarTower.algebraMap_smul A, ← map_smul j] at hy
  exact ⟨y, hj ((hcomm y).trans hy)⟩

end CategoryTheory.ShortComplex
