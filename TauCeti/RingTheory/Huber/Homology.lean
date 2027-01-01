/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.Homology
public import TauCeti.RingTheory.Huber.OpenMapping

/-!
# Bounded torsion in homology over a Tate algebra

The theorem `Topology.IsStrictMap.eventually_pow_smul_homology_eq_zero` uses bounded lifting
for a strict linear map to turn scaled cycles into boundaries.

The specialization `CategoryTheory.ShortComplex.eventually_pow_smul_homology_eq_zero_of_isTateRing`
compares a short complex of modules over a commutative ring `R` with an exact pair of linear
maps over a Tate `R`-algebra `A`. The first comparison has neighbourhood image and the
middle comparison is injective with bounded image. The comparisons respect boundaries and
send cycles to cycles. Under the open mapping hypotheses on the ambient modules and maps,
all sufficiently large powers of a scalar with topologically nilpotent image in `A` kill
the homology of the short complex.

## References

* P. Scholze, *Perfectoid spaces*, Publications Mathématiques de l'IHÉS 116 (2012),
  §6, proof of Proposition 6.10(iii).
* `Topology.IsStrictMap.eventually_pow_smul_homology_eq_zero` in Tau Ceti.
* AI assistance: OpenAI Codex.
-/

public section

open Filter Pointwise Topology TauCeti.Huber CategoryTheory

universe u v

namespace CategoryTheory.ShortComplex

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
    [(𝓝 (0 : M)).IsCountablyGenerated] [Module A M] [ContinuousSMul A M]
    {N : Type*} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [TopologicalSpace.IsCompletelyMetrizableSpace N] [Module A N] [ContinuousConstSMul A N]
    [Module R N] [IsScalarTower R A N]
    {P : Type*} [AddCommGroup P] [TopologicalSpace P] [T1Space P] [Module A P]
    (f : M →ₗ[A] N) (g : N →ₗ[A] P) (hex : Function.Exact f g)
    (hf : ContinuousAt (f : M → N) 0) (hg : Continuous g)
    (i : S.X₁ → M) (j : S.X₂ →ₗ[R] N) (hj : Function.Injective j)
    (hcomm : ∀ x, j (S.f.hom x) = f (i x))
    (hcycles : ∀ x, S.g.hom x = 0 → g (j x) = 0)
    (hi : Set.range i ∈ 𝓝 0) (hb : TauCeti.IsModuleBounded A (Set.range j))
    {w : R} (hw : IsTopologicallyNilpotent (algebraMap R A w)) :
    ∀ᶠ n : ℕ in atTop, ∀ z : S.homology, w ^ n • z = 0 := by
  have hr : IsClosed (f.range : Set N) := by
    rw [← hex.linearMap_ker_eq]
    exact isClosed_singleton.preimage hg
  refine (f.isStrictMap_of_isClosed_range_of_isTateRing hf hr).eventually_pow_smul_homology_eq_zero
    S i j hj hcomm ?_ hi hb hw
  intro x hx
  rw [← hex.linearMap_ker_eq]
  exact LinearMap.mem_ker.mpr (hcycles x hx)

end CategoryTheory.ShortComplex
