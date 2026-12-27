/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Torsion
public import Mathlib.Topology.Algebra.Group.CompactOpen
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Compact groups of characters

Let a compact group `G` act by characters on a group `A`, that is, let `χ : G →* A →* T` be a
homomorphism with `T` commutative, such that for each `a` the value `χ g a` is `1` for all `g` near
`1`. Then all values are roots of unity, and the image of `G` is a closed subgroup of the group of
characters of `A` with the topology of pointwise convergence. This file proves it for characters
that are trivial on a normal subgroup `N`, with values in any discrete group that contains the
roots of unity of `T`. It is the topological part of the embedding of the tame inertia group.

## Main results

* `MonoidHom.exists_isClosedEmbedding_of_eventually_eq_one`: the closed embedding of `G ⧸ χ.ker`
  into the characters of `A ⧸ N`, for `G` compact, `χ g a = 1` for `g` near `1`, `χ` trivial on
  `N`, and discrete topologies on `A ⧸ N` and on the group of values. There is an additive form.

## References

* P. Scholze, *Étale cohomology of diamonds*, Proposition 21.16.
-/

public section

open Topology Filter

namespace MonoidHom

variable {G A T M : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [CompactSpace G] [Group A] [CommGroup T] [CommGroup M] [TopologicalSpace M] [DiscreteTopology M]

/-- **A compact group of characters is closed in the group of all characters.** Let `G` be a compact
group and `χ : G →* A →* T` a homomorphism such that for each `a` the value `χ g a` is `1` for all
`g` near `1`, and such that each `χ g` is trivial on the normal subgroup `N` of `A`. Let `A ⧸ N` and
`M` be discrete, and let `i : M →* T` be injective with all elements of finite order of `T` in its
range. Then `χ` induces a closed embedding of `G ⧸ χ.ker` into the group of characters of `A ⧸ N`
with values in `M`. -/
@[to_additive /-- **A compact additive group of characters is closed in the group of all
characters.** Let `G` be a compact additive group and `χ : G →+ A →+ T` a homomorphism such that for
each `a` the value `χ g a` is `0` for all `g` near `0`, and such that each `χ g` is trivial on the
normal subgroup `N` of `A`. Let `A ⧸ N` and `M` be discrete, and let `i : M →+ T` be injective with
all elements of finite order of `T` in its range. Then `χ` induces a closed embedding of
`G ⧸ χ.ker` into the group of characters of `A ⧸ N` with values in `M`. -/]
theorem exists_isClosedEmbedding_of_eventually_eq_one (χ : G →* A →* T)
    (hχ : ∀ a, ∀ᶠ g in 𝓝 (1 : G), χ g a = 1) (N : Subgroup A) [N.Normal]
    (hN : ∀ g, ∀ a ∈ N, χ g a = 1) [TopologicalSpace (A ⧸ N)] [DiscreteTopology (A ⧸ N)]
    (i : M →* T) (hi : Function.Injective i) (hrange : CommGroup.torsion T ≤ i.range) :
    ∃ φ : G ⧸ χ.ker →* ((A ⧸ N) →ₜ* M),
      (∀ (g : G) (a : A), i (φ g a) = χ g a) ∧ IsClosedEmbedding φ := by
  have htors (g : G) (a : A) : χ g a ∈ i.range := by
    let ψ : G →* T := (eval a).comp χ
    have hψ : IsOfFinOrder ψ :=
      ψ.isOfFinOrder_of_isOpen_ker (ψ.isOpen_ker_iff_eventually_eq_one.mpr (hχ a))
    exact hrange ((eval g).isOfFinOrder hψ)
  -- The character of `A ⧸ N` that `g` defines.
  have hex (g : G) : ∃ f : (A ⧸ N) →ₜ* M, ∀ a : A, i (f a) = χ g a := by
    let ψ : A →* M := (ofInjective hi).symm.toMonoidHom.comp ((χ g).codRestrict i.range (htors g))
    have hψ (a : A) : i (ψ a) = χ g a := apply_ofInjective_symm hi _
    exact ⟨⟨QuotientGroup.lift N ψ fun a ha ↦
      mem_ker.mpr (hi (by rw [hψ, hN g a ha, map_one])), continuous_of_discreteTopology⟩, hψ⟩
  choose m hm using hex
  have hext {f f' : (A ⧸ N) →ₜ* M} (h : ∀ a : A, i (f a) = i (f' a)) : f = f' :=
    DFunLike.ext _ _ fun b ↦ by
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective b
      exact hi (h a)
  let Φ : G →* ((A ⧸ N) →ₜ* M) := mk' m fun g h ↦ hext fun a ↦ by
    rw [mul_apply, map_mul i, hm, hm, hm, map_mul χ, mul_apply]
  have hΦ (g : G) (a : A) : i (Φ g a) = χ g a := by rw [mk'_apply, hm]
  have hker : Φ.ker = χ.ker := by
    ext g
    rw [mem_ker, mem_ker]
    refine ⟨fun hg ↦ MonoidHom.ext fun a ↦ ?_, fun hg ↦ hext fun a ↦ ?_⟩
    · rw [← hΦ, hg, one_apply, map_one, one_apply]
    · rw [hΦ, hg, one_apply, one_apply, map_one]
  refine ⟨QuotientGroup.lift _ Φ hker.ge, fun g a ↦ by rw [QuotientGroup.lift_mk, hΦ],
    Continuous.isClosedEmbedding ?_ ((QuotientGroup.injective_lift_iff _ _ hker.ge).mpr hker.symm)⟩
  refine (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr ?_
  refine ContinuousMonoidHom.isClosedEmbedding_coe.isInducing.continuous_iff.mpr
    (continuous_pi fun b ↦ ?_)
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective b
  let f : G →* M := mk' (fun g ↦ Φ g a) fun g h ↦ by
    rw [map_mul, mul_apply]
  refine f.continuous_of_isOpen_ker (f.isOpen_ker_iff_eventually_eq_one.mpr ?_)
  filter_upwards [hχ a] with g hg
  exact hi (by rw [mk'_apply, hΦ, hg, map_one])

end MonoidHom
