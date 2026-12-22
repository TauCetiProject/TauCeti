/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.RepresentationTheory.Smooth.Abelian
public import TauCeti.RepresentationTheory.Smooth.Averaging
public import TauCeti.RepresentationTheory.Smooth.Coinvariants
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.Exact
import TauCeti.RepresentationTheory.Coinvariants
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Smooth.Exact

/-!
# Jacquet's lemma and exactness of coinvariants

Let `N` be a topological group that is the union of a directed family of compact subgroups `U i`,
each of invertible pro-order in the commutative ring `A` (`TauCeti.HasUnitProOrder A (U i)`). The
example is the unipotent radical of a parabolic subgroup of a `p`-adic group, with `p` invertible
in `A`: it is the union of an increasing sequence of compact open subgroups.

**Jacquet's lemma** describes the kernel of the projection `V → V_N` for a smooth representation
`V` of `N`: a vector `v` lies in it exactly when its average `e_{U i} v` over some `U i`
(`Representation.smoothAverage`) is zero. Indeed the kernel for `N` is the sum of the kernels for
the subgroups `U i`, and the kernel for `U i` is the kernel of the projector `e_{U i}`.

Averages commute with intertwining maps, so coinvariants are exact: if `V' → V → V''` is exact and
`v` maps to zero in `V''_N`, then some average `e_{U i} v` maps to zero in `V''`. This average
comes from `V'`, and it has the same class in `V_N` as `v`. For a normal subgroup `N` of `G`, the
functor `TauCeti.SmoothRep.quotientToCoinvariantsFunctor` from smooth representations of `G` to
smooth representations of `G ⧸ N` is thus exact.

## Main results

* `Representation.smoothAverage_apply_eq_zero_of_le`: if `e_H v = 0`, then `e_K v = 0` for every
  larger compact subgroup `K` of invertible pro-order.
* `Representation.coinvariantsKer_eq_iSup_ker_smoothAverage`: the kernel of `V → V_N` is the sum of
  the kernels of the projectors `e_{U i}`, if the subgroups `U i` generate `N`.
* `Representation.mem_coinvariantsKer_iff_exists_smoothAverage_eq_zero`: Jacquet's lemma.
* `Representation.IntertwiningMap.coinvariantsMap_exact`,
  `Representation.IntertwiningMap.coinvariantsMap_injective`: coinvariants preserve exact pairs and
  injective maps of smooth representations.
* `TauCeti.SmoothRep.preservesHomology_quotientToCoinvariantsFunctor`,
  `TauCeti.SmoothRep.preservesFiniteLimits_quotientToCoinvariantsFunctor`,
  `TauCeti.SmoothRep.shortExact_map_quotientToCoinvariantsFunctor`: the functor of
  `N`-coinvariants is exact.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), Proposition 3.2.1, Corollary 3.2.2 and Proposition 3.2.3.
-/

public section

open CategoryTheory Limits

namespace Representation

variable {A N V : Type*} [CommRing A] [Group N] [TopologicalSpace N] [SeparatelyContinuousMul N]
  [AddCommGroup V] [Module A V]

/-- **Vanishing averages stay zero at larger subgroups**: if the average of `v` over `H` is zero, so
is its average over every compact subgroup `K` of invertible pro-order that contains `H`. -/
theorem smoothAverage_apply_eq_zero_of_le (ρ : Representation A N V) [IsSmooth ρ]
    {H K : Subgroup N} [CompactSpace H] [CompactSpace K] (hH : TauCeti.HasUnitProOrder A H)
    (hK : TauCeti.HasUnitProOrder A K) (hHK : H ≤ K) {v : V}
    (hv : smoothAverage (ρ.comp H.subtype) hH v = 0) :
    smoothAverage (ρ.comp K.subtype) hK v = 0 := by
  rw [← LinearMap.mem_ker, ker_smoothAverage] at hv ⊢
  exact ρ.coinvariantsKer_comp_subtype_mono hHK hv

section Exhaustion

variable {ι : Type*} {U : ι → Subgroup N} [∀ i, CompactSpace (U i)]
  (hU : ∀ i, TauCeti.HasUnitProOrder A (U i))

/-- If the compact subgroups `U i` of invertible pro-order generate `N`, the coinvariant kernel of a
smooth representation of `N` is the sum of the kernels of the averaging projectors `e_{U i}`. -/
theorem coinvariantsKer_eq_iSup_ker_smoothAverage (ρ : Representation A N V) [IsSmooth ρ]
    (hN : ⨆ i, U i = ⊤) :
    Coinvariants.ker ρ = ⨆ i, LinearMap.ker (smoothAverage (ρ.comp (U i).subtype) (hU i)) := by
  simpa only [ker_smoothAverage] using ρ.coinvariantsKer_eq_iSup_comp_subtype hN

variable [Nonempty ι] (hd : Directed (· ≤ ·) U) (hN : ⨆ i, U i = ⊤)

include hd hN in
/-- **Jacquet's lemma.** Let `N` be the union of a nonempty directed family of compact subgroups
`U i` of invertible pro-order. A vector of a smooth representation of `N` lies in the coinvariant
kernel, that is, it dies in the coinvariants, if and only if its average over some `U i` is zero. -/
theorem mem_coinvariantsKer_iff_exists_smoothAverage_eq_zero (ρ : Representation A N V)
    [IsSmooth ρ] {v : V} :
    v ∈ Coinvariants.ker ρ ↔ ∃ i, smoothAverage (ρ.comp (U i).subtype) (hU i) v = 0 := by
  simp only [ρ.coinvariantsKer_eq_iSup_comp_subtype hN, ← LinearMap.mem_ker, ker_smoothAverage]
  exact Submodule.mem_iSup_of_directed _ <|
    Directed.mono_comp (· ≤ ·) (fun _ _ h ↦ ρ.coinvariantsKer_comp_subtype_mono h) hd

namespace IntertwiningMap

variable {V' V'' : Type*} [AddCommGroup V'] [Module A V'] [AddCommGroup V''] [Module A V'']
  {ρ' : Representation A N V'} {ρ : Representation A N V} {ρ'' : Representation A N V''}

include hU hd hN

/-- **Coinvariants preserve exact pairs.** Let `N` be the union of a nonempty directed family of
compact subgroups of invertible pro-order, and `V' → V → V''` an exact pair of intertwining maps
with `V` and `V''` smooth. Then `V'_N → V_N → V''_N` is exact. -/
theorem coinvariantsMap_exact [IsSmooth ρ] [IsSmooth ρ''] (f : ρ'.IntertwiningMap ρ)
    (g : ρ.IntertwiningMap ρ'') (h : Function.Exact f g) :
    Function.Exact (Coinvariants.map ρ' ρ f) (Coinvariants.map ρ ρ'' g) := by
  intro x
  induction x using Coinvariants.induction_on with | h v => ?_
  constructor
  · intro hv
    rw [Coinvariants.map_mk, Coinvariants.mk_eq_zero,
      mem_coinvariantsKer_iff_exists_smoothAverage_eq_zero hU hd hN] at hv
    obtain ⟨i, hi⟩ := hv
    -- The average of `v` over `U i` maps to zero, so it comes from a vector `w` of `V'`.
    have hav := map_smoothAverage (ρ.comp (U i).subtype) (hU i) (g.res (U i).subtype) v
    rw [coe_res, hi] at hav
    obtain ⟨w, hw⟩ := (h _).1 hav
    refine ⟨Coinvariants.mk ρ' w, ?_⟩
    rw [Coinvariants.map_mk, hw, Coinvariants.mk_eq_iff]
    exact ρ.coinvariantsKer_comp_le (U i).subtype
      (smoothAverage_apply_sub_mem_ker (ρ.comp (U i).subtype) (hU i) v)
  · rintro ⟨y, hy⟩
    induction y using Coinvariants.induction_on with | h w => ?_
    rw [← hy, Coinvariants.map_mk, Coinvariants.map_mk, h.apply_apply_eq_zero, map_zero]

/-- **Coinvariants preserve injective maps.** Let `N` be the union of a nonempty directed family of
compact subgroups of invertible pro-order. An injective intertwining map into a smooth
representation of `N` is injective on coinvariants. -/
theorem coinvariantsMap_injective [IsSmooth ρ] (f : ρ'.IntertwiningMap ρ)
    (hf : Function.Injective f) : Function.Injective (Coinvariants.map ρ' ρ f) := by
  have := IsSmooth.of_injective f hf
  -- Apply exactness to the pair `0 → V' → V`.
  have h := coinvariantsMap_exact hU hd hN (0 : (trivial A N PUnit.{1}).IntertwiningMap ρ') f
    fun v ↦ by simp [map_eq_zero_iff f hf]
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := (h x).1 hx
  induction y using Coinvariants.induction_on with | h w => ?_
  rw [Coinvariants.map_mk, coe_zero, Pi.zero_apply, map_zero]

end IntertwiningMap

end Exhaustion

end Representation

namespace TauCeti

namespace SmoothRep

universe w u v

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {N : Subgroup G} [N.Normal]

/-- Taking `N`-coinvariants of smooth representations is an additive functor. -/
instance additive_quotientToCoinvariantsFunctor :
    (quotientToCoinvariantsFunctor.{w} A N).Additive where
  map_add {_ _ f _} := ObjectProperty.hom_ext _ <|
    (Rep.quotientToCoinvariantsFunctor A N).map_add (f := f.hom)

variable {ι : Type*} [Nonempty ι] {U : ι → Subgroup N} [∀ i, CompactSpace (U i)]
  (hU : ∀ i, HasUnitProOrder A (U i)) (hd : Directed (· ≤ ·) U) (hN : ⨆ i, U i = ⊤)

include hU hd hN

/-- **Coinvariants are exact** for a normal subgroup `N` that is the union of a nonempty directed
family of compact subgroups of invertible pro-order: the functor `V ↦ V_N` from smooth
representations of `G` to smooth representations of `G ⧸ N` preserves homology. -/
theorem preservesHomology_quotientToCoinvariantsFunctor :
    (quotientToCoinvariantsFunctor.{w} A N).PreservesHomology := by
  refine Functor.preservesHomology_of_map_exact (quotientToCoinvariantsFunctor A N) fun S hS ↦
    (exact_iff_function_exact (S.map _)).2 ?_
  have h := Representation.IntertwiningMap.coinvariantsMap_exact hU hd hN
    ((Rep.resFunctor N.subtype).map S.f.hom).hom ((Rep.resFunctor N.subtype).map S.g.hom).hom
    ((exact_iff_function_exact S).1 hS)
  -- The functor acts on classes of vectors as `Coinvariants.map` of the restricted maps.
  exact h

/-- **Coinvariants are left exact** for a normal subgroup `N` that is the union of a nonempty
directed family of compact subgroups of invertible pro-order: the functor `V ↦ V_N` preserves finite
limits. It preserves all colimits, because it is a left adjoint. -/
theorem preservesFiniteLimits_quotientToCoinvariantsFunctor :
    PreservesFiniteLimits (quotientToCoinvariantsFunctor.{w} A N) :=
  have := preservesHomology_quotientToCoinvariantsFunctor.{w} hU hd hN
  Functor.preservesFiniteLimits_of_preservesHomology _

/-- **Coinvariants preserve short exact sequences** for a normal subgroup `N` that is the union of a
nonempty directed family of compact subgroups of invertible pro-order: if `0 → V₁ → V₂ → V₃ → 0` is
exact, so is `0 → (V₁)_N → (V₂)_N → (V₃)_N → 0`. -/
theorem shortExact_map_quotientToCoinvariantsFunctor {S : ShortComplex (SmoothRep.{w} A G)}
    (hS : S.ShortExact) : (S.map (quotientToCoinvariantsFunctor A N)).ShortExact :=
  have := preservesFiniteLimits_quotientToCoinvariantsFunctor.{w} hU hd hN
  hS.map_of_exact _

end SmoothRep

end TauCeti
