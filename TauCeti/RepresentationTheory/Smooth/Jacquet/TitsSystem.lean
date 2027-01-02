/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TitsSystem.Bruhat.Basic
public import TauCeti.RepresentationTheory.Smooth.Jacquet.StableRange
import TauCeti.RepresentationTheory.HeckeOperator.TitsSystem

/-!
# Iwahori-fixed vectors and the Jacquet module

Let `G` be a topological group, let `K` be a compact subgroup, and suppose that there is a Tits
system in a group `H` and a homomorphism `ψ : H → G` whose image contains `K` and under which the
preimage of `K` is `B`. This is the situation of an Iwahori subgroup of a reductive `p`-adic group
and its affine Tits system. If the numbers of cosets of `K` in the double cosets of the simple
reflections are units of the commutative ring `A`, then the double coset operators `[K ψ(h) K]` are
invertible on `V^K` for every representation `V` of `G` over `A`
(`TauCeti.TitsSystem.isUnit_invariantsDoubleCosetOperator_of_comap_eq`).

Suppose moreover that `V` is smooth and that `K = K₁ φ(φ⁻¹(K))` for a homomorphism `φ : M → G` and a
compact subgroup `K₁` of `K` of pro-order invertible in `A` that `φ(φ⁻¹(K))` normalizes. For an
Iwahori subgroup this is its pro-`p` radical. Let every element of `K₁` be a product `n φ(m) l` with
`n ∈ K₁ ∩ N`, `m ∈ φ⁻¹(K₁)` and `l ∈ K₁ ∩ N'`, which holds if `K₁` has an Iwahori factorization with
respect to `N`, `φ` and `N'`. Let `a` be an element of `M` that is strictly positive for `K₁`, with
`φ a ∈ ψ(H)`, such that conjugation by `a⁻¹` maps `φ⁻¹(K₁)` and `φ⁻¹(K)` into themselves. Let
`pr : V → W` be a surjective `M`-equivariant map with kernel `V(N)`, so that `W` is a model of the
Jacquet module `V_N`. Then `pr` maps `V^K` isomorphically onto the vectors of `W` fixed by `φ⁻¹(K)`.
This is the theorem of Borel and Casselman. The representation need not be admissible, and the
pro-order of `K` need not be invertible in `A`. If it is, and the elements of `K` factor in this
way, then one can take `K₁ = K`.

## Main results

* `Representation.IntertwiningMap.invariantsComap_bijective_of_titsSystem`: the isomorphism of `V^K`
  with the vectors of the Jacquet module fixed by `φ⁻¹(K)`.

## References

* A. Borel, *Admissible representations of a semi-simple group over a local field with vectors fixed
  under an Iwahori subgroup*, Invent. Math. **35** (1976), 233–259, Lemma 4.7.
* W. Casselman, *The unramified principal series of `p`-adic groups I*, Compositio Math. **40**
  (1980), Proposition 2.4.
-/

public section

open scoped Pointwise

variable {A G H V : Type*} [CommRing A] [Group G] [Group H] [AddCommGroup V] [Module A V]
  {ρ : Representation A G V} {K K₁ : Subgroup G} [TopologicalSpace G] [SeparatelyContinuousMul G]

namespace Representation.IntertwiningMap

variable {M W : Type*} [Group M] [AddCommGroup W] [Module A W] {φ : M →* G} {N N' : Subgroup G}
  {a : M} {J : Representation A M W}

/-- **Iwahori-fixed vectors and the Jacquet module** (Borel, Casselman). Let `ρ` be smooth, let
`pr : V → W` be a surjective intertwining map with kernel `V(N)`, and let the compact subgroup `K`
be a product `K₁ φ(φ⁻¹(K))`, where `K₁ ≤ K` is compact, of pro-order invertible in `A`, and
normalized by `φ(φ⁻¹(K))`. Let every element of `K₁` be a product `n φ(m) l` with `n ∈ K₁ ∩ N`,
`m ∈ φ⁻¹(K₁)` and `l ∈ K₁ ∩ N'`, as in an Iwahori factorization of `K₁`. Let `ψ : H → G` be a
homomorphism whose image contains `K` and under which the preimage of `K` is the subgroup `B` of a
Tits system in `H`, such that for every simple reflection `s` the number of left cosets of `K` in
`K ψ(g) K` is a unit of `A`, for some `g` in the cell `B s B`. Suppose that some element `a` that is
strictly positive for `K₁` has image `φ a` in `ψ(H)`, and that conjugation by `a⁻¹` maps `φ⁻¹(K₁)`
and `φ⁻¹(K)` into themselves. Then `pr` maps `V^K` isomorphically onto the vectors of `W` fixed by
`φ⁻¹(K)`. -/
theorem invariantsComap_bijective_of_titsSystem [IsSmooth ρ] [CompactSpace K] [CompactSpace K₁]
    (pr : IntertwiningMap (ρ.comp φ) J) (hsurj : Function.Surjective pr)
    (hker : LinearMap.ker pr.toLinearMap = Coinvariants.ker (ρ.comp N.subtype))
    (hK₁ : TauCeti.HasUnitProOrder A K₁) (hK₁K : K₁ ≤ K)
    (hKM : ∀ k ∈ K, ∃ c ∈ K₁, ∃ m ∈ K.comap φ, k = c * φ m)
    (hnorm : ∀ m ∈ K.comap φ, φ m ∈ Subgroup.normalizer (K₁ : Set G))
    (hdec : ∀ c ∈ K₁, ∃ n ∈ K₁ ⊓ N, ∃ m ∈ K₁.comap φ, ∃ l ∈ K₁ ⊓ N', c = n * φ m * l)
    (ha : K₁.IsStrictlyPositive N N' φ a)
    (haK₁ : ∀ m ∈ K₁.comap φ, a⁻¹ * m * a ∈ K₁.comap φ)
    (haK : ∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ) (T : TauCeti.TitsSystem H) {ψ : H →* G}
    (hψ : K ≤ ψ.range) (hB : K.comap ψ = T.subgroupB)
    (hq : ∀ s ∈ T.simple, ∃ g ∈ T.bruhatCell s,
      IsUnit ((ConjAct.toConjAct (ψ g) • K).relIndex K : A)) (haψ : φ a ∈ ψ.range) :
    Function.Bijective (pr.invariantsComap K) := by
  obtain ⟨h, hh⟩ := haψ
  exact pr.invariantsComap_bijective_of_isUnit_of_le hsurj hker hK₁ hK₁K hKM hnorm hdec ha haK₁ haK
    (hh ▸ T.isUnit_invariantsDoubleCosetOperator_of_comap_eq ρ hψ hB hq h)

end Representation.IntertwiningMap
