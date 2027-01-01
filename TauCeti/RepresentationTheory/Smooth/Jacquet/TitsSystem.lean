/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TitsSystem.Basic
public import TauCeti.RepresentationTheory.Smooth.Jacquet.StableRange
import TauCeti.RepresentationTheory.HeckeOperator.TitsSystem

/-!
# Iwahori-fixed vectors and the Jacquet module

Let `G` be a topological group, let `K` be a compact open subgroup of pro-order invertible in the
commutative ring `A`, and suppose that there is a Tits system in a group `H` and a homomorphism
`ψ : H → G` whose image contains `K` and under which the preimage of `K` is `B`. This is the
situation of an Iwahori subgroup of a reductive `p`-adic group and its affine Tits system. Then the
double coset operators `[K ψ(h) K]` are invertible on `V^K` for every representation `V` of `G` over
`A` (`TauCeti.HasUnitProOrder.isUnit_invariantsDoubleCosetOperator_of_titsSystem`).

Suppose moreover that `V` is smooth, that `K` has an Iwahori factorization with respect to `N`, `φ :
M → G` and `N'`, and that there is a strictly positive element `a` of `M` with `φ a ∈ ψ(H)` and `a⁻¹
φ⁻¹(K) a ⊆ φ⁻¹(K)`. Let `pr : V → W` be a surjective `M`-equivariant map with kernel `V(N)`, so that
`W` is a model of the Jacquet module `V_N`. Then `pr` maps `V^K` isomorphically onto the vectors of
`W` fixed by `φ⁻¹(K)`. This is the theorem of Borel and Casselman. The representation need not be
admissible. The projection carries the operator `[K φ(b) K]`, for a positive element `b` with `b⁻¹
φ⁻¹(K) b ⊆ φ⁻¹(K)`, to the multiple `[K : K ∩ φ(b) K φ(b)⁻¹] • b` of `b`
(`Representation.IntertwiningMap.map_invariantsDoubleCosetOperator_of_mem_positiveSubmonoid`).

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
  {ρ : Representation A G V} {K : Subgroup G} [TopologicalSpace G] [SeparatelyContinuousMul G]

namespace Representation.IntertwiningMap

variable {M W : Type*} [Group M] [AddCommGroup W] [Module A W] {φ : M →* G} {N N' : Subgroup G}
  {a : M} {J : Representation A M W}

/-- **Iwahori-fixed vectors and the Jacquet module** (Borel, Casselman). Let `ρ` be smooth, let
`pr : V → W` be a surjective intertwining map with kernel `V(N)`, and let the compact open subgroup
`K`, of pro-order invertible in `A`, have an Iwahori factorization. Let `ψ : H → G` be a
homomorphism whose image contains `K` and under which the preimage of `K` is the subgroup `B` of a
Tits system in `H`. Suppose that some strictly positive element `a` with `a⁻¹ φ⁻¹(K) a ⊆ φ⁻¹(K)` has
image `φ a` in `ψ(H)`. Then `pr` maps `V^K` isomorphically onto the vectors of `W` fixed by
`φ⁻¹(K)`. -/
theorem invariantsComap_bijective_of_titsSystem [IsSmooth ρ] [CompactSpace K]
    (pr : IntertwiningMap (ρ.comp φ) J) (hsurj : Function.Surjective pr)
    (hker : LinearMap.ker pr.toLinearMap = Coinvariants.ker (ρ.comp N.subtype))
    (hK : TauCeti.HasUnitProOrder A K) (hKo : IsOpen (K : Set G))
    (hf : K.HasIwahoriFactorization N N' φ) (ha : K.IsStrictlyPositive N N' φ a)
    (haK : ∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ) (T : TauCeti.TitsSystem H)
    {ψ : H →* G} (hψ : K ≤ ψ.range) (hB : K.comap ψ = T.subgroupB) (haψ : φ a ∈ ψ.range) :
    Function.Bijective (pr.invariantsComap K) := by
  obtain ⟨h, hh⟩ := haψ
  have hT := hh ▸ hK.isUnit_invariantsDoubleCosetOperator_of_titsSystem (ρ := ρ) hKo T hψ hB h
  have hbij (n : ℕ) := (Module.End.isUnit_iff _).1 (hT.pow n)
  refine ⟨LinearMap.ker_eq_bot.1 ?_, pr.invariantsComap_surjective_of_range_pow_succ_eq hsurj
    hker.ge hK hKo hf ha.mem_positiveSubmonoid ha.exists_inv_pow_mul_mul_mem haK ⟨0, ?_⟩⟩
  · rw [pr.ker_invariantsComap_eq_iSup_ker_invariantsDoubleCosetOperator_pow hker hK hKo hf
      ha.mem_positiveSubmonoid ha.exists_pow_mul_mul_inv_mem haK]
    exact iSup_eq_bot.2 fun n ↦ LinearMap.ker_eq_bot.2 (hbij n).1
  · rw [LinearMap.range_eq_top.2 (hbij _).2, LinearMap.range_eq_top.2 (hbij 0).2]

end Representation.IntertwiningMap
