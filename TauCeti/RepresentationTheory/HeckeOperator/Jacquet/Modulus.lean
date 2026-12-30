/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeOperator.Jacquet.Basic
public import TauCeti.Topology.Algebra.Group.IwahoriFactorization

/-!
# Double coset operators, the Jacquet module and the modulus character

Let `ρ` be a representation of a topological group `G` on an `A`-module `V`, let `φ : M → G` be a
homomorphism, and let `pr : V → W` be an `M`-equivariant map that kills the vectors `n v - v` for
`n` in a subgroup `N` of `G`, for instance the projection onto the Jacquet module `V_N`. Let `K` be
a subgroup of `G` with an Iwahori factorization `K = (K ∩ N) φ(K_M) (K ∩ N')`, where `K_M = φ⁻¹(K)`,
and let `b` be a positive element of `M` with `b⁻¹ K_M b ⊆ K_M`. By
`Representation.IntertwiningMap.map_invariantsDoubleCosetOperator_of_mem_positiveSubmonoid`,
`pr ([K φ(b) K] v) = [K : K ∩ b K b⁻¹] • b (pr v)` for `v ∈ V^K`. If `N` is nonarchimedean, `K ∩ N`
is compact and open in `N` and `φ b` normalizes `N`, then the index is `δ(b)⁻¹` for the modulus `δ`
of conjugation on `N`. The representation need not be smooth.

## Main results

* `Representation.IntertwiningMap.modulusChar_smul_map_invariantsDoubleCosetOperator`: the formula
  for `pr ([K φ(b) K] v)` in terms of the modulus character, if `K ⊆ (K ∩ N) (φ(b) K φ(b)⁻¹)`, and
  `φ b` normalizes `N` and conjugates `K ∩ N` into itself.
* `modulusChar_smul_map_invariantsDoubleCosetOperator_of_mem_positiveSubmonoid`, in the same
  namespace: the case of an Iwahori factorization and a positive element `b` with
  `b⁻¹ K_M b ⊆ K_M`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), Lemma 1.5.1 and §4.1.
-/

public section

open scoped Pointwise

namespace Representation.IntertwiningMap

variable {A G M V W : Type*} [CommRing A] [Group G] [Group M] [AddCommGroup V] [Module A V]
  [AddCommGroup W] [Module A W] {ρ : Representation A G V} {φ : M →* G} {J : Representation A M W}
  {N N' K : Subgroup G} {b : M} (pr : IntertwiningMap (ρ.comp φ) J)
  [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- **The projection intertwines `[K b K]` with `δ(b)⁻¹ b`.** Let `pr` kill the vectors `n v - v`
with `n ∈ N`, let `K ⊆ (K ∩ N) (φ(b) K φ(b)⁻¹)`, and let `φ(b)` conjugate `K ∩ N` into itself. Let
`N` be nonarchimedean and `K ∩ N` compact and open in `N`. Let `P` be a subgroup that normalizes `N`
and contains `φ b`, on which the modulus of conjugation on `N` takes values in the powers of `q`,
let `u` be a unit of `A` equal to `q`, and let `δ` be the modulus character of `P` with coefficients
in `A`. Then `δ(b) • pr ([K b K] v) = b (pr v)` for `v ∈ V^K`. -/
theorem modulusChar_smul_map_invariantsDoubleCosetOperator [NonarchimedeanGroup N]
    [WeaklyLocallyCompactSpace N]
    (hN : Coinvariants.ker (ρ.comp N.subtype) ≤ LinearMap.ker pr.toLinearMap)
    (hKo : IsOpen ((K ⊓ N).subgroupOf N : Set N)) (hKc : IsCompact ((K ⊓ N : Subgroup G) : Set G))
    (hK : (K : Set G) ⊆ (K ⊓ N : Subgroup G) * (ConjAct.toConjAct (φ b) • K : Subgroup G))
    (hbN : ConjAct.toConjAct (φ b) • (K ⊓ N) ≤ K ⊓ N) {P : Subgroup G}
    (hP : P ≤ Subgroup.normalizer (N : Set G)) {q : ℕ} (hq : 1 < q)
    (hPq : ∀ p : P, ∃ k : ℤ, N.conjModulus (Subgroup.inclusion hP p) = (q : ℚ≥0) ^ k)
    {u : Aˣ} (hu : (u : A) = q) (hbP : φ b ∈ P) (v : invariants (ρ.comp K.subtype)) :
    N.modulusChar hP hq hPq u ⟨φ b, hbP⟩ • pr (ρ.invariantsDoubleCosetOperator K (φ b) v) =
      J b (pr v) := by
  rw [pr.map_invariantsDoubleCosetOperator hN
      (hK.trans (Set.mul_subset_mul_right fun _ hn ↦ hn.2)), Units.smul_def, smul_smul,
    Subgroup.modulusChar_mul_relIndex_of_subset_mul hKo hKc hK hbN hP hq hPq hu hbP, one_smul]

/-- The case of
`Representation.IntertwiningMap.modulusChar_smul_map_invariantsDoubleCosetOperator` in which `K` has
an Iwahori factorization and `b` is positive with `b⁻¹ φ⁻¹(K) b ⊆ φ⁻¹(K)`. -/
theorem modulusChar_smul_map_invariantsDoubleCosetOperator_of_mem_positiveSubmonoid
    [NonarchimedeanGroup N] [WeaklyLocallyCompactSpace N]
    (hN : Coinvariants.ker (ρ.comp N.subtype) ≤ LinearMap.ker pr.toLinearMap)
    (hKo : IsOpen ((K ⊓ N).subgroupOf N : Set N)) (hKc : IsCompact ((K ⊓ N : Subgroup G) : Set G))
    (hf : K.HasIwahoriFactorization N N' φ) (hb : b ∈ K.positiveSubmonoid N N' φ)
    (hbK : ∀ m ∈ K.comap φ, b⁻¹ * m * b ∈ K.comap φ) {P : Subgroup G}
    (hP : P ≤ Subgroup.normalizer (N : Set G)) {q : ℕ} (hq : 1 < q)
    (hPq : ∀ p : P, ∃ k : ℤ, N.conjModulus (Subgroup.inclusion hP p) = (q : ℚ≥0) ^ k)
    {u : Aˣ} (hu : (u : A) = q) (hbP : φ b ∈ P) (v : invariants (ρ.comp K.subtype)) :
    N.modulusChar hP hq hPq u ⟨φ b, hbP⟩ • pr (ρ.invariantsDoubleCosetOperator K (φ b) v) =
      J b (pr v) :=
  pr.modulusChar_smul_map_invariantsDoubleCosetOperator hN hKo hKc
    (hf.subset_mul_conjAct_smul hb hbK)
    (Subgroup.conjAct_smul_inf_le_of_mem_positiveSubmonoid hb) hP hq hPq hu hbP v

end Representation.IntertwiningMap
