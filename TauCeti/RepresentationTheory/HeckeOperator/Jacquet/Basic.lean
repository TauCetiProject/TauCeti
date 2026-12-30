/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinvariants
public import TauCeti.GroupTheory.Subgroup.IwahoriFactorization
public import TauCeti.RepresentationTheory.HeckeOperator.Basic
public import TauCeti.RepresentationTheory.Invariants
import TauCeti.GroupTheory.GroupAction.ConjAct

/-!
# Double coset operators and the projection to the Jacquet module

Let `ρ` be a representation of `G` on an `A`-module `V`, let `φ : M → G` be a homomorphism, and let
`pr : V → W` be an `M`-equivariant map that kills the vectors `n v - v` for `n` in a subgroup `N` of
`G`, for instance the projection onto the Jacquet module `V_N`. Let `K` be a subgroup of `G` with an
Iwahori factorization `K = (K ∩ N) φ(K_M) (K ∩ N')`, where `K_M = φ⁻¹(K)`
(`Subgroup.HasIwahoriFactorization`), and let `b` be a positive element of `M` with
`b⁻¹ K_M b ⊆ K_M`. Then
`pr ([K φ(b) K] v) = [K : K ∩ b K b⁻¹] • b (pr v)` for `v ∈ V^K`. This needs no topology and no
condition on the coefficients.

## Main results

* `Representation.IntertwiningMap.apply_mul_map_mul_apply`: the image under `pr` of a translate
  `ρ (n φ(m) g) v`, for `n ∈ N`.
* `Representation.IntertwiningMap.map_invariantsDoubleCosetOperator`: the projection intertwines
  `[K φ(b) K]` with `[K : K ∩ b K b⁻¹] • b` if `K ⊆ N (φ(b) K φ(b)⁻¹)`.
* `Representation.IntertwiningMap.map_invariantsDoubleCosetOperator_of_mem_positiveSubmonoid`: the
  case of an Iwahori factorization and a positive element `b`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §4.1.
* J. Bernstein, *Second adjointness for representations of reductive `p`-adic groups* (1987),
  §5.1–5.3.
-/

public section

open scoped Pointwise

namespace Representation.IntertwiningMap

variable {A G M V W : Type*} [CommRing A] [Group G] [Group M] [AddCommGroup V] [Module A V]
  [AddCommGroup W] [Module A W] {ρ : Representation A G V} {φ : M →* G} {J : Representation A M W}
  {N N' K : Subgroup G} {b : M} (pr : IntertwiningMap (ρ.comp φ) J)

/-- Let `pr` kill the vectors `n v - v` with `n ∈ N`. Then `pr (ρ (n φ(m) g) v) = J m (pr (ρ g v))`
for `n ∈ N`. -/
theorem apply_mul_map_mul_apply
    (hN : Coinvariants.ker (ρ.comp N.subtype) ≤ LinearMap.ker pr.toLinearMap) {n : G} (hn : n ∈ N)
    (m : M) (g : G) (v : V) : pr (ρ (n * φ m * g) v) = J m (pr (ρ g v)) := by
  have hpr : pr (ρ (φ m) (ρ g v)) = J m (pr (ρ g v)) :=
    IntertwiningMap.isIntertwining _ _ pr m _
  rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, ← hpr, ← sub_eq_zero, ← map_sub]
  exact hN (Coinvariants.sub_mem_ker (ρ := ρ.comp N.subtype) ⟨n, hn⟩ _)

/-- **The projection intertwines `[K b K]` with a multiple of `b`.** Let `pr` kill the vectors
`n v - v` with `n ∈ N`, and let `K ⊆ N (φ(b) K φ(b)⁻¹)`. Then
`pr ([K b K] v) = [K : K ∩ b K b⁻¹] • b (pr v)` for `v ∈ V^K`. -/
theorem map_invariantsDoubleCosetOperator
    (hN : Coinvariants.ker (ρ.comp N.subtype) ≤ LinearMap.ker pr.toLinearMap)
    (hK : (K : Set G) ⊆ N * (ConjAct.toConjAct (φ b) • K : Subgroup G))
    (v : invariants (ρ.comp K.subtype)) :
    pr (ρ.invariantsDoubleCosetOperator K (φ b) v) =
      ((ConjAct.toConjAct (φ b) • K).relIndex K : A) • J b (pr v) := by
  have hpr : pr (ρ (φ b) v) = J b (pr v) := IntertwiningMap.isIntertwining _ _ pr b v
  -- `pr` is constant on the `K`-orbit of `ρ(b) v`.
  have hconst (k : G) (hk : k ∈ K) : pr (ρ k (ρ (φ b) v)) = pr (ρ (φ b) v) := by
    obtain ⟨n, hn, x, hx, rfl⟩ := hK hk
    have hfac : n * x * φ b = n * φ b * ((φ b)⁻¹ * x * φ b) := by simp [mul_assoc]
    rw [← mul_apply_eq_comp, ← map_mul, hfac, pr.apply_mul_map_mul_apply hN hn, hpr]
    exact congrArg (J b <| pr ·) (v.property ⟨_, Subgroup.mem_conjAct_smul_iff.1 hx⟩)
  rw [coe_invariantsDoubleCosetOperator_apply, Nat.cast_smul_eq_nsmul, ← hpr]
  exact map_doubleCosetOperator_apply pr.toLinearMap.toAddMonoidHom hconst
    (by simpa only [weightSpace_one] using v.property)

/-- The case of `Representation.IntertwiningMap.map_invariantsDoubleCosetOperator` in which `K` has
an Iwahori factorization and `b` is positive with `b⁻¹ φ⁻¹(K) b ⊆ φ⁻¹(K)`. -/
theorem map_invariantsDoubleCosetOperator_of_mem_positiveSubmonoid
    (hN : Coinvariants.ker (ρ.comp N.subtype) ≤ LinearMap.ker pr.toLinearMap)
    (hf : K.HasIwahoriFactorization N N' φ) (hb : b ∈ K.positiveSubmonoid N N' φ)
    (hbK : ∀ m ∈ K.comap φ, b⁻¹ * m * b ∈ K.comap φ) (v : invariants (ρ.comp K.subtype)) :
    pr (ρ.invariantsDoubleCosetOperator K (φ b) v) =
      ((ConjAct.toConjAct (φ b) • K).relIndex K : A) • J b (pr v) :=
  pr.map_invariantsDoubleCosetOperator hN
    ((hf.subset_mul_conjAct_smul hb hbK).trans (Set.mul_subset_mul_right fun _ hn ↦ hn.2)) v

end Representation.IntertwiningMap
