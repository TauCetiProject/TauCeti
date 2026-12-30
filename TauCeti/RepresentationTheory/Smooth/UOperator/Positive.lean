/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Subgroup.IwahoriFactorization
public import TauCeti.RepresentationTheory.Smooth.UOperator.Basic
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic

/-!
# The operators of positive elements

Let `ρ` be a smooth representation of `G` on `V`, let `φ : M → G` be a homomorphism, and let `K` be
a compact subgroup of `G`, of pro-order invertible in the coefficients, with an Iwahori
factorization `K = (K ∩ N) φ(K_M) (K ∩ N')`, where `K_M = φ⁻¹(K)`
(`Subgroup.HasIwahoriFactorization`). Then the operators `U_a = e_K ∘ ρ(φ a)` on `V^K` are
multiplicative on the positive elements `a` of `M` that normalize `K_M`. If `K` is also open, the
double coset operators `[K φ(a) K]` of commuting such elements commute, and they are multiplicative
if moreover `φ a` normalizes `N`.

## Main results

* `Representation.invariantsUOperator_mul_of_mem_positiveSubmonoid`,
  `Representation.invariantsUOperator_pow_of_mem_positiveSubmonoid`: products and powers of the
  operators `U_a`.
* `Representation.invariantsDoubleCosetOperator_mul_of_mem_positiveSubmonoid`: products of double
  coset operators.
* `Representation.commute_invariantsDoubleCosetOperator_of_mem_positiveSubmonoid`: double coset
  operators of commuting positive elements commute.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §4.1.
* J. Bernstein, *Second adjointness for representations of reductive `p`-adic groups* (1987),
  §5.1–5.3.
-/

public section

namespace Representation

variable {A G M V : Type*} [CommRing A] [Group G] [Group M] [AddCommGroup V] [Module A V]
  [TopologicalSpace G] [SeparatelyContinuousMul G] {φ : M →* G} {N N' K : Subgroup G} {a b : M}

variable (ρ : Representation A G V) [IsSmooth ρ] [CompactSpace K]
  (hK : TauCeti.HasUnitProOrder A K) (hf : K.HasIwahoriFactorization N N' φ)
  (ha : a ∈ K.positiveSubmonoid N N' φ) (hb : b ∈ K.positiveSubmonoid N N' φ)

include hf ha hb in
/-- If `K` has an Iwahori factorization, then `U_a U_b = U_{ab}` on `V^K` for positive elements `a`
and `b`, where `b` normalizes `φ⁻¹(K)`. -/
theorem invariantsUOperator_mul_of_mem_positiveSubmonoid
    (hbK : b ∈ Subgroup.normalizer (K.comap φ : Set M)) :
    ρ.invariantsUOperator K hK (φ a) * ρ.invariantsUOperator K hK (φ b) =
      ρ.invariantsUOperator K hK (φ (a * b)) := by
  ext v
  rw [mul_apply_eq_comp, coe_invariantsUOperator_apply, coe_invariantsUOperator_apply,
    coe_invariantsUOperator_apply, map_mul]
  exact ρ.uOperator_uOperator_apply K hK
    (fun c hc ↦ hf.exists_eq_mul_of_mem_positiveSubmonoid ha hb hbK hc) v.property

include hf ha in
/-- If `K` has an Iwahori factorization, then `U_a ^ n = U_{a ^ n}` on `V^K` for a positive element
`a` normalizing `φ⁻¹(K)`. -/
theorem invariantsUOperator_pow_of_mem_positiveSubmonoid
    (haK : a ∈ Subgroup.normalizer (K.comap φ : Set M)) (n : ℕ) :
    ρ.invariantsUOperator K hK (φ a) ^ n = ρ.invariantsUOperator K hK (φ (a ^ n)) := by
  rw [map_pow]
  refine ρ.invariantsUOperator_pow K hK (fun c hc ↦ ?_) n
  obtain ⟨x, hx, y, hcy, hy⟩ := hf.exists_eq_mul_forall_inv_pow_mul_mul_mem ha haK hc
  exact ⟨x, y, hcy, ((Subgroup.mem_positiveSubmonoid_iff.1 ha).1 x hx).1, hy⟩

include hK hf ha hb in
/-- If the compact open subgroup `K` has an Iwahori factorization, then
`[K a K] [K b K] = [K ab K]` on `V^K` for positive elements `a` and `b` that normalize `N` and
`φ⁻¹(K)`. -/
theorem invariantsDoubleCosetOperator_mul_of_mem_positiveSubmonoid (hKo : IsOpen (K : Set G))
    (haK : a ∈ Subgroup.normalizer (K.comap φ : Set M))
    (haN : φ a ∈ Subgroup.normalizer (N : Set G))
    (hbK : b ∈ Subgroup.normalizer (K.comap φ : Set M))
    (hbN : φ b ∈ Subgroup.normalizer (N : Set G)) :
    ρ.invariantsDoubleCosetOperator K (φ a) * ρ.invariantsDoubleCosetOperator K (φ b) =
      ρ.invariantsDoubleCosetOperator K (φ (a * b)) := by
  have h (g : G) := ρ.invariantsDoubleCosetOperator_eq_relIndex_smul_invariantsUOperator K hK
    (K.isOpen_conjAct_smul_subgroupOf hKo g)
  rw [h, h, h, smul_mul_smul_comm, ρ.invariantsUOperator_mul_of_mem_positiveSubmonoid hK hf ha hb
    hbK, hf.relIndex_conjAct_mul_smul ha haK haN hb hbK hbN, Nat.cast_mul]

include hK hf ha hb in
/-- If the compact open subgroup `K` has an Iwahori factorization, then the operators `[K a K]` and
`[K b K]` on `V^K` commute for commuting positive elements `a` and `b` that normalize `φ⁻¹(K)`. -/
theorem commute_invariantsDoubleCosetOperator_of_mem_positiveSubmonoid (hKo : IsOpen (K : Set G))
    (haK : a ∈ Subgroup.normalizer (K.comap φ : Set M))
    (hbK : b ∈ Subgroup.normalizer (K.comap φ : Set M)) (hab : Commute a b) :
    Commute (ρ.invariantsDoubleCosetOperator K (φ a))
      (ρ.invariantsDoubleCosetOperator K (φ b)) := by
  have h (g : G) := ρ.invariantsDoubleCosetOperator_eq_relIndex_smul_invariantsUOperator K hK
    (K.isOpen_conjAct_smul_subgroupOf hKo g)
  rw [h, h]
  refine (Commute.smul_right ?_ _).smul_left _
  rw [commute_iff_eq, ρ.invariantsUOperator_mul_of_mem_positiveSubmonoid hK hf ha hb hbK,
    ρ.invariantsUOperator_mul_of_mem_positiveSubmonoid hK hf hb ha haK, hab.eq]

end Representation
