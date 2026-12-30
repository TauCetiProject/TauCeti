/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Subgroup.IwahoriFactorization
public import TauCeti.RepresentationTheory.HeckeOperator.Basic

/-!
# Double coset operators of positive elements

Let `ρ` be a representation of `G` on `V`, let `φ : M → G` be a homomorphism, and let `K` be a
subgroup of `G` with an Iwahori factorization `K = (K ∩ N) φ(K_M) (K ∩ N')`, where `K_M = φ⁻¹(K)`
(`Subgroup.HasIwahoriFactorization`). Consider the positive elements `a` of `M` with
`a⁻¹ K_M a ⊆ K_M`. The double coset operators `[K φ(a) K]` on `V^K` of commuting such elements
commute, and they are multiplicative on those `a` for which `φ a` normalizes `N`. There is no
condition on the coefficients, and no index has to be finite.

## Main results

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
  {φ : M →* G} {N N' K : Subgroup G} {a b : M} (ρ : Representation A G V)

/-- If `K` has an Iwahori factorization, then `[K a K] [K b K] = [K ab K]` on `V^K` for positive
elements `a` and `b` that normalize `N` and whose inverses conjugate `φ⁻¹(K)` into itself. -/
theorem invariantsDoubleCosetOperator_mul_of_mem_positiveSubmonoid
    (hf : K.HasIwahoriFactorization N N' φ) (ha : a ∈ K.positiveSubmonoid N N' φ)
    (haK : ∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ)
    (haN : φ a ∈ Subgroup.normalizer (N : Set G)) (hb : b ∈ K.positiveSubmonoid N N' φ)
    (hbK : ∀ m ∈ K.comap φ, b⁻¹ * m * b ∈ K.comap φ)
    (hbN : φ b ∈ Subgroup.normalizer (N : Set G)) :
    ρ.invariantsDoubleCosetOperator K (φ a) * ρ.invariantsDoubleCosetOperator K (φ b) =
      ρ.invariantsDoubleCosetOperator K (φ (a * b)) := by
  have hdeg := hf.relIndex_conjAct_mul_smul ha haK haN hb hbK hbN
  rw [map_mul] at hdeg
  ext v
  simp only [mul_apply_eq_comp, coe_invariantsDoubleCosetOperator_apply, map_mul]
  exact doubleCosetOperator_doubleCosetOperator_apply_of_relIndex_eq_mul
    (fun _ ↦ hf.exists_eq_mul_of_mem_positiveSubmonoid ha hb hbK) hdeg
    (by simpa only [weightSpace_one] using v.property)

/-- If `K` has an Iwahori factorization, then the operators `[K a K]` and `[K b K]` on `V^K` commute
for commuting positive elements `a` and `b` whose inverses conjugate `φ⁻¹(K)` into itself. -/
theorem commute_invariantsDoubleCosetOperator_of_mem_positiveSubmonoid
    (hf : K.HasIwahoriFactorization N N' φ) (ha : a ∈ K.positiveSubmonoid N N' φ)
    (haK : ∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ) (hb : b ∈ K.positiveSubmonoid N N' φ)
    (hbK : ∀ m ∈ K.comap φ, b⁻¹ * m * b ∈ K.comap φ) (hab : Commute a b) :
    Commute (ρ.invariantsDoubleCosetOperator K (φ a))
      (ρ.invariantsDoubleCosetOperator K (φ b)) := by
  refine LinearMap.ext fun v ↦ Subtype.ext ?_
  simp only [mul_apply_eq_comp, coe_invariantsDoubleCosetOperator_apply]
  exact doubleCosetOperator_doubleCosetOperator_apply_comm (hab.map φ)
    (fun _ ↦ hf.exists_eq_mul_of_mem_positiveSubmonoid ha hb hbK)
    (fun _ ↦ hf.exists_eq_mul_of_mem_positiveSubmonoid hb ha haK)
    (by simpa only [weightSpace_one] using v.property)

end Representation
