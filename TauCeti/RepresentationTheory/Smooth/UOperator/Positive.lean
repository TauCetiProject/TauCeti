/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Subgroup.IwahoriFactorization
public import TauCeti.RepresentationTheory.Smooth.UOperator.Basic

/-!
# The operators `U_a` of positive elements

Let `ρ` be a smooth representation of `G` on `V`, let `φ : M → G` be a homomorphism, and let `K` be
a compact subgroup of `G`, of pro-order invertible in the coefficients, with an Iwahori
factorization `K = (K ∩ N) φ(K_M) (K ∩ N')`, where `K_M = φ⁻¹(K)`
(`Subgroup.HasIwahoriFactorization`). Then the operators `U_a = e_K ∘ ρ(φ a)` on `V^K` are
multiplicative on the positive elements `a` of `M` with `a⁻¹ K_M a ⊆ K_M`. Products of the double
coset operators `[K φ(a) K]`, for which `K` need not be compact, are in
`TauCeti.RepresentationTheory.HeckeOperator.Positive`.

## Main results

* `Representation.invariantsUOperator_mul_of_mem_positiveSubmonoid`,
  `Representation.invariantsUOperator_pow_of_mem_positiveSubmonoid`: products and powers of the
  operators `U_a`.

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
/-- Let `ρ` be smooth and `K` compact, of pro-order invertible in `A`. If `K` has an Iwahori
factorization, then `U_a U_b = U_{ab}` on `V^K` for positive elements `a` and `b`, where `b⁻¹`
conjugates `φ⁻¹(K)` into itself. -/
theorem invariantsUOperator_mul_of_mem_positiveSubmonoid
    (hbK : ∀ m ∈ K.comap φ, b⁻¹ * m * b ∈ K.comap φ) :
    ρ.invariantsUOperator K hK (φ a) * ρ.invariantsUOperator K hK (φ b) =
      ρ.invariantsUOperator K hK (φ (a * b)) := by
  ext v
  simp only [mul_apply_eq_comp, coe_invariantsUOperator_apply, map_mul]
  exact ρ.uOperator_uOperator_apply K hK
    (fun c hc ↦ hf.exists_eq_mul_of_mem_positiveSubmonoid ha hb hbK hc) v.property

include hf ha in
/-- Let `ρ` be smooth and `K` compact, of pro-order invertible in `A`. If `K` has an Iwahori
factorization, then `U_a ^ n = U_{a ^ n}` on `V^K` for a positive element `a` such that `a⁻¹`
conjugates `φ⁻¹(K)` into itself. -/
theorem invariantsUOperator_pow_of_mem_positiveSubmonoid
    (haK : ∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ) (n : ℕ) :
    ρ.invariantsUOperator K hK (φ a) ^ n = ρ.invariantsUOperator K hK (φ (a ^ n)) := by
  rw [map_pow]
  refine ρ.invariantsUOperator_pow K hK (fun c hc ↦ ?_) n
  obtain ⟨x, hx, y, hcy, hy⟩ := hf.exists_eq_mul_forall_inv_pow_mul_mul_mem ha haK hc
  exact ⟨x, y, hcy, ((Subgroup.mem_positiveSubmonoid_iff.1 ha).1 x hx).1, hy⟩

end Representation
