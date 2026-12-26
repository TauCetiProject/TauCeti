/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Ideal.Extended
import TauCeti.RingTheory.Ideal.Operations

/-!
# Linear retractions and square-zero ideals

Let `E` be an algebra over a commutative ring `C`, let `r : E → C` be a `C`-linear map with
`r 1 = 1`, and let `J` be an ideal of `C` with `J ^ 2 = 0`. Then `r` is multiplicative on the
elements of `E` that are congruent to an element of `C` modulo `J E`. So `r` turns an algebra
homomorphism into `E`, whose reduction modulo `J` has values in `C`, into an algebra homomorphism
into `C`.

## Main results

* `LinearMap.apply_sub_mem_of_sub_algebraMap_mem`: if `x` is congruent to `c` modulo `J E`, then
  `r x` is congruent to `c` modulo `J`.
* `LinearMap.map_mul_of_sub_algebraMap_mem`: `r` is multiplicative on elements that are constant
  modulo `J`.
* `LinearMap.exists_algHom_apply_eq`: composition with `r` sends an algebra homomorphism that is
  constant modulo `J` to an algebra homomorphism.
-/

public section

namespace LinearMap

variable {C E : Type*} [CommRing C] [Ring E] [Algebra C E] (r : E →ₗ[C] C) {J : Ideal C}

/-- Let `r : E → C` be `C`-linear with `r 1 = 1`. If `x` is congruent to an element `c` of `C`
modulo `J E`, then `r x` is congruent to `c` modulo `J`. -/
theorem apply_sub_mem_of_sub_algebraMap_mem (hr : r 1 = 1) {x : E} {c : C}
    (hx : x - algebraMap C E c ∈ J.map (algebraMap C E)) : r x - c ∈ J := by
  simpa only [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, hr, smul_eq_mul, mul_one]
    using r.apply_mem_of_mem_smul_top ((Ideal.mem_map_algebraMap_iff J).mp hx)

/-- Let `r : E → C` be `C`-linear with `r 1 = 1`. If `x` is congruent to an element of `C`
modulo `J E`, then it is congruent to `r x`. -/
theorem sub_algebraMap_apply_mem (hr : r 1 = 1) {x : E} {c : C}
    (hx : x - algebraMap C E c ∈ J.map (algebraMap C E)) :
    x - algebraMap C E (r x) ∈ J.map (algebraMap C E) := by
  have h := Ideal.mem_map_of_mem (algebraMap C E) (r.apply_sub_mem_of_sub_algebraMap_mem hr hx)
  rw [map_sub] at h
  simpa only [sub_sub_sub_cancel_right] using sub_mem hx h

/-- Let `E` be a `C`-algebra with a `C`-linear map `r : E → C` such that `r 1 = 1`, and let `J` be
an ideal of `C` with `J ^ 2 = 0`. Then `r` is multiplicative on elements that are congruent to
elements of `C` modulo `J E`. -/
theorem map_mul_of_sub_algebraMap_mem (hr : r 1 = 1) (hJ : J ^ 2 = ⊥) {x y : E} {c d : C}
    (hx : x - algebraMap C E c ∈ J.map (algebraMap C E))
    (hy : y - algebraMap C E d ∈ J.map (algebraMap C E)) : r (x * y) = r x * r y := by
  have hzero : (x - algebraMap C E (r x)) * (y - algebraMap C E (r y)) = 0 := by
    have h := Ideal.mul_mem_mul (r.sub_algebraMap_apply_mem hr hx)
      (r.sub_algebraMap_apply_mem hr hy)
    rwa [← Ideal.map_algebraMap_mul, ← pow_two, hJ, Ideal.map_bot, Ideal.mem_bot] at h
  have hxy : x * y = r x • y + r y • x - (r x * r y) • 1 := by
    rw [sub_mul, mul_sub, mul_sub, ← Algebra.commutes (r y) x, ← map_mul] at hzero
    simp only [Algebra.smul_def, mul_one]
    rw [← sub_eq_zero, ← hzero]
    abel
  rw [hxy, map_sub, map_add, map_smul, map_smul, map_smul, hr]
  simp only [smul_eq_mul]
  ring

/-- Let `r : E → C` be `C`-linear with `r 1 = 1` and let `J` be an ideal of `C` with `J ^ 2 = 0`.
If an algebra homomorphism `p : H → E` takes values in `C` modulo `J E`, then `r ∘ p` is an algebra
homomorphism. -/
theorem exists_algHom_apply_eq {R H : Type*} [CommSemiring R] [Algebra R C] [Algebra R E]
    [IsScalarTower R C E] [Semiring H] [Algebra R H] (hr : r 1 = 1) (hJ : J ^ 2 = ⊥)
    (p : H →ₐ[R] E) (hp : ∀ h, ∃ c, p h - algebraMap C E c ∈ J.map (algebraMap C E)) :
    ∃ q : H →ₐ[R] C, ∀ h, q h = r (p h) := by
  refine ⟨AlgHom.ofLinearMap (r.restrictScalars R ∘ₗ p.toLinearMap) ?_ fun x y ↦ ?_, fun h ↦ ?_⟩
  · simp [hr]
  · obtain ⟨c, hc⟩ := hp x
    obtain ⟨d, hd⟩ := hp y
    simpa using r.map_mul_of_sub_algebraMap_mem hr hJ hc hd
  · simp

end LinearMap
