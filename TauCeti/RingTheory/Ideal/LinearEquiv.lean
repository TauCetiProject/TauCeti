/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.LinearCombination

/-!
# Linear equivalences from elements generating the unit ideal

## The split sum map of two comaximal ideals

For ideals `I` and `J` of a commutative ring with `i + j = 1`, `i ∈ I`, `j ∈ J`, the sum map
`I × J → R`, `(x, y) ↦ x + y` is onto with kernel the antidiagonal copy of `I ⊓ J`, and
`r ↦ (i r, j r)` splits it. This gives an isomorphism `I × J ≃ R × (I ⊓ J)`, a submodule
counterpart of the Chinese remainder isomorphism `Ideal.quotientInfEquivQuotientProd`.

## Modules related through a third one

Let `L` and `L'` be modules, each with maps to and from a module `N` whose composites, in both
orders, are multiplications by the same scalars `s φ x`. If these scalars generate the unit ideal,
then `L` and `L'` are isomorphic. No single map need be invertible: this is how two line bundles
built by the same recipe are compared without choosing a trivializing cover.

## Main definitions

* `Ideal.prodEquivProdInf`: for ideals `I`, `J` and `i ∈ I`, `j ∈ J` with `i + j = 1`, the
  isomorphism `I × J ≃ R × (I ⊓ J)`, `(x, y) ↦ (x + y, j x - i y)`.

## Main results

* `Module.nonempty_linearEquiv_of_span_eq_top`: two modules related to a third one by maps whose
  composites are scalars generating the unit ideal are isomorphic.
-/

public section

namespace Ideal

variable {R : Type*} [CommRing R] {I J : Ideal R} {i j : R}

/-- For ideals `I` and `J` with `i ∈ I`, `j ∈ J` and `i + j = 1`, the sum map `I × J → R` splits
with kernel `I ⊓ J`: the map `(x, y) ↦ (x + y, j x - i y)` is an isomorphism
`I × J ≃ R × (I ⊓ J)`, with inverse `(r, z) ↦ (i r + z, j r - z)`. -/
def prodEquivProdInf (hi : i ∈ I) (hj : j ∈ J) (hij : i + j = 1) :
    (I × J) ≃ₗ[R] R × ↥(I ⊓ J) where
  toFun x := (x.1 + x.2, ⟨j * x.1 - i * x.2,
    sub_mem ⟨I.mul_mem_left j x.1.property, J.mul_mem_right _ hj⟩
      ⟨I.mul_mem_right _ hi, J.mul_mem_left i x.2.property⟩⟩)
  invFun y := (⟨i * y.1 + y.2, add_mem (I.mul_mem_right _ hi) (mem_inf.1 y.2.property).1⟩,
    ⟨j * y.1 - y.2, sub_mem (J.mul_mem_right _ hj) (mem_inf.1 y.2.property).2⟩)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' r x := by ext <;> simp <;> ring
  left_inv x := by
    ext
    · simp; linear_combination (x.1 : R) * hij
    · simp; linear_combination (x.2 : R) * hij
  right_inv y := by
    ext
    · simp; linear_combination y.1 * hij
    · simp; linear_combination (y.2 : R) * hij

@[simp]
theorem prodEquivProdInf_apply_fst (hi : i ∈ I) (hj : j ∈ J) (hij : i + j = 1) (x : I × J) :
    (prodEquivProdInf hi hj hij x).1 = x.1 + x.2 :=
  (rfl)

@[simp]
theorem coe_prodEquivProdInf_apply_snd (hi : i ∈ I) (hj : j ∈ J) (hij : i + j = 1) (x : I × J) :
    ((prodEquivProdInf hi hj hij x).2 : R) = j * x.1 - i * x.2 :=
  (rfl)

@[simp]
theorem coe_prodEquivProdInf_symm_apply_fst (hi : i ∈ I) (hj : j ∈ J) (hij : i + j = 1)
    (y : R × ↥(I ⊓ J)) : (((prodEquivProdInf hi hj hij).symm y).1 : R) = i * y.1 + y.2 :=
  (rfl)

@[simp]
theorem coe_prodEquivProdInf_symm_apply_snd (hi : i ∈ I) (hj : j ∈ J) (hij : i + j = 1)
    (y : R × ↥(I ⊓ J)) : (((prodEquivProdInf hi hj hij).symm y).2 : R) = j * y.1 - y.2 :=
  (rfl)

end Ideal

namespace Module

variable {R N L L' X Φ : Type*} [CommSemiring R] [AddCommMonoid N] [Module R N]
  [AddCommMonoid L] [Module R L] [AddCommMonoid L'] [Module R L'] {s : Φ → X → R}

/-- With `∑ c (φ, x) * s φ x = 1`, the maps `∑ c (φ, x) • u' x ∘ v φ : L → L'` and
`∑ c (φ, x) • u x ∘ v' φ : L' → L` compose to the identity of `L`. -/
private theorem sum_comp_sum_eq_id {c : Φ × X →₀ R} (hc : ∑ p ∈ c.support, c p * s p.1 p.2 = 1)
    {u : X → N →ₗ[R] L} {v : Φ → L →ₗ[R] N} {u' : X → N →ₗ[R] L'} {v' : Φ → L' →ₗ[R] N}
    (hvu : ∀ φ x, v φ ∘ₗ u x = s φ x • LinearMap.id)
    (huv : ∀ φ x, u x ∘ₗ v φ = s φ x • LinearMap.id)
    (hvu' : ∀ φ x, v' φ ∘ₗ u' x = s φ x • LinearMap.id) :
    (∑ p ∈ c.support, c p • u p.2 ∘ₗ v' p.1) ∘ₗ (∑ p ∈ c.support, c p • u' p.2 ∘ₗ v p.1) =
      LinearMap.id := by
  have hterm (p q : Φ × X) (y : L) :
      u p.2 (v' p.1 (u' q.2 (v q.1 y))) = (s p.1 p.2 * s q.1 q.2) • y := by
    have h₁ := LinearMap.congr_fun (hvu' p.1 q.2) (v q.1 y)
    have h₂ := LinearMap.congr_fun (hvu p.1 q.2) (v q.1 y)
    have h₃ := LinearMap.congr_fun (huv q.1 q.2) y
    have h₄ := LinearMap.congr_fun (huv p.1 p.2) (s q.1 q.2 • y)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at h₁ h₂ h₃ h₄
    rw [h₁, ← h₂, h₃, h₄, smul_smul]
  ext y
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    hterm, smul_smul, ← Finset.sum_smul, LinearMap.id_apply]
  convert one_smul R y
  have hq (q : Φ × X) : ∑ p ∈ c.support, c p * (s p.1 p.2 * s q.1 q.2) = s q.1 q.2 := by
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, hc, one_mul]
  simp_rw [hq, hc]

/-- **Isomorphisms from scalars generating the unit ideal.** Let `u x : N → L`, `v φ : L → N` and
`u' x : N → L'`, `v' φ : L' → N` be families of linear maps such that the composites
`v φ ∘ u x`, `u x ∘ v φ`, `v' φ ∘ u' x` and `u' x ∘ v' φ` are all multiplication by `s φ x`. If the
scalars `s φ x` generate the unit ideal, then `L` and `L'` are isomorphic. -/
theorem nonempty_linearEquiv_of_span_eq_top
    (hs : Ideal.span (Set.range fun p : Φ × X ↦ s p.1 p.2) = ⊤)
    {u : X → N →ₗ[R] L} {v : Φ → L →ₗ[R] N} {u' : X → N →ₗ[R] L'} {v' : Φ → L' →ₗ[R] N}
    (hvu : ∀ φ x, v φ ∘ₗ u x = s φ x • LinearMap.id)
    (huv : ∀ φ x, u x ∘ₗ v φ = s φ x • LinearMap.id)
    (hvu' : ∀ φ x, v' φ ∘ₗ u' x = s φ x • LinearMap.id)
    (huv' : ∀ φ x, u' x ∘ₗ v' φ = s φ x • LinearMap.id) : Nonempty (L ≃ₗ[R] L') := by
  obtain ⟨c, hc⟩ := (Finsupp.mem_ideal_span_range_iff_exists_finsupp).1
    (hs ▸ Submodule.mem_top : (1 : R) ∈ Ideal.span (Set.range fun p : Φ × X ↦ s p.1 p.2))
  exact ⟨.ofLinearMap _ _ (sum_comp_sum_eq_id hc hvu' huv' hvu)
    (sum_comp_sum_eq_id hc hvu huv hvu')⟩

end Module
