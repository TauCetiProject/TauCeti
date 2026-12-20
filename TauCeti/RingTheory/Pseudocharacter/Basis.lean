/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Multilinear.Basis
public import TauCeti.RingTheory.Pseudocharacter.Basic
import Mathlib.LinearAlgebra.Basis.Bilinear

/-!
# The identities of a pseudocharacter on a basis

Let `R` be an algebra over a commutative ring `A`, and let `T : R → A` be a linear map with
`T(xy) = T(yx)`. The alternating sum of the cycle terms of `T` is multilinear in its entries. So the
identities of a pseudocharacter hold on `R` when they hold on a basis of `R`.

## Main declarations

* `TauCeti.cycleSumMultilinear`: the alternating sum of the cycle terms, as a multilinear map.
* `TauCeti.isPseudocharacter_iff_basis`: the pseudocharacter identities can be checked on a basis.

## References

* [G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, §1.10](https://arxiv.org/abs/0809.0415)
-/

public section

noncomputable section

open Function

namespace TauCeti

variable {A R : Type*} [CommRing A] [Semiring R] [Algebra A R]

/-- The alternating sum of the cycle terms of a central linear map is linear in each entry. -/
private theorem isLinearMap_cycleSum_update {T : R →ₗ[A] A} (hT : ∀ a b, T (a * b) = T (b * a)) :
    ∀ {n : ℕ} (x : Fin n → R) (i : Fin n), IsLinearMap A fun a ↦ cycleSum T (update x i a)
  | 0, _, i => i.elim0
  | n + 1, x, i => by
    have IH (p : Fin n → R) (k : Fin n) := isLinearMap_cycleSum_update hT p k
    rw [← Fin.snoc_init_self x]
    generalize Fin.init x = p, x (Fin.last n) = y
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · -- The last entry: each term of the recursion is linear in it.
      let L : R →ₗ[A] A := (LinearMap.mulRight A (cycleSum T p)).comp T -
        ∑ k, ((IH p k).mk' _).comp (LinearMap.mulRight A (p k))
      convert L.isLinear using 2 with a
      rw [Fin.update_snoc_last, cycleSum_snoc hT]
      simp [L, LinearMap.sum_apply]
    · -- Another entry: it occurs in one place in each term of the recursion.
      let L : R →ₗ[A] A := T y • (IH p i).mk' _ -
        ∑ k, if k = i then ((IH p i).mk' _).comp (LinearMap.mulLeft A y)
          else (IH (update p k (y * p k)) i).mk' _
      convert L.isLinear using 2 with a
      rw [← Fin.snoc_update, cycleSum_snoc hT]
      simp only [L, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
        IsLinearMap.mk'_apply, smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · subst hk
        simp
      · rw [update_of_ne hk, update_comm (Ne.symm hk), IsLinearMap.mk'_apply]

/-- The alternating sum `∑_σ sgn(σ) T^σ(x)` of the cycle terms of a central linear map, as a
multilinear map. -/
def cycleSumMultilinear (T : R →ₗ[A] A) (hT : ∀ a b, T (a * b) = T (b * a)) (n : ℕ) :
    MultilinearMap (RingHom.id A) (fun _ : Fin n ↦ R) A where
  toFun := cycleSum T
  map_update_add' x i a b := by
    convert (isLinearMap_cycleSum_update hT x i).map_add a b
  map_update_smul' x i c a := by
    convert (isLinearMap_cycleSum_update hT x i).map_smul c a

@[simp]
theorem cycleSumMultilinear_apply (T : R →ₗ[A] A) (hT : ∀ a b, T (a * b) = T (b * a)) {n : ℕ}
    (x : Fin n → R) : cycleSumMultilinear T hT n x = cycleSum T x :=
  (rfl)

/-- **The identities of a pseudocharacter can be checked on a basis.** -/
theorem isPseudocharacter_iff_basis {ι : Type*} (b : Module.Basis ι A R) (T : R →ₗ[A] A) (d : ℕ) :
    IsPseudocharacter T d ↔ (∀ i j, T (b i * b j) = T (b j * b i)) ∧ T 1 = d ∧
      ∀ v : Fin (d + 1) → ι, cycleSum T (b ∘ v) = 0 := by
  refine ⟨fun h ↦ ⟨fun _ _ ↦ h.map_mul_comm _ _, h.map_one, fun _ ↦ h.cycleSum_eq_zero _⟩,
    fun ⟨hmul, hone, hsum⟩ ↦ ?_⟩
  have hT (x y : R) : T (x * y) = T (y * x) := by
    let B := (LinearMap.mul A R).compr₂ T
    have hB : B = B.flip := LinearMap.ext_basis b b fun i j ↦ by simpa [B] using hmul i j
    simpa [B] using LinearMap.congr_fun₂ hB x y
  refine ⟨hT, hone, fun x ↦ ?_⟩
  have h0 : cycleSumMultilinear T hT (d + 1) = 0 :=
    Module.Basis.ext_multilinear (fun _ ↦ b) fun v ↦ by simpa [comp_def] using hsum v
  simpa using DFunLike.congr_fun h0 x

end TauCeti
