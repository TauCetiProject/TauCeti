/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Multilinear.Basis
public import TauCeti.RingTheory.Pseudocharacter.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import TauCeti.GroupTheory.Perm.Cycle.Enumeration

/-!
# The identities of a pseudocharacter on a basis

Let `R` be an algebra over a commutative ring `A`, and let `T : R → A` be a linear map. Each entry
occurs in exactly one cycle of a permutation. So the alternating sum of the cycle terms of `T` is
multilinear in its entries, and the identities of a pseudocharacter hold on `R` when they hold on a
basis of `R`.

## Main declarations

* `LinearMap.cycleSumMultilinear`: the alternating sum of the cycle terms, as a multilinear map.
* `Module.Basis.isPseudocharacter_iff_basis`: the pseudocharacter identities can be checked on a
  basis.

## References

* [G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, §1.10](https://arxiv.org/abs/0809.0415)
-/

public section

noncomputable section

open Equiv Function

namespace TauCeti

variable {A R : Type*} [CommRing A] [Semiring R] [Algebra A R]

/-- The value of a linear map on a cycle product is linear in each entry of the cycle. -/
private theorem isLinearMap_map_cycleProduct_update (T : R →ₗ[A] A) {n : ℕ} {σ : Perm (Fin n)}
    (x : Fin n → R) {c i : Fin n} (h : σ.SameCycle c i) :
    IsLinearMap A fun a ↦ T (σ.cycleProduct (update x i a) c) := by
  let e := σ.cycleIterateEquiv c
    (minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts c))
  let g : Fin (minimalPeriod σ c) → Fin n := fun k ↦ (σ ^ (k : ℕ)) c
  have hge (k) : g k = (e k).val := by rw [Perm.cycleIterateEquiv_apply_val, Perm.iterate_eq_pow]
  have hg : Injective g := fun j k hjk ↦
    e.injective (Subtype.ext ((hge j).symm.trans (hjk.trans (hge k))))
  obtain ⟨k, rfl⟩ : ∃ k, g k = i := ⟨e.symm ⟨i, h⟩, by rw [hge, e.apply_symm_apply]⟩
  convert (T.comp ((MultilinearMap.mkPiAlgebraFin A (minimalPeriod σ c) R).toLinearMap
    (x ∘ g) k)).isLinear using 2 with a
  rw [LinearMap.comp_apply, MultilinearMap.toLinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply,
    ← update_comp_eq_of_injective x hg, Perm.cycleProduct_def]
  rfl

/-- The cycle term of a linear map is linear in each entry: the entry occurs in one cycle. -/
private theorem isLinearMap_cycleTerm_update (T : R →ₗ[A] A) {n : ℕ} (σ : Perm (Fin n))
    (x : Fin n → R) (i : Fin n) : IsLinearMap A fun a ↦ cycleTerm T σ (update x i a) := by
  have hc : σ.cycleMin i ∈ Finset.univ.filter σ.IsCycleMin := by simp
  have h (a : R) : cycleTerm T σ (update x i a) =
      T (σ.cycleProduct (update x i a) (σ.cycleMin i)) *
        ∏ j ∈ (Finset.univ.filter σ.IsCycleMin).erase (σ.cycleMin i), T (σ.cycleProduct x j) := by
    rw [cycleTerm_def, ← Finset.mul_prod_erase _ _ hc]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ congrArg T (Perm.cycleProduct_congr fun m ↦
      update_of_ne (fun hm ↦ ?_) _ _)
    obtain ⟨hne, hj⟩ := Finset.mem_erase.1 hj
    have hji : σ.SameCycle j i := ⟨m, by simpa using hm⟩
    exact hne (Perm.cycleMin_eq_of_sameCycle_of_isCycleMin hji.symm (Finset.mem_filter.1 hj).2).symm
  simp only [h]
  exact ((LinearMap.mulRight A _).comp
    ((isLinearMap_map_cycleProduct_update T x (σ.sameCycle_cycleMin i).symm).mk' _)).isLinear

/-- The alternating sum `∑_σ sgn(σ) T^σ(x)` of the cycle terms of a linear map, as a multilinear
map. -/
def _root_.LinearMap.cycleSumMultilinear (T : R →ₗ[A] A) (n : ℕ) :
    MultilinearMap (RingHom.id A) (fun _ : Fin n ↦ R) A :=
  MultilinearMap.mk' (cycleSum T)
    (fun x i a b ↦ by
      simp only [cycleSum_def, (isLinearMap_cycleTerm_update T _ x i).map_add, smul_add,
        Finset.sum_add_distrib])
    (fun x i c a ↦ by
      simp only [cycleSum_def, (isLinearMap_cycleTerm_update T _ x i).map_smul, smul_comm _ c,
        Finset.smul_sum, RingHom.id_apply])

@[simp]
theorem _root_.LinearMap.cycleSumMultilinear_apply (T : R →ₗ[A] A) {n : ℕ} (x : Fin n → R) :
    T.cycleSumMultilinear n x = cycleSum T x :=
  (rfl)

/-- **The identities of a pseudocharacter can be checked on a basis.** -/
theorem _root_.Module.Basis.isPseudocharacter_iff_basis {ι : Type*} (b : Module.Basis ι A R)
    (T : R →ₗ[A] A) (d : ℕ) :
    IsPseudocharacter T d ↔ (∀ i j, T (b i * b j) = T (b j * b i)) ∧ T 1 = d ∧
      ∀ v : Fin (d + 1) → ι, cycleSum T (b ∘ v) = 0 := by
  refine ⟨fun h ↦ ⟨fun _ _ ↦ h.map_mul_comm _ _, h.map_one, fun _ ↦ h.cycleSum_eq_zero _⟩,
    fun ⟨hmul, hone, hsum⟩ ↦ ?_⟩
  have hT (x y : R) : T (x * y) = T (y * x) :=
    ((LinearMap.BilinForm.isSymm_iff_basis (B := (LinearMap.mul A R).compr₂ T) b).2 hmul).eq x y
  refine ⟨hT, hone, fun x ↦ ?_⟩
  have h0 : T.cycleSumMultilinear (d + 1) = 0 :=
    Module.Basis.ext_multilinear (fun _ ↦ b) fun v ↦ by simpa [comp_def] using hsum v
  simpa using DFunLike.congr_fun h0 x

end TauCeti
