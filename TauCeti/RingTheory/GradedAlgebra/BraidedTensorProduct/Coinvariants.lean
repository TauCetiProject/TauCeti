/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Primitive

import TauCeti.Algebra.Module.GradedModule.Coarsen

/-!
# Coinvariants of a braided coaction

Let `H` and `B` be algebras graded by a commutative monoid `G`, let `χ` be a bicharacter on `G`,
and let `ρ : H → H ⊗_χ B` be a graded algebra homomorphism, for instance the coaction `(id ⊗ π) Δ`
of a homomorphism `π : H → B` of braided bialgebras. The elements `x` with `ρ x = x ⊗ 1` form a
subalgebra of `H`, the coinvariants.

Suppose that `B` is a braided coalgebra, that `ρ` is coassociative and counital, and that a graded
algebra homomorphism `γ : B → H` is a homomorphism of comodules, `ρ γ = (γ ⊗ id) Δ`. If `B` is
flat over the base ring and the degrees of `B` have a height in `ℕ` for which every piece of
height zero consists of scalars, then multiplication `x ⊗ b ↦ x * γ b` is a bijection from the
tensor product of the coinvariants with `B` onto `H`. The proof compares the parts of greatest
height in the second tensor factor, and it uses no antipode.

If `ρ y = y ⊗ 1 + 1 ⊗ e` with `e` homogeneous, then the braided commutator of `y` with a
homogeneous coinvariant is again a coinvariant.

## Main definitions

* `TauCeti.BraidedTensorProduct.coinvariants`: the subalgebra of coinvariants of `ρ`.
* `TauCeti.BraidedTensorProduct.coinvariantsMul`: the linear map `x ⊗ b ↦ x * γ b`.

## Main results

* `TauCeti.BraidedTensorProduct.coinvariantsMul_bijective`: this map is bijective.
* `TauCeti.BraidedTensorProduct.sub_smul_mem_coinvariants`: stability of the coinvariants under
  braided commutators.

## References

* J. W. Milnor and J. C. Moore, *On the structure of Hopf algebras*, Ann. of Math. 81 (1965), §4,
  for connected graded Hopf algebras.
* S. D. Lentner, *A Frobenius homomorphism for Lusztig's quantum groups over arbitrary roots of
  unity*, arXiv:1406.0865, §6, for the sequence of quantum groups to which this applies.
-/

public section

open DirectSum
open scoped TensorProduct

noncomputable section

namespace TauCeti.BraidedTensorProduct

/-! ### The subalgebra of coinvariants -/

section Coinvariants

variable {R G H B : Type*} [CommSemiring R] [AddCommMonoid G] [DecidableEq G]
  [Semiring H] [Algebra R H] [Semiring B] [Algebra R B]
  {ℋ : G → Submodule R H} [GradedAlgebra ℋ] {ℬ : G → Submodule R B} [GradedAlgebra ℬ]
  {χ : AddChar G (AddChar G R)} (ρ : ℋ →ₐᵍ[R] grading ℋ ℬ χ)

/-- The coinvariants of a graded algebra homomorphism `ρ : H → H ⊗_χ B`: the subalgebra of all `x`
with `ρ x = x ⊗ 1`. -/
def coinvariants : Subalgebra R H :=
  AlgHom.equalizer ρ.toAlgHom (includeLeft ℋ ℬ χ)

@[simp]
theorem mem_coinvariants_iff {x : H} : x ∈ coinvariants ρ ↔ ρ x = tmul ℋ ℬ χ x 1 := by
  simp [coinvariants, AlgHom.mem_equalizer]

end Coinvariants

section Commutator

variable {R G H B : Type*} [CommRing R] [AddCommMonoid G] [DecidableEq G]
  [Ring H] [Algebra R H] [Semiring B] [Algebra R B]
  {ℋ : G → Submodule R H} [GradedAlgebra ℋ] {ℬ : G → Submodule R B} [GradedAlgebra ℬ]
  {χ : AddChar G (AddChar G R)} (ρ : ℋ →ₐᵍ[R] grading ℋ ℬ χ)

/-- If `ρ y = y ⊗ 1 + 1 ⊗ e` with `e` homogeneous of degree `j`, then the braided commutator
`y x - χ(j, i) x y` with a coinvariant `x` of degree `i` is a coinvariant. -/
theorem sub_smul_mem_coinvariants {y : H} {e : B} {i j : G} (he : e ∈ ℬ j)
    (hy : ρ y = tmul ℋ ℬ χ y 1 + tmul ℋ ℬ χ 1 e) {x : H} (hx : x ∈ coinvariants ρ)
    (hxi : x ∈ ℋ i) : y * x - χ j i • (x * y) ∈ coinvariants ρ := by
  rw [mem_coinvariants_iff] at hx ⊢
  have h1 : (1 : B) ∈ ℬ 0 := SetLike.one_mem_graded ℬ
  rw [map_sub, map_smul, map_mul, map_mul, hx, hy, add_mul, mul_add,
    tmul_mul_tmul_of_mem_zero_left ℋ ℬ χ _ h1, tmul_mul_tmul_of_mem ℋ ℬ χ _ he hxi,
    tmul_mul_tmul_of_mem_zero_left ℋ ℬ χ _ h1, tmul_mul_tmul_of_mem_zero_left ℋ ℬ χ _ h1]
  simp [smul_add]

end Commutator

/-! ### Multiplication by a comodule section -/

section Section

variable {R G H B : Type*} [CommRing R] [AddCommMonoid G] [DecidableEq G]
  [Ring H] [Algebra R H] [Ring B] [Algebra R B]
  {ℋ : G → Submodule R H} [GradedAlgebra ℋ] {ℬ : G → Submodule R B} [GradedAlgebra ℬ]
  {χ : AddChar G (AddChar G R)} (ρ : ℋ →ₐᵍ[R] grading ℋ ℬ χ) (γ : ℬ →ₐᵍ[R] ℋ)

/-- Multiplication `x ⊗ b ↦ x * γ b` of the coinvariants of `ρ` with the image of `γ`. -/
def coinvariantsMul : coinvariants ρ ⊗[R] B →ₗ[R] H :=
  TensorProduct.lift
    ((LinearMap.mul R H).compl₁₂ (coinvariants ρ).val.toLinearMap γ.toAlgHom.toLinearMap)

@[simp]
theorem coinvariantsMul_tmul (x : coinvariants ρ) (b : B) :
    coinvariantsMul ρ γ (x ⊗ₜ b) = x * γ b := by
  simp [coinvariantsMul]

variable (ht : G →+ ℕ)

variable (ℬ) in
/-- The projection of `B` to the sum of its pieces of height `n`. -/
private def heightProj (n : ℕ) : B →ₗ[R] B :=
  (coarsenGrading ℬ ht n).subtype ∘ₗ homogeneousProj (coarsenGrading ℬ ht) n

private theorem heightProj_of_mem {g : G} {b : B} (hb : b ∈ ℬ g) (n : ℕ) :
    heightProj ℬ ht n b = if ht g = n then b else 0 := by
  have h := mem_coarsenGrading_of_mem ht hb
  split_ifs with hn
  · subst hn
    simp [heightProj, homogeneousProj_apply_of_mem _ h]
  · simp [heightProj, homogeneousProj_apply_of_mem_ne _ h hn]

private theorem heightProj_heightProj (m n : ℕ) (b : B) :
    heightProj ℬ ht n (heightProj ℬ ht m b) = if m = n then heightProj ℬ ht m b else 0 := by
  induction b using DirectSum.Decomposition.inductionOn ℬ with
  | zero => simp
  | add b c hb hc => split_ifs at * <;> simp_all
  | @homogeneous g b =>
    rw [heightProj_of_mem ht b.property]
    split_ifs with h₁ h₂ h₂
    · simp [heightProj_of_mem ht b.property, h₁, h₂]
    · simp [heightProj_of_mem ht b.property, h₁, h₂]
    · simp
    · simp

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- A tensor is the sum of its parts of bounded height in the second factor. -/
private theorem exists_eq_sum_heightProj (t : M ⊗[R] B) :
    ∃ N, ∀ n ≥ N, (heightProj ℬ ht n).lTensor M t = 0 ∧
      t = ∑ m ∈ Finset.range n, (heightProj ℬ ht m).lTensor M t := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht' =>
    obtain ⟨N₁, h₁⟩ := hs
    obtain ⟨N₂, h₂⟩ := ht'
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    obtain ⟨a₁, b₁⟩ := h₁ n (le_trans (le_max_left _ _) hn)
    obtain ⟨a₂, b₂⟩ := h₂ n (le_trans (le_max_right _ _) hn)
    refine ⟨by rw [map_add, a₁, a₂, add_zero], ?_⟩
    simp only [map_add, Finset.sum_add_distrib]
    rw [← b₁, ← b₂]
  | tmul x b =>
    induction b using DirectSum.Decomposition.inductionOn ℬ with
    | zero => exact ⟨0, by simp⟩
    | add b c hb hc =>
      obtain ⟨N₁, h₁⟩ := hb
      obtain ⟨N₂, h₂⟩ := hc
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      obtain ⟨a₁, b₁⟩ := h₁ n (le_trans (le_max_left _ _) hn)
      obtain ⟨a₂, b₂⟩ := h₂ n (le_trans (le_max_right _ _) hn)
      simp only [TensorProduct.tmul_add, map_add, Finset.sum_add_distrib]
      exact ⟨by rw [a₁, a₂, add_zero], by rw [← b₁, ← b₂]⟩
    | @homogeneous g b =>
      refine ⟨ht g + 1, fun n hn ↦ ?_⟩
      simp only [LinearMap.lTensor_tmul, heightProj_of_mem ht b.property]
      refine ⟨by rw [ite_eq_right (by omega), TensorProduct.tmul_zero], ?_⟩
      rw [Finset.sum_eq_single_of_mem (ht g) (by simp; omega)
        (fun m _ hm ↦ by rw [ite_eq_right (Ne.symm hm), TensorProduct.tmul_zero])]
      simp

/-- If the parts of height at least `N` vanish, the parts of smaller height sum to the tensor. -/
private theorem eq_sum_heightProj {N : ℕ} {t : M ⊗[R] B}
    (h : ∀ n ≥ N, (heightProj ℬ ht n).lTensor M t = 0) :
    t = ∑ m ∈ Finset.range N, (heightProj ℬ ht m).lTensor M t := by
  obtain ⟨N', h'⟩ := exists_eq_sum_heightProj (ℬ := ℬ) ht t
  rw [Finset.sum_subset (Finset.range_mono (le_max_left N N'))
    fun m _ hm ↦ h m (by simpa using hm)]
  exact (h' _ (le_max_right N N')).2

variable {ε : B →ₐ[R] R} (hε : ∀ ⦃g b⦄, g ≠ 0 → b ∈ ℬ g → ε b = 0)
  {Δ : ℬ →ₐᵍ[R] grading ℬ ℬ χ}
  (hΔ : (augmentLeft ℬ ℬ χ ε hε).comp Δ.toAlgHom = AlgHom.id R B)
  (hconn : ∀ g, ht g = 0 → ∀ b ∈ ℬ g, b ∈ (1 : Submodule R B))

include hΔ hconn in
/-- For `b` of height at most `n`, the part of `Δ b` of height `n` in the second factor is
`1 ⊗ b_n`. -/
private theorem lTensor_heightProj_comul {m n : ℕ} (hmn : m ≤ n) (b : B) :
    (heightProj ℬ ht n).lTensor B (Δ (heightProj ℬ ht m b)).toTensorProduct =
      1 ⊗ₜ heightProj ℬ ht n (heightProj ℬ ht m b) := by
  induction b using DirectSum.Decomposition.inductionOn ℬ with
  | zero => simp
  | add b c hb hc => simp only [map_add, toTensorProduct_add, TensorProduct.tmul_add, hb, hc]
  | @homogeneous g b =>
    rw [heightProj_of_mem ht b.property]
    split_ifs with hg
    swap
    · simp
    obtain ⟨c, hc⟩ : ∃ c, (heightProj ℬ ht n).lTensor B (Δ (b : B)).toTensorProduct = 1 ⊗ₜ c := by
      have hb : Δ (b : B) ∈ grading ℬ ℬ χ g := Δ.map_mem b.property
      refine grading_induction hb (fun i j hij a ha b' hb' ↦ ?_) ⟨0, by simp⟩ ?_
      · rw [toTensorProduct_tmul, LinearMap.lTensor_tmul, heightProj_of_mem ht hb']
        split_ifs with hj
        · have hi : ht i = 0 := by
            have := congrArg ht hij
            rw [map_add] at this
            omega
          obtain ⟨r, rfl⟩ := Submodule.mem_one.mp (hconn i hi a ha)
          exact ⟨r • b', by rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]⟩
        · exact ⟨0, by simp⟩
      · rintro y z ⟨c, hc⟩ ⟨d, hd⟩
        exact ⟨c + d, by rw [toTensorProduct_add, map_add, hc, hd, TensorProduct.tmul_add]⟩
    -- The counit identifies `c`.
    have hcounit : TensorProduct.lid R B (ε.toLinearMap.rTensor B (Δ (b : B)).toTensorProduct) =
        b := by
      have h := LinearMap.congr_fun (augmentLeft_toLinearMap_eq ℬ ℬ χ ε hε) (Δ (b : B))
      have h' : augmentLeft ℬ ℬ χ ε hε (Δ (b : B)) = b := DFunLike.congr_fun hΔ (b : B)
      simpa [h'] using h.symm
    have hswap (t : B ⊗[R] B) :
        TensorProduct.lid R B (ε.toLinearMap.rTensor B ((heightProj ℬ ht n).lTensor B t)) =
          heightProj ℬ ht n (TensorProduct.lid R B (ε.toLinearMap.rTensor B t)) := by
      induction t using TensorProduct.inductionOn with
      | add s t hs ht => simp only [map_add, hs, ht]
      | tmul a b => simp
    have hcb : c = heightProj ℬ ht n b := by
      have := hswap (Δ (b : B)).toTensorProduct
      rw [hc, hcounit] at this
      simpa using this
    rw [hc, hcb]

variable (hγ : ρ.comp γ = (mapGraded χ γ (.id R ℬ)).comp Δ)

private theorem toTensorProduct_tmul_one_mul (x : H) (z : BraidedTensorProduct R ℋ ℬ χ) :
    (tmul ℋ ℬ χ x 1 * z).toTensorProduct =
      (LinearMap.mulLeft R x).rTensor B z.toTensorProduct := by
  induction z using BraidedTensorProduct.inductionOn with
  | tmul a b =>
    rw [tmul_mul_tmul_of_mem_zero_left ℋ ℬ χ _ (SetLike.one_mem_graded ℬ)]
    simp
  | add y z hy hz => simp only [mul_add, toTensorProduct_add, map_add, hy, hz]

include hγ hΔ hconn in
/-- For `b` of height at most `n`, the part of `ρ (x * γ b)` of height `n` is `x ⊗ b_n`. -/
private theorem lTensor_heightProj_map_mul {m n : ℕ} (hmn : m ≤ n) (t : coinvariants ρ ⊗[R] B) :
    (heightProj ℬ ht n).lTensor H
        (ρ (coinvariantsMul ρ γ ((heightProj ℬ ht m).lTensor _ t))).toTensorProduct =
      (coinvariants ρ).val.toLinearMap.rTensor B
        ((heightProj ℬ ht n).lTensor _ ((heightProj ℬ ht m).lTensor _ t)) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, toTensorProduct_add, hs, ht]
  | tmul x b =>
    have hx : ρ (x : H) = tmul ℋ ℬ χ x 1 := (mem_coinvariants_iff ρ).mp x.property
    have hb : ρ (γ (heightProj ℬ ht m b)) =
        mapGraded χ γ (.id R ℬ) (Δ (heightProj ℬ ht m b)) := DFunLike.congr_fun hγ _
    have hcomm (z : B ⊗[R] B) : (heightProj ℬ ht n).lTensor H
        ((LinearMap.mulLeft R (x : H)).rTensor B
          (TensorProduct.map γ.toAlgHom.toLinearMap LinearMap.id z)) =
        (LinearMap.mulLeft R (x : H) ∘ₗ γ.toAlgHom.toLinearMap).rTensor B
          ((heightProj ℬ ht n).lTensor B z) := by
      induction z using TensorProduct.inductionOn with
      | add y z hy hz => simp only [map_add, hy, hz]
      | tmul a b => simp
    rw [LinearMap.lTensor_tmul, coinvariantsMul_tmul, map_mul, hx, hb,
      toTensorProduct_tmul_one_mul, toTensorProduct_mapGraded]
    simp only [GradedAlgHom.id_toAlgHom, AlgHom.toLinearMap_id]
    rw [hcomm, lTensor_heightProj_comul ht hε hΔ hconn hmn]
    simp

include hγ hΔ hconn in
private theorem coinvariantsMul_injective [Module.Flat R B] :
    Function.Injective (coinvariantsMul ρ γ) := by
  have hinj : Function.Injective ((coinvariants ρ).val.toLinearMap.rTensor B) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective
  rw [injective_iff_map_eq_zero]
  intro t h0
  obtain ⟨N, hN⟩ := exists_eq_sum_heightProj (ℬ := ℬ) ht t
  have hN' : ∀ n ≥ N, (heightProj ℬ ht n).lTensor _ t = 0 := fun n hn ↦ (hN n hn).1
  clear hN
  induction N with
  | zero => simpa using eq_sum_heightProj ht hN'
  | succ N ih =>
    refine ih fun n hn ↦ ?_
    rcases hn.eq_or_lt with rfl | hn
    swap
    · exact hN' n hn
    refine hinj ?_
    -- Compare the parts of height `N` in `ρ 0 = 0`.
    have h := congrArg (fun y ↦ (heightProj ℬ ht N).lTensor H (ρ y).toTensorProduct) h0
    have hs : (coinvariants ρ).val.toLinearMap.rTensor B ((heightProj ℬ ht N).lTensor _ t) =
        (heightProj ℬ ht N).lTensor H (ρ (coinvariantsMul ρ γ t)).toTensorProduct := by
      have hlin (s : Finset ℕ) (f : ℕ → coinvariants ρ ⊗[R] B) :
          (heightProj ℬ ht N).lTensor H
              (ρ (coinvariantsMul ρ γ (∑ m ∈ s, f m))).toTensorProduct =
            ∑ m ∈ s, (heightProj ℬ ht N).lTensor H
              (ρ (coinvariantsMul ρ γ (f m))).toTensorProduct := by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => simp only [Finset.sum_cons, map_add, toTensorProduct_add, ih]
      conv_lhs => rw [eq_sum_heightProj ht hN']
      conv_rhs => rw [eq_sum_heightProj ht hN']
      rw [hlin, map_sum, map_sum]
      exact Finset.sum_congr rfl fun m hm ↦
        (lTensor_heightProj_map_mul ρ γ ht hε hΔ hconn hγ
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) t).symm
    rw [hs, map_zero]
    simpa using h

variable (hρ : ((assocGraded ℋ ℬ ℬ χ).comp (mapGraded χ ρ (.id R ℬ))).comp ρ =
    (mapGraded χ (.id R ℋ) Δ).comp ρ)

/-- The coaction and the coproduct as linear maps to the untwisted tensor products. -/
private def coact : H →ₗ[R] H ⊗[R] B :=
  (ofLinearEquiv ℋ ℬ χ).symm.toLinearMap ∘ₗ ρ.toAlgHom.toLinearMap

private theorem coact_apply (x : H) : coact ρ x = (ρ x).toTensorProduct := by
  simp [coact, GradedAlgHom.coe_toAlgHom]

include hρ in
private theorem coact_coassoc (x : H) :
    TensorProduct.assoc R H B B ((coact ρ).rTensor B (coact ρ x)) =
      (coact Δ).lTensor H (coact ρ x) := by
  have h := congrArg (fun z => ((ofLinearEquiv ℬ ℬ χ).lTensor H).symm z.toTensorProduct)
    (DFunLike.congr_fun hρ x)
  simp only [GradedAlgHom.comp_apply, toTensorProduct_assocGraded, LinearEquiv.symm_apply_apply,
    toTensorProduct_mapGraded, GradedAlgHom.id_toAlgHom, AlgHom.toLinearMap_id,
    ← LinearMap.rTensor_def, ← LinearMap.lTensor_def] at h
  rw [coact_apply, coact, coact, LinearMap.rTensor_comp_apply, LinearMap.lTensor_comp_apply]
  exact h

include hρ hΔ hconn in
/-- If the parts of `ρ x` of height greater than `N` vanish, its part of height `N` is a tensor of
coinvariants. -/
private theorem exists_rTensor_eq_lTensor_heightProj [Module.Flat R B] {N : ℕ} {x : H}
    (hx : ∀ n ≥ N + 1, (heightProj ℬ ht n).lTensor H (coact ρ x) = 0) :
    ∃ t : coinvariants ρ ⊗[R] B, (coinvariants ρ).val.toLinearMap.rTensor B t =
      (heightProj ℬ ht N).lTensor H (coact ρ x) := by
  let D : H →ₗ[R] H ⊗[R] B := coact ρ - (TensorProduct.mk R H B).flip 1
  have hexact : Function.Exact (coinvariants ρ).val.toLinearMap D := by
    intro y
    have : D y = 0 ↔ y ∈ coinvariants ρ := by
      rw [mem_coinvariants_iff, BraidedTensorProduct.ext_iff, toTensorProduct_tmul,
        ← coact_apply]
      simp [D, sub_eq_zero]
    rw [this]
    simp
  refine (Module.Flat.rTensor_exact B hexact _).mp ?_
  -- Coassociativity compares `ρ ⊗ id` with `id ⊗ Δ` on the part of height `N`.
  have h1 (t : H ⊗[R] B) : TensorProduct.assoc R H B B
      ((coact ρ).rTensor B ((heightProj ℬ ht N).lTensor H t)) =
      ((heightProj ℬ ht N).lTensor B).lTensor H
        (TensorProduct.assoc R H B B ((coact ρ).rTensor B t)) := by
    induction t using TensorProduct.inductionOn with
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul a b =>
      simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
      induction coact ρ a using TensorProduct.inductionOn with
      | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, hs, ht]
      | tmul c d => simp
  have h2 {m : ℕ} (hm : m ≤ N) (t : H ⊗[R] B) : ((heightProj ℬ ht N).lTensor B).lTensor H
      ((coact Δ).lTensor H ((heightProj ℬ ht m).lTensor H t)) =
      TensorProduct.assoc R H B B (((TensorProduct.mk R H B).flip 1).rTensor B
        ((heightProj ℬ ht N).lTensor H ((heightProj ℬ ht m).lTensor H t))) := by
    induction t using TensorProduct.inductionOn with
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul a b =>
      simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, coact_apply,
        lTensor_heightProj_comul ht hε hΔ hconn hm]
      simp
  have h3 : ((heightProj ℬ ht N).lTensor B).lTensor H ((coact Δ).lTensor H (coact ρ x)) =
      TensorProduct.assoc R H B B (((TensorProduct.mk R H B).flip 1).rTensor B
        ((heightProj ℬ ht N).lTensor H (coact ρ x))) := by
    rw [eq_sum_heightProj ht hx]
    simp only [map_sum]
    exact Finset.sum_congr rfl fun m hm ↦ h2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) _
  rw [LinearMap.rTensor_sub, LinearMap.sub_apply, sub_eq_zero]
  refine (TensorProduct.assoc R H B B).injective ?_
  rw [h1, coact_coassoc ρ hρ, h3]

variable (hρε : (augmentRight ℋ ℬ χ ε hε).comp ρ.toAlgHom = AlgHom.id R H)

include hρ hρε hγ hΔ hconn in
private theorem coinvariantsMul_surjective [Module.Flat R B] :
    Function.Surjective (coinvariantsMul ρ γ) := by
  intro x
  obtain ⟨N, hN⟩ := exists_eq_sum_heightProj (ℬ := ℬ) ht (coact ρ x)
  have hN' : ∀ n ≥ N, (heightProj ℬ ht n).lTensor H (coact ρ x) = 0 := fun n hn ↦ (hN n hn).1
  clear hN
  induction N generalizing x with
  | zero =>
    have h0 : ρ x = 0 := by
      refine BraidedTensorProduct.ext ?_
      rw [← coact_apply, toTensorProduct_zero]
      simpa using eq_sum_heightProj ht hN'
    have hx : augmentRight ℋ ℬ χ ε hε (ρ x) = x := DFunLike.congr_fun hρε x
    exact ⟨0, by rw [map_zero, ← hx, h0, map_zero]⟩
  | succ N ih =>
    obtain ⟨t, ht'⟩ := exists_rTensor_eq_lTensor_heightProj ρ ht hε hΔ hconn hρ hN'
    have hcomm (n : ℕ) (s : coinvariants ρ ⊗[R] B) :
        (coinvariants ρ).val.toLinearMap.rTensor B ((heightProj ℬ ht n).lTensor _ s) =
          (heightProj ℬ ht n).lTensor H ((coinvariants ρ).val.toLinearMap.rTensor B s) := by
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
        LinearMap.lTensor_comp_rTensor]
    have hproj (m n : ℕ) (s : H ⊗[R] B) :
        (heightProj ℬ ht n).lTensor H ((heightProj ℬ ht m).lTensor H s) =
          if m = n then (heightProj ℬ ht m).lTensor H s else 0 := by
      induction s using TensorProduct.inductionOn with
      | add s t hs ht => simp only [map_add, hs, ht]; split_ifs <;> simp
      | tmul a b => simp only [LinearMap.lTensor_tmul, heightProj_heightProj]; split_ifs <;> simp
    -- Subtract the element of the image with the same part of height `N`.
    obtain ⟨s, hs⟩ := ih (x - coinvariantsMul ρ γ ((heightProj ℬ ht N).lTensor _ t)) fun n hn ↦ by
      rw [map_sub, map_sub, coact_apply ρ (coinvariantsMul ρ γ _),
        lTensor_heightProj_map_mul ρ γ ht hε hΔ hconn hγ hn, hcomm, hcomm, ht', hproj, hproj,
        ite_eq_left rfl]
      split_ifs with h
      · rw [h, sub_self]
      · rw [hN' n (by omega), sub_zero]
    exact ⟨s + (heightProj ℬ ht N).lTensor _ t, by rw [map_add, hs, sub_add_cancel]⟩

include hρ hρε hγ hΔ hconn in
/-- Let `ρ : H → H ⊗_χ B` be a coassociative and counital graded algebra homomorphism, for a
graded coproduct `Δ` of `B` with left counit `ε`, and let the graded algebra homomorphism
`γ : B → H` satisfy `ρ γ = (γ ⊗ id) Δ`. Suppose that `B` is flat over `R`, and that `ht` is an
additive function from the degrees to `ℕ` such that every piece of `B` of height zero consists of
scalars. Then `x ⊗ b ↦ x * γ b` is a bijection from the tensor product of the coinvariants of `ρ`
with `B` onto `H`. -/
theorem coinvariantsMul_bijective [Module.Flat R B] :
    Function.Bijective (coinvariantsMul ρ γ) :=
  ⟨coinvariantsMul_injective ρ γ ht hε hΔ hconn hγ,
    coinvariantsMul_surjective ρ γ ht hε hΔ hconn hγ hρ hρε⟩

end Section

end TauCeti.BraidedTensorProduct
