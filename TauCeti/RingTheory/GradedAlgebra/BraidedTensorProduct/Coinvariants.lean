/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Augmentation
public import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Grading

import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.RingTheory.Flat.Equalizer

/-!
# Coinvariants of a braided coaction

Let `H` and `B` be algebras graded by a commutative monoid `G`, let `χ` be a bicharacter on `G`,
and let `ρ : H → H ⊗_χ B` be a graded algebra homomorphism, for instance the coaction `(id ⊗ π) Δ`
of a homomorphism `π : H → B` of braided bialgebras. The elements `x` with `ρ x = x ⊗ 1` form a
subalgebra of `H`, the coinvariants.

Let the base be a commutative ring. Let `Δ : B → B ⊗_χ B` be a graded algebra homomorphism, and let
`ε : B → R` be an algebra homomorphism that vanishes on every piece of nonzero degree and is a left
counit of `Δ`. Suppose that `ρ` is coassociative with respect to `Δ` and that `ε` is a right counit
of `ρ`. Let `γ : B → H` be a graded algebra homomorphism that is a homomorphism of comodules,
`ρ γ = (γ ⊗ id) Δ`. If `B` is flat over the base ring and there is an additive height `G → ℕ` such
that every piece of `B` of height zero consists of scalars, then multiplication `x ⊗ b ↦ x * γ b` is
a bijection from the tensor product of the coinvariants with `B` onto `H`. No antipode is assumed,
and `Δ` need not be coassociative.

If `ρ y = y ⊗ 1 + 1 ⊗ e` with `e` homogeneous, then the braided commutator of `y` with a
homogeneous coinvariant is again a coinvariant.

## Main definitions

* `GradedAlgHom.coinvariants`: the subalgebra of coinvariants of `ρ`.
* `GradedAlgHom.coinvariantsMul`: the linear map `x ⊗ b ↦ x * γ b`.

## Main results

* `GradedAlgHom.isHomogeneous_coinvariants`: the coinvariants form a homogeneous subalgebra.
* `GradedAlgHom.coinvariantsMul_bijective`: this map is bijective, under the hypotheses above.
* `GradedAlgHom.sub_smul_mem_coinvariants`: stability of the coinvariants under
  braided commutators.

## References

* J. W. Milnor and J. C. Moore, *On the structure of Hopf algebras*, Ann. of Math. 81 (1965), §4,
  for connected graded Hopf algebras.
* S. D. Lentner, *A Frobenius homomorphism for Lusztig's quantum groups for arbitrary roots of
  unity*, Commun. Contemp. Math. 18 (2016), arXiv:1406.0865, §6, for the sequence of
  quantum groups to which this applies.
-/

public section

open DirectSum TauCeti TauCeti.BraidedTensorProduct TauCeti.DirectSum
open scoped TensorProduct

noncomputable section

namespace GradedAlgHom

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
theorem mem_coinvariants_iff {x : H} : x ∈ ρ.coinvariants ↔ ρ x = tmul ℋ ℬ χ x 1 := by
  simp [coinvariants, AlgHom.mem_equalizer]

/-- The coinvariants form a homogeneous subalgebra: the homogeneous components of a coinvariant are
coinvariants. -/
theorem isHomogeneous_coinvariants : DirectSum.SetLike.IsHomogeneous ℋ ρ.coinvariants := by
  intro g x hx
  rw [mem_coinvariants_iff] at hx ⊢
  have h := map_directSumDecompose ℋ (grading ℋ ℬ χ) (includeLeftGraded ℋ ℬ χ) (x := x) (i := g)
  simp only [includeLeftGraded_apply] at h
  rw [map_directSumDecompose ℋ (grading ℋ ℬ χ) ρ, hx, h]

end Coinvariants

section Commutator

variable {R G H B : Type*} [CommSemiring R] [AddCommMonoid G] [DecidableEq G]
  [Ring H] [Algebra R H] [Semiring B] [Algebra R B]
  {ℋ : G → Submodule R H} [GradedAlgebra ℋ] {ℬ : G → Submodule R B} [GradedAlgebra ℬ]
  {χ : AddChar G (AddChar G R)} (ρ : ℋ →ₐᵍ[R] grading ℋ ℬ χ)

/-- If `ρ y = y ⊗ 1 + 1 ⊗ e` with `e` homogeneous of degree `j`, then the braided commutator
`y x - χ(j, i) x y` with a coinvariant `x` of degree `i` is a coinvariant. -/
theorem sub_smul_mem_coinvariants {y : H} {e : B} {i j : G} (he : e ∈ ℬ j)
    (hy : ρ y = tmul ℋ ℬ χ y 1 + tmul ℋ ℬ χ 1 e) {x : H} (hx : x ∈ ρ.coinvariants)
    (hxi : x ∈ ℋ i) : y * x - χ j i • (x * y) ∈ ρ.coinvariants := by
  rw [mem_coinvariants_iff] at hx ⊢
  have hyx : ρ (y * x) = tmul ℋ ℬ χ (y * x) 1 + χ j i • tmul ℋ ℬ χ x e := by
    simp [hx, hy, add_mul, tmul_mul_tmul_of_mem ℋ ℬ χ _ he hxi]
  have hxy : ρ (x * y) = tmul ℋ ℬ χ (x * y) 1 + tmul ℋ ℬ χ x e := by
    simp [hx, hy, mul_add]
  calc ρ (y * x - χ j i • (x * y)) = ρ (y * x) - χ j i • ρ (x * y) := by simp
    _ = tmul ℋ ℬ χ (y * x) 1 - χ j i • tmul ℋ ℬ χ (x * y) 1 := by
      rw [hyx, hxy, smul_add, add_sub_add_right_eq_sub]
    _ = tmul ℋ ℬ χ (y * x - χ j i • (x * y)) 1 := by simp

end Commutator

/-! ### Multiplication by a comodule section -/

section Mul

variable {R G H B : Type*} [CommSemiring R] [AddCommMonoid G] [DecidableEq G]
  [Semiring H] [Algebra R H] [Semiring B] [Algebra R B]
  {ℋ : G → Submodule R H} [GradedAlgebra ℋ] {ℬ : G → Submodule R B} [GradedAlgebra ℬ]
  {χ : AddChar G (AddChar G R)} (ρ : ℋ →ₐᵍ[R] grading ℋ ℬ χ) (γ : ℬ →ₐᵍ[R] ℋ)

/-- Multiplication `x ⊗ b ↦ x * γ b` of the coinvariants of `ρ` with the image of `γ`. -/
def coinvariantsMul : ρ.coinvariants ⊗[R] B →ₗ[R] H :=
  TensorProduct.lift
    ((LinearMap.mul R H).compl₁₂ ρ.coinvariants.val.toLinearMap γ.toAlgHom.toLinearMap)

@[simp]
theorem coinvariantsMul_tmul (x : ρ.coinvariants) (b : B) :
    ρ.coinvariantsMul γ (x ⊗ₜ b) = x * γ b := by
  simp [coinvariantsMul]

end Mul

section Height

variable {R G H B : Type*} [CommSemiring R] [AddCommMonoid G] [DecidableEq G]
  [Semiring H] [Algebra R H] [Semiring B] [Algebra R B]
  {ℋ : G → Submodule R H} [GradedAlgebra ℋ] {ℬ : G → Submodule R B} [GradedAlgebra ℬ]
  {χ : AddChar G (AddChar G R)} (ρ : ℋ →ₐᵍ[R] grading ℋ ℬ χ) (γ : ℬ →ₐᵍ[R] ℋ)

variable (ht : G →+ ℕ)

/-- The projection of `B` to the sum of its pieces of height `n`. -/
local notation "heightProj" => homogeneousComponent (coarsenGrading ℬ ht)

variable {ε : B →ₐ[R] R} (hε : ∀ ⦃g b⦄, g ≠ 0 → b ∈ ℬ g → ε b = 0)
  {Δ : ℬ →ₐᵍ[R] grading ℬ ℬ χ}
  (hΔ : (augmentLeft ℬ ℬ χ ε hε).comp Δ.toAlgHom = AlgHom.id R B)
  (hconn : ∀ g, ht g = 0 → ∀ b ∈ ℬ g, b ∈ (1 : Submodule R B))

include hΔ hconn in
/-- Let `ε` be a left counit of `Δ`, and let the pieces of `B` of height zero consist of scalars.
For `b` of height at most `n`, the part of `Δ b` of height `n` in the second factor is
`1 ⊗ b_n`. -/
private theorem lTensor_heightProj_comul {m n : ℕ} (hmn : m ≤ n) (b : B) :
    (heightProj n).lTensor B (Δ (heightProj m b)).toTensorProduct =
      1 ⊗ₜ heightProj n (heightProj m b) := by
  induction b using DirectSum.Decomposition.inductionOn ℬ with
  | zero => simp
  | add b c hb hc => simp only [map_add, toTensorProduct_add, TensorProduct.tmul_add, hb, hc]
  | @homogeneous g b =>
    have hP {j : G} {a : B} (ha : a ∈ ℬ j) (l : ℕ) :
        heightProj l a = if ht j = l then a else 0 := by
      rw [homogeneousComponent_apply, ← homogeneousProj_apply,
        coe_homogeneousProj_apply_of_mem _ (mem_coarsenGrading_of_mem ht ha)]
    rw [hP b.property]
    split_ifs with hg
    swap
    · simp
    obtain ⟨c, hc⟩ : ∃ c, (heightProj n).lTensor B (Δ (b : B)).toTensorProduct = 1 ⊗ₜ c := by
      have hb : Δ (b : B) ∈ grading ℬ ℬ χ g := Δ.map_mem b.property
      refine grading_induction hb (fun i j hij a ha b' hb' ↦ ?_) ⟨0, by simp⟩ ?_
      · rw [toTensorProduct_tmul, LinearMap.lTensor_tmul, hP hb']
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
      have h' : augmentLeft ℬ ℬ χ ε hε (Δ (b : B)) = b := by
        simpa only [AlgHom.comp_apply, GradedAlgHom.coe_toAlgHom, AlgHom.id_apply] using
          DFunLike.congr_fun hΔ (b : B)
      simpa [h'] using h.symm
    have hcb : c = heightProj n (b : B) := by
      rw [← hcounit, ← LinearMap.lid_lTensor_apply, LinearMap.lTensor_rTensor_comm, hc]
      simp
    rw [hc, hcb]

/-- The coaction and the coproduct as linear maps to the untwisted tensor products. -/
private def coact : H →ₗ[R] H ⊗[R] B :=
  (ofLinearEquiv ℋ ℬ χ).symm.toLinearMap ∘ₗ ρ.toAlgHom.toLinearMap

private theorem coact_apply (x : H) : coact ρ x = (ρ x).toTensorProduct := by
  simp [coact, GradedAlgHom.coe_toAlgHom]

variable (hγ : ρ.comp γ = (mapGraded χ γ (.id R ℬ)).comp Δ)

include hγ hΔ hconn in
/-- Let `ε` be a left counit of `Δ`, let the pieces of `B` of height zero consist of scalars, and
let `ρ γ = (γ ⊗ id) Δ`. For `x` a coinvariant and `b` of height at most `n`, the part of
`ρ (x * γ b)` of height `n` is `x ⊗ b_n`. -/
private theorem lTensor_heightProj_map_mul {m n : ℕ} (hmn : m ≤ n) (t : ρ.coinvariants ⊗[R] B) :
    (heightProj n).lTensor H (coact ρ (ρ.coinvariantsMul γ ((heightProj m).lTensor _ t))) =
      ρ.coinvariants.val.toLinearMap.rTensor B
        ((heightProj n).lTensor _ ((heightProj m).lTensor _ t)) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul x b =>
    have hx : ρ (x : H) = tmul ℋ ℬ χ x 1 := (mem_coinvariants_iff ρ).mp x.property
    have hb : ρ (γ (heightProj m b)) =
        mapGraded χ γ (.id R ℬ) (Δ (heightProj m b)) := by
      simpa only [GradedAlgHom.comp_apply] using DFunLike.congr_fun hγ (heightProj m b)
    -- `ρ (x * γ b) = (x ⊗ 1) * (γ ⊗ id) (Δ b)` on underlying tensors
    have hcoact : coact ρ (x * γ (heightProj m b)) =
        (LinearMap.mulLeft R (x : H) ∘ₗ γ.toAlgHom.toLinearMap).rTensor B
          (Δ (heightProj m b)).toTensorProduct := by
      rw [coact_apply, map_mul, hx, hb, toTensorProduct_tmul_one_mul, LinearMap.rTensor_comp_apply]
      simp [toTensorProduct_mapGraded, LinearMap.rTensor_def]
    calc (heightProj n).lTensor H (coact ρ (coinvariantsMul ρ γ
            ((heightProj m).lTensor _ (x ⊗ₜ[R] b))))
        = (heightProj n).lTensor H
            ((LinearMap.mulLeft R (x : H) ∘ₗ γ.toAlgHom.toLinearMap).rTensor B
              (Δ (heightProj m b)).toTensorProduct) := by
          rw [LinearMap.lTensor_tmul, coinvariantsMul_tmul, hcoact]
      _ = (LinearMap.mulLeft R (x : H) ∘ₗ γ.toAlgHom.toLinearMap).rTensor B
            ((heightProj n).lTensor B (Δ (heightProj m b)).toTensorProduct) :=
          (LinearMap.lTensor_rTensor_comm ..)
      _ = (LinearMap.mulLeft R (x : H) ∘ₗ γ.toAlgHom.toLinearMap).rTensor B
            (1 ⊗ₜ heightProj n (heightProj m b)) := by
          rw [lTensor_heightProj_comul ht hε hΔ hconn hmn]
      _ = ρ.coinvariants.val.toLinearMap.rTensor B
            ((heightProj n).lTensor _ ((heightProj m).lTensor _ (x ⊗ₜ[R] b))) := by simp

end Height

section Bijective

variable {R G H B : Type*} [CommRing R] [AddCommMonoid G] [DecidableEq G]
  [Semiring H] [Algebra R H] [Semiring B] [Algebra R B]
  {ℋ : G → Submodule R H} [GradedAlgebra ℋ] {ℬ : G → Submodule R B} [GradedAlgebra ℬ]
  {χ : AddChar G (AddChar G R)} (ρ : ℋ →ₐᵍ[R] grading ℋ ℬ χ) (γ : ℬ →ₐᵍ[R] ℋ)

variable (ht : G →+ ℕ)

/-- The projection of `B` to the sum of its pieces of height `n`. -/
local notation "heightProj" => homogeneousComponent (coarsenGrading ℬ ht)

variable {ε : B →ₐ[R] R} (hε : ∀ ⦃g b⦄, g ≠ 0 → b ∈ ℬ g → ε b = 0)
  {Δ : ℬ →ₐᵍ[R] grading ℬ ℬ χ}
  (hΔ : (augmentLeft ℬ ℬ χ ε hε).comp Δ.toAlgHom = AlgHom.id R B)
  (hconn : ∀ g, ht g = 0 → ∀ b ∈ ℬ g, b ∈ (1 : Submodule R B))
  (hγ : ρ.comp γ = (mapGraded χ γ (.id R ℬ)).comp Δ)

include hγ hΔ hconn in
private theorem coinvariantsMul_injective [Module.Flat R B] :
    Function.Injective (ρ.coinvariantsMul γ) := by
  -- Algebras over a ring have negatives.
  let : Ring H := Algebra.semiringToRing R
  let : Ring B := Algebra.semiringToRing R
  have hinj : Function.Injective (ρ.coinvariants.val.toLinearMap.rTensor B) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ <| by
      rw [AlgHom.coe_toLinearMap, Subalgebra.coe_val]
      exact Subtype.val_injective
  rw [injective_iff_map_eq_zero]
  intro t h0
  obtain ⟨N, hN⟩ := exists_eq_sum_lTensor_homogeneousComponent (coarsenGrading ℬ ht) t
  have hN' : ∀ n ≥ N, (heightProj n).lTensor _ t = 0 := fun n hn ↦ (hN n hn).1
  clear hN
  induction N with
  | zero => simpa using eq_sum_lTensor_homogeneousComponent (coarsenGrading ℬ ht) hN'
  | succ N ih =>
    refine ih fun n hn ↦ ?_
    rcases hn.eq_or_lt with rfl | hn
    swap
    · exact hN' n hn
    refine hinj ?_
    -- Compare the parts of height `N` in `ρ 0 = 0`.
    have hs : ρ.coinvariants.val.toLinearMap.rTensor B ((heightProj N).lTensor _ t) =
        (heightProj N).lTensor H (coact ρ (ρ.coinvariantsMul γ t)) := by
      rw [eq_sum_lTensor_homogeneousComponent (coarsenGrading ℬ ht) hN']
      simp only [map_sum]
      exact Finset.sum_congr rfl fun m hm ↦
        (lTensor_heightProj_map_mul ρ γ ht hε hΔ hconn hγ
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) t).symm
    rw [hs, h0, map_zero, map_zero, map_zero]

variable (hρ : ((assocGraded ℋ ℬ ℬ χ).comp (mapGraded χ ρ (.id R ℬ))).comp ρ =
    (mapGraded χ (.id R ℋ) Δ).comp ρ)

include hρ hΔ hconn in
/-- Let `B` be flat, let `ε` be a left counit of `Δ`, let the pieces of `B` of height zero consist
of scalars, and let `ρ` be coassociative with respect to `Δ`. If the parts of `ρ x` of height
greater than `N` vanish, then its part of height `N` lies in the image of the tensor product of the
coinvariants with `B`. -/
private theorem exists_rTensor_eq_lTensor_heightProj [Module.Flat R B] {N : ℕ} {x : H}
    (hx : ∀ n ≥ N + 1, (heightProj n).lTensor H (coact ρ x) = 0) :
    ∃ t : ρ.coinvariants ⊗[R] B, ρ.coinvariants.val.toLinearMap.rTensor B t =
      (heightProj N).lTensor H (coact ρ x) := by
  let : Ring H := Algebra.semiringToRing R
  let : Ring B := Algebra.semiringToRing R
  have hmem : Subalgebra.toSubmodule ρ.coinvariants =
      LinearMap.eqLocus (coact ρ) ((TensorProduct.mk R H B).flip 1) := by
    ext y
    rw [Subalgebra.mem_toSubmodule, mem_coinvariants_iff, BraidedTensorProduct.ext_iff,
      toTensorProduct_tmul, ← coact_apply, LinearMap.mem_eqLocus, LinearMap.flip_apply,
      TensorProduct.mk_apply]
  have hrange := Module.Flat.eqLocus_rTensor_eq R B (coact ρ) ((TensorProduct.mk R H B).flip 1)
  rw [← hmem, Subalgebra.toSubmodule_subtype] at hrange
  have hiff := SetLike.ext_iff.mp hrange ((heightProj N).lTensor H (coact ρ x))
  simp only [LinearMap.mem_eqLocus, LinearMap.mem_range,
    TensorProduct.AlgebraTensorModule.coe_rTensor, LinearMap.restrictScalars_self] at hiff
  -- In `hiff` the coinvariants are coerced to a type as a submodule, in the goal as a subalgebra.
  refine hiff.mp ?_
  -- Coassociativity compares `ρ ⊗ id` with `id ⊗ Δ` on the part of height `N`.
  have h1 (t : H ⊗[R] B) : TensorProduct.assoc R H B B
      ((coact ρ).rTensor B ((heightProj N).lTensor H t)) =
      ((heightProj N).lTensor B).lTensor H
        (TensorProduct.assoc R H B B ((coact ρ).rTensor B t)) := by
    simpa only [LinearMap.lTensor_def, TensorProduct.map_id, LinearMap.id_comp] using
      LinearMap.assoc_rTensor_lTensor_comp LinearMap.id (heightProj N) (coact ρ) t
  have h2 {m : ℕ} (hm : m ≤ N) (t : H ⊗[R] B) : ((heightProj N).lTensor B).lTensor H
      ((coact Δ).lTensor H ((heightProj m).lTensor H t)) =
      TensorProduct.assoc R H B B (((TensorProduct.mk R H B).flip 1).rTensor B
        ((heightProj N).lTensor H ((heightProj m).lTensor H t))) := by
    induction t using TensorProduct.inductionOn with
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul a b =>
      simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, coact_apply,
        lTensor_heightProj_comul ht hε hΔ hconn hm]
      simp
  have h3 : ((heightProj N).lTensor B).lTensor H ((coact Δ).lTensor H (coact ρ x)) =
      TensorProduct.assoc R H B B (((TensorProduct.mk R H B).flip 1).rTensor B
        ((heightProj N).lTensor H (coact ρ x))) := by
    rw [eq_sum_lTensor_homogeneousComponent (coarsenGrading ℬ ht) hx]
    simp only [map_sum]
    exact Finset.sum_congr rfl fun m hm ↦ h2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) _
  refine (TensorProduct.assoc R H B B).injective ?_
  rw [h1, ← h3, coact_apply, coact, coact, coassoc_toTensorProduct_of_coassoc hρ]

variable (hρε : (augmentRight ℋ ℬ χ ε hε).comp ρ.toAlgHom = AlgHom.id R H)

include hρ hρε hγ hΔ hconn in
private theorem coinvariantsMul_surjective [Module.Flat R B] :
    Function.Surjective (ρ.coinvariantsMul γ) := by
  let : Ring H := Algebra.semiringToRing R
  intro x
  obtain ⟨N, hN⟩ := exists_eq_sum_lTensor_homogeneousComponent (coarsenGrading ℬ ht) (coact ρ x)
  have hN' : ∀ n ≥ N, (heightProj n).lTensor H (coact ρ x) = 0 := fun n hn ↦ (hN n hn).1
  clear hN
  induction N generalizing x with
  | zero =>
    have h0 : ρ x = 0 := by
      refine BraidedTensorProduct.ext ?_
      rw [← coact_apply, toTensorProduct_zero]
      simpa using eq_sum_lTensor_homogeneousComponent (coarsenGrading ℬ ht) hN'
    have hx : augmentRight ℋ ℬ χ ε hε (ρ x) = x := by
      simpa only [AlgHom.comp_apply, GradedAlgHom.coe_toAlgHom, AlgHom.id_apply] using
        DFunLike.congr_fun hρε x
    exact ⟨0, by rw [map_zero, ← hx, h0, map_zero]⟩
  | succ N ih =>
    obtain ⟨t, ht'⟩ := exists_rTensor_eq_lTensor_heightProj ρ ht hε hΔ hconn hρ hN'
    -- The part of height `n` of `ρ` at the element of the image given by `t`.
    have hsub {n : ℕ} (hn : N ≤ n) : (heightProj n).lTensor H
        (coact ρ (ρ.coinvariantsMul γ ((heightProj N).lTensor _ t))) =
          (heightProj n).lTensor H ((heightProj N).lTensor H (coact ρ x)) :=
      calc (heightProj n).lTensor H (coact ρ (ρ.coinvariantsMul γ ((heightProj N).lTensor _ t)))
          = ρ.coinvariants.val.toLinearMap.rTensor B
              ((heightProj n).lTensor _ ((heightProj N).lTensor _ t)) :=
            lTensor_heightProj_map_mul ρ γ ht hε hΔ hconn hγ hn t
        _ = (heightProj n).lTensor H ((heightProj N).lTensor H
              (ρ.coinvariants.val.toLinearMap.rTensor B t)) := by
            simp only [LinearMap.lTensor_rTensor_comm]
        _ = (heightProj n).lTensor H ((heightProj N).lTensor H
              ((heightProj N).lTensor H (coact ρ x))) := by rw [ht']
        _ = (heightProj n).lTensor H ((heightProj N).lTensor H (coact ρ x)) := by
            rw [← LinearMap.lTensor_comp_apply H (heightProj N) (heightProj N),
              homogeneousComponent_idem]
    -- Subtract this element.
    obtain ⟨s, hs⟩ := ih (x - ρ.coinvariantsMul γ ((heightProj N).lTensor _ t)) fun n hn ↦ by
      rw [map_sub, map_sub, hsub hn, ← LinearMap.lTensor_comp_apply]
      rcases eq_or_ne n N with rfl | h
      · rw [homogeneousComponent_idem, sub_self]
      · rw [homogeneousComponent_comp_of_ne _ h, LinearMap.lTensor_zero, LinearMap.zero_apply,
          hN' n (by omega), sub_zero]
    exact ⟨s + (heightProj N).lTensor _ t, by rw [map_add, hs, sub_add_cancel]⟩

include hρ hρε hγ hΔ hconn in
/-- Let `H` and `B` be graded algebras over a commutative ring `R`. Let `Δ : B → B ⊗_χ B` be a
graded algebra homomorphism, and let `ε : B → R` be an algebra homomorphism that vanishes on every
piece of nonzero degree and is a left counit of `Δ`, that is `(ε ⊗ id) Δ = id`. Let
`ρ : H → H ⊗_χ B` be a graded algebra homomorphism with `(ρ ⊗ id) ρ = (id ⊗ Δ) ρ` and
`(id ⊗ ε) ρ = id`, and let `γ : B → H` be a graded algebra homomorphism with `ρ γ = (γ ⊗ id) Δ`.
Suppose that `B` is flat over `R`, and that `ht` is an additive function from the degrees to `ℕ`
such that every piece of `B` of height zero consists of scalars. Then `x ⊗ b ↦ x * γ b` is a
bijection from the tensor product of the coinvariants of `ρ` with `B` onto `H`. -/
theorem coinvariantsMul_bijective [Module.Flat R B] :
    Function.Bijective (ρ.coinvariantsMul γ) :=
  ⟨coinvariantsMul_injective ρ γ ht hε hΔ hconn hγ,
    coinvariantsMul_surjective ρ γ ht hε hΔ hconn hγ hρ hρε⟩

end Bijective

end GradedAlgHom
