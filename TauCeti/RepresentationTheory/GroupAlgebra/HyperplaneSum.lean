/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.PiTensor
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.HyperplaneSubgroup
public import TauCeti.RepresentationTheory.GroupAlgebra.CharIdempotent
public import Mathlib.NumberTheory.MulChar.Basic

import TauCeti.RepresentationTheory.SubgroupCharSum

/-!
# Determinant-weighted hyperplane sums

For a finite commutative ring `K`, a row `l : r → K` and `ψ : Kˣ →* Oˣ`, the matrices `s = 1 + v l`
of `GL_r(K)` fix `{x | l ⬝ᵥ x = 0}` and form `hyperplaneFixingSubgroup l`. Every element acts on the
averaging idempotent `e_1` by its augmentation (`TauCeti.mul_charIdempotent_one`), so a product of
hyperplane sums kills `e_1` as soon as the augmentation of one factor vanishes.

## Main definitions

* `TauCeti.hyperplaneSum ψ l`: the sum `∑_s ψ(det s)⁻¹ s` of `O[GL_r(K)]` over that subgroup.
* `TauCeti.piHyperplaneSum ψ l`: the external tensor product `MonoidAlgebra.piTensor` of those
  of `(ψ i, l i)` in `O[∏_i GL_r(K i)]`; its coefficients are given by
  `MonoidAlgebra.coeff_piTensor`.

## Main results

* `TauCeti.hyperplaneSum_eq_subgroupCharSum`: over a field, `hyperplaneSum ψ l` is the raw
  character sum `∑_h χ⁻¹(det h) h` of `χ = MulChar.ofUnitHom ψ`, bridging to the hypothesis form
  of the good-idempotent annihilation lemmas.
* `TauCeti.augmentation_hyperplaneSum_eq_zero`: over a domain `O`, the augmentation vanishes for a
  unimodular row and a nontrivial character; by `MonoidAlgebra.augmentation_piTensor` the
  augmentation of `piHyperplaneSum ψ l` is the product of the factors' augmentations.
* `TauCeti.piHyperplaneSum_mul_charIdempotent_one_eq_zero` (`..._of_ne_zero` over fields): the
  product kills `e_1` once one row is unimodular (nonzero) with a nontrivial character.
* `Representation.forall_asAlgebraHom_piHyperplaneSum_apply_eq_zero_iff`: on a vector in a
  representation, annihilation by every product with a nonzero row is equivalent to annihilation
  by every one-place sum at a nonzero row.
* `Representation.asAlgebraHom_piHyperplaneSum_apply_eq_zero_of_mem_range_charIdempotent_one`: in
  any representation, the product kills the image of `e_1` once one row is nonzero
  with a nontrivial character.

## Provenance

* Adapted from `New.DescentPair.HyperplaneSumsAnnihilate` (`New/OneLift/FalseLifts/BottomOfTower`)
  and `New.Rows.hyperplaneSum_apply_eq_zero_of_rank_one` (`.../PeriodsOfFalseLifts`) of `grh-lean`
  (https://github.com/lsernau/grh-lean, `72fead1`), from `GL_1` over fields to `GL_r` over rings.
* Ports the approach of @sqrt-of-2,
  [Tau Ceti PR #50619](https://github.com/TauCetiProject/TauCeti/pull/50619).
* The one-place action criterion uses the isolation of a factor in
  `New.DescentPair.sum_formAction_mulSingle_eq_zero` (`.../BottomOfTower`) of the same source.
-/

public section

open MonoidAlgebra TauCeti.Matrix.GeneralLinearGroup

namespace TauCeti

section OnePlace

variable {O K r : Type*} [CommRing O] [CommRing K] [Fintype K] [DecidableEq K] [Fintype r]
  [DecidableEq r]

/-- The **hyperplane sum** `∑_s ψ(det s)⁻¹ s` in `O[GL_r(K)]`, over the invertible matrices
`s = 1 + v l` that fix the hyperplane `{x | l ⬝ᵥ x = 0}` pointwise. -/
noncomputable def hyperplaneSum (ψ : Kˣ →* Oˣ) (l : r → K) : MonoidAlgebra O (GL r K) :=
  subgroupCharSum ((Units.coeHom O).comp (ψ⁻¹.comp _root_.Matrix.GeneralLinearGroup.det))
    (hyperplaneFixingSubgroup l)

/-- The hyperplane sum as a character sum. -/
theorem hyperplaneSum_def (ψ : Kˣ →* Oˣ) (l : r → K) :
    hyperplaneSum ψ l = subgroupCharSum
      ((Units.coeHom O).comp (ψ⁻¹.comp _root_.Matrix.GeneralLinearGroup.det))
      (hyperplaneFixingSubgroup l) :=
  (rfl)

/-- The coefficient of `g` in a hyperplane sum is `ψ(det g)⁻¹` on the subgroup, `0` off it. -/
@[simp]
theorem hyperplaneSum_coeff (ψ : Kˣ →* Oˣ) (l : r → K) (g : GL r K) :
    (hyperplaneSum ψ l).coeff g = if g ∈ hyperplaneFixingSubgroup l then
      (((ψ (_root_.Matrix.GeneralLinearGroup.det g))⁻¹ : Oˣ) : O) else 0 := by
  simp [hyperplaneSum_def]

/-- The hyperplane sum as a `TauCeti.subgroupCharSum` of the multiplicative character
`MulChar.ofUnitHom ψ`, over a field target. This bridges `hyperplaneSum` to the raw character-sum
form `∑_h χ⁻¹(det h) h` with `χ = MulChar.ofUnitHom ψ` that the good-idempotent lemmas take as a
hypothesis. -/
theorem hyperplaneSum_eq_subgroupCharSum {O : Type*} [Field O] (ψ : Kˣ →* Oˣ) (l : r → K) :
    hyperplaneSum ψ l = subgroupCharSum
      (((MulChar.ofUnitHom ψ)⁻¹ : MulChar K O).toMonoidHom.comp
        ((Units.coeHom K).comp _root_.Matrix.GeneralLinearGroup.det))
      (hyperplaneFixingSubgroup l) := by
  rw [hyperplaneSum_def]
  congr 1
  ext g
  simp only [MonoidHom.comp_apply, Units.coeHom_apply, MulChar.coe_toMonoidHom,
    MulChar.inv_apply_eq_inv', MulChar.ofUnitHom_coe, _root_.inv_apply,
    Units.val_inv_eq_inv_val]

/-- At the zero row every matrix of the subgroup is `1`, so the hyperplane sum is `1`. -/
@[simp]
theorem hyperplaneSum_zero (ψ : Kˣ →* Oˣ) : hyperplaneSum ψ (0 : r → K) = 1 :=
  subgroupCharSum_eq_one _ _ <| (Subgroup.eq_bot_iff_forall _).2 fun s hs ↦ by
    obtain ⟨v, hv⟩ := mem_hyperplaneFixingSubgroup_iff.1 hs
    exact Units.ext (by simpa using hv)

/-- The augmentation of a hyperplane sum is the scalar sum `∑_s ψ(det s)⁻¹`. -/
@[simp]
theorem augmentation_hyperplaneSum (ψ : Kˣ →* Oˣ) (l : r → K) :
    augmentation O (GL r K) (hyperplaneSum ψ l) =
      ∑ s : hyperplaneFixingSubgroup l,
        (((ψ (_root_.Matrix.GeneralLinearGroup.det (s : GL r K)))⁻¹ : Oˣ) : O) := by
  simp [hyperplaneSum]

/-- The augmentation vanishes for a unimodular row and a nontrivial character. -/
theorem augmentation_hyperplaneSum_eq_zero [IsDomain O] {ψ : Kˣ →* Oˣ} {l : r → K}
    (hl : ∃ w : r → K, l ⬝ᵥ w = 1) (hψ : ψ ≠ 1) :
    augmentation O (GL r K) (hyperplaneSum ψ l) = 0 := by
  have hψ' : (Units.coeHom O).comp ψ⁻¹ ≠ 1 := fun h ↦ hψ <| MonoidHom.ext fun a ↦ by
    simpa using congr($h a⁻¹)
  simpa using sum_hom_det_hyperplaneFixingSubgroup_eq_zero hl hψ'

/-- Over a field, the augmentation vanishes for a nonzero row and a nontrivial character. -/
theorem augmentation_hyperplaneSum_eq_zero_of_ne_zero {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] [IsDomain O] {ψ : Kˣ →* Oˣ} {l : r → K} (hl : l ≠ 0) (hψ : ψ ≠ 1) :
    augmentation O (GL r K) (hyperplaneSum ψ l) = 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hl
  exact augmentation_hyperplaneSum_eq_zero
    ⟨Pi.single a (l a)⁻¹, by rw [dotProduct_single, mul_inv_cancel₀ ha]⟩ hψ

end OnePlace

variable {ι O r : Type*} [Fintype ι] [CommRing O] [Fintype r] [DecidableEq r]
  {K : ι → Type*} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]

/-- The external tensor product over `i` of the hyperplane sums of `(ψ i, l i)`, an element of
`O[∏_i GL_r(K i)]`. -/
noncomputable def piHyperplaneSum [∀ i, CommRing (K i)] (ψ : ∀ i, (K i)ˣ →* Oˣ)
    (l : ∀ i, r → K i) : MonoidAlgebra O (∀ i, GL r (K i)) :=
  piTensor fun i ↦ hyperplaneSum (ψ i) (l i)

/-- `piHyperplaneSum ψ l` is the external tensor product of the hyperplane sums. -/
theorem piHyperplaneSum_def [∀ i, CommRing (K i)] (ψ : ∀ i, (K i)ˣ →* Oˣ) (l : ∀ i, r → K i) :
    piHyperplaneSum ψ l = piTensor fun i ↦ hyperplaneSum (ψ i) (l i) :=
  (rfl)

/-- **Hyperplane sums kill the averaging idempotent.** If `l i` is unimodular and `ψ i` is
nontrivial, then `piHyperplaneSum ψ l` kills the averaging idempotent `e_1` of `∏_j GL_r(K j)`. -/
theorem piHyperplaneSum_mul_charIdempotent_one_eq_zero [IsDomain O]
    [∀ i, CommRing (K i)] [Fintype (∀ i, GL r (K i))] (ψ : ∀ i, (K i)ˣ →* Oˣ)
    (l : ∀ i, r → K i) {i : ι} (hl : ∃ w : r → K i, l i ⬝ᵥ w = 1) (hψ : ψ i ≠ 1) :
    piHyperplaneSum ψ l * charIdempotent (1 : (∀ j, GL r (K j)) →* Oˣ) = 0 := by
  rw [piHyperplaneSum, mul_charIdempotent_one, augmentation_piTensor,
    Finset.prod_eq_zero (Finset.mem_univ i) (augmentation_hyperplaneSum_eq_zero hl hψ), zero_smul]

/-- **Hyperplane sums kill `e_1`, over fields**, once some `l i ≠ 0` has `ψ i ≠ 1`. -/
theorem piHyperplaneSum_mul_charIdempotent_one_eq_zero_of_ne_zero [IsDomain O]
    [∀ i, Field (K i)] [Fintype (∀ i, GL r (K i))] (ψ : ∀ i, (K i)ˣ →* Oˣ) (l : ∀ i, r → K i)
    {i : ι} (hl : l i ≠ 0) (hψ : ψ i ≠ 1) :
    piHyperplaneSum ψ l * charIdempotent (1 : (∀ j, GL r (K j)) →* Oˣ) = 0 := by
  rw [piHyperplaneSum, mul_charIdempotent_one, augmentation_piTensor, Finset.prod_eq_zero
    (Finset.mem_univ i) (augmentation_hyperplaneSum_eq_zero_of_ne_zero hl hψ), zero_smul]

end TauCeti

namespace Representation

open TauCeti

/-- The products of hyperplane sums with at least one nonzero row annihilate `v` exactly when
at each place the weighted sum of the actions of the fixing subgroup at any nonzero row
annihilates `v`. In the one-place sum, a matrix acts through its inclusion in that coordinate. -/
theorem forall_asAlgebraHom_piHyperplaneSum_apply_eq_zero_iff
    {ι O r V : Type*} [Fintype ι] [DecidableEq ι] [CommRing O] [Fintype r] [DecidableEq r]
    {K : ι → Type*} [∀ i, CommRing (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    [AddCommMonoid V] [Module O V] (ρ : Representation O (∀ i, GL r (K i)) V)
    (ψ : ∀ i, (K i)ˣ →* Oˣ) (v : V) :
    (∀ i (l : ∀ j, r → K j), l i ≠ 0 → ρ.asAlgebraHom (piHyperplaneSum ψ l) v = 0) ↔
      ∀ i (l : r → K i), l ≠ 0 → ∑ s : hyperplaneFixingSubgroup l,
        (((ψ i (_root_.Matrix.GeneralLinearGroup.det (s : GL r (K i))))⁻¹ : Oˣ) : O) •
          ρ (Pi.mulSingle i (s : GL r (K i))) v = 0 := by
  have hlocal (i : ι) (l : r → K i) :
      asAlgebraHom (ρ.comp (MonoidHom.mulSingle (fun j ↦ GL r (K j)) i))
        (hyperplaneSum (ψ i) l) v = ∑ s : hyperplaneFixingSubgroup l,
          (((ψ i (_root_.Matrix.GeneralLinearGroup.det (s : GL r (K i))))⁻¹ : Oˣ) : O) •
            ρ (Pi.mulSingle i (s : GL r (K i))) v := by
    simp only [hyperplaneSum_def, asAlgebraHom_subgroupCharSum_apply, MonoidHom.comp_apply,
      Units.coeHom_apply, inv_apply, MonoidHom.mulSingle_apply]
  constructor
  · intro h i l hl
    let rows : ∀ j, r → K j := Pi.single i l
    have hsingle : (fun j ↦ hyperplaneSum (ψ j) (rows j)) =
        Pi.mulSingle i (hyperplaneSum (ψ i) l) := by
      funext j
      simpa only [rows, Pi.single, Pi.mulSingle, Pi.zero_apply, hyperplaneSum_zero,
        Pi.one_def] using (Function.apply_update (fun k (t : r → K k) ↦ hyperplaneSum (ψ k) t)
          (0 : ∀ k, r → K k) i l j)
    have h' := h i rows (by simpa [rows] using hl)
    rwa [piHyperplaneSum_def, hsingle, asAlgebraHom_piTensor_mulSingle, hlocal] at h'
  · intro h i l hl
    rw [piHyperplaneSum_def]
    apply ρ.asAlgebraHom_piTensor_apply_eq_zero i
    rw [hlocal]
    exact h i (l i) hl

/-- **Hyperplane sums kill the image of `e_1`** in any representation, over fields, once some
`l i ≠ 0` has `ψ i ≠ 1`. -/
theorem asAlgebraHom_piHyperplaneSum_apply_eq_zero_of_mem_range_charIdempotent_one
    {ι O r V : Type*} [Fintype ι] [CommRing O] [IsDomain O] [Fintype r] [DecidableEq r]
    {K : ι → Type*} [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    [Fintype (∀ i, GL r (K i))] [AddCommMonoid V] [Module O V]
    (ρ : Representation O (∀ i, GL r (K i)) V) (ψ : ∀ i, (K i)ˣ →* Oˣ) (l : ∀ i, r → K i) {i : ι}
    (hl : l i ≠ 0) (hψ : ψ i ≠ 1) {v : V}
    (hv : v ∈ LinearMap.range (ρ.asAlgebraHom (charIdempotent (1 : (∀ j, GL r (K j)) →* Oˣ)))) :
    ρ.asAlgebraHom (piHyperplaneSum ψ l) v = 0 := by
  obtain ⟨z, rfl⟩ := hv
  rw [← mul_apply_eq_comp, ← map_mul,
    piHyperplaneSum_mul_charIdempotent_one_eq_zero_of_ne_zero ψ l hl hψ, map_zero,
    LinearMap.zero_apply]

end Representation
