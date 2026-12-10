/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.MapDomain
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.HyperplaneSubgroup
public import TauCeti.RepresentationTheory.GroupAlgebra.CharIdempotent

/-!
# Determinant-weighted hyperplane sums

For a finite commutative ring `K`, a row `l : r → K` and `ψ : Kˣ →* Oˣ`, the matrices `s = 1 + v l`
of `GL_r(K)` fix `{x | l ⬝ᵥ x = 0}` and form `hyperplaneFixingSubgroup l`. Every element acts on the
averaging idempotent `e_1` by its augmentation (`TauCeti.mul_charIdempotent_one`), so a product of
hyperplane sums kills `e_1` as soon as the augmentation of one factor vanishes.

## Main definitions

* `TauCeti.hyperplaneSum ψ l`: the sum `∑_s ψ(det s)⁻¹ s` of `O[GL_r(K)]` over that subgroup.
* `TauCeti.piHyperplaneSum ψ l`: the product of those of `(ψ i, l i)` in `O[∏_i GL_r(K i)]`.
  Its coefficient at a tuple is the product of the coordinate coefficients
  (`TauCeti.piHyperplaneSum_coeff`).

## Main results

* `TauCeti.augmentation_hyperplaneSum_eq_zero`: over a domain `O`, the augmentation vanishes for a
  unimodular row and a nontrivial character; the product's augmentation is the product.
* `TauCeti.piHyperplaneSum_mul_charIdempotent_one_eq_zero` (`..._of_ne_zero` over fields): the
  product kills `e_1` once one row is unimodular (nonzero) with a nontrivial character.

## Provenance

* Adapted from `New.DescentPair.HyperplaneSumsAnnihilate` (`New/OneLift/FalseLifts/BottomOfTower`)
  and `New.Rows.hyperplaneSum_apply_eq_zero_of_rank_one` (`.../PeriodsOfFalseLifts`) of `grh-lean`
  (https://github.com/lsernau/grh-lean, `72fead1`), from `GL_1` over fields to `GL_r` over rings.
* Ports the approach of @sqrt-of-2,
  [Tau Ceti PR #50619](https://github.com/TauCetiProject/TauCeti/pull/50619).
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

variable {ι O r : Type*} [Fintype ι] [DecidableEq ι] [CommRing O] [Fintype r] [DecidableEq r]
  {K : ι → Type*} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]

omit [Fintype ι] in
/-- The pushed-forward hyperplane sums at distinct places commute. -/
theorem pairwise_commute_mapDomain_hyperplaneSum [∀ i, CommRing (K i)]
    (ψ : ∀ i, (K i)ˣ →* Oˣ) (l : ∀ i, r → K i) :
    Pairwise (Function.onFun Commute fun i ↦ mapDomainRingHom O
      (MonoidHom.mulSingle (fun i ↦ GL r (K i)) i) (hyperplaneSum (ψ i) (l i))) := by
  intro i j hij
  simpa [Function.onFun] using mapDomain_commute_mapDomain
    (Pi.mulSingle_commute (f := fun i ↦ GL r (K i)) hij)
    (hyperplaneSum (ψ i) (l i)) (hyperplaneSum (ψ j) (l j))

/-- The product over `i` of the hyperplane sums of `(ψ i, l i)`, pushed to `O[∏_i GL_r(K i)]`
along `Pi.mulSingle`, where they commute. -/
noncomputable def piHyperplaneSum [∀ i, CommRing (K i)] (ψ : ∀ i, (K i)ˣ →* Oˣ)
    (l : ∀ i, r → K i) : MonoidAlgebra O (∀ i, GL r (K i)) :=
  Finset.univ.noncommProd (fun i ↦ mapDomainRingHom O
      (MonoidHom.mulSingle (fun i ↦ GL r (K i)) i) (hyperplaneSum (ψ i) (l i)))
    ((pairwise_commute_mapDomain_hyperplaneSum ψ l).set_pairwise _)

/-- `piHyperplaneSum ψ l` is the product of the pushed-forward hyperplane sums. -/
theorem piHyperplaneSum_def [∀ i, CommRing (K i)] (ψ : ∀ i, (K i)ˣ →* Oˣ) (l : ∀ i, r → K i) :
    piHyperplaneSum ψ l = Finset.univ.noncommProd _
      ((pairwise_commute_mapDomain_hyperplaneSum ψ l).set_pairwise _) :=
  (rfl)

/-- The coefficient of `piHyperplaneSum ψ l` at a tuple of matrices is the product of the
coefficients of the factors. -/
@[simp]
theorem piHyperplaneSum_coeff [∀ i, CommRing (K i)] (ψ : ∀ i, (K i)ˣ →* Oˣ) (l : ∀ i, r → K i)
    (g : ∀ i, GL r (K i)) :
    (piHyperplaneSum ψ l).coeff g = ∏ i, (hyperplaneSum (ψ i) (l i)).coeff (g i) := by
  have := MonoidAlgebra.coeff_noncommProd_mapDomain_mulSingle Finset.univ
    (fun i ↦ hyperplaneSum (ψ i) (l i))
    ((pairwise_commute_mapDomain_hyperplaneSum ψ l).set_pairwise _) g
  simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff, implies_true,
    ite_true] at this
  exact this

/-- The augmentation of `piHyperplaneSum ψ l` is the product of the factors' augmentations. -/
@[simp]
theorem augmentation_piHyperplaneSum [∀ i, CommRing (K i)] (ψ : ∀ i, (K i)ˣ →* Oˣ)
    (l : ∀ i, r → K i) :
    augmentation O _ (piHyperplaneSum ψ l) =
      ∏ i, augmentation O (GL r (K i)) (hyperplaneSum (ψ i) (l i)) := by
  rw [piHyperplaneSum, Finset.map_noncommProd, Finset.noncommProd_eq_prod]
  exact Finset.prod_congr rfl fun i _ ↦
    RingHom.congr_fun
      (augmentation_comp_mapDomainRingHom O (MonoidHom.mulSingle (fun i ↦ GL r (K i)) i)) _

/-- **Hyperplane sums kill the averaging idempotent.** If `l i` is unimodular and `ψ i` is
nontrivial, then `piHyperplaneSum ψ l` kills the averaging idempotent `e_1` of `∏_j GL_r(K j)`. -/
theorem piHyperplaneSum_mul_charIdempotent_one_eq_zero [IsDomain O] [∀ i, CommRing (K i)]
    (ψ : ∀ i, (K i)ˣ →* Oˣ) (l : ∀ i, r → K i) {i : ι}
    (hl : ∃ w : r → K i, l i ⬝ᵥ w = 1) (hψ : ψ i ≠ 1) :
    piHyperplaneSum ψ l * charIdempotent (1 : (∀ j, GL r (K j)) →* Oˣ) = 0 := by
  rw [mul_charIdempotent_one, augmentation_piHyperplaneSum,
    Finset.prod_eq_zero (Finset.mem_univ i) (augmentation_hyperplaneSum_eq_zero hl hψ), zero_smul]

/-- **Hyperplane sums kill `e_1`, over fields**, once some `l i ≠ 0` has `ψ i ≠ 1`. -/
theorem piHyperplaneSum_mul_charIdempotent_one_eq_zero_of_ne_zero [IsDomain O]
    [∀ i, Field (K i)] (ψ : ∀ i, (K i)ˣ →* Oˣ) (l : ∀ i, r → K i) {i : ι} (hl : l i ≠ 0)
    (hψ : ψ i ≠ 1) :
    piHyperplaneSum ψ l * charIdempotent (1 : (∀ j, GL r (K j)) →* Oˣ) = 0 := by
  rw [mul_charIdempotent_one, augmentation_piHyperplaneSum, Finset.prod_eq_zero
    (Finset.mem_univ i) (augmentation_hyperplaneSum_eq_zero_of_ne_zero hl hψ), zero_smul]

end TauCeti
