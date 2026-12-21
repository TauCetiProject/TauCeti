/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Tactic.Ring
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Descent

/-!
# Base-change descent and splitting-character identities

Let `q : G →ₜ* U` be a continuous quotient homomorphism between topological groups (in the
CM-field application, `y ↦ y / ȳ` from the ideles `(𝔸 E)ˣ` onto the norm-one ideles
`unitary (𝔸 E)`), and let `P_G ⊆ G`, `P_U ⊆ U` be subsets satisfying `P_U ⊆ q '' P_G` (in the
CM-field application, principal ideles and Hilbert's Theorem 90). Building on
`ContinuousMonoidHom.liftOfIsQuotientMap`, this file proves:

* `ContinuousMonoidHom.exists_comp_eq_of_ker_le`: a continuous homomorphism `ξ : G →ₜ* C` trivial
  on `ker q` and on `P_G` descends to a continuous homomorphism `ν : U →ₜ* C` with `ν.comp q = ξ`
  that is trivial on `P_U`.
* `ContinuousMonoidHom.existsUnique_comp_eq_iff`: under `Topology.IsQuotientMap q`,
  `P_U ⊆ q '' P_G`, and `∀ y ∈ P_G, ξ y = 1`, there exists a unique `ν : U →ₜ* C` with
  `ν.comp q = ξ` and `∀ u ∈ P_U, ν u = 1` if and only if `ξ` is trivial on `ker q`.
* `ContinuousMonoidHom.existsUnique_comp_mul_zpow_neg_eq_iff`: given a fixed character
  `υ : G →ₜ* C` trivial on `P_G` and of order at most `2` on `ker q`, a character `χ : G →ₜ* C`
  trivial on `P_G` agrees with `υ ^ k` on `ker q` (for `k : ℤ`) if and only if there is a unique
  `ν : U →ₜ* C` trivial on `P_U` with `ν.comp q * υ ^ (-k) = χ`.
* `ContinuousMonoidHom.compRightHom`, `ContinuousMonoidHom.compRightHom_apply`: precomposition
  with `q : G →ₜ* U` as a monoid homomorphism `(U →ₜ* C) →* (G →ₜ* C)`.
* `ContinuousMonoidHom.comp_mul_zpow_neg_add`,
  `ContinuousMonoidHom.comp_inv_mul_zpow_mul_zpow_neg`,
  `ContinuousMonoidHom.comp_mul_zpow_add_two_mul`,
  `ContinuousMonoidHom.comp_pow_mul_zpow_neg_add`,
  `ContinuousMonoidHom.comp_mul_pow_div_two_mul_zpow_neg`,
  `ContinuousMonoidHom.inv_comp_inv_mul_pow_div_two_mul_zpow_neg`: the algebraic identities for
  rank-`k` splitting characters `ν.comp q * υ ^ (-k)` under products, inverses, hyperbolic shifts
  `k ↦ k + 2l`, signatures `nPos - nNeg`, and parity twists `ν * upsilonU1 ^ (n / 2)`.

## Provenance

Adapted from `New.HeckeChar.exists_baseChange_eq`, `New.HeckeChar.exists_baseChange_iff`,
`New.HeckeChar.isSplitting_iff`, `New.AutChar.spaceChar_mul`,
`New.AutChar.spaceChar_inv_mul_upsilonU1_pow`, `New.AutChar.spaceChar_add_two_mul`,
`New.AutChar.spaceChar_stdChar`, `New.AutChar.spaceChar_rankTwist_eq_ite`, and
`New.AutChar.inv_spaceChar_rankTwist_inv` in
`grh/src/Lib/ClassField/HeckeCharacter/SplittingCharacters.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from CM-field idele class characters and
`Circle` to arbitrary topological groups/monoids `G`, `U`, `C`, an arbitrary quotient
homomorphism `q : G →ₜ* U`, and integer ranks `k, l : ℤ`.
-/

public section

namespace ContinuousMonoidHom

section Descent

variable {G U C : Type*} [Group G] [TopologicalSpace G]
  [Group U] [TopologicalSpace U] [Monoid C] [TopologicalSpace C]

/-- **Base-change descent along a quotient homomorphism.** If `q : G →ₜ* U` is a quotient map,
`P_U ⊆ q '' P_G`, and `ξ : G →ₜ* C` is trivial on `ker q` and on `P_G`, then `ξ` factors through
`q` via a continuous homomorphism `ν : U →ₜ* C` that is trivial on `P_U`. -/
theorem exists_comp_eq_of_ker_le {q : G →ₜ* U} (hq : Topology.IsQuotientMap q)
    {P_G : Set G} {P_U : Set U} (hP : P_U ⊆ q '' P_G)
    {ξ : G →ₜ* C} (hker : ∀ x : G, q x = 1 → ξ x = 1) (hξP : ∀ y ∈ P_G, ξ y = 1) :
    ∃ ν : U →ₜ* C, ν.comp q = ξ ∧ ∀ u ∈ P_U, ν u = 1 := by
  have hker' : (q : G →* U).ker ≤ (ξ : G →* C).ker := fun x hx ↦ hker x hx
  refine ⟨liftOfIsQuotientMap q hq ξ hker', liftOfIsQuotientMap_comp q hq ξ hker', ?_⟩
  intro u hu
  obtain ⟨y, hyP, rfl⟩ := hP hu
  rw [liftOfIsQuotientMap_comp_apply, hξP y hyP]

/-- **Uniqueness and characterization of base-change characters.** Under a quotient homomorphism
`q : G →ₜ* U` with `P_U ⊆ q '' P_G`, a continuous homomorphism `ξ : G →ₜ* C` trivial on `P_G`
factors uniquely through `q` via a continuous homomorphism trivial on `P_U` if and only if `ξ` is
trivial on `ker q`. -/
theorem existsUnique_comp_eq_iff {q : G →ₜ* U} (hq : Topology.IsQuotientMap q)
    {P_G : Set G} {P_U : Set U} (hP : P_U ⊆ q '' P_G)
    {ξ : G →ₜ* C} (hξP : ∀ y ∈ P_G, ξ y = 1) :
    (∃! ν : U →ₜ* C, ν.comp q = ξ ∧ ∀ u ∈ P_U, ν u = 1) ↔
      ∀ x : G, q x = 1 → ξ x = 1 := by
  constructor
  · rintro ⟨ν, ⟨rfl, -⟩, -⟩ x hx
    simp [hx]
  · intro hker
    have hker' : (q : G →* U).ker ≤ (ξ : G →* C).ker := fun x hx ↦ hker x hx
    obtain ⟨ν, hν_comp, hνP⟩ := exists_comp_eq_of_ker_le hq hP hker hξP
    refine ⟨ν, ⟨hν_comp, hνP⟩, fun ν' ⟨hν'_comp, _⟩ ↦ ?_⟩
    exact (liftOfIsQuotientMap_unique q hq ξ hker' ν' hν'_comp).trans
      (liftOfIsQuotientMap_unique q hq ξ hker' ν hν_comp).symm

end Descent

section SplittingDescent

variable {G U C : Type*} [Group G] [TopologicalSpace G]
  [Group U] [TopologicalSpace U] [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C]

/-- **Parametrization of splitting characters of integer rank `k`.** Let `q : G →ₜ* U` be a
quotient homomorphism with `P_U ⊆ q '' P_G`, and let `υ : G →ₜ* C` be a continuous character
trivial on `P_G` and of order at most `2` on `ker q` (`∀ x, q x = 1 → (υ x)⁻¹ = υ x`). Then a
continuous character `χ : G →ₜ* C` trivial on `P_G` satisfies `χ x = υ x ^ k` on `ker q` if and
only if there exists a unique `ν : U →ₜ* C` trivial on `P_U` such that `ν.comp q * υ ^ (-k) = χ`.
-/
theorem existsUnique_comp_mul_zpow_neg_eq_iff {q : G →ₜ* U} (hq : Topology.IsQuotientMap q)
    {P_G : Set G} {P_U : Set U} (hP : P_U ⊆ q '' P_G)
    {υ : G →ₜ* C} (hυP : ∀ y ∈ P_G, υ y = 1) (hυ_sq : ∀ x : G, q x = 1 → (υ x)⁻¹ = υ x)
    {χ : G →ₜ* C} (hχP : ∀ y ∈ P_G, χ y = 1) (k : ℤ) :
    (∀ x : G, q x = 1 → χ x = υ x ^ k) ↔
      ∃! ν : U →ₜ* C, ν.comp q * υ ^ (-k) = χ ∧ ∀ u ∈ P_U, ν u = 1 := by
  have hP_prod : ∀ y ∈ P_G, (χ * υ ^ k) y = 1 := fun y hy ↦ by
    rw [mul_apply, zpow_apply, hχP y hy, hυP y hy, one_zpow, one_mul]
  have hequiv : (∃! ν : U →ₜ* C, ν.comp q * υ ^ (-k) = χ ∧ ∀ u ∈ P_U, ν u = 1) ↔
      ∃! ν : U →ₜ* C, ν.comp q = χ * υ ^ k ∧ ∀ u ∈ P_U, ν u = 1 := by
    refine existsUnique_congr fun ν ↦ and_congr_left fun _ ↦ ?_
    rw [zpow_neg, mul_inv_eq_iff_eq_mul]
  rw [hequiv, existsUnique_comp_eq_iff hq hP hP_prod]
  refine forall₂_congr fun x hx ↦ ?_
  have hυ_inv : (υ x)⁻¹ ^ k = υ x ^ k := by rw [hυ_sq x hx]
  rw [mul_apply, zpow_apply, mul_eq_one_iff_eq_inv, ← inv_zpow, hυ_inv]

end SplittingDescent

section SplittingAlgebra

variable {G U C : Type*} [Monoid G] [TopologicalSpace G]
  [Monoid U] [TopologicalSpace U] [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C]

/-- Precomposition with `q : G →ₜ* U` as a monoid homomorphism `(U →ₜ* C) →* (G →ₜ* C)`. -/
def compRightHom (q : G →ₜ* U) : (U →ₜ* C) →* (G →ₜ* C) :=
  MonoidHom.mk' (fun f ↦ f.comp q) fun _ _ ↦ by ext; rfl

@[simp]
theorem compRightHom_apply (q : G →ₜ* U) (f : U →ₜ* C) : compRightHom q f = f.comp q := by
  rfl

/-- Product rule for splitting characters: multiplying `ν` at rank `k` and `ν'` at rank `l` yields
`ν * ν'` at rank `k + l`. -/
theorem comp_mul_zpow_neg_add (q : G →ₜ* U) (υ : G →ₜ* C) (ν ν' : U →ₜ* C) (k l : ℤ) :
    (ν * ν').comp q * υ ^ (-(k + l)) = (ν.comp q * υ ^ (-k)) * (ν'.comp q * υ ^ (-l)) := by
  rw [← compRightHom_apply q, map_mul, compRightHom_apply, compRightHom_apply, neg_add, zpow_add]
  ac_rfl

/-- Inversion rule for splitting characters: if `upsilonU1.comp q = υ ^ (2 : ℤ)`, then replacing
`ν` by `ν⁻¹ * upsilonU1 ^ k` inverts the rank-`k` splitting character `ν.comp q * υ ^ (-k)`. -/
theorem comp_inv_mul_zpow_mul_zpow_neg {q : G →ₜ* U} {υ : G →ₜ* C} {upsilonU1 : U →ₜ* C}
    (hυ1 : upsilonU1.comp q = υ ^ (2 : ℤ)) (ν : U →ₜ* C) (k : ℤ) :
    (ν⁻¹ * upsilonU1 ^ k).comp q * υ ^ (-k) = (ν.comp q * υ ^ (-k))⁻¹ := by
  rw [← compRightHom_apply q, map_mul, map_inv, map_zpow, compRightHom_apply, compRightHom_apply,
    hυ1, ← zpow_mul, mul_assoc, ← zpow_add]
  have hexp : (2 : ℤ) * k + -k = k := by ring
  rw [hexp, mul_inv, zpow_neg, inv_inv]

/-- Hyperbolic-plane shift rule: if `upsilonU1.comp q = υ ^ (2 : ℤ)`, raising the rank by `2 * l`
while multiplying `ν` by `upsilonU1 ^ l` preserves the splitting character. -/
theorem comp_mul_zpow_add_two_mul {q : G →ₜ* U} {υ : G →ₜ* C} {upsilonU1 : U →ₜ* C}
    (hυ1 : upsilonU1.comp q = υ ^ (2 : ℤ)) (ν : U →ₜ* C) (k l : ℤ) :
    (ν * upsilonU1 ^ l).comp q * υ ^ (-(k + 2 * l)) = ν.comp q * υ ^ (-k) := by
  rw [← compRightHom_apply q, map_mul, map_zpow, compRightHom_apply, compRightHom_apply, hυ1,
    ← zpow_mul, mul_assoc, ← zpow_add]
  have hexp : (2 : ℤ) * l + -(k + 2 * l) = -k := by ring
  rw [hexp]

/-- Signature formula for standard characters: if `upsilonU1.comp q = υ ^ (2 : ℤ)`, then for any
`nPos, nNeg : ℕ`,
`(upsilonU1 ^ nNeg).comp q * υ ^ (-((nPos + nNeg : ℕ) : ℤ)) = υ ^ (-((nPos : ℤ) - nNeg))`. -/
theorem comp_pow_mul_zpow_neg_add {q : G →ₜ* U} {υ : G →ₜ* C} {upsilonU1 : U →ₜ* C}
    (hυ1 : upsilonU1.comp q = υ ^ (2 : ℤ)) (nPos nNeg : ℕ) :
    (upsilonU1 ^ nNeg).comp q * υ ^ (-((nPos + nNeg : ℕ) : ℤ)) = υ ^ (-((nPos : ℤ) - nNeg)) := by
  rw [← compRightHom_apply q, map_pow, compRightHom_apply, hυ1, ← zpow_natCast (υ ^ (2 : ℤ)) nNeg,
    ← zpow_mul, ← zpow_add]
  congr 1
  push_cast
  ring

/-- Parity twist formula: if `upsilonU1.comp q = υ ^ (2 : ℤ)`, then for `n : ℕ`,
`(ν * upsilonU1 ^ (n / 2)).comp q * υ ^ (-(n : ℤ))` equals `ν.comp q` when `n` is even and
`ν.comp q * υ⁻¹` when `n` is odd. -/
theorem comp_mul_pow_div_two_mul_zpow_neg {q : G →ₜ* U} {υ : G →ₜ* C} {upsilonU1 : U →ₜ* C}
    (hυ1 : upsilonU1.comp q = υ ^ (2 : ℤ)) (ν : U →ₜ* C) (n : ℕ) :
    (ν * upsilonU1 ^ (n / 2)).comp q * υ ^ (-(n : ℤ)) =
      if Even n then ν.comp q else ν.comp q * υ⁻¹ := by
  have hmod : (ν * upsilonU1 ^ (n / 2)).comp q * υ ^ (-(n : ℤ)) =
      ν.comp q * υ ^ (-((n % 2 : ℕ) : ℤ)) := by
    have hn : ((n : ℤ)) = (n % 2 : ℕ) + 2 * (n / 2 : ℕ) := by
      exact_mod_cast (Nat.mod_add_div n 2).symm
    rw [hn, ← zpow_natCast upsilonU1 (n / 2)]
    exact comp_mul_zpow_add_two_mul hυ1 ν (n % 2 : ℕ) (n / 2 : ℕ)
  rw [hmod]
  split_ifs with hn
  · rw [Nat.even_iff.mp hn]
    simp
  · rw [Nat.not_even_iff.mp hn]
    simp

/-- Inverse parity twist formula: if `upsilonU1.comp q = υ ^ (2 : ℤ)`, then for `n : ℕ`,
`((ν⁻¹ * upsilonU1 ^ (n / 2)).comp q * υ ^ (-(n : ℤ)))⁻¹` equals `ν.comp q` when `n` is even and
`ν.comp q * υ` when `n` is odd. -/
theorem inv_comp_inv_mul_pow_div_two_mul_zpow_neg {q : G →ₜ* U} {υ : G →ₜ* C}
    {upsilonU1 : U →ₜ* C} (hυ1 : upsilonU1.comp q = υ ^ (2 : ℤ)) (ν : U →ₜ* C) (n : ℕ) :
    ((ν⁻¹ * upsilonU1 ^ (n / 2)).comp q * υ ^ (-(n : ℤ)))⁻¹ =
      if Even n then ν.comp q else ν.comp q * υ := by
  rw [comp_mul_pow_div_two_mul_zpow_neg hυ1 ν⁻¹ n]
  split_ifs
  · ext x
    simp
  · ext x
    simp [mul_comm]

end SplittingAlgebra

end ContinuousMonoidHom
