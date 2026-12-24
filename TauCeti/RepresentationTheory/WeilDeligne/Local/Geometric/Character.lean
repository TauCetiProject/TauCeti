/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Character
public import TauCeti.RepresentationTheory.WeilDeligne.Local.Geometric.Induction

import TauCeti.NumberTheory.WeilNumber.Twist

/-!
# Geometric characters of the multiplicative group of a local field

Let `L/K` be a finite extension of nonarchimedean local fields with residue fields of cardinalities
`q_K` and `q_L = q_K ^ f`. Let `χ : Lˣ → Eˣ` be the smooth character attached by local class field
theory to a smooth character `ψ` of the Weil group `W_L`
(`TauCeti.ClassFieldTheory.artinCharacter`), with values in a field `E` of characteristic zero.
Regarded as a character of the `K`-points of the torus `Res_{L/K} 𝔾ₘ`, its parameter is described
by the representation of `W_K` induced from `ψ`. This file proves the criterion of Ciubotaru and
Harris for `χ` to be geometric:

* the induced representation is geometric relative to `q_K` exactly when `χ(ϖ)` is a Weil
  `q_L`-number of some integer weight, for one uniformizer `ϖ` of `L`
  (`TauCeti.ClassFieldTheory.isGeometric_coind_ofLinearCharacter_iff`), and its weights at a
  Frobenius lift are then all equal to that weight
  (`TauCeti.ClassFieldTheory.weightMultiset_coind_ofLinearCharacter`);
* in terms of `q_K`, the value `χ(ϖ)` has to be a Weil `q_K`-number whose weight is divisible by the
  residue degree `f` (`TauCeti.ClassFieldTheory.isGeometric_coind_ofLinearCharacter_iff_dvd`);
* the values of `χ` on the units of `𝒪[L]` are roots of unity, so they are Weil numbers of weight
  `0` and impose no condition
  (`TauCeti.ClassFieldTheory.isWeilNumber_artinCharacter_of_normalizedValuation_eq_one`).

For `L = K`, the character `χ` is geometric exactly when all its values are Weil `q_K`-numbers
(`TauCeti.ClassFieldTheory.isGeometric_ofLinearCharacter_iff_forall_artinCharacter`). This
all-values condition relative to `q_K` is not sufficient when `f ≠ 1`: if `χ` is unramified with
`χ(ϖ) ^ 2 = q_K`, all its values are Weil `q_K`-numbers of integer weights, but the weights of the
induced representation are `1 / f`
(`TauCeti.ClassFieldTheory.exists_forall_isWeilNumber_and_not_isGeometric_coind`).

The Artin map used here sends a uniformizer to an element of degree `1`, an arithmetic Frobenius
lift. With geometric Frobenius lifts instead, `ψ` is replaced by `ψ⁻¹` and all weights change sign,
which does not affect geometricity.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §3.2, Proposition 3.10(2) and its proof.
-/

public section

open Module Representation
open _root_.ValuativeRel

namespace TauCeti.ClassFieldTheory

/-- The one-dimensional representation of a character with open kernel has open kernel. -/
private theorem isOpen_ker_ofLinearCharacter {G E : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [Field E] (ψ : openKerHom G Eˣ) :
    IsOpen ((ofLinearCharacter ψ.val).ker : Set G) := by
  rw [ker_ofLinearCharacter]
  exact mem_openKerHom.mp ψ.property

section Character

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {E : Type*} [Field E] [Algebra ℚ E] {q : ℝ} (ψ : openKerHom (WeilGroup K) Eˣ)

/-- The values of a smooth character of `Kˣ` on the units of `𝒪[K]` are Weil numbers of weight `0`,
since they are roots of unity. -/
theorem isWeilNumber_artinCharacter_of_normalizedValuation_eq_one (hq : 1 < q) {u : Kˣ}
    (hu : normalizedValuation K u = 1) : IsWeilNumber q 0 ((artinCharacter ψ).val u : E) := by
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_artinCharacter_apply ψ hu)
  exact isWeilNumber_of_pow_eq_one hq hn.ne' (by rw [← Units.val_pow_eq_pow_val, h, Units.val_one])

/-- **Geometric characters of `Kˣ`.** The character `ψ` of the Weil group is geometric relative to
`q` exactly when all values of the attached character of `Kˣ` are Weil `q`-numbers of integer
weights. -/
theorem isGeometric_ofLinearCharacter_iff_forall_artinCharacter :
    (ofLinearCharacter ψ.val).IsGeometric q ↔
      ∀ x, ∃ n : ℤ, IsWeilNumber q n ((artinCharacter ψ).val x : E) := by
  rw [isGeometric_ofLinearCharacter_iff]
  refine ⟨fun h x ↦ ?_, fun h w ↦ ?_⟩
  · obtain ⟨w, -, hw⟩ := exists_weilDegree_eq_and_artinCharacter_apply_eq ψ x
    exact hw ▸ h w
  · obtain ⟨x, hx⟩ := surjective_weilArtinMap K w
    exact artinCharacter_apply_of_mk_eq ψ hx.symm ▸ h x

/-- **Geometricity is tested on one uniformizer.** The character `ψ` of the Weil group is geometric
relative to `q` exactly when the attached character of `Kˣ` takes at a uniformizer `ϖ` a value which
is a Weil `q`-number of some integer weight. -/
theorem isGeometric_ofLinearCharacter_iff_artinCharacter {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) :
    (ofLinearCharacter ψ.val).IsGeometric q ↔
      ∃ n : ℤ, IsWeilNumber q n ((artinCharacter ψ).val ϖ : E) := by
  obtain ⟨Φ, hdeg, hΦ⟩ := exists_weilDegree_eq_and_artinCharacter_apply_eq ψ ϖ
  rw [hΦ, ← isMixed_ofLinearCharacter_apply_iff]
  exact isGeometric_iff_isMixed_apply
    (finite_image_ker_weilDegree _ (isOpen_ker_ofLinearCharacter ψ))
    (range_weilDegree_eq_zpowers (by simp [hdeg, (isUniformizer_def ϖ).mp hϖ]))

end Character

section Induction

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
  (ι : L →ₐ[K] SeparableClosure K) {E : Type*} [Field E] [Algebra ℚ E]
  (ψ : openKerHom (WeilGroup L) Eˣ) {ϖ : Lˣ}

/-- **Geometric characters of `Res_{L/K} 𝔾ₘ`.** Let `χ` be the character of `Lˣ` attached to a
character `ψ` of `W_L`, and let `ϖ` be a uniformizer of `L`. The representation of `W_K` induced
from `ψ` is geometric relative to `q_K` exactly when `χ(ϖ)` is a Weil `q_L`-number of some integer
weight. -/
theorem isGeometric_coind_ofLinearCharacter_iff (hϖ : IsUniformizer L ϖ) :
    (Representation.coind (weilTransfer K L ι) (ofLinearCharacter ψ.val)).IsGeometric
        (Nat.card 𝓀[K]) ↔
      ∃ n : ℤ, IsWeilNumber (Nat.card 𝓀[L]) n ((artinCharacter ψ).val ϖ : E) := by
  rw [isGeometric_coind_weilTransfer_iff ι (isOpen_ker_ofLinearCharacter ψ),
    isGeometric_ofLinearCharacter_iff_artinCharacter ψ hϖ]

/-- In terms of `q_K`, the representation of `W_K` induced from `ψ` is geometric exactly when `χ(ϖ)`
is a Weil `q_K`-number of an integer weight divisible by the residue degree of `L/K`. -/
theorem isGeometric_coind_ofLinearCharacter_iff_dvd (hϖ : IsUniformizer L ϖ) :
    (Representation.coind (weilTransfer K L ι) (ofLinearCharacter ψ.val)).IsGeometric
        (Nat.card 𝓀[K]) ↔
      ∃ n : ℤ, (inertiaDegree K L : ℤ) ∣ n ∧
        IsWeilNumber (Nat.card 𝓀[K]) n ((artinCharacter ψ).val ϖ : E) := by
  rw [isGeometric_coind_ofLinearCharacter_iff ι ψ hϖ, natCard_residueField K L, Nat.cast_pow]
  simp only [isWeilNumber_pow_left_iff inertiaDegree_pos.ne' (Nat.cast_nonneg _), Dvd.dvd]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨_, ⟨n, rfl⟩, hn⟩, fun ⟨_, ⟨n, rfl⟩, hn⟩ ↦ ⟨n, hn⟩⟩

/-- **The weights of the induced parameter.** If `χ(ϖ)` is a Weil `q_L`-number of weight `n`, then
all `[L : K]` weights of the representation of `W_K` induced from `ψ`, at an element of degree `1`
and relative to `q_K`, are equal to `n`. -/
theorem weightMultiset_coind_ofLinearCharacter (hϖ : IsUniformizer L ϖ) {n : ℤ}
    (hn : IsWeilNumber (Nat.card 𝓀[L]) n ((artinCharacter ψ).val ϖ : E)) {w : WeilGroup K}
    (hw : weilDegree K w = .ofAdd 1) :
    weightMultiset (Nat.card 𝓀[K])
        (Representation.coind (weilTransfer K L ι) (ofLinearCharacter ψ.val) w) =
      Multiset.replicate (finrank K L) n := by
  obtain ⟨Φ, hdeg, hΦ⟩ := exists_weilDegree_eq_and_artinCharacter_apply_eq ψ ϖ
  have hpure : IsPure (Nat.card 𝓀[L]) n (ofLinearCharacter ψ.val Φ) := by
    rwa [ofLinearCharacter_eq_smul_one, isPure_smul_one_iff, ← hΦ]
  rw [weightMultiset_coind_weilTransfer_apply ι (isOpen_ker_ofLinearCharacter ψ)
    (hw.trans (hdeg.trans ((isUniformizer_def ϖ).mp hϖ)).symm), hpure.weightMultiset_eq,
    finrank_self, Multiset.replicate_one, Multiset.nsmul_singleton]

/-- **The base `q_L` is necessary.** If the residue degree of `L/K` is not `1` and `q_K` has a
square root in `E`, there is a smooth character of `Lˣ` all of whose values are Weil `q_K`-numbers
of integer weights, but for which the induced representation of `W_K` is not geometric. -/
theorem exists_forall_isWeilNumber_and_not_isGeometric_coind (hE : IsSquare (Nat.card 𝓀[K] : E))
    (hf : inertiaDegree K L ≠ 1) :
    ∃ ψ : openKerHom (WeilGroup L) Eˣ,
      (∀ x, ∃ n : ℤ, IsWeilNumber (Nat.card 𝓀[K]) n ((artinCharacter ψ).val x : E)) ∧
        ¬(Representation.coind (weilTransfer K L ι) (ofLinearCharacter ψ.val)).IsGeometric
          (Nat.card 𝓀[K]) := by
  have hq : (1 : ℚ) < Nat.card 𝓀[K] := Nat.one_lt_cast.mpr Finite.one_lt_card
  -- A square root `a` of `q_K` is a Weil `q_K`-number of weight `1`.
  obtain ⟨a, ha⟩ := isSquare_iff_exists_sq _ |>.mp hE
  have hweil : IsWeilNumber (Nat.card 𝓀[K]) 1 a := by
    rw [← isWeilNumber_pow_iff two_ne_zero (Nat.cast_nonneg _), ← ha,
      isWeilNumber_pow_left_iff two_ne_zero (Nat.cast_nonneg _)]
    simpa using isWeilNumber_ratCast (K := E) hq
  -- Take the unramified character with value `a` on the elements of degree `1`.
  let ψ : openKerHom (WeilGroup L) Eˣ :=
    ⟨(zpowersHom Eˣ (Units.mk0 a hweil.ne_zero)).comp (weilDegree L), mem_openKerHom.mpr <|
      Subgroup.isOpen_mono (fun w hw ↦ by simp [MonoidHom.mem_ker.mp hw]) (ker_weilDegree L ▸
        isOpen_inertia_weil L)⟩
  have hψ (x : Lˣ) : ((artinCharacter ψ).val x : E) = a ^ (normalizedValuation L x).toAdd := by
    obtain ⟨w, hdeg, hw⟩ := exists_weilDegree_eq_and_artinCharacter_apply_eq ψ x
    rw [hw, ← hdeg]
    simp [ψ]
  refine ⟨ψ, fun x ↦ ⟨_, hψ x ▸ hweil.zpow _⟩, ?_⟩
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer L
  rw [isGeometric_coind_ofLinearCharacter_iff_dvd ι ψ hϖ]
  rintro ⟨n, hdvd, hn⟩
  rw [hψ, (isUniformizer_def ϖ).mp hϖ, toAdd_ofAdd, zpow_one] at hn
  obtain rfl := hn.unique hweil
  exact hf (Nat.dvd_one.mp (mod_cast hdvd))

end Induction

end TauCeti.ClassFieldTheory
