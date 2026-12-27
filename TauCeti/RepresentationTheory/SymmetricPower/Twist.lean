/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.ZPowers
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import TauCeti.RepresentationTheory.SymmetricPower
public import TauCeti.RepresentationTheory.BaseChange
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.RepresentationTheory.Character.Twist.Equality
import TauCeti.RepresentationTheory.Basic
import TauCeti.RingTheory.RootsOfUnity.Basic
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.LinearAlgebra.SymmetricPower.Kernel

/-!
# Character twists detected by symmetric powers

For a fixed identification of the underlying vector spaces, two representations give
the same action on the `d`-th symmetric power exactly when they differ by a character
killed by `d`, for `d > 0`. In particular, equality on the symmetric square determines
an action up to quadratic twist. The identification matters here. An arbitrary
isomorphism of the two symmetric powers is a different hypothesis.
-/

public section

namespace Representation

/-- A character twist passes through the `d`-th symmetric power by raising the
character to the `d`-th power. -/
@[simp]
theorem symmetricPower_charTwist {R G M : Type*} [CommSemiring R] [Monoid G]
    [AddCommMonoid M] [Module R M] (χ : G →* Rˣ) (ρ : Representation R G M) (d : ℕ) :
    (charTwist χ ρ).symmetricPower d = charTwist (χ ^ d) (ρ.symmetricPower d) := by
  refine MonoidHom.ext fun g ↦ SymmetricPower.ext fun m ↦ ?_
  simp [(SymmetricPower.tprod R).map_smul_univ]

/-- Faithfully flat extension of scalars preserves and reflects equality of
symmetric powers under the given identification of the two spaces. -/
@[simp]
theorem symmetricPower_baseChange_eq_iff {R G M : Type*} [CommRing R] [Monoid G]
    [AddCommGroup M] [Module R M] {ρ σ : Representation R G M}
    (S : Type*) [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S] (d : ℕ) :
    (σ.baseChange S).symmetricPower d = (ρ.baseChange S).symmetricPower d ↔
      σ.symmetricPower d = ρ.symmetricPower d := by
  rw [DFunLike.ext_iff, DFunLike.ext_iff]
  simp only [symmetricPower_apply, baseChange_apply,
    SymmetricPower.map_baseChange_eq_iff]

variable {K G V : Type*} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

section Monoid

variable [Monoid G] {ρ σ : Representation K G V}

/-- Equality on the symmetric square means that at each monoid element the
operators agree up to sign. -/
theorem symmetricPower_two_eq_iff :
    σ.symmetricPower 2 = ρ.symmetricPower 2 ↔ ∀ g, σ g = ρ g ∨ σ g = -ρ g := by
  rw [DFunLike.ext_iff]
  refine forall_congr' fun g ↦ ?_
  simpa only [symmetricPower_apply, sq_eq_one_iff, or_and_right,
    exists_or, exists_eq_left, one_smul, neg_smul] using
    SymmetricPower.map_eq_map_iff (f := σ g) (g := ρ g) (d := 2) (by decide)

end Monoid

section Group

variable [Group G] {ρ σ : Representation K G V}

/-- Equality on a positive symmetric power is equivalent to a twist of order dividing
the degree. -/
theorem symmetricPower_eq_iff_exists_charTwist (hd : d ≠ 0) :
    σ.symmetricPower d = ρ.symmetricPower d ↔
      ∃ χ : G →* Kˣ, χ ^ d = 1 ∧ σ = charTwist χ ρ := by
  constructor
  · intro h
    rcases subsingleton_or_nontrivial V with hV | hV
    · exact ⟨1, MonoidHom.ext fun g ↦ by simp, MonoidHom.ext fun _ ↦ Subsingleton.elim _ _⟩
    have hscalar (g : G) : ∃ a : K, a ^ d = 1 ∧ σ g = a • ρ g :=
      (SymmetricPower.map_eq_map_iff hd).mp
        (by simpa using DFunLike.congr_fun h g)
    obtain ⟨χ, hχ, -⟩ := existsUnique_charTwist_of_forall_exists_smul
      (ρ := ρ) (σ := σ) fun g ↦ (hscalar g).imp fun _ ha ↦ ha.2
    refine ⟨χ, MonoidHom.ext fun g ↦ Units.ext ?_, hχ⟩
    obtain ⟨a, ha, he⟩ := hscalar g
    rw [hχ, charTwist_apply] at he
    simpa [ρ.apply_smul_left_injective g he] using ha
  · rintro ⟨χ, hχ, rfl⟩
    rw [symmetricPower_charTwist, hχ, charTwist_one]

/-- Two actions agreeing on a symmetric power coincide on a subgroup of index
dividing the degree. In degree two this is the subgroup that removes the quadratic twist. -/
theorem index_eqLocus_dvd_of_symmetricPower_eq (h : σ.symmetricPower d = ρ.symmetricPower d) :
    (σ.eqLocus ρ).index ∣ d := by
  rcases eq_or_ne d 0 with rfl | hd
  · exact dvd_zero _
  obtain ⟨χ, hχ, rfl⟩ := (symmetricPower_eq_iff_exists_charTwist hd).mp h
  have hle : χ.range ≤ rootsOfUnity d K := by
    rintro _ ⟨g, rfl⟩
    exact (mem_rootsOfUnity _ _).mpr (by simpa using DFunLike.congr_fun hχ g)
  have hker : χ.ker ≤ (charTwist χ ρ).eqLocus ρ := by
    intro g hg
    simp [MonoidHom.mem_eqLocus, MonoidHom.mem_ker.mp hg]
  refine (Subgroup.index_dvd_of_le hker).trans ?_
  rw [Subgroup.index_ker]
  exact (Subgroup.card_dvd_of_le hle).trans (TauCeti.card_rootsOfUnity_dvd d)

/-- The symmetric squares agree exactly when the two lifts have the same image
in the quotient of the general linear group by the central signs `{±1}`. -/
theorem symmetricPower_two_eq_iff_mk'_comp_toHomUnits_eq :
    σ.symmetricPower 2 = ρ.symmetricPower 2 ↔
      (QuotientGroup.mk' (Subgroup.zpowers (-1 : (Module.End K V)ˣ))).comp σ.toHomUnits =
      (QuotientGroup.mk' (Subgroup.zpowers (-1 : (Module.End K V)ˣ))).comp ρ.toHomUnits := by
  rw [symmetricPower_two_eq_iff, DFunLike.ext_iff]
  refine forall_congr' fun g ↦ ?_
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, QuotientGroup.mk'_eq_mk']
  simp only [Subgroup.mem_zpowers_neg_one_iff, or_and_right, exists_or, exists_eq_left,
    mul_one, mul_neg]
  simp only [Units.ext_iff, Units.val_neg, MonoidHom.coe_toHomUnits, neg_eq_iff_eq_neg]

end Group

end Representation
