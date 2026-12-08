/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.FreeGradedCommutative
public import TauCeti.RingTheory.GradedAlgebra.Generators

/-!
# Comparing free graded-commutative presentations

Two free graded-commutative algebras with generators indexed by the same ordered type
and assigned the same degrees are canonically isomorphic by matching generators.
The two native universal-property lifts are inverse by generator extensionality.
The resulting algebra equivalence preserves standard monomials and the grading,
and its inverse and composition agree with the corresponding presentation comparisons.

This is the uniqueness API for RationalHomotopyModels §1.1. It does not change the
generator order or require positive degrees, a field or characteristic zero.
-/

public section

namespace TauCeti.IsFreeGradedCommutative

variable {K A B C ι : Type*} [CommRing K] [Invertible (2 : K)]
  [Ring A] [Algebra K A] [Ring B] [Algebra K B] [Ring C] [Algebra K C]
  [LinearOrder ι] {𝒜 : ℤ → Submodule K A} {ℬ : ℤ → Submodule K B}
  {𝒞 : ℤ → Submodule K C} {x : ι → A} {y : ι → B} {z : ι → C} {deg : ι → ℕ}

/-- The canonical algebra equivalence matching two free presentations with the same degrees. -/
noncomputable def algEquiv (hx : IsFreeGradedCommutative 𝒜 x deg)
    (hy : IsFreeGradedCommutative ℬ y deg) : A ≃ₐ[K] B where
  __ := hx.lift y hy.mul_comm
  invFun := hy.lift x hx.mul_comm
  left_inv a := by
    have h : (hy.lift x hx.mul_comm).comp (hx.lift y hy.mul_comm) = AlgHom.id K A :=
      hx.algHom_ext fun i => by simp only [AlgHom.comp_apply, lift_x, AlgHom.id_apply]
    exact AlgHom.congr_fun h a
  right_inv b := by
    have h : (hx.lift y hy.mul_comm).comp (hy.lift x hx.mul_comm) = AlgHom.id K B :=
      hy.algHom_ext fun i => by simp only [AlgHom.comp_apply, lift_x, AlgHom.id_apply]
    exact AlgHom.congr_fun h b

/-- The comparison has the existing universal-property lift as its underlying algebra map. -/
@[simp]
theorem algEquiv_toAlgHom (hx : IsFreeGradedCommutative 𝒜 x deg)
    (hy : IsFreeGradedCommutative ℬ y deg) :
    (hx.algEquiv hy).toAlgHom = hx.lift y hy.mul_comm := (rfl)

/-- The comparison matches the two generating families. -/
@[simp]
theorem algEquiv_x (hx : IsFreeGradedCommutative 𝒜 x deg)
    (hy : IsFreeGradedCommutative ℬ y deg) (i : ι) : hx.algEquiv hy (x i) = y i := by
  exact (AlgHom.congr_fun (hx.algEquiv_toAlgHom hy) (x i)).trans (hx.lift_x y hy.mul_comm i)

/-- The inverse comparison is the comparison with the presentations exchanged. -/
@[simp]
theorem algEquiv_symm (hx : IsFreeGradedCommutative 𝒜 x deg)
    (hy : IsFreeGradedCommutative ℬ y deg) : (hx.algEquiv hy).symm = hy.algEquiv hx := by
  apply AlgEquiv.ext
  intro b
  rfl

/-- Comparing a presentation with itself is the identity. -/
@[simp]
theorem algEquiv_self (hx : IsFreeGradedCommutative 𝒜 x deg) :
    hx.algEquiv hx = AlgEquiv.refl := by
  apply AlgEquiv.ext
  intro a
  have h : (hx.algEquiv hx).toAlgHom = (AlgEquiv.refl : A ≃ₐ[K] A).toAlgHom :=
    hx.algHom_ext fun i => hx.algEquiv_x hx i
  exact AlgHom.congr_fun h a

/-- Presentation comparisons compose by matching the generators. -/
@[simp]
theorem algEquiv_trans (hx : IsFreeGradedCommutative 𝒜 x deg)
    (hy : IsFreeGradedCommutative ℬ y deg) (hz : IsFreeGradedCommutative 𝒞 z deg) :
    (hx.algEquiv hy).trans (hy.algEquiv hz) = hx.algEquiv hz := by
  apply AlgEquiv.ext
  intro a
  have h : ((hx.algEquiv hy).trans (hy.algEquiv hz)).toAlgHom = (hx.algEquiv hz).toAlgHom :=
    hx.algHom_ext fun i =>
      ((congrArg (hy.algEquiv hz) (hx.algEquiv_x hy i)).trans
        (hy.algEquiv_x hz i)).trans (hx.algEquiv_x hz i).symm
  exact AlgHom.congr_fun h a

/-- The comparison preserves every standard monomial. -/
@[simp]
theorem algEquiv_standardMonomial (hx : IsFreeGradedCommutative 𝒜 x deg)
    (hy : IsFreeGradedCommutative ℬ y deg) (f : ι →₀ ℕ) :
    hx.algEquiv hy (standardMonomial x f) = standardMonomial y f := by
  rw [map_standardMonomial]
  congr 1
  exact funext (hx.algEquiv_x hy)

variable [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

/-- The comparison preserves homogeneous degrees. -/
theorem algEquiv_map_mem (hx : IsFreeGradedCommutative 𝒜 x deg)
    (hy : IsFreeGradedCommutative ℬ y deg) {p : ℤ} {a : A} (ha : a ∈ 𝒜 p) :
    hx.algEquiv hy a ∈ ℬ p :=
  (hx.algEquiv hy).toAlgHom.map_mem_of_adjoin_range_eq_top hx.adjoin_range_eq_top hx.mem
    (fun i => (hx.algEquiv_x hy i).symm ▸ hy.mem i) ha

/-- Membership in a homogeneous piece is preserved and reflected by the comparison. -/
theorem algEquiv_mem_iff (hx : IsFreeGradedCommutative 𝒜 x deg)
    (hy : IsFreeGradedCommutative ℬ y deg) {p : ℤ} {a : A} :
    hx.algEquiv hy a ∈ ℬ p ↔ a ∈ 𝒜 p := by
  refine ⟨fun ha => ?_, hx.algEquiv_map_mem hy⟩
  have h := hy.algEquiv_map_mem hx ha
  rw [← hx.algEquiv_symm hy, AlgEquiv.symm_apply_apply] at h
  exact h

end TauCeti.IsFreeGradedCommutative
