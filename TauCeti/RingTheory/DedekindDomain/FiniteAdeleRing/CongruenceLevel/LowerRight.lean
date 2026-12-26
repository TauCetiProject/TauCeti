/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal.Units
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel

/-!
# The lower-right character of `K₀(N)`

Let `R` be a Dedekind domain with fraction field `K`, let `Ô` be the ring of integral finite adeles
and let `N` be an ideal of `R`. The lower-right entry `d_u` of a matrix `u ∈ K₀(N) ⊆ GL₂(Ô)` is a
unit modulo `NÔ`, and `u ↦ d_u mod NÔ` is a character `K₀(N) → (Ô/NÔ)^×`. Its kernel is `K₁(N)`.

Over `ℚ` and for a natural number `N ≥ 1`, the isomorphism `Ô/NÔ ≃ ℤ/N` makes it a character
`K₀(N) → (ℤ/N)^×`.

## Main definitions

* `IsDedekindDomain.FiniteAdeleRing.lowerRight K N`: the character `u ↦ d_u mod NÔ` of `K₀(N)`.
* `IsDedekindDomain.FiniteAdeleRing.lowerRightZMod N`: the character `u ↦ d_u mod N` of `K₀(N)`
  over `ℚ`, with values in `(ℤ/N)^×`.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.val_lowerRight`,
  `IsDedekindDomain.FiniteAdeleRing.val_lowerRightZMod`: their values at an integral matrix.
* `IsDedekindDomain.FiniteAdeleRing.ker_lowerRight`,
  `IsDedekindDomain.FiniteAdeleRing.ker_lowerRightZMod`: their kernels are `K₁(N)`.
-/

public noncomputable section

open Matrix TauCeti

namespace IsDedekindDomain.FiniteAdeleRing

section Dedekind

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] (N : Ideal R)

/-- The **lower-right character** `u ↦ d_u mod NÔ` of `K₀(N)`. -/
def lowerRight : level0 K N →* (integralAdeles R K ⧸ completedIdeal K N)ˣ :=
  (GL2K0.lowerRight _).comp (level0Equiv K N).symm.toMonoidHom

/-- On the integral matrices with lower-left entry in `NÔ`, `lowerRight K N` is the lower-right
character `TauCeti.GL2K0.lowerRight` of `K₀(NÔ) ≤ GL₂(Ô)`. -/
@[simp]
theorem lowerRight_level0Equiv (g : GL2K0 (completedIdeal K N)) :
    lowerRight K N (level0Equiv K N g) = GL2K0.lowerRight _ g := by
  simp [lowerRight]

/-- The value of `lowerRight K N` at an element of `K₀(N)` given by an integral matrix `g` is the
class modulo `NÔ` of the lower-right entry of `g`. -/
theorem val_lowerRight {u : level0 K N} {g : GL (Fin 2) (integralAdeles R K)}
    (h : (u : GL (Fin 2) (FiniteAdeleRing R K)) = integralGL K (Fin 2) g) :
    (lowerRight K N u : integralAdeles R K ⧸ completedIdeal K N) =
      Ideal.Quotient.mk _ (g 1 1) := by
  obtain ⟨g', rfl⟩ := (level0Equiv K N).surjective u
  obtain rfl : (g' : GL (Fin 2) (integralAdeles R K)) = g :=
    integralGL_injective K (Fin 2) ((coe_level0Equiv K N g').symm.trans h)
  simp

/-- **Inside `K₀(N)`, the level `K₁(N)` is the kernel of the lower-right character.** -/
theorem ker_lowerRight : (lowerRight K N).ker = (level1 K N).subgroupOf (level0 K N) := by
  ext u
  obtain ⟨g, rfl⟩ := (level0Equiv K N).surjective u
  rw [Subgroup.mem_subgroupOf, coe_level0Equiv, level1_def,
    Subgroup.mem_map_iff_mem (integralGL_injective K (Fin 2)), ← Subgroup.mem_subgroupOf,
    GL2K1.subgroupOf_GL2K0, MonoidHom.mem_ker, MonoidHom.mem_ker, lowerRight_level0Equiv]

variable {K N} in
/-- The lower-right character of `K₀(N)` is trivial exactly on `K₁(N)`. -/
theorem lowerRight_eq_one_iff {u : level0 K N} :
    lowerRight K N u = 1 ↔ (u : GL (Fin 2) (FiniteAdeleRing R K)) ∈ level1 K N := by
  rw [← MonoidHom.mem_ker, ker_lowerRight, Subgroup.mem_subgroupOf]

end Dedekind

section Rat

variable (N : ℕ) [NeZero N]

/-- The **lower-right character** `u ↦ d_u mod N` of `K₀(N)` over `ℚ`, with values in
`(ℤ/N)^×`. -/
def lowerRightZMod : level0 ℚ (Ideal.span {(N : ℤ)}) →* (ZMod N)ˣ :=
  (Units.mapEquiv (quotientCompletedIdealEquivZMod N).toMulEquiv).toMonoidHom.comp
    (lowerRight ℚ _)

/-- `lowerRightZMod N` is the lower-right character of `K₀(N)` followed by the isomorphism
`Ô/NÔ ≃ ℤ/N`. -/
theorem lowerRightZMod_apply (u : level0 ℚ (Ideal.span {(N : ℤ)})) :
    lowerRightZMod N u =
      Units.mapEquiv (quotientCompletedIdealEquivZMod N).toMulEquiv (lowerRight ℚ _ u) :=
  (rfl)

/-- The value of `lowerRightZMod N` at an element of `K₀(N)` given by an integral matrix `g` is the
reduction modulo `N` of the lower-right entry of `g`. -/
theorem val_lowerRightZMod {u : level0 ℚ (Ideal.span {(N : ℤ)})}
    {g : GL (Fin 2) (integralAdeles ℤ ℚ)}
    (h : (u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) = integralGL ℚ (Fin 2) g) :
    (lowerRightZMod N u : ZMod N) = integralAdelesToZMod N (g 1 1) := by
  simp [lowerRightZMod_apply, val_lowerRight ℚ _ h]

/-- At the diagonal image of an integral matrix, `lowerRightZMod N` is its lower-right entry
modulo `N`. -/
theorem val_lowerRightZMod_of_eq_map {u : level0 ℚ (Ideal.span {(N : ℤ)})} {γ : GL (Fin 2) ℤ}
    (h : (u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) =
      GeneralLinearGroup.map (algebraMap ℤ (FiniteAdeleRing ℤ ℚ)) γ) :
    (lowerRightZMod N u : ZMod N) = ((γ 1 1 : ℤ) : ZMod N) := by
  rw [val_lowerRightZMod N (g := GeneralLinearGroup.map (algebraMap ℤ (integralAdeles ℤ ℚ)) γ)
    (h.trans (by ext; simp)), GeneralLinearGroup.map_apply]
  simp

/-- The kernel of the character `lowerRightZMod N` of `K₀(N)` is `K₁(N)`. -/
theorem ker_lowerRightZMod :
    (lowerRightZMod N).ker =
      (level1 ℚ (Ideal.span {(N : ℤ)})).subgroupOf (level0 ℚ (Ideal.span {(N : ℤ)})) := by
  rw [← ker_lowerRight]
  exact (lowerRight ℚ (Ideal.span {(N : ℤ)})).ker_mulEquiv_comp
    (Units.mapEquiv (quotientCompletedIdealEquivZMod N).toMulEquiv)

variable {N} in
/-- The character `lowerRightZMod N` of `K₀(N)` is trivial exactly on `K₁(N)`. -/
theorem lowerRightZMod_eq_one_iff {u : level0 ℚ (Ideal.span {(N : ℤ)})} :
    lowerRightZMod N u = 1 ↔
      (u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) ∈ level1 ℚ (Ideal.span {(N : ℤ)}) := by
  rw [← MonoidHom.mem_ker, ker_lowerRightZMod, Subgroup.mem_subgroupOf]

end Rat

end IsDedekindDomain.FiniteAdeleRing
