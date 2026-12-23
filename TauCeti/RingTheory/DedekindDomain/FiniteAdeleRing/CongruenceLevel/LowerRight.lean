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

Over `ℚ` and for `N ≥ 1`, the lower-right entry `d_u` of a matrix `u ∈ K₀(N) ⊆ GL₂(Ô)` is a unit
modulo `N`, and `u ↦ d_u mod N` is a character `K₀(N) → (ℤ/N)^×`. Its kernel is `K₁(N)`.

## Main definitions

* `IsDedekindDomain.FiniteAdeleRing.level0Equiv K N`: the level `K₀(N)` of `GL₂(𝔸_f)` as the group
  of integral matrices with lower-left entry in `NÔ`.
* `IsDedekindDomain.FiniteAdeleRing.lowerRight N`: the character `u ↦ d_u mod N` of `K₀(N)`.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.val_lowerRight`: its value at an integral matrix.
* `IsDedekindDomain.FiniteAdeleRing.level1_subgroupOf_level0`: its kernel is `K₁(N)`.
-/

public noncomputable section

open Matrix TauCeti

namespace IsDedekindDomain.FiniteAdeleRing

section Dedekind

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] (N : Ideal R)

/-- `K₀(N)` as the group of integral matrices with lower-left entry in `NÔ`. -/
def level0Equiv : GL2K0 (completedIdeal K N) ≃* level0 K N :=
  ((GL2K0 _).equivMapOfInjective _ (integralGL_injective K (Fin 2))).trans
    (MulEquiv.subgroupCongr (level0_def K N).symm)

/-- The matrix underlying `level0Equiv K N g` is the image of `g` in `GL₂(𝔸_f)`. -/
@[simp]
theorem coe_level0Equiv (g : GL2K0 (completedIdeal K N)) :
    (level0Equiv K N g : GL (Fin 2) (FiniteAdeleRing R K)) = integralGL K (Fin 2) g :=
  (rfl)

end Dedekind

variable (N : ℕ) [NeZero N]

/-- The **lower-right character** `u ↦ d_u mod N` of `K₀(N)`. -/
def lowerRight : level0 ℚ (Ideal.span {(N : ℤ)}) →* (ZMod N)ˣ :=
  (Units.map (Ideal.Quotient.lift (completedIdeal ℚ (Ideal.span {(N : ℤ)}))
    (integralAdelesToZMod N) fun a ha ↦ by
      rwa [← RingHom.mem_ker, ker_integralAdelesToZMod] : _ →+* ZMod N).toMonoidHom).comp
    ((GL2K0.lowerRight _).comp (level0Equiv ℚ _).symm.toMonoidHom)

/-- The value of `lowerRight N` at an element of `K₀(N)` given by an integral matrix `g` is the
reduction modulo `N` of the lower-right entry of `g`. -/
theorem val_lowerRight {u : level0 ℚ (Ideal.span {(N : ℤ)})} {g : GL (Fin 2) (integralAdeles ℤ ℚ)}
    (h : (u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) = integralGL ℚ (Fin 2) g) :
    (lowerRight N u : ZMod N) = integralAdelesToZMod N (g 1 1) := by
  obtain ⟨g', rfl⟩ := (level0Equiv ℚ _).surjective u
  obtain rfl : (g' : GL (Fin 2) (integralAdeles ℤ ℚ)) = g :=
    integralGL_injective ℚ (Fin 2) ((coe_level0Equiv ℚ _ g').symm.trans h)
  simp [lowerRight]

/-- At the diagonal image of an integral matrix, `lowerRight N` is its lower-right entry
modulo `N`. -/
theorem val_lowerRight_of_eq_map {u : level0 ℚ (Ideal.span {(N : ℤ)})} {γ : GL (Fin 2) ℤ}
    (h : (u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) =
      GeneralLinearGroup.map (algebraMap ℤ (FiniteAdeleRing ℤ ℚ)) γ) :
    (lowerRight N u : ZMod N) = ((γ 1 1 : ℤ) : ZMod N) := by
  rw [val_lowerRight N (g := GeneralLinearGroup.map (algebraMap ℤ (integralAdeles ℤ ℚ)) γ)
    (h.trans (by ext; simp)), GeneralLinearGroup.map_apply]
  simp

/-- **Inside `K₀(N)`, the level `K₁(N)` is the kernel of the lower-right character.** -/
theorem level1_subgroupOf_level0 :
    (level1 ℚ (Ideal.span {(N : ℤ)})).subgroupOf (level0 ℚ (Ideal.span {(N : ℤ)})) =
      (lowerRight N).ker := by
  -- `lowerRight N` is `GL2K0.lowerRight` followed by the injective map `Ô ⧸ NÔ → ℤ/N` on units.
  let q : integralAdeles ℤ ℚ ⧸ completedIdeal ℚ (Ideal.span {(N : ℤ)}) →+* ZMod N :=
    Ideal.Quotient.lift _ (integralAdelesToZMod N) fun a ha ↦ by
      rwa [← RingHom.mem_ker, ker_integralAdelesToZMod]
  have hq : Function.Injective q :=
    RingHom.lift_injective_of_ker_le_ideal _ _ (ker_integralAdelesToZMod N).le
  ext u
  obtain ⟨g, rfl⟩ := (level0Equiv ℚ _).surjective u
  have hg : lowerRight N (level0Equiv ℚ _ g) = Units.map (q : _ →* ZMod N)
      (GL2K0.lowerRight _ g) := by
    simp [lowerRight, q]
  rw [Subgroup.mem_subgroupOf, coe_level0Equiv, level1_def,
    Subgroup.mem_map_iff_mem (integralGL_injective ℚ (Fin 2)), ← Subgroup.mem_subgroupOf,
    GL2K1.subgroupOf_GL2K0, MonoidHom.mem_ker, MonoidHom.mem_ker, hg]
  exact (map_eq_one_iff _ (Units.map_injective (f := q.toMonoidHom) hq)).symm

/-- The lower-right character is trivial on `K₁(N)`. -/
theorem lowerRight_eq_one_of_mem_level1 {u : level0 ℚ (Ideal.span {(N : ℤ)})}
    (hu : (u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) ∈ level1 ℚ (Ideal.span {(N : ℤ)})) :
    lowerRight N u = 1 :=
  MonoidHom.mem_ker.mp (level1_subgroupOf_level0 N ▸ Subgroup.mem_subgroupOf.mpr hu)

end IsDedekindDomain.FiniteAdeleRing
