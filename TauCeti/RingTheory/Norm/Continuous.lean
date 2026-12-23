/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.RingTheory.Norm.Subgroup
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Units
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.GroupTheory.Index.Ker
/-! # The norm character

When `(normGroup K L).index ∣ 2`, the norm character on `Kˣ` has kernel `normGroup K L`.
For continuous translations on `Kˣ`, it is continuous exactly when the kernel is open.
An open norm group always gives a continuous sign, also in the complex units.
The split sign is trivial. See Milne, *Class Field Theory*, III, Theorem 3.1. -/
public noncomputable section
namespace TauCeti
variable (K : Type*) [CommRing K] (L : Type*) [Ring L] [Algebra K L]
  (h : (normGroup K L).index ∣ 2)
include h in
/-- A sign agrees with the norm character exactly when it detects norms at the given unit. -/
theorem normCharacter_eq_iff {a : Kˣ} {u : ℤˣ} :
    normCharacter K L a = u ↔ (a ∈ normGroup K L ↔ u = 1) := by
  rw [normGroup_def] at h ⊢
  rw [← Int.units_eq_one_iff_eq_one_iff_eq, normCharacter_eq_one_iff h]
/-- A symbol with the norm kernel gives the norm character under any embedding into the signs. -/
theorem normCharacter_eq_of_normGroup_eq_ker {G : Type*} [MulOneClass G] (f : Kˣ →* G)
    (e : G →* ℤˣ) (he : Function.Injective e) (hf : normGroup K L = f.ker) (a : Kˣ) :
    normCharacter K L a = e (f a) := by
  have hi : (normGroup K L).index ∣ 2 := by
    rw [hf]
    simpa only [Nat.card_eq_fintype_card, Fintype.card_units_int] using
      f.index_ker_dvd_card_of_injective e he
  rw [normCharacter_eq_iff K L hi, hf, map_eq_one_iff e he, MonoidHom.mem_ker]
variable [TopologicalSpace Kˣ] [ContinuousConstSMul Kˣ Kˣ]
include h in
/-- With continuous translations and norm index dividing two, the norm character is
continuous exactly when the norm group is open. -/
theorem continuous_normCharacter_iff :
    Continuous (normCharacter K L) ↔ IsOpen (normGroup K L : Set Kˣ) := by
  rw [normGroup_def] at h ⊢
  rw [MonoidHom.continuous_iff_isOpen_ker, ker_normCharacter h]
variable (ho : IsOpen (normGroup K L : Set Kˣ))
/-- The continuous sign of an open norm group. -/
def normCharacterContinuous : Kˣ →ₜ* ℤˣ :=
  ⟨normCharacter K L, continuous_normCharacter_of_isOpen ho⟩
@[simp] theorem coe_normCharacterContinuous :
    (normCharacterContinuous K L ho : Kˣ →* ℤˣ) = normCharacter K L := (rfl)
@[simp] theorem normCharacterContinuous_apply (a : Kˣ) :
    normCharacterContinuous K L ho a = normCharacter K L a := (rfl)
/-- Compose the continuous norm sign with the inclusion of signs in the complex units. -/
def complexNormCharacter : Kˣ →ₜ* ℂˣ :=
  (Int.unitsCast ℂ).comp (normCharacterContinuous K L ho)
@[simp] theorem complexNormCharacter_apply (a : Kˣ) :
    complexNormCharacter K L ho a = Int.unitsCast ℂ (normCharacter K L a) := by
  rw [complexNormCharacter, ContinuousMonoidHom.coe_comp, Function.comp_apply,
    normCharacterContinuous_apply]
include h in
/-- When the norm index divides two, the complex sign has kernel the norm group. -/
theorem ker_complexNormCharacter :
    (complexNormCharacter K L ho : Kˣ →* ℂˣ).ker = normGroup K L := by
  rw [complexNormCharacter, Int.ker_unitsCast_comp, ContinuousMonoidHom.coe_toMonoidHom,
    coe_normCharacterContinuous]
  rw [normGroup_def, ker_normCharacter (by rwa [← normGroup_def])]
/-- A product of at least two nonzero free factors of total rank two has trivial norm character. -/
theorem _root_.AlgEquiv.normCharacter_eq_one_of_pi_of_finrank_eq_two
    {K A I : Type*} [CommRing K] [Ring A] [Algebra K A] [Nontrivial I]
    {B : I → Type*} [∀ i, Semiring (B i)] [∀ i, Nontrivial (B i)] [∀ i, Algebra K (B i)]
    [∀ i, Module.Free K (B i)] (e : A ≃ₐ[K] ∀ i, B i) (hr : Module.finrank K A = 2) :
    normCharacter K A = 1 := by
  apply normCharacter_eq_one_of_range_eq_top
  rw [← normGroup_def, e.normGroup_eq_top_of_pi_of_finrank_eq_two hr]
/-- Over a commutative ring with divisible unit group, every norm character kills every unit
because every unit is a square. -/
@[simp] theorem normCharacter_eq_one_of_isRootableBy (k A : Type*) [CommRing k]
    [IsRootableBy kˣ ℕ] [Ring A] [Algebra k A] : normCharacter k A = 1 := by
  ext a : 1
  obtain ⟨b, rfl⟩ := IsRootableBy.surjective_pow kˣ ℕ (two_ne_zero : (2 : ℕ) ≠ 0) a
  exact (IsSquare.sq b).map_intUnits_eq_one (normCharacter k A)
end TauCeti
