/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Quasispectrum
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Mathlib.RingTheory.Jacobson.Radical

import TauCeti.Algebra.Algebra.Unitization
import TauCeti.RingTheory.Jacobson.Basic

/-!
# The Jacobson radical of a nonunital algebra

The radical is the inverse image of the Jacobson radical of the external unitization.
We provide both its two-sided ring ideal and its scalar submodule, so scalar closure is
retained even without an identity. Quasiregularity characterizes membership and shows
that this construction agrees with `Ring.jacobson` when the algebra already has a unit.

For a two-sided ideal `J` of `A`, given as a `NonUnitalSubalgebra` closed under multiplication
by `A` on both sides, the radical of `J`, viewed as a nonunital algebra in its own right, is
`J ∩ rad A`. This is the identity `rad J = J ∩ rad A` used in the structure theory of ideals of
Banach algebras; in particular ideals of semisimple algebras are semisimple, and an ideal is a
radical algebra exactly when it lies in `rad A`.

These constructions are algebraic; no completeness or norm is required.

## Main results

* `TauCeti.mem_nonUnitalJacobson_iff_isQuasiregular_smul_add_mul`: radical membership by
  quasiregularity.
* `TauCeti.jacobson_unitization_eq_bot_iff`: over a base ring with zero radical, the unitization
  is semisimple exactly when the algebra is.
* `NonUnitalSubalgebra.coe_mem_nonUnitalJacobson_iff`: an element of a two-sided ideal `J` lies
  in `rad A` exactly when it lies in `rad J`.
* `NonUnitalSubalgebra.image_coe_nonUnitalJacobson`: `rad J = J ∩ rad A`, as subsets of `A`.
* `RingHom.le_jacobson_iff_forall_exists_mul_eq_one`: if a ring map restricts to a bijection from a
  left ideal `I` onto a nonunital subring `J`, then `I` lies in the Jacobson radical exactly when
  every element of `J` has a quasi-inverse in `J`; `RingHom.forall_exists_mul_eq_one_of_le_jacobson`
  is the forward implication for a map of `I` onto `J`.

## References

* Dales, *Banach Algebras and Automatic Continuity*, §§1.3–1.5.
* The unitization and quasiregularity interfaces are Mathlib's `Unitization` and
  `isQuasiregular_iff_isUnit'`. Radical membership uses
  `TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left`.
-/

public section

namespace TauCeti

variable (R A : Type*) [CommRing R] [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- The Jacobson radical of a nonunital algebra, defined through its external unitization. -/
def nonUnitalJacobson : TwoSidedIdeal A :=
  (Ring.jacobson (Unitization R A)).toTwoSided.comap (Unitization.inrNonUnitalAlgHom R A)

@[simp]
theorem mem_nonUnitalJacobson {a : A} :
    a ∈ nonUnitalJacobson R A ↔
      (a : Unitization R A) ∈ Ring.jacobson (Unitization R A) := by
  simp [nonUnitalJacobson, TwoSidedIdeal.mem_comap]

/-- The scalar submodule underlying the nonunital Jacobson radical. -/
def nonUnitalJacobsonSubmodule : Submodule R A :=
  ((Ring.jacobson (Unitization R A)).restrictScalars R).comap (Unitization.inrHom R R A)

@[simp]
theorem mem_nonUnitalJacobsonSubmodule {a : A} :
    a ∈ nonUnitalJacobsonSubmodule R A ↔ a ∈ nonUnitalJacobson R A := by
  simp [nonUnitalJacobsonSubmodule, Submodule.mem_comap]

/-- The two carriers of the radical have exactly the same elements. -/
@[simp]
theorem coe_nonUnitalJacobsonSubmodule :
    (nonUnitalJacobsonSubmodule R A : Set A) = nonUnitalJacobson R A := by
  ext a
  exact mem_nonUnitalJacobsonSubmodule R A

/-- The nonunital Jacobson radical is closed under scalar multiplication. -/
theorem smul_mem_nonUnitalJacobson (r : R) {a : A} (ha : a ∈ nonUnitalJacobson R A) :
    r • a ∈ nonUnitalJacobson R A := by
  exact (mem_nonUnitalJacobsonSubmodule R A).mp <|
    (nonUnitalJacobsonSubmodule R A).smul_mem r <|
      (mem_nonUnitalJacobsonSubmodule R A).mpr ha

/-- Membership in the nonunital radical is equivalent to quasiregularity of all
scalar-plus-left multiples. The scalar term comes from reading left multiplication
in the external unitization. -/
theorem mem_nonUnitalJacobson_iff_isQuasiregular_smul_add_mul {a : A} :
    a ∈ nonUnitalJacobson R A ↔ ∀ (r : R) (b : A), IsQuasiregular (r • a + b * a) := by
  rw [mem_nonUnitalJacobson, Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  constructor
  · intro h r b
    rw [isQuasiregular_iff_isUnit' R]
    convert h (Unitization.inl r + (b : Unitization R A)) using 1
    ext <;> simp [Unitization.snd_mul]
  · intro h x
    have hx := (h x.fst x.snd).isUnit' R
    convert hx using 1
    ext <;> simp [Unitization.snd_mul]

variable {R A} in
/-- Over a base ring with zero Jacobson radical, the external unitization of a nonunital algebra
has zero Jacobson radical exactly when the algebra does. The radical of the unitization lies in
the kernel of the augmentation `Unitization.fst`, because its image under the augmentation lies
in the radical of the base ring. -/
theorem jacobson_unitization_eq_bot_iff (hR : Ring.jacobson R = ⊥) :
    Ring.jacobson (Unitization R A) = ⊥ ↔ nonUnitalJacobson R A = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ eq_bot_iff.2 fun x hx ↦ ?_⟩
  · ext a
    simpa [h] using (Unitization.inr_injective (R := R)).eq_iff' (Unitization.inr_zero R)
  have : RingHomSurjective (Unitization.fstHom R A).toRingHom :=
    ⟨fun r ↦ ⟨Unitization.inl r, Unitization.fst_inl A r⟩⟩
  have hfst : x.fst = 0 := by
    simpa [hR] using Ring.le_comap_jacobson (Unitization.fstHom R A).toRingHom hx
  have hx' : x = x.snd := (Unitization.inr_snd_of_fst_eq_zero hfst).symm
  have hsnd : x.snd ∈ nonUnitalJacobson R A := (mem_nonUnitalJacobson R A).2 (hx' ▸ hx)
  rw [h, TwoSidedIdeal.mem_bot] at hsnd
  rw [Submodule.mem_bot, hx', hsnd, Unitization.inr_zero]

section Unital

variable (B : Type*) [Ring B] [Algebra R B]

/-- For an algebra that already has an identity, the external-unitization definition
recovers its ordinary Jacobson radical. The external unitization itself is not identified
with the original algebra. -/
@[simp]
theorem nonUnitalJacobson_eq_toTwoSided_jacobson :
    nonUnitalJacobson R B = (Ring.jacobson B).toTwoSided := by
  ext a
  rw [Ideal.mem_toTwoSided, mem_nonUnitalJacobson_iff_isQuasiregular_smul_add_mul,
    Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  constructor
  · intro h b
    simpa only [zero_smul, zero_add] using (h 0 b).isUnit_one_add
  · intro h r b
    rw [isQuasiregular_iff_isUnit]
    simpa only [add_mul, Algebra.smul_def] using h (algebraMap R B r + b)

variable {R B} in
/-- An algebra that already has an identity has zero radical in the external-unitization sense
exactly when its ordinary Jacobson radical is zero. -/
theorem nonUnitalJacobson_eq_bot_iff : nonUnitalJacobson R B = ⊥ ↔ Ring.jacobson B = ⊥ := by
  simp [TwoSidedIdeal.ext_iff, Ideal.mem_toTwoSided, Submodule.ext_iff]

end Unital

end TauCeti

/-- Quasiregularity of an element of a right ideal may be tested in the ambient ring: its
quasi-inverse `y` satisfies `y = -(x + x * y)`, so it lies in the ideal again. -/
theorem NonUnitalSubringClass.isQuasiregular_coe_iff {S A : Type*} [NonUnitalRing A]
    [SetLike S A] [NonUnitalSubringClass S A] {s : S}
    (hr : ∀ (b : A) {y : A}, y ∈ s → y * b ∈ s) {x : s} :
    IsQuasiregular (x : A) ↔ IsQuasiregular x := by
  refine ⟨fun hx ↦ ?_, IsQuasiregular.map (NonUnitalSubringClass.subtype s)⟩
  obtain ⟨y, hy₁, hy₂⟩ := isQuasiregular_iff.mp hx
  have hyS : y ∈ s := by
    rw [show y = -((x : A) + x * y) by rw [eq_neg_iff_add_eq_zero, ← add_assoc, hy₁]]
    exact neg_mem (add_mem x.property (hr y x.property))
  refine isQuasiregular_iff.mpr ⟨⟨y, hyS⟩, ?_, ?_⟩ <;> ext <;> simpa

namespace NonUnitalSubalgebra

open TauCeti

variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] {S : NonUnitalSubalgebra R A}

/-- An element of a right ideal `S` that lies in the radical of the ambient algebra lies in the
radical of `S`, viewed as a nonunital algebra. -/
theorem mem_nonUnitalJacobson_of_coe_mem (hr : ∀ (b : A) {y : A}, y ∈ S → y * b ∈ S) {a : S}
    (ha : (a : A) ∈ nonUnitalJacobson R A) : a ∈ nonUnitalJacobson R S := by
  rw [mem_nonUnitalJacobson_iff_isQuasiregular_smul_add_mul] at ha ⊢
  intro r b
  rw [← NonUnitalSubringClass.isQuasiregular_coe_iff hr]
  simpa using ha r b

/-- For a two-sided ideal `S`, an element of `S` lies in the radical of the ambient algebra
exactly when it lies in the radical of `S`, viewed as a nonunital algebra. -/
theorem coe_mem_nonUnitalJacobson_iff (hl : ∀ (b : A) {y : A}, y ∈ S → b * y ∈ S)
    (hr : ∀ (b : A) {y : A}, y ∈ S → y * b ∈ S) {a : S} :
    (a : A) ∈ nonUnitalJacobson R A ↔ a ∈ nonUnitalJacobson R S := by
  refine ⟨mem_nonUnitalJacobson_of_coe_mem hr, fun ha ↦ ?_⟩
  rw [mem_nonUnitalJacobson_iff_isQuasiregular_smul_add_mul] at ha ⊢
  intro r b
  -- `c = r • a + b * a` lies in `S`, and `c * c = x * a` with `x = r • c + c * b ∈ S`.
  set c : A := r • (a : A) + b * a with hc
  have hcS : c ∈ S := add_mem (S.smul_mem r a.property) (hl b a.property)
  have hxS : -(r • c + c * b) ∈ S := neg_mem (add_mem (S.smul_mem r hcS) (hr b hcS))
  have hsq : IsQuasiregular (-(c * c)) := by
    have := (ha 0 ⟨_, hxS⟩).map (NonUnitalSubalgebraClass.subtype S)
    convert this using 1
    simp [hc, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc]
  -- In the unitization, `1 - c * c = (1 + c) * (1 - c)` with commuting factors.
  rw [isQuasiregular_iff_isUnit' R] at hsq ⊢
  have hcomm : Commute (1 + (c : Unitization R A)) (1 - c) :=
    (Commute.one_left _).add_left ((Commute.one_right _).sub_right (Commute.refl _))
  have hfac : (1 + ((-(c * c) : A) : Unitization R A)) = (1 + c) * (1 - c) := by
    simp only [Unitization.inr_neg, Unitization.inr_mul]
    noncomm_ring
  exact (hcomm.isUnit_mul_iff.mp (hfac ▸ hsq)).1

/-- **The radical of an ideal.** For a two-sided ideal `S`, the radical of `S`, viewed as a
nonunital algebra, is `S ∩ rad A`. -/
theorem image_coe_nonUnitalJacobson (hl : ∀ (b : A) {y : A}, y ∈ S → b * y ∈ S)
    (hr : ∀ (b : A) {y : A}, y ∈ S → y * b ∈ S) :
    ((↑) : S → A) '' (nonUnitalJacobson R S : Set S) = (S : Set A) ∩ nonUnitalJacobson R A := by
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.property, (coe_mem_nonUnitalJacobson_iff hl hr).mpr ha⟩
  · rintro ⟨hxS, hx⟩
    exact ⟨⟨x, hxS⟩, (coe_mem_nonUnitalJacobson_iff hl hr).mp hx, rfl⟩

/-- A two-sided ideal is a radical algebra exactly when it is contained in the radical of the
ambient algebra. -/
theorem nonUnitalJacobson_eq_top_iff (hl : ∀ (b : A) {y : A}, y ∈ S → b * y ∈ S)
    (hr : ∀ (b : A) {y : A}, y ∈ S → y * b ∈ S) :
    nonUnitalJacobson R S = ⊤ ↔ (S : Set A) ⊆ nonUnitalJacobson R A := by
  refine ⟨fun h a ha ↦ ?_, fun h ↦ eq_top_iff.mpr fun a _ ↦ ?_⟩
  · exact (coe_mem_nonUnitalJacobson_iff (a := ⟨a, ha⟩) hl hr).mpr (h ▸ TwoSidedIdeal.mem_top _)
  · exact mem_nonUnitalJacobson_of_coe_mem hr (h a.property)

/-- Every two-sided ideal of a semisimple algebra is semisimple as a nonunital algebra. -/
theorem nonUnitalJacobson_eq_bot_of_eq_bot (hl : ∀ (b : A) {y : A}, y ∈ S → b * y ∈ S)
    (hr : ∀ (b : A) {y : A}, y ∈ S → y * b ∈ S) (h : nonUnitalJacobson R A = ⊥) :
    nonUnitalJacobson R S = ⊥ := by
  refine eq_bot_iff.mpr fun a ha ↦ (TwoSidedIdeal.mem_bot _).mpr ?_
  have := (coe_mem_nonUnitalJacobson_iff hl hr).mpr ha
  rw [h, TwoSidedIdeal.mem_bot] at this
  exact Subtype.ext this

end NonUnitalSubalgebra

namespace RingHom

variable {U B : Type*} [Ring U] [Ring B] (φ : U →+* B) {I : Ideal U} {J : NonUnitalSubring B}

/-- If a ring map `φ : U → B` sends a left ideal `I` contained in the Jacobson radical of `U` onto
a nonunital subring `J`, then every element of `J` has a quasi-inverse in `J`. -/
theorem forall_exists_mul_eq_one_of_le_jacobson (hmaps : Set.MapsTo φ I J)
    (hsurj : Set.SurjOn φ I J) (hI : I ≤ Ring.jacobson U) :
    ∀ x ∈ J, ∃ y ∈ J, (1 + x) * (1 + y) = 1 := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := hsurj hx
  obtain ⟨u, hu⟩ := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.1 (hI hz) 1
  rw [one_mul] at hu
  have hu1 : (↑u⁻¹ : U) - 1 ∈ I := by
    have : (↑u⁻¹ : U) - 1 = -↑u⁻¹ * z := by
      rw [eq_sub_of_add_eq' hu.symm, mul_sub, mul_one, neg_mul, u.inv_mul]
      abel
    exact this ▸ I.mul_mem_left _ hz
  refine ⟨φ (↑u⁻¹ - 1), hmaps hu1, ?_⟩
  rw [← map_one φ, ← map_add, ← map_add, ← map_mul, add_sub_cancel, ← hu, u.mul_inv]

/-- Let `φ : U → B` restrict to a bijection from the left ideal `I` onto `J`. Then `I` lies in the
Jacobson radical of `U` exactly when every element of `J` has a quasi-inverse in `J`. -/
theorem le_jacobson_iff_forall_exists_mul_eq_one (hφ : Set.BijOn φ I J) :
    I ≤ Ring.jacobson U ↔ ∀ x ∈ J, ∃ y ∈ J, (1 + x) * (1 + y) = 1 := by
  refine ⟨φ.forall_exists_mul_eq_one_of_le_jacobson hφ.mapsTo hφ.surjOn, fun h => ?_⟩
  -- Quasi-inverses pull back to `I`, since `φ` is injective there.
  have key : ∀ z ∈ I, ∃ z' ∈ I, (1 + z) * (1 + z') = 1 := fun z hz => by
    obtain ⟨y, hy, hxy⟩ := h _ (hφ.mapsTo hz)
    obtain ⟨z', hz', rfl⟩ := hφ.surjOn hy
    refine ⟨z', hz', sub_eq_zero.1 (hφ.injOn ?_ I.zero_mem ?_)⟩
    · have : (1 + z) * (1 + z') - 1 = z + z' + z * z' := by noncomm_ring
      exact this ▸ I.add_mem (I.add_mem hz hz') (I.mul_mem_left _ hz')
    · rw [map_sub, map_mul, map_add, map_add, map_one, hxy, sub_self, map_zero]
  refine fun z hz => TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.2 fun w => ?_
  -- The right inverse `1 + z'` of `1 + w * z` has a right inverse itself, so both are units.
  obtain ⟨z', hz', h₁⟩ := key _ (I.mul_mem_left w hz)
  obtain ⟨z'', _, h₂⟩ := key z' hz'
  exact isUnit_iff_exists.2 ⟨_, h₁, (left_inv_eq_right_inv h₁ h₂).symm ▸ h₂⟩

end RingHom
