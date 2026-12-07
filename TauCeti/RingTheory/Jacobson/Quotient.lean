/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.Jacobson.Semiprimary
public import Mathlib.Data.Matrix.Mul
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Equivalences and dimension of Jacobson radical quotients

A ring equivalence preserves the Jacobson radical, descends to the quotients by the Jacobson
radicals, and so carries semiprimary rings to semiprimary rings. A surjective ring homomorphism
whose kernel lies in the Jacobson radical also descends: it identifies the radical quotient of its
source with that of its target. When an algebra is isomorphic to a semisimple algebra, its radical
quotient has the dimension of that algebra.
-/

public section

/-- A ring equivalence preserves membership in the Jacobson radical. -/
@[simp]
theorem RingEquiv.apply_mem_jacobson_iff {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) {x : R} :
    e x ∈ Ring.jacobson S ↔ x ∈ Ring.jacobson R := by
  -- `Ring.jacobson R` is `Module.jacobson R R`, and membership in a comap is membership of the
  -- image.
  exact SetLike.ext_iff.mp
    (Module.comap_jacobson_of_bijective (f := (e : R →+* S).toSemilinearMap) e.bijective) x

/-- A ring equivalence descends to an equivalence of the quotients by the Jacobson radicals. -/
def RingEquiv.quotientJacobsonCongr {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    R ⧸ Ring.jacobson R ≃+* S ⧸ Ring.jacobson S :=
  Ideal.quotientEquiv _ _ e (by
    rw [Ideal.map_eq_submodule_map, Module.map_jacobson_of_bijective e.bijective])

/-- The induced equivalence sends the class of an element to the class of its image. -/
@[simp]
theorem RingEquiv.quotientJacobsonCongr_mk {R S : Type*} [Ring R] [Ring S]
    (e : R ≃+* S) (r : R) :
    e.quotientJacobsonCongr (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ (e r) :=
  Ideal.quotientEquiv_mk _ _ e _ r

/-- A surjective ring homomorphism whose kernel lies in the Jacobson radical induces an isomorphism
of the quotients by the Jacobson radicals: the radical of the source is the preimage of the radical
of the target (`TauCeti.Ring.comap_jacobson_of_ker_le`). -/
noncomputable def RingHom.quotientJacobsonEquivOfSurjective {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (hf : Function.Surjective f) (h : RingHom.ker f ≤ Ring.jacobson R) :
    R ⧸ Ring.jacobson R ≃+* S ⧸ Ring.jacobson S :=
  (Ideal.quotEquivOfEq (by
    rw [← RingHom.comap_ker, Ideal.mk_ker, TauCeti.Ring.comap_jacobson_of_ker_le hf h])).trans
    (((Ideal.Quotient.mk (Ring.jacobson S)).comp f).quotientKerEquivOfSurjective
      (Ideal.Quotient.mk_surjective.comp hf))

/-- The induced isomorphism of radical quotients sends the class of an element to the class of its
image. -/
@[simp]
theorem RingHom.quotientJacobsonEquivOfSurjective_mk {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (hf : Function.Surjective f) (h : RingHom.ker f ≤ Ring.jacobson R) (r : R) :
    f.quotientJacobsonEquivOfSurjective hf h (Ideal.Quotient.mk _ r) =
      Ideal.Quotient.mk _ (f r) := by
  simp [quotientJacobsonEquivOfSurjective, Ideal.quotEquivOfEq_mk,
    quotientKerEquivOfSurjective_apply_mk]

/-- **Semiprimarity transfers along a ring equivalence.** -/
theorem RingEquiv.isSemiprimaryRing {R S : Type*} [Ring R] [Ring S] [IsSemiprimaryRing R]
    (e : R ≃+* S) : IsSemiprimaryRing S where
  isSemisimpleRing := e.quotientJacobsonCongr.isSemisimpleRing
  isNilpotent := by
    -- `e.symm` carries each power of the radical of `S` into the same power of that of `R`.
    have key (n : ℕ) (y : S) (hy : y ∈ Ring.jacobson S ^ n) : e.symm y ∈ Ring.jacobson R ^ n := by
      induction n generalizing y with
      | zero => rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
      | succ n ih =>
        rw [Submodule.pow_succ] at hy
        refine Submodule.mul_induction_on hy (fun a ha b hb => ?_) (fun a b ha hb => ?_)
        · rw [map_mul, Submodule.pow_succ]
          exact Ideal.mul_mem_mul (ih a ha) (e.symm.apply_mem_jacobson_iff.mpr hb)
        · rw [map_add]
          exact add_mem ha hb
    obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := R)
    refine ⟨n, eq_bot_iff.mpr fun y hy => ?_⟩
    have hy' := key n y hy
    rw [hn, Submodule.zero_eq_bot, Submodule.mem_bot, map_eq_zero_iff _ e.symm.injective] at hy'
    exact (Submodule.mem_bot S).mpr hy'

/-- If an algebra is isomorphic to a semisimple algebra, its quotient by the Jacobson radical
has the same dimension over the base as the semisimple algebra. -/
theorem AlgEquiv.finrank_quotient_jacobson_eq {k A B : Type*} [CommSemiring k]
    [Ring A] [Ring B] [Algebra k A] [Algebra k B] [IsSemisimpleRing B] (e : A ≃ₐ[k] B) :
    Module.finrank k (A ⧸ Ring.jacobson A) = Module.finrank k B := by
  have : IsSemisimpleRing A := e.toRingEquiv.isSemisimpleRing_iff.mpr inferInstance
  exact ((Ideal.quotientEquivAlgOfEq k (IsSemisimpleRing.jacobson_eq_bot A)).trans
    ((AlgEquiv.quotientBot k A).trans e)).toLinearEquiv.finrank_eq

namespace TauCeti

universe u

/-- **The radical quotient of a finite ring.** For a finite ring `A`, the quotient `A ⧸ J(A)` by
the Jacobson radical is a finite product `∏ᵢ Mat_{nᵢ}(Kᵢ)` of matrix rings of positive size over
finite fields. -/
theorem exists_ringEquiv_quotient_jacobson_pi_matrix_field (A : Type u) [Ring A] [Finite A] :
    ∃ (r : ℕ) (K : Fin r → Type u) (_ : ∀ i, Field (K i)) (_ : ∀ i, Finite (K i))
      (n : Fin r → ℕ), (∀ i, NeZero (n i)) ∧
      Nonempty (A ⧸ Ring.jacobson A ≃+* ∀ i, Matrix (Fin (n i)) (Fin (n i)) (K i)) := by
  have : IsArtinianRing A := isArtinian_of_finite
  have : Finite (A ⧸ Ring.jacobson A) := .of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨r, D, d, _, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing (A ⧸ Ring.jacobson A)
  -- Each `D i` is finite, being the image of the top-left entry of the `i`-th block; so it is a
  -- field by Wedderburn's little theorem.
  have hD (i : Fin r) : Finite (D i) := by
    have : Finite (∀ i, Matrix (Fin (d i)) (Fin (d i)) (D i)) := .of_equiv _ e.toEquiv
    exact .of_surjective (fun x : ∀ i, Matrix (Fin (d i)) (Fin (d i)) (D i) ↦ x i 0 0)
      fun y ↦ ⟨Pi.single i (Matrix.of fun _ _ ↦ y), by simp⟩
  exact ⟨r, D, fun i ↦ littleWedderburn (D i), hD, d, hd, ⟨e⟩⟩

end TauCeti
