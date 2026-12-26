/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Presenting an adic algebra by monomials and coefficient maps

For a map from an algebra free as a module, coefficient extractions on the target
suffice to reflect divisibility. If the target is complete and the map is
surjective modulo `p`, this gives an algebra isomorphism after completion.
The coefficient maps need not collectively distinguish elements of the target.
-/

public noncomputable section

namespace AdicCompletion

open _root_.Ideal

variable {κ A R S : Type*} [CommRing A] [CommRing R] [CommRing S]
  [Algebra A R] [Algebra A S] (b : Module.Basis κ A R) (f : R →ₐ[A] S)
  (hc : ∀ i, ∃ L : S →ₗ[A] A, ∀ j, L (f (b j)) = b.repr (b j) i)

include b hc in
/-- Extracting each basis coefficient in the target reflects divisibility by a natural number. -/
theorem natCast_dvd_of_basis_coords (m : ℕ) {x : R} (h : (m : S) ∣ f x) :
    (m : R) ∣ x := by
  obtain ⟨y, hy⟩ := h
  have hdiv (i : κ) : (m : A) ∣ b.repr x i := by
    obtain ⟨L, hl⟩ := hc i
    have he : L.comp f.toLinearMap = b.coord i := b.ext hl
    change (m : A) ∣ b.coord i x
    rw [← he, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hy, ← nsmul_eq_mul,
      map_nsmul, nsmul_eq_mul]
    exact dvd_mul_right _ _
  obtain ⟨c, hc'⟩ : b.repr x ∈ Set.range (Finsupp.mapRange ((m : A) * ·) (mul_zero _)) := by
    rw [Finsupp.range_mapRange]
    exact fun i ↦ (hdiv i).imp fun _ hi ↦ hi.symm
  have hm : Finsupp.mapRange ((m : A) * ·) (mul_zero _) c = m • c :=
    Finsupp.ext fun _ ↦ by simp [nsmul_eq_mul]
  refine ⟨b.repr.symm c, ?_⟩
  rw [← b.repr.symm_apply_apply x, ← hc', hm, map_nsmul, nsmul_eq_mul]

/-- A map surjective modulo `p` and reflecting divisibility by natural numbers
identifies its source completion with its complete target. -/
theorem exists_equiv_of_natCast_dvd (p : ℕ) [IsAdicComplete (span {(p : S)}) S]
    (hd : ∀ (m : ℕ) (x : R), (m : S) ∣ f x → (m : R) ∣ x)
    (hs : ∀ y : S, ∃ x, (p : S) ∣ y - f x) :
    ∃ e : AdicCompletion (span {(p : R)}) R ≃ₐ[A] S,
      ∀ x, e (of (span {(p : R)}) R x) = f x := by
  have h₁ : ∀ y : S, ∃ x, f p ∣ y - f x := by
    rw [map_natCast]
    exact hs
  have h₂ (n : ℕ) (x : R) : f p ^ n ∣ f x → (p : R) ^ n ∣ x := by
    rw [map_natCast, ← Nat.cast_pow, ← Nat.cast_pow]
    exact hd _ x
  have : IsAdicComplete (span {f p}) S := by
    rw [map_natCast]
    infer_instance
  let g := mapEquivOfSpanSingleton f (I := span {(p : R)}) rfl h₁ h₂
  refine ⟨g.trans ((ofAlgEquiv (span {f p})).restrictScalars A).symm, fun x ↦ ?_⟩
  simp [g]

include b hc in
/-- Coordinate extraction and surjectivity modulo `p` identify the completion. -/
theorem exists_equiv_of_basis_coords (p : ℕ) [IsAdicComplete (span {(p : S)}) S]
    (hs : ∀ y : S, ∃ x, (p : S) ∣ y - f x) :
    ∃ e : AdicCompletion (span {(p : R)}) R ≃ₐ[A] S,
      ∀ x, e (of (span {(p : R)}) R x) = f x :=
  exists_equiv_of_natCast_dvd f p (fun m _ ↦ natCast_dvd_of_basis_coords b f hc m) hs

end AdicCompletion
