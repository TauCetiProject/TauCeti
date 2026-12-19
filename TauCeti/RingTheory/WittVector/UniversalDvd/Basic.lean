/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Regular.Defs
public import Mathlib.RingTheory.WittVector.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.WittVector.MapEquiv

/-!
# Adjoining quotients of Witt vectors

For a family of Witt vectors `a x` and a common divisor `ξ`, adjoin variables for all the
coordinates of the quotients `z x` and impose the equations `a x = ξ * z x` coordinatewise.
A map to a ring where `ξ` becomes regular and divides every `a x` extends uniquely.

This is the algebraic step in constructing a universal perfectoid algebra of a quotient.
When `ξ` generates the kernel of Fontaine's map, making `a x` divisible by `ξ` makes its
image vanish in the untilt.
-/

public section

namespace WittVector

open MvPolynomial

universe u v

/-- Adjoin quotients of a family of Witt vectors by a common denominator, with the universal
property for targets where the image of the denominator is regular. -/
theorem exists_universal_dvd_algebra {p : ℕ} [Fact p.Prime] {k ι : Type u} [CommRing k]
    (ξ : WittVector p k) (a : ι → WittVector p k) :
    ∃ (B : Type u) (_ : CommRing B) (j : k →+* B),
      (∀ x, map j ξ ∣ map j (a x)) ∧
      ∀ (T : Type v) [CommRing T] (f : k →+* T), IsRegular (map f ξ) →
        (∀ x, map f ξ ∣ map f (a x)) → ∃! g : B →+* T, g.comp j = f := by
  let z (x : ι) : WittVector p (MvPolynomial (ι × ℕ) k) := mk p fun n ↦ X (x, n)
  let r (i : ι × ℕ) := (map C (a i.1)).coeff i.2 - (map C ξ * z i.1).coeff i.2
  let I := Ideal.span (Set.range r)
  let q := Ideal.Quotient.mk I
  let j := q.comp C
  have he (x : ι) : map j (a x) = map j ξ * map q (z x) := by
    simp only [j, WittVector.map_comp, RingHom.comp_apply]
    rw [← map_mul]
    refine ext fun n ↦ ?_
    rw [map_coeff, map_coeff]
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_range_self (f := r) (x := (x, n)))
  refine ⟨_, _, j, fun x ↦ ⟨_, he x⟩, ?_⟩
  intro T _ f hξ ha
  choose b hb using ha
  let F := eval₂Hom f (fun i : ι × ℕ ↦ (b i.1).coeff i.2)
  have hc : F.comp C = f := eval₂Hom_comp_C _ _
  have hz (x : ι) : map F (z x) = b x :=
    ext fun n ↦ eval₂Hom_X' _ _ (x, n)
  have hFC (w : WittVector p k) : map F (map C w) = map f w := by
    rw [← RingHom.comp_apply, ← WittVector.map_comp, hc]
  have hI : I ≤ RingHom.ker F := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨⟨x, n⟩, rfl⟩
    simp only [r, SetLike.mem_coe, RingHom.mem_ker]
    rw [map_sub, sub_eq_zero, ← map_coeff, ← map_coeff, map_mul, hz, hFC, hFC, hb]
  refine ⟨Ideal.Quotient.lift I F (fun _ h ↦ RingHom.mem_ker.mp (hI h)), ?_, ?_⟩
  · exact hc
  · intro g hg
    apply Ideal.Quotient.ringHom_ext
    rw [Ideal.Quotient.lift_comp_mk]
    refine MvPolynomial.ringHom_ext (fun t ↦ DFunLike.congr_fun (hg.trans hc.symm) t) ?_
    rintro ⟨x, n⟩
    have h := congrArg (map g) (he x)
    rw [map_mul, ← RingHom.comp_apply (map g) (map j), ← RingHom.comp_apply (map g) (map j),
      ← RingHom.comp_apply (map g) (map q), ← WittVector.map_comp, ← WittVector.map_comp] at h
    rw [hg, hb] at h
    exact congrArg (fun w : WittVector p T ↦ w.coeff n) ((hξ.left h).symm.trans (hz x).symm)

end WittVector
