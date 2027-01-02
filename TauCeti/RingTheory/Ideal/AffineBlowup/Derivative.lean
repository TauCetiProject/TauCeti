/-
Copyright (c) 2027 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.Ideal.AffineBlowup.Basic
public import TauCeti.RingTheory.Derivation.ExceptionalFactor
import TauCeti.RingTheory.Derivation.Localization

/-!
# Derivative ideals on affine blowup charts

Multiplying a derivation on the base by the exceptional parameter gives a derivation on
the chart. The resulting comparison of derivative ideals is the affine blowup calculation
in Bierstone and Milman's derivative-transform argument for maximal contact.
-/

public section

open Function TauCeti.Localization

variable {k A S : Type*} [CommRing k] [CommRing A] [CommRing S]
  [Algebra k A] [Algebra A S] [Algebra k S] [IsScalarTower k A S]
  (P : Ideal A) (a : A) [IsLocalization.Away a S]

/-- After multiplication by the exceptional parameter, a derivation lifts to the
affine blowup chart. -/
theorem _root_.Derivation.exists_affineBlowup_apply_algebraMap
    (D : Derivation k A A) :
    ∃ E : Derivation k (P.affineBlowup a S) (P.affineBlowup a S), ∀ x : A,
      E (algebraMap A (P.affineBlowup a S) x) =
        algebraMap A (P.affineBlowup a S) a * algebraMap A (P.affineBlowup a S) (D x) := by
  let B := P.affineBlowup a S
  let F : Derivation k S S :=
    algebraMap A S a •
      ((Algebra.linearMap A S).compDer D).extendOfIsLocalization (Submonoid.powers a)
  have hmap (x : A) : F (algebraMap A S x) = algebraMap A S a * algebraMap A S (D x) := by
    simp [F, Derivation.extendOfIsLocalization_algebraMap, Algebra.smul_def]
  have hratio (i : A) :
      F (divBy i a) = algebraMap A S (D i) - divBy i a * algebraMap A S (D a) := by
    apply (IsLocalization.Away.algebraMap_isUnit (S := S) a).mul_left_cancel
    calc
      algebraMap A S a * F (divBy i a) =
          F (algebraMap A S a * divBy i a) - divBy i a * F (algebraMap A S a) := by
        rw [F.leibniz]
        simp
      _ = algebraMap A S a * (algebraMap A S (D i) - divBy i a * algebraMap A S (D a)) := by
        rw [algebraMap_mul_divBy, hmap, hmap]
        ring
  have hmem {x : S} (hx : x ∈ B) : F x ∈ B := by
    simp only [B, Ideal.affineBlowup_def] at hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i, hi, rfl⟩ := hy
      rw [hratio]
      exact B.sub_mem (B.algebraMap_mem _) (B.mul_mem
        (Ideal.divBy_mem_affineBlowup hi) (B.algebraMap_mem _))
    | algebraMap r => rw [hmap]; exact B.mul_mem (B.algebraMap_mem _) (B.algebraMap_mem _)
    | add x y _ _ hx hy => rw [map_add]; exact B.add_mem hx hy
    | mul x y hx hy hx' hy' =>
      rw [F.leibniz]
      exact B.add_mem (B.mul_mem (by simpa only [B, Ideal.affineBlowup_def] using hx) hy')
        (B.mul_mem (by simpa only [B, Ideal.affineBlowup_def] using hy) hx')
  let E : Derivation k B B :=
    { toFun := fun x ↦ ⟨F x, hmem x.property⟩
      map_add' := fun x y ↦ Subtype.ext (F.map_add x y)
      map_smul' := fun r x ↦ Subtype.ext (F.map_smul r (x : S))
      map_one_eq_zero' := Subtype.ext F.map_one_eq_zero
      leibniz' := fun x y ↦ Subtype.ext (F.leibniz (x : S) (y : S)) }
  exact ⟨E, fun x ↦ Subtype.ext (hmap x)⟩

namespace Ideal

/-- On an affine blowup chart, suppose the extension of `I` is contained in the product of
`J` with the `(n + j)`th exceptional power. The extension of the `j`-fold derivative ideal
of `I` is then contained in the product of the `j`-fold derivative ideal of `J` with the
`n`th exceptional power. -/
theorem map_iterate_derivativeIdeal_le_affineBlowup
    (I : Ideal A) {J : Ideal (P.affineBlowup a S)} (j n : ℕ)
    (h : I.map (algebraMap A (P.affineBlowup a S)) ≤
      span {algebraMap A (P.affineBlowup a S) a} ^ (n + j) * J) :
    ((derivativeIdeal k)^[j] I).map (algebraMap A (P.affineBlowup a S)) ≤
      span {algebraMap A (P.affineBlowup a S) a} ^ n * ((derivativeIdeal k)^[j] J) :=
  I.map_iterate_derivativeIdeal_le_span_singleton_pow_mul _ a
    (P.isRegular_algebraMap_affineBlowup (a := a) (S := S)).left
    (fun D ↦ D.exists_affineBlowup_apply_algebraMap P a) J j n h

end Ideal
