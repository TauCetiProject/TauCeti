/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Henselian.SmoothSection
public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.RingTheory.Henselian.Ideal

/-!
# Approximation of sections on a smooth open

For a henselian pair `(A, J)` and an `A`-algebra `B`, suppose each localization of `B` away
from an element of an ideal `L` is smooth over `A`. The theorem
`TauCeti.HenselianRing.exists_approximation_of_map_eq_top` approximates an `A`-algebra map
from `B` to the `J`-adic completion of `A` by one to `A` modulo any power of `J`, provided
the original map sends `L` to the unit ideal. The approximating map has the same property.

This is the case of Elkik's approximation theorem (Théorème 2 bis) where the entire completed
section lands in the smooth open.
-/

public section

namespace TauCeti.HenselianRing

universe u v

/-- Let `(A, J)` be a henselian pair and `B` an `A`-algebra. Suppose `B[1/g]` is smooth over
`A` for every `g ∈ L`. If the `A`-algebra map `s` to the `J`-adic completion of `A` sends
`L` to the unit ideal, then for every `n` there is an `A`-algebra map to `A` sending `L`
to the unit ideal and agreeing with `s` modulo `J ^ n`. -/
theorem exists_approximation_of_map_eq_top {A : Type u} [CommRing A] (J : Ideal A)
    [HenselianRing A J] {B : Type v} [CommRing B] [Algebra A B] (L : Ideal B)
    (hsmooth : ∀ g ∈ L, Algebra.Smooth A (Localization.Away g))
    (s : B →ₐ[A] AdicCompletion J A) (hs : L.map s.toRingHom = ⊤) (n : ℕ) :
    ∃ e : B →ₐ[A] A, L.map e.toRingHom = ⊤ ∧
      (Ideal.Quotient.mkₐ A (J ^ n)).comp e = (AdicCompletion.evalₐ J n).comp s := by
  -- A positive exponent keeps the lifting ideal inside J, even when n = 0.
  let m := max 1 n
  have hm : m ≠ 0 := Nat.ne_of_gt (le_max_left 1 n)
  let t := (AdicCompletion.evalₐ J m).comp s
  have ht : Function.Surjective t := by
    intro y
    obtain ⟨a, ha⟩ := Ideal.Quotient.mkₐ_surjective A (J ^ m) y
    exact ⟨algebraMap A B a, (t.commutes a).trans ha⟩
  have htop : L.map t.toRingHom = ⊤ := by
    calc
      _ = (L.map s.toRingHom).map (AdicCompletion.evalₐ J m).toRingHom :=
        (Ideal.map_map s.toRingHom (AdicCompletion.evalₐ J m).toRingHom).symm
      _ = ⊤ := by rw [hs, Ideal.map_top]
  have hone : (1 : A ⧸ J ^ m) ∈ L.map t.toRingHom := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨g, hg, htg⟩ := (Ideal.mem_map_iff_of_surjective t.toRingHom ht).mp hone
  have htg' : t g = 1 := htg
  let := hsmooth g hg
  let := Ideal.henselianRing_of_le (Ideal.pow_le_self (I := J) hm)
  have hunit : IsUnit (t g) := by
    rw [htg']
    exact isUnit_one
  let f : Localization.Away g →ₐ[A] A ⧸ J ^ m :=
    IsLocalization.Away.liftAlgHom g hunit
  obtain ⟨p, hp⟩ := comp_surjective (J ^ m) f
  let i := IsScalarTower.toAlgHom A B (Localization.Away g)
  refine ⟨p.comp i, Ideal.eq_top_of_isUnit_mem _
    (Ideal.mem_map_of_mem (p.comp i).toRingHom hg) ?_, ?_⟩
  · exact (IsLocalization.Away.algebraMap_isUnit g).map p
  · apply AlgHom.ext
    intro b
    have hb := AlgHom.congr_fun hp (algebraMap B (Localization.Away g) b)
    unfold f at hb
    rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, IsLocalization.Away.liftAlgHom_apply,
      IsLocalization.Away.lift_eq] at hb
    have hred : AdicCompletion.evalₐ J m (s b) =
        Ideal.Quotient.mk (J ^ m) (p (i b)) := hb.symm
    exact (AdicCompletion.evalₐ_eq_mk_of_le (le_max_right 1 n) hred).symm

end TauCeti.HenselianRing
