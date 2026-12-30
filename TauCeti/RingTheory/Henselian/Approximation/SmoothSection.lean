/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Henselian.SmoothSection
public import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.Henselian.Ideal

/-!
# Approximation of sections on a smooth open

Let `B` be an `A`-algebra and `L` an ideal of `B` such that `B[1/g]` is smooth over `A` for
every `g ∈ L`. For a henselian pair `(A, I)`, `Ideal.exists_lift_of_map_eq_top` lifts a
section over `A ⧸ I` sending `L` to the unit ideal to a section over `A` with the same property.

For a henselian pair `(A, J)`, `Ideal.exists_approximation_of_map_eq_top` applies this lift
to approximate a section over the `J`-adic completion of `A` modulo any power of `J`.
This is the case of Elkik's approximation theorem (Théorème 2 bis) where the entire completed
section lands in the smooth open.
-/

public section

namespace Ideal

universe u v

/-- For a henselian pair `(A, I)`, a section over `A ⧸ I` landing in the smooth open
complementary to `V(L)` lifts to a section over `A` landing in the same open. -/
theorem exists_lift_of_map_eq_top {A : Type u} [CommRing A] (I : Ideal A)
    [HenselianRing A I] {B : Type v} [CommRing B] [Algebra A B] (L : Ideal B)
    (hsmooth : ∀ g ∈ L, Algebra.Smooth A (Localization.Away g))
    (t : B →ₐ[A] A ⧸ I) (htop : L.map t.toRingHom = ⊤) :
    ∃ e : B →ₐ[A] A, L.map e.toRingHom = ⊤ ∧ (Ideal.Quotient.mkₐ A I).comp e = t := by
  have ht : Function.Surjective t := by
    intro y
    obtain ⟨a, ha⟩ := Ideal.Quotient.mkₐ_surjective A I y
    exact ⟨algebraMap A B a, (t.commutes a).trans ha⟩
  have hone : (1 : A ⧸ I) ∈ L.map t.toRingHom := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨g, hg, htg⟩ := (Ideal.mem_map_iff_of_surjective t.toRingHom ht).mp hone
  have htg' : t g = 1 := htg
  let := hsmooth g hg
  have hunit : IsUnit (t g) := by
    rw [htg']
    exact isUnit_one
  let f : Localization.Away g →ₐ[A] A ⧸ I :=
    IsLocalization.Away.liftAlgHom g hunit
  obtain ⟨p, hp⟩ := TauCeti.HenselianRing.comp_surjective I f
  let i := IsScalarTower.toAlgHom A B (Localization.Away g)
  refine ⟨p.comp i, Ideal.eq_top_of_isUnit_mem _
    (Ideal.mem_map_of_mem (p.comp i).toRingHom hg) ?_, ?_⟩
  · exact (IsLocalization.Away.algebraMap_isUnit g).map p
  · apply AlgHom.ext
    intro b
    have hb := AlgHom.congr_fun hp (algebraMap B (Localization.Away g) b)
    unfold f at hb
    rw [AlgHom.comp_apply, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq] at hb
    exact hb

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
  have htop : L.map t.toRingHom = ⊤ := by
    calc
      _ = (L.map s.toRingHom).map (AdicCompletion.evalₐ J m).toRingHom :=
        (Ideal.map_map s.toRingHom (AdicCompletion.evalₐ J m).toRingHom).symm
      _ = ⊤ := by rw [hs, Ideal.map_top]
  let := Ideal.henselianRing_of_le (Ideal.pow_le_self (I := J) hm)
  obtain ⟨e, he, heq⟩ := (J ^ m).exists_lift_of_map_eq_top L hsmooth t htop
  refine ⟨e, he, AlgHom.ext fun b ↦ ?_⟩
  have hb := AlgHom.congr_fun heq b
  rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at hb
  have hred : AdicCompletion.evalₐ J m (s b) = Ideal.Quotient.mk (J ^ m) (e b) := hb.symm
  exact (AdicCompletion.evalₐ_eq_mk_of_le (le_max_right 1 n) hred).symm

end Ideal
