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

For a henselian pair `(A, J)` and an `A`-algebra `B`, suppose `B[1/g]` is smooth over `A`
for every `g` in an ideal `L` of `B`. The theorem `Ideal.exists_approximation_of_map_eq_top`
approximates a section over the `J`-adic completion sending `L` to the unit ideal by a section
over `A` with the same property, modulo any power of `J`. It applies the quotient lift
`Ideal.exists_lift_of_map_eq_top` at a positive power of `J`.
This is the case of Elkik's approximation theorem (Théorème 2 bis) where the entire completed
section lands in the smooth open.

## References

* R. Elkik, *Solutions d'équations à coefficients dans un anneau hensélien*, Ann. Sci. École
  Norm. Sup. (4) 6 (1973), 553–603, §II, Théorème 2 bis.
-/

public section

namespace Ideal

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
