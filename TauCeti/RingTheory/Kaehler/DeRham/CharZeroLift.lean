/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.Basic
public import TauCeti.RingTheory.Kaehler.DeRham.Basic
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Regular.NatCast
import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.Etale.FrobeniusLift.Basic
import TauCeti.RingTheory.Kaehler.DeRham.Surjective
import TauCeti.RingTheory.Smooth.CharZeroLift

/-!
# Differential forms on lifts to characteristic zero

Let `F` be a finitely generated field extension of `𝔽_p`. By
`TauCeti.exists_formallySmooth_int_ker_eq_span`, it is the reduction modulo `p` of a flat, formally
smooth `ℤ`-algebra `R`. The `p`-adic completion `A` of `R` has a Frobenius lift, so it is a
`δ`-ring with `A / p = F`.

This file does not address whether the absolute differential forms on `A` are `p`-torsion-free. But
`A` and `R` have the same quotients modulo powers of `p`, and the forms on `R` are `p`-torsion-free.
So one can still divide by `p` in the forms on `A` modulo every power of `p`.

## Main results

* `TauCeti.KaehlerDeRham.exists_deltaRing_ker_eq_span`: a finitely generated field extension of
  `𝔽_p` is `A / p` for a `δ`-ring `A` such that `p y ∈ p ^ (j + 1) Ω` implies `y ∈ p ^ j Ω` for the
  forms `y` on `A`.

## References

* S. Bloch and K. Kato, *p-adic étale cohomology*, Publ. Math. IHÉS **63** (1986), §1.
-/

public section

open KaehlerDifferential

universe u

namespace TauCeti.KaehlerDeRham

/-- A finitely generated field extension `F` of `𝔽_p` is the quotient `A / p` of a `δ`-ring `A` such
that `p y ∈ p ^ (j + 1) Ω` implies `y ∈ p ^ j Ω` for the differential forms `y` on `A`. -/
theorem exists_deltaRing_ker_eq_span (p : ℕ) [hp : Fact p.Prime] {F : Type u} [Field F]
    [Algebra (ZMod p) F] [Algebra.EssFiniteType (ZMod p) F] :
    ∃ (A : Type u) (_ : CommRing A) (_ : DeltaRing p A) (f : A →ₐ[ℤ] F),
      Function.Surjective f ∧ RingHom.ker (f : A →+* F) = Ideal.span {(p : A)} ∧
      ∀ (j : ℕ) (y : ExteriorAlgebra A Ω[A⁄ℤ]), (∃ z, p • y = p ^ (j + 1) • z) →
        ∃ z, y = p ^ j • z := by
  obtain ⟨R, _, π, _, _, hπ, hker⟩ := exists_formallySmooth_int_ker_eq_span p (F := F)
  let I : Ideal R := Ideal.span {(p : R)}
  let A := AdicCompletion I R
  have hI : I.FG := ⟨{(p : R)}, by simp [I]⟩
  obtain ⟨φ, -, hφ⟩ := (DeltaRing.isFrobeniusLift_id_int (p := p)).exists_adicCompletion (R := R)
  have hregR : IsRegular (p : R) := isRegular_natCast.mpr fun a b hab ↦
    smul_right_injective _ (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℤ) ≠ 0)
      (by simpa only [Nat.cast_smul_eq_nsmul] using hab)
  have hreg : IsRegular (p : A) := by simpa [A, I] using hregR.adicCompletion
  let _ : DeltaRing p A := .ofFrobeniusLift hreg φ hφ
  let v (m : ℕ) : A →ₐ[ℤ] R ⧸ I ^ m := (AdicCompletion.evalₐ I m).restrictScalars ℤ
  have hv (m : ℕ) : Function.Surjective (v m) := AdicCompletion.surjective_evalₐ I m
  have hkv (m : ℕ) : RingHom.ker (v m : A →+* R ⧸ I ^ m) = Ideal.span {((p ^ m : ℕ) : A)} := by
    refine (AdicCompletion.ker_evalₐ_eq_map_pow hI m).trans ?_
    rw [Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton, map_pow, map_natCast,
      Nat.cast_pow]
  let q : R ⧸ I ^ 1 ≃+* F := (Ideal.quotEquivOfEq (by rw [pow_one, hker])).trans
    (RingHom.quotientKerEquivOfSurjective hπ)
  refine ⟨A, inferInstance, inferInstance,
    ((q : R ⧸ I ^ 1 →+* F).comp (v 1 : A →+* R ⧸ I ^ 1)).toIntAlgHom, q.surjective.comp (hv 1),
    (RingHom.ker_comp_of_injective _ (f := (q : R ⧸ I ^ 1 →+* F)) q.injective).trans
      (by rw [hkv, pow_one]), fun j y hy ↦ ?_⟩
  refine exists_eq_pow_nsmul_of_nsmul_eq (u := Ideal.Quotient.mkₐ ℤ (I ^ (j + 1)))
    (Ideal.Quotient.mkₐ_surjective _ _) (hv (j + 1)) ?_ (hkv (j + 1)) ?_ hy
  · refine (Ideal.Quotient.mkₐ_ker ℤ _).trans ?_
    rw [Ideal.span_singleton_pow, Nat.cast_pow]
  · have : Module.Flat ℤ (ExteriorAlgebra R Ω[R⁄ℤ]) := .trans ℤ R _
    exact fun a b hab ↦ smul_right_injective _ (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℤ) ≠ 0)
      (by simpa only [Nat.cast_smul_eq_nsmul] using hab)

end TauCeti.KaehlerDeRham
