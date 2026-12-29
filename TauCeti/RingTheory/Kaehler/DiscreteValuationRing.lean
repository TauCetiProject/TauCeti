/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.RingTheory.PowerBasis
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.LocalRing.Monogenic
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient

/-!
# Differentials of a discrete valuation ring over a local ring

Let `R` be a local ring, and let `A` be a discrete valuation ring over `R` with the same residue
field. For a uniformizer `π` of `A`, the annihilator of `d π` in `Ω[A⁄R]` is bounded in terms of the
maximal ideal `𝔪` of `R`: if `c dπ = 0`, then `π c` lies in the extension of `𝔪` to `A`. No
finiteness is needed. The reason is that if `𝔪` maps into `(π ^ n)`, then the ring `A / (π ^ n)` has
a derivation over `R` that sends `π` to `π`.

## Main results

* `TauCeti.IsLocalRing.pow_dvd_mul_of_smul_D_eq_zero`: if `𝔪` maps into `(π ^ n)` and `c dπ = 0`,
  then `π ^ n` divides `π c`. Here `A` can be any local ring whose maximal ideal is `(π)`.
* `TauCeti.IsDiscreteValuationRing.span_singleton_mul_torsionOf_D_le`: `π` times the annihilator of
  `d π` is contained in the extension of `𝔪`.
-/

public section

open IsLocalRing Polynomial

namespace TauCeti

/-- Let `R → A` be a local homomorphism of local rings with the same residue field, let `π` generate
the maximal ideal of `A`, and let the maximal ideal of `R` map into `(π ^ n)`. If `c dπ = 0`, then
`π ^ n` divides `π c`. -/
theorem IsLocalRing.pow_dvd_mul_of_smul_D_eq_zero {R A : Type*} [CommRing R] [IsLocalRing R]
    [CommRing A] [IsLocalRing A] [Algebra R A] [IsLocalHom (algebraMap R A)]
    (hres : Function.Surjective (algebraMap (ResidueField R) (ResidueField A)))
    {π : A} (hπ : maximalIdeal A = Ideal.span {π}) {n : ℕ}
    (hn : (maximalIdeal R).map (algebraMap R A) ≤ Ideal.span {π ^ n}) {c : A}
    (hc : c • KaehlerDifferential.D R A π = 0) : π ^ n ∣ π * c := by
  -- Polynomials in `π` represent every class modulo `π ^ n`, so the derivation `X d/dX` of `R[X]`
  -- induces a derivation `δ` of `A ⧸ (π ^ n)` over `R`, with `δ π = π`.
  let f : R[X] →ₐ[R] A ⧸ Ideal.span {π ^ n} := (Ideal.Quotient.mkₐ R _).comp (aeval π)
  have hfg (g : R[X]) : f g = Ideal.Quotient.mk _ (aeval π g) := by simp [f]
  have hf0 (g : R[X]) : f g = 0 ↔ π ^ n ∣ aeval π g := by rw [hfg, Ideal.Quotient.eq_zero_iff_dvd]
  have hf : Function.Surjective f := fun x ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, hy, hay⟩ := IsLocalRing.exists_mem_span_pow_sub_mem (I := ⊥)
      (surjective_algebraMap_residueField_iff.1 hres) (by rw [bot_sup_eq, hπ]) n a
    obtain ⟨g, -, rfl⟩ := PowerBasis.mem_span_pow'.mp hy
    rw [bot_sup_eq] at hay
    exact ⟨g, (hfg g).trans (Ideal.Quotient.eq.mpr hay).symm⟩
  have hd (g : R[X]) (hg : f g = 0) : f (mkDerivation R (X : R[X]) g) = 0 := by
    rw [mkDerivation_apply, smul_eq_mul, mul_comm, hf0, map_mul, aeval_X]
    exact IsLocalRing.pow_dvd_mul_aeval_derivative hn ((hf0 g).mp hg)
  have hδ := Derivation.liftOfSurjective_apply hf hd X
  rw [mkDerivation_X, hfg, aeval_X] at hδ
  have h := congrArg
    ((Derivation.liftOfSurjective hf hd).compAlgebraMap A).liftKaehlerDifferential hc
  rw [map_smul, map_zero, Derivation.liftKaehlerDifferential_comp_D,
    Derivation.compAlgebraMap_apply, Ideal.Quotient.algebraMap_eq, hδ, Algebra.smul_def,
    Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_dvd, mul_comm] at h
  exact h

/-- Let `R` be a local ring, let `A` be a discrete valuation ring over `R` with the residue field of
`R`, and let `π` be a uniformizer of `A`. Then `π` times the annihilator of `dπ` in `Ω[A⁄R]` is
contained in the extension of the maximal ideal of `R`. -/
theorem IsDiscreteValuationRing.span_singleton_mul_torsionOf_D_le {R A : Type*} [CommRing R]
    [IsLocalRing R] [CommRing A] [IsDomain A] [_root_.IsDiscreteValuationRing A] [Algebra R A]
    [IsLocalHom (algebraMap R A)]
    (hres : Function.Surjective (algebraMap (ResidueField R) (ResidueField A)))
    {π : A} (hπ : Irreducible π) :
    Ideal.span {π} * Ideal.torsionOf A Ω[A⁄R] (KaehlerDifferential.D R A π) ≤
      (maximalIdeal R).map (algebraMap R A) := by
  rw [Ideal.span_singleton_mul_le_iff]
  intro c hc
  rw [Ideal.mem_torsionOf_iff] at hc
  -- It suffices that every power of `π` that divides the maximal ideal of `R` divides `π c`.
  obtain ⟨r, hr⟩ := IsPrincipalIdealRing.principal ((maximalIdeal R).map (algebraMap R A))
  rw [Ideal.submodule_span_eq] at hr
  rw [hr, Ideal.mem_span_singleton, hπ.dvd_iff_forall_pow_dvd]
  exact fun n hn ↦ IsLocalRing.pow_dvd_mul_of_smul_D_eq_zero hres hπ.maximalIdeal_eq
    (hr.trans_le (Ideal.span_singleton_le_span_singleton.mpr hn)) hc

end TauCeti
