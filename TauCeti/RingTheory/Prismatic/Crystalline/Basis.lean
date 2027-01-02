/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Crystalline.Factorization
public import TauCeti.RingTheory.DividedPowers.Padic.PrincipalEnvelope.ModBasis
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.Regular.Pair
import TauCeti.RingTheory.Ideal.Quotient.Regular

/-!
# Freeness of the last map in Construction 6.1

For an oriented transversal prism the untwisted structure map makes the
crystalline reduction a free module over `A/(p,I^p)`. The basis indexed by
`k : ℕ` is the reduction of the `kp`-th divided power of the orientation.
-/

public noncomputable section

namespace TauCeti.Prism.Orientation

open periodPDEnvelopeOfIdeal RingTheory.Sequence

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]
  {P : Prism p A} (d : P.Orientation)

/-- In the oriented transversal case the pair in the opposite order is weakly
regular too. -/
theorem isWeaklyRegular_natCast_gen (h : P.IsTransversal) :
    IsWeaklyRegular A [(p : A), d.gen] := by
  have ht := P.isTransversal_iff.mp h
  rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.isLeftRegular_mk_iff, d.ideal_eq] at ht
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
  refine ⟨h.isLeftRegular_natCast.isSMulRegular,
    (isSMulRegular_quotient_iff_mem_of_smul_mem _ d.gen).mpr fun y hy ↦ ?_⟩
  rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top] at hy ⊢
  exact mem_span_singleton_of_mul_mem_swap d.isRegular.left ht hy

variable [Algebra ℤ_[p] A]

local notation "D" => periodPDEnvelopeOfIdeal p P.ideal
local notation "B" => Completion p P.ideal
local notation "E" => A ⧸ (Ideal.span {(p : A)} ⊔ P.ideal ^ p)
local notation "L" => Ideal.span {(p : B)}
local notation "T" => B ⧸ L
local notation "e" => AlgEquiv.symm (presentation p (ideal_eq d))

/-- The principal model maps to the mod-`p` reduction of the completed envelope. -/
def reducePD : periodPDEnvelope p A d.gen →+* T :=
  ((Ideal.Quotient.mk L).comp (algebraMap D B)).comp (e).toRingEquiv.toRingHom

theorem reducePD_apply (x : periodPDEnvelope p A d.gen) :
    d.reducePD x = Ideal.Quotient.mk L (algebraMap D B ((e) x)) := by
  rw [reducePD]; rfl

theorem reducePD_surjective : Function.Surjective d.reducePD := by
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, hy⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (Submodule.fg_span_singleton (p : D)) 1 x
  rw [pow_one, Ideal.map_span_natCast] at hy
  obtain ⟨a, rfl⟩ := (e).surjective y
  exact ⟨a, (d.reducePD_apply a).trans (Ideal.Quotient.eq.mpr hy).symm⟩

theorem natCast_dvd_of_reducePD_eq_zero (x : periodPDEnvelope p A d.gen)
    (hx : d.reducePD x = 0) : (p : periodPDEnvelope p A d.gen) ∣ x := by
  rw [reducePD_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
  have hx' : (p : D) ^ 1 ∣ (e) x :=
    AdicCompletion.natCast_pow_dvd_algebraMap_iff.mp (by rwa [pow_one])
  simpa only [pow_one, map_natCast, AlgEquiv.symm_apply_apply] using map_dvd (e).symm hx'

theorem reducePD_algebraMap (a : A) :
    d.reducePD (algebraMap A _ a) = d.toPDMod (algebraMap A E a) := by
  rw [reducePD_apply, AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply,
    Ideal.Quotient.algebraMap_eq, toPDMod_mk]

/-- **Bhatt–Scholze, Construction 6.1**: an explicit basis for the final arrow. -/
def toPDModBasis (h : P.IsTransversal) :
    letI := d.toPDMod.toAlgebra
    Module.Basis ℕ E T := by
  letI := d.toPDMod.toAlgebra
  refine periodPDEnvelope.modBasis (d.isWeaklyRegular_natCast_gen h) ?_ ?_
    Ideal.Quotient.mk_surjective d.reducePD d.reducePD_surjective
    d.natCast_dvd_of_reducePD_eq_zero d.reducePD_algebraMap
  · rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  · rw [Ideal.Quotient.algebraMap_eq, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_sup_right (Ideal.pow_mem_pow d.gen_mem _)

theorem toPDModBasis_apply (h : P.IsTransversal) (k : ℕ) :
    letI := d.toPDMod.toAlgebra
    d.toPDModBasis h k = d.reducePD (periodPDEnvelope.dp p A d.gen (k * p)) := by
  let := d.toPDMod.toAlgebra
  rw [toPDModBasis, periodPDEnvelope.modBasis_apply]

/-- Freeness does not require any flatness assumption on Frobenius. -/
theorem free_toPDMod (h : P.IsTransversal) :
    letI := d.toPDMod.toAlgebra
    Module.Free E T := by
  let := d.toPDMod.toAlgebra
  exact Module.Free.of_basis (d.toPDModBasis h)

end TauCeti.Prism.Orientation
