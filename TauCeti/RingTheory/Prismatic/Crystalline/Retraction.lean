/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Crystalline.Factorization
import TauCeti.RingTheory.Prismatic.Transversal
import TauCeti.RingTheory.Ideal.Quotient.Regular
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.DividedPowers.FactorialDvdPowIdeal.Prime
import TauCeti.RingTheory.AdicCompletion.Algebra

/-!
# Retraction of the structure map modulo p

For a transversal prism, reduction to `A/I^p` extends to the rational PD envelope:
the quotient is p-torsion-free and the image of each relation has zero p-th
power. After completion and reduction modulo p, this splits the last arrow
in the factorization of the twisted map. In particular, the untwisted map
does not take an orientation into the crystalline ideal of a nonzero ring.
-/

public noncomputable section

namespace TauCeti.Prism

open periodPDEnvelopeOfIdeal

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]
  {P : Prism p A} (h : P.IsTransversal)

local notation "pA" => Ideal.span {(p : A)}
local notation "K" => Ideal.span {(p : A)} ⊔ P.ideal ^ p
local notation "q" => Ideal.Quotient.mk (P.ideal ^ p)

namespace Orientation

include h in
/-- An orientation survives in the first nontrivial thickening modulo `p`. -/
theorem gen_notMem_span_natCast_sup_sq [Nontrivial A] (d : P.Orientation) :
    d.gen ∉ pA ⊔ P.ideal ^ 2 := by
  intro hd
  obtain ⟨x, hx, y, hy, he⟩ := Submodule.mem_sup.mp hd
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hx
  rw [d.ideal_eq, Ideal.span_singleton_pow] at hy
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hy
  have ha : (p : A) * a ∈ P.ideal := by
    rw [eq_sub_of_add_eq he]
    exact P.ideal.sub_mem d.gen_mem
      (P.ideal.mul_mem_right b (P.ideal.pow_mem_of_mem d.gen_mem _ (by decide)))
  have ht := P.isTransversal_iff.mp h
  rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.isLeftRegular_mk_iff] at ht
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp (d.ideal_eq ▸ ht a ha)
  have he' : (p : A) * c + d.gen * b = 1 := d.isRegular.left (by
    change d.gen * _ = d.gen * 1
    rw [mul_one]
    exact Eq.trans (b := (p : A) * (d.gen * c) + d.gen ^ 2 * b) (by ring) he)
  have hj := (Ring.jacobson A).add_mem
    ((Ring.jacobson A).mul_mem_right c P.natCast_mem_jacobson)
    ((Ring.jacobson A).mul_mem_right b (P.ideal_le_jacobson d.gen_mem))
  rw [he'] at hj
  exact not_isUnit_zero (M₀ := A) (by
    simpa using (TauCeti.Ring.isUnit_add_iff_of_mem_jacobson hj).mpr isUnit_neg_one)

end Orientation

variable [Algebra ℤ_[p] A]

local notation "D" => periodPDEnvelopeOfIdeal p P.ideal
local notation "B" => Completion p P.ideal
local notation "L" => Ideal.span {(p : B)}

namespace IsTransversal

omit [Algebra ℤ_[p] A] in
private theorem le_factorialDvdPowIdeal_quot :
    P.ideal ≤ (factorialDvdPowIdeal (A ⧸ P.ideal ^ p)).comap (q) := by
  rw [← Ideal.map_le_iff_le_comap]
  apply le_factorialDvdPowIdeal_of_pow_mem (p := p)
  · have hj := Ring.le_comap_jacobson (q) P.natCast_mem_jacobson
    rwa [Ideal.mem_comap, map_natCast] at hj
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective (q)
      Ideal.Quotient.mk_surjective).mp hx
    refine ⟨0, Ideal.zero_mem _, ?_⟩
    rw [mul_zero, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow hy _

/-- The projection to `A/I^p` extends over the uncompleted envelope. -/
def pdProjection (h : P.IsTransversal) : D →+* A ⧸ P.ideal ^ p :=
  liftOfIsSMulRegular (h.isLeftRegular_natCast_quotient_ideal_pow p).isSMulRegular (q)
    le_factorialDvdPowIdeal_quot

@[simp]
theorem pdProjection_algebraMap (a : A) :
    h.pdProjection (algebraMap A D a) = (q) a := by
  rw [pdProjection, liftOfIsSMulRegular_algebraMap]

omit [Algebra ℤ_[p] A] in
private theorem natCast_eq_zero :
    (p : A ⧸ (K)) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)

/-- The composite of the PD projection with reduction modulo `p` extends by
continuity to the completed envelope. -/
def pdProjectionMod (h : P.IsTransversal) : B →+* A ⧸ (K) :=
  AdicCompletion.liftOfComplete (J := ⊥)
    ((Ideal.Quotient.factor (show P.ideal ^ p ≤ K from le_sup_right)).comp h.pdProjection) (by
      rw [Ideal.map_span_natCast, natCast_eq_zero, Ideal.span_singleton_eq_bot.mpr rfl])

@[simp]
theorem pdProjectionMod_algebraMap (a : A) :
    h.pdProjectionMod (algebraMap A B a) = Ideal.Quotient.mk _ a := by
  rw [IsScalarTower.algebraMap_apply A D B, pdProjectionMod,
    AdicCompletion.liftOfComplete_algebraMap, RingHom.comp_apply, pdProjection_algebraMap,
    Ideal.Quotient.factor_mk]

/-- A retraction of the last arrow of the mod-`p` factorization. -/
def pdRetraction (h : P.IsTransversal) : B ⧸ L →+* A ⧸ (K) :=
  Ideal.Quotient.lift _ h.pdProjectionMod (by
    change L ≤ RingHom.ker _
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast, natCast_eq_zero])

theorem pdRetraction_leftInverse (d : P.Orientation) :
    Function.LeftInverse h.pdRetraction d.toPDMod := by
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Orientation.toPDMod_mk, pdRetraction, Ideal.Quotient.lift_mk, pdProjectionMod_algebraMap]

include h in
/-- The kernel on the base after reduction modulo `p` is precisely `(p) + I^p`. -/
theorem algebraMap_mem_span_natCast_iff (d : P.Orientation) (a : A) :
    algebraMap A B a ∈ L ↔ a ∈ (K) := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← d.toPDMod_mk, ← Ideal.Quotient.eq_zero_iff_mem,
    ← (h.pdRetraction_leftInverse d).injective.eq_iff (a := Ideal.Quotient.mk (K) a),
    map_zero]

include h in
/-- The untwisted map cannot carry the orientation into the crystalline ideal. -/
theorem algebraMap_gen_notMem_span_natCast [Nontrivial A] (d : P.Orientation) :
    algebraMap A B d.gen ∉ L := fun hx ↦
  d.gen_notMem_span_natCast_sup_sq h ((sup_le_sup_left
    (Ideal.pow_le_pow_right hp.out.two_le) pA) ((h.algebraMap_mem_span_natCast_iff d _).mp hx))

end IsTransversal

end TauCeti.Prism
