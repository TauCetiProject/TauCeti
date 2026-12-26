/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.QCalculus.Framing.TorusRetraction
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Toric power comparison over a local base

If `q` reduces to one and the residue field has characteristic `p`, the signed
q-integers of exponents prime to `p` are automatically units. This verifies
the weight hypothesis for the divided comparison on the split torus.
-/

public section

open CategoryTheory IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R] (q : Rˣ)

namespace TauCeti.QCrys

lemma residue_laurentQInteger (hq : residue R (q : R) = 1) (n : ℤ) :
    residue R (laurentQInteger q n) = (n : ResidueField R) := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simp [map_qInteger, hq, qInteger_one_left]
  · simp [laurentQInteger_neg_natCast, map_qInteger, hq, qInteger_one_left]

lemma isUnit_laurentQInteger_of_not_dvd (p : ℕ) [CharP (ResidueField R) p]
    (hq : residue R (q : R) = 1) (n : ℤ) (hn : ¬ (p : ℤ) ∣ n) :
    IsUnit (laurentQInteger q n) := by
  rw [← residue_ne_zero_iff_isUnit, residue_laurentQInteger q hq, ne_eq,
    CharP.intCast_eq_zero_iff _ p]
  exact hn

end TauCeti.QCrys

namespace TauCeti.QTorus

open QCrys

/-- Local toric divided Frobenius comparison, with no weight hypotheses. -/
theorem quasiIso_dividedPowerMap_of_residue (p : ℕ) [CharP (ResidueField R) p] (hp : p ≠ 0)
    (hq : residue R (q : R) = 1) (hf : IsSMulRegular R (qInteger (q : R) p))
    (ι : Type*) [LinearOrder ι] [Finite ι] : QuasiIso (dividedPowerMap q p ι hf) :=
  quasiIso_dividedPowerMap q p hp (fun n hn ↦
    (isUnit_laurentQInteger_of_not_dvd q p hq n hn).dvd) hf

end TauCeti.QTorus
