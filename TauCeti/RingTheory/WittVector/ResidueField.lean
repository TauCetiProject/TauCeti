/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.WittVector.Teichmuller
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient

/-!
# The residue field of the Witt vectors

For a perfect field `k` of characteristic `p`, the ring `W(k)` of `p`-typical Witt vectors is local,
and the constant coefficient `W(k) → k` identifies its residue field with `k`
(`WittVector.residueFieldEquiv`). So the residue field has characteristic `p`, and it is
algebraically closed if `k` is. The Witt vector Frobenius reduces to the `p`-power map
(`WittVector.residue_frobenius`); in other words `W(k)` is a local ring with a lift of the
Frobenius of its residue field, the setting of the general results on difference equations and
Newton slopes.
-/

public section

open IsLocalRing

namespace WittVector

/-- The constant coefficient identifies the residue field of `W(k)` with `k`. -/
noncomputable def residueFieldEquiv (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    [PerfectRing k p] : ResidueField (WittVector p k) ≃+* k :=
  (TauCeti.residueFieldAlgEquivOfSurjective
    (ψ := (constantCoeff : WittVector p k →+* k).toIntAlgHom)
    (constantCoeff_surjective p)).toRingEquiv

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]

/-- `residueFieldEquiv` sends the residue of `x` to its constant coefficient. -/
@[simp]
theorem residueFieldEquiv_residue (x : WittVector p k) :
    residueFieldEquiv p k (residue (WittVector p k) x) = constantCoeff x :=
  TauCeti.residueFieldAlgEquivOfSurjective_residue _ x

/-- The inverse of `residueFieldEquiv` sends the constant coefficient of `x` to its residue. -/
@[simp]
theorem residueFieldEquiv_symm_coeff_zero (x : WittVector p k) :
    (residueFieldEquiv p k).symm (x.coeff 0) = residue (WittVector p k) x := by
  rw [RingEquiv.symm_apply_eq, residueFieldEquiv_residue, constantCoeff_apply]

variable (p k) in
/-- The residue field of `W(k)` has as many elements as `k`. -/
@[simp]
theorem natCard_residueField : Nat.card (ResidueField (WittVector p k)) = Nat.card k :=
  Nat.card_congr (residueFieldEquiv p k).toEquiv

/-- The Witt vector Frobenius lifts the Frobenius of the residue field. -/
@[simp]
theorem residue_frobenius (x : WittVector p k) :
    residue (WittVector p k) (frobenius x) = residue (WittVector p k) x ^ p := by
  apply (residueFieldEquiv p k).injective
  simp [constantCoeff_apply, coeff_frobenius_charP]

end WittVector

namespace TauCeti.WittVector

open _root_.WittVector

variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]

/-- The residue field of `W(k)` has characteristic `p`. -/
instance charP_residueField : CharP (ResidueField (WittVector p k)) p :=
  charP_of_injective_ringHom (f := ((residueFieldEquiv p k).symm : k →+* _))
    (residueFieldEquiv p k).symm.injective p

/-- The residue field of `W(k)` is algebraically closed if `k` is. -/
instance isAlgClosed_residueField [IsAlgClosed k] : IsAlgClosed (ResidueField (WittVector p k)) :=
  .of_ringEquiv k _ (residueFieldEquiv p k).symm

end TauCeti.WittVector
