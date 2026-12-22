/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.WeilDeligne.BaseChange
public import TauCeti.RepresentationTheory.WeilDeligne.FrobeniusSemisimplification.Basic
public import TauCeti.RepresentationTheory.WeilDeligne.Operations
public import TauCeti.RepresentationTheory.WeilDeligne.Special
public import TauCeti.RepresentationTheory.WeilDeligne.SymmetricPower.Basic
public import TauCeti.RepresentationTheory.WeilDeligne.Unramified
import TauCeti.LinearAlgebra.JordanChevalley.Commuting
import TauCeti.LinearAlgebra.JordanChevalley.Map
import TauCeti.LinearAlgebra.JordanChevalley.Prod
import TauCeti.LinearAlgebra.JordanChevalley.TensorProduct

/-!
# Frobenius semisimplification and operations on Weil–Deligne parameters

Frobenius semisimplification commutes with direct sums, tensor products, duals, character twists,
extension of the coefficient field, and symmetric powers of raw Weil–Deligne parameters. These are
equalities of parameters, not only isomorphisms, because all of them keep the monodromy and compute
the semisimple factor of each `r(w)`.

The Frobenius semisimplification of the unramified parameter of an automorphism `A` is the
unramified parameter of the semisimple factor of `A`, and the special parameters `Sp(n)` are fixed.

## Main results

* `TauCeti.WeilDeligneParameter.frobeniusSemisimplification_prod`,
  `TauCeti.WeilDeligneParameter.frobeniusSemisimplification_tensor`,
  `TauCeti.WeilDeligneParameter.frobeniusSemisimplification_dual`,
  `TauCeti.WeilDeligneParameter.frobeniusSemisimplification_twist`,
  `TauCeti.WeilDeligneParameter.frobeniusSemisimplification_baseChange`,
  `TauCeti.WeilDeligneParameter.frobeniusSemisimplification_sym`: compatibility with operations.
* `TauCeti.WeilDeligneParameter.frobeniusSemisimplification_unramified`,
  `TauCeti.WeilDeligneParameter.frobeniusSemisimplification_special`: the basic examples.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §§8.5–8.6, p. 570.
-/

public section

namespace TauCeti.WeilDeligneParameter

open LinearMap.GeneralLinearGroup
open scoped TensorProduct

section

variable {E W V V' : Type*} [Field E] [Group W] [TopologicalSpace W]
  [AddCommGroup V] [Module E V] [AddCommGroup V'] [Module E V']
  {deg : W →* Multiplicative ℤ} {q : ℕ}

/-! ### Compatibility with operations -/

variable [CharZero E] [FiniteDimensional E V] [FiniteDimensional E V'] [SeparatelyContinuousMul W]
  (D : WeilDeligneParameter E W V deg q) (D' : WeilDeligneParameter E W V' deg q)
  (hI : (D.r '' (deg.ker : Set W)).Finite) (hI' : (D'.r '' (deg.ker : Set W)).Finite)

/-- **Frobenius semisimplification commutes with direct sums.** -/
theorem frobeniusSemisimplification_prod (h : ((D.prod D').r '' (deg.ker : Set W)).Finite) :
    (D.prod D').frobeniusSemisimplification h =
      (D.frobeniusSemisimplification hI).prod (D'.frobeniusSemisimplification hI') := by
  refine WeilDeligneParameter.ext_toHomUnits (fun w ↦ ?_) (by simp)
  simp only [toHomUnits_frobeniusSemisimplification_r, toHomUnits_prod_r,
    semisimplePart_prodMap]

/-- **Frobenius semisimplification commutes with tensor products.** -/
theorem frobeniusSemisimplification_tensor
    (h : ((D.tensor D').r '' (deg.ker : Set W)).Finite) :
    (D.tensor D').frobeniusSemisimplification h =
      (D.frobeniusSemisimplification hI).tensor (D'.frobeniusSemisimplification hI') := by
  refine WeilDeligneParameter.ext_toHomUnits (fun w ↦ ?_) (by simp)
  simp only [toHomUnits_frobeniusSemisimplification_r, toHomUnits_tensor_r,
    semisimplePart_tensorProduct]

/-- **Frobenius semisimplification commutes with duals.** -/
theorem frobeniusSemisimplification_dual (h : (D.dual.r '' (deg.ker : Set W)).Finite) :
    D.dual.frobeniusSemisimplification h = (D.frobeniusSemisimplification hI).dual := by
  refine WeilDeligneParameter.ext_toHomUnits (fun w ↦ ?_) (by simp)
  simp only [toHomUnits_frobeniusSemisimplification_r, toHomUnits_dual_r,
    semisimplePart_dual_toHomUnits]

/-- **Frobenius semisimplification commutes with twists.** -/
theorem frobeniusSemisimplification_twist {χ : W →* Eˣ} (hχ : IsOpen (χ.ker : Set W))
    (h : ((D.twist χ hχ).r '' (deg.ker : Set W)).Finite) :
    (D.twist χ hχ).frobeniusSemisimplification h =
      (D.frobeniusSemisimplification hI).twist χ hχ := by
  refine WeilDeligneParameter.ext (MonoidHom.ext fun w ↦ ?_) (by simp)
  let c : LinearMap.GeneralLinearGroup E V := Units.map (algebraMap E (Module.End E V)) (χ w)
  have hc : (c : Module.End E V) = (χ w : E) • 1 := Algebra.algebraMap_eq_smul_one _
  have hcomm : Commute c (D.r.toHomUnits w) :=
    Commute.units_of_val (Algebra.commutes (χ w : E) (D.r w))
  have hss : IsSemisimple c := (isSemisimple_def c).2 (hc ▸
    Module.End.IsSemisimple_smul _ (Module.End.isSemisimple_id (R := E) (M := V)))
  have hw : (D.twist χ hχ).r.toHomUnits w = c * D.r.toHomUnits w :=
    Units.ext (LinearMap.ext fun v ↦ by simp [hc])
  rw [frobeniusSemisimplification_r, hw, semisimplePart_mul_of_commute hcomm,
    semisimplePart_eq_self hss, Units.val_mul, ← frobeniusSemisimplification_r D hI, hc]
  ext v
  simp

/-- **Frobenius semisimplification commutes with extension of the coefficient field.** -/
theorem frobeniusSemisimplification_baseChange (E' : Type*) [Field E'] [CharZero E'] [Algebra E E']
    (h : ((D.baseChange E').r '' (deg.ker : Set W)).Finite) :
    (D.baseChange E').frobeniusSemisimplification h =
      (D.frobeniusSemisimplification hI).baseChange E' := by
  refine WeilDeligneParameter.ext_toHomUnits (fun w ↦ ?_) (by simp)
  simp only [toHomUnits_frobeniusSemisimplification_r, toHomUnits_baseChange_r,
    semisimplePart_unitsMap]

/-! ### Unramified and special parameters -/

/-- **The Frobenius semisimplification of an unramified parameter** is the unramified parameter of
the semisimple factor. -/
@[simp]
theorem frobeniusSemisimplification_unramified (hdeg : Continuous deg)
    (A : LinearMap.GeneralLinearGroup E V)
    (h : ((unramified q hdeg A).r '' (deg.ker : Set W)).Finite) :
    (unramified q hdeg A).frobeniusSemisimplification h =
      unramified q hdeg (semisimplePart A) := by
  refine WeilDeligneParameter.ext (MonoidHom.ext fun w ↦ ?_) (by simp)
  have hw : (unramified q hdeg A).r.toHomUnits w = A ^ (deg w).toAdd := Units.ext (by simp)
  rw [frobeniusSemisimplification_r, hw, unramified_r, semisimplePart_zpow]

/-- **The special parameters are fixed** by Frobenius semisimplification. -/
@[simp]
theorem frobeniusSemisimplification_special (n : ℕ) (hdeg : Continuous deg) (hq : (q : E) ≠ 0)
    (h : ((special (W := W) q n hdeg hq).r '' (deg.ker : Set W)).Finite) :
    (special q n hdeg hq).frobeniusSemisimplification h = special q n hdeg hq :=
  (frobeniusSemisimplification_eq_self_iff _ _).2 (isFrobeniusSemisimple_special hdeg hq n)

end

/-! ### Symmetric powers -/

section SymmetricPower

variable {E : Type} {W V : Type*} [Field E] [Group W] [TopologicalSpace W]
  [SeparatelyContinuousMul W] [AddCommGroup V] [Module E V] {deg : W →* Multiplicative ℤ} {q : ℕ}
  (D : WeilDeligneParameter E W V deg q) (hI : (D.r '' (deg.ker : Set W)).Finite) (m : ℕ)

/-- **Frobenius semisimplification commutes with symmetric powers.** -/
theorem frobeniusSemisimplification_sym [CharZero E] [FiniteDimensional E V]
    (h : ((D.sym m).r '' (deg.ker : Set W)).Finite) :
    (D.sym m).frobeniusSemisimplification h = (D.frobeniusSemisimplification hI).sym m := by
  refine WeilDeligneParameter.ext_toHomUnits (fun w ↦ ?_) (by simp)
  simp only [toHomUnits_frobeniusSemisimplification_r, toHomUnits_sym_r,
    semisimplePart_symmetricPower]

end SymmetricPower

end TauCeti.WeilDeligneParameter
