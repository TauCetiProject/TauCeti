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
import TauCeti.LinearAlgebra.SymmetricPower.Derivation
import TauCeti.LinearAlgebra.SymmetricPower.Semisimple
import TauCeti.RingTheory.Nilpotent.Log

/-!
# Frobenius semisimplification and operations on Weil–Deligne parameters

Frobenius semisimplification commutes with direct sums, tensor products, duals, character twists,
extension of the coefficient field, and symmetric powers of raw Weil–Deligne parameters. These are
equalities of parameters, not only isomorphisms, because all of them keep the monodromy and compute
the semisimple factor of each `r(w)`. For each operation the inertia image of the result is finite
when the inertia images of the inputs are; for a twist this also needs the character to have finite
image on the inertia.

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

/-! ### Finiteness of the inertia image -/

section Finite

variable {D : WeilDeligneParameter E W V deg q} {D' : WeilDeligneParameter E W V' deg q}
  (hI : (D.r '' (deg.ker : Set W)).Finite) (hI' : (D'.r '' (deg.ker : Set W)).Finite)

include hI in
/-- The dual of a parameter with finite inertia image has finite inertia image. -/
theorem finite_image_dual_r_ker : (D.dual.r '' (deg.ker : Set W)).Finite := by
  refine (hI.image Module.Dual.transpose).subset ?_
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨_, ⟨w⁻¹, inv_mem hw, rfl⟩, by rw [dual_r]; rfl⟩

/-- The action on a scalar extension, through the algebra homomorphism
`Module.End.baseChangeHom`. -/
private theorem baseChange_r_eq_baseChangeHom (D : WeilDeligneParameter E W V deg q)
    (E' : Type*) [Field E'] [Algebra E E'] (w : W) :
    (D.baseChange E').r w = Module.End.baseChangeHom E E' V (D.r w) := by
  rw [baseChange_r, Representation.baseChange_apply]
  rfl

include hI in
/-- Extending the coefficient field keeps the inertia image finite. -/
theorem finite_image_baseChange_r_ker (E' : Type*) [Field E'] [Algebra E E'] :
    ((D.baseChange E').r '' (deg.ker : Set W)).Finite := by
  refine (hI.image (Module.End.baseChangeHom E E' V)).subset ?_
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨_, ⟨w, hw, rfl⟩, (baseChange_r_eq_baseChangeHom D E' w).symm⟩

include hI hI' in
/-- The direct sum of two parameters with finite inertia image has finite inertia image. -/
theorem finite_image_prod_r_ker : ((D.prod D').r '' (deg.ker : Set W)).Finite := by
  refine (hI.image2 LinearMap.prodMap hI').subset ?_
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨_, ⟨w, hw, rfl⟩, _, ⟨w, hw, rfl⟩, by rw [prod_r]; rfl⟩

variable [SeparatelyContinuousMul W]

include hI hI' in
/-- The tensor product of two parameters with finite inertia image has finite inertia image. -/
theorem finite_image_tensor_r_ker : ((D.tensor D').r '' (deg.ker : Set W)).Finite := by
  refine (hI.image2 TensorProduct.map hI').subset ?_
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨_, ⟨w, hw, rfl⟩, _, ⟨w, hw, rfl⟩, by rw [tensor_r]; rfl⟩

include hI in
/-- The twist of a parameter with finite inertia image by a character with finite image on the
inertia has finite inertia image. -/
theorem finite_image_twist_r_ker {χ : W →* Eˣ} (hχ : IsOpen (χ.ker : Set W))
    (hχI : (χ '' (deg.ker : Set W)).Finite) :
    ((D.twist χ hχ).r '' (deg.ker : Set W)).Finite := by
  refine (hχI.image2 (fun (c : Eˣ) (f : Module.End E V) ↦ (c : E) • f) hI).subset ?_
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨_, ⟨w, hw, rfl⟩, _, ⟨w, hw, rfl⟩, by ext v; simp⟩

end Finite

/-! ### Compatibility with operations -/

variable [CharZero E] [FiniteDimensional E V] [FiniteDimensional E V'] [SeparatelyContinuousMul W]
  (D : WeilDeligneParameter E W V deg q) (D' : WeilDeligneParameter E W V' deg q)
  (hI : (D.r '' (deg.ker : Set W)).Finite) (hI' : (D'.r '' (deg.ker : Set W)).Finite)

/-- **Frobenius semisimplification commutes with direct sums.** -/
theorem frobeniusSemisimplification_prod (h : ((D.prod D').r '' (deg.ker : Set W)).Finite) :
    (D.prod D').frobeniusSemisimplification h =
      (D.frobeniusSemisimplification hI).prod (D'.frobeniusSemisimplification hI') := by
  refine WeilDeligneParameter.ext (MonoidHom.ext fun w ↦ ?_) (by simp)
  have hw : (D.prod D').r.toHomUnits w = prodMap (D.r.toHomUnits w) (D'.r.toHomUnits w) :=
    Units.ext (by rw [coe_prodMap, MonoidHom.coe_toHomUnits, prod_r]; rfl)
  rw [frobeniusSemisimplification_r, hw, semisimplePart_prodMap, coe_prodMap, prod_r,
    ← frobeniusSemisimplification_r, ← frobeniusSemisimplification_r]
  rfl

/-- **Frobenius semisimplification commutes with tensor products.** -/
theorem frobeniusSemisimplification_tensor
    (h : ((D.tensor D').r '' (deg.ker : Set W)).Finite) :
    (D.tensor D').frobeniusSemisimplification h =
      (D.frobeniusSemisimplification hI).tensor (D'.frobeniusSemisimplification hI') := by
  refine WeilDeligneParameter.ext (MonoidHom.ext fun w ↦ ?_) (by simp)
  have hw : (D.tensor D').r.toHomUnits w = tensorProduct (D.r.toHomUnits w) (D'.r.toHomUnits w) :=
    Units.ext (by rw [coe_tensorProduct, MonoidHom.coe_toHomUnits, tensor_r]; rfl)
  rw [frobeniusSemisimplification_r, hw, semisimplePart_tensorProduct, coe_tensorProduct, tensor_r,
    ← frobeniusSemisimplification_r, ← frobeniusSemisimplification_r]
  rfl

/-- **Frobenius semisimplification commutes with duals.** -/
theorem frobeniusSemisimplification_dual (h : (D.dual.r '' (deg.ker : Set W)).Finite) :
    D.dual.frobeniusSemisimplification h = (D.frobeniusSemisimplification hI).dual := by
  refine WeilDeligneParameter.ext (MonoidHom.ext fun w ↦ ?_) (by simp)
  have hw : D.dual.r.toHomUnits w =
      (Representation.dual (Units.coeHom (Module.End E V))).toHomUnits (D.r.toHomUnits w) :=
    Units.ext (by rw [MonoidHom.coe_toHomUnits, MonoidHom.coe_toHomUnits, dual_r]; rfl)
  rw [frobeniusSemisimplification_r, hw, semisimplePart_contragredient, MonoidHom.coe_toHomUnits,
    dual_r, Representation.dual_apply, Representation.dual_apply,
    ← toHomUnits_frobeniusSemisimplification_r D hI, ← map_inv]
  rfl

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
  refine WeilDeligneParameter.ext (MonoidHom.ext fun w ↦ ?_) (by simp)
  have hw : (D.baseChange E').r.toHomUnits w =
      Units.map (Module.End.baseChangeHom E E' V : Module.End E V →* _) (D.r.toHomUnits w) :=
    Units.ext (D.baseChange_r_eq_baseChangeHom E' w)
  rw [frobeniusSemisimplification_r, hw, semisimplePart_unitsMap, Units.coe_map,
    ← frobeniusSemisimplification_r D hI, baseChange_r_eq_baseChangeHom]
  rfl

/-! ### Unramified and special parameters -/

/-- **The Frobenius semisimplification of an unramified parameter** is the unramified parameter of
the semisimple factor. -/
theorem frobeniusSemisimplification_unramified (hdeg : Continuous deg)
    (A : LinearMap.GeneralLinearGroup E V)
    (h : ((unramified q hdeg A).r '' (deg.ker : Set W)).Finite) :
    (unramified q hdeg A).frobeniusSemisimplification h =
      unramified q hdeg (semisimplePart A) := by
  refine WeilDeligneParameter.ext (MonoidHom.ext fun w ↦ ?_) (by simp)
  have hw : (unramified q hdeg A).r.toHomUnits w = A ^ (deg w).toAdd := Units.ext (by simp)
  rw [frobeniusSemisimplification_r, hw, unramified_r, semisimplePart_zpow]

/-- **The special parameters are fixed** by Frobenius semisimplification. -/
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

include hI in
/-- The symmetric powers of a parameter with finite inertia image have finite inertia image. -/
theorem finite_image_sym_r_ker : ((D.sym m).r '' (deg.ker : Set W)).Finite := by
  refine (hI.image (SymmetricPower.map (ι := Fin m))).subset ?_
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨_, ⟨w, hw, rfl⟩, by rw [sym_r, Representation.symmetricPower_apply]⟩

/-- **Frobenius semisimplification commutes with symmetric powers.** -/
theorem frobeniusSemisimplification_sym [CharZero E] [FiniteDimensional E V]
    (h : ((D.sym m).r '' (deg.ker : Set W)).Finite) :
    (D.sym m).frobeniusSemisimplification h = (D.frobeniusSemisimplification hI).sym m := by
  let F : LinearMap.GeneralLinearGroup E V →* LinearMap.GeneralLinearGroup E (Sym[E]^m V) :=
    (Representation.symmetricPower (Units.coeHom (Module.End E V)) m).toHomUnits
  have hF (g : LinearMap.GeneralLinearGroup E V) :
      (F g : Module.End E (Sym[E]^m V)) = SymmetricPower.map (ι := Fin m) (g : Module.End E V) :=
    Representation.symmetricPower_apply _ m g
  refine WeilDeligneParameter.ext (MonoidHom.ext fun w ↦ ?_) (by simp)
  have hw : (D.sym m).r.toHomUnits w = F (D.r.toHomUnits w) :=
    Units.ext (by rw [hF, MonoidHom.coe_toHomUnits, sym_r,
      Representation.symmetricPower_apply]; rfl)
  rw [frobeniusSemisimplification_r, hw, semisimplePart_map F, hF,
    ← frobeniusSemisimplification_r D hI]
  · rw [sym_r, Representation.symmetricPower_apply]
  · intro a ha
    rw [isSemisimple_def, hF]
    exact ((isSemisimple_def a).1 ha).symmetricPower m
  · -- A unipotent `a` is `exp (log a)`, so `Sym^m a` is the exponential of a nilpotent.
    intro a ha
    rw [isUnipotent_def] at ha ⊢
    let : Module ℚ V := Module.compHom V (algebraMap ℚ E)
    let : Module ℚ (Sym[E]^m V) := Module.compHom _ (algebraMap ℚ E)
    let : Algebra ℚ (Module.End E V) := Algebra.compHom _ (algebraMap ℚ E)
    rw [hF, ← IsNilpotent.exp_log ha, SymmetricPower.map_exp (n := m)
      (IsNilpotent.isNilpotent_log ha)]
    exact IsNilpotent.isNilpotent_exp_sub_one
      (SymmetricPower.isNilpotent_differential m (IsNilpotent.isNilpotent_log ha))

end SymmetricPower

end TauCeti.WeilDeligneParameter
