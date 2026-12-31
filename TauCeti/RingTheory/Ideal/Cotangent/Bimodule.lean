/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Mathlib.RingTheory.Finiteness.Basic
public import TauCeti.Algebra.Ring.Opposite
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.Quotient.Map

/-!
# The conormal bimodule of a two-sided ideal

For a two-sided ideal `I` of a ring `R`, both actions on `I/I²` factor through `R/I`.
We use the same module quotient as Mathlib's `Ideal.Cotangent` in the commutative case.
The inclusion in `R/I²` computes either action by multiplication by any lift.
For the Jacobson radical this gives the first radical layer without a splitting of
the quotient map.
-/

public noncomputable section

open MulOpposite

namespace Ideal

variable {R : Type*} [Ring R] (I : Ideal R)

/-- The quotient of `I` by its square, with its usual left `R`-action. For two-sided
`I` this has commuting left and right actions of `R/I`. -/
abbrev CotangentBimodule := I ⧸ (I • ⊤ : Submodule R I)

/-- The canonical inclusion of `I/I²` in `R/I²`. -/
def cotangentBimoduleToQuotientSquare : I.CotangentBimodule →ₗ[R] R ⧸ I ^ 2 :=
  Submodule.mapQ _ _ I.subtype fun x hx ↦ by
    rw [Submodule.mem_smul_top_iff, Ideal.smul_eq_mul] at hx
    rwa [Submodule.pow_succ, Submodule.pow_one]

theorem cotangentBimoduleToQuotientSquare_injective :
    Function.Injective I.cotangentBimoduleToQuotientSquare :=
  (Submodule.mapQ_injective_iff _ _ _ _).mpr fun x hx ↦ by
    rw [Submodule.mem_smul_top_iff, Ideal.smul_eq_mul]
    rwa [Submodule.pow_succ, Submodule.pow_one] at hx

@[simp]
theorem cotangentBimoduleToQuotientSquare_mk (x : I) :
    I.cotangentBimoduleToQuotientSquare (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (x : R) :=
  (rfl)

/-- The image in `R/I²` consists of the classes represented by elements of `I`. -/
theorem range_cotangentBimoduleToQuotientSquare :
    LinearMap.range I.cotangentBimoduleToQuotientSquare = Submodule.map (I ^ 2).mkQ I := by
  rw [cotangentBimoduleToQuotientSquare, Submodule.range_mapQ, I.range_subtype]

-- Test the representative before `LinearMap.mem_range'` rewrites the range as a set.
@[simp high]
theorem mk_mem_range_cotangentBimoduleToQuotientSquare (x : R) :
    Submodule.Quotient.mk x ∈ LinearMap.range I.cotangentBimoduleToQuotientSquare ↔ x ∈ I := by
  rw [I.range_cotangentBimoduleToQuotientSquare]
  exact Submodule.Quotient.mk_mem_map_mkQ_iff (Ideal.pow_le_self two_ne_zero) x

-- When the square is two-sided, `simp` normalizes quotient representatives to the ring map.
@[simp high]
theorem quotient_mk_mem_range_cotangentBimoduleToQuotientSquare [(I ^ 2).IsTwoSided] (x : R) :
    Quotient.mk (I ^ 2) x ∈ LinearMap.range I.cotangentBimoduleToQuotientSquare ↔ x ∈ I := by
  rw [← Quotient.mk_eq_mk, I.mk_mem_range_cotangentBimoduleToQuotientSquare]

variable [I.IsTwoSided]

@[simp↓] -- Act before `Module.IsTorsionBySet.mk_smul` rewrites the quotient scalar.
theorem cotangentBimoduleToQuotientSquare_mk_smul (a : R) (x : I.CotangentBimodule) :
    I.cotangentBimoduleToQuotientSquare (Quotient.mk I a • x) =
      Quotient.mk (I ^ 2) a * I.cotangentBimoduleToQuotientSquare x := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [Module.Quotient.mk_smul_mk, cotangentBimoduleToQuotientSquare_mk,
    Submodule.coe_smul, smul_eq_mul, Quotient.mk_eq_mk, map_mul]

/-- Multiplication on the right. Changing the scalar by an element of `I` changes the
product by an element of `I²`. -/
instance : SMul (R ⧸ I)ᵐᵒᵖ I.CotangentBimodule where
  smul a x := Quotient.liftOn₂ a.unop x
    (fun r y ↦ Submodule.Quotient.mk (⟨y.val * r, I.mul_mem_right r y.property⟩ : I)) (by
      intro r x s y hrs hxy
      have hrs := (Submodule.quotientRel_def I).mp hrs
      have hxy := (Submodule.quotientRel_def (I • ⊤ : Submodule R I)).mp hxy
      rw [Submodule.mem_smul_top_iff, Ideal.smul_eq_mul, Submodule.coe_sub] at hxy
      apply I.cotangentBimoduleToQuotientSquare_injective
      rw [I.cotangentBimoduleToQuotientSquare_mk, I.cotangentBimoduleToQuotientSquare_mk,
        Submodule.Quotient.eq]
      have h := (I * I).mul_mem_right r hxy
      have h' := Ideal.mul_mem_mul y.property hrs
      rw [Submodule.pow_succ, Submodule.pow_one]
      simpa only [sub_mul, mul_sub, sub_add_sub_cancel] using (I * I).add_mem h h')

/-- Right multiplication on representatives of the conormal bimodule. -/
@[simp]
theorem op_mk_smul_cotangentBimodule_mk (a : R) (x : I) :
    op (Quotient.mk I a) • (Submodule.Quotient.mk x : I.CotangentBimodule) =
      Submodule.Quotient.mk (⟨x.val * a, I.mul_mem_right a x.property⟩ : I) :=
  (rfl)

@[simp]
theorem cotangentBimoduleToQuotientSquare_op_mk_smul (a : R) (x : I.CotangentBimodule) :
    I.cotangentBimoduleToQuotientSquare (op (Quotient.mk I a) • x) =
      I.cotangentBimoduleToQuotientSquare x * Quotient.mk (I ^ 2) a := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [op_mk_smul_cotangentBimodule_mk, cotangentBimoduleToQuotientSquare_mk,
    Quotient.mk_eq_mk, map_mul]

/-- Right multiplication by classes in the quotient ring. -/
instance : Module (R ⧸ I)ᵐᵒᵖ I.CotangentBimodule := by
  letI : SMul Rᵐᵒᵖ I.CotangentBimodule := ⟨fun r x ↦ (Quotient.mk I).op r • x⟩
  letI : Module Rᵐᵒᵖ (R ⧸ I ^ 2) := Module.compHom _ (Quotient.mk (I ^ 2)).op
  letI : Module Rᵐᵒᵖ I.CotangentBimodule :=
    Function.Injective.module _ I.cotangentBimoduleToQuotientSquare.toAddMonoidHom
      I.cotangentBimoduleToQuotientSquare_injective
      (fun r x ↦ I.cotangentBimoduleToQuotientSquare_op_mk_smul r.unop x)
  exact Function.Surjective.moduleLeft (Quotient.mk I).op
    ((RingHom.surjective_op_iff _).mpr Quotient.mk_surjective) (fun _ _ ↦ rfl)

instance : SMulCommClass (R ⧸ I) (R ⧸ I)ᵐᵒᵖ I.CotangentBimodule where
  smul_comm a b x := by
    obtain ⟨r, rfl⟩ := Quotient.mk_surjective a
    obtain ⟨s, rfl⟩ := (op_surjective.comp (Quotient.mk_surjective (I := I))) b
    apply I.cotangentBimoduleToQuotientSquare_injective
    simp only [Function.comp_apply, cotangentBimoduleToQuotientSquare_mk_smul,
      cotangentBimoduleToQuotientSquare_op_mk_smul, mul_assoc]

instance [Module.Finite R I] : Module.Finite (R ⧸ I) I.CotangentBimodule :=
  Module.Finite.of_restrictScalars_finite R _ _

/-- Right generators of the ideal give right generators of the conormal bimodule. -/
instance [Module.Finite Rᵐᵒᵖ I.toTwoSided.asIdealOpposite] :
    Module.Finite (R ⧸ I)ᵐᵒᵖ I.CotangentBimodule := by
  let f : I.toTwoSided.asIdealOpposite →ₛₗ[(Quotient.mk I).op] I.CotangentBimodule :=
    { toFun := fun x ↦ Submodule.Quotient.mk
        (⟨x.val.unop, mem_toTwoSided.mp (TwoSidedIdeal.mem_asIdealOpposite.mp x.property)⟩ : I)
      map_add' := by
        intro x y
        rw [← Submodule.Quotient.mk_add]
        apply congrArg Submodule.Quotient.mk
        exact Subtype.ext (by simp only [Submodule.coe_add, MulOpposite.unop_add])
      map_smul' := by
        intro a x
        rw [RingHom.op_apply_apply, I.op_mk_smul_cotangentBimodule_mk]
        apply congrArg Submodule.Quotient.mk
        exact Subtype.ext (by simp only [Submodule.coe_smul, smul_eq_mul, MulOpposite.unop_mul]) }
  apply Module.Finite.of_surjective f
  intro x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine ⟨⟨op x.val, TwoSidedIdeal.mem_asIdealOpposite.mpr (mem_toTwoSided.mpr x.property)⟩, ?_⟩
  apply congrArg Submodule.Quotient.mk
  exact Subtype.ext (unop_op x.val)

end Ideal
