/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ProjectiveRepresentation.Unitary
public import Mathlib.Topology.Algebra.PontryaginDual

/-!
# Commutator duality of projective unitary lifts

On a commutative group the scalar commutator of the lift is an alternating
continuous bicharacter. Conjugation by the lift multiplies each of its operators
by the corresponding column, which is a character of the group. We single out
the case where these columns identify the group with its Pontryagin dual.

Compare Fulsche–Galke, *Quantum harmonic analysis on locally compact abelian
groups*, (1)–(2), p. 5. We take the character in the first variable.
-/

public section

noncomputable section

namespace TauCeti.ProjectiveUnitaryLift

variable {X H : Type*} [CommGroup X] [TopologicalSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (D : ProjectiveUnitaryLift X H)

/-- The phase relating two orders of multiplication of the lifted operators. -/
def commutator (x y : X) : Circle := D.multiplier x y / D.multiplier y x

theorem commutator_def (x y : X) :
    D.commutator x y = D.multiplier x y / D.multiplier y x :=
  (rfl)

@[simp] theorem commutator_self (x : X) : D.commutator x x = 1 := by
  simp [commutator_def]

theorem commutator_swap (x y : X) : D.commutator y x = (D.commutator x y)⁻¹ := by
  simp [commutator_def]

@[simp] theorem commutator_one_left (y : X) : D.commutator 1 y = 1 := by
  simp [commutator_def]

@[simp] theorem commutator_one_right (x : X) : D.commutator x 1 = 1 := by
  simp [commutator_def]

/-- The commutator is multiplicative in the first variable. -/
theorem commutator_mul_left (x y z : X) :
    D.commutator (x * y) z = D.commutator x z * D.commutator y z :=
  have := D.isProjectiveRep.isFactorSet
  Circle.ext <| by
    simpa [commutator_def] using congr(Units.val $(IsFactorSet.div_swap_mul_left
      (fun x y => Circle.toUnits (D.multiplier x y)) x y z))

/-- The commutator is multiplicative in the second variable. -/
theorem commutator_mul_right (x y z : X) :
    D.commutator x (y * z) = D.commutator x y * D.commutator x z :=
  have := D.isProjectiveRep.isFactorSet
  Circle.ext <| by
    simpa [commutator_def] using congr(Units.val $(IsFactorSet.div_swap_mul_right
      (fun x y => Circle.toUnits (D.multiplier x y)) x y z))

@[fun_prop]
theorem continuous_commutator : Continuous (Function.uncurry D.commutator) :=
  D.continuous_multiplier.div' (D.continuous_multiplier.comp continuous_swap)

/-- Interchanging the two lifted operators introduces exactly the commutator phase. -/
theorem mul_eq_commutator_smul (x y : X) :
    D x * D y = D.commutator x y • (D y * D x) := by
  rw [D.mul_eq, D.mul_eq y, mul_comm y x, smul_smul, commutator_def, div_mul_cancel]

/-- Conjugation by the lift at `x` multiplies the lifted operator at `y` by the commutator of `x`
and `y`. When `H` is nonzero, the column at `y` is thus the eigencharacter of that operator. -/
theorem conjStarAlgAut_toCLM (x y : X) :
    D.conjStarAlgAut x (D y).toCLM = (D.commutator x y : ℂ) • (D y).toCLM := by
  rw [conjStarAlgAut_apply, ← StrongUnitary.toCLM_mul, ← StrongUnitary.toCLM_mul]
  rw [mul_eq_commutator_smul, smul_mul_assoc, mul_inv_cancel_right, StrongUnitary.toCLM_circle_smul]

/-- The column map into the Pontryagin dual with its compact-open topology. -/
def commutatorHom : X →ₜ* PontryaginDual X where
  -- A point of the dual is a continuous circle-valued homomorphism.
  toFun y :=
    ({ toFun := fun x => D.commutator x y
       map_one' := D.commutator_one_left y
       map_mul' := fun x z => D.commutator_mul_left x z y
       continuous_toFun := D.continuous_commutator.comp
         (continuous_id.prodMk continuous_const) } : X →ₜ* Circle)
  map_one' := PontryaginDual.ext fun x => D.commutator_one_right x
  map_mul' y z := PontryaginDual.ext fun x => D.commutator_mul_right x y z
  continuous_toFun :=
    ContinuousMonoidHom.continuous_of_continuous_uncurry _
      (D.continuous_commutator.comp continuous_swap)

@[simp] theorem commutatorHom_apply (y x : X) : D.commutatorHom y x = D.commutator x y :=
  (rfl)

/-- Rephasing does not change the character in either variable. -/
@[simp] theorem commutator_rephase [ContinuousMul X]
    (c : X → Circle) (hc : Continuous c) (hc₁ : c 1 = 1) (x y : X) :
    (D.rephase c hc hc₁).commutator x y = D.commutator x y := by
  simp only [commutator_def, multiplier_rephase, mul_comm y x, mul_comm (c y) (c x),
    mul_div_mul_left_eq_div]

@[simp] theorem commutatorHom_rephase [ContinuousMul X]
    (c : X → Circle) (hc : Continuous c) (hc₁ : c 1 = 1) :
    (D.rephase c hc hc₁).commutatorHom = D.commutatorHom := by
  ext y x
  simp

/-- The commutator identifies the phase group with its Pontryagin dual. -/
def Duality : Prop := IsHomeomorph D.commutatorHom

theorem duality_iff_isHomeomorph : D.Duality ↔ IsHomeomorph D.commutatorHom :=
  Iff.rfl

/-- The topological group isomorphism supplied by commutator duality. -/
def Duality.equiv {D : ProjectiveUnitaryLift X H} (h : D.Duality) : X ≃ₜ* PontryaginDual X where
  toHomeomorph := (D.duality_iff_isHomeomorph.mp h).homeomorph
  map_mul' := map_mul D.commutatorHom

@[simp] theorem Duality.equiv_apply {D : ProjectiveUnitaryLift X H} (h : D.Duality)
    (y : X) : h.equiv y = D.commutatorHom y :=
  (rfl)

@[simp] theorem Duality.symm_equiv_commutatorHom {D : ProjectiveUnitaryLift X H} (h : D.Duality)
    (y : X) : h.equiv.symm (D.commutatorHom y) = y := by
  rw [← h.equiv_apply, ContinuousMulEquiv.symm_apply_apply]

@[simp] theorem Duality.commutatorHom_symm_equiv {D : ProjectiveUnitaryLift X H} (h : D.Duality)
    (φ : PontryaginDual X) : D.commutatorHom (h.equiv.symm φ) = φ := by
  rw [← h.equiv_apply, ContinuousMulEquiv.apply_symm_apply]

/-- Duality can be checked by exhibiting an isomorphism with the given pairing. -/
theorem duality_iff :
    D.Duality ↔ ∃ e : X ≃ₜ* PontryaginDual X, ∀ y x, e y x = D.commutator x y := by
  refine ⟨fun h => ⟨h.equiv, fun y x => by simp⟩, ?_⟩
  rintro ⟨e, he⟩
  have h : ⇑D.commutatorHom = ⇑e := funext fun y =>
    PontryaginDual.ext fun x => (D.commutatorHom_apply _ _).trans (he _ _).symm
  rw [duality_iff_isHomeomorph, h]
  exact e.toHomeomorph.isHomeomorph

@[simp] theorem duality_rephase_iff [ContinuousMul X]
    (c : X → Circle) (hc : Continuous c) (hc₁ : c 1 = 1) :
    (D.rephase c hc hc₁).Duality ↔ D.Duality := by
  simp only [duality_iff_isHomeomorph, commutatorHom_rephase]

end TauCeti.ProjectiveUnitaryLift
