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
continuous bicharacter. Its columns are the characters by which conjugation
acts on the operators of the lift. We single out the case where these columns
identify the group with its Pontryagin dual.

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

/-- The cocycle law makes the commutator multiplicative in the first variable. -/
theorem commutator_mul_left (x y z : X) :
    D.commutator (x * y) z = D.commutator x z * D.commutator y z := by
  simp only [commutator_def, div_mul_div_comm, div_eq_div_iff_mul_eq_mul]
  apply mul_right_cancel (b := D.multiplier x y)
  have h := D.multiplier_mul_mul x z y
  rw [mul_comm x z, mul_comm z y] at h
  calc
    _ = (D.multiplier (x * y) z * D.multiplier x y) *
        (D.multiplier z x * D.multiplier z y) := by ac_rfl
    _ = D.multiplier y z * D.multiplier z x *
        (D.multiplier z y * D.multiplier x (y * z)) := by
      rw [D.multiplier_mul_mul]
      ac_rfl
    _ = (D.multiplier x z * D.multiplier y z) *
        (D.multiplier z (x * y) * D.multiplier x y) := by
      rw [← h, mul_comm (D.multiplier z (x * y)), ← D.multiplier_mul_mul]
      ac_rfl
    _ = _ := by ac_rfl

theorem commutator_mul_right (x y z : X) :
    D.commutator x (y * z) = D.commutator x y * D.commutator x z := by
  rw [D.commutator_swap, D.commutator_mul_left, mul_inv, ← D.commutator_swap,
    ← D.commutator_swap]

@[fun_prop]
theorem continuous_commutator : Continuous (Function.uncurry D.commutator) :=
  D.continuous_multiplier.div' (D.continuous_multiplier.comp continuous_swap)

/-- Interchanging the two lifted operators introduces exactly the commutator phase. -/
theorem mul_eq_commutator_smul (x y : X) :
    D x * D y = D.commutator x y • (D y * D x) := by
  rw [D.mul_eq, D.mul_eq y, mul_comm y x, smul_smul, commutator_def, div_mul_cancel]

/-- The column at `y` is the eigencharacter of the lifted operator at `y`. -/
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
