/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FilteredAlgebra.Algebra
public import TauCeti.RingTheory.Ideal.Extended

/-!
# Completion along an extended ideal

For an ideal `I` of a commutative scalar ring and a possibly noncommutative algebra `A`,
the completion of the extended ideal has finite-order algebra projections to the native
quotients `A ⧸ (I.map (algebraMap R A)) ^ (k + 1)`. These projections are surjective,
commute with reduction, and determine completed elements. Compatible algebra maps into
these power quotients lift uniquely to the completion.
-/

public section

noncomputable section

namespace TauCeti

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (I : Ideal R)

/-- The finite-order projection with target expressed as a power of the extended ideal. -/
def extendedIdealCompletionProjection (k : ℕ) :
    (I.map (algebraMap R A)).algFiltration.completion →ₐ[R]
      A ⧸ (I.map (algebraMap R A)) ^ (k + 1) :=
  (Ideal.quotientEquivAlgOfEq R (Ideal.algFiltration_ideal _ (k + 1))).toAlgHom.comp
    ((I.map (algebraMap R A)).algFiltration.projectionₐ (R := R) k)

/-- The concrete extended-ideal projection is the filtration projection followed by the
canonical identification of its quotient ideal. -/
theorem extendedIdealCompletionProjection_apply (k : ℕ)
    (x : (I.map (algebraMap R A)).algFiltration.completion) :
    extendedIdealCompletionProjection I k x =
      Ideal.quotientEquivAlgOfEq R (Ideal.algFiltration_ideal _ (k + 1))
      ((I.map (algebraMap R A)).algFiltration.projection k x) := by
  simp only [extendedIdealCompletionProjection, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    TauCeti.AlgFiltration.projectionₐ_apply]

/-- The canonical map computes to the ordinary quotient map at each finite order. -/
@[simp]
theorem extendedIdealCompletionProjection_toCompletion (k : ℕ) (a : A) :
    extendedIdealCompletionProjection I k
      ((I.map (algebraMap R A)).algFiltration.toCompletion a) =
      Ideal.Quotient.mk _ a := by
  rw [extendedIdealCompletionProjection_apply, AlgFiltration.projection_toCompletion,
    Ideal.quotientEquivAlgOfEq_mk]

/-- Finite-order projections commute with reduction to a smaller order. -/
@[simp]
theorem factor_extendedIdealCompletionProjection {k l : ℕ} (h : k ≤ l)
    (x : (I.map (algebraMap R A)).algFiltration.completion) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.add_le_add_right h 1))
      (extendedIdealCompletionProjection I l x) = extendedIdealCompletionProjection I k x := by
  rw [extendedIdealCompletionProjection_apply, extendedIdealCompletionProjection_apply,
    ← AlgFiltration.factor_projection _ h x]
  have he (n : ℕ) :
      ⇑(Ideal.quotientEquivAlgOfEq R
        (Ideal.algFiltration_ideal (I.map (algebraMap R A)) (n + 1))) =
      ⇑(Ideal.Quotient.factor
        (Ideal.algFiltration_ideal (I.map (algebraMap R A)) (n + 1)).le) :=
    congrArg DFunLike.coe (Ideal.quotientEquivAlgOfEq_coe_eq_factor R _)
  rw [he, he, Ideal.Quotient.factor_comp_apply, Ideal.Quotient.factor_comp_apply]

/-- All finite-order projections determine an element of the extended-ideal completion. -/
@[ext]
theorem extendedIdealCompletion_ext
    {x y : (I.map (algebraMap R A)).algFiltration.completion}
    (h : ∀ k, extendedIdealCompletionProjection I k x =
      extendedIdealCompletionProjection I k y) : x = y := by
  apply (I.map (algebraMap R A)).algFiltration.completion_ext
  intro k
  apply (Ideal.quotientEquivAlgOfEq R (Ideal.algFiltration_ideal _ (k + 1))).injective
  simpa only [extendedIdealCompletionProjection_apply] using h k

/-- Every finite-order class is the projection of a completed element. -/
theorem extendedIdealCompletionProjection_surjective (k : ℕ) :
    Function.Surjective (extendedIdealCompletionProjection (A := A) I k) := by
  intro y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨(I.map (algebraMap R A)).algFiltration.toCompletion a,
    extendedIdealCompletionProjection_toCompletion I k a⟩

variable {B : Type*} [Semiring B] [Algebra R B]

/-- Lift compatible algebra maps into the native extended-ideal power quotients. -/
def extendedIdealCompletionLift
    (f : ∀ k, B →ₐ[R] A ⧸ (I.map (algebraMap R A)) ^ (k + 1))
    (hf : ∀ {k l} (h : k ≤ l),
      (Ideal.Quotient.factorₐ R
        (Ideal.pow_le_pow_right (Nat.add_le_add_right h 1))).comp (f l) = f k) :
    B →ₐ[R] (I.map (algebraMap R A)).algFiltration.completion :=
  (I.map (algebraMap R A)).algFiltration.liftₐ
    (fun k => (Ideal.Quotient.factorₐ R
      (Ideal.algFiltration_ideal (I.map (algebraMap R A)) (k + 1)).symm.le).comp (f k))
    (by
      intro k l h
      ext x
      change Ideal.Quotient.factor
          ((I.map (algebraMap R A)).algFiltration.antitone (Nat.add_le_add_right h 1))
          (Ideal.Quotient.factor
            (Ideal.algFiltration_ideal (I.map (algebraMap R A)) (l + 1)).symm.le (f l x)) =
        Ideal.Quotient.factor
          (Ideal.algFiltration_ideal (I.map (algebraMap R A)) (k + 1)).symm.le (f k x)
      have hx := AlgHom.congr_fun (hf h) x
      change Ideal.Quotient.factor
        (Ideal.pow_le_pow_right (Nat.add_le_add_right h 1)) (f l x) = f k x at hx
      rw [← hx, Ideal.Quotient.factor_comp_apply, Ideal.Quotient.factor_comp_apply])

/-- The native projections of the lift are precisely the prescribed algebra maps. -/
@[simp]
theorem extendedIdealCompletionLift_projection
    (f : ∀ k, B →ₐ[R] A ⧸ (I.map (algebraMap R A)) ^ (k + 1)) (hf) (k : ℕ) (x : B) :
    extendedIdealCompletionProjection I k (extendedIdealCompletionLift I f hf x) = f k x := by
  rw [extendedIdealCompletionProjection_apply, extendedIdealCompletionLift,
    AlgFiltration.projection_liftₐ]
  have he :
      ⇑(Ideal.quotientEquivAlgOfEq R
        (Ideal.algFiltration_ideal (I.map (algebraMap R A)) (k + 1))) =
      ⇑(Ideal.Quotient.factor
        (Ideal.algFiltration_ideal (I.map (algebraMap R A)) (k + 1)).le) :=
    congrArg DFunLike.coe (Ideal.quotientEquivAlgOfEq_coe_eq_factor R _)
  rw [he]
  change Ideal.Quotient.factor _
    (Ideal.Quotient.factor
      (Ideal.algFiltration_ideal (I.map (algebraMap R A)) (k + 1)).symm.le (f k x)) = _
  rw [Ideal.Quotient.factor_comp_apply, Ideal.Quotient.factor_eq, RingHom.id_apply]

/-- An algebra map with the prescribed native projections is the compatible-family lift. -/
theorem extendedIdealCompletionLift_unique
    (f : ∀ k, B →ₐ[R] A ⧸ (I.map (algebraMap R A)) ^ (k + 1)) (hf)
    (g : B →ₐ[R] (I.map (algebraMap R A)).algFiltration.completion)
    (hg : ∀ k, (extendedIdealCompletionProjection I k).comp g = f k) :
    g = extendedIdealCompletionLift I f hf := by
  apply AlgHom.ext
  intro x
  apply extendedIdealCompletion_ext I
  intro k
  rw [extendedIdealCompletionLift_projection]
  exact AlgHom.congr_fun (hg k) x

end TauCeti
