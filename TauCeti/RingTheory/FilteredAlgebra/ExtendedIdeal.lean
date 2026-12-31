/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FilteredAlgebra.AlgHom
public import TauCeti.RingTheory.Ideal.Extended
public import Mathlib.RingTheory.AdicCompletion.Basic

import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Ideal.Quotient.Operations

/-!
# Completion along an extended ideal

For an ideal `I` of a commutative scalar ring and a possibly noncommutative algebra `A`,
the completion of the extended ideal has finite-order algebra projections to the native
quotients `A ⧸ (I.map (algebraMap R A)) ^ (k + 1)`. These projections are surjective,
commute with reduction, and determine completed elements. Compatible algebra maps into
these power quotients lift uniquely to the completion. Scalar-adic separatedness makes the
canonical map injective, without finite-generation or completeness assumptions.

Every `R`-algebra map `A → B` carries the powers of the extended ideal of `A` into those of `B`,
so it induces an algebra map `Ideal.extendedIdealCompletionMap` of completions, functorially; an
algebra isomorphism induces the isomorphism `Ideal.extendedIdealCompletionCongr`.
-/

public section

noncomputable section

namespace Ideal

open TauCeti

variable {R : Type*} [CommRing R] (I : Ideal R)

/-- The canonical extended-ideal completion, on the carrier of compatible families in the
finite-order quotients of the extended ideal. -/
abbrev extendedIdealCompletion (A : Type*) [Ring A] [Algebra R A] :=
  (I.map (algebraMap R A)).algFiltration.completion

/-- The canonical algebra map into the extended-ideal completion. -/
abbrev extendedIdealToCompletionₐ (A : Type*) [Ring A] [Algebra R A] :
    A →ₐ[R] I.extendedIdealCompletion A :=
  (I.map (algebraMap R A)).algFiltration.toCompletionₐ (R := R)

variable {A : Type*} [Ring A] [Algebra R A]

/-- The finite-order projection with target expressed as a power of the extended ideal. -/
def extendedIdealCompletionProjection (k : ℕ) :
    I.extendedIdealCompletion A →ₐ[R]
      A ⧸ (I.map (algebraMap R A)) ^ (k + 1) :=
  (Ideal.quotientEquivAlgOfEq R (Ideal.algFiltration_ideal _ (k + 1))).toAlgHom.comp
    ((I.map (algebraMap R A)).algFiltration.projectionₐ (R := R) k)

/-- The concrete extended-ideal projection is the filtration projection followed by the
canonical identification of its quotient ideal. -/
theorem extendedIdealCompletionProjection_apply (k : ℕ)
    (x : I.extendedIdealCompletion A) :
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
    (x : I.extendedIdealCompletion A) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.add_le_add_right h 1))
      (extendedIdealCompletionProjection I l x) = extendedIdealCompletionProjection I k x := by
  rw [extendedIdealCompletionProjection_apply, extendedIdealCompletionProjection_apply,
    ← AlgFiltration.factor_projection _ h x]
  exact (quotientEquivAlgOfEq_factor R
    (Ideal.algFiltration_ideal _ (l + 1)) (Ideal.algFiltration_ideal _ (k + 1))
    ((I.map (algebraMap R A)).algFiltration.antitone (Nat.add_le_add_right h 1))
    (Ideal.pow_le_pow_right (Nat.add_le_add_right h 1))
    ((I.map (algebraMap R A)).algFiltration.projection l x)).symm

/-- All finite-order projections determine an element of the extended-ideal completion. -/
@[ext]
theorem extendedIdealCompletion_ext
    {x y : I.extendedIdealCompletion A}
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

/-- A scalar-adically separated algebra embeds into its extended-ideal completion.
No finite-generation or completeness hypothesis is needed. -/
theorem extendedIdealToCompletionₐ_injective_of_isHausdorff [IsHausdorff I A] :
    Function.Injective (I.extendedIdealToCompletionₐ A) := by
  apply (RingHom.injective_iff_ker_eq_bot
    ((I.map (algebraMap R A)).algFiltration.toCompletionₐ (R := R)).toRingHom).mpr
  rw [AlgHom.toRingHom_eq_coe, AlgFiltration.coe_toCompletionₐ,
    AlgFiltration.ker_toCompletion]
  ext a
  rw [Submodule.mem_iInf, Submodule.mem_bot]
  constructor
  · intro ha
    apply IsHausdorff.haus' (I := I)
    intro n
    apply SModEq.zero.mpr
    rw [Ideal.pow_smul_top_eq_restrictScalars_map_pow]
    simpa only [Ideal.algFiltration_ideal, Submodule.restrictScalars_mem] using ha n
  · rintro rfl n
    exact zero_mem _

variable {B : Type*} [Semiring B] [Algebra R B]

/-- Lift compatible algebra maps into the native extended-ideal power quotients. -/
def extendedIdealCompletionLift
    (f : ∀ k, B →ₐ[R] A ⧸ (I.map (algebraMap R A)) ^ (k + 1))
    (hf : ∀ {k l} (h : k ≤ l),
      (Ideal.Quotient.factorₐ R
        (Ideal.pow_le_pow_right (Nat.add_le_add_right h 1))).comp (f l) = f k) :
    B →ₐ[R] I.extendedIdealCompletion A :=
  (I.map (algebraMap R A)).algFiltration.liftₐ
    (fun k => (Ideal.quotientEquivAlgOfEq R
      (Ideal.algFiltration_ideal (I.map (algebraMap R A)) (k + 1))).symm.toAlgHom.comp (f k))
    (by
      intro k l h
      simp only [Ideal.quotientEquivAlgOfEq_symm]
      rw [← AlgHom.comp_assoc,
        ← quotientEquivAlgOfEq_comp_factorₐ R
          (Ideal.algFiltration_ideal _ (l + 1)).symm
          (Ideal.algFiltration_ideal _ (k + 1)).symm
          (Ideal.pow_le_pow_right (Nat.add_le_add_right h 1))
          ((I.map (algebraMap R A)).algFiltration.antitone
            (Nat.add_le_add_right h 1)), AlgHom.comp_assoc, hf h])

/-- The native projections of the lift are precisely the prescribed algebra maps. -/
@[simp]
theorem extendedIdealCompletionProjection_extendedIdealCompletionLift
    (f : ∀ k, B →ₐ[R] A ⧸ (I.map (algebraMap R A)) ^ (k + 1)) (hf) (k : ℕ) (x : B) :
    extendedIdealCompletionProjection I k (extendedIdealCompletionLift I f hf x) = f k x := by
  rw [extendedIdealCompletionProjection_apply, extendedIdealCompletionLift,
    AlgFiltration.projection_liftₐ]
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]

/-- An algebra map with the prescribed native projections is the compatible-family lift. -/
theorem extendedIdealCompletionLift_unique
    (f : ∀ k, B →ₐ[R] A ⧸ (I.map (algebraMap R A)) ^ (k + 1)) (hf)
    (g : B →ₐ[R] I.extendedIdealCompletion A)
    (hg : ∀ k, (extendedIdealCompletionProjection I k).comp g = f k) :
    g = extendedIdealCompletionLift I f hf := by
  apply AlgHom.ext
  intro x
  apply extendedIdealCompletion_ext I
  intro k
  rw [extendedIdealCompletionProjection_extendedIdealCompletionLift]
  exact AlgHom.congr_fun (hg k) x

/-! ### Maps of completions -/

section Map

variable {B C : Type*} [Ring B] [Algebra R B] [Ring C] [Algebra R C]

/-- An algebra map carries each power of the extended ideal of its source into the same power of
the extended ideal of its target. -/
theorem map_algebraMap_pow_le_comap (f : A →ₐ[R] B) (n : ℕ) :
    (I.map (algebraMap R A)) ^ n ≤ ((I.map (algebraMap R B)) ^ n).comap f := by
  rw [← map_algebraMap_pow, ← map_algebraMap_pow, ← Ideal.map_le_iff_le_comap,
    map_map_algebraMap]

/-- The algebra map of extended-ideal completions induced by an algebra map. -/
def extendedIdealCompletionMap (f : A →ₐ[R] B) :
    I.extendedIdealCompletion A →ₐ[R] I.extendedIdealCompletion B :=
  (I.map (algebraMap R A)).algFiltration.mapCompletionₐ (I.map (algebraMap R B)).algFiltration f
    id monotone_id fun k => by
      rw [algFiltration_ideal, algFiltration_ideal]
      exact map_algebraMap_pow_le_comap I f (k + 1)

/-- At each finite order, the induced map of completions is the induced map of quotients. -/
@[simp]
theorem extendedIdealCompletionProjection_extendedIdealCompletionMap (f : A →ₐ[R] B) (k : ℕ)
    (x : I.extendedIdealCompletion A) :
    extendedIdealCompletionProjection I k (I.extendedIdealCompletionMap f x) =
      Ideal.quotientMapₐ _ f (map_algebraMap_pow_le_comap I f (k + 1))
        (extendedIdealCompletionProjection I k x) := by
  obtain ⟨a, ha⟩ :=
    Ideal.Quotient.mk_surjective ((I.map (algebraMap R A)).algFiltration.projection k x)
  rw [extendedIdealCompletionProjection_apply, extendedIdealCompletionMap,
    AlgFiltration.projection_mapCompletionₐ_of_le _ _ f id monotone_id _ k k le_rfl,
    extendedIdealCompletionProjection_apply, ← ha]
  simp only [quotient_map_mkₐ, quotientEquivAlgOfEq_mk, Quotient.mkₐ_eq_mk]

/-- The induced map of completions extends the original map. -/
@[simp]
theorem extendedIdealCompletionMap_toCompletion (f : A →ₐ[R] B) (a : A) :
    I.extendedIdealCompletionMap f ((I.map (algebraMap R A)).algFiltration.toCompletion a) =
      (I.map (algebraMap R B)).algFiltration.toCompletion (f a) := by
  rw [extendedIdealCompletionMap, AlgFiltration.mapCompletionₐ_toCompletion]

/-- The identity map induces the identity map of completions. -/
@[simp]
theorem extendedIdealCompletionMap_id :
    I.extendedIdealCompletionMap (AlgHom.id R A) = AlgHom.id R (I.extendedIdealCompletion A) := by
  rw [extendedIdealCompletionMap, AlgFiltration.mapCompletionₐ_id]

/-- The induced maps of completions compose. -/
theorem extendedIdealCompletionMap_comp (g : B →ₐ[R] C) (f : A →ₐ[R] B) :
    I.extendedIdealCompletionMap (g.comp f) =
      (I.extendedIdealCompletionMap g).comp (I.extendedIdealCompletionMap f) := by
  rw [extendedIdealCompletionMap, extendedIdealCompletionMap, extendedIdealCompletionMap,
    ← AlgFiltration.mapCompletionₐ_comp]
  -- The composite carries the cutoff `id ∘ id`; any two valid cutoffs give the same map.
  exact AlgFiltration.mapCompletionₐ_eq _ _ _ _ _ _ _ _ _

/-- An algebra isomorphism induces an isomorphism of extended-ideal completions. -/
def extendedIdealCompletionCongr (e : A ≃ₐ[R] B) :
    I.extendedIdealCompletion A ≃ₐ[R] I.extendedIdealCompletion B :=
  AlgEquiv.ofAlgHom (I.extendedIdealCompletionMap e.toAlgHom)
    (I.extendedIdealCompletionMap e.symm.toAlgHom)
    (by rw [← extendedIdealCompletionMap_comp, AlgEquiv.comp_symm, extendedIdealCompletionMap_id])
    (by rw [← extendedIdealCompletionMap_comp, AlgEquiv.symm_comp, extendedIdealCompletionMap_id])

/-- The isomorphism of completions is, as an algebra map, the map of completions induced by the
underlying algebra map. -/
theorem extendedIdealCompletionCongr_toAlgHom (e : A ≃ₐ[R] B) :
    (I.extendedIdealCompletionCongr e).toAlgHom = I.extendedIdealCompletionMap e.toAlgHom :=
  (rfl)

/-- The identity isomorphism induces the identity isomorphism of completions. -/
@[simp]
theorem extendedIdealCompletionCongr_refl :
    I.extendedIdealCompletionCongr (AlgEquiv.refl : A ≃ₐ[R] A) = AlgEquiv.refl :=
  AlgEquiv.coe_toAlgHom_injective (I.extendedIdealCompletionMap_id (A := A))

/-- The induced isomorphisms of completions compose. -/
@[simp]
theorem extendedIdealCompletionCongr_trans (e : A ≃ₐ[R] B) (e' : B ≃ₐ[R] C) :
    I.extendedIdealCompletionCongr (e.trans e') =
      (I.extendedIdealCompletionCongr e).trans (I.extendedIdealCompletionCongr e') :=
  AlgEquiv.coe_toAlgHom_injective (I.extendedIdealCompletionMap_comp e'.toAlgHom e.toAlgHom)

/-- The isomorphism of completions extends the original isomorphism. -/
@[simp]
theorem extendedIdealCompletionCongr_toCompletion (e : A ≃ₐ[R] B) (a : A) :
    I.extendedIdealCompletionCongr e ((I.map (algebraMap R A)).algFiltration.toCompletion a) =
      (I.map (algebraMap R B)).algFiltration.toCompletion (e a) :=
  extendedIdealCompletionMap_toCompletion I e.toAlgHom a

/-- The inverse of the isomorphism of completions is induced by the inverse isomorphism. -/
@[simp]
theorem extendedIdealCompletionCongr_symm (e : A ≃ₐ[R] B) :
    (I.extendedIdealCompletionCongr e).symm = I.extendedIdealCompletionCongr e.symm :=
  (rfl)

end Map

end Ideal
