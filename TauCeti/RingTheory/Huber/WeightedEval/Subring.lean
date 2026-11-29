/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Normed
public import TauCeti.RingTheory.Huber.WeightedEval.Continuous
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Subring

/-!
# Evaluation of unit-weight restricted series with integral coefficients

Over a complete ultrametric normed field `K`, a unit-bounded restricted power series
`f ∈ K°⟨T₁, …, Tₙ⟩` (`TauCeti.Huber.weightedSubring` at unit weights) can be evaluated at any
integral tuple `a : Fin n → K°` via `TauCeti.Huber.weightedSubringEvalHom a : K°⟨T₁, …, Tₙ⟩ →+* K°`.
This lifts `TauCeti.Huber.weightedEvalHom` along the subring identification
`TauCeti.Huber.weightedRestrictedSubringEquivWeightedSubring`, agrees with `weightedEvalHom` after
coercion to `K` (`TauCeti.Huber.coe_weightedSubringEvalHom`), and satisfies the expected generator
laws on constants and coordinate variables.

## Main definitions

* `TauCeti.Huber.weightedSubringEvalHom`: evaluation `K°⟨T₁, …, Tₙ⟩ →+* K°` at an integral tuple
  `a : Fin n → K°`.

## Main results

* `TauCeti.Huber.isWeightBounded_powerBoundedSubring`: any tuple in `A°` is weight-bounded at unit
  weights over a uniform nonarchimedean ring `A`.
* `TauCeti.Huber.weightedSubringEvalHom_def`: unfolding equation bridging
  `weightedSubringEvalHom` to `weightedEvalHom` and
  `weightedRestrictedSubringEquivWeightedSubring`.
* `TauCeti.Huber.coe_weightedSubringEvalHom`: coercion of `weightedSubringEvalHom` to `K` agrees
  with `weightedEvalHom`.
* `TauCeti.Huber.continuous_weightedSubringEvalHom`: `weightedSubringEvalHom a` is continuous.
* `TauCeti.Huber.weightedSubringEvalHom_weightedC`,
  `TauCeti.Huber.weightedSubringEvalHom_weightedX`, and
  `TauCeti.Huber.weightedSubringEvalHom_weightedPolynomialHom`: values on integral constants,
  coordinate variables, and embedded integral polynomials.
-/

public section

namespace TauCeti.Huber

open Filter Topology
open scoped NormedField

section Uniform

variable {n : ℕ} {A : Type*} [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A] [IsUniform A]

/-- Any tuple of power-bounded elements `a : Fin n → A°` is weight-bounded at unit weights in
`A°` equipped with the subspace topology. -/
theorem isWeightBounded_powerBoundedSubring (a : Fin n → powerBoundedSubring A) :
    IsWeightBounded (RingHom.id (powerBoundedSubring A))
      (fun _ : Fin n ↦ ({1} : Set (powerBoundedSubring A))) a :=
  (isWeightBounded_one_weight_iff_forall_isPowerBounded _ _).mpr fun _ ↦
    isPowerBounded_iff.mpr
      ((Subring.isBounded_preimage_subtype (powerBoundedSubring A)
        (IsUniform.isBounded_powerBoundedSubring (A := A))).subset fun _ _ ↦ SetLike.coe_mem _)

end Uniform

section NormedField

variable {n : ℕ} {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- **Evaluation of integral series at integral tuples** as a ring homomorphism
`K°⟨T₁, …, Tₙ⟩ →+* K°`. -/
noncomputable def weightedSubringEvalHom (a : Fin n → powerBoundedSubring K) :
    weightedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight
        (powerBoundedSubring K) →+*
      powerBoundedSubring K :=
  (weightedEvalHom isWeightFamily_one_weight continuousAt_id
      (isWeightBounded_powerBoundedSubring a)).comp
    (weightedRestrictedSubringEquivWeightedSubring (powerBoundedSubring K)).symm.toRingHom

/-- Unfolding equation bridging `weightedSubringEvalHom` to `weightedEvalHom` and
`weightedRestrictedSubringEquivWeightedSubring`. -/
theorem weightedSubringEvalHom_def (a : Fin n → powerBoundedSubring K) :
    weightedSubringEvalHom a =
      (weightedEvalHom isWeightFamily_one_weight continuousAt_id
          (isWeightBounded_powerBoundedSubring a)).comp
        (weightedRestrictedSubringEquivWeightedSubring (powerBoundedSubring K)).symm.toRingHom :=
  (rfl)

/-- Evaluating an integral series `f ∈ K°⟨T₁, …, Tₙ⟩` at an integral tuple `a : Fin n → K°`
via `weightedSubringEvalHom` agrees after coercion to `K` with `weightedEvalHom` on `f.val`. -/
theorem coe_weightedSubringEvalHom (a : Fin n → powerBoundedSubring K)
    (f : weightedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight
      (powerBoundedSubring K)) :
    ((weightedSubringEvalHom a f : powerBoundedSubring K) : K) =
      weightedEvalHom isWeightFamily_one_weight continuousAt_id
        ((isWeightBounded_one_weight_iff_forall_isPowerBounded (RingHom.id K) _).mpr fun i ↦
          mem_powerBoundedSubring.mp (a i).property)
        f.val := by
  have hb : IsWeightBounded (RingHom.id K) (fun _ : Fin n ↦ ({1} : Set K))
      (fun i ↦ (a i : K)) :=
    (isWeightBounded_one_weight_iff_forall_isPowerBounded (RingHom.id K) _).mpr fun i ↦
      mem_powerBoundedSubring.mp (a i).property
  have hcont : Continuous (powerBoundedSubring K).subtype := continuous_subtypeVal
  let toSub := weightedMap (k := n) (φ := (powerBoundedSubring K).subtype) hcont
    isWeightFamily_one_weight isWeightFamily_one_weight (fun _ ↦ by simp)
  have hExt := weightedRestrictedSubring_ringHom_ext_of_continuous isWeightFamily_one_weight
    (f := (powerBoundedSubring K).subtype.comp (weightedEvalHom isWeightFamily_one_weight
      continuousAt_id (isWeightBounded_powerBoundedSubring a)))
    (g := (weightedEvalHom isWeightFamily_one_weight continuousAt_id hb).comp toSub)
    (hcont.comp (continuous_weightedEvalHom _ _ _))
    ((continuous_weightedEvalHom _ _ _).comp (continuous_weightedMap _ _ _ _))
    (fun c ↦ by
      dsimp only [toSub, RingHom.comp_apply]
      rw [weightedEvalHom_weightedC, weightedMap_weightedC, weightedEvalHom_weightedC]
      simp)
    (fun i ↦ by
      dsimp only [toSub, RingHom.comp_apply]
      rw [weightedEvalHom_weightedX, weightedMap_weightedX, weightedEvalHom_weightedX]
      simp)
  have htoSub : ∀ g, toSub g = (weightedRestrictedSubringEquivWeightedSubring
      (powerBoundedSubring K) g).val := fun g ↦ Subtype.ext (by
    dsimp only [toSub]
    rw [coe_weightedMap, coe_weightedRestrictedSubringEquivWeightedSubring])
  have hval : toSub ((weightedRestrictedSubringEquivWeightedSubring
      (powerBoundedSubring K)).symm f) = f.val := by
    rw [htoSub, (weightedRestrictedSubringEquivWeightedSubring _).apply_symm_apply]
  simpa only [weightedSubringEvalHom, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, Subring.coe_subtype, hval]
    using RingHom.congr_fun hExt
      ((weightedRestrictedSubringEquivWeightedSubring (powerBoundedSubring K)).symm f)

/-- `weightedSubringEvalHom a` fixes integral constants. -/
@[simp]
theorem weightedSubringEvalHom_weightedC (a : Fin n → powerBoundedSubring K)
    (c : powerBoundedSubring K) :
    weightedSubringEvalHom a
        ⟨weightedC (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight (c : K),
          (weightedC_mem_weightedSubring isWeightFamily_one_weight).mpr c.property⟩ = c := by
  simp [weightedSubringEvalHom]

/-- `weightedSubringEvalHom a` sends the coordinate variable `Tᵢ` to `a i`. -/
@[simp]
theorem weightedSubringEvalHom_weightedX (a : Fin n → powerBoundedSubring K) (i : Fin n) :
    weightedSubringEvalHom a
        ⟨weightedX (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight i,
          weightedX_mem_weightedSubring_one_weight (powerBoundedSubring K) i⟩ = a i := by
  simp [weightedSubringEvalHom]

/-- Evaluation `weightedSubringEvalHom a` is continuous for the subspace topologies on
`K°⟨T₁, …, Tₙ⟩` and `K°`. -/
theorem continuous_weightedSubringEvalHom (a : Fin n → powerBoundedSubring K) :
    Continuous (weightedSubringEvalHom a) := by
  refine continuous_induced_rng.mpr ?_
  have h : (fun f ↦ ((weightedSubringEvalHom a f : powerBoundedSubring K) : K)) =
      fun f ↦ weightedEvalHom isWeightFamily_one_weight continuousAt_id
        ((isWeightBounded_one_weight_iff_forall_isPowerBounded (RingHom.id K) _).mpr fun i ↦
          mem_powerBoundedSubring.mp (a i).property)
        f.val :=
    funext (coe_weightedSubringEvalHom a)
  rw [Function.comp_def, h]
  exact (continuous_weightedEvalHom _ _ _).comp continuous_subtypeVal

/-- `weightedSubringEvalHom a` evaluates an embedded integral polynomial `p` to
`MvPolynomial.eval a p`. -/
@[simp]
theorem weightedSubringEvalHom_weightedPolynomialHom (a : Fin n → powerBoundedSubring K)
    (p : MvPolynomial (Fin n) (powerBoundedSubring K)) :
    weightedSubringEvalHom a
        ⟨weightedPolynomialHom (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight
            (MvPolynomial.map (powerBoundedSubring K).subtype p),
          weightedPolynomialHom_map_mem_weightedSubring_one_weight (powerBoundedSubring K) p⟩ =
      MvPolynomial.eval a p := by
  let f : MvPolynomial (Fin n) (powerBoundedSubring K) →+* powerBoundedSubring K :=
    (weightedSubringEvalHom a).comp
      ((weightedRestrictedSubringEquivWeightedSubring (powerBoundedSubring K)).toRingHom.comp
        (weightedPolynomialHom _ isWeightFamily_one_weight))
  have hf : f = MvPolynomial.eval a := by
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun i ↦ ?_)
    · simp [f]
    · simp [f]
  simpa [f] using RingHom.congr_fun hf p

end NormedField

end TauCeti.Huber
