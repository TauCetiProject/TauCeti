/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Extended
import TauCeti.RingTheory.AdicCompletion.Exactness
import TauCeti.RingTheory.Idempotents.Module

/-!
# Completing linear maps between algebras along an extended ideal

For an ideal `I` of `R` and an `R`-algebra `S`, the completion along `I S` carries a ring
structure. To complete a trace between such rings we transport Mathlib's module map
`AdicCompletion.map` along `AdicCompletion.mapAlgebraMapLinearEquiv`. This preserves the
projection formula even without finiteness assumptions on the algebras or the ideal.
The induced map is linear in the original map, so a finite sum of orthogonal projections
giving the identity still gives a decomposition after completion.
-/

public section

namespace AdicCompletion

variable {R S T U : Type*} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
  [Algebra R S] [Algebra R T] [Algebra R U] (I : Ideal R)

local notation:max "J" A:max => I.map (algebraMap R A)

/-- The linear map on the ring completions along the extensions of `I` induced by an
`R`-linear map between `R`-algebras, bundled linearly in the inducing map. -/
noncomputable def mapExtended :
    (S →ₗ[R] T) →ₗ[R] (AdicCompletion (J S) S →ₗ[R] AdicCompletion (J T) T) :=
  ((mapAlgebraMapLinearEquiv I S S).arrowCongr (mapAlgebraMapLinearEquiv I T T)).toLinearMap ∘ₗ
    LinearMap.restrictScalarsₗ R (AdicCompletion I R) _ _ R ∘ₗ map I

/-- The induced map agrees with the module completion in module coordinates. -/
theorem mapExtended_apply (f : S →ₗ[R] T) (x : AdicCompletion (J S) S) :
    mapExtended I f x = mapAlgebraMapLinearEquiv I T T
      (map I f ((mapAlgebraMapLinearEquiv I S S).symm x)) :=
  (rfl)

/-- The completed map takes a representative at precision `n` to its image at that precision. -/
theorem val_mapExtended_of_eq_mk (f : S →ₗ[R] T) {x : AdicCompletion (J S) S} {n : ℕ} {s : S}
    (h : x.val n = Submodule.Quotient.mk s) :
    (mapExtended I f x).val n = Submodule.Quotient.mk (f s) := by
  simp only [mapExtended_apply, val_mapAlgebraMapLinearEquiv, map_val_apply,
    val_mapAlgebraMapLinearEquiv_symm, h, Submodule.quotEquivOfEqRestrictScalars_symm_mk,
    LinearMap.reduceModIdeal_apply, Submodule.quotEquivOfEqRestrictScalars_mk]

/-- On elements coming from the source algebra, the completed map acts by `f`. -/
@[simp]
theorem mapExtended_of (f : S →ₗ[R] T) (s : S) :
    mapExtended I f (of (J S) S s) = of (J T) T (f s) := by
  simp [mapExtended_apply, map_of]

/-- Completion along extended ideals preserves identity maps. -/
@[simp]
theorem mapExtended_id :
    mapExtended I (LinearMap.id (R := R) (M := S)) = LinearMap.id := by
  exact LinearMap.ext fun x ↦ by simp [mapExtended_apply]

/-- Completion along extended ideals preserves composition. -/
theorem mapExtended_comp_apply (f : S →ₗ[R] T) (g : T →ₗ[R] U) (x : AdicCompletion (J S) S) :
    mapExtended I g (mapExtended I f x) = mapExtended I (g ∘ₗ f) x := by
  simp [mapExtended_apply, map_comp_apply]

/-- The composite of two completed linear maps is the completion of their composite. -/
theorem mapExtended_comp (f : S →ₗ[R] T) (g : T →ₗ[R] U) :
    mapExtended I g ∘ₗ mapExtended I f = mapExtended I (g ∘ₗ f) :=
  LinearMap.ext (mapExtended_comp_apply I f g)

/-- Maps with the same image still have the same image after completion along extended ideals. -/
theorem range_mapExtended_eq_of_range_eq {f : S →ₗ[R] U} {g : T →ₗ[R] U}
    (h : LinearMap.range f = LinearMap.range g) :
    LinearMap.range (mapExtended I f) = LinearMap.range (mapExtended I g) := by
  have he : LinearMap.range (map I f) = LinearMap.range (map I g) := by
    rw [range_map_eq_range_map_subtype, range_map_eq_range_map_subtype I g, h]
  ext x
  simp only [LinearMap.mem_range, mapExtended_apply, ← LinearEquiv.eq_symm_apply]
  let y := (mapAlgebraMapLinearEquiv I U U).symm x
  rw [← (mapAlgebraMapLinearEquiv I S S).symm.surjective.exists (p := fun z ↦ map I f z = y),
    ← (mapAlgebraMapLinearEquiv I T T).symm.surjective.exists (p := fun z ↦ map I g z = y),
    ← LinearMap.mem_range, ← LinearMap.mem_range, he]

/-- Completing a family of pairwise orthogonal endomorphisms summing to the identity
over a finite set gives an internal direct sum of the ranges of the completed maps. -/
theorem isInternal_range_mapExtended_of_sum_eq {ι : Type*} [DecidableEq ι]
    {p : ι → S →ₗ[R] S} (s : Finset ι) (ho : ∀ i j, i ≠ j → p i ∘ₗ p j = 0)
    (hs : ∑ i ∈ s, p i = LinearMap.id) :
    DirectSum.IsInternal fun i ↦ LinearMap.range (mapExtended I (p i)) := by
  refine TauCeti.isInternal_range_of_sum_eq s (fun i j hij y ↦ ?_) (fun y ↦ ?_)
  · rw [mapExtended_comp_apply, ho i j hij, _root_.map_zero, LinearMap.zero_apply]
  · rw [← LinearMap.sum_apply, ← map_sum, hs, mapExtended_id, LinearMap.id_apply]

/-- On algebra homomorphisms the completed linear map agrees with `mapₐ`. -/
theorem mapExtended_toLinearMap (f : S →ₐ[R] T) (hf : J S ≤ (J T).comap f)
    (x : AdicCompletion (J S) S) :
    mapExtended I f.toLinearMap x = mapₐ f hf x := by
  rw [mapExtended_apply, mapAlgebraMapLinearEquiv_map_algHom I f hf,
    LinearEquiv.apply_symm_apply]

/-- A trace satisfying the projection formula along `f` retains it on completions. -/
theorem mapExtended_mapₐ_mul (f : S →ₐ[R] T) (hf : J S ≤ (J T).comap f)
    (g : T →ₗ[R] S) (hg : ∀ x y, g (f x * y) = x * g y)
    (x : AdicCompletion (J S) S) (y : AdicCompletion (J T) T) :
    mapExtended I g (mapₐ f hf x * y) = x * mapExtended I g y := by
  rw [← mapExtended_toLinearMap I f hf]
  refine ext fun n ↦ ?_
  obtain ⟨s, hs⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  obtain ⟨t, ht⟩ := Submodule.Quotient.mk_surjective _ (y.val n)
  have h : (mapExtended I f.toLinearMap x * y).val n = Submodule.Quotient.mk (f s * t) := by
    rw [val_mul, val_mapExtended_of_eq_mk I _ hs.symm, ← ht, AlgHom.toLinearMap_apply]
    simp only [Ideal.Quotient.mk_eq_mk, map_mul]
  rw [val_mapExtended_of_eq_mk I g h, hg, val_mul, val_mapExtended_of_eq_mk I g ht.symm, ← hs]
  simp only [Ideal.Quotient.mk_eq_mk, map_mul]

end AdicCompletion
