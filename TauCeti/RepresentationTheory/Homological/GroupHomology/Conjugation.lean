/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupHomology.InnerConjugation

/-!
# Conjugation and corestriction in group homology

Let `A ≤ G`, `β : B →* G`, and suppose `g⁻¹β(B)g ⊆ A`. Conjugating `β` by `g⁻¹`
and acting by `g⁻¹` on coefficients gives a compatible pair from `B` to `A`, hence a map
`Hₙ(B, Res_β M) ⟶ Hₙ(A, Res_A M)`. The homomorphism `β` need not be injective.

## References

* K. S. Brown, *Cohomology of Groups*, Chapter III, §8.
-/

public section

open CategoryTheory Rep

namespace TauCeti.groupHomology

open _root_.groupHomology

universe u

variable {k G B : Type u} [CommRing k] [Group G] [Group B]

/-- Conjugating `β` by `g⁻¹` gives a homomorphism into the target subgroup. -/
def conjCoresHom (A : Subgroup G) (β : B →* G) (g : G)
    (h : ∀ b, g⁻¹ * β b * g ∈ A) : B →* A :=
  ((MulAut.conj g⁻¹).toMonoidHom.comp β).codRestrict A (fun b ↦ by simpa using h b)

/-- The conjugation homomorphism sends `b` to `g⁻¹ * β b * g` in the ambient group. -/
@[simp]
theorem conjCoresHom_apply (A : Subgroup G) (β : B →* G) (g : G)
    (h : ∀ b, g⁻¹ * β b * g ∈ A) (b : B) :
    (conjCoresHom A β g h b : G) = g⁻¹ * β b * g := by
  simp [conjCoresHom]

/-- The coefficient map for conjugation followed by homological corestriction acts by `g⁻¹`. -/
def conjCoresCoeff (M : Rep k G) (A : Subgroup G) (β : B →* G) (g : G)
    (h : ∀ b, g⁻¹ * β b * g ∈ A) :
    res β M ⟶ res (conjCoresHom A β g h) (res A.subtype M) :=
  Rep.ofHom ⟨M.ρ g⁻¹, fun b ↦ by
    -- Restriction and codomain restriction preserve the underlying coefficient action.
    -- Unfolding their carriers identifies the intertwining equation with this equation in `G`.
    change M.ρ g⁻¹ ∘ₗ M.ρ (β b) = M.ρ ((MulAut.conj g⁻¹) (β b)) ∘ₗ M.ρ g⁻¹
    simp only [MulAut.conj_apply, inv_inv, ← Module.End.mul_eq_comp, ← map_mul]
    congr 1
    group⟩

/-- The underlying linear map of the homological conjugation coefficient map is `M.ρ g⁻¹`. -/
@[simp]
theorem conjCoresCoeff_hom_toLinearMap (M : Rep k G) (A : Subgroup G) (β : B →* G) (g : G)
    (h : ∀ b, g⁻¹ * β b * g ∈ A) :
    (conjCoresCoeff M A β g h).hom.toLinearMap = M.ρ g⁻¹ := by
  rfl

/-- The homological conjugation coefficient map acts by `g⁻¹` on each vector. -/
@[simp]
theorem conjCoresCoeff_hom_apply (M : Rep k G) (A : Subgroup G) (β : B →* G) (g : G)
    (h : ∀ b, g⁻¹ * β b * g ∈ A) (m : M) :
    (conjCoresCoeff M A β g h).hom m = M.ρ g⁻¹ m := by
  rfl

/-- Conjugation and corestriction along an arbitrary group homomorphism.
The compatible pair has homomorphism `b ↦ g⁻¹ * β b * g` and coefficient map `M.ρ g⁻¹`. -/
noncomputable def conjCores (M : Rep k G) (A : Subgroup G) (β : B →* G) (g : G)
    (h : ∀ b, g⁻¹ * β b * g ∈ A) (n : ℕ) :
    groupHomology (res β M) n ⟶ groupHomology (res A.subtype M) n :=
  map (conjCoresHom A β g h) (conjCoresCoeff M A β g h) n

/-- The conjugation-corestriction map is the existing compatible-pair homology map. -/
theorem conjCores_def (M : Rep k G) (A : Subgroup G) (β : B →* G) (g : G)
    (h : ∀ b, g⁻¹ * β b * g ∈ A) (n : ℕ) :
    conjCores M A β g h n =
      map (conjCoresHom A β g h) (conjCoresCoeff M A β g h) n := by
  rfl

/-- In degree zero, conjugation-corestriction sends the class of `m` to the class of `g⁻¹·m`. -/
@[simp]
theorem conjCores_H0π_apply (M : Rep k G) (A : Subgroup G) (β : B →* G) (g : G)
    (h : ∀ b, g⁻¹ * β b * g ∈ A) (m : M) :
    conjCores M A β g h 0 (H0π (res β M) m) =
      H0π (res A.subtype M) (M.ρ g⁻¹ m) := by
  rw [conjCores_def, H0π_comp_map_apply, conjCoresCoeff_hom_apply]

/-- Under the degree-zero coinvariant isomorphisms, conjugation-corestriction sends
the class of `m` to the class of `g⁻¹·m`. -/
theorem conjCores_H0Iso_hom_apply (M : Rep k G) (A : Subgroup G)
    (β : B →* G) (g : G) (h : ∀ b, g⁻¹ * β b * g ∈ A) (m : M) :
    (H0Iso (res A.subtype M)).hom
      (conjCores M A β g h 0 ((H0Iso (res β M)).inv
        (Representation.Coinvariants.mk (res β M).ρ m))) =
      Representation.Coinvariants.mk (res A.subtype M).ρ (M.ρ g⁻¹ m) := by
  rw [coinvariantsMk_comp_H0Iso_inv_apply, conjCores_H0π_apply, H0π_comp_H0Iso_hom_apply]

/-- A further change-of-group map followed by conjugation-corestriction composes its
homomorphism with `β`, without requiring either homomorphism to be injective. -/
@[reassoc]
theorem conjCores_comp {B' : Type u} [Group B'] (M : Rep k G) (A : Subgroup G)
    (β : B →* G) (β' : B' →* B) (g : G) (h : ∀ b, g⁻¹ * β b * g ∈ A) (n : ℕ) :
    map β' (𝟙 (res (β.comp β') M)) n ≫ conjCores M A β g h n =
      conjCores M A (β.comp β') g (fun b ↦ h (β' b)) n := by
  rw [conjCores_def, conjCores_def, ← map_comp]
  apply map_congr ?_ ?_ n
  · ext b
    simp [conjCoresHom, MonoidHom.comp_apply, MonoidHom.codRestrict_apply]
  · ext m
    simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap,
      LinearMap.coe_comp, Function.comp_apply, Rep.hom_id,
      Representation.IntertwiningMap.toLinearMap_id,
      resMap_hom_toLinearMap, conjCoresCoeff_hom_toLinearMap, LinearMap.id_apply]

/-- At `g = 1`, conjugation-corestriction is the ordinary change-of-group map
with the identity coefficient morphism. -/
theorem conjCores_one (M : Rep k G) (A : Subgroup G) (β : B →* G)
    (hβ : ∀ b, β b ∈ A) (n : ℕ) :
    conjCores M A β 1 (fun b ↦ by simpa using hβ b) n =
      map (β.codRestrict A hβ) (𝟙 (res β M)) n := by
  rw [conjCores_def]
  refine map_congr (MonoidHom.ext fun b ↦ Subtype.ext (by simp)) ?_ n
  simp only [conjCoresCoeff_hom_toLinearMap, inv_one, map_one, Module.End.one_eq_id]
  exact (congrArg (fun f ↦ f.toLinearMap) (Rep.hom_id (res β M))).symm

/-- Right multiplication by a target subgroup element preserves the conjugation
membership condition. -/
theorem conjCores_mul_right_mem (A : Subgroup G) (β : B →* G) (g : G)
    (h : ∀ b, g⁻¹ * β b * g ∈ A) (a : A) (b : B) :
    (g * a)⁻¹ * β b * (g * a) ∈ A := by
  simpa only [mul_inv_rev, mul_assoc] using
    A.mul_mem (A.mul_mem (A.inv_mem a.property) (h b)) a.property

/-- Right multiplication of the conjugating element by an element of the target subgroup
does not change conjugation-corestriction. -/
theorem conjCores_mul_right (M : Rep k G) (A : Subgroup G) (β : B →* G) (g : G)
    (h : ∀ b, g⁻¹ * β b * g ∈ A) (a : A) (n : ℕ) :
    conjCores M A β (g * a) (conjCores_mul_right_mem A β g h a) n =
      conjCores M A β g h n := by
  let φ := (MulAut.conj a⁻¹).toMonoidHom
  have hφ : ∀ x, φ x = a⁻¹ * x * a := by
    intro x
    simp [φ]
  let f := innerConjCoeff a φ hφ (res A.subtype M)
  have hf : map φ f n = 𝟙 _ :=
    map_eq_id_of_inner a φ hφ (res A.subtype M) f
      (fun m ↦ innerConjCoeff_hom_apply a φ hφ (res A.subtype M) m) n
  have hfl : f.hom.toLinearMap = (res A.subtype M).ρ a⁻¹ := by
    exact innerConjCoeff_hom_toLinearMap a φ hφ (res A.subtype M)
  have hc : conjCores M A β g h n ≫ map φ f n =
      conjCores M A β (g * a) (conjCores_mul_right_mem A β g h a) n := by
    rw [conjCores_def, conjCores_def, ← map_comp]
    apply map_congr ?_ ?_ n
    · ext b
      simp [φ, conjCoresHom, mul_assoc]
    · simp only [Rep.hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap,
        conjCoresCoeff_hom_toLinearMap, hfl]
      -- Restricting coefficients along `A.subtype` evaluates at the ambient element of `a⁻¹`.
      -- The subgroup inverse coerces to `(a : G)⁻¹`, so this is the underlying linear-map equation.
      change M.ρ (a : G)⁻¹ ∘ₗ M.ρ g⁻¹ = M.ρ (g * a)⁻¹
      rw [mul_inv_rev, map_mul, Module.End.mul_eq_comp]
  simpa only [hf, Category.comp_id] using hc.symm

end TauCeti.groupHomology
