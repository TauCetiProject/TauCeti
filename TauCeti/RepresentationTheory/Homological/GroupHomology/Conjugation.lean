/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Functoriality
public import TauCeti.RepresentationTheory.Homological.GroupHomology.InnerConjugation

/-!
# Conjugation and corestriction in group homology

Let `A ≤ G`, `β : B →* G`, and suppose `g⁻¹β(B)g ⊆ A`. Conjugating `β` by `g⁻¹`
and acting by `g⁻¹` on coefficients gives a compatible pair from `B` to `A`, hence a map
`Hₙ(B, Res_β M) ⟶ Hₙ(A, Res_A M)`. The homomorphism `β` need not be injective.

For a subgroup `H ≤ G` and `g : G`, `Subgroup.groupHomologyConj` is the conjugation map
`c_g : Hₙ(H, M) → Hₙ(gHg⁻¹, M)` induced by `h ↦ g h g⁻¹` on groups and by `M.ρ g` on
coefficients, the homological counterpart of `Subgroup.groupCohomologyConj`. In degree zero it
sends the class of `m` to the class of `g • m`. After identifying the target subgroups, `c_1` is
the identity (`Subgroup.groupHomologyConj_one`), `c_g ∘ c_h = c_{gh}`
(`Subgroup.groupHomologyConj_mul`), and `c_g` is the identity for `g ∈ H`
(`Subgroup.groupHomologyConj_of_mem`), by the inner triviality
`TauCeti.groupHomology.map_eq_id_of_inner`. Finally `c_g` is the conjugation-corestriction map
from `H` to `gHg⁻¹` for the inclusion of `H` and the element `g⁻¹`
(`Subgroup.groupHomologyConj_eq_conjCores`).

## References

* K. S. Brown, *Cohomology of Groups*, Chapter III, §8.
-/

public section

open CategoryTheory Rep
open scoped Pointwise

universe u

namespace TauCeti.groupHomology

open _root_.groupHomology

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

namespace Subgroup

open _root_.groupHomology

variable {k G : Type u} [CommRing k] [Group G] (H : Subgroup G) (A : Rep k G)

/-- The coefficient morphism for homological conjugation by `g` acts by `A.ρ g`, from the
restriction to `H` to the restriction to `gHg⁻¹` pulled back along `h ↦ g h g⁻¹`. -/
def groupHomologyConjCoeff (g : G) :
    res H.subtype A ⟶
      res (equivSMul (MulAut.conj g) H).toMonoidHom (res (MulAut.conj g • H).subtype A) :=
  Rep.ofHom ⟨A.ρ g, fun x ↦ by
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype,
      equivSMul_apply_coe, MulAut.smul_def, MulAut.conj_apply, ← Module.End.mul_eq_comp,
      ← map_mul]
    congr 1
    group⟩

/-- The underlying linear map of the homological conjugation coefficient morphism is the action
of `g`. -/
@[simp]
theorem groupHomologyConjCoeff_hom_toLinearMap (g : G) :
    (groupHomologyConjCoeff H A g).hom.toLinearMap = A.ρ g :=
  (rfl)

/-- The homological conjugation coefficient morphism acts by `g` on each vector. -/
@[simp]
theorem groupHomologyConjCoeff_hom_apply (g : G) (m : A) :
    (groupHomologyConjCoeff H A g).hom m = A.ρ g m :=
  (rfl)

/-- Conjugation by `g` sends the homology of `H` to that of `gHg⁻¹`, through the group
isomorphism `h ↦ g h g⁻¹` and the action of `g` on coefficients. -/
noncomputable def groupHomologyConj (g : G) (n : ℕ) :
    groupHomology (res H.subtype A) n ⟶ groupHomology (res (MulAut.conj g • H).subtype A) n :=
  groupHomology.map (equivSMul (MulAut.conj g) H).toMonoidHom (groupHomologyConjCoeff H A g) n

/-- On homology, conjugation is the map induced by conjugation of `H` onto `gHg⁻¹` and the
coefficient morphism `groupHomologyConjCoeff`. -/
theorem groupHomologyConj_eq_map (g : G) (n : ℕ) :
    groupHomologyConj H A g n =
      groupHomology.map (equivSMul (MulAut.conj g) H).toMonoidHom
        (groupHomologyConjCoeff H A g) n :=
  (rfl)

/-- In degree zero, conjugation sends the class of `m` to the class of `g • m`. -/
@[simp]
theorem groupHomologyConj_H0π_apply (g : G) (m : A) :
    groupHomologyConj H A g 0 (H0π (res H.subtype A) m) =
      H0π (res (MulAut.conj g • H).subtype A) (A.ρ g m) := by
  rw [groupHomologyConj_eq_map, H0π_comp_map_apply, groupHomologyConjCoeff_hom_apply]

/-- Under the degree-zero coinvariant isomorphisms, conjugation sends the class of `m` in the
`H`-coinvariants to the class of `g • m` in the `gHg⁻¹`-coinvariants. -/
theorem groupHomologyConj_H0Iso_hom_apply (g : G) (m : A) :
    (H0Iso (res (MulAut.conj g • H).subtype A)).hom
      (groupHomologyConj H A g 0 ((H0Iso (res H.subtype A)).inv
        (Representation.Coinvariants.mk (res H.subtype A).ρ m))) =
      Representation.Coinvariants.mk (res (MulAut.conj g • H).subtype A).ρ (A.ρ g m) := by
  rw [coinvariantsMk_comp_H0Iso_inv_apply, groupHomologyConj_H0π_apply,
    H0π_comp_H0Iso_hom_apply]

/-- Conjugation by `1` on group homology is the identity after identifying the target subgroup
with `H`. -/
@[reassoc]
theorem groupHomologyConj_one (n : ℕ) :
    groupHomologyConj H A 1 n ≫
      eqToHom (congrArg (fun U : Subgroup G ↦ groupHomology (res U.subtype A) n)
        (by rw [map_one, one_smul])) = 𝟙 _ := by
  rw [groupHomologyConj_eq_map, ← groupHomology.map_id (A := res H.subtype A) n]
  refine TauCeti.groupHomology.map_comp_eqToHom_subgroup (by rw [map_one, one_smul])
    (fun x ↦ by simp) ?_ n
  rw [groupHomologyConjCoeff_hom_toLinearMap, A.ρ.map_one, Module.End.one_eq_id]
  exact (congrArg (fun f ↦ f.toLinearMap) (Rep.hom_id (res H.subtype A))).symm

/-- Conjugating first by `h` and then by `g` agrees with conjugation by `g * h`, followed by
transport to the iterated conjugate subgroup. -/
@[reassoc]
theorem groupHomologyConj_mul (g h : G) (n : ℕ) :
    groupHomologyConj H A h n ≫ groupHomologyConj (MulAut.conj h • H) A g n =
      groupHomologyConj H A (g * h) n ≫
        eqToHom (congrArg (fun U : Subgroup G ↦ groupHomology (res U.subtype A) n)
          (by rw [map_mul, mul_smul])) := by
  simp only [groupHomologyConj_eq_map]
  refine (groupHomology.map_comp _ _ _ _ n).symm.trans ?_
  symm
  refine TauCeti.groupHomology.map_comp_eqToHom_subgroup (by rw [map_mul, mul_smul])
    (fun x ↦ by simp [mul_assoc]) ?_ n
  simp only [groupHomologyConjCoeff_hom_toLinearMap, Rep.hom_comp_toLinearMap,
    Rep.resMap_hom_toLinearMap, map_mul, Module.End.mul_eq_comp]

/-- **Inner conjugation is trivial on group homology.** For `g ∈ H`, conjugation by `g` is the
identity of `Hₙ(H, A)` after identifying `gHg⁻¹` with `H`. -/
@[reassoc]
theorem groupHomologyConj_of_mem {g : G} (hg : g ∈ H) (n : ℕ) :
    groupHomologyConj H A g n ≫
      eqToHom (congrArg (fun U : Subgroup G ↦ groupHomology (res U.subtype A) n)
        (conj_smul_eq_self_of_mem hg)) = 𝟙 _ := by
  let a : H := ⟨g, hg⟩
  let φ := (MulAut.conj a).toMonoidHom
  have hφ : ∀ x, φ x = a⁻¹⁻¹ * x * a⁻¹ := fun x ↦ by simp [φ]
  rw [groupHomologyConj_eq_map, TauCeti.groupHomology.map_comp_eqToHom_subgroup
    (conj_smul_eq_self_of_mem hg) (g := φ)
    (ψ := TauCeti.groupHomology.innerConjCoeff a⁻¹ φ hφ (res H.subtype A))
    (fun x ↦ by simp [φ, a]) (by rw [groupHomologyConjCoeff_hom_toLinearMap]; simp [a]) n]
  exact TauCeti.groupHomology.map_eq_id_of_inner a⁻¹ φ hφ _ _
    (TauCeti.groupHomology.innerConjCoeff_hom_apply a⁻¹ φ hφ _) n

/-- Conjugation by `g` on homology is conjugation-corestriction from `H` to `gHg⁻¹` for the
inclusion of `H` and the conjugating element `g⁻¹`. -/
theorem groupHomologyConj_eq_conjCores (g : G) (n : ℕ) :
    groupHomologyConj H A g n =
      TauCeti.groupHomology.conjCores A (MulAut.conj g • H) H.subtype g⁻¹
        (fun x ↦ by simpa using smul_mem_pointwise_smul _ (MulAut.conj g) H x.property) n := by
  rw [groupHomologyConj_eq_map, TauCeti.groupHomology.conjCores_def]
  refine groupHomology.map_congr (MonoidHom.ext fun x ↦ Subtype.ext (by simp)) ?_ n
  rw [groupHomologyConjCoeff_hom_toLinearMap, TauCeti.groupHomology.conjCoresCoeff_hom_toLinearMap,
    inv_inv]

end Subgroup
