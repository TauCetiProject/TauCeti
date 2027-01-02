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

For a normal subgroup `N`, conjugation preserves `N`, so every `g ∈ G` acts on `Hₙ(N, A)` itself:
`TauCeti.groupHomology.conjNormalMap N A g n` is the map induced by `n ↦ g n g⁻¹` on `N` and by
`A.ρ g` on coefficients, and `TauCeti.groupHomology.conjNormalRepresentation N A n` makes
`Hₙ(N, A)` a representation of `G` on which `N` acts trivially
(`TauCeti.groupHomology.conjNormalMap_eq_id_of_mem`), hence a representation of `G ⧸ N`
(`TauCeti.groupHomology.quotientConjNormalRepresentation`), naturally in `A`
(`TauCeti.groupHomology.quotientConjNormalFunctor`). Forgetting this action gives back the
functor `A ↦ Hₙ(N, A)` to modules
(`TauCeti.groupHomology.quotientConjNormalFunctorCompForget₂Iso`). The action of `g` is the
conjugation-corestriction map from `N` to itself for the element `g⁻¹`
(`TauCeti.groupHomology.conjNormalMap_eq_conjCores`). Corestriction to `Hₙ(G, A)` is invariant
under this action (`TauCeti.groupHomology.conjNormalMap_comp_map_subtype`), so it factors through
the coinvariants as `TauCeti.groupHomology.coresCoinvariants`. The action commutes with the
connecting maps of short exact sequences restricted to `N`
(`TauCeti.groupHomology.δ_comp_conjNormalMap`).

With trivial coefficients, two homomorphisms conjugate by an element of the target induce the same
map on homology (`TauCeti.groupHomology.map_trivial_eq_of_conj`). This is the case of trivial
coefficients of `TauCeti.groupHomology.map_eq_of_conj`.

## References

* K. S. Brown, *Cohomology of Groups*, Chapter III, §8.
-/

public section

open CategoryTheory Rep
open scoped Pointwise

universe u v w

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
  rw [conjCores_def, conjCores_def]
  refine (map_eq_of_conj a _ _ (fun b ↦ Subtype.ext (by simp [mul_assoc])) ?_ n).symm
  rw [conjCoresCoeff_hom_toLinearMap, conjCoresCoeff_hom_toLinearMap]
  -- Restricting coefficients along `A.subtype` evaluates at the ambient element of `a⁻¹`.
  -- The subgroup inverse coerces to `(a : G)⁻¹`, so this is the underlying linear-map equation.
  change M.ρ (g * a)⁻¹ = M.ρ (a : G)⁻¹ ∘ₗ M.ρ g⁻¹
  rw [mul_inv_rev, map_mul, Module.End.mul_eq_comp]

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

/-- Conjugation by `1` on group homology is the identity after identifying the target subgroup
with `H`. -/
@[reassoc]
theorem groupHomologyConj_one (n : ℕ) :
    groupHomologyConj H A 1 n ≫
      eqToHom (congrArg (fun U : Subgroup G ↦ groupHomology (res U.subtype A) n)
        (by rw [map_one, one_smul])) = 𝟙 _ :=
  groupHomologyConj_of_mem H A H.one_mem n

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

namespace TauCeti.groupHomology

open _root_.groupHomology

section Coefficients

variable {k : Type u} {G : Type v} [CommRing k] [Group G] (N : Subgroup G) [N.Normal]
  (A : Rep.{w} k G)

/-- The coefficient morphism of conjugation by `g ∈ G` on the homology of the normal subgroup
`N`: the action of `g`, from `A|_N` to the pullback of `A|_N` along `n ↦ g n g⁻¹`. -/
def conjNormalCoeff (g : G) :
    res N.subtype A ⟶ res (MulAut.conjNormal g).toMonoidHom (res N.subtype A) :=
  Rep.ofHom ⟨A.ρ g, fun n ↦ by
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype,
      MulAut.conjNormal_apply, ← Module.End.mul_eq_comp, ← map_mul]
    congr 1
    group⟩

/-- The underlying linear map of the coefficient morphism of conjugation by `g` is `A.ρ g`. -/
@[simp]
theorem conjNormalCoeff_hom_toLinearMap (g : G) :
    (conjNormalCoeff N A g).hom.toLinearMap = A.ρ g :=
  (rfl)

/-- The coefficient morphism of conjugation by `g` acts by `A.ρ g`. -/
@[simp]
theorem conjNormalCoeff_hom_apply (g : G) (a : A) :
    (conjNormalCoeff N A g).hom a = A.ρ g a :=
  (rfl)

variable {N} in
/-- The coefficient morphisms of conjugation by `g` are natural in the representation. -/
@[reassoc]
theorem conjNormalCoeff_naturality {X Y : Rep.{w} k G} (f : X ⟶ Y) (g : G) :
    conjNormalCoeff N X g ≫ (resFunctor _).map ((resFunctor N.subtype).map f) =
      (resFunctor N.subtype).map f ≫ conjNormalCoeff N Y g := by
  ext a
  exact hom_comm_apply f g a

end Coefficients

variable {k G : Type u} [CommRing k] [Group G] (N : Subgroup G) [N.Normal] (A : Rep k G)

/-- The action of `g ∈ G` on `Hₙ(N, A)` for a normal subgroup `N`: the map induced by the
conjugation `n ↦ g n g⁻¹` of `N` and the action of `g` on coefficients. -/
noncomputable def conjNormalMap (g : G) (n : ℕ) :
    groupHomology (res N.subtype A) n ⟶ groupHomology (res N.subtype A) n :=
  map (MulAut.conjNormal g).toMonoidHom (conjNormalCoeff N A g) n

/-- The action of `g` on `Hₙ(N, A)` is the map induced by conjugation and the coefficient
morphism `conjNormalCoeff`. -/
theorem conjNormalMap_def (g : G) (n : ℕ) :
    conjNormalMap N A g n = map (MulAut.conjNormal g).toMonoidHom (conjNormalCoeff N A g) n :=
  (rfl)

/-- With trivial coefficients, conjugation acts on homology by conjugating the group
and leaving the coefficients unchanged. -/
theorem conjNormalMap_trivial (V : Type u) [AddCommGroup V] [Module k V] (g : G) (n : ℕ) :
    conjNormalMap N (Rep.trivial k G V) g n =
      map (A := Rep.trivial k N V) (B := Rep.trivial k N V)
        (MulAut.conjNormal g).toMonoidHom (Rep.ofHom ⟨LinearMap.id, by intro h; rfl⟩) n := by
  -- Restriction preserves the trivial action, so the coefficient map is the identity.
  have hcoeff : conjNormalCoeff N (Rep.trivial k G V) g =
      Rep.ofHom ⟨LinearMap.id, by intro h; rfl⟩ := by
    ext
    rw [conjNormalCoeff_hom_toLinearMap]
    rfl
  rw [conjNormalMap_def, hcoeff]
  rfl

/-- The action of `g` on `Hₙ(N, A)` is conjugation-corestriction from `N` to itself for the
inclusion of `N` and the conjugating element `g⁻¹`. -/
theorem conjNormalMap_eq_conjCores (g : G) (n : ℕ) :
    conjNormalMap N A g n =
      conjCores A N N.subtype g⁻¹
        (fun b ↦ by simpa using ‹N.Normal›.conj_mem _ b.property g) n := by
  rw [conjNormalMap_def, conjCores_def]
  refine map_congr (MonoidHom.ext fun b ↦ Subtype.ext (by simp [MulAut.conjNormal_apply])) ?_ n
  rw [conjNormalCoeff_hom_toLinearMap, conjCoresCoeff_hom_toLinearMap, inv_inv]

/-- In degree zero, `g` sends the class of `a` in the `N`-coinvariants to the class of `g • a`. -/
@[simp]
theorem conjNormalMap_H0π_apply (g : G) (a : A) :
    conjNormalMap N A g 0 (H0π (res N.subtype A) a) = H0π (res N.subtype A) (A.ρ g a) := by
  rw [conjNormalMap_def, H0π_comp_map_apply, conjNormalCoeff_hom_apply]

/-- Conjugating by `h` and then by `g` is conjugating by `g * h`. -/
@[reassoc]
theorem conjNormalMap_mul (g h : G) (n : ℕ) :
    conjNormalMap N A (g * h) n = conjNormalMap N A h n ≫ conjNormalMap N A g n := by
  rw [conjNormalMap_def, conjNormalMap_def, conjNormalMap_def, ← map_comp]
  refine map_congr (MonoidHom.ext fun m ↦ Subtype.ext ?_) ?_ n
  · simp [MulAut.conjNormal_apply, mul_assoc]
  · simp only [conjNormalCoeff_hom_toLinearMap, Rep.hom_comp_toLinearMap,
      Rep.resMap_hom_toLinearMap, map_mul, Module.End.mul_eq_comp]

/-- **Conjugation by an element of `N` is trivial on `Hₙ(N, A)`.** -/
theorem conjNormalMap_eq_id_of_mem {g : G} (hg : g ∈ N) (n : ℕ) : conjNormalMap N A g n = 𝟙 _ := by
  let a : N := ⟨g, hg⟩
  let φ := (MulAut.conj a).toMonoidHom
  have hφ : ∀ x, φ x = a⁻¹⁻¹ * x * a⁻¹ := fun x ↦ by simp [φ]
  rw [conjNormalMap_def, map_congr (g := φ)
    (ψ := innerConjCoeff a⁻¹ φ hφ (res N.subtype A))
    (MonoidHom.ext fun x ↦ Subtype.ext (by simp [φ, a, MulAut.conjNormal_apply]))
    (by rw [conjNormalCoeff_hom_toLinearMap, innerConjCoeff_hom_toLinearMap]; simp [a]) n]
  exact map_eq_id_of_inner a⁻¹ φ hφ _ _ (innerConjCoeff_hom_apply a⁻¹ φ hφ _) n

/-- Conjugation by `1` is the identity of `Hₙ(N, A)`. -/
@[simp]
theorem conjNormalMap_one (n : ℕ) : conjNormalMap N A 1 n = 𝟙 _ :=
  conjNormalMap_eq_id_of_mem N A N.one_mem n

/-- The action of `g` on `Hₙ(N, A)` depends only on the coset `gN`. -/
theorem conjNormalMap_eq_of_mk_eq {g g' : G} (h : (g : G ⧸ N) = g') (n : ℕ) :
    conjNormalMap N A g n = conjNormalMap N A g' n := by
  rw [← mul_inv_cancel_left g g', conjNormalMap_mul,
    conjNormalMap_eq_id_of_mem N A (QuotientGroup.eq.mp h), Category.id_comp]

/-- **Conjugation does not change the image of corestriction**: the action of `g` on `Hₙ(N, A)`
followed by the map to `Hₙ(G, A)` induced by the inclusion is that map, because conjugation by
`g` is inner on `G`. -/
@[reassoc (attr := simp)]
theorem conjNormalMap_comp_map_subtype (g : G) (n : ℕ) :
    conjNormalMap N A g n ≫ map N.subtype (𝟙 (res N.subtype A)) n =
      map N.subtype (𝟙 (res N.subtype A)) n := by
  rw [conjNormalMap_def, ← map_comp]
  refine (map_eq_of_conj g⁻¹ _ _ (fun x ↦ by simp [MulAut.conjNormal_apply]) ?_ n).symm
  simp only [Rep.hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap, Rep.hom_id,
    conjNormalCoeff_hom_toLinearMap, inv_inv, Representation.IntertwiningMap.toLinearMap_id,
    LinearMap.id_comp, LinearMap.comp_id]

variable {A} in
/-- The action of `g` on `Hₙ(N, A)` is natural in the representation `A`. -/
@[reassoc]
theorem conjNormalMap_naturality {B : Rep k G} (f : A ⟶ B) (g : G) (n : ℕ) :
    conjNormalMap N A g n ≫ map (MonoidHom.id N) ((resFunctor N.subtype).map f) n =
      map (MonoidHom.id N) ((resFunctor N.subtype).map f) n ≫ conjNormalMap N B g n := by
  rw [conjNormalMap_def, conjNormalMap_def, ← map_comp, ← map_comp]
  refine map_congr rfl ?_ n
  have h := congrArg (·.hom.toLinearMap) (conjNormalCoeff_naturality (N := N) f g)
  simpa only [Rep.hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap] using h

/-- The coefficient morphisms of conjugation by `g`, as a morphism from the restriction of a short
complex to `N` to its pullback along `n ↦ g n g⁻¹`. -/
private def conjNormalCoeffShortComplex (X : ShortComplex (Rep k G)) (g : G) :
    X.map (resFunctor N.subtype) ⟶
      (X.map (resFunctor N.subtype)).map (resFunctor (MulAut.conjNormal g).toMonoidHom) where
  τ₁ := conjNormalCoeff N X.X₁ g
  τ₂ := conjNormalCoeff N X.X₂ g
  τ₃ := conjNormalCoeff N X.X₃ g
  comm₁₂ := conjNormalCoeff_naturality X.f g
  comm₂₃ := conjNormalCoeff_naturality X.g g

/-- **Conjugation commutes with the connecting maps.** For a short exact sequence `X` of
`G`-representations, the action of `g` on the homology of the normal subgroup `N` intertwines the
connecting maps of the restriction of `X` to `N`. -/
@[reassoc]
theorem δ_comp_conjNormalMap {X : ShortComplex (Rep k G)} (hX : X.ShortExact) (g : G)
    (i j : ℕ) (hij : j + 1 = i) :
    δ ((shortExact_res N.subtype).2 hX) i j hij ≫ conjNormalMap N X.X₁ g j =
      conjNormalMap N X.X₃ g i ≫ δ ((shortExact_res N.subtype).2 hX) i j hij :=
  δ_naturality _ _ _ (conjNormalCoeffShortComplex N X g) i j hij

/-- The representation of `G` on `Hₙ(N, A)` by conjugation, for a normal subgroup `N`. Elements
of `N` act trivially (`conjNormalMap_eq_id_of_mem`). -/
noncomputable def conjNormalRepresentation (n : ℕ) :
    Representation k G (groupHomology (res N.subtype A) n) where
  toFun g := (conjNormalMap N A g n).hom
  map_one' := by rw [conjNormalMap_one, ModuleCat.hom_id, Module.End.one_eq_id]
  map_mul' g h := by rw [conjNormalMap_mul, ModuleCat.hom_comp, Module.End.mul_eq_comp]

/-- The representation of `G` on `Hₙ(N, A)` acts by `conjNormalMap`. -/
@[simp]
theorem conjNormalRepresentation_apply (n : ℕ) (g : G) :
    conjNormalRepresentation N A n g = (conjNormalMap N A g n).hom :=
  (rfl)

/-- Elements of `N` act trivially on `Hₙ(N, A)`, so the conjugation representation of `G` is
trivial on `N`. -/
instance isTrivial_conjNormalRepresentation_comp_subtype (n : ℕ) :
    Representation.IsTrivial ((conjNormalRepresentation N A n).comp N.subtype) where
  out x := by
    rw [MonoidHom.comp_apply, conjNormalRepresentation_apply, Subgroup.coe_subtype,
      conjNormalMap_eq_id_of_mem N A x.property, ModuleCat.hom_id]

/-- The representation of `G ⧸ N` on `Hₙ(N, A)` by conjugation: the conjugation representation
of `G` factored through `G ⧸ N` (`Representation.ofQuotient`). -/
noncomputable def quotientConjNormalRepresentation (n : ℕ) :
    Representation k (G ⧸ N) (groupHomology (res N.subtype A) n) :=
  (conjNormalRepresentation N A n).ofQuotient N

/-- The coset of `g` acts on `Hₙ(N, A)` as `g`. -/
@[simp]
theorem quotientConjNormalRepresentation_mk (n : ℕ) (g : G) :
    quotientConjNormalRepresentation N A n (g : G ⧸ N) = conjNormalRepresentation N A n g :=
  (rfl)

variable (k) in
-- The body is exposed so that statements about the representations `Hₙ(N, A)` can refer to their
-- elements as elements of `groupHomology (res N.subtype A) n`.
/-- The homology `Hₙ(N, A)` of a normal subgroup `N` of `G`, with the conjugation action of
`G ⧸ N`, as a functor of the representation `A` of `G`. -/
@[expose, simps obj]
noncomputable def quotientConjNormalFunctor (n : ℕ) : Rep k G ⥤ Rep k (G ⧸ N) where
  obj A := Rep.of (quotientConjNormalRepresentation N A n)
  map {A B} f := Rep.ofHom
    ⟨(map (MonoidHom.id N) ((resFunctor N.subtype).map f) n).hom, fun q ↦ by
      induction q using QuotientGroup.induction_on with | H g => ?_
      rw [quotientConjNormalRepresentation_mk, quotientConjNormalRepresentation_mk,
        conjNormalRepresentation_apply, conjNormalRepresentation_apply, ← ModuleCat.hom_comp,
        ← ModuleCat.hom_comp, conjNormalMap_naturality]⟩
  map_id A := by
    have h : map (MonoidHom.id N) ((resFunctor N.subtype).map (𝟙 A)) n = 𝟙 _ := by
      rw [CategoryTheory.Functor.map_id, groupHomology.map_id]
    ext x
    simpa using congr($h x)
  map_comp f g := by
    ext x
    simp [groupHomology.map_id_comp]

/-- On elements, `quotientConjNormalFunctor` sends a morphism `f` to the map that `f` induces on
`Hₙ(N, -)`. -/
-- The argument is typed by the domain of the map, so that `rw` and `simp` apply to elements of it.
@[simp]
theorem quotientConjNormalFunctor_map_hom_apply {A B : Rep k G} (f : A ⟶ B) (n : ℕ)
    (x : (quotientConjNormalFunctor k N n).obj A) :
    ((quotientConjNormalFunctor k N n).map f).hom x =
      (map (MonoidHom.id N) ((resFunctor N.subtype).map f) n).hom x :=
  rfl

/-- On morphisms, `quotientConjNormalFunctor` is the map induced on `Hₙ(N, -)`. -/
@[simp]
theorem quotientConjNormalFunctor_map_hom_toLinearMap {A B : Rep k G} (f : A ⟶ B) (n : ℕ) :
    ((quotientConjNormalFunctor k N n).map f).hom.toLinearMap =
      (map (MonoidHom.id N) ((resFunctor N.subtype).map f) n).hom :=
  LinearMap.ext (quotientConjNormalFunctor_map_hom_apply N f n)

/-- The map of modules underlying `(quotientConjNormalFunctor k N n).map f` is the map induced by
`f` on `Hₙ(N, -)`. -/
theorem forget₂_map_quotientConjNormalFunctor_map {A B : Rep k G} (f : A ⟶ B) (n : ℕ) :
    (forget₂ (Rep k (G ⧸ N)) (ModuleCat k)).map ((quotientConjNormalFunctor k N n).map f) =
      map (MonoidHom.id N) ((resFunctor N.subtype).map f) n :=
  ModuleCat.hom_ext (quotientConjNormalFunctor_map_hom_toLinearMap N f n)

variable (k) in
/-- Forgetting the conjugation action of `G ⧸ N` on `Hₙ(N, A)` gives the homology of the restriction
of `A` to `N`, naturally in `A`. -/
noncomputable def quotientConjNormalFunctorCompForget₂Iso (n : ℕ) :
    quotientConjNormalFunctor k N n ⋙ forget₂ (Rep k (G ⧸ N)) (ModuleCat k) ≅
      resFunctor N.subtype ⋙ functor k N n :=
  -- The module underlying `(quotientConjNormalFunctor k N n).obj A` is `Hₙ(N, A)` by definition, so
  -- the components are identities and naturality compares the maps of modules induced by `f`.
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦
    (Category.comp_id _).trans
      ((forget₂_map_quotientConjNormalFunctor_map N f n).trans (Category.id_comp _).symm)

/-- The identification of the module underlying `Hₙ(N, A)` is the identity. -/
@[simp]
theorem quotientConjNormalFunctorCompForget₂Iso_hom_app (n : ℕ) :
    (quotientConjNormalFunctorCompForget₂Iso k N n).hom.app A = 𝟙 _ :=
  (rfl)

/-- The inverse of the identification of the module underlying `Hₙ(N, A)` is the identity. -/
@[simp]
theorem quotientConjNormalFunctorCompForget₂Iso_inv_app (n : ℕ) :
    (quotientConjNormalFunctorCompForget₂Iso k N n).inv.app A = 𝟙 _ :=
  (rfl)

/-- Corestriction `Hₙ(N, A) ⟶ Hₙ(G, A)`, the map induced by the inclusion, on the coinvariants of
the conjugation action of `G` on `Hₙ(N, A)`, through which it factors
(`conjNormalMap_comp_map_subtype`). -/
noncomputable def coresCoinvariants (n : ℕ) :
    Representation.Coinvariants (conjNormalRepresentation N A n) →ₗ[k] groupHomology A n :=
  Representation.Coinvariants.lift _ (map N.subtype (𝟙 (res N.subtype A)) n).hom fun g ↦ by
    rw [conjNormalRepresentation_apply, ← ModuleCat.hom_comp, conjNormalMap_comp_map_subtype]

/-- `coresCoinvariants` sends the class of `z` to the corestriction of `z`. -/
@[simp]
theorem _root_.groupHomology.coresCoinvariants_mk (n : ℕ) (z : groupHomology (res N.subtype A) n) :
    coresCoinvariants N A n (Representation.Coinvariants.mk _ z) =
      map N.subtype (𝟙 (res N.subtype A)) n z :=
  Representation.Coinvariants.lift_mk _ _ _ z

/-- `coresCoinvariants` has the same range as corestriction. -/
theorem range_coresCoinvariants (n : ℕ) :
    LinearMap.range (coresCoinvariants N A n) =
      LinearMap.range (map N.subtype (𝟙 (res N.subtype A)) n).hom :=
  Submodule.range_liftQ _ _ _

section Trivial

/-- **Conjugate homomorphisms induce the same map on homology with trivial coefficients.** If
`ψ x = g⁻¹ * φ x * g` for all `x`, then `φ` and `ψ` induce the same map `Hₙ(H, V) ⟶ Hₙ(G, V)`. -/
theorem map_trivial_eq_of_conj {k G H : Type u} [CommRing k] [Group G] [Group H] (V : Type u)
    [AddCommGroup V] [Module k V] {φ ψ : H →* G} (g : G) (h : ∀ x, ψ x = g⁻¹ * φ x * g) (n : ℕ) :
    map φ (isIntertwiningMap_trivial (R := k) V φ).toRes n =
      map ψ (isIntertwiningMap_trivial (R := k) V ψ).toRes n :=
  map_eq_of_conj g _ _ h (by
    ext
    simp) n

end Trivial

end TauCeti.groupHomology
