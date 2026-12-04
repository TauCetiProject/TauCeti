/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# The action of `G ⧸ N` on `H¹(N, A)`

Let `N` be a normal subgroup of a group `G` and `A` a representation of `G`. Every `g ∈ G` acts on
the cohomology `Hⁿ(N, A)` of `A` restricted to `N` through the conjugation `n ↦ g⁻¹ n g` of `N`
and the action of `g` on coefficients; this makes each `Hⁿ(N, A)` a representation of `G`. On
one-cocycles, `g` acts by `f ↦ (n ↦ g • f(g⁻¹ n g))`. In degree one `N` acts trivially, since for
`m ∈ N` the translate of a cocycle `f` differs from `f` by the coboundary of `f(m)`. So `H¹(N, A)`
is a representation of `G ⧸ N`. The restriction of a class from `G` to `N` is invariant, by the
same computation.

This is the coefficient module of the `E₂^{1,1}` term `H¹(G ⧸ N, H¹(N, A))` and the module whose
invariants form the middle term `H¹(N, A)^{G ⧸ N}` of the five-term exact sequence of the
extension `1 → N → G → G ⧸ N → 1`.

## Main definitions

* `TauCeti.groupCohomology.conjNormalCohomology N A g n`: the action of `g ∈ G` on `Hⁿ(N, A)`,
  as the map on cohomology induced by `n ↦ g⁻¹ n g` and the action of `g` on coefficients.
* `TauCeti.groupCohomology.conjNormalRepresentation N A n`: the representation of `G` on
  `Hⁿ(N, A)`.
* `TauCeti.groupCohomology.quotientH1Representation N A` and
  `TauCeti.groupCohomology.quotientH1Rep N A`: the representation of `G ⧸ N` on `H¹(N, A)`.

## Main results

* `TauCeti.groupCohomology.conjNormalCohomology_H1π_apply`: on the class of a one-cocycle `f`,
  `g` acts by `n ↦ g • f(g⁻¹ n g)`.
* `TauCeti.groupCohomology.conjNormalRepresentation_H1_apply_of_mem`: elements of `N` act
  trivially on `H¹(N, A)`.
* `TauCeti.groupCohomology.quotientH1Representation_mk_apply_res`: restrictions of classes from
  `G` are invariant under `G ⧸ N`.
-/

public noncomputable section

universe u

open CategoryTheory Rep

namespace TauCeti.groupCohomology

open _root_.groupCohomology

variable {k G : Type u} [CommRing k] [Group G] (N : Subgroup G) [N.Normal] (A : Rep k G)

/-- The coefficient morphism of conjugation by `g ∈ G` on the cohomology of the normal subgroup
`N`: the action of `g`, from the pullback of `A|_N` along `n ↦ g⁻¹ n g` to `A|_N`. -/
def conjNormalCoeff (g : G) :
    res (MulAut.conjNormal g⁻¹).toMonoidHom (res N.subtype A) ⟶ res N.subtype A :=
  Rep.ofHom ⟨A.ρ g, fun n ↦ by
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype,
      MulAut.conjNormal_apply, inv_inv, ← Module.End.mul_eq_comp, ← map_mul]
    congr 1
    group⟩

@[simp]
theorem conjNormalCoeff_hom_apply (g : G) (a : A) : (conjNormalCoeff N A g).hom a = A.ρ g a :=
  (rfl)

/-- The action of `g ∈ G` on `Hⁿ(N, A)` for a normal subgroup `N`: the map induced by the
conjugation `n ↦ g⁻¹ n g` of `N` and the action of `g` on coefficients. -/
def conjNormalCohomology (g : G) (n : ℕ) :
    _root_.groupCohomology (res N.subtype A) n ⟶ _root_.groupCohomology (res N.subtype A) n :=
  map (MulAut.conjNormal g⁻¹).toMonoidHom (conjNormalCoeff N A g) n

theorem conjNormalCohomology_def (g : G) (n : ℕ) :
    conjNormalCohomology N A g n =
      map (MulAut.conjNormal g⁻¹).toMonoidHom (conjNormalCoeff N A g) n :=
  (rfl)

variable {N A} in
/-- On the class of a one-cocycle `f`, `g ∈ G` acts by `n ↦ g • f(g⁻¹ n g)`. -/
@[simp]
theorem conjNormalCohomology_H1π_apply (g : G) (f : cocycles₁ (res N.subtype A)) :
    conjNormalCohomology N A g 1 (H1π _ f) =
      H1π _ (mapCocycles₁ (MulAut.conjNormal g⁻¹).toMonoidHom (conjNormalCoeff N A g) f) :=
  H1π_comp_map_apply _ _ f

/-- The representation of `G` on `Hⁿ(N, A)` by conjugation, for a normal subgroup `N`. -/
def conjNormalRepresentation (n : ℕ) :
    Representation k G (_root_.groupCohomology (res N.subtype A) n) where
  toFun g := (conjNormalCohomology N A g n).hom
  map_one' := by
    rw [conjNormalCohomology_def, Module.End.one_eq_id, ← ModuleCat.hom_id, ← map_id]
    refine congrArg ModuleCat.Hom.hom (map_congr (MonoidHom.ext fun m ↦ ?_) ?_ n)
    · ext
      simp
    · ext a
      simp only [Representation.IntertwiningMap.coe_toLinearMap]
      refine (conjNormalCoeff_hom_apply N A 1 a).trans ?_
      rw [map_one, one_apply_eq_self]
      exact (Rep.id_apply (A := res N.subtype A) a).symm
  map_mul' g h := by
    rw [Module.End.mul_eq_comp, ← ModuleCat.hom_comp, conjNormalCohomology_def,
      conjNormalCohomology_def, conjNormalCohomology_def, ← map_comp]
    refine congrArg ModuleCat.Hom.hom (map_congr (MonoidHom.ext fun m ↦ ?_) ?_ n)
    · ext
      simp [mul_assoc]
    · ext a
      simp only [Rep.hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap, LinearMap.comp_apply,
        Representation.IntertwiningMap.coe_toLinearMap]
      rw [conjNormalCoeff_hom_apply, conjNormalCoeff_hom_apply, conjNormalCoeff_hom_apply,
        map_mul, mul_apply_eq_comp]

@[simp]
theorem conjNormalRepresentation_apply (n : ℕ) (g : G) :
    conjNormalRepresentation N A n g = (conjNormalCohomology N A g n).hom :=
  (rfl)

/-- Elements of `N` act trivially on `H¹(N, A)`. -/
theorem conjNormalCohomology_H1_of_mem {g : G} (hg : g ∈ N) :
    conjNormalCohomology N A g 1 = 𝟙 _ := by
  ext1
  refine LinearMap.ext fun c ↦ ?_
  induction c using H1_induction_on with | h f => ?_
  rw [ModuleCat.id_apply, conjNormalCohomology_H1π_apply, H1π_eq_iff]
  refine ⟨f ⟨g, hg⟩, funext fun n ↦ ?_⟩
  rw [d₀₁_hom_apply, Pi.sub_apply, mapCocycles₁_apply, conjNormalCoeff_hom_apply]
  have hconj : MulAut.conjNormal g⁻¹ n = (⟨g, hg⟩ : N)⁻¹ * n * ⟨g, hg⟩ := by
    ext; simp
  rw [MulEquiv.coe_toMonoidHom, hconj]
  exact (sub_eq_iff_eq_add.2 (cocycles₁_map_inv_mul_mul f ⟨g, hg⟩ n)).symm

/-- Elements of `N` act trivially on `H¹(N, A)`. -/
theorem conjNormalRepresentation_H1_apply_of_mem {g : G} (hg : g ∈ N) :
    conjNormalRepresentation N A 1 g = 1 := by
  rw [conjNormalRepresentation_apply, conjNormalCohomology_H1_of_mem N A hg, ModuleCat.hom_id,
    Module.End.one_eq_id]

/-- The representation of `G ⧸ N` on `H¹(N, A)` by conjugation. -/
def quotientH1Representation : Representation k (G ⧸ N) (H1 (res N.subtype A)) :=
  QuotientGroup.lift N (conjNormalRepresentation N A 1) fun _ hg ↦
    conjNormalRepresentation_H1_apply_of_mem N A hg

@[simp]
theorem quotientH1Representation_mk (g : G) :
    quotientH1Representation N A (g : G ⧸ N) = conjNormalRepresentation N A 1 g :=
  (rfl)

/-- `H¹(N, A)` as a representation of `G ⧸ N`. -/
abbrev quotientH1Rep : Rep k (G ⧸ N) :=
  Rep.of (quotientH1Representation N A)

/-- The restriction to `N` of a class in `H¹(G, A)` is invariant under `G ⧸ N`. -/
theorem quotientH1Representation_mk_apply_res (g : G) (x : H1 A) :
    quotientH1Representation N A (g : G ⧸ N) (map N.subtype (𝟙 _) 1 x) =
      map N.subtype (𝟙 _) 1 x := by
  induction x using H1_induction_on with | h F => ?_
  rw [quotientH1Representation_mk, conjNormalRepresentation_apply, H1π_comp_map_apply,
    conjNormalCohomology_H1π_apply, H1π_eq_iff]
  refine ⟨F g, funext fun n ↦ ?_⟩
  -- `simp` does not match `mapCocycles₁_apply` or `conjNormalCoeff_hom_apply` against the
  -- coercions of the bundled cocycle and coefficient morphism here, so these are rewritten.
  rw [d₀₁_hom_apply, Pi.sub_apply, mapCocycles₁_apply, mapCocycles₁_apply, mapCocycles₁_apply,
    conjNormalCoeff_hom_apply]
  simp only [MonoidHom.comp_apply, Rep.hom_id, Representation.IntertwiningMap.id_apply,
    MulEquiv.coe_toMonoidHom, Subgroup.subtype_apply, MulAut.conjNormal_apply, inv_inv]
  exact (sub_eq_iff_eq_add.2 (cocycles₁_map_inv_mul_mul F g n)).symm

end TauCeti.groupCohomology
