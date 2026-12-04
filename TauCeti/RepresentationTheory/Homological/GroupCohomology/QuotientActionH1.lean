/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle

/-!
# The action of `G ⧸ N` on `H¹(N, A)`

Let `N` be a normal subgroup of a group `G` and `A` a representation of `G`. Every `g ∈ G` acts on
the first cohomology of `A` restricted to `N` through the conjugation `n ↦ g⁻¹ n g` of `N` and the
action of `g` on coefficients: on cocycles, `f ↦ (n ↦ g • f(g⁻¹ n g))`. This is an action of `G` on
`H¹(N, A)`, and `N` acts trivially, since for `m ∈ N` the translate of a cocycle `f` differs from
`f` by the coboundary of `f(m)`. So `H¹(N, A)` is a representation of `G ⧸ N`. The restriction of a
class from `G` to `N` is invariant, by the same computation.

This is the coefficient module of the `E₂^{1,1}` term `H¹(G ⧸ N, H¹(N, A))` and the module whose
invariants form the middle term `H¹(N, A)^{G ⧸ N}` of the five-term exact sequence of the
extension `1 → N → G → G ⧸ N → 1`.

## Main definitions

* `TauCeti.groupCohomology.conjH1 N A g`: the action of `g ∈ G` on `H¹(N, A)`, as the map on
  cohomology induced by `n ↦ g⁻¹ n g` and the action of `g` on coefficients.
* `TauCeti.groupCohomology.conjH1Representation N A`: the representation of `G` on `H¹(N, A)`.
* `TauCeti.groupCohomology.quotientH1Representation N A` and
  `TauCeti.groupCohomology.quotientH1Rep N A`: the representation of `G ⧸ N` on `H¹(N, A)`.

## Main results

* `TauCeti.groupCohomology.conjH1_H1π_apply`: on the class of a cocycle `f`, `g` acts by
  `n ↦ g • f(g⁻¹ n g)`.
* `TauCeti.groupCohomology.conjH1Representation_apply_of_mem`: elements of `N` act trivially.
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
def conjH1Coeff (g : G) :
    res (MulAut.conjNormal g⁻¹).toMonoidHom (res N.subtype A) ⟶ res N.subtype A :=
  Rep.ofHom ⟨A.ρ g, fun n ↦ by
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype,
      MulAut.conjNormal_apply, inv_inv, ← Module.End.mul_eq_comp, ← map_mul]
    congr 1
    group⟩

@[simp]
theorem conjH1Coeff_hom_apply (g : G) (a : A) : (conjH1Coeff N A g).hom a = A.ρ g a :=
  (rfl)

/-- The action of `g ∈ G` on `H¹(N, A)` for a normal subgroup `N`: the map induced by the
conjugation `n ↦ g⁻¹ n g` of `N` and the action of `g` on coefficients. -/
def conjH1 (g : G) : H1 (res N.subtype A) ⟶ H1 (res N.subtype A) :=
  map (MulAut.conjNormal g⁻¹).toMonoidHom (conjH1Coeff N A g) 1

variable {N A} in
/-- On the class of a cocycle `f`, `g ∈ G` acts by `n ↦ g • f(g⁻¹ n g)`. -/
@[simp]
theorem conjH1_H1π_apply (g : G) (f : cocycles₁ (res N.subtype A)) :
    conjH1 N A g (H1π _ f) = H1π _ (mapCocycles₁ (MulAut.conjNormal g⁻¹).toMonoidHom
      (conjH1Coeff N A g) f) :=
  H1π_comp_map_apply _ _ f

variable {N A} in
theorem mapCocycles₁_conjH1Coeff_apply (g : G) (f : cocycles₁ (res N.subtype A)) (n : N) :
    mapCocycles₁ (MulAut.conjNormal g⁻¹).toMonoidHom (conjH1Coeff N A g) f n =
      A.ρ g (f (MulAut.conjNormal g⁻¹ n)) :=
  (rfl)

/-- Elements of `N` act trivially on `H¹(N, A)`. -/
theorem conjH1_of_mem {g : G} (hg : g ∈ N) : conjH1 N A g = 𝟙 _ := by
  ext1
  refine LinearMap.ext fun c ↦ ?_
  induction c using H1_induction_on with | h f => ?_
  rw [ModuleCat.id_apply, conjH1_H1π_apply, H1π_eq_iff]
  refine ⟨f ⟨g, hg⟩, funext fun n ↦ ?_⟩
  rw [d₀₁_hom_apply, Pi.sub_apply, mapCocycles₁_conjH1Coeff_apply]
  let : SMul N A := ⟨fun x a ↦ A.ρ x a⟩
  have key := smul_apply_inv_mul_mul_of_isCocycle₁ (cocycles₁_map_mul f) ⟨g, hg⟩ n
  have hconj : MulAut.conjNormal g⁻¹ n = (⟨g, hg⟩ : N)⁻¹ * n * ⟨g, hg⟩ := by
    ext; simp
  rw [hconj]
  exact (sub_eq_iff_eq_add.2 key).symm

/-- The representation of `G` on `H¹(N, A)` by conjugation, for a normal subgroup `N`. -/
def conjH1Representation : Representation k G (H1 (res N.subtype A)) where
  toFun g := (conjH1 N A g).hom
  map_one' := by
    rw [conjH1_of_mem N A N.one_mem, ModuleCat.hom_id, Module.End.one_eq_id]
  map_mul' g h := by
    refine LinearMap.ext fun c ↦ ?_
    induction c using H1_induction_on with | h f => ?_
    rw [mul_apply_eq_comp, conjH1_H1π_apply, conjH1_H1π_apply, conjH1_H1π_apply]
    refine congrArg _ (cocycles₁_ext fun n ↦ ?_)
    rw [mapCocycles₁_conjH1Coeff_apply, mapCocycles₁_conjH1Coeff_apply,
      mapCocycles₁_conjH1Coeff_apply]
    have hn : MulAut.conjNormal (g * h)⁻¹ n = MulAut.conjNormal h⁻¹ (MulAut.conjNormal g⁻¹ n) := by
      ext
      simp [mul_assoc]
    rw [hn, map_mul, mul_apply_eq_comp]

@[simp]
theorem conjH1Representation_apply (g : G) :
    conjH1Representation N A g = (conjH1 N A g).hom :=
  (rfl)

/-- Elements of `N` act trivially on `H¹(N, A)`. -/
theorem conjH1Representation_apply_of_mem {g : G} (hg : g ∈ N) :
    conjH1Representation N A g = 1 := by
  rw [conjH1Representation_apply, conjH1_of_mem N A hg, ModuleCat.hom_id, Module.End.one_eq_id]

/-- The representation of `G ⧸ N` on `H¹(N, A)` by conjugation. -/
def quotientH1Representation : Representation k (G ⧸ N) (H1 (res N.subtype A)) :=
  QuotientGroup.lift N (conjH1Representation N A) fun _ hg ↦
    conjH1Representation_apply_of_mem N A hg

@[simp]
theorem quotientH1Representation_mk (g : G) :
    quotientH1Representation N A (g : G ⧸ N) = conjH1Representation N A g :=
  (rfl)

/-- `H¹(N, A)` as a representation of `G ⧸ N`. -/
abbrev quotientH1Rep : Rep k (G ⧸ N) :=
  Rep.of (quotientH1Representation N A)

/-- The restriction to `N` of a class in `H¹(G, A)` is invariant under `G ⧸ N`. -/
theorem quotientH1Representation_mk_apply_res (g : G) (x : H1 A) :
    quotientH1Representation N A (g : G ⧸ N) (map N.subtype (𝟙 _) 1 x) =
      map N.subtype (𝟙 _) 1 x := by
  induction x using H1_induction_on with | h F => ?_
  rw [quotientH1Representation_mk, conjH1Representation_apply, H1π_comp_map_apply,
    conjH1_H1π_apply, H1π_eq_iff]
  refine ⟨F g, funext fun n ↦ ?_⟩
  rw [d₀₁_hom_apply, Pi.sub_apply, mapCocycles₁_conjH1Coeff_apply]
  -- The restriction `mapCocycles₁ N.subtype (𝟙 _) F` evaluates to `F` by definition; Mathlib
  -- states no evaluation lemma for `mapCocycles₁`, so unfold it with `change`.
  change A.ρ n (F g) - F g = A.ρ g (F (MulAut.conjNormal g⁻¹ n)) - F n
  let : SMul G A := ⟨fun x a ↦ A.ρ x a⟩
  have key := smul_apply_inv_mul_mul_of_isCocycle₁ (cocycles₁_map_mul F) g n
  rw [MulAut.conjNormal_apply, inv_inv]
  exact (sub_eq_iff_eq_add.2 key).symm

end TauCeti.groupCohomology
