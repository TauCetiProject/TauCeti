/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Augmentation.Basic
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Conjugation
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Shapiro
public import TauCeti.RepresentationTheory.Induction.Permutation
public import TauCeti.RepresentationTheory.Rep.ChangeOfGroup
import TauCeti.RepresentationTheory.Homological.GroupHomology.Functoriality

/-!
# Homology with coefficients in a transitive permutation representation

Let a group `G` act transitively on a set `X`, and let `x` be a point of `X`. The permutation
representation `k[X]` is induced from the trivial representation of the stabilizer `Stab x`, so
Shapiro's lemma identifies `Hₙ(G, k[X])` with `Hₙ(Stab x, k)`, and more generally
`Hₙ(G, k[X] ⊗ M)` with `Hₙ(Stab x, M)` for every representation `M` of `G`, since
`k[X] ⊗ M ≅ Ind_{Stab x}^G Res_{Stab x} M`. This file makes these identifications explicit: their
inverses are the maps induced by the inclusion of the stabilizer together with
`r ↦ r • [x]`, respectively `m ↦ [x] ⊗ m`. In this form they are natural: a morphism
`k[X] ⟶ k[Y]` of permutation representations sending `[x]` to `[y]`, where `Stab x ≤ Stab y`,
becomes the map induced by the inclusion `Stab x ≤ Stab y`.

This is the computation of the first page of the spectral sequence of a group acting on a complex
of permutation representations, such as a general linear group acting on a complex of unimodular
frames (`HomologicalComplex.groupHyperhomologySpectralSequence`, whose first page is
`E¹_(p,q) = H_q(G, C_p)`): when `C_p` is the permutation representation of a transitive `G`-set,
`E¹_(p,q)` is the homology of the stabilizer of a point. A differential between such terms is
induced by a stabilizer inclusion when its coefficient map sends the chosen basis vector to the
chosen basis vector and the corresponding stabilizers are nested, as above. When it sends `[x]` to
`[g • y]` instead, the map between the homologies of the stabilizers is induced by `s ↦ g⁻¹ s g`.
Integer combinations of such maps, such as the alternating sum of the faces of a complex of ordered
configurations, are handled termwise.

The maps `r ↦ r • [x]` and `m ↦ [x] ⊗ m` are `TauCeti.stabilizerSingleHom` and
`TauCeti.stabilizerSingleTensorHom`, defined with the permutation representations.

## Main definitions

* `TauCeti.groupHomology.ofMulActionStabilizerIso`: for a transitive action,
  `Hₙ(G, k[X]) ≅ Hₙ(Stab x, k)`, and `TauCeti.groupHomology.ofMulActionStabilizerEquivIso`:
  the same with `Stab x` replaced by a group identified with it.
* `TauCeti.groupHomology.ofMulActionTensorStabilizerIso`: for a transitive action,
  `Hₙ(G, k[X] ⊗ M) ≅ Hₙ(Stab x, M)`.

* `TauCeti.groupHomology.fixedPointMap`: the map `Hₙ(H, k) ⟶ Hₙ(G, k[X])` of a point `x` fixed by
  the image of a homomorphism `f : H →* G`.

## Main results

* `TauCeti.groupHomology.isIso_map_stabilizerSingleHom`,
  `TauCeti.groupHomology.isIso_map_stabilizerSingleTensorHom`: for a transitive action, the maps
  induced by the inclusion of the stabilizer and by `stabilizerSingleHom`, respectively
  `stabilizerSingleTensorHom`, are isomorphisms.
* `TauCeti.groupHomology.map_stabilizerSingleHom_comp_map`,
  `TauCeti.groupHomology.map_stabilizerSingleTensorHom_comp_map_whiskerRight`: naturality with
  respect to morphisms of permutation representations, through inclusions of stabilizers.
* `TauCeti.groupHomology.epi_fixedPointMap_iff`: for a transitive action, the map of a fixed point
  is onto exactly when `f` is so on the homology of the stabilizer.
  `TauCeti.groupHomology.isIso_fixedPointMap_iff`: the same for isomorphisms.
  `TauCeti.groupHomology.isIso_fixedPointMap_of_isIso_map`: the isomorphism may be checked on any
  homomorphism into the stabilizer which agrees with `f`.
* `TauCeti.groupHomology.fixedPointMap_comp_map`: the naturality of the map of a fixed point with
  respect to morphisms sending `[x]` to `[g • y]`.
* `TauCeti.groupHomology.fixedPointMap_comp_map_res`: its naturality with respect to morphisms along
  a homomorphism of groups.
* `TauCeti.groupHomology.fixedPointMap_comp_map_permutationAugmentation`: followed by the
  augmentation `k[X] ⟶ k`, the map of a fixed point is the map induced by `f`.
* `TauCeti.groupHomology.map_stabilizerSingleTensorHom_comp_map_permutationAugmentationTensor`:
  followed by the projection `k[X] ⊗ M ⟶ M`, the map of Shapiro's lemma is the map induced by the
  inclusion of the stabilizer.
* `TauCeti.groupHomology.map_stabilizerSingleHom_comp_map_of_smul`: the same for a morphism
  sending `[x]` to `[g • y]`, through conjugation by `g⁻¹` from `Stab x` to `Stab y`, and
  `TauCeti.groupHomology.ofMulActionStabilizerEquivIso_inv_comp_map_comp_hom`: the resulting
  description of the map on the homology of groups identified with the stabilizers.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter III, §§5–6 (induced modules, Shapiro's lemma) and Chapter VII (the spectral sequence of
  a group acting on a complex, whose first page is computed by Shapiro's lemma).
* W. van der Kallen, *Homology stability for linear groups*, Invent. Math. 60 (1980), 269–295,
  proof of Proposition 3.7.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MulAction Rep

namespace TauCeti

universe u

variable {k G : Type u} [CommRing k] [Group G] {X : Type u} [MulAction G X]

namespace groupHomology

open _root_.groupHomology

/-- The unit `M ⟶ Res Ind M` of induction from the stabilizer of `x`, followed by
`TauCeti.indResIsoOfIsPretransitive`, is `m ↦ [x] ⊗ m`. -/
private theorem unit_comp_resMap_indResIsoOfIsPretransitive [IsPretransitive G X] (x : X)
    (M : Rep.{u} k G) :
    (indResAdjunction.{u, u, u, u} k (stabilizer G x).subtype).unit.app
        (res (stabilizer G x).subtype M) ≫
      (resFunctor (stabilizer G x).subtype).map (indResIsoOfIsPretransitive x M).hom =
      stabilizerSingleTensorHom x M := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun m => ?_))
  simp only [Rep.hom_comp_toLinearMap, LinearMap.comp_apply, resMap_hom_toLinearMap,
    stabilizerSingleTensorHom_hom_toLinearMap,
    Representation.IntertwiningMap.toLinearMap_apply]
  -- Evaluate the unit, then the isomorphism, before `simp` unfolds `IndV.mk` and their carriers.
  rw [Rep.indResAdjunction_unit_app_hom_apply, indResIsoOfIsPretransitive_hom_hom_apply_mk]
  simp

/-- **Shapiro's lemma for a transitive permutation representation.** If `G` acts transitively
on `X`, then for every point `x` and every representation `M`, the map
`Hₙ(Stab x, M) ⟶ Hₙ(G, k[X] ⊗ M)` induced by the inclusion of the stabilizer and by
`m ↦ [x] ⊗ m` is an isomorphism. -/
instance isIso_map_stabilizerSingleTensorHom [IsPretransitive G X] (x : X) (M : Rep.{u} k G)
    (n : ℕ) : IsIso (map (stabilizer G x).subtype (stabilizerSingleTensorHom x M) n) := by
  rw [← unit_comp_resMap_indResIsoOfIsPretransitive, ← indIso_inv_comp_map]
  exact IsIso.comp_isIso' inferInstance
    ((functor k G n).map_isIso (indResIsoOfIsPretransitive x M).hom)

/-- **Shapiro's lemma for a transitive permutation representation**, as an isomorphism
`Hₙ(G, k[X] ⊗ M) ≅ Hₙ(Stab x, M)`. Its inverse is the map induced by the inclusion of the
stabilizer and by `m ↦ [x] ⊗ m` (`TauCeti.groupHomology.ofMulActionTensorStabilizerIso_inv`). -/
def ofMulActionTensorStabilizerIso [IsPretransitive G X] (x : X) (M : Rep.{u} k G) (n : ℕ) :
    groupHomology (Rep.ofMulAction k G X ⊗ M) n ≅
      groupHomology (res (stabilizer G x).subtype M) n :=
  (asIso (map (stabilizer G x).subtype (stabilizerSingleTensorHom x M) n)).symm

@[simp]
theorem ofMulActionTensorStabilizerIso_inv [IsPretransitive G X] (x : X) (M : Rep.{u} k G)
    (n : ℕ) :
    (ofMulActionTensorStabilizerIso x M n).inv =
      map (stabilizer G x).subtype (stabilizerSingleTensorHom x M) n := by
  rw [ofMulActionTensorStabilizerIso, Iso.symm_inv, asIso_hom]

/-- **Naturality in the permutation representation.** Let `F : k[X] ⟶ k[Y]` be a morphism of
permutation representations sending `[x]` to `[y]`, where the stabilizer of `x` lies in that of
`y`. Then the map `Hₙ(Stab x, M) ⟶ Hₙ(G, k[X] ⊗ M)` followed by the map induced by `F ⊗ M` is the
map induced by the inclusion `Stab x ≤ Stab y` followed by `Hₙ(Stab y, M) ⟶ Hₙ(G, k[Y] ⊗ M)`. -/
@[reassoc]
theorem map_stabilizerSingleTensorHom_comp_map_whiskerRight {Y : Type u} [MulAction G Y]
    (F : Rep.ofMulAction k G X ⟶ Rep.ofMulAction k G Y) {x : X} {y : Y}
    (hF : F.hom (MonoidAlgebra.single x 1) = MonoidAlgebra.single y 1)
    (h : stabilizer G x ≤ stabilizer G y) (M : Rep.{u} k G) (n : ℕ) :
    map (stabilizer G x).subtype (stabilizerSingleTensorHom x M) n ≫
        map (MonoidHom.id G) (F ▷ M) n =
      map (Subgroup.inclusion h) (resInclusionHom M h) n ≫
        map (stabilizer G y).subtype (stabilizerSingleTensorHom y M) n := by
  rw [← map_comp, ← map_comp]
  refine map_congr (f := (MonoidHom.id G).comp (stabilizer G x).subtype)
    (g := (stabilizer G y).subtype.comp (Subgroup.inclusion h)) (MonoidHom.ext fun _ => rfl) ?_ n
  simp only [Rep.hom_comp_toLinearMap, resMap_hom_toLinearMap]
  ext m
  simp [hF]

/-- The map `Hₙ(Stab x, M) ⟶ Hₙ(G, k[X] ⊗ M)` of Shapiro's lemma, followed by the map induced by the
projection `k[X] ⊗ M ⟶ M`, is the map induced by the inclusion of the stabilizer. -/
@[reassoc]
theorem map_stabilizerSingleTensorHom_comp_map_permutationAugmentationTensor (x : X)
    (M : Rep.{u} k G) (n : ℕ) :
    map (stabilizer G x).subtype (stabilizerSingleTensorHom x M) n ≫
        map (MonoidHom.id G) (permutationAugmentationTensor X M) n =
      map (stabilizer G x).subtype (𝟙 (res (stabilizer G x).subtype M)) n := by
  have h : stabilizerSingleTensorHom x M ≫
      (resFunctor (stabilizer G x).subtype).map (permutationAugmentationTensor X M) = 𝟙 _ := by
    ext m
    simp
  rw [← map_comp]
  -- restriction along the identity of `G` is the identity by definition, see `Rep.resMap_id`
  exact map_congr rfl congr(($h).hom.toLinearMap) n

/-- The unit `k ⟶ Res Ind k` of induction from the stabilizer of `x`, followed by
`TauCeti.indTrivialIsoOfIsPretransitive`, is `r ↦ r • [x]`. -/
private theorem unit_comp_resMap_indTrivialIsoOfIsPretransitive [IsPretransitive G X] (x : X) :
    (indResAdjunction.{u, u, u, u} k (stabilizer G x).subtype).unit.app
        (Rep.trivial k (stabilizer G x) k) ≫
      (resFunctor (stabilizer G x).subtype).map (indTrivialIsoOfIsPretransitive k x).hom =
      stabilizerSingleHom k G x := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun r => ?_))
  simp only [Rep.hom_comp_toLinearMap, LinearMap.comp_apply, resMap_hom_toLinearMap,
    stabilizerSingleHom_hom_toLinearMap,
    Representation.IntertwiningMap.toLinearMap_apply]
  -- Evaluate the unit, then the isomorphism, before `simp` unfolds `IndV.mk` and their carriers.
  rw [Rep.indResAdjunction_unit_app_hom_apply, indTrivialIsoOfIsPretransitive_hom_hom_apply_mk]
  simp

/-- **Shapiro's lemma for a transitive permutation representation, trivial coefficients.** If
`G` acts transitively on `X`, then for every point `x` the map `Hₙ(Stab x, k) ⟶ Hₙ(G, k[X])`
induced by the inclusion of the stabilizer and by `r ↦ r • [x]` is an isomorphism. -/
instance isIso_map_stabilizerSingleHom [IsPretransitive G X] (x : X) (n : ℕ) :
    IsIso (map (stabilizer G x).subtype (stabilizerSingleHom k G x) n) := by
  rw [← unit_comp_resMap_indTrivialIsoOfIsPretransitive, ← indIso_inv_comp_map]
  exact IsIso.comp_isIso' inferInstance
    ((functor k G n).map_isIso (indTrivialIsoOfIsPretransitive k x).hom)

/-- **Shapiro's lemma for a transitive permutation representation, trivial coefficients**, as an
isomorphism `Hₙ(G, k[X]) ≅ Hₙ(Stab x, k)`. Its inverse is the map induced by the inclusion of the
stabilizer and by `r ↦ r • [x]` (`TauCeti.groupHomology.ofMulActionStabilizerIso_inv`). -/
def ofMulActionStabilizerIso [IsPretransitive G X] (x : X) (n : ℕ) :
    groupHomology (Rep.ofMulAction k G X) n ≅
      groupHomology (Rep.trivial k (stabilizer G x) k) n :=
  (asIso (map (stabilizer G x).subtype (stabilizerSingleHom k G x) n)).symm

@[simp]
theorem ofMulActionStabilizerIso_inv [IsPretransitive G X] (x : X) (n : ℕ) :
    (ofMulActionStabilizerIso (k := k) x n).inv =
      map (stabilizer G x).subtype (stabilizerSingleHom k G x) n := by
  rw [ofMulActionStabilizerIso, Iso.symm_inv, asIso_hom]

/-- **Shapiro's lemma for a transitive permutation representation, with a named stabilizer.** If
`e` identifies the stabilizer of `x` with a group `H`, then `Hₙ(G, k[X]) ≅ Hₙ(H, k)`. -/
def ofMulActionStabilizerEquivIso [IsPretransitive G X] {H : Type u} [Group H] (x : X)
    (e : stabilizer G x ≃* H) (n : ℕ) :
    groupHomology (Rep.ofMulAction k G X) n ≅ groupHomology (Rep.trivial k H k) n :=
  ofMulActionStabilizerIso x n ≪≫
    mapIso (A := Rep.trivial k _ k) (B := Rep.trivial k H k) e (LinearEquiv.refl k k)
      (fun _ ↦ by ext; simp) n

/-- The inverse of `TauCeti.groupHomology.ofMulActionStabilizerEquivIso` is the map induced by the
identification of `H` with the stabilizer of `x`, followed by the map induced by the inclusion of
the stabilizer and by `r ↦ r • [x]`. -/
@[simp]
theorem ofMulActionStabilizerEquivIso_inv [IsPretransitive G X] {H : Type u} [Group H] (x : X)
    (e : stabilizer G x ≃* H) (n : ℕ) :
    (ofMulActionStabilizerEquivIso (k := k) x e n).inv =
      map (e.symm : H →* stabilizer G x) (isIntertwiningMap_trivial k _).toRes n ≫
        map (stabilizer G x).subtype (stabilizerSingleHom k G x) n := by
  rw [ofMulActionStabilizerEquivIso, Iso.trans_inv, ofMulActionStabilizerIso_inv, mapIso]
  exact congrArg (· ≫ _) (map_congr rfl (by ext; simp) n)

section FixedPoint

variable {H K : Type u} [Group H] [Group K]

variable (k) in
/-- For a homomorphism `f : H →* G` whose image fixes the point `x`, the map
`Hₙ(H, k) ⟶ Hₙ(G, k[X])` induced by `f` and by `r ↦ r • [x]`: the map induced by `f` into the
homology of the stabilizer of `x`, followed by the map of Shapiro's lemma. -/
def fixedPointMap (f : H →* G) (x : X) (hx : f.range ≤ stabilizer G x) (n : ℕ) :
    groupHomology (Rep.trivial k H k) n ⟶ groupHomology (Rep.ofMulAction k G X) n :=
  map (f.codRestrict (stabilizer G x) fun h ↦ hx ⟨h, rfl⟩)
      (isIntertwiningMap_trivial k _).toRes n ≫
    map (stabilizer G x).subtype (stabilizerSingleHom k G x) n

/-- Unfolding `TauCeti.groupHomology.fixedPointMap`: it factors through the stabilizer of `x`. -/
theorem fixedPointMap_def (f : H →* G) (x : X) (hx : f.range ≤ stabilizer G x) (n : ℕ) :
    fixedPointMap k f x hx n =
      map (f.codRestrict (stabilizer G x) fun h ↦ hx ⟨h, rfl⟩)
          (isIntertwiningMap_trivial k _).toRes n ≫
        map (stabilizer G x).subtype (stabilizerSingleHom k G x) n :=
  (rfl)

/-- For the inclusion of the stabilizer, `fixedPointMap` is the map of Shapiro's lemma. -/
@[simp]
theorem fixedPointMap_subtype (x : X) (n : ℕ) :
    fixedPointMap k (stabilizer G x).subtype x (Subgroup.range_subtype _).le n =
      map (stabilizer G x).subtype (stabilizerSingleHom k G x) n := by
  -- `codRestrict` only changes the proof component of an element of the stabilizer
  have hid : (stabilizer G x).subtype.codRestrict (stabilizer G x) (fun h ↦ h.property) =
      MonoidHom.id _ := MonoidHom.ext fun _ ↦ rfl
  rw [fixedPointMap_def, map_trivial_congr k hid, map_trivial_id, Category.id_comp]

/-- Restricting along `e : K →* H` replaces `f` by `f ∘ e`. -/
@[reassoc (attr := simp)]
theorem map_comp_fixedPointMap (e : K →* H) (f : H →* G) (x : X)
    (hx : f.range ≤ stabilizer G x) (n : ℕ) :
    map e (isIntertwiningMap_trivial k e).toRes n ≫ fixedPointMap k f x hx n =
      fixedPointMap k (f.comp e) x (fun _ ⟨h, hh⟩ ↦ hx ⟨e h, hh⟩) n := by
  rw [fixedPointMap_def, map_trivial_comp_map_assoc (k := k)]
  exact (fixedPointMap_def (f.comp e) x (fun _ ⟨h, hh⟩ ↦ hx ⟨e h, hh⟩) n).symm

/-- For a transitive action, `fixedPointMap k f x` is onto exactly when `f` induces a surjection
onto the homology of the stabilizer of `x`. -/
theorem epi_fixedPointMap_iff [IsPretransitive G X] (f : H →* G) (x : X)
    (hx : f.range ≤ stabilizer G x) (n : ℕ) :
    Epi (fixedPointMap k f x hx n) ↔
      Epi (map (f.codRestrict (stabilizer G x) fun h ↦ hx ⟨h, rfl⟩)
        (isIntertwiningMap_trivial (R := k) k _).toRes n) := by
  rw [fixedPointMap_def]
  exact epi_comp_iff_of_isIso _ _

/-- For a transitive action, `fixedPointMap k f x` is an isomorphism exactly when `f` induces an
isomorphism onto the homology of the stabilizer of `x`. -/
theorem isIso_fixedPointMap_iff [IsPretransitive G X] (f : H →* G) (x : X)
    (hx : f.range ≤ stabilizer G x) (n : ℕ) :
    IsIso (fixedPointMap k f x hx n) ↔
      IsIso (map (f.codRestrict (stabilizer G x) fun h ↦ hx ⟨h, rfl⟩)
        (isIntertwiningMap_trivial (R := k) k _).toRes n) := by
  rw [fixedPointMap_def]
  exact isIso_comp_right_iff _ _

/-- For a transitive action, `fixedPointMap k f x` is an isomorphism as soon as `f`, regarded as a
homomorphism `φ` into the stabilizer of `x`, induces an isomorphism on homology. -/
theorem isIso_fixedPointMap_of_isIso_map [IsPretransitive G X] (f : H →* G) (x : X)
    (hx : f.range ≤ stabilizer G x) (φ : H →* stabilizer G x) (h : ∀ t, (φ t : G) = f t) (n : ℕ)
    [hφ : IsIso (map φ (isIntertwiningMap_trivial (R := k) k φ).toRes n)] :
    IsIso (fixedPointMap k f x hx n) := by
  have h' : φ = f.codRestrict (stabilizer G x) fun t ↦ hx ⟨t, rfl⟩ :=
    MonoidHom.ext fun t ↦ Subtype.ext (by simp [h])
  rwa [isIso_fixedPointMap_iff, ← map_trivial_congr k h']

/-- **Naturality in the group and the permutation representation.** Let `F : k[X] ⟶ k[Y]` be a
morphism of permutation representations along a homomorphism `g : G →* K`, sending `[x]` to
`[c • y]`. If `f` fixes `x`, and the conjugate `f' = c⁻¹ (g ∘ f) c` fixes `y`, then `F` carries the
map of the point `x` along `f` to the map of the point `y` along `f'`. In particular `f' = g ∘ f`
when `c` commutes with the image of `g ∘ f`. -/
@[reassoc]
theorem fixedPointMap_comp_map_res {Y : Type u} [MulAction K Y] (g : G →* K)
    (F : Rep.ofMulAction k G X ⟶ Rep.res g (Rep.ofMulAction k K Y)) (f : H →* G) (f' : H →* K)
    {x : X} {y : Y} (hx : f.range ≤ stabilizer G x) (hy : f'.range ≤ stabilizer K y) (c : K)
    (hF : F.hom (MonoidAlgebra.single x 1) = MonoidAlgebra.single (c • y) 1)
    (hc : ∀ h, f' h = c⁻¹ * g (f h) * c) (n : ℕ) :
    fixedPointMap k f x hx n ≫ map g F n = fixedPointMap k f' y hy n := by
  -- The two sides are induced by compatible pairs conjugate by `c`, whose action carries `[y]` to
  -- `[c • y]`.
  rw [fixedPointMap_def, fixedPointMap_def, ← map_comp, ← map_comp, ← map_comp]
  refine map_eq_of_conj c _ _ (fun h ↦ by simp [hc]) ?_ n
  simp only [Rep.hom_comp_toLinearMap, resMap_hom_toLinearMap]
  apply LinearMap.ext_ring
  simp [hF]

/-- **Naturality in the permutation representation.** Let `F : k[X] ⟶ k[Y]` be a morphism of
permutation representations sending `[x]` to `[g • y]`. If `f` fixes `x`, and its conjugate
`f' = g⁻¹ f g` fixes `y`, then `F` carries the map of the point `x` along `f` to the map of the
point `y` along `f'`. In particular `f' = f` when `g` commutes with the image of `f`. -/
@[reassoc]
theorem fixedPointMap_comp_map {Y : Type u} [MulAction G Y]
    (F : Rep.ofMulAction k G X ⟶ Rep.ofMulAction k G Y) (f f' : H →* G) {x : X} {y : Y}
    (hx : f.range ≤ stabilizer G x) (hy : f'.range ≤ stabilizer G y) (g : G)
    (hF : F.hom (MonoidAlgebra.single x 1) = MonoidAlgebra.single (g • y) 1)
    (hg : ∀ h, f' h = g⁻¹ * f h * g) (n : ℕ) :
    fixedPointMap k f x hx n ≫ map (MonoidHom.id G) F n = fixedPointMap k f' y hy n :=
  fixedPointMap_comp_map_res (MonoidHom.id G) F f f' hx hy g hF hg n

/-- The map of a fixed point, followed by the augmentation `k[X] ⟶ k`, is the map induced by the
homomorphism on homology with trivial coefficients. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem fixedPointMap_comp_map_permutationAugmentation (f : H →* G) (x : X)
    (hx : f.range ≤ stabilizer G x) (n : ℕ) :
    fixedPointMap k f x hx n ≫ map (MonoidHom.id G) (permutationAugmentation k G X) n =
      map f (isIntertwiningMap_trivial k f).toRes n := by
  rw [fixedPointMap_def, ← map_comp, ← map_comp]
  refine map_congr rfl (LinearMap.ext_ring ?_) n
  refine Eq.trans ?_ (LinearMap.congr_fun
    (Representation.IsIntertwiningMap.toRes_hom_toLinearMap _) 1).symm
  simp

end FixedPoint

/-- **Naturality in the permutation representation, up to conjugation.** Let `F : k[X] ⟶ k[Y]` be
a morphism of permutation representations sending `[x]` to `[g • y]`, where `g⁻¹ s g` fixes `y` for
every `s` fixing `x`. Then the map `Hₙ(Stab x, k) ⟶ Hₙ(G, k[X])` followed by the map induced by `F`
is the map induced by `s ↦ g⁻¹ s g`, from `Stab x` to `Stab y`, followed by
`Hₙ(Stab y, k) ⟶ Hₙ(G, k[Y])`. -/
@[reassoc]
theorem map_stabilizerSingleHom_comp_map_of_smul {Y : Type u} [MulAction G Y]
    (F : Rep.ofMulAction k G X ⟶ Rep.ofMulAction k G Y) {x : X} {y : Y} (g : G)
    (hF : F.hom (MonoidAlgebra.single x 1) = MonoidAlgebra.single (g • y) 1)
    (h : ∀ s : stabilizer G x, g⁻¹ * (stabilizer G x).subtype s * g ∈ stabilizer G y) (n : ℕ) :
    map (stabilizer G x).subtype (stabilizerSingleHom k G x) n ≫ map (MonoidHom.id G) F n =
      map (conjCoresHom (stabilizer G y) (stabilizer G x).subtype g h)
          (isIntertwiningMap_trivial k _).toRes n ≫
        map (stabilizer G y).subtype (stabilizerSingleHom k G y) n := by
  simp only [← fixedPointMap_subtype, map_comp_fixedPointMap]
  exact fixedPointMap_comp_map F _ _ _ _ g hF (fun s ↦ by simp) n

/-- **Naturality in the permutation representation, trivial coefficients.** Let
`F : k[X] ⟶ k[Y]` be a morphism of permutation representations sending `[x]` to `[y]`, where the
stabilizer of `x` lies in that of `y`. Then the map `Hₙ(Stab x, k) ⟶ Hₙ(G, k[X])` followed by the
map induced by `F` is the map induced by the inclusion `Stab x ≤ Stab y` followed by
`Hₙ(Stab y, k) ⟶ Hₙ(G, k[Y])`. -/
@[reassoc]
theorem map_stabilizerSingleHom_comp_map {Y : Type u} [MulAction G Y]
    (F : Rep.ofMulAction k G X ⟶ Rep.ofMulAction k G Y) {x : X} {y : Y}
    (hF : F.hom (MonoidAlgebra.single x 1) = MonoidAlgebra.single y 1)
    (h : stabilizer G x ≤ stabilizer G y) (n : ℕ) :
    map (stabilizer G x).subtype (stabilizerSingleHom k G x) n ≫ map (MonoidHom.id G) F n =
      map (Subgroup.inclusion h) (isIntertwiningMap_trivial k (Subgroup.inclusion h)).toRes n ≫
        map (stabilizer G y).subtype (stabilizerSingleHom k G y) n := by
  -- This is the case `g = 1` of `map_stabilizerSingleHom_comp_map_of_smul`.
  have h' (s : stabilizer G x) : 1⁻¹ * (stabilizer G x).subtype s * 1 ∈ stabilizer G y := by
    simpa using h s.property
  have hi : conjCoresHom (stabilizer G y) (stabilizer G x).subtype 1 h' = Subgroup.inclusion h :=
    MonoidHom.ext fun s ↦ Subtype.ext (by simp)
  rw [map_stabilizerSingleHom_comp_map_of_smul F 1 (by rw [hF, one_smul]) h']
  exact congrArg (· ≫ _) (map_trivial_congr k hi n)

/-- **Naturality of Shapiro's lemma with named stabilizers.** Let `F : k[X] ⟶ k[Y]` be a morphism
of permutation representations sending `[x]` to `[g • y]`, let `e : Stab x ≃* H` and
`f : Stab y ≃* K`, and let `φ : H →* K` be the homomorphism which `s ↦ g⁻¹ s g` becomes under `e`
and `f`. Then the map `Hₙ(H, k) ⟶ Hₙ(K, k)` corresponding to `F` is the map induced by `φ`. -/
@[reassoc]
theorem ofMulActionStabilizerEquivIso_inv_comp_map_comp_hom [IsPretransitive G X] {Y : Type u}
    [MulAction G Y] [IsPretransitive G Y] {H K : Type u} [Group H] [Group K]
    (F : Rep.ofMulAction k G X ⟶ Rep.ofMulAction k G Y) {x : X} {y : Y}
    (e : stabilizer G x ≃* H) (f : stabilizer G y ≃* K) (g : G) (φ : H →* K)
    (hF : F.hom (MonoidAlgebra.single x 1) = MonoidAlgebra.single (g • y) 1)
    (hφ : ∀ h, (f.symm (φ h) : G) = g⁻¹ * e.symm h * g) (n : ℕ) :
    (ofMulActionStabilizerEquivIso x e n).inv ≫ map (MonoidHom.id G) F n ≫
        (ofMulActionStabilizerEquivIso y f n).hom =
      map φ (isIntertwiningMap_trivial k φ).toRes n := by
  have h (s : stabilizer G x) : g⁻¹ * (stabilizer G x).subtype s * g ∈ stabilizer G y := by
    have := hφ (e s)
    rw [MulEquiv.symm_apply_apply] at this
    exact this ▸ (f.symm (φ (e s))).property
  have hc : (conjCoresHom (stabilizer G y) (stabilizer G x).subtype g h).comp
      (e.symm : H →* stabilizer G x) = (f.symm : K →* stabilizer G y).comp φ :=
    MonoidHom.ext fun a ↦ Subtype.ext (by simp [hφ])
  rw [← Category.assoc, ← Iso.eq_comp_inv, ofMulActionStabilizerEquivIso_inv,
    ofMulActionStabilizerEquivIso_inv, Category.assoc,
    map_stabilizerSingleHom_comp_map_of_smul F g hF h, map_trivial_comp_map_assoc,
    map_trivial_comp_map_assoc]
  exact congrArg (· ≫ _) (map_trivial_congr k hc n)

end groupHomology

end TauCeti
