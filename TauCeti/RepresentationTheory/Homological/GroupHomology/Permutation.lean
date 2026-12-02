/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupHomology.Shapiro
public import TauCeti.RepresentationTheory.Induction.Permutation
public import TauCeti.RepresentationTheory.Rep.ChangeOfGroup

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
`E¹_(p,q)` is the homology of the stabilizer of a point, and the differentials between such terms
are maps induced by inclusions of stabilizers.

## Main definitions

* `TauCeti.stabilizerSingleHom k G x`: the morphism `k ⟶ Res_{Stab x} k[X]`, `r ↦ r • [x]`, of
  representations of the stabilizer of `x`.
* `TauCeti.stabilizerSingleTensorHom x M`: the morphism
  `Res_{Stab x} M ⟶ Res_{Stab x} (k[X] ⊗ M)`, `m ↦ [x] ⊗ m`.
* `TauCeti.groupHomology.ofMulActionStabilizerIso`: for a transitive action,
  `Hₙ(G, k[X]) ≅ Hₙ(Stab x, k)`.
* `TauCeti.groupHomology.ofMulActionTensorStabilizerIso`: for a transitive action,
  `Hₙ(G, k[X] ⊗ M) ≅ Hₙ(Stab x, M)`.

## Main results

* `TauCeti.groupHomology.isIso_map_stabilizerSingleHom`,
  `TauCeti.groupHomology.isIso_map_stabilizerSingleTensorHom`: for a transitive action, the maps
  induced by the inclusion of the stabilizer and by `stabilizerSingleHom`, respectively
  `stabilizerSingleTensorHom`, are isomorphisms.
* `TauCeti.groupHomology.map_stabilizerSingleHom_comp_map`,
  `TauCeti.groupHomology.map_stabilizerSingleTensorHom_comp_map_whiskerRight`: naturality with
  respect to morphisms of permutation representations, through inclusions of stabilizers.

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

section Hom

variable (k G) in
/-- For a point `x` of a `G`-set `X`, the morphism of representations of the stabilizer of `x`
from the trivial representation `k` to the permutation representation `k[X]`, sending `r` to
`r • [x]`. -/
def stabilizerSingleHom (x : X) :
    Rep.trivial k (stabilizer G x) k ⟶ res (stabilizer G x).subtype (Rep.ofMulAction k G X) :=
  Rep.ofHom
    { toLinearMap := MonoidAlgebra.lsingle x
      isIntertwining' g := by
        ext
        simp [Representation.ofMulAction_single, mem_stabilizer_iff.mp g.prop] }

@[simp]
theorem stabilizerSingleHom_hom_toLinearMap (x : X) :
    (stabilizerSingleHom k G x).hom.toLinearMap = MonoidAlgebra.lsingle x := by
  simp [stabilizerSingleHom]

@[simp]
theorem stabilizerSingleHom_hom_apply (x : X) (r : k) :
    (stabilizerSingleHom k G x).hom r = MonoidAlgebra.single x r := by
  simp [stabilizerSingleHom]

/-- For a point `x` of a `G`-set `X` and a representation `M` of `G`, the morphism of
representations of the stabilizer of `x` from `M` to `k[X] ⊗ M`, sending `m` to `[x] ⊗ m`. -/
def stabilizerSingleTensorHom (x : X) (M : Rep.{u} k G) :
    res (stabilizer G x).subtype M ⟶
      res (stabilizer G x).subtype (Rep.ofMulAction k G X ⊗ M) :=
  Rep.ofHom
    { toLinearMap := TensorProduct.mk k _ _ (MonoidAlgebra.single x 1)
      isIntertwining' g := by
        ext
        simp [Representation.ofMulAction_single, mem_stabilizer_iff.mp g.prop] }

@[simp]
theorem stabilizerSingleTensorHom_hom_toLinearMap (x : X) (M : Rep.{u} k G) :
    (stabilizerSingleTensorHom x M).hom.toLinearMap =
      TensorProduct.mk k _ _ (MonoidAlgebra.single x (1 : k)) := by
  simp [stabilizerSingleTensorHom]

-- Not `@[simp]`: `simp` rewrites the carrier and action of `k[X] ⊗ M` in the implicit type of the
-- coercion on the left-hand side; `stabilizerSingleTensorHom_hom_toLinearMap` is the `simp` form.
theorem stabilizerSingleTensorHom_hom_apply (x : X) (M : Rep.{u} k G) (m : M) :
    (stabilizerSingleTensorHom x M).hom m = MonoidAlgebra.single x (1 : k) ⊗ₜ[k] m := by
  simp [stabilizerSingleTensorHom]

end Hom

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
  rw [Rep.hom_comp_toLinearMap, LinearMap.comp_apply, resMap_hom_toLinearMap,
    Representation.IntertwiningMap.toLinearMap_apply,
    Representation.IntertwiningMap.toLinearMap_apply, Rep.indResAdjunction_unit_app_hom_apply,
    indResIsoOfIsPretransitive_hom_hom_apply_mk]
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
  rw [Rep.hom_comp_toLinearMap, Rep.hom_comp_toLinearMap, resMap_hom_toLinearMap,
    resMap_hom_toLinearMap, stabilizerSingleTensorHom_hom_toLinearMap,
    stabilizerSingleTensorHom_hom_toLinearMap,
    Rep.hom_whiskerRight]
  refine LinearMap.ext fun m => ?_
  simp [hF]

/-- The unit `k ⟶ Res Ind k` of induction from the stabilizer of `x`, followed by
`TauCeti.indTrivialIsoOfIsPretransitive`, is `r ↦ r • [x]`. -/
private theorem unit_comp_resMap_indTrivialIsoOfIsPretransitive [IsPretransitive G X] (x : X) :
    (indResAdjunction.{u, u, u, u} k (stabilizer G x).subtype).unit.app
        (Rep.trivial k (stabilizer G x) k) ≫
      (resFunctor (stabilizer G x).subtype).map (indTrivialIsoOfIsPretransitive k x).hom =
      stabilizerSingleHom k G x := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun r => ?_))
  rw [Rep.hom_comp_toLinearMap, LinearMap.comp_apply, resMap_hom_toLinearMap,
    Representation.IntertwiningMap.toLinearMap_apply,
    Representation.IntertwiningMap.toLinearMap_apply, Rep.indResAdjunction_unit_app_hom_apply,
    indTrivialIsoOfIsPretransitive_hom_hom_apply_mk]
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
  rw [← map_comp, ← map_comp]
  refine map_congr (f := (MonoidHom.id G).comp (stabilizer G x).subtype)
    (g := (stabilizer G y).subtype.comp (Subgroup.inclusion h)) (MonoidHom.ext fun _ => rfl) ?_ n
  rw [Rep.hom_comp_toLinearMap, Rep.hom_comp_toLinearMap, resMap_hom_toLinearMap,
    resMap_hom_toLinearMap, stabilizerSingleHom_hom_toLinearMap,
    stabilizerSingleHom_hom_toLinearMap,
    Representation.IsIntertwiningMap.toRes_hom_toLinearMap]
  refine LinearMap.ext_ring ?_
  simp [hF]

end groupHomology

end TauCeti
