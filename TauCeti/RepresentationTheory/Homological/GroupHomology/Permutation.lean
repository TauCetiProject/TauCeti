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

## Main results

* `TauCeti.groupHomology.isIso_map_stabilizerSingleHom`,
  `TauCeti.groupHomology.isIso_map_stabilizerSingleTensorHom`: for a transitive action, the maps
  induced by the inclusion of the stabilizer and by `stabilizerSingleHom`, respectively
  `stabilizerSingleTensorHom`, are isomorphisms.
* `TauCeti.groupHomology.map_stabilizerSingleHom_comp_map`,
  `TauCeti.groupHomology.map_stabilizerSingleTensorHom_comp_map_whiskerRight`: naturality with
  respect to morphisms of permutation representations, through inclusions of stabilizers.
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
  rw [← map_comp]
  refine map_congr rfl (LinearMap.ext fun m ↦ ?_) n
  have h : (permutationAugmentationTensor X M).hom (MonoidAlgebra.single x (1 : k) ⊗ₜ[k] m) =
      m := by simp
  -- In the goal the projection is coerced through `Rep.res`, where the lemma does not fire. It is
  -- excluded so that `simp` brings `h` to the same form instead of closing it.
  simpa [-permutationAugmentationTensor_hom_tmul] using h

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
  -- Conjugation by `g⁻¹`, together with the action of `g⁻¹` on `k[Y]`, is the identity on
  -- `Hₙ(G, k[Y])`, and it carries `[g • y]` to `[y]`.
  let c : G →* G := (MulAut.conj g⁻¹).toMonoidHom
  have hc (t : G) : c t = g⁻¹ * t * g := by simp [c]
  have hid := map_eq_id_of_inner g c hc (Rep.ofMulAction k G Y) (innerConjCoeff g c hc _)
    (innerConjCoeff_hom_apply g c hc _) n
  rw [← Category.comp_id (map (stabilizer G x).subtype _ n ≫ _), ← hid, ← map_comp, ← map_comp,
    ← map_comp]
  refine map_congr (MonoidHom.ext fun s ↦ by simp [hc]) ?_ n
  simp only [Rep.hom_comp_toLinearMap, resMap_hom_toLinearMap]
  apply LinearMap.ext_ring
  simp [hF]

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
  exact congrArg (· ≫ _) (map_congr hi (by ext; simp) n)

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
  exact congrArg (· ≫ _) (map_congr hc (by ext; simp) n)

end groupHomology

end TauCeti
