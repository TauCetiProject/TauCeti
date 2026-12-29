/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.TensorProduct.Pi
public import TauCeti.RingTheory.AdicCompletion.Prod
public import TauCeti.RingTheory.Etale.Deformation.Completion
public import TauCeti.RingTheory.Etale.Idempotent

/-!
# The unit, products and localizations of marked étale deformations

Let `I` be an ideal of `B`. This file constructs three kinds of marked étale deformations: the unit,
products and localizations. It computes their markings, and the completions of the unit and of a
product.

* The unit `TauCeti.EtaleDeformation.unit I` is `B`, as a lift of `B ⧸ I`. Its completion is the
  `I`-adic completion of `B`.
* The product `L.prod M` of a lift `L` of `D` and a lift `M` of `D'` is a lift of `D × D'`. Its
  completion is the product of the completions. For instance `(unit I).prod (unit I)` is the split
  lift `B × B` of `(B ⧸ I) × (B ⧸ I)`, and its completion is the product of two copies of the
  completion of `B`.
* For `a : B`, the localization `B[1 / a]` is a lift of `(B ⧸ I)[1 / a]`
  (`TauCeti.EtaleDeformation.away`). Neither `a` nor its class has to be nonzero.

## Main definitions

* `TauCeti.EtaleDeformation.unit`, `TauCeti.EtaleDeformation.prod`,
  `TauCeti.EtaleDeformation.away`: the three constructions.
* `TauCeti.EtaleDeformation.completionUnitEquiv`: the completion of the unit.
* `TauCeti.EtaleDeformation.completionProdEquiv`: the completion of a product.

## Main results

* `TauCeti.EtaleDeformation.reduceMap_prod`, `TauCeti.EtaleDeformation.reduceMap_fst`,
  `TauCeti.EtaleDeformation.reduceMap_snd`: reduction is compatible with products.
* `TauCeti.EtaleDeformation.unit_marking_tmul`, `TauCeti.EtaleDeformation.prod_marking_tmul`,
  `TauCeti.EtaleDeformation.away_marking_tmul_algebraMap`: the markings of the three constructions.
* `TauCeti.EtaleDeformation.completionMarking_unit_tmul` and
  `TauCeti.EtaleDeformation.completionMarking_prod_tmul`: the markings of these completions.
* `TauCeti.EtaleDeformation.completionProdEquiv_completionMap_prod`,
  `TauCeti.EtaleDeformation.completionProdEquiv_completionMap_swap`: the lifts to completions of a
  map into a product, and of the exchange of the two factors.

## References

* [Stacks Project, Tag 04D1](https://stacks.math.columbia.edu/tag/04D1), for étale lifts.
-/

public section

open scoped TensorProduct

namespace TauCeti.EtaleDeformation

variable {B : Type*} [CommRing B]

section Unit

variable (I : Ideal B)

/-- The unit marked étale deformation: `B` as a lift of `B ⧸ I`. -/
noncomputable abbrev unit : EtaleDeformation I (B ⧸ I) where
  carrier := B
  marking := Algebra.TensorProduct.rid B (B ⧸ I) (B ⧸ I)

/-- The marking of the unit deformation is the multiplication `(B ⧸ I) ⊗[B] B → B ⧸ I`. -/
theorem unit_marking_tmul (b : B ⧸ I) (x : B) :
    (unit I).marking (b ⊗ₜ x) = b * Ideal.Quotient.mk I x := by
  simp [Algebra.smul_def, mul_comm]

/-- The completion of the unit deformation is the `I`-adic completion of `B`. -/
noncomputable def completionUnitEquiv : (unit I).completion ≃ₐ[B] AdicCompletion I B :=
  AdicCompletion.congrₐ AlgEquiv.refl (by simp)

/-- `completionUnitEquiv` extends the identity of `B`. The ideal of the completed unit is written
`I.map (RingHom.id B)`, which is the simp normal form of `I.map (algebraMap B B)`. -/
@[simp]
theorem completionUnitEquiv_of (b : B) :
    completionUnitEquiv I (AdicCompletion.of (I.map (RingHom.id B)) B b) =
      AdicCompletion.of I B b := by
  simp [completionUnitEquiv]

/-- The inverse of `completionUnitEquiv` extends the identity of `B`. -/
@[simp]
theorem completionUnitEquiv_symm_of (b : B) :
    (completionUnitEquiv I).symm (AdicCompletion.of I B b) = AdicCompletion.of _ B b := by
  simp [AlgEquiv.symm_apply_eq]

/-- Through `completionUnitEquiv`, the marking of the completed unit deformation is the projection
`B̂ → B ⧸ I`. -/
@[simp]
theorem completionMarking_unit_tmul (hI : I.FG) (b : B ⧸ I) (x : (unit I).completion) :
    (unit I).completionMarking hI (b ⊗ₜ x) =
      b * AdicCompletion.evalOneₐ I (completionUnitEquiv I x) := by
  -- The right-hand side is a map of `B ⧸ I`-algebras `F` to `B ⧸ I`, and there is only one map of
  -- `B ⧸ I`-algebras from `B ⧸ I` to itself.
  let F : (B ⧸ I) ⊗[B] (unit I).completion →ₐ[B ⧸ I] B ⧸ I :=
    Algebra.TensorProduct.lift (AlgHom.id _ _)
      ((AdicCompletion.evalOneₐ I).comp (completionUnitEquiv I).toAlgHom) fun _ _ ↦ .all _ _
  have h : F.comp ((unit I).completionMarking hI).symm.toAlgHom = AlgHom.id _ _ :=
    Subsingleton.elim _ _
  simpa [F] using congr($h ((unit I).completionMarking hI (b ⊗ₜ x))).symm

end Unit

section Prod

variable {I : Ideal B} {D D' D'' : Type*} [CommRing D] [CommRing D'] [CommRing D'']
  [Algebra (B ⧸ I) D] [Algebra (B ⧸ I) D'] [Algebra (B ⧸ I) D'']
  (L : EtaleDeformation I D) (M : EtaleDeformation I D') (N : EtaleDeformation I D'')

/-- The product of a marked étale deformation of `D` and one of `D'` is a marked étale deformation
of `D × D'`. -/
noncomputable abbrev prod : EtaleDeformation I (D × D') where
  carrier := L.carrier × M.carrier
  marking := (Algebra.TensorProduct.prodRight B (B ⧸ I) (B ⧸ I) L.carrier M.carrier).trans
    (AlgEquiv.prodCongr L.marking M.marking)

/-- The marking of a product of lifts is computed componentwise. -/
theorem prod_marking_tmul (b : B ⧸ I) (x : L.carrier × M.carrier) :
    (L.prod M).marking (b ⊗ₜ x) = (L.marking (b ⊗ₜ x.1), M.marking (b ⊗ₜ x.2)) := by
  obtain ⟨x, y⟩ := x
  simp [Algebra.TensorProduct.prodRight_tmul]

/-- The first projection of a product of lifts reduces to the first projection. -/
theorem reduceMap_fst :
    (L.prod M).marking.reduceMap L.marking (AlgHom.fst B L.carrier M.carrier) =
      AlgHom.fst (B ⧸ I) D D' :=
  AlgEquiv.reduceMap_eq_iff.2 fun b x ↦ by simp

/-- The second projection of a product of lifts reduces to the second projection. -/
theorem reduceMap_snd :
    (L.prod M).marking.reduceMap M.marking (AlgHom.snd B L.carrier M.carrier) =
      AlgHom.snd (B ⧸ I) D D' :=
  AlgEquiv.reduceMap_eq_iff.2 fun b x ↦ by simp

/-- The reduction of a map into a product of lifts is computed componentwise. -/
theorem reduceMap_prod (f : N.carrier →ₐ[B] L.carrier) (g : N.carrier →ₐ[B] M.carrier) :
    N.marking.reduceMap (L.prod M).marking (f.prod g) =
      (N.marking.reduceMap L.marking f).prod (N.marking.reduceMap M.marking g) := by
  refine AlgHom.ext fun d ↦ Prod.ext ?_ ?_
  · rw [← AlgHom.fst_apply (R := B ⧸ I), ← reduceMap_fst L M, ← AlgHom.comp_apply,
      ← AlgEquiv.reduceMap_comp, AlgHom.fst_prod, AlgHom.prod_apply]
  · rw [← AlgHom.snd_apply (R := B ⧸ I), ← reduceMap_snd L M, ← AlgHom.comp_apply,
      ← AlgEquiv.reduceMap_comp, AlgHom.snd_prod, AlgHom.prod_apply]

private theorem map_refl_map_algebraMap_prod :
    (I.map (algebraMap B (L.prod M).carrier)).map
        (AlgEquiv.refl : (L.prod M).carrier ≃ₐ[B] L.carrier × M.carrier) =
      (I.map (algebraMap B L.carrier)).prod (I.map (algebraMap B M.carrier)) := by
  rw [Ideal.map_map_algebraMap, Ideal.map_algebraMap_prod]

/-- The completion of a product of lifts is the product of their completions. -/
noncomputable def completionProdEquiv :
    (L.prod M).completion ≃ₐ[B] L.completion × M.completion :=
  (AdicCompletion.congrₐ AlgEquiv.refl (map_refl_map_algebraMap_prod L M)).trans
    (AdicCompletion.prodEquiv B (I.map (algebraMap B L.carrier)) (I.map (algebraMap B M.carrier)))

/-- `completionProdEquiv` extends the identity of the product of the lifts. -/
@[simp]
theorem completionProdEquiv_of (x : L.carrier × M.carrier) :
    L.completionProdEquiv M (AdicCompletion.of _ _ x) =
      (AdicCompletion.of _ _ x.1, AdicCompletion.of _ _ x.2) := by
  rw [completionProdEquiv, AlgEquiv.trans_apply, AdicCompletion.congrₐ_of,
    AdicCompletion.prodEquiv_of, AlgEquiv.coe_refl, id_eq]

/-- The inverse of `completionProdEquiv` extends the identity of the product of the lifts. -/
@[simp]
theorem completionProdEquiv_symm_of (x : L.carrier) (y : M.carrier) :
    (L.completionProdEquiv M).symm (AdicCompletion.of _ _ x, AdicCompletion.of _ _ y) =
      AdicCompletion.of _ _ (x, y) := by
  rw [AlgEquiv.symm_apply_eq, completionProdEquiv_of]

/-- The components of `completionProdEquiv` lift the two projections of `D × D'`. -/
theorem completionProdEquiv_apply (hI : I.FG) (x : (L.prod M).completion) :
    L.completionProdEquiv M x =
      ((L.prod M).completionMap L hI (AlgHom.fst (B ⧸ I) D D') x,
        (L.prod M).completionMap M hI (AlgHom.snd (B ⧸ I) D D') x) := by
  have h := congr($(AdicCompletion.toAlgHom_congrₐ AlgEquiv.refl
    (map_refl_map_algebraMap_prod L M)) x)
  rw [AlgEquiv.toAlgHom_apply] at h
  rw [← reduceMap_fst L M, ← reduceMap_snd L M, completionMap_reduceMap, completionMap_reduceMap,
    completionProdEquiv, AlgEquiv.trans_apply, h, AdicCompletion.prodEquiv_apply,
    AdicCompletion.mapₐ_mapₐ, AdicCompletion.mapₐ_mapₐ]
  simp only [AlgEquiv.refl_toAlgHom, AlgHom.comp_id]

/-- The marking of the completion of a product of lifts is the product of the markings of the
completions. -/
@[simp]
theorem completionMarking_prod_tmul (hI : I.FG) (b : B ⧸ I) (x : (L.prod M).completion) :
    (L.prod M).completionMarking hI (b ⊗ₜ x) =
      (L.completionMarking hI (b ⊗ₜ (L.completionProdEquiv M x).1),
        M.completionMarking hI (b ⊗ₜ (L.completionProdEquiv M x).2)) := by
  have h₁ := AlgEquiv.reduceMap_eq_iff.1
    ((L.prod M).reduceMap_completionMap L hI (AlgHom.fst (B ⧸ I) D D')) b x
  have h₂ := AlgEquiv.reduceMap_eq_iff.1
    ((L.prod M).reduceMap_completionMap M hI (AlgHom.snd (B ⧸ I) D D')) b x
  rw [completionProdEquiv_apply L M hI, h₁, h₂, AlgHom.fst_apply, AlgHom.snd_apply]

/-- The map into the completion of a product which lifts `(g, g')` has as components the lifts of
`g` and `g'`. -/
@[simp]
theorem completionProdEquiv_completionMap_prod (hI : I.FG) (g : D'' →ₐ[B ⧸ I] D)
    (g' : D'' →ₐ[B ⧸ I] D') (x : N.completion) :
    L.completionProdEquiv M (N.completionMap (L.prod M) hI (g.prod g') x) =
      (N.completionMap L hI g x, N.completionMap M hI g' x) := by
  rw [completionProdEquiv_apply L M hI, completionMap_completionMap, completionMap_completionMap,
    AlgHom.fst_prod, AlgHom.snd_prod]

/-- The map of completions which lifts the exchange `D × D' → D' × D` of the factors is the exchange
of the factors of the product of completions. -/
theorem completionProdEquiv_completionMap_swap (hI : I.FG) (x : (L.prod M).completion) :
    M.completionProdEquiv L ((L.prod M).completionMap (M.prod L) hI
        ((AlgHom.snd (B ⧸ I) D D').prod (AlgHom.fst (B ⧸ I) D D')) x) =
      (L.completionProdEquiv M x).swap := by
  rw [completionProdEquiv_completionMap_prod, completionProdEquiv_apply L M hI, Prod.swap_prod_mk]

end Prod

section Away

variable {I : Ideal B} (a : B) (E D : Type*) [CommRing E] [Algebra B E] [IsLocalization.Away a E]
  [CommRing D] [Algebra (B ⧸ I) D] [IsLocalization.Away (Ideal.Quotient.mk I a) D]

/-- For `a : B`, a localization `E = B[1 / a]` is a marked étale deformation of any localization
`D = (B ⧸ I)[1 / a]`. -/
noncomputable abbrev away : EtaleDeformation I D :=
  haveI : Algebra.Etale B E := .of_isLocalizationAway a
  haveI : IsLocalization.Away (Ideal.Quotient.mk I a) ((B ⧸ I) ⊗[B] E) := by
    rw [← Ideal.Quotient.algebraMap_eq]
    infer_instance
  { carrier := E
    marking := IsLocalization.algEquiv (Submonoid.powers (Ideal.Quotient.mk I a)) _ _ }

/-- The marking of a localization, on the image of `B`. -/
theorem away_marking_tmul_algebraMap (b : B ⧸ I) (x : B) :
    (away a E D).marking (b ⊗ₜ algebraMap B E x) =
      algebraMap (B ⧸ I) D (b * Ideal.Quotient.mk I x) := by
  have h : b ⊗ₜ[B] algebraMap B E x = algebraMap (B ⧸ I) ((B ⧸ I) ⊗[B] E)
      (b * Ideal.Quotient.mk I x) := by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
      ← Ideal.Quotient.algebraMap_eq, ← Algebra.commutes, ← Algebra.smul_def,
      TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
  rw [h, AlgEquiv.commutes]

end Away

end TauCeti.EtaleDeformation
