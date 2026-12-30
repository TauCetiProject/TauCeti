/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactInduction.Comparison
public import TauCeti.RepresentationTheory.Smooth.Dual.CompactInduction
public import TauCeti.RepresentationTheory.Smooth.Dual.Functor
public import TauCeti.RepresentationTheory.Smooth.Twist

/-!
# The smooth dual of an induced representation

Let `H` be a closed subgroup of a locally profinite group `G` such that `G ⧸ H` is compact, and
suppose that `G` has a compact open subgroup of pro-order invertible in the coefficient ring `A`.
Then compact induction from `H` to `G` is smooth induction, so the duality theorem for compact
induction (`Representation.smoothDualCompactInductionEquiv`) becomes a natural isomorphism

`(Ind_H^G σ)^∨ ≅ Ind_H^G (σ^∨ ⊗ δ_H / δ_G)`

for the smooth induction functor. The associated pairing of `φ` in the right-hand side with a vector
`f` of `Ind_H^G σ` is a sum of the values `φ(g)(f(g))` over representatives `g` of `H \ G / K`,
weighted by volumes, for a small compact open subgroup `K`.

## Main definitions

* `TauCeti.SmoothRep.smoothDualCIndIso`, `TauCeti.SmoothRep.cIndCompSmoothDualIso`: the isomorphism
  `(c-Ind_H^G σ)^∨ ≅ Ind_H^G (σ^∨ ⊗ δ_H / δ_G)`, for any closed subgroup `H`, for one representation
  and as an isomorphism of functors.
* `TauCeti.SmoothRep.smoothDualIndIso`, `TauCeti.SmoothRep.indCompSmoothDualIso`: likewise for
  `(Ind_H^G σ)^∨` if `G ⧸ H` is compact.

## Main results

* `TauCeti.SmoothRep.smoothDualIndIso_hom`, `TauCeti.SmoothRep.smoothDualIndIso_inv`: the comparison
  of `smoothDualIndIso` with `smoothDualCIndIso`.
* `TauCeti.SmoothRep.smoothDualIndIso_hom_hom_hom_apply_val_val_val`: the function attached to a
  smooth linear form.
* `TauCeti.SmoothRep.smoothDualIndIso_inv_hom_hom_apply_val`: the pairing.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), Theorem 2.4.2.
* C. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, §3.5.
-/

public section

open CategoryTheory Representation TauCeti.HaarMeasureWithValues TopologicalSpace
open scoped Pointwise

namespace TauCeti.SmoothRep

universe w u v

variable {A : Type u} {G : Type v} [CommRing A] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [TotallyDisconnectedSpace G] {H : Subgroup G}
  {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G)) (hA : HasUnitProOrder A U₀)
  (hH : IsClosed (H : Set G))

/-- **The smooth dual of a compactly induced representation**: the smooth dual of `c-Ind_H^G V` is
`Ind_H^G (V^∨ ⊗ δ_H / δ_G)`. This is `Representation.smoothDualCompactInductionEquiv` as an
isomorphism in the smooth category. -/
noncomputable def smoothDualCIndIso (V : SmoothRep.{max u v w} A H) :
    smoothDualObj.{max v w} ((cIndFunctor.{u, v, max u w} A H).obj V) ≅
      (indFunctor.{u, v, max u w} A H).obj ((twist (relativeModulus A hU₀ hA hH)
        (isSmoothCharacter_relativeModulus hU₀ hA hH)).obj (smoothDualObj.{max v w} V)) :=
  mkIso (smoothDualCompactInductionEquiv V.obj.ρ hU₀ hA hH).toLinearEquiv
    (smoothDualCompactInductionEquiv V.obj.ρ hU₀ hA hH).toIntertwiningMap.isIntertwining'

/-- The isomorphism `smoothDualCIndIso` is `Representation.smoothDualCompactInductionEquiv`. -/
theorem smoothDualCIndIso_hom_hom_hom_apply (V : SmoothRep.{max u v w} A H)
    (l : (smoothDualObj.{max v w} ((cIndFunctor.{u, v, max u w} A H).obj V)).obj) :
    (smoothDualCIndIso.{w} hU₀ hA hH V).hom.hom.hom l =
      smoothDualCompactInductionEquiv V.obj.ρ hU₀ hA hH l :=
  (rfl)

/-- The inverse of `smoothDualCIndIso` is the inverse of
`Representation.smoothDualCompactInductionEquiv`. -/
theorem smoothDualCIndIso_inv_hom_hom_apply (V : SmoothRep.{max u v w} A H)
    (φ : ((indFunctor.{u, v, max u w} A H).obj ((twist (relativeModulus A hU₀ hA hH)
        (isSmoothCharacter_relativeModulus hU₀ hA hH)).obj (smoothDualObj.{max v w} V))).obj) :
    (smoothDualCIndIso.{w} hU₀ hA hH V).inv.hom.hom φ =
      (smoothDualCompactInductionEquiv V.obj.ρ hU₀ hA hH).symm φ :=
  (rfl)

/-- **The isomorphism `(c-Ind_H^G V)^∨ ≅ Ind_H^G (V^∨ ⊗ δ_H / δ_G)` is natural in `V`.** -/
@[reassoc]
theorem smoothDualObjMap_cIndFunctor_comp_smoothDualCIndIso_hom
    {V W : SmoothRep.{max u v w} A H} (t : V ⟶ W) :
    smoothDualObjMap.{max v w} ((cIndFunctor.{u, v, max u w} A H).map t) ≫
        (smoothDualCIndIso.{w} hU₀ hA hH V).hom =
      (smoothDualCIndIso.{w} hU₀ hA hH W).hom ≫ (indFunctor.{u, v, max u w} A H).map
        ((twist (relativeModulus A hU₀ hA hH) (isSmoothCharacter_relativeModulus hU₀ hA hH)).map
          (smoothDualObjMap.{max v w} t)) := by
  refine hom_ext_apply fun l ↦ indFunctor_obj_ext.{u, v, max u w} fun g ↦ ?_
  rw [ObjectProperty.FullSubcategory.comp_hom, Rep.hom_comp, IntertwiningMap.comp_apply,
    ObjectProperty.FullSubcategory.comp_hom, Rep.hom_comp, IntertwiningMap.comp_apply]
  -- Both functors on the right act on values by the transpose of `t`.
  rw [indFunctor_map_hom_hom_apply_val_val.{u, v, max u w}, twist_map_hom_hom_apply,
    smoothDualCIndIso_hom_hom_hom_apply, smoothDualCIndIso_hom_hom_hom_apply]
  exact smoothDualCompactInductionEquiv_smoothDualMap V.obj.ρ hU₀ hA hH t.hom.hom l g

/-- **The smooth dual exchanges compact and smooth induction**, up to the relative modulus: the
isomorphisms `(c-Ind_H^G V)^∨ ≅ Ind_H^G (V^∨ ⊗ δ_H / δ_G)` as an isomorphism of contravariant
functors of `V`. -/
noncomputable def cIndCompSmoothDualIso :
    cIndFunctor.{u, v, max u w} A H ⋙ smoothDualFunctor.{max v w} A G ≅
      smoothDualFunctor.{max v w} A H ⋙ (twist (relativeModulus A hU₀ hA hH)
        (isSmoothCharacter_relativeModulus hU₀ hA hH) ⋙ indFunctor.{u, v, max u w} A H).op :=
  compSmoothDualFunctorIso.{max v w} (smoothDualCIndIso.{w} hU₀ hA hH)
    (smoothDualObjMap_cIndFunctor_comp_smoothDualCIndIso_hom.{w} hU₀ hA hH)

/-- The components of `cIndCompSmoothDualIso` are the inverses of `smoothDualCIndIso`. -/
@[simp]
theorem cIndCompSmoothDualIso_hom_app (V : SmoothRep.{max u v w} A H) :
    (cIndCompSmoothDualIso.{w} hU₀ hA hH).hom.app V = (smoothDualCIndIso.{w} hU₀ hA hH V).inv.op :=
  compSmoothDualFunctorIso_hom_app.{max v w} _ _ V

/-- The components of the inverse of `cIndCompSmoothDualIso` are given by `smoothDualCIndIso`. -/
@[simp]
theorem cIndCompSmoothDualIso_inv_app (V : SmoothRep.{max u v w} A H) :
    (cIndCompSmoothDualIso.{w} hU₀ hA hH).inv.app V = (smoothDualCIndIso.{w} hU₀ hA hH V).hom.op :=
  compSmoothDualFunctorIso_inv_app.{max v w} _ _ V

variable [CompactSpace (G ⧸ H)]

/-- **The smooth dual of an induced representation.** If `G ⧸ H` is compact, the smooth dual of
`Ind_H^G V` is `Ind_H^G (V^∨ ⊗ δ_H / δ_G)`, where `δ_H / δ_G` is the relative modulus. -/
noncomputable def smoothDualIndIso (V : SmoothRep.{max u v w} A H) :
    smoothDualObj.{max v w} ((indFunctor.{u, v, max u w} A H).obj V) ≅
      (indFunctor.{u, v, max u w} A H).obj ((twist (relativeModulus A hU₀ hA hH)
        (isSmoothCharacter_relativeModulus hU₀ hA hH)).obj (smoothDualObj.{max v w} V)) :=
  ((smoothDualFunctor.{max v w} A G).mapIso
      (cIndFunctorIsoIndFunctor.{max u w, u, v}.app V)).unop ≪≫
    smoothDualCIndIso.{w} hU₀ hA hH V

/-- The isomorphism `smoothDualIndIso` is the transpose of `c-Ind V ≅ Ind V` followed by the
duality for compact induction. -/
theorem smoothDualIndIso_hom (V : SmoothRep.{max u v w} A H) :
    (smoothDualIndIso.{w} hU₀ hA hH V).hom =
      smoothDualObjMap.{max v w} (cIndFunctorIsoIndFunctor.{max u w, u, v}.hom.app V) ≫
        (smoothDualCIndIso.{w} hU₀ hA hH V).hom := by
  rw [smoothDualIndIso, Iso.trans_hom, Iso.unop_hom, Functor.mapIso_hom, Iso.app_hom,
    Quiver.Hom.unop_op]

/-- The inverse of `smoothDualIndIso` is the inverse of the duality for compact induction followed
by the transpose of `Ind V ≅ c-Ind V`. -/
theorem smoothDualIndIso_inv (V : SmoothRep.{max u v w} A H) :
    (smoothDualIndIso.{w} hU₀ hA hH V).inv =
      (smoothDualCIndIso.{w} hU₀ hA hH V).inv ≫
        smoothDualObjMap.{max v w} (cIndFunctorIsoIndFunctor.{max u w, u, v}.inv.app V) := by
  rw [smoothDualIndIso, Iso.trans_inv, Iso.unop_inv, Functor.mapIso_inv, Iso.app_inv,
    Quiver.Hom.unop_op]

/-- The isomorphism `smoothDualIndIso` is `Representation.smoothDualCompactInductionEquiv`, applied
to the restriction of a linear form along `c-Ind V ≅ Ind V`. -/
theorem smoothDualIndIso_hom_hom_hom_apply (V : SmoothRep.{max u v w} A H)
    (l : (smoothDualObj.{max v w} ((indFunctor.{u, v, max u w} A H).obj V)).obj) :
    (smoothDualIndIso.{w} hU₀ hA hH V).hom.hom.hom l =
      smoothDualCompactInductionEquiv V.obj.ρ hU₀ hA hH
        ((smoothDualObjMap.{max v w}
          (cIndFunctorIsoIndFunctor.{max u w, u, v}.hom.app V)).hom.hom l) := by
  rw [smoothDualIndIso_hom, ObjectProperty.FullSubcategory.comp_hom, Rep.hom_comp,
    IntertwiningMap.comp_apply, smoothDualCIndIso_hom_hom_hom_apply]

/-- The inverse of `smoothDualIndIso` is the inverse of
`Representation.smoothDualCompactInductionEquiv`, followed by the transpose of `Ind V ≅ c-Ind V`. -/
theorem smoothDualIndIso_inv_hom_hom_apply (V : SmoothRep.{max u v w} A H)
    (φ : ((indFunctor.{u, v, max u w} A H).obj ((twist (relativeModulus A hU₀ hA hH)
        (isSmoothCharacter_relativeModulus hU₀ hA hH)).obj (smoothDualObj.{max v w} V))).obj) :
    (smoothDualIndIso.{w} hU₀ hA hH V).inv.hom.hom φ =
      (smoothDualObjMap.{max v w} (cIndFunctorIsoIndFunctor.{max u w, u, v}.inv.app V)).hom.hom
        ((smoothDualCompactInductionEquiv V.obj.ρ hU₀ hA hH).symm φ) := by
  rw [smoothDualIndIso_inv, ObjectProperty.FullSubcategory.comp_hom, Rep.hom_comp,
    IntertwiningMap.comp_apply, smoothDualCIndIso_inv_hom_hom_apply]

/-- **The function attached to a linear form.** Let `K` be a compact open subgroup of invertible
pro-order that fixes the smooth linear form `l` on `Ind_H^G V`. The value at `g` of the function
attached to `l` is the linear form `v ↦ μ_G(g K g⁻¹)⁻¹ l(∫_H 1_{gK}(h⁻¹ ·) h v dh)`, for the Haar
measures of `G` and `H` normalised on `U₀` and `U₀ ∩ H`. -/
theorem smoothDualIndIso_hom_hom_hom_apply_val_val_val (V : SmoothRep.{max u v w} A H)
    {K : OpenSubgroup G} (hK : IsCompact (K : Set G)) (hKA : HasUnitProOrder A K)
    (l : (smoothDualObj.{max v w} ((indFunctor.{u, v, max u w} A H).obj V)).obj)
    (hl : ∀ k ∈ K, ∀ f, l.val (((indFunctor.{u, v, max u w} A H).obj V).obj.ρ k f) = l.val f)
    (g : G) (v : V.obj) :
    (((smoothDualIndIso.{w} hU₀ hA hH V).hom.hom.hom l).val.val g).val v =
      ((rightTranslationCharacter A hU₀ hA g : A) *
        Ring.inverse (normalized A U₀ hU₀ hA (K.toCompactOpens hK))) *
          l.val ((cIndFunctorIsoIndFunctor.{max u w, u, v}.hom.app V).hom.hom
            (averageToCompactInduction V.obj.ρ hH
              (normalized A (U₀.comap H.subtype continuous_subtypeVal)
                (OpenSubgroup.isCompact_comap_subtype hU₀ hH) (hA.comap_subtype hU₀ H))
              (g • K.toCompactOpens hK) v)) := by
  let ι := cIndFunctorIsoIndFunctor.{max u w, u, v}.hom.app V
  -- The restriction of `l` along `ι : c-Ind V ≅ Ind V` is the linear form `l ∘ ι`.
  have hι := smoothDualObjMap_hom_hom_apply_val_apply.{max v w} ι l
  rw [smoothDualIndIso_hom_hom_hom_apply]
  refine (smoothDualCompactInductionEquiv_apply V.obj.ρ hU₀ hA hH hK hKA _ (fun k hk f ↦ ?_) g
    v).trans (congrArg _ (hι _))
  rw [hι, hι]
  exact (congrArg l.val (IntertwiningMap.isIntertwining _ _ ι.hom.hom k f)).trans (hl k hk _)

/-- **The pairing of `Ind_H^G (V^∨ ⊗ δ_H / δ_G)` with `Ind_H^G V`.** Let `K` be a compact open
subgroup of invertible pro-order that fixes `φ` and `f`, let `c q` represent the double coset
`q ∈ H \ G / K`, and let `W q = H ∩ c q K (c q)⁻¹`. The linear form attached to `φ` takes at `f` the
value `∑_q μ_G(c q K (c q)⁻¹) μ_H(W q)⁻¹ φ(c q)(f(c q))`, for the Haar measures of `G` and `H`
normalised on `U₀` and `U₀ ∩ H`. -/
theorem smoothDualIndIso_inv_hom_hom_apply_val (V : SmoothRep.{max u v w} A H)
    {K : OpenSubgroup G} (hK : IsCompact (K : Set G)) (hKA : HasUnitProOrder A K)
    {c : DoubleCoset.Quotient (H : Set G) (K : Subgroup G) → G}
    (hc : ∀ q, DoubleCoset.mk H (K : Subgroup G) (c q) = q)
    (φ : ((indFunctor.{u, v, max u w} A H).obj ((twist (relativeModulus A hU₀ hA hH)
      (isSmoothCharacter_relativeModulus hU₀ hA hH)).obj (smoothDualObj.{max v w} V))).obj)
    (hφ : ∀ k ∈ K, ∀ g, φ.val.val (g * k) = φ.val.val g)
    (f : ((indFunctor.{u, v, max u w} A H).obj V).obj)
    (hf : ∀ k ∈ K, ∀ g, f.val.val (g * k) = f.val.val g) :
    ((smoothDualIndIso.{w} hU₀ hA hH V).inv.hom.hom φ).val f =
      ∑ᶠ q, normalized A U₀ hU₀ hA (K.toCompactOpens hK) *
        ((rightTranslationCharacter A hU₀ hA (c q))⁻¹ : Aˣ) *
          Ring.inverse (normalized A (U₀.comap H.subtype continuous_subtypeVal)
            (OpenSubgroup.isCompact_comap_subtype hU₀ hH) (hA.comap_subtype hU₀ H)
            (CompactOpens.subgroupInvTransporter hH (c q • K.toCompactOpens hK) (c q))) *
              (φ.val.val (c q)).val (f.val.val (c q)) := by
  let ι := cIndFunctorIsoIndFunctor.{max u w, u, v}.inv.app V
  -- The isomorphism `ι : Ind V ≅ c-Ind V` does not change functions.
  have hι (g : G) : (ι.hom.hom f).val.val g = f.val.val g :=
    cIndFunctorIsoIndFunctor_inv_app_apply.{max u w, u, v} V f g
  rw [smoothDualIndIso_inv_hom_hom_apply]
  refine (smoothDualObjMap_hom_hom_apply_val_apply.{max v w} ι _ f).trans
    ((smoothDualCompactInductionEquiv_symm_apply V.obj.ρ hU₀ hA hH hK hKA hc φ hφ (ι.hom.hom f)
      fun k hk g ↦ by rw [hι, hι, hf k hk g]).trans (finsum_congr fun q ↦ ?_))
  rw [hι]

/-- **The isomorphism `(Ind_H^G V)^∨ ≅ Ind_H^G (V^∨ ⊗ δ_H / δ_G)` is natural in `V`.** -/
@[reassoc]
theorem smoothDualObjMap_indFunctor_comp_smoothDualIndIso_hom {V W : SmoothRep.{max u v w} A H}
    (t : V ⟶ W) :
    smoothDualObjMap.{max v w} ((indFunctor.{u, v, max u w} A H).map t) ≫
        (smoothDualIndIso.{w} hU₀ hA hH V).hom =
      (smoothDualIndIso.{w} hU₀ hA hH W).hom ≫ (indFunctor.{u, v, max u w} A H).map
        ((twist (relativeModulus A hU₀ hA hH) (isSmoothCharacter_relativeModulus hU₀ hA hH)).map
          (smoothDualObjMap.{max v w} t)) := by
  let ι := cIndFunctorIsoIndFunctor.{max u w, u, v} (A := A) (H := H)
  have hι : smoothDualObjMap.{max v w} ((indFunctor.{u, v, max u w} A H).map t) ≫
      smoothDualObjMap.{max v w} (ι.hom.app V) = smoothDualObjMap.{max v w} (ι.hom.app W) ≫
        smoothDualObjMap.{max v w} ((cIndFunctor.{u, v, max u w} A H).map t) := by
    rw [← smoothDualObjMap_comp.{max v w}, ← smoothDualObjMap_comp.{max v w}, ι.hom.naturality]
  rw [smoothDualIndIso_hom, smoothDualIndIso_hom]
  exact ((CommSq.mk hι).vert_comp
    ⟨smoothDualObjMap_cIndFunctor_comp_smoothDualCIndIso_hom.{w} hU₀ hA hH t⟩).w

/-- **The smooth dual commutes with induction**, up to the relative modulus: the isomorphisms
`(Ind_H^G V)^∨ ≅ Ind_H^G (V^∨ ⊗ δ_H / δ_G)` as an isomorphism of contravariant functors of `V`. -/
noncomputable def indCompSmoothDualIso :
    indFunctor.{u, v, max u w} A H ⋙ smoothDualFunctor.{max v w} A G ≅
      smoothDualFunctor.{max v w} A H ⋙ (twist (relativeModulus A hU₀ hA hH)
        (isSmoothCharacter_relativeModulus hU₀ hA hH) ⋙ indFunctor.{u, v, max u w} A H).op :=
  compSmoothDualFunctorIso.{max v w} (smoothDualIndIso.{w} hU₀ hA hH)
    (smoothDualObjMap_indFunctor_comp_smoothDualIndIso_hom.{w} hU₀ hA hH)

/-- The components of `indCompSmoothDualIso` are the inverses of `smoothDualIndIso`. -/
@[simp]
theorem indCompSmoothDualIso_hom_app (V : SmoothRep.{max u v w} A H) :
    (indCompSmoothDualIso.{w} hU₀ hA hH).hom.app V = (smoothDualIndIso.{w} hU₀ hA hH V).inv.op :=
  compSmoothDualFunctorIso_hom_app.{max v w} _ _ V

/-- The components of the inverse of `indCompSmoothDualIso` are given by `smoothDualIndIso`. -/
@[simp]
theorem indCompSmoothDualIso_inv_app (V : SmoothRep.{max u v w} A H) :
    (indCompSmoothDualIso.{w} hU₀ hA hH).inv.app V = (smoothDualIndIso.{w} hU₀ hA hH V).hom.op :=
  compSmoothDualFunctorIso_inv_app.{max v w} _ _ V

end TauCeti.SmoothRep
