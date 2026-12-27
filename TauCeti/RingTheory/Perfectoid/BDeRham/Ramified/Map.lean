/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.Ramified.Basic

import TauCeti.RingTheory.Perfectoid.PreTilt.Twisted.Uniqueness


/-!
# Functoriality of the completed local period ring

An `O`-algebra map `g : R → S` induces a map `W_π(R^(♭,Q)) → W_π(S^(♭,Q'))` for any two polynomials
`Q, Q' ≡ X ^ q` modulo `π`, and this map is compatible with the Fontaine maps `θ_Q` and `θ_{Q'}`. So
it carries the ideal of the untilt `R` into that of `S`, and it induces a map of the completed local
period rings, over the map `R[1/π] → S[1/π]`. Allowing `Q' ≠ Q` shows that `B_dR⁺` does not depend
on `Q`: take `g` to be the identity in `TauCeti.RamifiedWittVector.bDeRhamPlusMapEquiv`.

If `R` and `S` are integral perfectoid, the ideal of the untilt `R` generates that of `S`. So a
local equation of the untilt stays one after base change, and the map extends to `B_dR`.

## Main definitions

* `TauCeti.RamifiedWittVector.mapAway`: the map `W_π(R^(♭,Q))[1/π] → W_π(S^(♭,Q'))[1/π]`.
* `TauCeti.RamifiedWittVector.bDeRhamPlusMap`: the map of completed local period rings.
* `TauCeti.RamifiedWittVector.bDeRhamPlusMapEquiv`: the isomorphism induced by an isomorphism.
* `TauCeti.RamifiedWittVector.bDeRhamMap`, `TauCeti.RamifiedWittVector.bDeRhamMapEquiv`: the map of
  rings `B_dR`, for integral perfectoid rings, and the isomorphism induced by an isomorphism.

## Main results

* `TauCeti.RamifiedWittVector.fontaineThetaBDeRhamPlus_bDeRhamPlusMap`: naturality of Fontaine's
  map.
* `TauCeti.RamifiedWittVector.map_bDeRhamPlusIdeal`: for integral perfectoid rings, the ideal of the
  untilt commutes with base change.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge `p`-adique*,
  Astérisque 406 (2018), §2.
* The `p`-typical analogue is `TauCeti.RingTheory.Perfectoid.BDeRham.Map`.
-/

public section

namespace TauCeti.RamifiedWittVector

open _root_.IsLocalRing Polynomial Perfectoid TwistedPreTilt

variable {O : Type*} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)] (π : O)
  [Fact (maximalIdeal O = Ideal.span {π})] [Fact (π ∈ nonZeroDivisors O)]
  {R S U : Type*} [CommRing R] [Algebra O R] [CommRing S] [Algebra O S] [CommRing U] [Algebra O U]
  (p f : ℕ) [Fact p.Prime] [Fact (Nat.card (ResidueField O) = p ^ f)] [Fact (f ≠ 0)]
  [CharP (R ⧸ Ideal.span {algebraMap O R π}) p] [IsAdicComplete (Ideal.span {algebraMap O R π}) R]
  [CharP (S ⧸ Ideal.span {algebraMap O S π}) p] [IsAdicComplete (Ideal.span {algebraMap O S π}) S]
  [CharP (U ⧸ Ideal.span {algebraMap O U π}) p] [IsAdicComplete (Ideal.span {algebraMap O U π}) U]
  (Q Q' Q'' : O[X])
  [Fact (Q.map (Ideal.Quotient.mk (Ideal.span {π})) = X ^ Nat.card (ResidueField O))]
  [Fact (Q'.map (Ideal.Quotient.mk (Ideal.span {π})) = X ^ Nat.card (ResidueField O))]
  [Fact (Q''.map (Ideal.Quotient.mk (Ideal.span {π})) = X ^ Nat.card (ResidueField O))]

local notation "T[" A ", " P "]" =>
  TwistedPreTilt (Ideal.span {algebraMap O A π}) p f (Polynomial.map (algebraMap O A) P)
local notation "W[" A ", " P "]" => RamifiedWittVector π T[A, P]
local notation "L[" A ", " P "]" => Localization.Away (algebraMap O W[A, P] π)

/-- The map `W_π(R^(♭,Q))[1/π] → W_π(S^(♭,Q'))[1/π]` induced by an `O`-algebra map `g : R → S`. -/
noncomputable def mapAway (g : R →ₐ[O] S) : L[R, Q] →ₐ[O] L[S, Q'] :=
  let φ : W[R, Q] →ₐ[O] W[S, Q'] := map (mapOfResidueField g)
  have : IsLocalization.Away (φ (algebraMap O W[R, Q] π)) L[S, Q'] := by
    rw [AlgHom.commutes]
    infer_instance
  IsLocalization.Away.mapₐ L[R, Q] L[S, Q'] φ (algebraMap O W[R, Q] π)

/-- `mapAway` extends the map `W_π(R^(♭,Q)) → W_π(S^(♭,Q'))`. -/
@[simp]
theorem mapAway_algebraMap (g : R →ₐ[O] S) (x : W[R, Q]) :
    mapAway π p f Q Q' g (algebraMap W[R, Q] L[R, Q] x) =
      algebraMap W[S, Q'] L[S, Q'] (map (mapOfResidueField g : T[R, Q] →ₐ[O] T[S, Q']) x) := by
  simp [mapAway, IsLocalization.Away.map]

/-- The identity induces the identity. -/
@[simp]
theorem mapAway_id : mapAway π p f Q Q (AlgHom.id O R) = AlgHom.id O L[R, Q] :=
  IsLocalization.algHom_ext (.powers (algebraMap O W[R, Q] π)) <| AlgHom.ext fun x ↦ by
    simp [Algebra.algHom]

/-- `mapAway` respects composition. -/
theorem mapAway_comp (h : S →ₐ[O] U) (g : R →ₐ[O] S) :
    mapAway π p f Q Q'' (h.comp g) =
      (mapAway π p f Q' Q'' h).comp (mapAway π p f Q Q' g) :=
  IsLocalization.algHom_ext (.powers (algebraMap O W[R, Q] π)) <| AlgHom.ext fun x ↦ by
    simp [Algebra.algHom, mapOfResidueField_comp (P' := Q'.map (algebraMap O S)) h g]

/-- The ideal of the untilt `R` is carried into the ideal of the untilt `S`. -/
theorem untiltIdeal_le_comap_mapAway (g : R →ₐ[O] S) :
    untiltIdeal π R p f Q ≤ (untiltIdeal π S p f Q').comap (mapAway π p f Q Q' g) := by
  rw [untiltIdeal_def, Ideal.map_le_iff_le_comap]
  intro x hx
  rw [Ideal.mem_comap, Ideal.mem_comap, RingHom.coe_coe, mapAway_algebraMap, untiltIdeal_def]
  rw [RingHom.mem_ker, RingHom.coe_coe] at hx
  refine Ideal.mem_map_of_mem _ ?_
  rw [RingHom.mem_ker, RingHom.coe_coe, fontaineTheta_map_mapOfResidueField, hx, map_zero]

/-- **Functoriality of `B_dR⁺`**: the map induced by an `O`-algebra map `g : R → S`, for any two
polynomials `Q, Q' ≡ X ^ q` modulo `π`. -/
noncomputable def bDeRhamPlusMap (g : R →ₐ[O] S) :
    BDeRhamPlus π R p f Q →ₐ[O] BDeRhamPlus π S p f Q' :=
  AdicCompletion.mapₐ (mapAway π p f Q Q' g) (untiltIdeal_le_comap_mapAway π p f Q Q' g)

/-- `bDeRhamPlusMap` extends `mapAway`. -/
@[simp]
theorem bDeRhamPlusMap_algebraMap_away (g : R →ₐ[O] S) (x : L[R, Q]) :
    bDeRhamPlusMap π p f Q Q' g (algebraMap _ (BDeRhamPlus π R p f Q) x) =
      algebraMap _ (BDeRhamPlus π S p f Q') (mapAway π p f Q Q' g x) :=
  AdicCompletion.mapₐ_of _ _ x

/-- `bDeRhamPlusMap` extends the map `W_π(R^(♭,Q)) → W_π(S^(♭,Q'))`. -/
@[simp]
theorem bDeRhamPlusMap_algebraMap (g : R →ₐ[O] S) (x : W[R, Q]) :
    bDeRhamPlusMap π p f Q Q' g (algebraMap _ (BDeRhamPlus π R p f Q) x) =
      algebraMap _ (BDeRhamPlus π S p f Q')
        (map (mapOfResidueField g : T[R, Q] →ₐ[O] T[S, Q']) x) := by
  rw [IsScalarTower.algebraMap_apply W[R, Q] L[R, Q], bDeRhamPlusMap_algebraMap_away,
    mapAway_algebraMap, ← IsScalarTower.algebraMap_apply]

/-- The identity induces the identity of `B_dR⁺`. -/
@[simp]
theorem bDeRhamPlusMap_id :
    bDeRhamPlusMap π p f Q Q (AlgHom.id O R) = AlgHom.id O (BDeRhamPlus π R p f Q) :=
  AlgHom.ext fun x ↦ (AdicCompletion.mapₐ_congr (f₂ := AlgHom.id O L[R, Q])
    (hf₂ := Ideal.comap_id _ |>.ge) (fun y ↦ by rw [mapAway_id]) x).trans
      congr($(AdicCompletion.mapₐ_id _) x)

/-- `bDeRhamPlusMap` respects composition, for any choice of polynomials. -/
theorem bDeRhamPlusMap_comp (h : S →ₐ[O] U) (g : R →ₐ[O] S) :
    bDeRhamPlusMap π p f Q Q'' (h.comp g) =
      (bDeRhamPlusMap π p f Q' Q'' h).comp (bDeRhamPlusMap π p f Q Q' g) :=
  AlgHom.ext fun x ↦ (AdicCompletion.mapₐ_congr
    (fun y ↦ by rw [mapAway_comp π p f Q Q' Q'']) x).trans
      (AdicCompletion.mapₐ_mapₐ _ _ _ _ x).symm

section Theta

variable {C D : Type*} [CommRing C] [Algebra O C] [Algebra R C] [IsScalarTower O R C]
  [IsLocalization.Away (algebraMap O R π) C] [CommRing D] [Algebra O D] [Algebra S D]
  [IsScalarTower O S D] [IsLocalization.Away (algebraMap O S π) D]

/-- **Naturality of Fontaine's map after inverting `π`.** -/
theorem fontaineThetaAway_mapAway (g : R →ₐ[O] S) (h : C →+* D)
    (hgh : ∀ r, h (algebraMap R C r) = algebraMap S D (g r)) (x : L[R, Q]) :
    fontaineThetaAway π S p f Q' D (mapAway π p f Q Q' g x) =
      h (fontaineThetaAway π R p f Q C x) := by
  have key : (fontaineThetaAway π S p f Q' D : L[S, Q'] →+* D).comp
      (mapAway π p f Q Q' g : L[R, Q] →+* L[S, Q']) =
        h.comp (fontaineThetaAway π R p f Q C : L[R, Q] →+* C) :=
    IsLocalization.ringHom_ext (.powers (algebraMap O W[R, Q] π)) <| RingHom.ext fun y ↦ by
      simp [hgh]
  exact congr($key x)

/-- **Naturality of Fontaine's map on `B_dR⁺`**: over a map `h : R[1/π] → S[1/π]` extending `g`,
the map induced by `g` intertwines Fontaine's maps. -/
theorem fontaineThetaBDeRhamPlus_bDeRhamPlusMap (g : R →ₐ[O] S) (h : C →+* D)
    (hgh : ∀ r, h (algebraMap R C r) = algebraMap S D (g r)) (x : BDeRhamPlus π R p f Q) :
    fontaineThetaBDeRhamPlus π S p f Q' D (bDeRhamPlusMap π p f Q Q' g x) =
      h (fontaineThetaBDeRhamPlus π R p f Q C x) := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalOneₐ (untiltIdeal π R p f Q) x)
  rw [fontaineThetaBDeRhamPlus_eq_of_evalOneₐ π R p f Q C hy.symm,
    ← fontaineThetaAway_mapAway π p f Q Q' g h hgh]
  refine fontaineThetaBDeRhamPlus_eq_of_evalOneₐ π S p f Q' D ?_
  rw [bDeRhamPlusMap, AdicCompletion.evalOneₐ_mapₐ, ← hy, Ideal.quotientMap_mk, RingHom.coe_coe]

end Theta

/-- **`B_dR⁺` is an invariant of `R`**: an isomorphism `R ≃ S` of `O`-algebras induces an
isomorphism of `B_dR⁺`, for any two polynomials. For the identity of `R`, this says that `B_dR⁺`
does not depend on `Q`. -/
noncomputable def bDeRhamPlusMapEquiv (e : R ≃ₐ[O] S) :
    BDeRhamPlus π R p f Q ≃ₐ[O] BDeRhamPlus π S p f Q' :=
  AlgEquiv.ofAlgHom (bDeRhamPlusMap π p f Q Q' e) (bDeRhamPlusMap π p f Q' Q e.symm)
    (by rw [← bDeRhamPlusMap_comp, AlgEquiv.comp_symm, bDeRhamPlusMap_id])
    (by rw [← bDeRhamPlusMap_comp, AlgEquiv.symm_comp, bDeRhamPlusMap_id])

/-- `bDeRhamPlusMapEquiv` is the map induced by the isomorphism. -/
@[simp]
theorem bDeRhamPlusMapEquiv_apply (e : R ≃ₐ[O] S) (x : BDeRhamPlus π R p f Q) :
    bDeRhamPlusMapEquiv π p f Q Q' e x = bDeRhamPlusMap π p f Q Q' (e : R →ₐ[O] S) x := (rfl)

/-- The inverse of `bDeRhamPlusMapEquiv` is induced by the inverse isomorphism. -/
@[simp]
theorem bDeRhamPlusMapEquiv_symm (e : R ≃ₐ[O] S) :
    (bDeRhamPlusMapEquiv π p f Q Q' e).symm = bDeRhamPlusMapEquiv π p f Q' Q e.symm := (rfl)

section IntegralPerfectoid

variable [IsIntegralPerfectoid p R] [IsIntegralPerfectoid p S] [IsIntegralPerfectoid p U]

/-- **The untilt commutes with base change**: for a map `g : R → S` of integral perfectoid rings,
the ideal of the untilt `S` in `B_dR⁺` is generated by the image of the ideal of the untilt `R`. -/
@[simp]
theorem map_bDeRhamPlusIdeal (g : R →ₐ[O] S) :
    (bDeRhamPlusIdeal π R p f Q).map (bDeRhamPlusMap π p f Q Q' g) =
      bDeRhamPlusIdeal π S p f Q' := by
  obtain ⟨ξ, -, hξ⟩ := exists_isDistinguished_ker_fontaineTheta_eq_span (O := O) (π := π) (R := R)
    (p := p) (f := f) (Q := Q)
  have hξ' := map_ker_fontaineTheta (Q' := Q') (Q := Q) (π := π) (p := p) (f := f) g
  rw [hξ, Ideal.map_span, Set.image_singleton] at hξ'
  rw [bDeRhamPlusIdeal_eq_span π R p f Q hξ, bDeRhamPlusIdeal_eq_span π S p f Q' hξ'.symm,
    Ideal.map_span, Set.image_singleton, RingHom.coe_coe, bDeRhamPlusMap_algebraMap,
    RingHom.coe_coe]

/-- The map induced by `g` carries generators of the ideal of the untilt to generators. -/
theorem bDeRhamPlusIdeal_eq_span_bDeRhamPlusMap (g : R →ₐ[O] S) {t : BDeRhamPlus π R p f Q}
    (ht : bDeRhamPlusIdeal π R p f Q = Ideal.span {t}) :
    bDeRhamPlusIdeal π S p f Q' = Ideal.span {bDeRhamPlusMap π p f Q Q' g t} := by
  rw [← map_bDeRhamPlusIdeal π p f Q Q' g, ht, Ideal.map_span, Set.image_singleton,
    RingHom.coe_coe]

/-- The map induced by `g` carries the elements inverted in `B_dR` of `R` to those inverted in
`B_dR` of `S`. -/
theorem bDeRhamSubmonoid_le_comap_bDeRhamPlusMap (g : R →ₐ[O] S) :
    bDeRhamSubmonoid π R p f Q ≤
      (bDeRhamSubmonoid π S p f Q').comap (bDeRhamPlusMap π p f Q Q' g) := by
  rw [bDeRhamSubmonoid_def, Submonoid.closure_le]
  intro t ht
  rw [bDeRhamSubmonoid_def]
  exact Submonoid.subset_closure (bDeRhamPlusIdeal_eq_span_bDeRhamPlusMap π p f Q Q' g ht)

/-- **Functoriality of `B_dR`** for maps of integral perfectoid rings. -/
noncomputable def bDeRhamMap (g : R →ₐ[O] S) : BDeRham π R p f Q →ₐ[O] BDeRham π S p f Q' :=
  IsLocalization.liftAlgHom (M := bDeRhamSubmonoid π R p f Q)
    (f := (IsScalarTower.toAlgHom O _ (BDeRham π S p f Q')).comp (bDeRhamPlusMap π p f Q Q' g))
    fun t ↦ IsLocalization.map_units (M := bDeRhamSubmonoid π S p f Q') _
      ⟨_, bDeRhamSubmonoid_le_comap_bDeRhamPlusMap π p f Q Q' g t.property⟩

/-- `bDeRhamMap` extends `bDeRhamPlusMap`. -/
@[simp]
theorem bDeRhamMap_algebraMap (g : R →ₐ[O] S) (x : BDeRhamPlus π R p f Q) :
    bDeRhamMap π p f Q Q' g (algebraMap _ (BDeRham π R p f Q) x) =
      algebraMap _ (BDeRham π S p f Q') (bDeRhamPlusMap π p f Q Q' g x) :=
  IsLocalization.lift_eq _ x

/-- The identity induces the identity of `B_dR`. -/
@[simp]
theorem bDeRhamMap_id :
    bDeRhamMap π p f Q Q (AlgHom.id O R) = AlgHom.id O (BDeRham π R p f Q) :=
  IsLocalization.algHom_ext (bDeRhamSubmonoid π R p f Q) <| AlgHom.ext fun x ↦ by
    simp [Algebra.algHom]

/-- `bDeRhamMap` respects composition, for any choice of polynomials. -/
theorem bDeRhamMap_comp (h : S →ₐ[O] U) (g : R →ₐ[O] S) :
    bDeRhamMap π p f Q Q'' (h.comp g) =
      (bDeRhamMap π p f Q' Q'' h).comp (bDeRhamMap π p f Q Q' g) :=
  IsLocalization.algHom_ext (bDeRhamSubmonoid π R p f Q) <| AlgHom.ext fun x ↦ by
    simp [Algebra.algHom, bDeRhamPlusMap_comp π p f Q Q' Q'']

/-- **`B_dR` is an invariant of `R`**: an isomorphism `R ≃ S` of integral perfectoid `O`-algebras
induces an isomorphism of `B_dR`, for any two polynomials. For the identity of `R`, this says that
`B_dR` does not depend on `Q`. -/
noncomputable def bDeRhamMapEquiv (e : R ≃ₐ[O] S) : BDeRham π R p f Q ≃ₐ[O] BDeRham π S p f Q' :=
  AlgEquiv.ofAlgHom (bDeRhamMap π p f Q Q' e) (bDeRhamMap π p f Q' Q e.symm)
    (by rw [← bDeRhamMap_comp, AlgEquiv.comp_symm, bDeRhamMap_id])
    (by rw [← bDeRhamMap_comp, AlgEquiv.symm_comp, bDeRhamMap_id])

/-- `bDeRhamMapEquiv` is the map induced by the isomorphism. -/
@[simp]
theorem bDeRhamMapEquiv_apply (e : R ≃ₐ[O] S) (x : BDeRham π R p f Q) :
    bDeRhamMapEquiv π p f Q Q' e x = bDeRhamMap π p f Q Q' (e : R →ₐ[O] S) x := (rfl)

/-- The inverse of `bDeRhamMapEquiv` is induced by the inverse isomorphism. -/
@[simp]
theorem bDeRhamMapEquiv_symm (e : R ≃ₐ[O] S) :
    (bDeRhamMapEquiv π p f Q Q' e).symm = bDeRhamMapEquiv π p f Q' Q e.symm := (rfl)

end IntegralPerfectoid

end TauCeti.RamifiedWittVector
