/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.Ramified.Basic

import TauCeti.Algebra.GroupWithZero.Basic
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Perfectoid.Integral.Reduced
import TauCeti.RingTheory.Perfectoid.PreTilt.Twisted.Uniqueness

/-!
# Functoriality of the completed local period ring

An `O`-algebra map `g : R → S` induces a map `W_π(R^(♭,Q)) → W_π(S^(♭,Q'))` for any two polynomials
`Q, Q' ≡ X ^ q` modulo `π`, and this map is compatible with the Fontaine maps `θ_Q` and `θ_{Q'}`. So
it carries the ideal of the untilt `R` into that of `S`, and it induces a map of the completed local
period rings, over the map `R[1/π] → S[1/π]`. Allowing `Q' ≠ Q` shows that `B_dR⁺` does not depend
on `Q`: take `g` to be the identity in `TauCeti.RamifiedWittVector.bDeRhamPlusMapEquiv`.

If the ideal of the untilt `R` generates that of `S`, a local equation of the untilt stays one after
base change, and the map extends to `B_dR`. This holds for every isomorphism `R ≃ S`, so `B_dR` does
not depend on `Q` either, and for every map of integral perfectoid rings.

For a jointly injective family of maps `R → S i` of integral perfectoid rings, the order of
vanishing along the untilt is detected on the `S i`: an element of `B_dR⁺` of `R` lies in the `n`-th
power of the ideal of the untilt if and only if its images do.

## Main definitions

* `TauCeti.RamifiedWittVector.mapAway`: the map `W_π(R^(♭,Q))[1/π] → W_π(S^(♭,Q'))[1/π]`.
* `TauCeti.RamifiedWittVector.bDeRhamPlusMap`: the map of completed local period rings.
* `TauCeti.RamifiedWittVector.bDeRhamPlusMapEquiv`: the isomorphism induced by an isomorphism.
* `TauCeti.RamifiedWittVector.bDeRhamMap`, `TauCeti.RamifiedWittVector.bDeRhamMapEquiv`: the map of
  rings `B_dR` and the isomorphism induced by an isomorphism.

## Main results

* `TauCeti.RamifiedWittVector.fontaineThetaBDeRhamPlus_bDeRhamPlusMap`: naturality of Fontaine's
  map.
* `TauCeti.RamifiedWittVector.map_bDeRhamPlusIdeal_algEquiv`: an isomorphism carries the ideal of
  the untilt onto the ideal of the untilt.
* `TauCeti.RamifiedWittVector.map_bDeRhamPlusIdeal`: for integral perfectoid rings, the ideal of the
  untilt commutes with base change.
* `TauCeti.RamifiedWittVector.mem_bDeRhamPlusIdeal_pow_iff_forall`,
  `TauCeti.RamifiedWittVector.bDeRhamPlusMap_mem_bDeRhamPlusIdeal_pow_iff`: the powers of the ideal
  of the untilt are detected by jointly injective families, and by injective maps.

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
  rw [untiltIdeal_def, untiltIdeal_def]
  refine Ideal.map_le_comap_of_apply_algebraMap _ (F := (map (mapOfResidueField g) :
    W[R, Q] →ₐ[O] W[S, Q'])) (Ideal.map_le_iff_le_comap.2 fun x hx ↦ ?_) _
      (mapAway_algebraMap π p f Q Q' g)
  rw [RingHom.mem_ker, RingHom.coe_coe] at hx
  rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.coe_coe, RingHom.coe_coe,
    fontaineTheta_map_mapOfResidueField, hx, map_zero]

/-- **Functoriality of `B_dR⁺`**: the map induced by an `O`-algebra map `g : R → S`, for any two
polynomials `Q, Q' ≡ X ^ q` modulo `π`. -/
noncomputable def bDeRhamPlusMap (g : R →ₐ[O] S) :
    BDeRhamPlus π R p f Q →ₐ[O] BDeRhamPlus π S p f Q' :=
  AdicCompletion.mapₐ (mapAway π p f Q Q' g) (untiltIdeal_le_comap_mapAway π p f Q Q' g)

/-- The defining formula of `bDeRhamPlusMap`. -/
theorem bDeRhamPlusMap_def (g : R →ₐ[O] S) :
    bDeRhamPlusMap π p f Q Q' g =
      AdicCompletion.mapₐ (mapAway π p f Q Q' g) (untiltIdeal_le_comap_mapAway π p f Q Q' g) :=
  (rfl)

/-- Modulo the `n`-th powers of the ideals of the untilts, `bDeRhamPlusMap` is the map induced by
`mapAway`. -/
@[simp]
theorem evalₐ_bDeRhamPlusMap (g : R →ₐ[O] S) (n : ℕ) (x : BDeRhamPlus π R p f Q) :
    AdicCompletion.evalₐ (untiltIdeal π S p f Q') n (bDeRhamPlusMap π p f Q Q' g x) =
      Ideal.quotientMap _ (mapAway π p f Q Q' g : L[R, Q] →+* L[S, Q'])
        ((Ideal.pow_right_mono (untiltIdeal_le_comap_mapAway π p f Q Q' g) n).trans
          (Ideal.le_comap_pow _ n))
        (AdicCompletion.evalₐ (untiltIdeal π R p f Q) n x) :=
  AdicCompletion.evalₐ_mapₐ _ _ n x

/-- Modulo the ideals of the untilts, `bDeRhamPlusMap` is the map induced by `mapAway`. -/
@[simp]
theorem evalOneₐ_bDeRhamPlusMap (g : R →ₐ[O] S) (x : BDeRhamPlus π R p f Q) :
    AdicCompletion.evalOneₐ (untiltIdeal π S p f Q') (bDeRhamPlusMap π p f Q Q' g x) =
      Ideal.quotientMap _ (mapAway π p f Q Q' g : L[R, Q] →+* L[S, Q'])
        (untiltIdeal_le_comap_mapAway π p f Q Q' g)
        (AdicCompletion.evalOneₐ (untiltIdeal π R p f Q) x) :=
  AdicCompletion.evalOneₐ_mapₐ _ _ x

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

omit [CharP (S ⧸ Ideal.span {algebraMap O S π}) p]
  [IsAdicComplete (Ideal.span {algebraMap O S π}) S] in
variable (R C) in
/-- The canonical isomorphism between two localizations `C` and `C'` of `R` away from `π` commutes
with Fontaine's maps to them. As a `simp` lemma it has high priority, to apply before
`IsLocalization.algEquiv_apply`, which unfolds the isomorphism. -/
@[simp high]
theorem algEquiv_fontaineThetaAway (C' : Type*) [CommRing C'] [Algebra O C'] [Algebra R C']
    [IsScalarTower O R C'] [IsLocalization.Away (algebraMap O R π) C'] (x : L[R, Q]) :
    IsLocalization.algEquiv (.powers (algebraMap O R π)) C C' (fontaineThetaAway π R p f Q C x) =
      fontaineThetaAway π R p f Q C' x := by
  simpa using (fontaineThetaAway_mapAway π p f Q Q (AlgHom.id O R)
    (IsLocalization.algEquiv (.powers (algebraMap O R π)) C C' : C →+* C') (by simp) x).symm

variable (R C) in
/-- Surjectivity of Fontaine's map after inverting `π` does not depend on the localization of `R`
away from `π`. -/
theorem surjective_fontaineThetaAway_iff (C' : Type*) [CommRing C'] [Algebra O C'] [Algebra R C']
    [IsScalarTower O R C'] [IsLocalization.Away (algebraMap O R π) C'] :
    Function.Surjective (fontaineThetaAway π R p f Q C) ↔
      Function.Surjective (fontaineThetaAway π R p f Q C') := by
  rw [← EquivLike.comp_surjective _ (IsLocalization.algEquiv (.powers (algebraMap O R π)) C C')]
  exact iff_of_eq (congrArg _ (funext (algEquiv_fontaineThetaAway π R p f Q C C')))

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
  rw [evalOneₐ_bDeRhamPlusMap, ← hy, Ideal.quotientMap_mk, RingHom.coe_coe]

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

/-- `bDeRhamPlusMap` carries the ideal of the untilt `R` into that of the untilt `S`. -/
theorem map_bDeRhamPlusIdeal_le (g : R →ₐ[O] S) :
    (bDeRhamPlusIdeal π R p f Q).map (bDeRhamPlusMap π p f Q Q' g) ≤
      bDeRhamPlusIdeal π S p f Q' := by
  rw [bDeRhamPlusIdeal_def, bDeRhamPlusIdeal_def, Ideal.map_le_iff_le_comap]
  exact Ideal.map_le_comap_of_apply_algebraMap _
    (Ideal.map_le_iff_le_comap.2 (untiltIdeal_le_comap_mapAway π p f Q Q' g)) _
      (bDeRhamPlusMap_algebraMap_away π p f Q Q' g)

/-- The map induced by `g : R → S` carries the powers of the ideal of the untilt `R` into those of
the ideal of the untilt `S`. -/
theorem bDeRhamPlusMap_mem_bDeRhamPlusIdeal_pow (g : R →ₐ[O] S) {n : ℕ}
    {x : BDeRhamPlus π R p f Q} (hx : x ∈ bDeRhamPlusIdeal π R p f Q ^ n) :
    bDeRhamPlusMap π p f Q Q' g x ∈ bDeRhamPlusIdeal π S p f Q' ^ n := by
  have h : bDeRhamPlusMap π p f Q Q' g x ∈
      (bDeRhamPlusIdeal π R p f Q ^ n).map (bDeRhamPlusMap π p f Q Q' g) :=
    Ideal.mem_map_of_mem _ hx
  rw [Ideal.map_pow] at h
  exact Ideal.pow_right_mono (map_bDeRhamPlusIdeal_le π p f Q Q' g) n h

/-- The map induced by the identity of `R` carries the ideal of the untilt onto itself. -/
theorem map_bDeRhamPlusIdeal_id :
    (bDeRhamPlusIdeal π R p f Q).map (bDeRhamPlusMap π p f Q Q (AlgHom.id O R)) =
      bDeRhamPlusIdeal π R p f Q := by
  rw [bDeRhamPlusMap_id]
  exact Ideal.map_id _

variable {π p f Q Q' Q''} in
/-- If the ideal of the untilt `R` generates that of `S`, and that of `S` generates that of `U`,
then the ideal of the untilt `R` generates that of `U`. -/
theorem map_bDeRhamPlusIdeal_comp {h : S →ₐ[O] U} {g : R →ₐ[O] S}
    (hh : (bDeRhamPlusIdeal π S p f Q').map (bDeRhamPlusMap π p f Q' Q'' h) =
      bDeRhamPlusIdeal π U p f Q'')
    (hg : (bDeRhamPlusIdeal π R p f Q).map (bDeRhamPlusMap π p f Q Q' g) =
      bDeRhamPlusIdeal π S p f Q') :
    (bDeRhamPlusIdeal π R p f Q).map (bDeRhamPlusMap π p f Q Q'' (h.comp g)) =
      bDeRhamPlusIdeal π U p f Q'' := by
  rw [bDeRhamPlusMap_comp π p f Q Q' Q'', ← Ideal.map_mapₐ, hg, hh]

/-- The map induced by an isomorphism `R ≃ S` carries the ideal of the untilt `R` onto that of the
untilt `S`. -/
theorem map_bDeRhamPlusIdeal_algEquiv (e : R ≃ₐ[O] S) :
    (bDeRhamPlusIdeal π R p f Q).map (bDeRhamPlusMap π p f Q Q' (e : R →ₐ[O] S)) =
      bDeRhamPlusIdeal π S p f Q' := by
  refine (map_bDeRhamPlusIdeal_le π p f Q Q' _).antisymm ?_
  have h := Ideal.map_mono (f := (bDeRhamPlusMap π p f Q Q' (e : R →ₐ[O] S) :
    BDeRhamPlus π R p f Q →+* BDeRhamPlus π S p f Q'))
      (map_bDeRhamPlusIdeal_le π p f Q' Q (e.symm : S →ₐ[O] R))
  rwa [Ideal.map_mapₐ, ← bDeRhamPlusMap_comp, AlgEquiv.comp_symm, map_bDeRhamPlusIdeal_id] at h

section BDeRham

variable {π p f Q Q'} in
/-- If the map induced by `g` carries the ideal of the untilt `R` onto generators of that of `S`, it
carries generators to generators. -/
theorem bDeRhamPlusIdeal_eq_span_bDeRhamPlusMap {g : R →ₐ[O] S}
    (hg : (bDeRhamPlusIdeal π R p f Q).map (bDeRhamPlusMap π p f Q Q' g) =
      bDeRhamPlusIdeal π S p f Q') {t : BDeRhamPlus π R p f Q}
    (ht : bDeRhamPlusIdeal π R p f Q = Ideal.span {t}) :
    bDeRhamPlusIdeal π S p f Q' = Ideal.span {bDeRhamPlusMap π p f Q Q' g t} := by
  rw [← hg, ht, Ideal.map_span, Set.image_singleton, RingHom.coe_coe]

variable (g : R →ₐ[O] S)
  (hg : (bDeRhamPlusIdeal π R p f Q).map (bDeRhamPlusMap π p f Q Q' g) =
    bDeRhamPlusIdeal π S p f Q')

include hg in
/-- If the ideal of the untilt `R` generates that of `S`, the map induced by `g` carries the
elements inverted in `B_dR` of `R` to those inverted in `B_dR` of `S`. -/
theorem bDeRhamSubmonoid_le_comap_bDeRhamPlusMap :
    bDeRhamSubmonoid π R p f Q ≤
      (bDeRhamSubmonoid π S p f Q').comap (bDeRhamPlusMap π p f Q Q' g) := by
  rw [bDeRhamSubmonoid_def, Submonoid.closure_le]
  exact fun t ht ↦ mem_bDeRhamSubmonoid_of_bDeRhamPlusIdeal_eq_span
    (bDeRhamPlusIdeal_eq_span_bDeRhamPlusMap hg ht)

/-- **Functoriality of `B_dR`** for the maps `g : R → S` such that the ideal of the untilt `R`
generates that of `S`: isomorphisms (`map_bDeRhamPlusIdeal_algEquiv`), and all maps of integral
perfectoid rings (`map_bDeRhamPlusIdeal`). -/
noncomputable def bDeRhamMap : BDeRham π R p f Q →ₐ[O] BDeRham π S p f Q' :=
  IsLocalization.liftAlgHom (M := bDeRhamSubmonoid π R p f Q)
    (f := (IsScalarTower.toAlgHom O _ (BDeRham π S p f Q')).comp (bDeRhamPlusMap π p f Q Q' g))
    fun t ↦ by
      rw [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply]
      exact IsLocalization.map_units (M := bDeRhamSubmonoid π S p f Q') _
        ⟨_, bDeRhamSubmonoid_le_comap_bDeRhamPlusMap π p f Q Q' g hg t.property⟩

/-- `bDeRhamMap` extends `bDeRhamPlusMap`. -/
@[simp]
theorem bDeRhamMap_algebraMap (x : BDeRhamPlus π R p f Q) :
    bDeRhamMap π p f Q Q' g hg (algebraMap _ (BDeRham π R p f Q) x) =
      algebraMap _ (BDeRham π S p f Q') (bDeRhamPlusMap π p f Q Q' g x) := by
  simp [bDeRhamMap]

end BDeRham

/-- The identity induces the identity of `B_dR`. -/
@[simp]
theorem bDeRhamMap_id :
    bDeRhamMap π p f Q Q (AlgHom.id O R) (map_bDeRhamPlusIdeal_id π p f Q) =
      AlgHom.id O (BDeRham π R p f Q) :=
  IsLocalization.algHom_ext (bDeRhamSubmonoid π R p f Q) <| AlgHom.ext fun x ↦ by
    simp [Algebra.algHom]

/-- `bDeRhamMap` respects composition, for any choice of polynomials. -/
theorem bDeRhamMap_comp (h : S →ₐ[O] U) (g : R →ₐ[O] S)
    (hh : (bDeRhamPlusIdeal π S p f Q').map (bDeRhamPlusMap π p f Q' Q'' h) =
      bDeRhamPlusIdeal π U p f Q'')
    (hg : (bDeRhamPlusIdeal π R p f Q).map (bDeRhamPlusMap π p f Q Q' g) =
      bDeRhamPlusIdeal π S p f Q') :
    bDeRhamMap π p f Q Q'' (h.comp g) (map_bDeRhamPlusIdeal_comp hh hg) =
      (bDeRhamMap π p f Q' Q'' h hh).comp (bDeRhamMap π p f Q Q' g hg) :=
  IsLocalization.algHom_ext (bDeRhamSubmonoid π R p f Q) <| AlgHom.ext fun x ↦ by
    simp [Algebra.algHom, bDeRhamPlusMap_comp π p f Q Q' Q'']

/-- **`B_dR` is an invariant of `R`**: an isomorphism `R ≃ S` of `O`-algebras induces an isomorphism
of `B_dR`, for any two polynomials. For the identity of `R`, this says that `B_dR` does not depend
on `Q`. -/
noncomputable def bDeRhamMapEquiv (e : R ≃ₐ[O] S) : BDeRham π R p f Q ≃ₐ[O] BDeRham π S p f Q' :=
  have he := map_bDeRhamPlusIdeal_algEquiv π p f Q Q' e
  have he' := map_bDeRhamPlusIdeal_algEquiv π p f Q' Q e.symm
  AlgEquiv.ofAlgHom (bDeRhamMap π p f Q Q' (e : R →ₐ[O] S) he)
    (bDeRhamMap π p f Q' Q (e.symm : S →ₐ[O] R) he')
    (by
      rw [← bDeRhamMap_comp π p f Q' Q Q' _ _ he he']
      simp only [AlgEquiv.comp_symm, bDeRhamMap_id])
    (by
      rw [← bDeRhamMap_comp π p f Q Q' Q _ _ he' he]
      simp only [AlgEquiv.symm_comp, bDeRhamMap_id])

/-- `bDeRhamMapEquiv` is the map induced by the isomorphism. -/
@[simp]
theorem bDeRhamMapEquiv_apply (e : R ≃ₐ[O] S) (x : BDeRham π R p f Q) :
    bDeRhamMapEquiv π p f Q Q' e x =
      bDeRhamMap π p f Q Q' (e : R →ₐ[O] S) (map_bDeRhamPlusIdeal_algEquiv π p f Q Q' e) x := (rfl)

/-- The inverse of `bDeRhamMapEquiv` is induced by the inverse isomorphism. -/
@[simp]
theorem bDeRhamMapEquiv_symm (e : R ≃ₐ[O] S) :
    (bDeRhamMapEquiv π p f Q Q' e).symm = bDeRhamMapEquiv π p f Q' Q e.symm := by
  simp only [bDeRhamMapEquiv, AlgEquiv.ofAlgHom_symm, AlgEquiv.symm_symm]

/-- **The untilt commutes with base change**: for a map `g : R → S` of integral perfectoid rings,
the ideal of the untilt `S` in `B_dR⁺` is generated by the image of the ideal of the untilt `R`. -/
@[simp]
theorem map_bDeRhamPlusIdeal [IsIntegralPerfectoid p R] [IsIntegralPerfectoid p S]
    (g : R →ₐ[O] S) :
    (bDeRhamPlusIdeal π R p f Q).map (bDeRhamPlusMap π p f Q Q' g) =
      bDeRhamPlusIdeal π S p f Q' := by
  obtain ⟨ξ, -, hξ⟩ := exists_isDistinguished_ker_fontaineTheta_eq_span (O := O) (π := π) (R := R)
    (p := p) (f := f) (Q := Q)
  have hξ' := map_ker_fontaineTheta (Q' := Q') (Q := Q) (π := π) (p := p) (f := f) g
  rw [hξ, Ideal.map_span, Set.image_singleton] at hξ'
  rw [bDeRhamPlusIdeal_eq_span π R p f Q hξ, bDeRhamPlusIdeal_eq_span π S p f Q' hξ'.symm,
    Ideal.map_span, Set.image_singleton, RingHom.coe_coe, bDeRhamPlusMap_algebraMap,
    RingHom.coe_coe]

omit [CommRing S] [Algebra O S] [CharP (S ⧸ Ideal.span {algebraMap O S π}) p]
  [IsAdicComplete (Ideal.span {algebraMap O S π}) S] in
/-- **The order of vanishing along the untilt is detected by jointly injective families.** Let
`g i : R → A i` be a jointly injective family of `O`-algebra maps of integral perfectoid rings. An
element of `B_dR⁺` of `R` lies in the `n`-th power of the ideal of the untilt if and only if its
image in `B_dR⁺` of `A i` does for every `i`. -/
theorem mem_bDeRhamPlusIdeal_pow_iff_forall [IsIntegralPerfectoid p R] {ι : Type*} {A : ι → Type*}
    [∀ i, CommRing (A i)] [∀ i, Algebra O (A i)]
    [∀ i, CharP (A i ⧸ Ideal.span {algebraMap O (A i) π}) p]
    [∀ i, IsAdicComplete (Ideal.span {algebraMap O (A i) π}) (A i)]
    [∀ i, IsIntegralPerfectoid p (A i)] (g : ∀ i, R →ₐ[O] A i)
    (hg : ∀ r, (∀ i, g i r = 0) → r = 0) {n : ℕ} {x : BDeRhamPlus π R p f Q} :
    x ∈ bDeRhamPlusIdeal π R p f Q ^ n ↔
      ∀ i, bDeRhamPlusMap π p f Q Q' (g i) x ∈ bDeRhamPlusIdeal π (A i) p f Q' ^ n := by
  refine ⟨fun hx i ↦ bDeRhamPlusMap_mem_bDeRhamPlusIdeal_pow π p f Q Q' (g i) hx, fun h ↦ ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨ξ, -, hξ⟩ := exists_isDistinguished_ker_fontaineTheta_eq_span (O := O) (π := π)
      (R := R) (p := p) (f := f) (Q := Q)
    have ht := bDeRhamPlusIdeal_eq_span π R p f Q hξ
    have hx := ih fun i ↦ Ideal.pow_le_pow_right n.le_succ (h i)
    rw [ht, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx
    obtain ⟨b, rfl⟩ := hx
    rw [pow_mul_mem_bDeRhamPlusIdeal_pow_succ_iff ht,
      mem_bDeRhamPlusIdeal_iff π R p f Q (Localization.Away (algebraMap O R π))]
    obtain ⟨k, r, hr⟩ := IsLocalization.Away.surj (algebraMap O R π)
      (fontaineThetaBDeRhamPlus π R p f Q (Localization.Away (algebraMap O R π)) b)
    have hr0 : algebraMap O R π * r = 0 := hg _ fun i ↦ by
      have hu : IsUnit (((algebraMap (A i) (Localization.Away (algebraMap O (A i) π))).comp
          (g i : R →+* A i)) (algebraMap O R π)) := by
        simpa using IsLocalization.Away.algebraMap_isUnit (algebraMap O (A i) π)
      let e := IsLocalization.Away.lift (S := Localization.Away (algebraMap O R π))
        (algebraMap O R π) hu
      have hti := bDeRhamPlusIdeal_eq_span_bDeRhamPlusMap
        (map_bDeRhamPlusIdeal π p f Q Q' (g i)) ht
      have hb := h i
      rw [map_mul, map_pow, pow_mul_mem_bDeRhamPlusIdeal_pow_succ_iff hti,
        mem_bDeRhamPlusIdeal_iff π (A i) p f Q' (Localization.Away (algebraMap O (A i) π)),
        fontaineThetaBDeRhamPlus_bDeRhamPlusMap π p f Q Q' (g i) e
          (IsLocalization.Away.lift_eq _ _)] at hb
      have hr' := congrArg e hr
      rw [map_mul, hb, zero_mul, IsLocalization.Away.lift_eq] at hr'
      -- so `g i r` is `π`-power torsion, and it is killed by `π` because `A i` is reduced
      obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff
        (.powers (algebraMap O (A i) π)) _ _).1 hr'.symm
      have := IsIntegralPerfectoid.isReduced p (A := A i)
      rw [map_mul, AlgHom.commutes, mul_comm]
      exact mul_eq_zero_of_mul_pow_eq_zero ((mul_comm _ _).trans hm)
    have hr' := congrArg (· * algebraMap R _ (algebraMap O R π)) hr
    simp only [← map_mul, mul_comm r, hr0, map_zero, mul_assoc, ← pow_succ] at hr'
    exact ((IsLocalization.Away.algebraMap_isUnit _).pow (k + 1)).mul_left_eq_zero.1
      (by simpa using hr')

/-- **Injective maps preserve the order of vanishing along the untilt.** For an injective
`O`-algebra map `g : R → S` of integral perfectoid rings, an element of `B_dR⁺` of `R` lies in
the `n`-th power of the ideal of the untilt if and only if its image does. -/
theorem bDeRhamPlusMap_mem_bDeRhamPlusIdeal_pow_iff [IsIntegralPerfectoid p R]
    [IsIntegralPerfectoid p S] {g : R →ₐ[O] S} (hg : Function.Injective g) {n : ℕ}
    {x : BDeRhamPlus π R p f Q} :
    bDeRhamPlusMap π p f Q Q' g x ∈ bDeRhamPlusIdeal π S p f Q' ^ n ↔
      x ∈ bDeRhamPlusIdeal π R p f Q ^ n := by
  rw [mem_bDeRhamPlusIdeal_pow_iff_forall π p f Q Q' (fun _ : Unit ↦ g)
    fun r hr ↦ (injective_iff_map_eq_zero g).1 hg r (hr ()), forall_const]

/-- **The order of vanishing along the untilt passes to limits.** Let `g i : S → A i`
be a jointly injective family, `q : S → T` any map, for example the one to a quotient of a product
`S = ∏ A i`, and let `ψ : U → T` be injective. Suppose that `α : R → U` and `β : R → S` agree in
`T`. If an element of `B_dR⁺` of `R` vanishes to order `n` along the untilts `A i`, then it does so
along the untilt `U`. All rings but `R` are integral perfectoid. -/
theorem bDeRhamPlusMap_mem_bDeRhamPlusIdeal_pow_of_forall [IsIntegralPerfectoid p S]
    [IsIntegralPerfectoid p U] {T : Type*} [CommRing T] [Algebra O T]
    [CharP (T ⧸ Ideal.span {algebraMap O T π}) p]
    [IsAdicComplete (Ideal.span {algebraMap O T π}) T] [IsIntegralPerfectoid p T]
    {ι : Type*} {A : ι → Type*} [∀ i, CommRing (A i)] [∀ i, Algebra O (A i)]
    [∀ i, CharP (A i ⧸ Ideal.span {algebraMap O (A i) π}) p]
    [∀ i, IsAdicComplete (Ideal.span {algebraMap O (A i) π}) (A i)]
    [∀ i, IsIntegralPerfectoid p (A i)] {g : ∀ i, S →ₐ[O] A i} (hg : ∀ s, (∀ i, g i s = 0) → s = 0)
    {q : S →ₐ[O] T} {ψ : U →ₐ[O] T} (hψ : Function.Injective ψ) {α : R →ₐ[O] U}
    {β : R →ₐ[O] S} (h : ψ.comp α = q.comp β) {n : ℕ} {x : BDeRhamPlus π R p f Q}
    (hx : ∀ i, bDeRhamPlusMap π p f Q Q ((g i).comp β) x ∈ bDeRhamPlusIdeal π (A i) p f Q ^ n) :
    bDeRhamPlusMap π p f Q Q α x ∈ bDeRhamPlusIdeal π U p f Q ^ n := by
  have hS : bDeRhamPlusMap π p f Q Q β x ∈ bDeRhamPlusIdeal π S p f Q ^ n :=
    (mem_bDeRhamPlusIdeal_pow_iff_forall π p f Q Q g hg).2 fun i ↦ by
      rw [← AlgHom.comp_apply, ← bDeRhamPlusMap_comp]
      exact hx i
  rw [← bDeRhamPlusMap_mem_bDeRhamPlusIdeal_pow_iff π p f Q Q hψ, ← AlgHom.comp_apply,
    ← bDeRhamPlusMap_comp, h, bDeRhamPlusMap_comp π p f Q Q Q, AlgHom.comp_apply]
  exact bDeRhamPlusMap_mem_bDeRhamPlusIdeal_pow π p f Q Q q hS

end TauCeti.RamifiedWittVector
