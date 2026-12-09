/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Derivative
public import TauCeti.Topology.VectorBundle.Orientation.ThomClass
public import TauCeti.Topology.VectorBundle.Thom.Tube.Intersection

/-!
# The Thom class along a map meeting the zero section transversally

Let `E → B` be a real vector bundle of rank `n + 1` with orientation `o`, let `u` be a local
orientation in degree `n + 1` at a point `z` of a space `N`, such as the local orientation `oN z`
of a homological orientation `oN` of a manifold of dimension `n + 1`, and let `h : U → E` be a
continuous map on an open neighbourhood `U` of `z` which meets the zero section of `E` at `z` and
nowhere else in `U`. Then `h` is a map of pairs `(U, U ∖ {z}) ⟶ (E, E₀)` into the Thom pair, and
the Kronecker pairing of the pull-back of the Thom class `U_E` along it with `u` is an integer:
the local intersection number of `h` with the zero section at `z`. This is
the local term of the sum formula for the evaluation of a Thom class along a map with finite
preimage of the zero section
(`TauCeti.HomologicalOrientation.evalFundamentalClass_singularCohomologyπ_eq_sum_localEval`), and
of its form for the tubular extension of a Thom class
(`TauCeti.HomologicalOrientation.evalFundamentalClass_tubeExtension_eq_sum_localEval`).

This file computes that integer at a transverse point: it is `1` or `-1` according as the
derivative of `h` normal to the zero section preserves or reverses the orientations.

* **In coordinates.** Let `e` be a linear trivialization of `E` whose base set contains the image
  of `U` under `π ∘ h` and which reads the orientation of every fibre met by `h` as the orientation
  `ω` of `F`, and let `φ` be a chart of `N` with values in `F`, defined on `U`, which carries the
  local orientation `u` to the local orientation of `F` selected by `ω` (after translating `φ z`
  to the origin). If the fibre coordinate of `h` read in these coordinates, a map `H : F → F` with
  `H (φ x) = (e (h x)).2` on `U`, is differentiable at `φ z` with derivative `A` of nonzero
  determinant, then the pairing is `sign (det A)`
  (`TauCeti.VectorBundleOrientation.singularKronecker_thomPairMapOfNeZero_thomClass_eq_sign_det`).

The map `h` need not be a section. For a section `s` of `E` over `N` itself, the pairing is the
local index of `s` (`TauCeti.VectorBundleOrientation.sectionIndex`), and this is its computation
at a transverse zero (`TauCeti.VectorBundleOrientation.sectionIndex_eq_sign_det_of_hasFDerivAt`).
For a lift `h` through a tube `Φ : E → X` around `f : B → X` of a map `g : N → X`, the pairing is
the local term at `z` of the evaluation of the tubular extension of the Thom class on `g_*[N]`
(`TauCeti.HomologicalOrientation.localEval_tubeCohomologyIso_inv`). So a transverse intersection
point of `g` with the core `f(B)` of the tube contributes the orientation sign of the normal
derivative, `±1`
(`TauCeti.HomologicalOrientation.localEval_tubeCohomologyIso_inv_thomClass_eq_sign_det`), and when
`g⁻¹(f(B))` is finite and every intersection is transverse, the tubular extension of the Thom class
evaluated on `g_*[N]` is the signed count of the intersection points, by
`TauCeti.HomologicalOrientation.evalFundamentalClass_tubeExtension_eq_sum_localEval`.

The proof pulls the Thom class back to the generator of `Hⁿ⁺¹(F, F ∖ {0}; ℤ)` selected by `ω`
along the fibre coordinate of `h`
(`TauCeti.VectorBundleOrientation.singularCohomologyMap_thomPairMapOfNeZero_thomClass_of_mapsTo`),
which turns the pairing into a pairing in the fibre
(`VectorBundleOrientation.singularKronecker_thomPairMapOfNeZero_thomClass_eq_localHomologyMap`),
and computes the action of the fibre coordinate on local homology at `z` by the sign of its
Jacobian in the oriented chart
(`TauCeti.localHomologyMap_localOrientationEquiv_symm_eq_sign_det_smul`).

## Main results

* `VectorBundleOrientation.singularKronecker_thomPairMapOfNeZero_thomClass_eq_localHomologyMap`:
  in a trivialization reading the orientation as `ω`, the local intersection number is the pairing
  of the generator selected by `ω` with the image of the local homology class under the fibre
  coordinate.
* `TauCeti.VectorBundleOrientation.singularKronecker_thomPairMapOfNeZero_thomClass_eq_sign_det`: at
  a transverse point, the local intersection number of a map with the zero section is the sign
  of the Jacobian determinant of its fibre coordinate in oriented coordinates.
* `TauCeti.HomologicalOrientation.localEval_tubeCohomologyIso_inv_thomClass_eq_sign_det`: at a
  transverse intersection point with the core of a tube, the local term of the evaluation of the
  tubular extension of the Thom class is the same sign.

## References

* G. E. Bredon, *Topology and Geometry*, Graduate Texts in Mathematics 139, Springer (1993),
  Chapter VI, §11 (local intersection numbers at transverse intersection points).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §11.
-/

public section

noncomputable section

open Bundle CategoryTheory Module Set Topology

universe w

namespace TauCeti

namespace VectorBundleOrientation

variable {N : Type w} [TopologicalSpace N] [T1Space N] {n : ℕ}
  {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  (o : VectorBundleOrientation F E (Fin (n + 1))) (hF : finrank ℝ F = n + 1)
  (e : Trivialization F (π F E)) [e.IsLinear ℝ]

/-- **The local intersection number as a pairing in the fibre.** Let `h : U → E` be a continuous
map on an open neighbourhood `U` of `z` which meets the zero section at `z` and nowhere else in `U`,
and let `e` be a linear trivialization whose base set contains every `π (h x)` and which reads the
orientation of each fibre `E_(π (h x))` as the orientation `ω` of `F`. Then the pull-back of the
Thom class along `h : (U, U ∖ {z}) ⟶ (E, E₀)`, paired with a class `c` of `Hₙ₊₁(N, N ∖ {z}; ℤ)`
read in `Hₙ₊₁(U, U ∖ {z}; ℤ)` through excision, is the pairing of the generator of
`Hⁿ⁺¹(F, F ∖ {0}; ℤ)` selected by `ω` with the image of `c` under the fibre coordinate
`σ x = (e (h x)).2` of `h`. -/
theorem singularKronecker_thomPairMapOfNeZero_thomClass_eq_localHomologyMap {z : N} {U : Set N}
    (hU : IsOpen U) (hz : z ∈ U) (h : C(U, TotalSpace F E))
    (hh : ∀ x ∉ ({⟨z, hz⟩} : Set U), (h x).snd ≠ 0) (hUe : ∀ x, (h x).proj ∈ e.baseSet)
    {ω : Orientation ℝ F (Fin (n + 1))}
    (ho : ∀ x, e.mapOrientation (Fin (n + 1)) (hUe x) (o (h x).proj) = ω) (σ : C(U, F))
    (hσ : ∀ x, σ x = (e (h x)).2) (hσz : σ ⁻¹' ({0} : Set F) ⊆ {⟨z, hz⟩})
    (c : localHomology (A := ModuleCat.{w} ℤ) (ModuleCat.of ℤ (ULift.{w} ℤ)) ({z} : Set N)
      (n + 1)) :
    ((TopPair.ofSubset ({⟨z, hz⟩}ᶜ : Set (TopCat.of U))).singularKronecker ℤ (n + 1)
        (TopPair.singularCohomologyMap (thomPairMapOfNeZero h hh) (n + 1)
          (o.thomClass hF))).hom
        ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{w} ℤ))
          hU.isOpenEmbedding_subtypeVal ⟨z, hz⟩ (n + 1)).inv c) =
      ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularKronecker ℤ (n + 1)
        (ω.localCohomologyClass hF)).hom
        (localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ)) σ hσz (n + 1)
          ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{w} ℤ))
            hU.isOpenEmbedding_subtypeVal ⟨z, hz⟩ (n + 1)).inv c)) := by
  rw [o.singularCohomologyMap_thomPairMapOfNeZero_thomClass_of_mapsTo hF h e
    (W := range fun x ↦ (h x).proj) (by rintro _ ⟨x, rfl⟩; exact hUe x) (fun x ↦ ⟨x, rfl⟩)
    (by rintro _ ⟨x, rfl⟩; exact ho x) hh σ hσ,
    TopPair.singularKronecker_naturality, ModuleCat.hom_comp, LinearMap.comp_apply,
    localHomologyMap_def]

/-- **The local intersection number with the zero section at a transverse point is the sign of the
Jacobian.** Let `h : U → E` be a continuous map on an open neighbourhood `U` of `z`, inside the
source of a chart `φ` of `N` with values in `F`, which meets the zero section at `z` and nowhere
else in `U`. Let `e` be a linear trivialization whose base set contains every `π (h x)` and
which reads the orientation of each fibre `E_(π (h x))` as the orientation `ω` of `F`, and
suppose that `φ`, followed by the translation taking `φ z` to the origin, carries a local
orientation `u` of `N` at `z` to the local orientation of `F` selected by `ω`. If the fibre
coordinate of `h` read in `φ`, a map `H : F → F` with `H (φ x) = (e (h x)).2` for `x ∈ U`, is
differentiable at `φ z` with derivative `A` of nonzero determinant, then the pull-back of the Thom
class along `h : (U, U ∖ {z}) ⟶ (E, E₀)`, paired with `u` read in `Hₙ₊₁(U, U ∖ {z}; ℤ)` through
excision, is `sign (det A)`. -/
theorem singularKronecker_thomPairMapOfNeZero_thomClass_eq_sign_det
    (φ : OpenPartialHomeomorph N F) {z : N} {U : Set N} (hU : IsOpen U) (hz : z ∈ U)
    (hUφ : U ⊆ φ.source) (h : C(U, TotalSpace F E))
    (hh : ∀ x ∉ ({⟨z, hz⟩} : Set U), (h x).snd ≠ 0) (hhz : (h ⟨z, hz⟩).snd = 0)
    (hUe : ∀ x, (h x).proj ∈ e.baseSet) {ω : Orientation ℝ F (Fin (n + 1))}
    (ho : ∀ x, e.mapOrientation (Fin (n + 1)) (hUe x) (o (h x).proj) = ω)
    (u : LocalOrientation N z (n + 1))
    (hφ : localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ))
        (⟨fun x : φ.source ↦ φ x - φ z, φ.continuousOn.domRestrict.sub continuous_const⟩ :
          C(φ.source, F)) (φ.preimage_sub_zero_subset (hUφ hz)) (n + 1)
        ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hUφ hz⟩
          (n + 1)).symm u).val =
      (ω.localOrientation hF).val)
    {H : F → F} (hH : ∀ x : U, H (φ x) = (e (h x)).2) {A : F →L[ℝ] F}
    (hA : HasFDerivAt H A (φ z)) (hdet : A.det ≠ 0) :
    (((TopPair.ofSubset ({⟨z, hz⟩}ᶜ : Set (TopCat.of U))).singularKronecker ℤ (n + 1)
        (TopPair.singularCohomologyMap (thomPairMapOfNeZero h hh) (n + 1)
          (o.thomClass hF))).hom
        ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{w} ℤ))
          hU.isOpenEmbedding_subtypeVal ⟨z, hz⟩ (n + 1)).inv u.val)).down =
      SignType.sign A.det := by
  -- The fibre coordinate `σ x = (e (h x)).2` of `h`, a map of pairs `(U, U ∖ {z}) ⟶ (F, F ∖ {0})`.
  obtain ⟨σ, hσ⟩ : ∃ σ : C(U, F), ∀ x, σ x = (e (h x)).2 :=
    ⟨⟨fun x ↦ (e (h x)).2, continuous_snd.comp
      (e.continuousOn.comp_continuous h.continuous fun x ↦ e.mem_source.2 (hUe x))⟩, fun _ ↦ rfl⟩
  have hσz : σ ⁻¹' ({0} : Set F) ⊆ {⟨z, hz⟩} := fun x hx ↦
    by_contra fun hne ↦ mapsTo_compl_of_eq_trivialization_snd h hUe hh e subset_rfl hσ hne hx
  -- The pairing is that of the generator selected by `ω` with the image of `u` under `σ`.
  rw [o.singularKronecker_thomPairMapOfNeZero_thomClass_eq_localHomologyMap hF e hU hz h hh hUe ho
      σ hσ hσz, ← IsOpenEmbedding.coe_localOrientationEquiv_symm,
    localHomologyMap_localOrientationEquiv_symm_eq_sign_det_smul hF φ hU hz hUφ u hφ σ hσz
      ((hσ _).trans ((e.snd_apply_eq_zero_iff ℝ (hUe _)).2 hhz)) (fun x ↦ (hH x).trans (hσ x).symm)
      hA hdet, ω.kronecker_localCohomologyClass_zsmul hF]

end VectorBundleOrientation

namespace HomologicalOrientation

variable {N : Type} [TopologicalSpace N] [T2Space N] {n : ℕ}
  {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  (o : VectorBundleOrientation F E (Fin (n + 1))) (hF : finrank ℝ F = n + 1)
  (e : Trivialization F (π F E)) [e.IsLinear ℝ] {E' : Type} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [ChartedSpace E' N]
  (oN : HomologicalOrientation N E' (n + 1))
  {X : Type} [TopologicalSpace X] {f : C(B, X)} {Φ : C(TotalSpace F E, X)}

/-- **A transverse intersection point with the core of a tube contributes the orientation sign.**
Let `Φ : E → X` be a tube around `f : B → X`, let `g : N → X`, and let `U` be an open neighbourhood
of a point `z` of `g⁻¹(f(B))`, inside the source of a chart `φ` of `N` with values in `F`, which
`g` maps into `f(B)` only at `z`. Let `h : U → E` lift `g` through `Φ`, and let `e` be a linear
trivialization whose base set contains every `π (h x)` and which reads the orientation of each
fibre `E_(π (h x))` as the orientation `ω` of `F`. Suppose that `φ`, followed by the translation
taking `φ z` to the origin, carries `oN z` to the local orientation of `F` selected by `ω`. If the
fibre coordinate of `h` read in `φ`, a map `H : F → F` with `H (φ x) = (e (h x)).2` for `x ∈ U`, is
differentiable at `φ z` with derivative `A` of nonzero determinant, then the local evaluation at `z`
along `g` of the class of `(X, X ∖ f(B))` corresponding to the Thom class is `sign (det A)`. -/
theorem localEval_tubeCohomologyIso_inv_thomClass_eq_sign_det (hΦ : IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f)) (g : C(N, X))
    (φ : OpenPartialHomeomorph N F) {z : N} {U : Set N} (hU : IsOpen U) (hz : z ∈ U)
    (hUφ : U ⊆ φ.source) (hUz : ∀ x ∈ U, g x ∈ range f → x = z) (hgz : g z ∈ range f)
    (h : C(U, TotalSpace F E)) (hh : ∀ x, Φ (h x) = g x) (hUe : ∀ x, (h x).proj ∈ e.baseSet)
    {ω : Orientation ℝ F (Fin (n + 1))}
    (ho : ∀ x, e.mapOrientation (Fin (n + 1)) (hUe x) (o (h x).proj) = ω)
    (hφ : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (⟨fun x : φ.source ↦ φ x - φ z, φ.continuousOn.domRestrict.sub continuous_const⟩ :
          C(φ.source, F)) (φ.preimage_sub_zero_subset (hUφ hz)) (n + 1)
        ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hUφ hz⟩
          (n + 1)).symm (oN z)).val =
      (ω.localOrientation hF).val)
    {H : F → F} (hH : ∀ x : U, H (φ x) = (e (h x)).2) {A : F →L[ℝ] F}
    (hA : HasFDerivAt H A (φ z)) (hdet : A.det ≠ 0) :
    (oN.localEval (ModuleCat.of ℤ (ULift.{0} ℤ))
        ((tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E
          hΦ hΦf hf (n + 1)).inv (o.thomClass hF)) g z).down =
      SignType.sign A.det := by
  rw [oN.localEval_tubeCohomologyIso_inv _ hΦ hΦf hf g hU hz hUz h hh]
  -- The lift meets the zero section at `z`, since `g z` lies on the core and `Φ` is injective.
  obtain ⟨b, hb⟩ := hgz
  have hzb : h ⟨z, hz⟩ = zeroSection F E b :=
    hΦ.injective ((hh _).trans (hb.symm.trans (hΦf b).symm))
  exact o.singularKronecker_thomPairMapOfNeZero_thomClass_eq_sign_det hF e φ hU hz hUφ h _
    (by rw [hzb, zeroSection_snd]) hUe ho (oN z) hφ hH hA hdet

end HomologicalOrientation

end TauCeti
