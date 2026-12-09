/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Derivative
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
public import TauCeti.Topology.VectorBundle.Orientation.ThomClass
public import TauCeti.Topology.VectorBundle.Thom.Tube.Intersection

/-!
# The Thom class along a map meeting the zero section transversally

Let `E → B` be a real vector bundle of rank `n + 1` with orientation `o`, let `N` be a manifold of
dimension `n + 1` with homological orientation `oN`, and let `h : U → E` be a continuous map on an
open neighbourhood `U` of a point `z ∈ N` which meets the zero section of `E` at `z` and nowhere
else in `U`. Then `h` is a map of pairs `(U, U ∖ {z}) ⟶ (E, E₀)` into the Thom pair, and the
Kronecker pairing of the pull-back of the Thom class `U_E` along it with the local orientation
`oN z` is an integer: the local intersection number of `h` with the zero section at `z`. This is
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
  local orientation `oN z` to the local orientation of `F` selected by `ω` (after translating `φ z`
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
(`TauCeti.VectorBundleOrientation.singularCohomologyMap_thomPairMapOfNeZero_thomClass_of_mapsTo`)
and computes the action of the fibre coordinate on local homology at `z` by the sign of its
Jacobian in the oriented chart
(`TauCeti.HomologicalOrientation.localHomologyMap_localOrientationEquiv_symm_eq_sign_det_smul`, from
`TauCeti.localHomologyMap_domRestrict_eq_sign_det_smul_of_hasFDerivAt`).

## Main results

* `TauCeti.HomologicalOrientation.localHomologyMap_localOrientationEquiv_symm_eq_sign_det_smul`: a
  map into `F` with an isolated zero acts on local homology at a regular zero by the sign of its
  Jacobian in an oriented chart.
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

namespace TauCeti

variable {N E' : Type} [TopologicalSpace N] [T2Space N] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [ChartedSpace E' N] {n : ℕ}
  {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  (o : VectorBundleOrientation F E (Fin (n + 1))) (hF : finrank ℝ F = n + 1)
  (oN : HomologicalOrientation N E' (n + 1)) (e : Trivialization F (π F E)) [e.IsLinear ℝ]

namespace HomologicalOrientation

/-- **A map read in an oriented chart acts on local homology by the sign of its Jacobian.** Let
`φ` be a chart of `N` with values in `F` which, followed by the translation taking `φ z` to the
origin, carries the local orientation `oN z` to the local orientation of `F` selected by an
orientation `ω`, and let `σ : U → F` be a continuous map on an open neighbourhood `U` of `z` inside
the source of `φ`, vanishing at `z` and nowhere else in `U`. If `σ` read in `φ`, a map `H : F → F`
with `H (φ x) = σ x` for `x ∈ U`, is differentiable at `φ z` with derivative `A` of nonzero
determinant, then `σ : (U, U ∖ {z}) ⟶ (F, F ∖ {0})` carries `oN z`, read in `U` through excision,
to `sign (det A)` times the local orientation of `F` at the origin selected by `ω`. -/
theorem localHomologyMap_localOrientationEquiv_symm_eq_sign_det_smul
    (φ : OpenPartialHomeomorph N F) {z : N} {U : Set N} (hU : IsOpen U) (hz : z ∈ U)
    (hUφ : U ⊆ φ.source) {ω : Orientation ℝ F (Fin (n + 1))}
    (hφ : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (⟨fun x : φ.source ↦ φ x - φ z, φ.continuousOn.domRestrict.sub continuous_const⟩ :
          C(φ.source, F)) (S := {⟨z, hUφ hz⟩}) (T := {0})
        (by
          rintro x hx
          exact Subtype.ext (φ.injOn x.property (hUφ hz) (sub_eq_zero.1 hx))) (n + 1)
        ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hUφ hz⟩
          (n + 1)).symm (oN z)).val =
      (ω.localOrientation hF).val)
    (σ : C(U, F)) (hσz : σ ⁻¹' ({0} : Set F) ⊆ {⟨z, hz⟩}) (hσ0 : σ ⟨z, hz⟩ = 0) {H : F → F}
    (hH : ∀ x : U, H (φ x) = σ x) {A : F →L[ℝ] F} (hA : HasFDerivAt H A (φ z))
    (hdet : A.det ≠ 0) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) σ hσz (n + 1)
        ((hU.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hz⟩ (n + 1)).symm (oN z)).val =
      (SignType.sign A.det : ℤ) • (ω.localOrientation hF).val := by
  have := FiniteDimensional.of_finrank_eq_succ hF
  have hleft : ∀ x ∈ U, φ.symm (φ x) = x := fun x hx ↦ φ.left_inv (hUφ hx)
  -- The image `V = φ U` of the neighbourhood, on which `σ` reads as `H`.
  set V := φ '' U
  have hVo : IsOpen V := φ.isOpen_image_of_subset_source hU hUφ
  have hzV : φ z ∈ V := mem_image_of_mem φ hz
  have hVU : ∀ y ∈ V, φ.symm y ∈ U := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hleft x hx]
    exact hx
  have hVt : V ⊆ φ.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact φ.map_source (hUφ hx)
  -- On `V`, `H` is `σ` read through `φ⁻¹`, hence continuous.
  have hHV : ContinuousOn H V := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hφV : Continuous fun y : V ↦ (⟨φ.symm y, hVU y y.property⟩ : U) :=
      ((φ.continuousOn_symm.mono hVt).domRestrict).subtype_mk _
    refine (σ.continuous.comp hφV).congr fun ⟨y, hy⟩ ↦ ?_
    obtain ⟨x, hx, rfl⟩ := hy
    have hxx : (⟨φ.symm (φ x), hVU _ (mem_image_of_mem φ hx)⟩ : U) = ⟨x, hx⟩ :=
      Subtype.ext (hleft x hx)
    simp only [Function.comp_apply, domRestrict_apply, hxx]
    exact (hH ⟨x, hx⟩).symm
  have hf0 : H (φ z) = 0 := (hH ⟨z, hz⟩).trans hσ0
  have hfx : ∀ y ∈ V, H y = 0 → y = φ z := by
    rintro _ ⟨x, hx, rfl⟩ h0
    have hxz : (⟨x, hx⟩ : U) ∈ ({⟨z, hz⟩} : Set U) :=
      hσz (show σ ⟨x, hx⟩ = 0 from (hH ⟨x, hx⟩).symm.trans h0)
    rw [show x = z from congrArg Subtype.val hxz]
  let g : C(V, F) := ⟨V.domRestrict H, hHV.domRestrict⟩
  let φU : C(U, V) := ⟨fun x ↦ ⟨φ x, mem_image_of_mem φ x.property⟩,
    ((φ.continuousOn.mono hUφ).domRestrict).subtype_mk _⟩
  have hφU : φU ⁻¹' {⟨φ z, hzV⟩} ⊆ {⟨z, hz⟩} := fun x hx ↦
    Subtype.ext (φ.injOn (hUφ x.property) (hUφ hz) (congrArg Subtype.val hx :))
  have hg : g ⁻¹' {0} ⊆ {⟨φ z, hzV⟩} := fun y hy ↦ Subtype.ext (hfx y y.property hy)
  -- The action of `H` on local homology at `φ z`, with target the value `c = H (φ z)`. That value
  -- enters the morphism types and the proofs of the preimage conditions, so neither `rw` nor
  -- `simp` can replace it by `0` after the fact; it is generalized and substituted instead.
  have key : ∀ {c : F} (hc : H (φ z) = c),
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) g (S := {⟨φ z, hzV⟩}) (T := {c})
          (fun y hy ↦ Subtype.ext (hfx y y.property ((hy : H y = c).trans (hc.symm.trans hf0))))
          (n + 1) =
        (SignType.sign A.det : ℤ) • localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
          (⟨fun y : V ↦ c + (y - φ z), by fun_prop⟩ : C(V, F)) (S := {⟨φ z, hzV⟩}) (T := {c})
          (by
            rintro y hy
            exact Subtype.ext (sub_eq_zero.1 (add_eq_left.1 hy))) (n + 1) := by
    rintro _ rfl
    exact localHomologyMap_domRestrict_eq_sign_det_smul_of_hasFDerivAt _ (hVo.mem_nhds hzV) hHV hA
      hdet (fun y hy h ↦ hfx y hy (h.trans hf0)) (n + 1)
  -- The translated chart `τ y = φ y - φ z` on the source of `φ`, which reads `oN z` as the local
  -- orientation selected by `ω` by `hφ`.
  let τ : C(φ.source, F) := ⟨fun x ↦ φ x - φ z, φ.continuousOn.domRestrict.sub continuous_const⟩
  have hτz : τ ⁻¹' {0} ⊆ {⟨z, hUφ hz⟩} := by
    rintro x hx
    exact Subtype.ext (φ.injOn x.property (hUφ hz) (sub_eq_zero.1 hx))
  have hUz' : ContinuousMap.inclusion hUφ ⁻¹' {⟨z, hUφ hz⟩} ⊆ {⟨z, hz⟩} := by
    rintro x (hx : _ = _)
    exact Subtype.ext (congrArg Subtype.val hx :)
  -- On local homology, `g ∘ φU` acts as `sign (det A)` times the restriction of `τ` to `U`: this is
  -- `key` composed with `φU`, since `φU` followed by the translation by `-φ z` is `τ` on `U`.
  have hmor : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (g.comp φU) (S := {⟨z, hz⟩})
      (T := {0}) ((preimage_mono hg).trans hφU) (n + 1) =
      (SignType.sign A.det : ℤ) • localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (τ.comp (ContinuousMap.inclusion hUφ)) ((preimage_mono hτz).trans hUz') (n + 1) := by
    have hτ : (⟨fun y : V ↦ (0 : F) + (y - φ z), by fun_prop⟩ : C(V, F)).comp φU =
        τ.comp (ContinuousMap.inclusion hUφ) :=
      ContinuousMap.ext fun _ ↦ zero_add _
    rw [← localHomologyMap_comp _ φU g hφU hg, key hf0, Preadditive.comp_zsmul]
    -- The composite produced by `key` does not match `localHomologyMap_comp` syntactically.
    erw [localHomologyMap_comp]
    -- `hτ` also rewrites the map inside the dependent preimage condition, which `rw` cannot.
    simp only [hτ]
  -- Integer multiples of morphisms of `ℤ`-modules act on elements by the multiple.
  have hsmul : ∀ (c : ℤ) {X Y : ModuleCat.{0} ℤ} (u : X ⟶ Y) (v : X), (c • u) v = c • u v :=
    fun _ _ _ _ _ ↦ rfl
  -- The map `σ` is `g ∘ φU`, which carries `oN z` to `sign (det A)` times the local orientation
  -- selected by `ω`: the inclusion of `U` into the source of `φ` carries the local orientation of
  -- `U` at `z` to that of the source, which `τ` carries to the one selected by `ω`.
  obtain rfl : σ = g.comp φU := ContinuousMap.ext fun x ↦ (hH x).symm
  rw [hmor, hsmul, ← localHomologyMap_comp _ _ τ hUz' hτz, ConcreteCategory.comp_apply,
    φ.open_source.localHomologyMap_inclusion_localOrientationEquiv_symm hU hUφ hz (oN z) hUz', hφ]

end HomologicalOrientation

namespace VectorBundleOrientation

/-- **The local intersection number with the zero section at a transverse point is the sign of the
Jacobian.** Let `h : U → E` be a continuous map on an open neighbourhood `U` of `z`, inside the
source of a chart `φ` of `N` with values in `F`, which meets the zero section at `z` and nowhere
else in `U`. Let `e` be a linear trivialization whose base set contains every `π (h x)` and
which reads the orientation of each fibre `E_(π (h x))` as the orientation `ω` of `F`, and
suppose that `φ`, followed by the translation taking `φ z` to the origin, carries the local
orientation `oN z` to the local orientation of `F` selected by `ω`. If the fibre coordinate of
`h` read in `φ`, a map `H : F → F` with `H (φ x) = (e (h x)).2` for `x ∈ U`, is differentiable
at `φ z` with derivative `A` of nonzero determinant, then the pull-back of the Thom class along
`h : (U, U ∖ {z}) ⟶ (E, E₀)`, paired with `oN z` read in `Hₙ₊₁(U, U ∖ {z}; ℤ)` through excision,
is `sign (det A)`. -/
theorem singularKronecker_thomPairMapOfNeZero_thomClass_eq_sign_det
    (φ : OpenPartialHomeomorph N F) {z : N} {U : Set N} (hU : IsOpen U) (hz : z ∈ U)
    (hUφ : U ⊆ φ.source) (h : C(U, TotalSpace F E))
    (hh : ∀ x ∉ ({⟨z, hz⟩} : Set U), (h x).snd ≠ 0) (hhz : (h ⟨z, hz⟩).snd = 0)
    (hUe : ∀ x, (h x).proj ∈ e.baseSet) {ω : Orientation ℝ F (Fin (n + 1))}
    (ho : ∀ x, e.mapOrientation (Fin (n + 1)) (hUe x) (o (h x).proj) = ω)
    (hφ : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (⟨fun x : φ.source ↦ φ x - φ z, φ.continuousOn.domRestrict.sub continuous_const⟩ :
          C(φ.source, F)) (S := {⟨z, hUφ hz⟩}) (T := {0})
        (by
          rintro x hx
          exact Subtype.ext (φ.injOn x.property (hUφ hz) (sub_eq_zero.1 hx))) (n + 1)
        ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hUφ hz⟩
          (n + 1)).symm (oN z)).val =
      (ω.localOrientation hF).val)
    {H : F → F} (hH : ∀ x : U, H (φ x) = (e (h x)).2) {A : F →L[ℝ] F}
    (hA : HasFDerivAt H A (φ z)) (hdet : A.det ≠ 0) :
    (((TopPair.ofSubset ({⟨z, hz⟩}ᶜ : Set (TopCat.of U))).singularKronecker ℤ (n + 1)
        (TopPair.singularCohomologyMap (thomPairMapOfNeZero h hh) (n + 1)
          (o.thomClass hF))).hom
        ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ))
          hU.isOpenEmbedding_subtypeVal ⟨z, hz⟩ (n + 1)).inv (oN z).val)).down =
      SignType.sign A.det := by
  -- The fibre coordinate `σ x = (e (h x)).2` of `h`, a map of pairs `(U, U ∖ {z}) ⟶ (F, F ∖ {0})`.
  obtain ⟨σ, hσ⟩ : ∃ σ : C(U, F), ∀ x, σ x = (e (h x)).2 :=
    ⟨⟨fun x ↦ (e (h x)).2, continuous_snd.comp
      (e.continuousOn.comp_continuous h.continuous fun x ↦ e.mem_source.2 (hUe x))⟩, fun _ ↦ rfl⟩
  have hσz : σ ⁻¹' ({0} : Set F) ⊆ {⟨z, hz⟩} := fun x hx ↦
    by_contra fun hne ↦ (e.snd_apply_ne_zero_iff ℝ (hUe x)).2 (hh x hne) ((hσ x).symm.trans hx)
  -- The pairing is that of the generator selected by `ω` with the image of `oN z` under `σ`.
  have hpair : (((TopPair.ofSubset ({⟨z, hz⟩}ᶜ : Set (TopCat.of U))).singularKronecker ℤ (n + 1)
        (TopPair.singularCohomologyMap (thomPairMapOfNeZero h hh) (n + 1)
          (o.thomClass hF))).hom
        ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ))
          hU.isOpenEmbedding_subtypeVal ⟨z, hz⟩ (n + 1)).inv (oN z).val)) =
      ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularKronecker ℤ (n + 1)
        (ω.localCohomologyClass hF)).hom
        (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) σ hσz (n + 1)
          ((hU.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hz⟩ (n + 1)).symm
            (oN z)).val) := by
    rw [o.singularCohomologyMap_thomPairMapOfNeZero_thomClass_of_mapsTo hF h e
      (W := range fun x ↦ (h x).proj) (by rintro _ ⟨x, rfl⟩; exact hUe x) (fun x ↦ ⟨x, rfl⟩)
      (by rintro _ ⟨x, rfl⟩; exact ho x) hh σ hσ,
      TopPair.singularKronecker_naturality, ModuleCat.hom_comp, LinearMap.comp_apply,
      IsOpenEmbedding.coe_localOrientationEquiv_symm, localHomologyMap_def]
  rw [hpair, oN.localHomologyMap_localOrientationEquiv_symm_eq_sign_det_smul hF φ hU hz hUφ hφ σ hσz
    ((hσ _).trans ((e.snd_apply_eq_zero_iff ℝ (hUe _)).2 hhz)) (fun x ↦ (hH x).trans (hσ x).symm)
    hA hdet, ω.kronecker_localCohomologyClass_zsmul hF]

end VectorBundleOrientation

namespace HomologicalOrientation

variable {X : Type} [TopologicalSpace X] {f : C(B, X)} {Φ : C(TotalSpace F E, X)}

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
          C(φ.source, F)) (S := {⟨z, hUφ hz⟩}) (T := {0})
        (by
          rintro x hx
          exact Subtype.ext (φ.injOn x.property (hUφ hz) (sub_eq_zero.1 hx))) (n + 1)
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
  exact o.singularKronecker_thomPairMapOfNeZero_thomClass_eq_sign_det hF oN e φ hU hz hUφ h _
    (by rw [hzb]; rfl) hUe ho hφ hH hA hdet

end HomologicalOrientation

end TauCeti
