/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Jet

/-!
# Families of points constant to first order, and analytic immersions

Let `φ : P → X(𝕜)` be a family of `𝕜`-points of a scheme `X` over `k`, for a nontrivially normed
field `𝕜` such as `ℂ`. The family is *constant to first order* at `w` in the direction `v` if its
jet at `w` in the direction `v` is the constant point `φ w` over the dual numbers `𝕜[ε]`
(`TauCeti.SchemePointTopology.IsFirstOrderConstAt`): for every regular function `s` near `φ w`, the
derivative of `z ↦ s (φ z)` at `w` vanishes on `v`. The family is an *analytic immersion* at `w` if
it is analytic at `w` and constant to first order at `w` only in the direction `0`
(`TauCeti.SchemePointTopology.IsAnalyticImmersionAt`); for `𝕜 = ℂ` this is a holomorphic immersion.

The directions in which a family is constant to first order form a subspace, and constancy to
first order obeys the chain rule of jets, for morphisms of schemes and, for families analytic at
the image of the parameter, for maps of parameter spaces differentiable at the parameter.

## Main definitions

* `TauCeti.SchemePointTopology.IsFirstOrderConstAt`: a family is constant to first order at `w` in
  a direction.
* `TauCeti.SchemePointTopology.IsAnalyticImmersionAt`: a family is an analytic immersion at `w`.

## Main results

* `TauCeti.SchemePointTopology.isFirstOrderConstAt_iff`,
  `TauCeti.SchemePointTopology.IsAnalyticFamilyAt.isFirstOrderConstAt_iff_of_isAffineOpen`,
  `TauCeti.SchemePointTopology.isFirstOrderConstAt_homEquivAlgHom_symm_iff`: constancy to first
  order in terms of derivatives of the values of regular functions; of those on one affine open
  neighbourhood, for an analytic family; and of the coordinates, on an affine scheme, for
  analytic coordinates.
* `TauCeti.SchemePointTopology.IsFirstOrderConstAt.add`,
  `TauCeti.SchemePointTopology.IsFirstOrderConstAt.smul`,
  `TauCeti.SchemePointTopology.isFirstOrderConstAt_zero`: the directions of constancy to first
  order form a subspace.
* `TauCeti.SchemePointTopology.IsFirstOrderConstAt.map`,
  `TauCeti.SchemePointTopology.isFirstOrderConstAt_comp_iff`: the chain rule, for morphisms of
  schemes, and for maps of parameter spaces differentiable at the parameter when the family is
  analytic at its image.
* `TauCeti.SchemePointTopology.IsFirstOrderConstAt.fderiv_comp_apply_eq_zero`: along a family
  continuous at `w` and constant to first order in a direction, the derivative of a map given by
  regular functions vanishes on that direction.
* `TauCeti.SchemePointTopology.isAnalyticImmersionAt_homEquivAlgHom_symm_iff`: on an affine
  scheme, a family is an analytic immersion exactly when its coordinates are analytic and their
  derivatives vanish together only on the direction `0`.
* `TauCeti.SchemePointTopology.IsAnalyticImmersionAt.of_map`,
  `TauCeti.SchemePointTopology.IsAnalyticImmersionAt.comp`: a family analytic at `w` whose image
  under a morphism is an immersion at `w` is an immersion at `w`, and immersions compose with maps
  of parameter spaces analytic at the parameter with injective derivative there.

## References

* Compare `New.IsHolomorphicImmersionAt` (`Lib/Shimura/Uniformisation/HolomorphicFamilies`, in the
  folder `grh` of https://github.com/lsernau/grh-lean, commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), cited for
  holomorphic immersions of families of complex points.
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing Topology Filter TrivSqZeroExt

open scoped DualNumber

universe u

namespace TauCeti.SchemePointTopology

variable {k 𝕜 : Type u} [CommRing k] [NontriviallyNormedField 𝕜] [Algebra k 𝕜]
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  {φ : P → Points (R := 𝕜) f} {w v : P}

/-! ### Families constant to first order, and immersions -/

/-- A family `φ` of `𝕜`-points is **constant to first order** at `w` in the direction `v` if the
constant point `φ w` over `𝕜[ε]` is a jet of `φ` at `w` in the direction `v`. -/
def IsFirstOrderConstAt (φ : P → Points (R := 𝕜) f) (w v : P) : Prop :=
  IsJet φ w v (mapAlgHom (inlAlgHom k 𝕜 𝕜) (φ w))

/-- The defining property of a family constant to first order. -/
theorem isFirstOrderConstAt_iff_isJet :
    IsFirstOrderConstAt φ w v ↔ IsJet φ w v (mapAlgHom (inlAlgHom k 𝕜 𝕜) (φ w)) :=
  Iff.rfl

/-- The value of a regular function `s` at the constant point `φ w` over `𝕜[ε]` is the
first-order expansion of `z ↦ s (φ z)` at `w` in the direction `v` exactly when the derivative of
`z ↦ s (φ z)` at `w` vanishes on `v`. -/
theorem sectionValue_mapAlgHom_inl_eq_jetDualNumber_iff {U : X.Opens} (s : Γ(X, U)) :
    (mapAlgHom (inlAlgHom k 𝕜 𝕜) (φ w)).val.sectionValue s =
        jetDualNumber (fun z ↦ (φ z).val.sectionValue s) w v ↔
      fderiv 𝕜 (fun z ↦ (φ z).val.sectionValue s) w v = 0 := by
  rw [← inl_eq_jetDualNumber_iff (g := fun z ↦ (φ z).val.sectionValue s)]
  by_cases hU : (φ w).val (closedPoint 𝕜) ∈ U
  · -- The value at the constant point is the value at `φ w`, without `ε` term.
    rw [mapAlgHom_val, Scheme.Hom.sectionValue_specMap_comp _ _
      (Scheme.preimage_eq_top_of_closedPoint_mem _ hU)]
    simp
  · -- Off `U` both values are `0` by convention: the constant point has the closed point of `φ w`,
    -- since `Spec 𝕜` has one point.
    have e : Spec.map (CommRingCat.ofHom (inlAlgHom k 𝕜 𝕜).toRingHom) (closedPoint 𝕜[ε]) =
        closedPoint 𝕜 := Subsingleton.elim _ _
    have h : (mapAlgHom (inlAlgHom k 𝕜 𝕜) (φ w)).val (closedPoint 𝕜[ε]) ∉ U := by
      rw [mapAlgHom_val]
      -- `▸` unfolds the composition (`Scheme.Hom.comp_apply`) to rewrite along `e`.
      exact fun h' ↦ hU (e ▸ h')
    rw [Scheme.Hom.sectionValue_of_apply_closedPoint_notMem _ h,
      Scheme.Hom.sectionValue_of_apply_closedPoint_notMem _ hU, inl_zero]

/-- A family is constant to first order at `w` in the direction `v` exactly when, for every
regular function `s` near `φ w`, the derivative of `z ↦ s (φ z)` at `w` vanishes on `v`. -/
theorem isFirstOrderConstAt_iff :
    IsFirstOrderConstAt φ w v ↔ ∀ U : X.Opens, (φ w).val (closedPoint 𝕜) ∈ U → ∀ s : Γ(X, U),
      fderiv 𝕜 (fun z ↦ (φ z).val.sectionValue s) w v = 0 :=
  isJet_iff.trans <| forall₃_congr fun _ _ s ↦ sectionValue_mapAlgHom_inl_eq_jetDualNumber_iff s

/-- For a family analytic at `w`, constancy to first order is tested on the regular functions on
one affine open neighbourhood of `φ w`. -/
theorem IsAnalyticFamilyAt.isFirstOrderConstAt_iff_of_isAffineOpen (hφ : IsAnalyticFamilyAt φ w)
    {U : X.Opens} (hU : IsAffineOpen U) (hw : (φ w).val (closedPoint 𝕜) ∈ U) :
    IsFirstOrderConstAt φ w v ↔
      ∀ s : Γ(X, U), fderiv 𝕜 (fun z ↦ (φ z).val.sectionValue s) w v = 0 :=
  (hφ.isJet_iff_of_isAffineOpen hU hw).trans
    (forall_congr' sectionValue_mapAlgHom_inl_eq_jetDualNumber_iff)

/-- Every family is constant to first order in the direction `0`. -/
@[simp]
theorem isFirstOrderConstAt_zero (φ : P → Points (R := 𝕜) f) (w : P) :
    IsFirstOrderConstAt φ w 0 :=
  isJet_zero_right

/-- A constant family is constant to first order in every direction. -/
@[simp]
theorem isFirstOrderConstAt_const (x : Points (R := 𝕜) f) (w v : P) :
    IsFirstOrderConstAt (fun _ ↦ x) w v :=
  isJet_const x

namespace IsFirstOrderConstAt

variable {v' : P}

/-- The directions in which a family is constant to first order are closed under addition. -/
theorem add (h : IsFirstOrderConstAt φ w v) (h' : IsFirstOrderConstAt φ w v') :
    IsFirstOrderConstAt φ w (v + v') :=
  isFirstOrderConstAt_iff.2 fun U hU s ↦ by
    rw [map_add, isFirstOrderConstAt_iff.1 h U hU s, isFirstOrderConstAt_iff.1 h' U hU s,
      add_zero]

/-- The directions in which a family is constant to first order are closed under scalar
multiplication. -/
theorem smul (h : IsFirstOrderConstAt φ w v) (c : 𝕜) : IsFirstOrderConstAt φ w (c • v) :=
  isFirstOrderConstAt_iff.2 fun U hU s ↦ by
    rw [map_smul, isFirstOrderConstAt_iff.1 h U hU s, smul_zero]

/-- The image under a morphism of schemes over `k` of a family constant to first order is constant
to first order. -/
theorem map {Y : Scheme.{u}} {fY : Y ⟶ Spec (.of k)} (h : IsFirstOrderConstAt φ w v) (g : X ⟶ Y)
    (hg : g ≫ fY = f) : IsFirstOrderConstAt (fun z ↦ map g hg (φ z)) w v := by
  rw [isFirstOrderConstAt_iff_isJet, ← map_mapAlgHom]
  exact IsJet.map h g hg

/-- **Derivatives in coordinates.** Let `φ` be continuous at `w` (for instance analytic at `w`) and
constant to first order at `w` in the direction `v`, and let `g` be a map from the points to `𝕜ᶥ`
that is given, near `φ w`, by regular functions `t i` on an open `U` containing `φ w`. Then the
derivative of `g ∘ φ` at `w` vanishes on `v`. -/
theorem fderiv_comp_apply_eq_zero {ι : Type*} [Finite ι] {U : X.Opens} {t : ι → Γ(X, U)}
    {g : Points (R := 𝕜) f → ι → 𝕜} (h : IsFirstOrderConstAt φ w v) (hφ : ContinuousAt φ w)
    (hU : (φ w).val (closedPoint 𝕜) ∈ U)
    (hg : g =ᶠ[𝓝 (φ w)] fun y i ↦ y.val.sectionValue (t i)) :
    fderiv 𝕜 (g ∘ φ) w v = 0 := by
  have := Fintype.ofFinite ι
  rw [(hg.comp_tendsto hφ).fderiv_eq, Function.comp_def]
  by_cases hd : ∀ i, DifferentiableAt 𝕜 (fun z ↦ (φ z).val.sectionValue (t i)) w
  · rw [fderiv_pi hd]
    funext i
    exact isFirstOrderConstAt_iff.mp h U hU (t i)
  · -- otherwise `g ∘ φ` is not differentiable at `w`, and its derivative is `0` by convention
    simp [fderiv_zero_of_not_differentiableAt (mt differentiableAt_pi.mp hd)]

end IsFirstOrderConstAt

/-- For a family `φ` analytic at `c q` and a map `c` of parameter spaces with derivative `c'` at
`q`, the family `φ ∘ c` is constant to first order at `q` in the direction `u` exactly when `φ` is
constant to first order at `c q` in the direction `c' u`. -/
theorem isFirstOrderConstAt_comp_iff {Q : Type*} [NormedAddCommGroup Q] [NormedSpace 𝕜 Q]
    {c : Q → P} {c' : Q →L[𝕜] P} {q u : Q} (hφ : IsAnalyticFamilyAt φ (c q))
    (hc : HasFDerivAt c c' q) :
    IsFirstOrderConstAt (φ ∘ c) q u ↔ IsFirstOrderConstAt φ (c q) (c' u) :=
  isJet_comp_iff hφ hc

/-- **Constancy to first order on an affine scheme.** A family `φ` of `k`-algebra homomorphisms
`A → 𝕜` with analytic coordinates, seen as a family of `𝕜`-points of `Spec A`, is constant to first
order at `w` in the direction `v` if and only if the derivative at `w` of every coordinate
`z ↦ φ z a` vanishes on `v`. -/
theorem isFirstOrderConstAt_homEquivAlgHom_symm_iff {A : Type u} [CommRing A] [Algebra k A]
    {φ : P → A →ₐ[k] 𝕜} {w v : P} (hφ : ∀ a : A, AnalyticAt 𝕜 (fun z ↦ φ z a) w) :
    IsFirstOrderConstAt (f := Spec.algebraMap k A) (fun z ↦ Spec.homEquivAlgHom.symm (φ z)) w v ↔
      ∀ a : A, fderiv 𝕜 (fun z ↦ φ z a) w v = 0 := by
  rw [(isAnalyticFamilyAt_homEquivAlgHom_symm_iff.2 hφ).isFirstOrderConstAt_iff_of_isAffineOpen
    (isAffineOpen_top (Spec (.of A))) trivial]
  refine ⟨fun h a ↦ ?_, fun h s ↦ ?_⟩
  · simpa only [Scheme.Hom.sectionValue_homEquivAlgHom_symm, Iso.inv_hom_id_apply] using
      h ((Scheme.ΓSpecIso (.of A)).inv a)
  · simpa only [Scheme.Hom.sectionValue_homEquivAlgHom_symm] using
      h ((Scheme.ΓSpecIso (.of A)).hom s)

/-- A family `φ` of `𝕜`-points is an **analytic immersion at** `w` if it is analytic at `w` and
constant to first order at `w` only in the direction `0`. For `𝕜 = ℂ` it is a *holomorphic
immersion at* `w`. -/
def IsAnalyticImmersionAt (φ : P → Points (R := 𝕜) f) (w : P) : Prop :=
  IsAnalyticFamilyAt φ w ∧ ∀ v, IsFirstOrderConstAt φ w v → v = 0

/-- The defining property of an analytic immersion at a parameter. -/
theorem isAnalyticImmersionAt_iff :
    IsAnalyticImmersionAt φ w ↔
      IsAnalyticFamilyAt φ w ∧ ∀ v, IsFirstOrderConstAt φ w v → v = 0 :=
  Iff.rfl

/-- **Analytic immersions into an affine scheme.** A family `φ` of `k`-algebra homomorphisms
`A → 𝕜`, seen as a family of `𝕜`-points of `Spec A`, is an analytic immersion at `w` if and only if
every coordinate `z ↦ φ z a` is analytic at `w` and the only direction on which the derivatives at
`w` of all coordinates vanish is `0`. -/
theorem isAnalyticImmersionAt_homEquivAlgHom_symm_iff {A : Type u} [CommRing A] [Algebra k A]
    {φ : P → A →ₐ[k] 𝕜} {w : P} :
    IsAnalyticImmersionAt (f := Spec.algebraMap k A)
        (fun z ↦ Spec.homEquivAlgHom.symm (φ z)) w ↔
      (∀ a : A, AnalyticAt 𝕜 (fun z ↦ φ z a) w) ∧
        ∀ v, (∀ a : A, fderiv 𝕜 (fun z ↦ φ z a) w v = 0) → v = 0 := by
  rw [isAnalyticImmersionAt_iff, isAnalyticFamilyAt_homEquivAlgHom_symm_iff]
  exact and_congr_right fun hφ ↦ forall_congr' fun _ ↦
    imp_congr_left (isFirstOrderConstAt_homEquivAlgHom_symm_iff hφ)

namespace IsAnalyticImmersionAt

/-- An analytic immersion at `w` is analytic at `w`. -/
theorem isAnalyticFamilyAt (h : IsAnalyticImmersionAt φ w) : IsAnalyticFamilyAt φ w :=
  h.1

/-- An analytic immersion at `w` is constant to first order at `w` only in the direction `0`. -/
theorem eq_zero (h : IsAnalyticImmersionAt φ w) (hv : IsFirstOrderConstAt φ w v) : v = 0 :=
  h.2 v hv

/-- A family analytic at `w` whose image under a morphism of schemes is an analytic immersion at
`w` is an analytic immersion at `w`. -/
theorem of_map {Y : Scheme.{u}} {fY : Y ⟶ Spec (.of k)} (hφ : IsAnalyticFamilyAt φ w) (g : X ⟶ Y)
    (hg : g ≫ fY = f) (h : IsAnalyticImmersionAt (fun z ↦ map g hg (φ z)) w) :
    IsAnalyticImmersionAt φ w :=
  ⟨hφ, fun _ hv ↦ h.eq_zero (hv.map g hg)⟩

/-- An analytic immersion at `c q` composed with a map `c` of parameter spaces that is analytic at
`q` with injective derivative there is an analytic immersion at `q`. -/
theorem comp {Q : Type*} [NormedAddCommGroup Q] [NormedSpace 𝕜 Q] {c : Q → P} {q : Q}
    (h : IsAnalyticImmersionAt φ (c q)) (hc : AnalyticAt 𝕜 c q)
    (hinj : Function.Injective (fderiv 𝕜 c q)) : IsAnalyticImmersionAt (φ ∘ c) q :=
  ⟨h.1.comp_analyticAt hc, fun _ hu ↦ (injective_iff_map_eq_zero _).1 hinj _ <|
    h.eq_zero ((isFirstOrderConstAt_comp_iff h.1 hc.differentiableAt.hasFDerivAt).1 hu)⟩

end IsAnalyticImmersionAt

end TauCeti.SchemePointTopology
