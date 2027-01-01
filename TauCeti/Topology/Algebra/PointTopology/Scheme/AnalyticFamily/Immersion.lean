/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Jet
import TauCeti.Algebra.TrivSqZeroExt.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Thickening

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
the image of the parameter, for maps of parameter spaces differentiable at the parameter. For a
family with a jet in a direction, in particular for a family analytic at the parameter, a formally
unramified morphism, such as a closed immersion, neither creates nor destroys constancy to first
order in that direction: two `𝕜[ε]`-points with the same reduction and the same image under it are
equal.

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
* `TauCeti.SchemePointTopology.isAnalyticImmersionAt_homEquivAlgHom_symm_iff`: on an affine
  scheme, a family is an analytic immersion exactly when its coordinates are analytic and their
  derivatives vanish together only on the direction `0`.
* `TauCeti.SchemePointTopology.IsAnalyticImmersionAt.eq_of_isJet`: directions with a common jet of
  an analytic immersion are equal.
* `TauCeti.SchemePointTopology.IsAnalyticImmersionAt.of_map`,
  `TauCeti.SchemePointTopology.IsAnalyticImmersionAt.comp`: a family analytic at `w` whose image
  under a morphism is an immersion at `w` is an immersion at `w`, and immersions compose with maps
  of parameter spaces analytic at the parameter with injective derivative there.
* `TauCeti.SchemePointTopology.IsJet.isFirstOrderConstAt_map_iff`: constancy to first order in a
  direction in which the family has a jet is unchanged by formally unramified morphisms.
* `TauCeti.SchemePointTopology.isFirstOrderConstAt_map_iff`,
  `TauCeti.SchemePointTopology.isAnalyticImmersionAt_map_iff`: for an analytic family, constancy to
  first order and being an analytic immersion are unchanged by formally unramified morphisms.

## References

* Compare `New.IsHolomorphicImmersionAt` (`Lib/Shimura/Uniformisation/HolomorphicFamilies`, in the
  folder `grh` of https://github.com/lsernau/grh-lean, commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), cited for
  holomorphic immersions of families of complex points.
* `TauCeti.SchemePointTopology.IsAnalyticImmersionAt.eq_of_isJet` is adapted from
  `New.IsHolomorphicImmersionAt.eq_of_isJet_applyₗ_eq` in
  `src/Lib/Shimura/IntegralModel/TowerExistence.lean` of the Riemann Hypothesis project of the Lean
  community (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit
  `bc0e48a9c6`), which descends from grh-lean (https://github.com/lsernau/grh-lean).
* A. Grothendieck, *Éléments de géométrie algébrique* IV₄, §17.1, for the infinitesimal lifting
  definition of formally unramified morphisms.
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
  · -- Off `U` both values are `0` by convention: the constant point is supported at `φ w`.
    have : IsLocalHom (inlAlgHom k 𝕜 𝕜) := ⟨fun _ h ↦ isUnit_inl_iff.1 h⟩
    have h : (mapAlgHom (inlAlgHom k 𝕜 𝕜) (φ w)).val (closedPoint 𝕜[ε]) ∉ U := by
      rwa [mapAlgHom_val_closedPoint]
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

/-- **The jets of an analytic immersion determine the direction**: at a parameter `w` at which `φ`
is an analytic immersion, directions `v` and `v'` with a common jet of `φ` are equal. -/
theorem eq_of_isJet {v' : P} {x : Points (R := 𝕜[ε]) f} (h : IsAnalyticImmersionAt φ w)
    (hx : IsJet φ w v x) (hx' : IsJet φ w v' x) : v = v' :=
  sub_eq_zero.1 <| h.eq_zero <| isFirstOrderConstAt_iff.2 fun U hU s ↦ by
    have h₁ := congrArg TrivSqZeroExt.snd ((isJet_iff.1 hx U hU s).symm.trans
      (isJet_iff.1 hx' U hU s))
    rw [snd_jetDualNumber, snd_jetDualNumber] at h₁
    rw [map_sub, h₁, sub_self]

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

/-! ### Formally unramified morphisms -/

/-- **Formally unramified morphisms reflect constancy to first order.** Let `φ` be a family of
points with a jet at `w` in the direction `v`, and `g` a formally unramified morphism, for instance
an immersion. The image of `φ` under `g` is constant to first order at `w` in the direction `v`
exactly when `φ` is. -/
theorem IsJet.isFirstOrderConstAt_map_iff {Y : Scheme.{u}} {fY : Y ⟶ Spec (.of k)}
    {x : Points (R := 𝕜[ε]) f} (hx : IsJet φ w v x) (g : X ⟶ Y) (hg : g ≫ fY = f)
    [FormallyUnramified g] :
    IsFirstOrderConstAt (fun z ↦ SchemePointTopology.map g hg (φ z)) w v ↔
      IsFirstOrderConstAt φ w v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map g hg⟩
  -- the jet of `φ` and the constant point `φ w` agree modulo `ε`, and have the same image in `Y`
  have hgx := (hx.map g hg).unique (isFirstOrderConstAt_iff_isJet.1 h)
  rw [← map_mapAlgHom] at hgx
  have hred : mapAlgHom (fstHom k 𝕜 𝕜) x =
      mapAlgHom (fstHom k 𝕜 𝕜) (mapAlgHom (inlAlgHom k 𝕜 𝕜) (φ w)) := by
    rw [hx.mapAlgHom_fstHom, mapAlgHom_mapAlgHom, fstHom_comp_inlAlgHom, mapAlgHom_id]
  -- so they are equal, as `g` is formally unramified
  have : TauCeti.AlgebraicGeometry.IsFirstOrderThickening
      (Spec.map (CommRingCat.ofHom (fstHom k 𝕜 𝕜).toRingHom)) :=
    TauCeti.AlgebraicGeometry.IsFirstOrderThickening.SpecMap_fstHom
  have hxw : x = mapAlgHom (inlAlgHom k 𝕜 𝕜) (φ w) :=
    Subtype.ext <| FormallyUnramified.hom_ext _
      (TauCeti.AlgebraicGeometry.IsFirstOrderThickening.isNilpotent_ker _) g
      (by simpa only [mapAlgHom_val] using congrArg Subtype.val hred)
      (by simpa only [map_val] using congrArg Subtype.val hgx)
  exact isFirstOrderConstAt_iff_isJet.2 (hxw ▸ hx)

/-- For a family of points analytic at `w`, constancy to first order at `w` in any direction is
preserved and reflected by formally unramified morphisms. -/
theorem isFirstOrderConstAt_map_iff {Y : Scheme.{u}} {fY : Y ⟶ Spec (.of k)}
    (hφ : IsAnalyticFamilyAt φ w) (g : X ⟶ Y) (hg : g ≫ fY = f) [FormallyUnramified g] :
    IsFirstOrderConstAt (fun z ↦ map g hg (φ z)) w v ↔ IsFirstOrderConstAt φ w v :=
  let ⟨_, hx⟩ := hφ.exists_isJet v
  hx.isFirstOrderConstAt_map_iff g hg

/-- **Formally unramified morphisms preserve and reflect analytic immersions.** The image of a
family of points analytic at `w` under a formally unramified morphism, for instance an immersion of
schemes, is an analytic immersion at `w` exactly when the family is. -/
theorem isAnalyticImmersionAt_map_iff {Y : Scheme.{u}} {fY : Y ⟶ Spec (.of k)}
    (hφ : IsAnalyticFamilyAt φ w) (g : X ⟶ Y) (hg : g ≫ fY = f) [FormallyUnramified g] :
    IsAnalyticImmersionAt (fun z ↦ map g hg (φ z)) w ↔ IsAnalyticImmersionAt φ w := by
  simp only [isAnalyticImmersionAt_iff, isFirstOrderConstAt_map_iff hφ g hg, hφ, hφ.map g hg]

end TauCeti.SchemePointTopology
