/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.DualNumber
public import TauCeti.AlgebraicGeometry.Scheme.OverPoints
public import TauCeti.AlgebraicGeometry.Scheme.SectionValue
public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import TauCeti.Topology.Algebra.PointTopology.Functoriality

import TauCeti.AlgebraicGeometry.RationalPoint.Basic

/-!
# The chart topology on scheme-valued points

For a scheme `X` over `Spec k`, its `R`-points are morphisms `Spec R → X` over `Spec k`.
Give them the final topology for all affine open charts, whose point spaces carry the
coordinate-evaluation topology. This construction uses no finiteness assumptions.

The topology agrees with the evaluation topology when `X` is affine. If `R` is local,
every point belongs to an affine chart: an affine neighbourhood of the image of the closed
point contains the whole image of `Spec R`. These are the normalization and covering
properties needed to glue affine point spaces. This file does not assert that the charts
are open embeddings; that additional assertion requires open units and continuous inversion
on the units of `R`.

The affine comparison uses Mathlib's `Spec.homEquivAlgHom`, rather than another
algebraic dictionary between affine-scheme points and algebra homomorphisms. Morphisms
over the base act on points by composition; the chart injectivity and range criteria
follow from those for this general action. At the chart point of an affine open `W` given by an
algebra homomorphism `a`, a regular function takes the value of `a` at its restriction to `W`
(`TauCeti.SchemePointTopology.sectionValue_chartPoint`); over a local ring, the value of the
image of a polynomial under a map `k[Xᵢ] → Γ(X, W)` is the polynomial evaluated at the values of
the images of the variables (`TauCeti.SchemePointTopology.sectionValue_algebraMap_eq_aeval`).

The points (`TauCeti.SchemePointTopology.Points`) are also the morphisms from `Spec R` to `X` in
the category of schemes over `Spec k` (`TauCeti.SchemePointTopology.overHomEquiv`, both in
`TauCeti.AlgebraicGeometry.Scheme.OverPoints`); under this identification both actions on points,
of a morphism over the base and of a homomorphism of coefficient algebras, are compositions.

## References

* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Prop. 3.1 and its proof,
  pp. 3–4.
-/

public section

open CategoryTheory AlgebraicGeometry Topology
open scoped DualNumber TauCeti.PointTopology

universe u

namespace TauCeti.SchemePointTopology

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- A scheme whose structure morphism is a monomorphism, for instance the base `Spec k` itself,
has at most one `R`-point. -/
instance [Mono f] : Subsingleton (Points (R := R) f) :=
  ⟨fun x y ↦ Subtype.ext ((cancel_mono f).mp (x.property.trans y.property.symm))⟩

/-- A scheme whose structure morphism is an isomorphism, for instance the base `Spec k` itself,
has exactly one `R`-point. -/
noncomputable instance [IsIso f] : Unique (Points (R := R) f) where
  default := ⟨Spec.algebraMap k R ≫ inv f, by simp⟩
  uniq _ := Subsingleton.elim _ _

/-- The rational points of a scheme over a field are determined by their images. No finiteness
assumption on the scheme is needed. -/
theorem Points.ext_of_apply_closedPoint_eq {K : Type u} [Field K] {f : X ⟶ Spec (.of K)}
    {x y : Points (R := K) f}
    (h : x.val (IsLocalRing.closedPoint K) = y.val (IsLocalRing.closedPoint K)) : x = y := by
  have := AlgebraicGeometry.isIso_residueFieldMap_of_section
    (x.property.trans (Spec.algebraMap_self K)) (IsLocalRing.closedPoint K)
  exact Subtype.ext (AlgebraicGeometry.hom_ext_of_isIso_residueFieldMap (f := f)
    (x.property.trans y.property.symm) h)

section Map

variable {Y : Scheme.{u}} {fX : X ⟶ Spec (.of k)} {fY : Y ⟶ Spec (.of k)}

/-- The map on scheme-valued points induced by a morphism over the base. -/
noncomputable def map (g : X ⟶ Y) (hg : g ≫ fY = fX) (x : Points (R := R) fX) :
    Points (R := R) fY :=
  ⟨x.val ≫ g, by rw [Category.assoc, hg, x.property]⟩

/-- The underlying morphism of the image of a point is its composite with `g`. -/
@[simp]
theorem map_val (g : X ⟶ Y) (hg : g ≫ fY = fX) (x : Points (R := R) fX) :
    (map g hg x).val = x.val ≫ g :=
  (rfl)

/-- A monomorphism of schemes is injective on points. -/
theorem map_injective (g : X ⟶ Y) (hg : g ≫ fY = fX) [Mono g] :
    Function.Injective (map (R := R) g hg) := by
  intro x y h
  exact Subtype.ext ((cancel_mono g).mp (congrArg Subtype.val h))

/-- The image of an open immersion on points consists exactly of the morphisms whose
image lies in the open subscheme. This algebraic statement needs no locality assumption. -/
theorem mem_range_map_iff (g : X ⟶ Y) (hg : g ≫ fY = fX) [IsOpenImmersion g]
    (y : Points (R := R) fY) :
    y ∈ Set.range (map g hg) ↔ Set.range y.val ⊆ Set.range g := by
  constructor
  · rintro ⟨x, rfl⟩ z ⟨p, rfl⟩
    exact ⟨_, Scheme.Hom.comp_apply _ _ p⟩
  · intro hy
    refine ⟨⟨IsOpenImmersion.lift g y.val hy, ?_⟩, ?_⟩
    · rw [← hg, ← Category.assoc, IsOpenImmersion.lift_fac, y.property]
    · exact Subtype.ext (IsOpenImmersion.lift_fac g y.val hy)

/-- Over a local ring, a point belongs to an open subscheme exactly when the image of
the closed point of its source does. -/
theorem mem_range_map_iff_closedPoint [IsLocalRing R]
    (g : X ⟶ Y) (hg : g ≫ fY = fX) [IsOpenImmersion g] (y : Points (R := R) fY) :
    y ∈ Set.range (map g hg) ↔ y.val (IsLocalRing.closedPoint R) ∈ g.opensRange := by
  rw [mem_range_map_iff]
  constructor
  · exact fun h ↦ h (Set.mem_range_self _)
  · intro hy z hz
    obtain ⟨p, rfl⟩ := hz
    exact ((IsLocalRing.specializes_closedPoint p).map y.val.continuous).mem_open
      g.opensRange.isOpen hy

end Map

section MapAlgHom

variable {f} {R' : Type u} [CommRing R'] [Algebra k R']

/-- The map on points induced by a homomorphism `ψ : R →ₐ[k] R'` of coefficient algebras: an
`R`-point `Spec R ⟶ X` gives an `R'`-point by composition with `Spec R' ⟶ Spec R`. -/
noncomputable def mapAlgHom (ψ : R →ₐ[k] R') (x : Points (R := R) f) : Points (R := R') f :=
  ⟨Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ x.val, by
    rw [Category.assoc, x.property]
    exact Spec.map_algHom_comp_map_algebraMap ψ⟩

/-- The underlying morphism of the image of a point under a homomorphism of coefficient algebras
is its composite with the morphism of spectra. -/
@[simp]
theorem mapAlgHom_val (ψ : R →ₐ[k] R') (x : Points (R := R) f) :
    (mapAlgHom ψ x).val = Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ x.val :=
  (rfl)

/-- A local homomorphism of local coefficient algebras does not change the point of `X` at which a
point is supported. -/
theorem mapAlgHom_val_closedPoint [IsLocalRing R] [IsLocalRing R'] (ψ : R →ₐ[k] R')
    [IsLocalHom ψ] (x : Points (R := R) f) :
    (mapAlgHom ψ x).val (IsLocalRing.closedPoint R') = x.val (IsLocalRing.closedPoint R) := by
  have : IsLocalHom (CommRingCat.ofHom ψ.toRingHom).hom := ⟨fun a ha ↦ IsUnit.of_map ψ a ha⟩
  rw [mapAlgHom_val, Scheme.Hom.comp_apply (Spec.map (CommRingCat.ofHom ψ.toRingHom)) x.val
    (IsLocalRing.closedPoint R'), Spec_closedPoint]

/-- A point with values in the dual numbers and its reduction modulo `ε` are supported at the same
point of `X`. -/
theorem mapAlgHom_fstHom_val_closedPoint {K : Type u} [Field K] [Algebra k K]
    (y : Points (R := K[ε]) f) :
    (mapAlgHom (TrivSqZeroExt.fstHom k K K) y).val (IsLocalRing.closedPoint K) =
      y.val (IsLocalRing.closedPoint K[ε]) :=
  have : IsLocalHom (TrivSqZeroExt.fstHom k K K) :=
    ⟨fun _ h ↦ TrivSqZeroExt.isUnit_iff_isUnit_fst.2 h⟩
  mapAlgHom_val_closedPoint _ y

/-- The action of a morphism of schemes on points commutes with a change of coefficient algebra. -/
theorem map_mapAlgHom {Y : Scheme.{u}} {fY : Y ⟶ Spec (.of k)} (g : X ⟶ Y) (hg : g ≫ fY = f)
    (ψ : R →ₐ[k] R') (x : Points (R := R) f) :
    map g hg (mapAlgHom ψ x) = mapAlgHom ψ (map g hg x) :=
  Subtype.ext (Category.assoc _ _ _)

/-- The identity of the coefficient algebra acts trivially on points. -/
@[simp]
theorem mapAlgHom_id (x : Points (R := R) f) : mapAlgHom (AlgHom.id k R) x = x :=
  Subtype.ext (by simp)

/-- Changing the coefficient algebra along `ψ` and then along `ψ'` is changing it along the
composite `ψ'.comp ψ`. -/
@[simp]
theorem mapAlgHom_mapAlgHom {R'' : Type u} [CommRing R''] [Algebra k R''] (ψ : R →ₐ[k] R')
    (ψ' : R' →ₐ[k] R'') (x : Points (R := R) f) :
    mapAlgHom ψ' (mapAlgHom ψ x) = mapAlgHom (ψ'.comp ψ) x :=
  Subtype.ext (by
    simp only [mapAlgHom_val, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
      AlgHom.toRingHom_eq_coe, AlgHom.comp_toRingHom])

/-- **Change of coefficient algebra.** At the image under `ψ : R →ₐ[k] R'` of a point `x` that
factors through `U`, a regular function on `U` takes the image under `ψ` of its value at `x`. -/
theorem sectionValue_mapAlgHom (ψ : R →ₐ[k] R') (x : Points (R := R) f) {U : X.Opens}
    (hx : x.val ⁻¹ᵁ U = ⊤) (s : Γ(X, U)) :
    (mapAlgHom ψ x).val.sectionValue s = ψ (x.val.sectionValue s) := by
  rw [mapAlgHom_val, Scheme.Hom.sectionValue_specMap_comp _ _ hx]
  rfl

end MapAlgHom

section OverHom

/-- The action of a morphism over `Spec k` on points is composition with it. -/
theorem overHomEquiv_comp {X Y : Over (Spec (.of k))} (g : Over.mk (Spec.algebraMap k R) ⟶ X)
    (h : X ⟶ Y) : overHomEquiv R Y (g ≫ h) = map h.left (Over.w h) (overHomEquiv R X g) :=
  Subtype.ext (by rw [map_val, overHomEquiv_apply_val, overHomEquiv_apply_val, Over.comp_left])

variable {R' : Type u} [CommRing R'] [Algebra k R']

/-- The change of coefficient algebra on points is composition with the morphism of spectra
`TauCeti.AlgebraicGeometry.specOverMap ψ`. -/
theorem overHomEquiv_specOverMap_comp {X : Over (Spec (.of k))} (ψ : R →ₐ[k] R')
    (g : Over.mk (Spec.algebraMap k R) ⟶ X) :
    overHomEquiv R' X (AlgebraicGeometry.specOverMap ψ ≫ g) = mapAlgHom ψ (overHomEquiv R X g) :=
  Subtype.ext (by
    rw [mapAlgHom_val, overHomEquiv_apply_val, overHomEquiv_apply_val, Over.comp_left,
      AlgebraicGeometry.specOverMap_left])

/-- A point `x` with values in `R'`, as a morphism over `Spec k` from `Spec R'` whose structure
morphism is written through `Spec R` along a homomorphism `ψ : R →ₐ[k] R'`. This is the form in
which a point with values in `R'` is read over a point `Spec R ⟶ Spec k`, for instance in the
definition of Lie charts (`TauCeti.GroupScheme.IsLieChart`). -/
noncomputable def overHomOfAlgHom {X : Over (Spec (.of k))} (ψ : R →ₐ[k] R')
    (x : Points (R := R') X.hom) :
    Over.mk (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ Spec.algebraMap k R) ⟶ X :=
  Over.homMk x.val (x.property.trans (Spec.map_algHom_comp_map_algebraMap ψ).symm)

/-- The underlying morphism of `overHomOfAlgHom ψ x` is that of `x`. -/
@[simp]
theorem overHomOfAlgHom_left {X : Over (Spec (.of k))} (ψ : R →ₐ[k] R')
    (x : Points (R := R') X.hom) : (overHomOfAlgHom ψ x).left = x.val :=
  (rfl)

/-- The action of a morphism over `Spec k` on points is composition with it, in the form
`overHomOfAlgHom`. -/
theorem overHomOfAlgHom_map {X Y : Over (Spec (.of k))} (ψ : R →ₐ[k] R') (g : X ⟶ Y)
    (x : Points (R := R') X.hom) :
    overHomOfAlgHom ψ (map g.left (Over.w g) x) = overHomOfAlgHom ψ x ≫ g :=
  Over.OverMorphism.ext (by
    rw [Over.comp_left, overHomOfAlgHom_left, overHomOfAlgHom_left, map_val])

end OverHom

/-- The value at a point over `k` that factors through `U` of the pull-back to `U` of a function
on the base `Spec k` is its image under `algebraMap`. -/
theorem Points.sectionValue_appLE {f : X ⟶ Spec (.of k)} (x : Points (R := R) f) {U : X.Opens}
    (h : U ≤ f ⁻¹ᵁ ⊤) (hx : x.val ⁻¹ᵁ U = ⊤) (t : Γ(Spec (.of k), ⊤)) :
    x.val.sectionValue (f.appLE ⊤ U h t) = algebraMap k R ((Scheme.ΓSpecIso (.of k)).hom t) := by
  rw [Scheme.Hom.sectionValue_appLE _ _ _ hx, x.property]
  exact Scheme.Hom.sectionValue_specMap _ t

/-- The value at a point over `k` of the pull-back of a function on the base `Spec k` is its
image under `algebraMap`. -/
theorem Points.sectionValue_app_top {f : X ⟶ Spec (.of k)} (x : Points (R := R) f)
    (t : Γ(Spec (.of k), ⊤)) :
    x.val.sectionValue (f.app ⊤ t) = algebraMap k R ((Scheme.ΓSpecIso (.of k)).hom t) := by
  rw [← Scheme.Hom.sectionValue_comp, x.property]
  exact Scheme.Hom.sectionValue_specMap _ t

/-- The value at a point over `k` of the pull-back of a constant `c` on the base `Spec k` is its
image `algebraMap k R c`. -/
theorem Points.sectionValue_app_top_ΓSpecIso_inv {f : X ⟶ Spec (.of k)} (x : Points (R := R) f)
    (c : k) :
    x.val.sectionValue (f.app ⊤ ((Scheme.ΓSpecIso (.of k)).inv c)) = algebraMap k R c := by
  rw [Points.sectionValue_app_top, Iso.inv_hom_id_apply]

/-- **The germ of a function minus a constant.** Let `x` be an `R`-point of `X`, for a local
`k`-algebra `R`, with closed point mapping to `y`. The germ at `y` of a regular function `s` differs
from that of a constant `c` by a unit exactly when the value `s(x)` differs from `c` by a unit. -/
theorem Points.isUnit_germ_sub_germ_app_iff [IsLocalRing R] {f : X ⟶ Spec (.of k)}
    (x : Points (R := R) f) {y : X} (hy : x.val (IsLocalRing.closedPoint R) = y) {U : X.Opens}
    (hU : y ∈ U) (s : Γ(X, U)) (c : k) :
    IsUnit (X.presheaf.germ U y hU s - X.presheaf.germ (f ⁻¹ᵁ ⊤) y trivial
      (f.app ⊤ ((Scheme.ΓSpecIso (.of k)).inv c))) ↔
        IsUnit (x.val.sectionValue s - algebraMap k R c) := by
  subst hy
  -- evaluation at `x` is a local homomorphism from the stalk to `R`
  have hs := Scheme.Hom.sectionValue_of_apply_closedPoint_mem x.val hU s
  have hc := Scheme.Hom.sectionValue_of_apply_closedPoint_mem x.val (U := f ⁻¹ᵁ ⊤) trivial
    (f.app ⊤ ((Scheme.ΓSpecIso (.of k)).inv c))
  rw [CommRingCat.comp_apply] at hs hc
  rw [← isUnit_map_iff (Scheme.stalkClosedPointTo x.val).hom, map_sub, ← hs, ← hc,
    Points.sectionValue_app_top_ΓSpecIso_inv]

/-- Apply an affine chart to a point of its coordinate algebra. The equality `hi` says
that the chart is a morphism over the base. -/
noncomputable def chartPoint (A : CommAlgCat.{u} k) (i : Spec (.of A) ⟶ X)
    (hi : i ≫ f = Spec.algebraMap k A) (x : A →ₐ[k] R) : Points (R := R) f :=
  ⟨Spec.map (CommRingCat.ofHom x.toRingHom) ≫ i, by
    rw [Category.assoc, hi, ← Spec.map_comp]
    congr 1
    ext a
    exact x.commutes a⟩

/-- The underlying scheme morphism of a chart point is composition with the chart. -/
@[simp]
theorem chartPoint_val (A : CommAlgCat.{u} k) (i : Spec (.of A) ⟶ X)
    (hi : i ≫ f = Spec.algebraMap k A) (x : A →ₐ[k] R) :
    (chartPoint f A i hi x).val = Spec.map (CommRingCat.ofHom x.toRingHom) ≫ i :=
  (rfl)

/-- Changing the coefficient algebra of a chart point along `ψ` composes its algebra homomorphism
with `ψ`. -/
@[simp]
theorem mapAlgHom_chartPoint (A : CommAlgCat.{u} k) (i : Spec (.of A) ⟶ X)
    (hi : i ≫ f = Spec.algebraMap k A) {R' : Type u} [CommRing R'] [Algebra k R']
    (ψ : R →ₐ[k] R') (x : A →ₐ[k] R) :
    mapAlgHom ψ (chartPoint f A i hi x) = chartPoint f A i hi (ψ.comp x) :=
  Subtype.ext <| by
    simp only [mapAlgHom_val, chartPoint_val, AlgHom.toRingHom_eq_coe, AlgHom.comp_toRingHom,
      CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]

/-- At the chart point of an affine open `W` given by an algebra homomorphism `a`, a regular
function `t` on an open `U ⊇ W` takes the value of `a` at the restriction of `t` to `W`. -/
theorem sectionValue_chartPoint {W U : X.Opens} (hW : IsAffineOpen W) (hWU : W ≤ U)
    [Algebra k Γ(X, W)] (hi : hW.fromSpec ≫ f = Spec.algebraMap k (CommAlgCat.of k Γ(X, W)))
    (a : Γ(X, W) →ₐ[k] R) (t : Γ(X, U)) :
    (chartPoint f (.of k Γ(X, W)) hW.fromSpec hi a).val.sectionValue t =
      a (X.presheaf.map (homOfLE hWU).op t) := by
  rw [chartPoint_val, ← Scheme.Hom.sectionValue_res _ (homOfLE hWU) (by
      rw [Scheme.Hom.comp_preimage, hW.fromSpec_preimage_self, Scheme.Hom.preimage_top]) t,
    Scheme.Hom.sectionValue_specMap_comp_fromSpec]
  simp only [CommRingCat.hom_ofHom, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]

/-- A chart precomposed with a map of affine schemes is the chart applied to composed points. -/
theorem chartPoint_spec_map_comp {A C : CommAlgCat.{u} k} (i : Spec (.of C) ⟶ X)
    (hi : i ≫ f = Spec.algebraMap k C) (φ : C →ₐ[k] A)
    (h : (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ i) ≫ f = Spec.algebraMap k A)
    (a : A →ₐ[k] R) :
    chartPoint f A (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ i) h a =
      chartPoint f C i hi (a.comp φ) := by
  apply Subtype.ext
  simp only [chartPoint_val, AlgHom.toRingHom_eq_coe, AlgHom.comp_toRingHom,
    CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]

/-- A chart point is the image of the corresponding affine-scheme point under the chart. -/
theorem chartPoint_eq_map_comp_homEquivAlgHom_symm (A : CommAlgCat.{u} k)
    (i : Spec (.of A) ⟶ X) (hi : i ≫ f = Spec.algebraMap k A) :
    chartPoint (R := R) f A i hi = map i hi ∘ Spec.homEquivAlgHom.symm := by
  funext x
  apply Subtype.ext
  simp only [Function.comp_apply, map_val, Spec.homEquivAlgHom_symm_apply_val, chartPoint_val]

/-- An affine chart is injective on points. -/
theorem chartPoint_injective (A : CommAlgCat.{u} k) (i : Spec (.of A) ⟶ X)
    (hi : i ≫ f = Spec.algebraMap k A) [Mono i] :
    Function.Injective (chartPoint (R := R) f A i hi) := by
  rw [chartPoint_eq_map_comp_homEquivAlgHom_symm]
  exact (map_injective i hi).comp Spec.homEquivAlgHom.symm.injective

/-- A scheme-valued point comes from an affine open chart exactly when its underlying
morphism has image in that chart. This criterion does not require a local coefficient ring. -/
theorem mem_range_chartPoint_iff (A : CommAlgCat.{u} k) (i : Spec (.of A) ⟶ X)
    (hi : i ≫ f = Spec.algebraMap k A) [IsOpenImmersion i] (x : Points (R := R) f) :
    x ∈ Set.range (chartPoint f A i hi) ↔ Set.range x.val ⊆ Set.range i := by
  rw [chartPoint_eq_map_comp_homEquivAlgHom_symm, EquivLike.range_comp, mem_range_map_iff]

/-- Over a local ring, membership in the points of an affine open chart can be tested
at the closed point of the source spectrum. -/
theorem mem_range_chartPoint_iff_closedPoint [IsLocalRing R]
    (A : CommAlgCat.{u} k) (i : Spec (.of A) ⟶ X)
    (hi : i ≫ f = Spec.algebraMap k A) [IsOpenImmersion i] (x : Points (R := R) f) :
    x ∈ Set.range (chartPoint f A i hi) ↔ x.val (IsLocalRing.closedPoint R) ∈ i.opensRange := by
  rw [chartPoint_eq_map_comp_homEquivAlgHom_symm, EquivLike.range_comp,
    mem_range_map_iff_closedPoint]

/-- Over a local ring, a point comes from the chart of an affine open `W` over `Spec k` exactly when
it sends the closed point of its source into `W`. -/
theorem mem_range_chartPoint_fromSpec_iff [IsLocalRing R] {W : X.Opens} (hW : IsAffineOpen W)
    [Algebra k Γ(X, W)] (hi : hW.fromSpec ≫ f = Spec.algebraMap k (CommAlgCat.of k Γ(X, W)))
    (x : Points (R := R) f) :
    x ∈ Set.range (chartPoint f (.of k Γ(X, W)) hW.fromSpec hi) ↔
      x.val (IsLocalRing.closedPoint R) ∈ W := by
  rw [mem_range_chartPoint_iff_closedPoint, hW.opensRange_fromSpec]

/-- Every point over a local ring factors through an affine open chart over the base.
In particular the affine chart point spaces cover the entire space of scheme-valued points. -/
theorem exists_mem_range_chartPoint [IsLocalRing R] (x : Points (R := R) f) :
    ∃ (A : CommAlgCat.{u} k) (i : Spec (.of A) ⟶ X)
      (hi : i ≫ f = Spec.algebraMap k A) (_ : IsOpenImmersion i),
      x ∈ Set.range (chartPoint f A i hi) := by
  obtain ⟨C, i, hi, p, hp⟩ := X.exists_Spec_apply_eq (x.val (IsLocalRing.closedPoint R))
  let α : k →+* C := (Spec.preimage (i ≫ f)).hom
  let : Algebra k C := α.toAlgebra
  have : IsOpenImmersion i := hi
  have hbase : i ≫ f = Spec.algebraMap k C := (Spec.map_preimage (i ≫ f)).symm
  refine ⟨CommAlgCat.of k C, i, hbase, hi, ?_⟩
  exact (mem_range_chartPoint_iff_closedPoint f (CommAlgCat.of k C) i hbase x).2 ⟨p, hp⟩

/-- At a point `x` over a local ring that maps the closed point into an affine chart `W` over
`Spec k`, the value of the image of a polynomial `P` over `k` under a `k`-algebra map
`k[Xᵢ] → Γ(X, W)` is `P` evaluated at the values of the images of the variables. -/
theorem sectionValue_algebraMap_eq_aeval [IsLocalRing R] {W : X.Opens} (hW : IsAffineOpen W)
    [Algebra k Γ(X, W)] (hi : hW.fromSpec ≫ f = Spec.algebraMap k (CommAlgCat.of k Γ(X, W)))
    {σ : Type*} [Algebra (MvPolynomial σ k) Γ(X, W)] [IsScalarTower k (MvPolynomial σ k) Γ(X, W)]
    (x : Points (R := R) f) (hx : x.val (IsLocalRing.closedPoint R) ∈ W) (P : MvPolynomial σ k) :
    x.val.sectionValue (algebraMap (MvPolynomial σ k) Γ(X, W) P) =
      MvPolynomial.aeval
        (fun i ↦ x.val.sectionValue (algebraMap (MvPolynomial σ k) Γ(X, W) (.X i))) P := by
  -- `x` is the chart point of `W` given by a `k`-algebra map `a : Γ(X, W) → R`, which takes
  -- section values, so it evaluates the images of polynomials.
  obtain ⟨a, rfl⟩ := (mem_range_chartPoint_fromSpec_iff f hW hi x).2 hx
  simp only [chartPoint_val, Scheme.Hom.sectionValue_specMap_comp_fromSpec]
  exact DFunLike.congr_fun (MvPolynomial.aeval_unique
    (a.comp (IsScalarTower.toAlgHom k (MvPolynomial σ k) Γ(X, W)))) P

variable [TopologicalSpace R]

/-- The finest topology on scheme-valued points for which every affine open chart is
continuous from the coordinate-evaluation topology. No hypotheses on units are imposed
in the construction. -/
@[implicit_reducible]
noncomputable def topology : TopologicalSpace (Points (R := R) f) :=
  ⨆ (A : CommAlgCat.{u} k) (i : Spec (.of A) ⟶ X)
    (hi : i ≫ f = Spec.algebraMap k A) (_ : IsOpenImmersion i),
    TopologicalSpace.coinduced (chartPoint f A i hi) PointTopology.topology

attribute [scoped instance] topology

/-- The chart topology is the supremum of the topologies coinduced by affine open charts. -/
theorem topology_def : topology (R := R) f =
    ⨆ (A : CommAlgCat.{u} k) (i : Spec (.of A) ⟶ X)
      (hi : i ≫ f = Spec.algebraMap k A) (_ : IsOpenImmersion i),
      TopologicalSpace.coinduced (chartPoint f A i hi) PointTopology.topology :=
  (rfl)

/-- A set of scheme-valued points is open exactly when its preimage in every affine open
chart is open in the coordinate-evaluation topology. -/
theorem isOpen_iff (s : Set (Points (R := R) f)) :
    IsOpen s ↔ ∀ (A : CommAlgCat.{u} k) (i : Spec (.of A) ⟶ X)
      (hi : i ≫ f = Spec.algebraMap k A), IsOpenImmersion i →
        IsOpen (chartPoint f A i hi ⁻¹' s) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]

/-- Each affine open chart is continuous for the chart topology. -/
theorem continuous_chartPoint (A : CommAlgCat.{u} k) (i : Spec (.of A) ⟶ X)
    (hi : i ≫ f = Spec.algebraMap k A) [IsOpenImmersion i] :
    Continuous (chartPoint (R := R) f A i hi) :=
  continuous_iff_coinduced_le.2 <|
    le_iSup_of_le A <| le_iSup_of_le i <| le_iSup_of_le hi <| le_iSup_of_le inferInstance le_rfl

/-- Continuity out of the chart topology can be tested on all affine open charts. -/
theorem continuous_iff {Y : Type*} [TopologicalSpace Y] (g : Points (R := R) f → Y) :
    Continuous g ↔ ∀ (A : CommAlgCat.{u} k) (i : Spec (.of A) ⟶ X)
      (hi : i ≫ f = Spec.algebraMap k A), IsOpenImmersion i →
        Continuous (g ∘ chartPoint f A i hi) := by
  simp only [continuous_iSup_dom, continuous_coinduced_dom]

/-- Continuity on an affine chart can be tested after an isomorphism `e` of the coordinate algebra:
the chart `i` may be replaced by its composite with the spectrum of `e`. -/
theorem continuous_comp_chartPoint_iff_of_algEquiv {Y : Type*} [TopologicalSpace Y]
    (g : Points (R := R) f → Y) {A C : CommAlgCat.{u} k} (e : A ≃ₐ[k] C)
    (i : Spec (.of A) ⟶ X) (hi : i ≫ f = Spec.algebraMap k A)
    (h : (Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom) ≫ i) ≫ f = Spec.algebraMap k C) :
    Continuous (g ∘ chartPoint f A i hi) ↔
      Continuous
        (g ∘ chartPoint f C (Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom) ≫ i) h) := by
  have hcomp : chartPoint (R := R) f C _ h = chartPoint f A i hi ∘ e.pointComapHomeomorph := by
    funext a
    rw [chartPoint_spec_map_comp, Function.comp_apply, AlgEquiv.coe_pointComapHomeomorph]
  rw [hcomp, ← Function.comp_assoc, Homeomorph.comp_continuous_iff']

/-- On an affine scheme the chart topology is precisely the coordinate-evaluation topology.
The bijection is Mathlib's native equivalence between algebra maps and morphisms over the base. -/
noncomputable def affineHomeomorph (A : Type u) [CommRing A] [Algebra k A] :
    (A →ₐ[k] R) ≃ₜ Points (R := R) (Spec.algebraMap k A) where
  toEquiv := Spec.homEquivAlgHom.symm
  continuous_toFun := by
    have h := continuous_chartPoint (R := R) (Spec.algebraMap k A)
      (CommAlgCat.of k A) (𝟙 _) (by simp)
    convert h using 1
    funext x
    apply Subtype.ext
    simp only [chartPoint_val, Category.comp_id, Equiv.toFun_as_coe,
      Spec.homEquivAlgHom_symm_apply_val]
  continuous_invFun := by
    refine (continuous_iff _ _).2 fun B i hi _ ↦ ?_
    let φ : A →ₐ[k] B := Spec.homEquivAlgHom ⟨i, hi⟩
    have hφ : Spec.map (CommRingCat.ofHom φ.toRingHom) = i := by
      rw [← Spec.homEquivAlgHom_symm_apply_val, Equiv.symm_apply_apply]
    convert PointTopology.continuous_comap (R := R) φ using 1
    funext x
    apply Spec.homEquivAlgHom.symm.injective
    apply Subtype.ext
    dsimp only [Function.comp_apply, Equiv.invFun_as_coe, Equiv.symm_symm]
    simp only [Equiv.symm_apply_apply, chartPoint_val, Spec.homEquivAlgHom_symm_apply_val]
    rw [← hφ, ← Spec.map_comp]
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.comp_toRingHom, CommRingCat.ofHom_comp]

/-- The affine homeomorphism sends an algebra map to its `Spec` morphism over the base. -/
@[simp]
theorem affineHomeomorph_apply (A : Type u) [CommRing A] [Algebra k A] (x : A →ₐ[k] R) :
    affineHomeomorph (k := k) (R := R) A x = Spec.homEquivAlgHom.symm x :=
  (rfl)

/-- The inverse affine comparison is the native `Spec.homEquivAlgHom`. -/
@[simp]
theorem affineHomeomorph_symm_apply (A : Type u) [CommRing A] [Algebra k A]
    (x : Points (R := R) (Spec.algebraMap k A)) :
    (affineHomeomorph (k := k) (R := R) A).symm x = Spec.homEquivAlgHom x :=
  (rfl)

end TauCeti.SchemePointTopology
