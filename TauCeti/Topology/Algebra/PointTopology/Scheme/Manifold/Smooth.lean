/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.Submersion
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Manifold.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Topology.Algebra.PointTopology.Scheme.Functoriality

/-!
# Étale and smooth morphisms on the manifolds of points

Let `K` be a complete nontrivially normed field, such as `ℂ`, and `g : X ⟶ Y` a morphism of schemes
smooth of constant relative dimension over `Spec K`. On the analytic manifolds of `K`-points
(`TauCeti.SchemePointTopology.instChartedSpacePoints`):

* if `g` is étale, it induces a local diffeomorphism, over `ℂ` a local biholomorphism;
* if `g` is smooth, it induces an analytic submersion.

Étale coordinates on `Y` pulled back along `g` and étale coordinates of `g` together are étale
coordinates on `X` (`AlgebraicGeometry.Scheme.Hom.IsEtaleCoordinates.comp`). So there are étale
charts of `X(K)` and `Y(K)` in which `g` is a coordinate projection
(`TauCeti.SchemePointTopology.exists_isEtaleChart_map_eq`), the identity if `g` is étale.

## Main results

* `TauCeti.SchemePointTopology.isLocalDiffeomorphAt_sectionValue`: étale coordinates are local
  coordinates on the manifold of points.
* `TauCeti.SchemePointTopology.exists_isEtaleChart_map_eq`: étale charts in which a smooth
  morphism is a coordinate projection.
* `TauCeti.SchemePointTopology.isLocalDiffeomorph_map_of_etale`: étale morphisms are local
  diffeomorphisms on points.
* `TauCeti.SchemePointTopology.isSubmersionOfComplement_map`,
  `TauCeti.SchemePointTopology.isSubmersion_map_of_smooth`: smooth morphisms are submersions on
  points.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé XII,
  Proposition 3.1(iii)–(iv), for the complex case.
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing Manifold

open scoped ContDiff TauCeti.PointTopology

universe u

namespace TauCeti.SchemePointTopology

variable {K : Type u} [NontriviallyNormedField K] [CompleteSpace K] {X Y : Scheme.{u}}
  {fX : X ⟶ Spec (.of K)} {fY : Y ⟶ Spec (.of K)} {m n r : ℕ}

/-- **Étale coordinates are local coordinates.** Let `X` be smooth of relative dimension `n` over
`Spec K` and `z` étale coordinates on an open `U` of `X`. The map `X(K) → Kⁿ` given by the values of
the `z i` is a local diffeomorphism at every `K`-point in `U`. -/
theorem isLocalDiffeomorphAt_sectionValue [SmoothOfRelativeDimension n fX] {U : X.Opens}
    {z : Fin n → Γ(X, U)} (hz : fX.IsEtaleCoordinates U fun i : ULift.{u} (Fin n) ↦ z i.down)
    {x : Points (R := K) fX} (hx : x.val (closedPoint K) ∈ U) :
    IsLocalDiffeomorphAt 𝓘(K, Fin n → K) 𝓘(K, Fin n → K) ω
      (fun p : Points (R := K) fX ↦ fun i ↦ p.val.sectionValue (z i)) x := by
  have : Smooth fX := SmoothOfRelativeDimension.smooth n fX
  obtain ⟨e, he, hxe, hez, -⟩ := exists_isEtaleChart_of_isEtaleCoordinates hz hx
  refine (e.isLocalDiffeomorphAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
    (I := 𝓘(K, Fin n → K)) (n := ω) (mem_atlas_points_iff.2 he)) hxe).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hxe] with p hp
  exact (funext (hez p hp).2).symm

/-- **A smooth morphism is a coordinate projection in étale charts.** Let `g : X ⟶ Y` be smooth of
relative dimension `r`, let `Y` be smooth of relative dimension `n` over `Spec K`, and `m = r + n`.
Around every `K`-point `x` of `X` and its image there are étale charts such that `g` maps the source
of the first to the source of the second and is the projection of `Kᵐ` to the last `n` coordinates
in them. -/
theorem exists_isEtaleChart_map_eq (g : X ⟶ Y) (hg : g ≫ fY = fX) [SmoothOfRelativeDimension r g]
    [SmoothOfRelativeDimension n fY] (hm : r + n = m) (x : Points (R := K) fX) :
    ∃ (e : OpenPartialHomeomorph (Points (R := K) fX) (Fin m → K))
      (e' : OpenPartialHomeomorph (Points (R := K) fY) (Fin n → K)),
      IsEtaleChart e ∧ IsEtaleChart e' ∧ x ∈ e.source ∧
        Set.MapsTo (map g hg) e.source e'.source ∧
          ∀ p ∈ e.source, ∀ i, e' (map g hg p) i = e p (Fin.cast hm (Fin.natAdd r i)) := by
  subst hm
  have : Smooth g := SmoothOfRelativeDimension.smooth r g
  have : Smooth fY := SmoothOfRelativeDimension.smooth n fY
  have : Smooth fX := hg ▸ inferInstance
  -- étale coordinates `z` on `Y` near the image of `x`, and `t` of `g` near `x`
  obtain ⟨V, z, -, hyV, hz⟩ := SmoothOfRelativeDimension.exists_isEtaleCoordinates fY n
    ((map g hg x).val (closedPoint K))
  obtain ⟨U, t, -, hxU, ht⟩ :=
    SmoothOfRelativeDimension.exists_isEtaleCoordinates g r (x.val (closedPoint K))
  obtain ⟨e', he', hye', hez, -⟩ :=
    exists_isEtaleChart_of_isEtaleCoordinates (z := fun i ↦ z ⟨i⟩) hz hyV
  -- together they are étale coordinates `s` on `X` near `x`
  have hxW : x.val (closedPoint K) ∈ U ⊓ g ⁻¹ᵁ V := by
    refine ⟨hxU, ?_⟩
    rw [map_val] at hyV
    exact g.mem_preimage.2 hyV
  let σ : ULift.{u} (Fin (r + n)) ≃ ULift.{u} (Fin r) ⊕ ULift.{u} (Fin n) :=
    Equiv.ulift.trans (finSumFinEquiv.symm.trans (Equiv.sumCongr Equiv.ulift.symm Equiv.ulift.symm))
  have hs := ((ht.mono inf_le_left).comp hz (inf_le_right : U ⊓ g ⁻¹ᵁ V ≤ _)).comp_equiv σ
  rw [hg] at hs
  obtain ⟨e, he, hxe, hes, -⟩ := exists_isEtaleChart_of_isEtaleCoordinates
    (z := fun i ↦ (Sum.elim _ _ ∘ σ) ⟨i⟩) hs hxW
  have ho : IsOpen (map (R := K) g hg ⁻¹' e'.source) :=
    e'.open_source.preimage (continuous_map g hg)
  refine ⟨e.restrOpen _ ho, e', he.restrOpen ho, he', ⟨hxe, hye'⟩, fun p hp ↦ hp.2,
    fun p hp i ↦ ?_⟩
  have hpW : p.val ⁻¹ᵁ (U ⊓ g ⁻¹ᵁ V) = ⊤ :=
    Scheme.preimage_eq_top_of_closedPoint_mem _ (hes p hp.1).1
  rw [(hez _ hp.2).2, OpenPartialHomeomorph.coe_restrOpen, (hes p hp.1).2, map_val,
    ← Scheme.Hom.sectionValue_appLE p.val g inf_le_right hpW]
  simp [σ]

section Etale

variable [SmoothOfRelativeDimension n fX] [SmoothOfRelativeDimension n fY]

/-- **Étale morphisms are local diffeomorphisms on points.** An étale morphism between schemes
smooth of relative dimension `n` over `Spec K` induces an analytic local diffeomorphism, over `ℂ`
a local biholomorphism, of the manifolds of `K`-points. -/
theorem isLocalDiffeomorph_map_of_etale (g : X ⟶ Y) (hg : g ≫ fY = fX) [Etale g] :
    IsLocalDiffeomorph 𝓘(K, Fin n → K) 𝓘(K, Fin n → K) ω (map (R := K) g hg) := by
  intro x
  obtain ⟨e, e', he, he', hx, hmaps, h⟩ := exists_isEtaleChart_map_eq (r := 0) g hg (zero_add n) x
  have hmap (p) (hp : p ∈ e.source) : e' (map g hg p) = e p :=
    funext fun i ↦ (h p hp i).trans (congrArg (e p) (Fin.ext (by simp)))
  have hM := IsManifold.subset_maximalAtlas (I := 𝓘(K, Fin n → K)) (n := ω)
    (mem_atlas_points_iff.2 he)
  have hM' := IsManifold.subset_maximalAtlas (I := 𝓘(K, Fin n → K)) (n := ω)
    (mem_atlas_points_iff.2 he')
  -- near `x` the map is `e` followed by the inverse of `e'`
  have hex : e x ∈ e'.target := hmap x hx ▸ e'.map_source (hmaps hx)
  refine (IsLocalDiffeomorphAt.comp (hf := e.isLocalDiffeomorphAt_of_mem_maximalAtlas hM hx)
    (hg := e'.isLocalDiffeomorphAt_symm_of_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hM')
      (contMDiffOn_symm_of_mem_maximalAtlas hM') hex)).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hx] with p hp
  exact (e'.left_inv (hmaps hp)).symm.trans (congrArg e'.symm (hmap p hp))

end Etale

section Smooth

/-- The coordinates of `K^(r + n)`, split into the last `n` and the first `r`. -/
private noncomputable def splitEquiv (K : Type u) [NontriviallyNormedField K] [CompleteSpace K]
    (r n : ℕ) : (Fin (r + n) → K) ≃L[K] (Fin n → K) × (Fin r → K) :=
  ((LinearEquiv.funCongrLeft K K finSumFinEquiv).trans
    ((LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin n) K K).trans
      (LinearEquiv.prodComm K _ _))).toContinuousLinearEquiv

/-- **Smooth morphisms of relative dimension `r` are submersions on points**, with fibres of
dimension `r`: in suitable charts the induced map is the projection `Kⁿ × Kʳ → Kⁿ`. -/
theorem isSubmersionOfComplement_map [SmoothOfRelativeDimension (r + n) fX]
    [SmoothOfRelativeDimension n fY] (g : X ⟶ Y) (hg : g ≫ fY = fX)
    [SmoothOfRelativeDimension r g] :
    IsSubmersionOfComplement (Fin r → K) 𝓘(K, Fin (r + n) → K) 𝓘(K, Fin n → K) ω
      (map (R := K) g hg) := by
  refine isSubmersionOfComplement_iff.2 fun x ↦ ?_
  obtain ⟨e, e', he, he', hx, hmaps, h⟩ := exists_isEtaleChart_map_eq (r := r) (n := n) g hg rfl x
  refine IsSubmersionAtOfComplement.mk_of_charts (splitEquiv K r n) e e' hx (hmaps hx)
    (IsManifold.subset_maximalAtlas (mem_atlas_points_iff.2 he))
    (IsManifold.subset_maximalAtlas (mem_atlas_points_iff.2 he')) hmaps fun v hv ↦ ?_
  replace hv : v ∈ e.target := by simpa using hv
  ext i
  simpa [splitEquiv, e.right_inv hv] using h _ (e.map_target hv) i

/-- **Smooth morphisms are submersions on points.** A smooth morphism between schemes smooth of
constant relative dimension over `Spec K` induces an analytic submersion, over `ℂ` a holomorphic
submersion, of the manifolds of `K`-points. -/
theorem isSubmersion_map_of_smooth [SmoothOfRelativeDimension m fX]
    [SmoothOfRelativeDimension n fY] (g : X ⟶ Y) (hg : g ≫ fY = fX) [Smooth g] :
    IsSubmersion 𝓘(K, Fin m → K) 𝓘(K, Fin n → K) ω (map (R := K) g hg) := by
  subst hg
  cases isEmpty_or_nonempty X
  · exact ((isSubmersionOfComplement_iff (F := Fin 0 → K)).2 fun x ↦
      isEmptyElim (x.val (closedPoint K))).isSubmersion
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le'
    (g.relativeDimension_le_of_smooth_comp_toField fY (m := m) (n := n))
  have : SmoothOfRelativeDimension r g := by
    simpa using g.smoothOfRelativeDimension_sub_of_comp_toField fY (m := r + n) (n := n)
  exact (isSubmersionOfComplement_map (r := r) g rfl).isSubmersion

end Smooth

end TauCeti.SchemePointTopology
