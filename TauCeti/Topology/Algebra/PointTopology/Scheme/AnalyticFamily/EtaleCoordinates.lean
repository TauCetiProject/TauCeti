/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.LieChart
public import TauCeti.LinearAlgebra.Matrix.SignatureCondition
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Uniformization
import Mathlib.Algebra.TrivSqZeroExt.Ideal

/-!
# Analytic families in étale coordinates

Let `X` be a scheme over `Spec k`, `𝕜` a nontrivially normed field that is a `k`-algebra, and
`φ : P → X(𝕜)` a family of points. For regular functions `z i` on an open `U` of `X` containing
`φ w`, the derivative of the coordinates of `φ` at `w` is the linear map
`v ↦ (D (z i ∘ φ) (w) v)_i : P → 𝕜ⁿ`. If the `z i` are étale coordinates and `φ` is an analytic
immersion at `w`, it is injective: a point with values in the dual numbers `𝕜[ε]` over `φ w` is
determined by the values of the coordinates.

Let now `A` be a group scheme over `Spec k` and `φ w = 1`. A jet of `φ` at `w` is a point of `A`
with values in `𝕜[ε]` that reduces to the unit modulo `ε`: an infinitesimal point for `𝕜[ε] → 𝕜`
(`TauCeti.GroupScheme.infinitesimalPoints`), whose coordinates relative to the unit are `ε` times
the derivatives at `w` of the functions `z i ∘ φ`. So if a morphism `g : A ⟶ A` acts on the
coordinates of infinitesimal points by a matrix `M`, as in a Lie chart, and `φ ∘ F = g ∘ φ` for a
continuous linear map `F`, then the derivative of the coordinates intertwines `F` with `M`.

Let moreover `A` be commutative with an action of a ring `O`, `φ` an analytic immersion at `0`,
and `(U, z, m)` a Lie chart of `A` over the point `Spec 𝕜` with at most as many coordinates as the
dimension of `P`. Then the derivative of the coordinates is a linear isomorphism `P ≃ 𝕜ⁿ` that
turns an action of `O` on `P` compatible with `φ` into the matrices `m a` of the Lie chart. Hence
the matrices satisfy the signature condition (`TauCeti.HasSignature`) if and only if the action
on `P` has a nonzero common eigenvector `Y` such that `F b - χ c` maps `P` into the line `𝕜 Y`.
This applies to a uniformisation `e : V → A(R)` and a Lie chart of `A` over the complex point.

## Main results

* `TauCeti.SchemePointTopology.IsAnalyticImmersionAt.eq_zero_of_fderiv_sectionValue_eq_zero`:
  the derivative at `w` of étale coordinates on an open containing `φ w`, along an analytic
  immersion `φ` at `w`, is injective.
* `TauCeti.SchemePointTopology.IsJet.overHomOfAlgHom_mem_infinitesimalPoints`,
  `TauCeti.SchemePointTopology.IsJet.unitCoordinates_overHomOfAlgHom`: a jet at `w` of a family
  with `φ w = 1` is an infinitesimal point, and its coordinates relative to the unit, for
  functions on an open containing the unit point, are `ε` times the derivatives of the
  coordinates of the family.
* `TauCeti.SchemePointTopology.IsAnalyticFamilyAt.fderiv_sectionValue_comp_eq_mulVec`: for a
  family `φ` analytic at `0` with `φ 0 = 1` and functions `z i` on an open containing the unit
  point, the derivative of the coordinates at `0` intertwines a continuous linear map `F` of the
  parameters with the matrix of a morphism `g : A ⟶ A` on infinitesimal points, when
  `φ ∘ F = g ∘ φ`.
* `TauCeti.SchemePointTopology.IsAnalyticImmersionAt.exists_linearEquiv_mulVec`: for an analytic
  immersion at `0` and a Lie chart, the derivative at `0` of the coordinates is a linear
  isomorphism `T : P ≃ 𝕜ⁿ` with `T (F a v) = m a *ᵥ T v`.
* `TauCeti.SchemePointTopology.IsAnalyticImmersionAt.hasSignature_iff`,
  `TauCeti.SchemePointTopology.IsUniformization.hasSignature_iff`: the signature condition for
  the matrices of the Lie chart, read on the parameters; for a uniformisation, on `V`.

## References

* D. Mumford, *Abelian Varieties*, §§1–2, for the uniformisation of a complex abelian variety by
  the exponential map of its tangent space at `0`.
* Compare `New.Uniformisation.hasSignature_iff`
  (`Lib/Shimura/Uniformisation/HolomorphicFamilies`, in the folder `grh` of
  https://github.com/lsernau/grh-lean, commit 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0,
  Copyright 2026 Anthropic, PBC), cited for the signature condition of a uniformised group scheme.
-/

public section

open CategoryTheory AlgebraicGeometry MonObj TrivSqZeroExt TauCeti.GroupScheme

open scoped Matrix DualNumber

universe u

namespace TauCeti.SchemePointTopology

section Scheme

variable {k 𝕜 : Type u} [CommRing k] [NontriviallyNormedField 𝕜] [Algebra k 𝕜]
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  {φ : P → Points (R := 𝕜) f} {w v : P} {U : X.Opens}

/-- **The derivative of étale coordinates along an immersion is injective.** Let `φ` be an
analytic immersion at `w` into the points of a scheme over `k`, and `z i` étale coordinates on an
open `U` containing `φ w`. If the derivatives at `w` of all the functions `z i ∘ φ` vanish in the
direction `v`, then `v = 0`: a point with values in `𝕜[ε]` over `φ w` is determined by the values
of the coordinates. -/
theorem IsAnalyticImmersionAt.eq_zero_of_fderiv_sectionValue_eq_zero {n : Type u}
    {z : n → Γ(X, U)} (hφ : IsAnalyticImmersionAt φ w) (hz : f.IsEtaleCoordinates U z)
    (hwU : (φ w).val (IsLocalRing.closedPoint 𝕜) ∈ U)
    (hv : ∀ i, fderiv 𝕜 (fun p ↦ (φ p).val.sectionValue (z i)) w v = 0) : v = 0 := by
  obtain ⟨x, hx⟩ := hφ.isAnalyticFamilyAt.exists_isJet v
  -- The point `φ w` has one lift to `𝕜[ε]` with the constant values of the coordinates.
  obtain ⟨y, -, hy⟩ := hz.existsUnique_lift (CommRingCat.ofHom (fstHom k 𝕜 𝕜).toRingHom)
    fst_surjective (by rw [CommRingCat.hom_ofHom]; exact kerIdeal_sq 𝕜 𝕜) (φ w).val
    (Spec.algebraMap k 𝕜[ε])
    ((φ w).property.trans (Spec.map_algHom_comp_map_algebraMap (fstHom k 𝕜 𝕜)).symm)
    (Scheme.preimage_eq_top_of_closedPoint_mem _ hwU)
    (fun i ↦ inl ((φ w).val.sectionValue (z i))) fun i ↦ rfl
  -- Every jet at `w` in a direction where the derivatives of the coordinates vanish is that lift.
  have key {v' : P} {x' : Points (R := 𝕜[ε]) f} (hx' : IsJet φ w v' x')
      (hv' : ∀ i, fderiv 𝕜 (fun p ↦ (φ p).val.sectionValue (z i)) w v' = 0) : x'.val = y :=
    hy _ ⟨by rw [← mapAlgHom_val (fstHom k 𝕜 𝕜), hx'.mapAlgHom_fstHom], x'.property, fun i ↦ by
      rw [isJet_iff.1 hx' U hwU (z i)]
      exact (inl_eq_jetDualNumber_iff.2 (hv' i)).symm⟩
  -- So the jet in the direction `v` is the constant point, the jet in the direction `0`.
  have hxv : x = mapAlgHom (inlAlgHom k 𝕜 𝕜) (φ w) :=
    Subtype.ext ((key hx hv).trans (key isJet_zero_right fun i ↦ map_zero _).symm)
  exact hφ.eq_zero (isFirstOrderConstAt_iff_isJet.2 (hxv ▸ hx))

end Scheme

section Unit

variable {k 𝕜 : Type u} [CommRing k] [NontriviallyNormedField 𝕜] [Algebra k 𝕜]
  {A : Over (Spec (.of k))}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  {φ : P → Points (R := 𝕜) A.hom} {w v : P} {x : Points (R := 𝕜[ε]) A.hom}
  {U : A.left.Opens}

section Monoid

variable [MonObj A]

/-- **The coordinates of a jet at the unit.** For a jet `x` at `w`, in the direction `v`, of a
family `φ` of points of a monoid scheme with `φ w = 1`, and regular functions `z i` on an open `U`
containing the unit point, the coordinates of `x` relative to the unit are `ε` times the
derivatives at `w`, in the direction `v`, of the functions `z i ∘ φ`. -/
theorem IsJet.unitCoordinates_overHomOfAlgHom {n : Type*} (hx : IsJet φ w v x) (hw : φ w = 1)
    (z : n → Γ(A.left, U))
    (hU : (1 : Points (R := 𝕜) A.hom).val (IsLocalRing.closedPoint 𝕜) ∈ U) (i : n) :
    unitCoordinates z (overHomOfAlgHom (inlAlgHom k 𝕜 𝕜) x) i =
      inr (fderiv 𝕜 (fun p ↦ (φ p).val.sectionValue (z i)) w v) := by
  have hwU : (φ w).val (IsLocalRing.closedPoint 𝕜) ∈ U := by rwa [hw]
  -- The unit point over `𝕜[ε]` is the constant point at `φ w`, the jet in the direction `0`.
  have h1 : (overHomOfAlgHom (inlAlgHom k 𝕜 𝕜) (1 : Points (R := 𝕜[ε]) A.hom)).left =
      (mapAlgHom (inlAlgHom k 𝕜 𝕜) (φ w)).val := by
    rw [overHomOfAlgHom_left, hw, mapAlgHom_one]
  rw [unitCoordinates_apply, ← overHomOfAlgHom_one (inlAlgHom k 𝕜 𝕜), h1, overHomOfAlgHom_left,
    isJet_iff.1 hx U hwU, isJet_iff.1 isJet_zero_right U hwU]
  ext <;> simp

end Monoid

section Group

variable [GrpObj A]

/-- **Jets at the unit are infinitesimal points.** A jet at `w` of a family `φ` of points of a
group scheme with `φ w = 1`, read over `Spec 𝕜` along the inclusion `𝕜 → 𝕜[ε]`, is an
infinitesimal point for the projection `𝕜[ε] → 𝕜`. -/
theorem IsJet.overHomOfAlgHom_mem_infinitesimalPoints (hx : IsJet φ w v x) (hw : φ w = 1) :
    overHomOfAlgHom (inlAlgHom k 𝕜 𝕜) x ∈
      infinitesimalPoints A (Spec.map (CommRingCat.ofHom (fstHom k 𝕜 𝕜).toRingHom)) _ := by
  -- Modulo `ε`, the jet and the unit point over `𝕜[ε]` are both the unit point.
  have h1 : mapAlgHom (fstHom k 𝕜 𝕜) x = mapAlgHom (fstHom k 𝕜 𝕜) 1 := by
    rw [hx.mapAlgHom_fstHom, hw, mapAlgHom_one]
  rw [mem_infinitesimalPoints_iff_left, ← overHomOfAlgHom_one (inlAlgHom k 𝕜 𝕜)]
  simpa only [mapAlgHom_val, overHomOfAlgHom_left] using congrArg Subtype.val h1

/-- **The derivative of the coordinates intertwines a linear map with a matrix.** Let `φ` be a
family of points of a group scheme `A`, analytic at `0` with `φ 0 = 1`, let `g : A ⟶ A` be a
morphism over `Spec k` and `F` a continuous linear map of the parameters with `φ (F p) = g (φ p)`.
Let `z i` be regular functions on an open `U` containing the unit point, and suppose that `g` acts
on the coordinates relative to the unit of the points infinitesimal for `𝕜[ε] → 𝕜` by a matrix
`M`, as in a Lie chart. Then the derivative at `0` of the coordinates `z i ∘ φ` sends `F v` to
`M` applied to the image of `v`. -/
theorem IsAnalyticFamilyAt.fderiv_sectionValue_comp_eq_mulVec {n : Type*} [Fintype n]
    {z : n → Γ(A.left, U)} (hφ : IsAnalyticFamilyAt φ 0) (h0 : φ 0 = 1)
    (hU : (1 : Points (R := 𝕜) A.hom).val (IsLocalRing.closedPoint 𝕜) ∈ U) (g : A ⟶ A)
    (F : P →L[𝕜] P)
    (hF : ∀ p, φ (F p) = SchemePointTopology.map g.left (Over.w g) (φ p)) (M : Matrix n n 𝕜)
    (hM : ∀ y ∈ infinitesimalPoints A (Spec.map (CommRingCat.ofHom (fstHom k 𝕜 𝕜).toRingHom))
        (Spec.map (CommRingCat.ofHom (inlAlgHom k 𝕜 𝕜).toRingHom) ≫ Spec.algebraMap k 𝕜),
      unitCoordinates z (y ≫ g) =
        M.map (CommRingCat.ofHom (inlAlgHom k 𝕜 𝕜).toRingHom) *ᵥ unitCoordinates z y) (v : P) :
    (fun i ↦ fderiv 𝕜 (fun p ↦ (φ p).val.sectionValue (z i)) 0 (F v)) =
      M *ᵥ fun i ↦ fderiv 𝕜 (fun p ↦ (φ p).val.sectionValue (z i)) 0 v := by
  obtain ⟨x, hx⟩ := hφ.exists_isJet v
  -- The image under `g` of the jet in the direction `v` is the jet in the direction `F v`.
  have hx' : IsJet φ 0 (F v) (SchemePointTopology.map g.left (Over.w g) x) := by
    have hφF : φ ∘ F = fun p ↦ SchemePointTopology.map g.left (Over.w g) (φ p) := funext hF
    have h1 : IsJet (φ ∘ F) 0 v (SchemePointTopology.map g.left (Over.w g) x) :=
      hφF ▸ hx.map g.left (Over.w g)
    have h2 := (isJet_comp_iff (c := F) (q := 0) (by rwa [map_zero]) F.hasFDerivAt).1 h1
    rwa [map_zero] at h2
  funext i
  have e1 := hx'.unitCoordinates_overHomOfAlgHom h0 z hU i
  rw [overHomOfAlgHom_map, hM _ (hx.overHomOfAlgHom_mem_infinitesimalPoints h0)] at e1
  have e2 := congrArg snd e1
  simp only [Matrix.mulVec, dotProduct, hx.unitCoordinates_overHomOfAlgHom h0 z hU,
    Matrix.map_apply, snd_inr, snd_sum] at e2
  rw [← e2]
  simp [Matrix.mulVec, dotProduct]

variable [IsCommMonObj A] {O : Type*} [Semiring O] {ρ : O →+* End (CommGrp.mk A)}
  {n : Type u} [Fintype n] {z : n → Γ(A.left, U)} {m : O → Matrix n n 𝕜}

/-- **The derivative of an immersion in a Lie chart.** Let `φ` be a family of points of a
commutative group scheme `A` with an action `ρ` of a ring `O`, an analytic immersion at `0`, let
`(U, z, m)` be a Lie chart of `A` over the point `Spec 𝕜` with at most as many coordinates as the
dimension of `P`, and let `F a` be continuous linear maps of `P` with `φ (F a p) = ρ a (φ p)`;
then `φ 0 = 1`, as `ρ 0` is trivial. The derivative at `0` of the coordinates `z i ∘ φ` is a
linear isomorphism `T : P ≃ 𝕜ⁿ`, and `T (F a v) = m a *ᵥ T v`. In particular the dimension of
`P` is the number of coordinates. -/
theorem IsAnalyticImmersionAt.exists_linearEquiv_mulVec (hφ : IsAnalyticImmersionAt φ 0)
    (hc : IsLieChart A ρ (Spec.algebraMap k 𝕜) U z m)
    (hn : Fintype.card n ≤ Module.finrank 𝕜 P) (F : O → P →L[𝕜] P)
    (hF : ∀ a p, φ (F a p) =
      SchemePointTopology.map (ρ a).asHom.hom.hom.hom.left (Over.w _) (φ p)) :
    ∃ T : P ≃ₗ[𝕜] (n → 𝕜),
      (∀ v i, T v i = fderiv 𝕜 (fun p ↦ (φ p).val.sectionValue (z i)) 0 v) ∧
        ∀ a v, T (F a v) = m a *ᵥ T v := by
  -- The endomorphism `ρ 0` is trivial, so `φ 0 = φ (F 0 0)` is the unit point.
  have h0 : φ 0 = 1 := by
    simpa only [map_zero, End.zero_asHom, CommGrp.zero_hom_hom_hom, map_one_left] using hF 0 0
  -- The unit point factors through `U`, so it maps the closed point into `U`.
  have h1 : (1 : Points (R := 𝕜) A.hom).val ⁻¹ᵁ U = ⊤ := by
    rw [← overHomOfAlgHom_left (AlgHom.id k 𝕜), overHomOfAlgHom_one]
    exact hc.preimage_one_eq_top _
  have hU : (1 : Points (R := 𝕜) A.hom).val (IsLocalRing.closedPoint 𝕜) ∈ U :=
    (Scheme.Hom.mem_preimage _).1 (h1.ge (TopologicalSpace.Opens.mem_top _))
  let T : P →ₗ[𝕜] (n → 𝕜) :=
    LinearMap.pi fun i ↦ (fderiv 𝕜 (fun p ↦ (φ p).val.sectionValue (z i)) 0 : P →ₗ[𝕜] 𝕜)
  have hT : Function.Injective T := (injective_iff_map_eq_zero _).2 fun v hv ↦
    hφ.eq_zero_of_fderiv_sectionValue_eq_zero hc.isEtaleCoordinates (h0 ▸ hU) fun i ↦
      congrFun hv i
  have : FiniteDimensional 𝕜 P := FiniteDimensional.of_injective T hT
  refine ⟨LinearEquiv.ofBijective T ⟨hT, ?_⟩, fun _ _ ↦ rfl, fun a v ↦ ?_⟩
  · exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((LinearMap.finrank_le_finrank_of_injective hT).antisymm
        (by rwa [Module.finrank_fintype_fun_eq_card]))).1 hT
  · exact hφ.isAnalyticFamilyAt.fderiv_sectionValue_comp_eq_mulVec h0 hU _ (F a) (hF a) (m a)
      (fun y hy ↦ hc.unitCoordinates_comp_asHom _ _ fst_surjective
        (by rw [CommRingCat.hom_ofHom]; exact kerIdeal_sq 𝕜 𝕜) y hy a) v

/-- **The signature condition in a Lie chart, read on the parameters.** Let `φ` be a family of
points of a commutative group scheme `A` with an action `ρ` of a ring `O`, an analytic immersion
at `0`, let `(U, z, m)` be a Lie chart of `A` over the point `Spec 𝕜` with at most as many
coordinates as the dimension of `P`, and let `F a` be continuous linear maps of `P` with
`φ (F a p) = ρ a (φ p)`. For `χ : O → 𝕜` and `b c : O`, the matrices `m a` satisfy the signature
condition for `χ`, `b`, `c` if and only if some `Y ≠ 0` in `P` has `F a Y = χ a • Y` for all `a`
and `F b - χ c` maps `P` into the line `𝕜 Y`. -/
theorem IsAnalyticImmersionAt.hasSignature_iff [DecidableEq n] (hφ : IsAnalyticImmersionAt φ 0)
    (hc : IsLieChart A ρ (Spec.algebraMap k 𝕜) U z m)
    (hn : Fintype.card n ≤ Module.finrank 𝕜 P) (F : O → P →L[𝕜] P)
    (hF : ∀ a p, φ (F a p) =
      SchemePointTopology.map (ρ a).asHom.hom.hom.hom.left (Over.w _) (φ p))
    (χ : O → 𝕜) (b c : O) :
    HasSignature χ m b c ↔ ∃ Y : P, Y ≠ 0 ∧ (∀ a, F a Y = χ a • Y) ∧
      ∀ v, F b v - χ c • v ∈ Submodule.span 𝕜 {Y} := by
  obtain ⟨T, -, hT⟩ := hφ.exists_linearEquiv_mulVec hc hn F hF
  exact hasSignature_iff_of_linearEquiv (fun a ↦ (F a : P →ₗ[𝕜] P)) T hT

end Group

end Unit

section Uniformization

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R] [Algebra k ℂ] [Algebra R ℂ]
  [IsScalarTower k R ℂ] {A : Over (Spec (.of k))} [GrpObj A] [IsCommMonObj A]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {O : Type*} [Semiring O] {ρ : O →+* End (CommGrp.mk A)}
  {n : Type} [Fintype n] [DecidableEq n] {U : A.left.Opens} {z : n → Γ(A.left, U)}
  {m : O → Matrix n n ℂ} {e : V →+ Additive (Points (R := R) A.hom)}

/-- **The signature condition of a uniformised group scheme.** Let `e : V → A(R)` be a
uniformisation of a commutative group scheme `A` with an action `ρ` of a ring `O`, let `(U, z, m)`
be a Lie chart of `A` over the complex point with at most as many coordinates as the dimension of
`V`, and let `F a` be continuous linear maps of `V` with `e (F a v) = ρ a (e v)`. For `χ : O → ℂ`
and `b c : O`, the matrices `m a` satisfy the signature condition for `χ`, `b`, `c` if and only
if some `Y ≠ 0` in `V` has `F a Y = χ a • Y` for all `a` and `F b - χ c` maps `V` into the line
`ℂ Y`. -/
theorem IsUniformization.hasSignature_iff (he : IsUniformization e)
    (hc : IsLieChart A ρ (Spec.algebraMap k ℂ) U z m)
    (hn : Fintype.card n ≤ Module.finrank ℂ V) (F : O → V →L[ℂ] V)
    (hF : ∀ a v, (e (F a v)).toMul =
      map (ρ a).asHom.hom.hom.hom.left (Over.w _) (e v).toMul) (χ : O → ℂ) (b c : O) :
    HasSignature χ m b c ↔ ∃ Y : V, Y ≠ 0 ∧ (∀ a, F a Y = χ a • Y) ∧
      ∀ v, F b v - χ c • v ∈ Submodule.span ℂ {Y} :=
  (he.isAnalyticImmersionAt 0).hasSignature_iff hc hn F
    (fun a v ↦ by rw [hF, map_mapAlgHom]) χ b c

end Uniformization

end TauCeti.SchemePointTopology
