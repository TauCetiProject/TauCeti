/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.TangentSpace.DualNumber
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Immersion

/-!
# The differential of an analytic family of points

Let `X` be a scheme over a nontrivially normed field `K` and `φ : P → X(K)` a family of `K`-points
that is analytic at `w`, with `φ w` supported at the point `x` of `X`. The differential of `φ` at
`w` is the linear map from `P` to the tangent space of the scheme `X` at `x` that takes a direction
`v` to the functional

`[s] ↦ D (z ↦ s (φ z)) (w) v`

on `𝔪_x ⧸ 𝔪_x ^ 2`, for `s` a regular function near `x` that vanishes at `x`. Its value at `v` is
the tangent vector of the jet of `φ` at `w` in the direction `v`, a point of `X` with values in the
dual numbers `K[ε]` (`TauCeti.SchemePointTopology.IsJet`). No smoothness of `X` is assumed.

The tangent space is the algebraic one, in the form `Module.Dual K (ZariskiCotangentSpace X x)` of
`AlgebraicGeometry.Scheme.Hom.tangentMap`; as `x` has residue field `K`, this is the Zariski tangent
space (`TauCeti.AlgebraicGeometry.zariskiTangentSpaceEquivDual`). For an affine scheme and its
algebra of functions, compare `TauCeti.PointTopology.pointDifferential`.

## Main definitions

* `TauCeti.SchemePointTopology.IsAnalyticFamilyAt.tangentMap`: the differential.

## Main results

* `TauCeti.SchemePointTopology.IsAnalyticFamilyAt.tangentMap_apply_toCotangent_germ`: the formula
  on classes of regular functions.
* `TauCeti.SchemePointTopology.IsAnalyticFamilyAt.tangentMap_eq_zero_iff`,
  `TauCeti.SchemePointTopology.IsAnalyticFamilyAt.injective_tangentMap_iff`: the differential
  vanishes on `v` exactly when `φ` is constant to first order in the direction `v`, so it is
  injective exactly when `φ` is an analytic immersion.
* `TauCeti.SchemePointTopology.IsAnalyticFamilyAt.tangentMap_map`,
  `TauCeti.SchemePointTopology.IsAnalyticFamilyAt.tangentMap_comp`: the chain rule, for a morphism
  of schemes and for a map of parameter spaces.

## References

* Stanford VIGRE notes, *Complex theory of abelian varieties* (2004), § 1.2, pp. 2–4,
  <https://math.stanford.edu/~conrad/vigregroup/vigre04/abvaran.pdf>.
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing Topology Filter TauCeti.AlgebraicGeometry

open scoped DualNumber

universe u

namespace TauCeti.SchemePointTopology

variable {K : Type u} [NontriviallyNormedField K] {X Y : Scheme.{u}} [X.Over (Spec (.of K))]
  [Y.Over (Spec (.of K))] {P : Type*} [NormedAddCommGroup P] [NormedSpace K P]
  {φ : P → Points (R := K) (X ↘ Spec (.of K))} {w v : P} {x : X}

/-- A point of `X` with values in a `K`-algebra is a morphism over `Spec K`. -/
private theorem isOver_val {R : Type u} [CommRing R] [Algebra K R]
    (y : Points (R := R) (X ↘ Spec (.of K))) : y.val.IsOver (Spec (.of K)) :=
  ⟨y.property⟩

attribute [local instance] isOver_val

/-- The tangent vector of a jet of `φ` at `w` in the direction `v` takes the class of the germ of a
regular function `s` to the derivative of `z ↦ s (φ z)` at `w` in the direction `v`. -/
private theorem IsJet.dualNumberTangentVector_toCotangent_germ
    {y : Points (R := K[ε]) (X ↘ Spec (.of K))} (hy : IsJet φ w v y)
    (hx : (φ w).val (closedPoint K) = x) {U : X.Opens} (hU : x ∈ U) (s : Γ(X, U))
    (hs : X.presheaf.germ U x hU s ∈ maximalIdeal _) :
    y.val.dualNumberTangentVector (hy.val_closedPoint.trans hx)
        (Ideal.toCotangent _ ⟨X.presheaf.germ U x hU s, hs⟩) =
      fderiv K (fun z ↦ (φ z).val.sectionValue s) w v := by
  rw [Scheme.Hom.dualNumberTangentVector_toCotangent_germ, isJet_iff.1 hy U (hx ▸ hU) s,
    snd_jetDualNumber]

namespace IsAnalyticFamilyAt

/-- **The differential of an analytic family of points.** Let `φ : P → X(K)` be analytic at `w`,
with `φ w` supported at `x`. The differential takes a direction `v` to the tangent vector at `x` of
the jet of `φ` at `w` in the direction `v`: the functional on `𝔪_x ⧸ 𝔪_x ^ 2` that takes the class
of a regular function `s` vanishing at `x` to the derivative of `z ↦ s (φ z)` at `w` in the
direction `v` (`tangentMap_apply_toCotangent_germ`). -/
noncomputable def tangentMap (hφ : IsAnalyticFamilyAt φ w)
    (hx : (φ w).val (closedPoint K) = x) :
    P →ₗ[K] Module.Dual K (ZariskiCotangentSpace X x) where
  toFun v := (hφ.exists_isJet v).choose.val.dualNumberTangentVector
    ((hφ.exists_isJet v).choose_spec.val_closedPoint.trans hx)
  map_add' v v' := LinearMap.ext fun c ↦ by
    obtain ⟨⟨a, ha⟩, rfl⟩ := Ideal.toCotangent_surjective _ c
    obtain ⟨U, hU, s, rfl⟩ := X.presheaf.exists_germ_eq a
    simp only [LinearMap.add_apply, map_add,
      (hφ.exists_isJet _).choose_spec.dualNumberTangentVector_toCotangent_germ hx hU s ha]
  map_smul' r v := LinearMap.ext fun c ↦ by
    obtain ⟨⟨a, ha⟩, rfl⟩ := Ideal.toCotangent_surjective _ c
    obtain ⟨U, hU, s, rfl⟩ := X.presheaf.exists_germ_eq a
    simp only [LinearMap.smul_apply, map_smul, RingHom.id_apply,
      (hφ.exists_isJet _).choose_spec.dualNumberTangentVector_toCotangent_germ hx hU s ha]

/-- The differential of `φ` at `w` takes `v` to the tangent vector of any jet of `φ` at `w` in the
direction `v`. -/
theorem tangentMap_eq_dualNumberTangentVector (hφ : IsAnalyticFamilyAt φ w)
    (hx : (φ w).val (closedPoint K) = x) {y : Points (R := K[ε]) (X ↘ Spec (.of K))}
    [y.val.IsOver (Spec (.of K))] (hy : IsJet φ w v y) :
    hφ.tangentMap hx v = y.val.dualNumberTangentVector (hy.val_closedPoint.trans hx) := by
  obtain rfl := hy.unique (hφ.exists_isJet v).choose_spec
  rfl

/-- **The differential on regular functions.** If `s` is regular on a neighbourhood of `x` and
vanishes at `x`, the differential of `φ` at `w` in the direction `v` takes the class of the germ of
`s` to the derivative of `z ↦ s (φ z)`. -/
@[simp]
theorem tangentMap_apply_toCotangent_germ (hφ : IsAnalyticFamilyAt φ w)
    (hx : (φ w).val (closedPoint K) = x) (v : P) {U : X.Opens} (hU : x ∈ U) (s : Γ(X, U))
    (hs : X.presheaf.germ U x hU s ∈ maximalIdeal _) :
    hφ.tangentMap hx v (Ideal.toCotangent _ ⟨X.presheaf.germ U x hU s, hs⟩) =
      fderiv K (fun z ↦ (φ z).val.sectionValue s) w v := by
  obtain ⟨y, hy⟩ := hφ.exists_isJet v
  rw [hφ.tangentMap_eq_dualNumberTangentVector hx hy,
    hy.dualNumberTangentVector_toCotangent_germ hx hU s hs]

/-- The differential of `φ` at `w` vanishes on `v` exactly when `φ` is constant to first order at
`w` in the direction `v`. -/
theorem tangentMap_eq_zero_iff (hφ : IsAnalyticFamilyAt φ w)
    (hx : (φ w).val (closedPoint K) = x) :
    hφ.tangentMap hx v = 0 ↔ IsFirstOrderConstAt φ w v := by
  obtain ⟨y, hy⟩ := hφ.exists_isJet v
  rw [hφ.tangentMap_eq_dualNumberTangentVector hx hy,
    Scheme.Hom.dualNumberTangentVector_eq_zero_iff, isFirstOrderConstAt_iff]
  subst hx
  exact forall₃_congr fun U hU s ↦ by rw [isJet_iff.1 hy U hU s, snd_jetDualNumber]

/-- **An analytic family is an analytic immersion exactly when its differential is injective.** -/
theorem injective_tangentMap_iff (hφ : IsAnalyticFamilyAt φ w)
    (hx : (φ w).val (closedPoint K) = x) :
    Function.Injective (hφ.tangentMap hx) ↔ IsAnalyticImmersionAt φ w := by
  rw [injective_iff_map_eq_zero, isAnalyticImmersionAt_iff, and_iff_right hφ]
  exact forall_congr' fun v ↦ imp_congr_left (hφ.tangentMap_eq_zero_iff hx)

/-- Families that agree near `w` have the same differential at `w`. -/
theorem tangentMap_congr {ψ : P → Points (R := K) (X ↘ Spec (.of K))}
    (hφ : IsAnalyticFamilyAt φ w) (hψ : IsAnalyticFamilyAt ψ w) (h : φ =ᶠ[𝓝 w] ψ)
    (hx : (φ w).val (closedPoint K) = x) (hx' : (ψ w).val (closedPoint K) = x) :
    hφ.tangentMap hx = hψ.tangentMap hx' := LinearMap.ext fun v ↦ by
  obtain ⟨j, hj⟩ := hφ.exists_isJet v
  rw [hφ.tangentMap_eq_dualNumberTangentVector hx hj,
    hψ.tangentMap_eq_dualNumberTangentVector hx' (h.isJet_iff.1 hj)]

/-- **Chain rule in the scheme.** The differential of the image of `φ` under a morphism `g` of
schemes over `Spec K` is the differential of `φ` followed by the tangent map of `g`. -/
theorem tangentMap_map (hφ : IsAnalyticFamilyAt φ w) (hx : (φ w).val (closedPoint K) = x)
    (g : X ⟶ Y) [g.IsOver (Spec (.of K))] {y : Y} (hg : g x = y)
    (hy : (SchemePointTopology.map g (comp_over g (Spec (.of K))) (φ w)).val (closedPoint K) = y)
    (v : P) :
    (hφ.map g (comp_over g (Spec (.of K)))).tangentMap hy v =
      g.tangentMap K hg (hφ.tangentMap hx v) := by
  obtain ⟨j, hj⟩ := hφ.exists_isJet v
  rw [hφ.tangentMap_eq_dualNumberTangentVector hx hj]
  refine ((hφ.map g (comp_over g (Spec (.of K)))).tangentMap_eq_dualNumberTangentVector hy
    (hj.map g (comp_over g (Spec (.of K))))).trans ?_
  have key (z : Spec (.of K[ε]) ⟶ Y) [z.IsOver (Spec (.of K))]
      (hz : z (closedPoint K[ε]) = y) (h : z = j.val ≫ g) : z.dualNumberTangentVector hz =
        g.tangentMap K hg (j.val.dualNumberTangentVector (hj.val_closedPoint.trans hx)) := by
    subst h
    exact (Scheme.Hom.tangentMap_dualNumberTangentVector j.val g _ hg hz).symm
  exact key _ _ (map_val g _ j)

/-- **Chain rule in the parameter.** The differential of `φ ∘ c` at `q` is the derivative of `c` at
`q` followed by the differential of `φ` at `w = c q`. -/
theorem tangentMap_comp {Q : Type*} [NormedAddCommGroup Q] [NormedSpace K Q] {c : Q → P}
    {c' : Q →L[K] P} {q : Q} (hφ : IsAnalyticFamilyAt φ w) (hw : c q = w)
    (hc : HasFDerivAt c c' q) (hφc : IsAnalyticFamilyAt (φ ∘ c) q)
    (hx : (φ w).val (closedPoint K) = x) (hx' : ((φ ∘ c) q).val (closedPoint K) = x) (u : Q) :
    hφc.tangentMap hx' u = hφ.tangentMap hx (c' u) := by
  subst hw
  obtain ⟨j, hj⟩ := hφc.exists_isJet u
  rw [hφc.tangentMap_eq_dualNumberTangentVector hx' hj,
    hφ.tangentMap_eq_dualNumberTangentVector hx ((isJet_comp_iff hφ hc).1 hj)]

end IsAnalyticFamilyAt

end TauCeti.SchemePointTopology
