/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DualNumber
public import TauCeti.Analysis.Calculus.FDeriv.DualNumber
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily

/-!
# Jets of analytic families of points of a scheme

Let `φ : P → X(𝕜)` be a family of `𝕜`-points of a scheme `X` over `k`, for a nontrivially normed
field `𝕜` such as `ℂ`. A point `x` of `X` with values in the dual numbers `𝕜[ε]` is a *jet* of `φ`
at `w` in the direction `v` if every regular function `s` near `φ w` has at `x` the value
`s (φ w) + (D (s ∘ φ) (w) v) ε`, the first-order expansion of `z ↦ s (φ z)` at `w` in the
direction `v` (`TauCeti.SchemePointTopology.IsJet`). Jets are read on regular functions only; the
tangent vector of a jet, in the tangent space of the scheme `X`, is in
`AnalyticFamily/TangentMap.lean`.

A family analytic at `w` has exactly one jet at `w` in each direction. On an affine open
neighbourhood `U` of `φ w` the jet is the point of the ring homomorphism `Γ(X, U) → 𝕜[ε]` of
first-order expansions, which is multiplicative by the rule of Leibniz. Jets obey the chain rule,
for morphisms of schemes and for differentiable maps of parameter spaces.

## Main definitions

* `TauCeti.SchemePointTopology.IsJet`: a `𝕜[ε]`-point is a jet of a family at `w` in a direction.

## Main results

* `TauCeti.SchemePointTopology.IsAnalyticFamilyAt.exists_sectionValue_eq_inl_add_inr`: the
  first-order expansions of the regular functions on an affine open neighbourhood, with the
  derivative read through a linear map to a module `M`, are the values at a point over `𝕜 ⊕ M`.
* `TauCeti.SchemePointTopology.IsAnalyticFamilyAt.exists_isJet`,
  `TauCeti.SchemePointTopology.IsJet.unique` and
  `TauCeti.SchemePointTopology.IsAnalyticFamilyAt.existsUnique_isJet`: jets of analytic families
  exist and are unique.
* `TauCeti.SchemePointTopology.IsJet.map` and `TauCeti.SchemePointTopology.isJet_comp_iff`: the
  chain rule, for a morphism of schemes and for a map of parameter spaces.
* `TauCeti.SchemePointTopology.IsJet.mapAlgHom_fstHom`: a jet at `w` reduces to `φ w` modulo `ε`;
  `TauCeti.SchemePointTopology.IsJet.val_closedPoint`: it is supported at the same point of `X`.
* `TauCeti.SchemePointTopology.IsAnalyticFamilyAt.isJet_iff_of_isAffineOpen`: jets are tested on
  the regular functions on one affine open neighbourhood.
* `Filter.EventuallyEq.isJet_iff`: families that agree near `w` have the same jets at `w`.
* `TauCeti.SchemePointTopology.isJet_zero_right`, `TauCeti.SchemePointTopology.isJet_const`: the
  jet in the direction `0`, and the jets of a constant family, are constant points.

## References

* Compare `New.HolomorphicAt.exists_isJet`, `New.IsJet.unique` and `New.isJet_comp_iff`
  (`Lib/Shimura/Uniformisation/HolomorphicFamilies`, in the folder `grh` of
  https://github.com/lsernau/grh-lean, commit 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0,
  Copyright 2026 Anthropic, PBC), cited for jets of holomorphic families of complex points.
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing Topology Filter TrivSqZeroExt

open scoped DualNumber

universe u

namespace TauCeti.SchemePointTopology

variable {k 𝕜 : Type u} [CommRing k] [NontriviallyNormedField 𝕜] [Algebra k 𝕜]
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  {φ : P → Points (R := 𝕜) f} {w v : P} {x y : Points (R := 𝕜[ε]) f}

/-- A point `x` with values in the dual numbers `𝕜[ε]` is a **jet** of the family `φ` of
`𝕜`-points at `w` in the direction `v` if the value at `x` of every regular function `s` on an open
neighbourhood of `φ w` is the first-order expansion `s (φ w) + (D (s ∘ φ) (w) v) ε` of
`z ↦ s (φ z)` at `w` in the direction `v`. The derivative is `fderiv`, which is `0` for a function
that is not differentiable at `w`. -/
def IsJet (φ : P → Points (R := 𝕜) f) (w v : P) (x : Points (R := 𝕜[ε]) f) : Prop :=
  ∀ U : X.Opens, (φ w).val (closedPoint 𝕜) ∈ U → ∀ s : Γ(X, U),
    x.val.sectionValue s = jetDualNumber (fun z ↦ (φ z).val.sectionValue s) w v

/-- The defining property of a jet of a family of points. -/
theorem isJet_iff :
    IsJet φ w v x ↔ ∀ U : X.Opens, (φ w).val (closedPoint 𝕜) ∈ U → ∀ s : Γ(X, U),
      x.val.sectionValue s = jetDualNumber (fun z ↦ (φ z).val.sectionValue s) w v :=
  Iff.rfl

/-- In the direction `0`, the constant point at `φ w` is a jet of the family `φ` at `w`. -/
theorem isJet_zero_right : IsJet φ w 0 (mapAlgHom (inlAlgHom k 𝕜 𝕜) (φ w)) := fun U hU s ↦ by
  rw [mapAlgHom_val, Scheme.Hom.sectionValue_specMap_comp _ _
    (Scheme.preimage_eq_top_of_closedPoint_mem _ hU), jetDualNumber_zero_right]
  simp

/-- The constant point at `y` is a jet of the constant family at `y`, in every direction. -/
theorem isJet_const (y : Points (R := 𝕜) f) :
    IsJet (fun _ : P ↦ y) w v (mapAlgHom (inlAlgHom k 𝕜 𝕜) y) := fun U hU s ↦ by
  rw [mapAlgHom_val, Scheme.Hom.sectionValue_specMap_comp _ _
    (Scheme.preimage_eq_top_of_closedPoint_mem _ hU), jetDualNumber_const]
  simp

/-- Families that agree near `w` have the same jets at `w`. -/
theorem _root_.Filter.EventuallyEq.isJet_iff {ψ : P → Points (R := 𝕜) f} (h : φ =ᶠ[𝓝 w] ψ) :
    IsJet φ w v x ↔ IsJet ψ w v x := by
  have hs (U : X.Opens) (s : Γ(X, U)) : (fun z ↦ (φ z).val.sectionValue s) =ᶠ[𝓝 w]
      fun z ↦ (ψ z).val.sectionValue s := h.mono fun z hz ↦ by simp only [hz]
  simp only [SchemePointTopology.isJet_iff, h.self_of_nhds, (hs _ _).jetDualNumber_eq]

/-- A point with values in the dual numbers and its reduction modulo `ε` are supported at the same
point of `X`. -/
theorem mapAlgHom_fstHom_val_closedPoint {K : Type u} [Field K] [Algebra k K]
    (y : Points (R := K[ε]) f) :
    (mapAlgHom (fstHom k K K) y).val (closedPoint K) = y.val (closedPoint K[ε]) :=
  have : IsLocalHom (fstHom k K K) := ⟨fun _ h ↦ isUnit_iff_isUnit_fst.2 h⟩
  mapAlgHom_val_closedPoint _ y

namespace IsJet

/-- A jet of `φ` at `w` maps the closed point into every open neighbourhood of `φ w`. -/
theorem apply_closedPoint_mem (hx : IsJet φ w v x) {U : X.Opens}
    (hU : (φ w).val (closedPoint 𝕜) ∈ U) : x.val (closedPoint 𝕜[ε]) ∈ U := by
  -- The value of `1` at `x` reduces modulo `ε` to the value `1` of `1` at `φ w`, so it is not `0`.
  refine Scheme.Hom.apply_closedPoint_mem_of_sectionValue_ne_zero (s := (1 : Γ(X, U))) _
    fun h0 ↦ ?_
  have h1 := congrArg TrivSqZeroExt.fst ((hx U hU 1).symm.trans h0)
  rw [fst_jetDualNumber, Scheme.Hom.sectionValue_one _
    (Scheme.preimage_eq_top_of_closedPoint_mem _ hU)] at h1
  exact one_ne_zero h1

/-- A jet of `φ` at `w` factors through every open neighbourhood of `φ w`. -/
theorem preimage_eq_top (hx : IsJet φ w v x) {U : X.Opens}
    (hU : (φ w).val (closedPoint 𝕜) ∈ U) : x.val ⁻¹ᵁ U = ⊤ :=
  Scheme.preimage_eq_top_of_closedPoint_mem _ (hx.apply_closedPoint_mem hU)

/-- **Jets are unique**: a family has at most one jet at `w` in the direction `v`. -/
theorem unique (hx : IsJet φ w v x) (hy : IsJet φ w v y) : x = y := by
  obtain ⟨U, hU, hw, -⟩ := exists_isAffineOpen_mem_and_subset
    (x := (φ w).val (closedPoint 𝕜)) (U := ⊤) trivial
  exact Subtype.ext (Scheme.Hom.ext_of_sectionValue_eq hU (hy.preimage_eq_top hw)
    fun s ↦ (hx U hw s).trans (hy U hw s).symm)

/-- The reduction modulo `ε` of a jet of `φ` at `w` is the point `φ w`. -/
theorem mapAlgHom_fstHom (hx : IsJet φ w v x) : mapAlgHom (fstHom k 𝕜 𝕜) x = φ w := by
  obtain ⟨U, hU, hw, -⟩ := exists_isAffineOpen_mem_and_subset
    (x := (φ w).val (closedPoint 𝕜)) (U := ⊤) trivial
  have hxU := hx.preimage_eq_top hw
  refine Subtype.ext (Scheme.Hom.ext_of_sectionValue_eq hU
    (Scheme.preimage_eq_top_of_closedPoint_mem _ hw) fun s ↦ ?_)
  rw [mapAlgHom_val, Scheme.Hom.sectionValue_specMap_comp _ _ hxU, hx U hw s]
  exact fst_jetDualNumber _ w v

/-- A jet of `φ` at `w` takes the closed point to the point of `X` underlying `φ w`. -/
theorem val_closedPoint (hx : IsJet φ w v x) :
    x.val (closedPoint 𝕜[ε]) = (φ w).val (closedPoint 𝕜) := by
  rw [← hx.mapAlgHom_fstHom, mapAlgHom_fstHom_val_closedPoint]

/-- **The chain rule for jets, in the scheme**: the image under a morphism of schemes over `k` of
a jet of `φ` is a jet of the image family. -/
theorem map {Y : Scheme.{u}} {fY : Y ⟶ Spec (.of k)} (hx : IsJet φ w v x) (g : X ⟶ Y)
    (hg : g ≫ fY = f) : IsJet (fun z ↦ map g hg (φ z)) w v (map g hg x) := fun V hV s ↦ by
  -- `hV` says `((φ w).val ≫ g) p ∈ V`, and `((φ w).val ≫ g) p` is `g ((φ w).val p)` by
  -- definition (`Scheme.Hom.comp_apply`).
  have hV' : (φ w).val (closedPoint 𝕜) ∈ g ⁻¹ᵁ V := by
    rw [map_val] at hV
    exact g.mem_preimage.2 hV
  simpa only [map_val, Scheme.Hom.sectionValue_comp] using hx (g ⁻¹ᵁ V) hV' (g.app V s)

end IsJet

/-- **The chain rule for jets, in the parameter**: for a family `φ` analytic at `c q` and a map
`c` of parameter spaces with derivative `c'` at `q`, the jets of `φ ∘ c` at `q` in the direction
`u` are the jets of `φ` at `c q` in the direction `c' u`. -/
theorem isJet_comp_iff {Q : Type*} [NormedAddCommGroup Q] [NormedSpace 𝕜 Q] {c : Q → P}
    {c' : Q →L[𝕜] P} {q u : Q} (hφ : IsAnalyticFamilyAt φ (c q)) (hc : HasFDerivAt c c' q) :
    IsJet (φ ∘ c) q u x ↔ IsJet φ (c q) (c' u) x :=
  forall₃_congr fun U hU s ↦ by
    simp only [Function.comp_apply,
      jetDualNumber_comp (isAnalyticFamilyAt_iff.1 hφ U hU s).differentiableAt hc]

/-- **Jets are tested on one affine open.** For a family `φ` analytic at `w` and an affine open
neighbourhood `U` of `φ w`, a point with values in `𝕜[ε]` is a jet of `φ` at `w` in the direction
`v` as soon as the regular functions on `U` have the right values at it. -/
theorem IsAnalyticFamilyAt.isJet_iff_of_isAffineOpen (hφ : IsAnalyticFamilyAt φ w) {U : X.Opens}
    (hU : IsAffineOpen U) (hw : (φ w).val (closedPoint 𝕜) ∈ U) :
    IsJet φ w v x ↔ ∀ s : Γ(X, U),
      x.val.sectionValue s = jetDualNumber (fun z ↦ (φ z).val.sectionValue s) w v := by
  refine ⟨fun h ↦ h U hw, fun h V hV s ↦ ?_⟩
  rw [isAnalyticFamilyAt_iff] at hφ
  -- Near `φ w`, the values satisfy `s * a ^ n = b` with `a`, `b` regular on `U`.
  obtain ⟨a, b, n, hwa, hab⟩ := hU.exists_sectionValue_mul_pow_eq hw hV s
  have ha0 : (φ w).val.sectionValue a ≠ 0 :=
    ((Scheme.Hom.apply_closedPoint_mem_basicOpen_iff _ a).mp hwa).2.ne_zero
  -- The value of `a` at `x` is a unit, so `x` factors through `D (a)`.
  have hxa : IsUnit (x.val.sectionValue a) := by
    rw [h a, isUnit_iff_isUnit_fst, fst_jetDualNumber]
    exact ha0.isUnit
  have hxD := Scheme.Hom.preimage_basicOpen_eq_top_of_isUnit_sectionValue _ hxa
  -- Near `w`, the functions `z ↦ s (φ z)`, `a (φ z)`, `b (φ z)` satisfy the same relation.
  have hev : (fun z ↦ (φ z).val.sectionValue s * (φ z).val.sectionValue a ^ n) =ᶠ[𝓝 w]
      fun z ↦ (φ z).val.sectionValue b := by
    filter_upwards [(hφ U hw a).continuousAt.eventually_ne ha0] with z hz
    exact hab _ (Scheme.Hom.preimage_basicOpen_eq_top_of_isUnit_sectionValue _ hz.isUnit)
  have hJ := hev.jetDualNumber_eq v
  rw [jetDualNumber_mul (hφ V hV s).differentiableAt ((hφ U hw a).differentiableAt.fun_pow n),
    jetDualNumber_pow (hφ U hw a).differentiableAt, ← h a, ← h b] at hJ
  exact (hxa.pow n).mul_left_injective ((hab _ hxD).trans hJ.symm)

/-- **First-order expansions are the values at a point.** Let `φ` be a family analytic at `w`, `U`
an affine open neighbourhood of `φ w`, and `L` a linear map from the continuous linear forms on `P`
to a `𝕜`-module `M`. Then there is a point `x` with values in the trivial square-zero extension
`𝕜 ⊕ M` that factors through `U` and at which every regular function `s` on `U` has the value
`s (φ w) + L (D (s ∘ φ) (w))`. For `M = 𝕜` and `L` the evaluation at `v`, this is the jet of `φ` at
`w` in the direction `v`. -/
theorem IsAnalyticFamilyAt.exists_sectionValue_eq_inl_add_inr {M : Type u} [AddCommGroup M]
    [Module 𝕜 M] [Module 𝕜ᵐᵒᵖ M] [IsCentralScalar 𝕜 M] [Module k M] [IsScalarTower k 𝕜 M]
    (hφ : IsAnalyticFamilyAt φ w) {U : X.Opens} (hU : IsAffineOpen U)
    (hw : (φ w).val (closedPoint 𝕜) ∈ U) (L : (P →L[𝕜] 𝕜) →ₗ[𝕜] M) :
    ∃ x : Points (R := TrivSqZeroExt 𝕜 M) f, x.val ⁻¹ᵁ U = ⊤ ∧ ∀ s : Γ(X, U),
      x.val.sectionValue s = inl ((φ w).val.sectionValue s) +
        inr (L (fderiv 𝕜 (fun z ↦ (φ z).val.sectionValue s) w)) := by
  have hd (s : Γ(X, U)) : DifferentiableAt 𝕜 (fun z ↦ (φ z).val.sectionValue s) w :=
    (isAnalyticFamilyAt_iff.1 hφ U hw s).differentiableAt
  have hev : ∀ᶠ z in 𝓝 w, (φ z).val ⁻¹ᵁ U = ⊤ :=
    (hφ.eventually_mem hw).mono fun z hz ↦ Scheme.preimage_eq_top_of_closedPoint_mem _ hz
  -- A function with a constant value `a` along `φ` near `w` has the expansion `a`.
  have hconst {s : Γ(X, U)} {a : 𝕜} (h : ∀ᶠ z in 𝓝 w, (φ z).val.sectionValue s = a) :
      (inl ((φ w).val.sectionValue s) + inr (L (fderiv 𝕜 (fun z ↦ (φ z).val.sectionValue s) w)) :
        TrivSqZeroExt 𝕜 M) = inl a := by
    have h' : (fun z ↦ (φ z).val.sectionValue s) =ᶠ[𝓝 w] fun _ ↦ a := h
    rw [h.self_of_nhds, h'.fderiv_eq]
    simp
  let := f.sectionsAlgebra U
  -- The expansions form a homomorphism of `k`-algebras, by the rule of Leibniz.
  let ρ : Γ(X, U) →ₐ[k] TrivSqZeroExt 𝕜 M :=
    { toFun s := inl ((φ w).val.sectionValue s) +
        inr (L (fderiv 𝕜 (fun z ↦ (φ z).val.sectionValue s) w))
      map_one' := (hconst (hev.mono fun z hz ↦ Scheme.Hom.sectionValue_one _ hz)).trans (inl_one _)
      map_mul' s t := by
        ext <;> simp [Scheme.Hom.sectionValue_mul, fderiv_fun_mul (hd s) (hd t)]
      map_zero' := (hconst (.of_forall fun _ ↦ Scheme.Hom.sectionValue_zero _)).trans (inl_zero _)
      map_add' s t := by
        ext <;> simp [Scheme.Hom.sectionValue_add, fderiv_fun_add (hd s) (hd t)]
      commutes' c := by
        refine (hconst (a := algebraMap k 𝕜 c) (hev.mono fun z hz ↦ ?_)).trans
          (algebraMap_eq_inl' k 𝕜 M c).symm
        rw [f.algebraMap_sections U]
        exact (Points.sectionValue_appLE _ _ hz ((Scheme.ΓSpecIso (.of k)).inv c)).trans
          (by rw [Iso.inv_hom_id_apply]) }
  refine ⟨chartPoint f (.of k Γ(X, U)) hU.fromSpec (f.fromSpec_toSpec hU) ρ, ?_, fun s ↦ ?_⟩
  · rw [chartPoint_val, Scheme.Hom.comp_preimage, hU.fromSpec_preimage_self,
      Scheme.Hom.preimage_top]
  · rw [chartPoint_val, Scheme.Hom.sectionValue_specMap_comp_fromSpec]
    simp [ρ]

/-- **Jets exist**: a family of points analytic at `w` has a jet at `w` in every direction. On an
affine open neighbourhood `U` of `φ w` it is the point of the ring homomorphism
`s ↦ s (φ w) + (D (s ∘ φ) (w) v) ε` from `Γ(X, U)` to `𝕜[ε]`. -/
theorem IsAnalyticFamilyAt.exists_isJet (hφ : IsAnalyticFamilyAt φ w) (v : P) :
    ∃ x : Points (R := 𝕜[ε]) f, IsJet φ w v x := by
  obtain ⟨U, hU, hw, -⟩ := exists_isAffineOpen_mem_and_subset
    (x := (φ w).val (closedPoint 𝕜)) (U := ⊤) trivial
  obtain ⟨x, -, hx⟩ := hφ.exists_sectionValue_eq_inl_add_inr hU hw
    (ContinuousLinearMap.apply 𝕜 𝕜 v).toLinearMap
  exact ⟨x, (hφ.isJet_iff_of_isAffineOpen hU hw).2 fun s ↦ (hx s).trans (by ext <;> simp)⟩

/-- **Jets exist and are unique**: a family of points analytic at `w` has exactly one jet at `w` in
each direction. -/
theorem IsAnalyticFamilyAt.existsUnique_isJet (hφ : IsAnalyticFamilyAt φ w) (v : P) :
    ∃! x : Points (R := 𝕜[ε]) f, IsJet φ w v x :=
  let ⟨x, hx⟩ := hφ.exists_isJet v
  ⟨x, hx, fun _ hy ↦ hy.unique hx⟩

end TauCeti.SchemePointTopology
