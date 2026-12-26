/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.AlgebraicGeometry.TangentSpace.FirstOrderBound
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Immersion
public import TauCeti.Analysis.Analytic.Polynomial.EventuallyZero
public import TauCeti.RingTheory.Smooth.AwayOfUnramified
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.RingTheory.Unramified.DualNumber

/-!
# Smoothness near an arc, from an immersive analytic family and a tangent bound

Let `s : X ⟶ Spec R` be locally of finite type over a normal domain `R ⊆ ℂ`, and let `φ` be a family
of complex points of `X` with `d` parameters that is an analytic immersion at `w₀`
(`TauCeti.SchemePointTopology.IsAnalyticImmersionAt`) and whose point at `w₀` specialises to its
points nearby. Let `arc : Spec V ⟶ X`, for a local domain `V` with a map `ι : V → ℂ`, extend the
point `φ w₀`, and suppose that every first-order deformation of the closed point of the arc that is
constant over `Spec R` and in no direction constant has at most `d` directions. Then `s` is smooth
of relative dimension `d` on an open set through which the arc factors
(`TauCeti.SchemePointTopology.exists_smoothOfRelativeDimension_of_isAnalyticImmersionAt`).

The tangent bound bounds the fibre of the differentials at the closed point of the arc
(`AlgebraicGeometry.Scheme.finrank_tensor_kaehlerDifferential_le_of_forall`), so `d` functions on
an affine chart are an unramified map to affine `d`-space over `R` there
(`Algebra.exists_hasStandardEtaleSurjectionOn_of_finrank_tensor_kaehlerDifferential_le`). On the
family `φ` these functions are a submersion at `w₀`, so the map is dominant, and it is étale near
the arc because `R` is normal (`Algebra.exists_isStandardSmoothOfRelativeDimension_away`).

## Main results

In the namespace `TauCeti.SchemePointTopology`:

* `IsAnalyticImmersionAt.eq_zero_of_fderiv_sectionValue_algebraMap_eq_zero`: along an immersive
  family, the functions from a ring over which a chart is formally unramified are not all constant
  to first order in a nonzero direction.
* `IsAnalyticImmersionAt.eq_zero_of_sectionValue_algebraMap_eq_zero`: such functions, if they are
  `d` in number, are algebraically independent at the point.
* `exists_smoothOfRelativeDimension_of_isAnalyticImmersionAt`: the smoothness criterion.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/General/Geometry/SmoothnessCriterion.lean`
(`New.Variety.eq_zero_of_fderiv_ofSection_eq_zero`, `New.Variety.eq_zero_of_ofSection_eq_zero`,
`New.Variety.exists_smooth_open_of_standardSmooth_away`,
`New.Variety.exists_landsIn_smoothOfRelativeDimension`).
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing Topology Filter TrivSqZeroExt TensorProduct
  KaehlerDifferential Module

universe u

namespace TauCeti.SchemePointTopology

section General

variable {R 𝕜 : Type u} [CommRing R] [NontriviallyNormedField 𝕜] [Algebra R 𝕜] {X : Scheme.{u}}
  {s : X ⟶ Spec (.of R)}

/-- In an affine chart `W` of `X`, let `A` act on `Γ(X, W)` with `Γ(X, W)[1/f]` formally unramified
over `A`, and let the point `φ w₀` of a family that is an analytic immersion at `w₀` lie in the
basic open of `f`. If the functions coming from `A` are constant to first order along the family in
the direction `v`, then `v = 0`. -/
theorem IsAnalyticImmersionAt.eq_zero_of_fderiv_sectionValue_algebraMap_eq_zero {P : Type*}
    [NormedAddCommGroup P] [NormedSpace 𝕜 P] {φ : P → Points (R := 𝕜) s} {w₀ : P} {A : Type u}
    [CommRing A] {W : X.Opens} (hW : IsAffineOpen W) [Algebra A Γ(X, W)] {f : Γ(X, W)}
    [Algebra.FormallyUnramified A (Localization.Away f)] (h_imm : IsAnalyticImmersionAt φ w₀)
    (hf : (φ w₀).val (closedPoint 𝕜) ∈ X.basicOpen f) {v : P}
    (hA : ∀ a : A, fderiv 𝕜 (fun w ↦ (φ w).val.sectionValue (algebraMap A Γ(X, W) a)) w₀ v = 0) :
    v = 0 := by
  -- The jet `x` along `v` factors through `Spec Γ(X, W)[1/f]`, by a ring map `θ` to `𝕜[ε]` that is
  -- constant on `A`, hence the constant lift of its reduction: `φ` is constant to first order.
  obtain ⟨h_an, h_imm⟩ := isAnalyticImmersionAt_iff.mp h_imm
  obtain ⟨x, hx⟩ := h_an.exists_isJet v
  refine h_imm v ?_
  obtain ⟨θ, hθ⟩ :=
    hW.exists_specMap_comp_eq_of_mem_basicOpen f x.val (hx.apply_closedPoint_mem hf)
  have hW₀ : (φ w₀).val (closedPoint 𝕜) ∈ W := X.basicOpen_le f hf
  have h_val (b : Γ(X, W)) : θ (algebraMap Γ(X, W) (Localization.Away f) b) =
      jetDualNumber (fun w ↦ (φ w).val.sectionValue b) w₀ v := by
    have h := isJet_iff.mp hx W hW₀ b
    rw [← hθ, ← Category.assoc, ← Spec.map_comp,
      Scheme.Hom.sectionValue_specMap_comp_fromSpec] at h
    simpa using h
  have θ_snd (a : A) : (θ (algebraMap A (Localization.Away f) a)).snd = 0 := by
    rw [IsScalarTower.algebraMap_apply A Γ(X, W) (Localization.Away f), h_val, snd_jetDualNumber,
      hA a]
  have θ_eq := Algebra.FormallyUnramified.eq_inlHom_comp_of_snd_algebraMap_eq_zero θ.hom θ_snd
  refine (h_an.isFirstOrderConstAt_iff_of_isAffineOpen hW hW₀).2 fun b ↦ ?_
  have h := congrArg TrivSqZeroExt.snd
    ((h_val b).symm.trans (RingHom.congr_fun θ_eq (algebraMap Γ(X, W) (Localization.Away f) b)))
  simpa [snd_jetDualNumber] using h

/-- In an affine chart `W` over `Spec R`, with `R` inside a complete field `𝕜`, let
`R[X₁, …, X_d]` act on `Γ(X, W)` over `R`, with `Γ(X, W)[1/f]` formally unramified over it, and
let `φ` be a family that is an analytic immersion at `w₀`, with `φ w₀` in the basic open of `f`
and specialising to its nearby points.
Then a polynomial whose image vanishes at `φ w₀` is zero, that is, the values at `φ w₀` of the
images of the `Xᵢ` are algebraically independent over `R`. -/
theorem IsAnalyticImmersionAt.eq_zero_of_sectionValue_algebraMap_eq_zero [CompleteSpace 𝕜]
    {d : ℕ} {φ : (Fin d → 𝕜) → Points (R := 𝕜) s} {w₀ : Fin d → 𝕜} {W : X.Opens}
    (hW : IsAffineOpen W) [Algebra R Γ(X, W)]
    (hρ : Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, W))) = hW.fromSpec ≫ s)
    (h_inj : Function.Injective (algebraMap R 𝕜)) [Algebra (MvPolynomial (Fin d) R) Γ(X, W)]
    [IsScalarTower R (MvPolynomial (Fin d) R) Γ(X, W)] {f : Γ(X, W)}
    [Algebra.FormallyUnramified (MvPolynomial (Fin d) R) (Localization.Away f)]
    (h_imm : IsAnalyticImmersionAt φ w₀) (hf : (φ w₀).val (closedPoint 𝕜) ∈ X.basicOpen f)
    (h_spec : ∀ᶠ w in 𝓝 w₀, (φ w₀).val (closedPoint 𝕜) ⤳ (φ w).val (closedPoint 𝕜))
    {Q : MvPolynomial (Fin d) R}
    (hQ : (φ w₀).val.sectionValue (algebraMap (MvPolynomial (Fin d) R) Γ(X, W) Q) = 0) :
    Q = 0 := by
  -- The images of the `Xᵢ` form a submersion along `φ` at `w₀`, and `Q` vanishes on its values
  -- near `w₀`.
  have h_an := (isAnalyticImmersionAt_iff.mp h_imm).1
  have hW₀ : (φ w₀).val (closedPoint 𝕜) ∈ W := X.basicOpen_le f hf
  -- The coordinates `Z` of the family: the values of the images of the `Xᵢ`.
  let Z : (Fin d → 𝕜) → Fin d → 𝕜 := fun w i ↦
    (φ w).val.sectionValue (algebraMap (MvPolynomial (Fin d) R) Γ(X, W) (MvPolynomial.X i))
  have h_val (w : Fin d → 𝕜) (hw : (φ w).val (closedPoint 𝕜) ∈ W) (P : MvPolynomial (Fin d) R) :
      (φ w).val.sectionValue (algebraMap (MvPolynomial (Fin d) R) Γ(X, W) P) =
        MvPolynomial.aeval (Z w) P :=
    sectionValue_algebraMap_eq_aeval s hW hρ.symm (φ w) hw P
  have h_ev : ∀ᶠ w in 𝓝 w₀, (φ w).val (closedPoint 𝕜) ∈ W := h_an.eventually_mem hW₀
  have hZ_an : AnalyticAt 𝕜 Z w₀ :=
    AnalyticAt.pi (f := fun i w ↦ (φ w).val.sectionValue
      (algebraMap (MvPolynomial (Fin d) R) Γ(X, W) (MvPolynomial.X i)))
      fun i ↦ isAnalyticFamilyAt_iff.mp h_an W hW₀ _
  have hP (P : MvPolynomial (Fin d) R) :
      AnalyticAt 𝕜 (fun y : Fin d → 𝕜 ↦ MvPolynomial.aeval y P) (Z w₀) :=
    AnalyticAt.aeval_mvPolynomial (f := fun y : Fin d → 𝕜 ↦ y)
      (fun i ↦ (ContinuousLinearMap.proj i : (Fin d → 𝕜) →L[𝕜] 𝕜).analyticAt _) P
  -- The derivative of `Z` at `w₀` is injective, hence surjective.
  have h_der : Function.Injective (fderiv 𝕜 Z w₀) := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv ↦
      h_imm.eq_zero_of_fderiv_sectionValue_algebraMap_eq_zero (A := MvPolynomial (Fin d) R) hW hf
        fun P ↦ ?_
    have h_eq : (fun w ↦ (φ w).val.sectionValue (algebraMap (MvPolynomial (Fin d) R) Γ(X, W) P))
        =ᶠ[𝓝 w₀] (fun y : Fin d → 𝕜 ↦ MvPolynomial.aeval y P) ∘ Z :=
      h_ev.mono fun w hw ↦ h_val w hw P
    rw [h_eq.fderiv_eq, fderiv_comp _ (hP P).differentiableAt hZ_an.differentiableAt,
      ContinuousLinearMap.comp_apply, hv, map_zero]
  have h_surj : (fderiv 𝕜 Z w₀).range = ⊤ :=
    LinearMap.range_eq_top.mpr <| LinearMap.injective_iff_surjective
      (f := (fderiv 𝕜 Z w₀ : (Fin d → 𝕜) →ₗ[𝕜] Fin d → 𝕜)).mp h_der
  refine MvPolynomial.eq_zero_of_eventually_eval_map_comp_eq_zero h_inj
    hZ_an.hasStrictFDerivAt h_surj ?_
  -- `Q` vanishes on the coordinates of the points near `w₀`, which specialise from `φ w₀`.
  filter_upwards [h_ev, h_spec] with w hw hsp
  rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, ← h_val w hw Q]
  by_contra hne
  have hmem : (φ w).val (closedPoint 𝕜) ∈
      X.basicOpen (algebraMap (MvPolynomial (Fin d) R) Γ(X, W) Q) :=
    (Scheme.Hom.apply_closedPoint_mem_basicOpen_iff _ _).mpr ⟨hw, Ne.isUnit hne⟩
  exact ((Scheme.Hom.apply_closedPoint_mem_basicOpen_iff _ _).mp
    (hsp.mem_open (X.basicOpen _).isOpen hmem)).2.ne_zero hQ

end General

variable {R : Type} [CommRing R] [Algebra R ℂ] {X : Scheme.{0}} {s : X ⟶ Spec (.of R)} {d : ℕ}
  {φ : (Fin d → ℂ) → Points (R := ℂ) s} {w₀ : Fin d → ℂ}

/-- Let an arc `Spec V ⟶ X` extend `φ w₀` and be given on an affine chart `W` by `α : Γ(X, W) → V`,
let `R[X₁, …, X_d]` act on `Γ(X, W)` over `R` with `Γ(X, W)[1/f]` formally unramified over it, and
let `α f` be a unit. If `φ` is an analytic immersion at `w₀` and `φ w₀` specialises to its nearby
points, then a polynomial whose image is killed by `α` is zero. -/
private lemma eq_zero_of_arc_algebraMap_eq_zero (h_inj : Function.Injective (algebraMap R ℂ))
    (h_imm : IsAnalyticImmersionAt φ w₀)
    (h_spec : ∀ᶠ w in 𝓝 w₀, (φ w₀).val (closedPoint ℂ) ⤳ (φ w).val (closedPoint ℂ))
    {V : Type} [CommRing V] {ι : V →+* ℂ} {arc : Spec (.of V) ⟶ X}
    (h_arc : Spec.map (CommRingCat.ofHom ι) ≫ arc = (φ w₀).val) {W : X.Opens}
    (hW : IsAffineOpen W) [Algebra R Γ(X, W)]
    (hρ : Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, W))) = hW.fromSpec ≫ s)
    {α : Γ(X, W) ⟶ CommRingCat.of V} (hα : Spec.map α ≫ hW.fromSpec = arc)
    [Algebra (MvPolynomial (Fin d) R) Γ(X, W)] [IsScalarTower R (MvPolynomial (Fin d) R) Γ(X, W)]
    {f : Γ(X, W)} [Algebra.FormallyUnramified (MvPolynomial (Fin d) R) (Localization.Away f)]
    (hαf : IsUnit (α f)) {Q : MvPolynomial (Fin d) R}
    (hQ : α (algebraMap (MvPolynomial (Fin d) R) Γ(X, W) Q) = 0) : Q = 0 := by
  have h_val₀ (b : Γ(X, W)) : (φ w₀).val.sectionValue b = ι (α b) := by
    rw [← h_arc, ← hα, ← Spec.map_comp_assoc, Scheme.Hom.sectionValue_specMap_comp_fromSpec]
    -- `α ≫ CommRingCat.ofHom ι` applied to `b` is `ι (α b)`
    rfl
  have h_pre₀ : (φ w₀).val ⁻¹ᵁ W = ⊤ := by
    rw [← h_arc, ← hα, Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage,
      hW.fromSpec_preimage_self, Scheme.Hom.preimage_top, Scheme.Hom.preimage_top]
  -- membership of `closedPoint ℂ` in the preimage is membership of its image in `W`
  have hW₀ : closedPoint ℂ ∈ (φ w₀).val ⁻¹ᵁ W := by
    rw [h_pre₀]
    trivial
  have hf₀ : (φ w₀).val (closedPoint ℂ) ∈ X.basicOpen f :=
    (Scheme.Hom.apply_closedPoint_mem_basicOpen_iff _ _).mpr
      ⟨hW₀, by rw [h_val₀]; exact hαf.map ι⟩
  refine h_imm.eq_zero_of_sectionValue_algebraMap_eq_zero hW hρ h_inj hf₀ h_spec ?_
  rw [h_val₀, hQ, map_zero]

omit [Algebra R ℂ] in
/-- Let `W` be an affine chart of `X` over `Spec R`, `f` a function on it and `g` one on
`Γ(X, W)[1/f]`, with `Γ(X, W)[1/f][1/g]` standard smooth of relative dimension `d` over `R`. Then
`s` is smooth of relative dimension `d` on an open set through which the point of `X` given by a
map `α` from `Γ(X, W)` to a local ring factors, if `α` extends to `Γ(X, W)[1/f][1/g]`. -/
private lemma exists_smoothOfRelativeDimension_of_away {W : X.Opens} (hW : IsAffineOpen W)
    [Algebra R Γ(X, W)] (hρ : Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, W))) = hW.fromSpec ≫ s)
    {f : Γ(X, W)} {g : Localization.Away f}
    [Algebra.IsStandardSmoothOfRelativeDimension d R (Localization.Away g)]
    {T : CommRingCat.{0}} (α : Γ(X, W) ⟶ T) (γ : Localization.Away g →+* T)
    (hγ : ∀ b, γ (algebraMap (Localization.Away f) (Localization.Away g)
      (algebraMap Γ(X, W) (Localization.Away f) b)) = α b) :
    ∃ U : X.Opens, (Spec.map α ≫ hW.fromSpec) ⁻¹ᵁ U = ⊤ ∧
      SmoothOfRelativeDimension d (U.ι ≫ s) := by
  let c : Spec (.of (Localization.Away g)) ⟶ X :=
    Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f) (Localization.Away g))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X, W) (Localization.Away f))) ≫ hW.fromSpec
  have hc : c ≫ s = Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g))) := by
    rw [IsScalarTower.algebraMap_eq R (Localization.Away f) (Localization.Away g),
      IsScalarTower.algebraMap_eq R Γ(X, W) (Localization.Away f)]
    simp only [c, Category.assoc, ← hρ, ← Spec.map_comp]
    -- both sides are `Spec` of the same composite of ring maps
    rfl
  refine ⟨c.opensRange, ?_,
    SmoothOfRelativeDimension.opensRange_ι_comp_of_isStandardSmoothOfRelativeDimension c hc⟩
  have h_fac : Spec.map α ≫ hW.fromSpec = Spec.map (CommRingCat.ofHom γ) ≫ c := by
    simp only [c, ← Spec.map_comp_assoc]
    congr 2
    exact CommRingCat.hom_ext (RingHom.ext fun b ↦ (hγ b).symm)
  rw [h_fac, Scheme.Hom.comp_preimage, Scheme.Hom.preimage_opensRange, Scheme.Hom.preimage_top]

/-- **Smoothness criterion.** Let `s : X ⟶ Spec R` be locally of finite type over a normal domain
`R ⊆ ℂ`, and let `φ` be a family of complex points with `d` parameters that is an analytic immersion
at `w₀`, whose point at `w₀` specialises to its points nearby. Let `arc : Spec V ⟶ X`, for a
domain `V` with a map `ι : V → ℂ`, extend `φ w₀`, and let `ϑ : V → k` be a local map to a
field (so `V` is local), giving the point `t = Spec ϑ ≫ arc` at the closed point of the arc.
Suppose that `finrank k M ≤ d` whenever a first-order deformation `τ` of `t` over `k ⊕ M*`,
constant over `Spec R`, is constant along `l : M` only for `l = 0`. Then `s` is smooth of relative
dimension `d` on an open set through which the arc factors. -/
theorem exists_smoothOfRelativeDimension_of_isAnalyticImmersionAt [IsIntegrallyClosed R]
    (h_inj : Function.Injective (algebraMap R ℂ)) [LocallyOfFiniteType s]
    (h_imm : IsAnalyticImmersionAt φ w₀)
    (h_spec : ∀ᶠ w in 𝓝 w₀, (φ w₀).val (closedPoint ℂ) ⤳ (φ w).val (closedPoint ℂ))
    {V : Type} [CommRing V] [IsDomain V] {ι : V →+* ℂ} {arc : Spec (.of V) ⟶ X}
    (h_arc : Spec.map (CommRingCat.ofHom ι) ≫ arc = (φ w₀).val)
    {k : Type} [Field k] (ϑ : V →+* k) [IsLocalHom ϑ]
    (h_tangent : ∀ (M : Type) [AddCommGroup M] [Module k M]
      (τ : Spec (.of (TrivSqZeroExt k (Dual k M))) ⟶ X),
      Spec.map (CommRingCat.ofHom (fstHom k k (Dual k M) : TrivSqZeroExt k (Dual k M) →+* k)) ≫ τ =
          Spec.map (CommRingCat.ofHom ϑ) ≫ arc →
      τ ≫ s = Spec.map (CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k (Dual k M)))) ≫
          Spec.map (CommRingCat.ofHom ϑ) ≫ arc ≫ s →
      (∀ l : M, Spec.map (CommRingCat.ofHom (TrivSqZeroExt.map (Dual.eval k M l)).toRingHom) ≫ τ =
          Spec.map (CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k k))) ≫
            Spec.map (CommRingCat.ofHom ϑ) ≫ arc → l = 0) →
      Module.finrank k M ≤ d) :
    ∃ U : X.Opens, arc ⁻¹ᵁ U = ⊤ ∧ SmoothOfRelativeDimension d (U.ι ≫ s) := by
  -- An affine chart `W` at the closed point of the arc, given by `α : Γ(X, W) → V` on the arc.
  obtain ⟨_, _⟩ : IsDomain R ∧ IsLocalRing V := ⟨h_inj.isDomain _, ϑ.domain_isLocalRing⟩
  obtain ⟨W, hW, hW_mem, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := arc (closedPoint V)) (U := ⊤) trivial
  have h_arcW := Scheme.preimage_eq_top_of_closedPoint_mem arc hW_mem
  let α : Γ(X, W) ⟶ CommRingCat.of V := arc.appLE W ⊤ h_arcW.ge ≫ (Scheme.ΓSpecIso _).hom
  have hα : Spec.map α ≫ hW.fromSpec = arc :=
    (Scheme.Hom.eq_specMap_comp_fromSpec arc hW h_arcW).symm
  let : Algebra R Γ(X, W) := s.sectionsAlgebra W
  have : Algebra.FiniteType R Γ(X, W) := RingHom.finiteType_algebraMap.mp
    (by rw [s.algebraMap_sections W]; exact s.finiteType_ΓSpecIso_inv_comp_appLE hW)
  have hρ := (s.fromSpec_toSpec hW).symm
  -- The tangent bound bounds the fibre of `Ω` at the closed point, so `d` functions `z` make some
  -- `Γ(X, W)[1/f]`, `f` nonzero there, a quotient of a standard étale `R[X₁, …, X_d]`-algebra.
  let : Algebra Γ(X, W) k := (ϑ.comp α.hom).toAlgebra
  have t_eq : Spec.map (CommRingCat.ofHom (algebraMap Γ(X, W) k)) ≫ hW.fromSpec =
      Spec.map (CommRingCat.ofHom ϑ) ≫ arc := by
    rw [← hα, ← Spec.map_comp_assoc]
    -- `algebraMap Γ(X, W) k` is `ϑ ∘ α` by definition
    rfl
  obtain ⟨z, f, hf_ne, C, π, hπ⟩ :=
    Algebra.exists_hasStandardEtaleSurjectionOn_of_finrank_tensor_kaehlerDifferential_le
      (Scheme.finrank_tensor_kaehlerDifferential_le_of_forall (d := d) (k := k) s hW.fromSpec
        hρ.symm (by simpa only [reassoc_of% t_eq, t_eq] using h_tangent))
  let : Algebra (MvPolynomial (Fin d) R) Γ(X, W) := (MvPolynomial.aeval z).toRingHom.toAlgebra
  have : IsScalarTower R (MvPolynomial (Fin d) R) Γ(X, W) :=
    .of_algebraMap_eq fun r ↦ (MvPolynomial.aeval z).commutes r |>.symm
  have : Algebra.FormallyUnramified (MvPolynomial (Fin d) R) (Localization.Away f) :=
    .of_surjective π hπ
  -- `f` is a unit at the closed point, so `α` factors through `Γ(X, W)[1/f]` by `β`; and
  -- `R[X₁, …, X_d]` embeds in `V`, so some `Γ(X, W)[1/f][1/g]` through which the arc factors is
  -- standard smooth of relative dimension `d` over `R`.
  have hαf : IsUnit (α f) := .of_map ϑ _ (Ne.isUnit hf_ne)
  let β : Localization.Away f →+* V := IsLocalization.Away.lift f hαf
  have hβ (b : Γ(X, W)) : β (algebraMap Γ(X, W) (Localization.Away f) b) = α b :=
    IsLocalization.Away.lift_eq f hαf b
  let : Algebra (Localization.Away f) V := β.toAlgebra
  let : Algebra (MvPolynomial (Fin d) R) V :=
    (β.comp (algebraMap (MvPolynomial (Fin d) R) (Localization.Away f))).toAlgebra
  have : IsScalarTower (MvPolynomial (Fin d) R) (Localization.Away f) V :=
    .of_algebraMap_eq fun _ ↦ rfl
  have h_injV : Function.Injective (algebraMap (MvPolynomial (Fin d) R) V) :=
    (injective_iff_map_eq_zero _).mpr fun Q hQ ↦ eq_zero_of_arc_algebraMap_eq_zero h_inj h_imm
      h_spec h_arc hW hρ hα hαf (by rw [← hβ, ← IsScalarTower.algebraMap_apply]; exact hQ)
  obtain ⟨g, hg, h_smooth⟩ :=
    Algebra.exists_isStandardSmoothOfRelativeDimension_away (R := R) h_injV C π hπ
  obtain ⟨U, hU, h_smoothU⟩ := exists_smoothOfRelativeDimension_of_away (d := d) hW hρ (g := g)
    (T := .of V) α (IsLocalization.Away.lift g hg) fun b ↦ by
      rw [IsLocalization.Away.lift_eq]; exact hβ b
  exact ⟨U, by rwa [hα] at hU, h_smoothU⟩

end TauCeti.SchemePointTopology
