/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.RingTheory.Derivation.TrivSqZeroExt
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Immersion
public import TauCeti.Analysis.Analytic.Polynomial.EventuallyZero
public import TauCeti.RingTheory.Smooth.AwayOfUnramified

/-!
# Smoothness near an arc, from an immersive analytic family and a tangent bound

Let `s : X ⟶ Spec R` be locally of finite type over a normal domain `R ⊆ ℂ`, and let `φ` be a family
of complex points of `X` with `d` parameters that is an analytic immersion at `w₀`
(`TauCeti.SchemePointTopology.IsAnalyticImmersionAt`) and whose point at `w₀` specialises to its
points nearby. Let `arc : Spec V ⟶ X`, for a valuation subring `V` of `ℂ`, extend the point `φ w₀`,
and suppose that every first-order deformation of the closed point of the arc that is constant over
`Spec R` and in no direction constant has at most `d` directions. Then `s` is smooth of relative
dimension `d` on an open set through which the arc factors
(`TauCeti.SchemePointTopology.exists_smoothOfRelativeDimension_of_isAnalyticImmersionAt`).

The tangent bound makes `d` functions on an affine chart an unramified map to affine `d`-space
over `R` at the closed point of the arc (`AlgebraicGeometry.Scheme.finrank_cotangent_le_of_forall`);
on the family `φ` these functions are a submersion at `w₀`, so the map is dominant, and it is étale
near the arc because `R` is normal (`Algebra.exists_isStandardSmoothOfRelativeDimension_away`).

## Main results

* `AlgebraicGeometry.Scheme.finrank_cotangent_le_of_forall`: a bound for the first-order
  deformations of a point of an affine chart bounds the dimension of its cotangent space.
* `AlgebraicGeometry.IsAffineOpen.exists_specMap_comp_eq_of_mem_basicOpen`: a point with values in
  a local ring whose closed point lies in a basic open `D(f)` of an affine chart factors through
  `Spec Γ(X, W)[1/f]`.
* `TauCeti.SchemePointTopology.IsAnalyticImmersionAt.eq_zero_of_fderiv_algebraMap_eq_zero`: along
  an immersive family, the functions from a ring over which a chart is formally unramified are not
  all constant to first order in a nonzero direction.
* `TauCeti.SchemePointTopology.IsAnalyticImmersionAt.eq_zero_of_sectionValue_algebraMap_eq_zero`:
  such functions, if they are `d` in number, are algebraically independent at the point.
* `TauCeti.SchemePointTopology.exists_smoothOfRelativeDimension_of_isAnalyticImmersionAt`: the
  smoothness criterion.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/General/Geometry/SmoothnessCriterion.lean` (`New.Variety.finrank_cotangent_le`,
`New.Variety.eq_zero_of_fderiv_ofSection_eq_zero`, `New.Variety.eq_zero_of_ofSection_eq_zero`,
`New.Variety.exists_smooth_open_of_standardSmooth_away`,
`New.Variety.exists_landsIn_smoothOfRelativeDimension`).
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing Topology Filter TrivSqZeroExt TensorProduct
  KaehlerDifferential Module

namespace AlgebraicGeometry.Scheme

/-- Let `j : Spec B ⟶ X` be a monomorphism over `Spec R`, and `t` the point of `X` with values in
a field `k` given by `B → k`. Suppose that `finrank k M ≤ d` whenever a first-order deformation `τ`
of `t` over `k ⊕ M*`, constant over `Spec R`, is constant along `l : M` only for `l = 0`. Then the
cotangent space `k ⊗[B] Ω[B⁄R]` has dimension at most `d`. -/
theorem finrank_cotangent_le_of_forall {d : ℕ} {X : Scheme.{u}} {R : Type u} [CommRing R]
    {B : CommRingCat.{u}} {k : Type u} [Field k] [Algebra R B] [Algebra B k] (s : X ⟶ Spec (.of R))
    (j : Spec B ⟶ X) [Mono j]
    (hj : j ≫ s = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (h_tangent : ∀ (M : Type u) [AddCommGroup M] [Module k M]
      (τ : Spec (.of (TrivSqZeroExt k (Dual k M))) ⟶ X),
      Spec.map (CommRingCat.ofHom (fstHom k k (Dual k M) : TrivSqZeroExt k (Dual k M) →+* k)) ≫ τ =
          Spec.map (CommRingCat.ofHom (algebraMap B k)) ≫ j →
      τ ≫ s = Spec.map (CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k (Dual k M)))) ≫
          Spec.map (CommRingCat.ofHom (algebraMap B k)) ≫ j ≫ s →
      (∀ l : M, Spec.map (CommRingCat.ofHom (TrivSqZeroExt.map (Dual.eval k M l)).toRingHom) ≫ τ =
          Spec.map (CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k k))) ≫
            Spec.map (CommRingCat.ofHom (algebraMap B k)) ≫ j → l = 0) →
      Module.finrank k M ≤ d) :
    Module.finrank k (k ⊗[B] Ω[B⁄R]) ≤ d := by
  -- Apply `h_tangent` to the dual of the cotangent space and the first-order point `x ↦ x(t) + dx`.
  let : Algebra R k := ((algebraMap B k).comp (algebraMap R B)).toAlgebra
  have : IsScalarTower R B k := .of_algebraMap_eq fun _ ↦ rfl
  let D' : Derivation R B (k ⊗[B] Ω[B⁄R]) := (TensorProduct.mk B k Ω[B⁄R] 1).compDer (D R B)
  let τ₀ : B →ₐ[R] TrivSqZeroExt k (k ⊗[B] Ω[B⁄R]) :=
    (TauCeti.derivationToTrivSqZeroExtEquivLift R B k D').val
  let τ : B →+* TrivSqZeroExt k (Dual k (Dual k (k ⊗[B] Ω[B⁄R]))) :=
    (TrivSqZeroExt.map (Dual.eval k _)).toRingHom.comp τ₀.toRingHom
  have hτ_fst (b : B) : (τ b).fst = algebraMap B k b := by
    simp [τ, τ₀]
  have hτ_snd (b : B) (l : Dual k (k ⊗[B] Ω[B⁄R])) : (τ b).snd l = l (D' b) := by
    simp [τ, τ₀]
  rw [← Subspace.dual_finrank_eq]
  refine h_tangent _ (Spec.map (CommRingCat.ofHom τ) ≫ j) ?_ ?_ fun l hl ↦ ?_
  · -- the constant part of `τ` is `t`
    rw [← Category.assoc, ← Spec.map_comp]
    congr 2
    ext b
    simp [hτ_fst]
  · -- `τ` is constant on `R`, as `τ₀` is an `R`-algebra map
    simp only [Category.assoc, hj, ← Spec.map_comp]
    congr 1
    ext r <;> simp [hτ_fst, hτ_snd, D', TrivSqZeroExt.algebraMap_eq_inl,
      ← IsScalarTower.algebraMap_apply]
  · -- if the pull-back along `l` is constant, `l` kills every `dx`, and these span
    have hl' : (TrivSqZeroExt.map (Dual.eval k _ l)).toRingHom.comp τ =
        (algebraMap k (TrivSqZeroExt k k)).comp (algebraMap B k) := by
      simp only [← Spec.map_comp_assoc] at hl
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono j).mp hl))
    refine LinearMap.ext_on_range (span_range_tmul_D R k) fun b ↦ ?_
    have := congrArg TrivSqZeroExt.snd (RingHom.congr_fun hl' b)
    simpa [hτ_snd, D', TrivSqZeroExt.algebraMap_eq_inl] using this

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.IsAffineOpen

/-- A point `y` of `X` with values in a local ring whose closed point lies in the basic open of a
function `f` on an affine open `W` factors through `Spec Γ(X, W)[1/f]`. -/
theorem exists_specMap_comp_eq_of_mem_basicOpen {X : Scheme.{u}} {W : X.Opens}
    (hW : IsAffineOpen W) (f : Γ(X, W)) {T : CommRingCat.{u}} [IsLocalRing T] (y : Spec T ⟶ X)
    (hy : y (closedPoint T) ∈ X.basicOpen f) :
    ∃ θ : CommRingCat.of (Localization.Away f) ⟶ T,
      Spec.map θ ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(X, W) (Localization.Away f))) ≫
        hW.fromSpec = y := by
  let c := Spec.map (CommRingCat.ofHom (algebraMap Γ(X, W) (Localization.Away f))) ≫ hW.fromSpec
  have hc : c.opensRange = X.basicOpen f := by
    rw [Scheme.Hom.opensRange_comp, Scheme.Hom.opensRange_localizationAway,
      hW.fromSpec_image_basicOpen]
  have h_range : Set.range y ⊆ Set.range c := by
    have h_top := Scheme.preimage_eq_top_of_closedPoint_mem y hy
    rintro _ ⟨p, rfl⟩
    have hp : p ∈ y ⁻¹ᵁ X.basicOpen f := by
      rw [h_top]
      trivial
    exact (SetLike.ext_iff.mp hc _).mpr hp
  exact ⟨Spec.preimage (IsOpenImmersion.lift c y h_range), by
    rw [Spec.map_preimage, IsOpenImmersion.lift_fac]⟩

end AlgebraicGeometry.IsAffineOpen

namespace TauCeti.SchemePointTopology

variable {R : Type} [CommRing R] [Algebra R ℂ] {X : Scheme.{0}} {s : X ⟶ Spec (.of R)} {d : ℕ}
  {φ : (Fin d → ℂ) → Points (R := ℂ) s} {w₀ : Fin d → ℂ}

/-- The value at a complex point `x` over `Spec R` lying in an affine open `W` of a regular function
on `W` coming from `R` through `ρ`, where `Spec.map ρ = hW.fromSpec ≫ s`, is its image in `ℂ`. -/
private lemma sectionValue_eq_algebraMap {W : X.Opens} (hW : IsAffineOpen W)
    {ρ : CommRingCat.of R ⟶ Γ(X, W)} (hρ : Spec.map ρ = hW.fromSpec ≫ s) (x : Points (R := ℂ) s)
    (hx : x.val ⁻¹ᵁ W = ⊤) (r : R) : x.val.sectionValue (ρ r) = algebraMap R ℂ r := by
  have h_eq := Scheme.Hom.eq_specMap_comp_fromSpec x.val hW hx
  have : ρ ≫ (x.val.appLE W ⊤ hx.ge ≫ (Scheme.ΓSpecIso (.of ℂ)).hom) =
      CommRingCat.ofHom (algebraMap R ℂ) := by
    refine Spec.map_injective ?_
    rw [Spec.map_comp, hρ, ← Category.assoc, ← h_eq, x.property]
  rw [Scheme.Hom.sectionValue_of_preimage_eq_top _ hx]
  exact congrArg (fun g ↦ g.hom r) this

/-- In an affine chart `W` of `X`, let `A` act on `Γ(X, W)` with `Γ(X, W)[1/f]` formally unramified
over `A`, and let the point `φ w₀` of a family that is an analytic immersion at `w₀` lie in the
basic open of `f`. If the functions coming from `A` are constant to first order along the family in
the direction `v`, then `v = 0`. -/
theorem IsAnalyticImmersionAt.eq_zero_of_fderiv_algebraMap_eq_zero {A : Type} [CommRing A]
    {W : X.Opens} (hW : IsAffineOpen W) [Algebra A Γ(X, W)] {f : Γ(X, W)}
    [Algebra.FormallyUnramified A (Localization.Away f)] (h_imm : IsAnalyticImmersionAt φ w₀)
    (hf : (φ w₀).val (closedPoint ℂ) ∈ X.basicOpen f) {v : Fin d → ℂ}
    (hA : ∀ a : A, fderiv ℂ (fun w ↦ (φ w).val.sectionValue (algebraMap A Γ(X, W) a)) w₀ v = 0) :
    v = 0 := by
  -- The jet `x` along `v` factors through `Spec Γ(X, W)[1/f]`, by a ring map `θ` to `ℂ[ε]` that is
  -- constant on `A`, hence the constant lift of its reduction: `x` is the constant point.
  obtain ⟨h_an, h_imm⟩ := isAnalyticImmersionAt_iff.mp h_imm
  obtain ⟨x, hx⟩ := h_an.exists_isJet v
  refine h_imm v ?_
  obtain ⟨θ, hθ⟩ :=
    hW.exists_specMap_comp_eq_of_mem_basicOpen f x.val (hx.apply_closedPoint_mem hf)
  have hW₀ : (φ w₀).val (closedPoint ℂ) ∈ W := X.basicOpen_le f hf
  have θ_snd (a : A) : (θ (algebraMap A (Localization.Away f) a)).snd = 0 := by
    have h_val := isJet_iff.mp hx W hW₀ (algebraMap A Γ(X, W) a)
    rw [← hθ, ← Category.assoc, ← Spec.map_comp,
      Scheme.Hom.sectionValue_specMap_comp_fromSpec] at h_val
    rw [IsScalarTower.algebraMap_apply A Γ(X, W) (Localization.Away f)]
    simpa [snd_jetDualNumber, hA a] using congrArg TrivSqZeroExt.snd h_val
  have θ_eq := Algebra.FormallyUnramified.eq_inlHom_comp_of_snd_algebraMap_eq_zero θ.hom θ_snd
  -- So `x` is the constant point at its reduction `φ w₀`.
  have hθ' : θ = CommRingCat.ofHom ((inlHom ℂ ℂ).comp ((fstHom ℂ ℂ ℂ).toRingHom.comp θ.hom)) :=
    CommRingCat.hom_ext θ_eq
  have hx_eq : x = mapAlgHom (inlAlgHom R ℂ ℂ) (φ w₀) := by
    rw [← hx.mapAlgHom_fstHom]
    refine Subtype.ext ?_
    rw [mapAlgHom_val, mapAlgHom_val, ← hθ, hθ']
    simp only [← Spec.map_comp_assoc]
    congr 2
  rw [isFirstOrderConstAt_iff_isJet, ← hx_eq]
  exact hx

/-- At a complex point `x` in an affine chart `W` over `Spec R`, the value of the image of a
polynomial `P` over `R` under an `R`-algebra map `R[Xᵢ] → Γ(X, W)` is `P` evaluated at the values of
the images of the variables. -/
private lemma sectionValue_algebraMap_eq_aeval {W : X.Opens} (hW : IsAffineOpen W)
    [Algebra R Γ(X, W)] (hρ : Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, W))) = hW.fromSpec ≫ s)
    {σ : Type} [Algebra (MvPolynomial σ R) Γ(X, W)] [IsScalarTower R (MvPolynomial σ R) Γ(X, W)]
    (x : Points (R := ℂ) s) (hx : x.val (closedPoint ℂ) ∈ W) (P : MvPolynomial σ R) :
    x.val.sectionValue (algebraMap (MvPolynomial σ R) Γ(X, W) P) =
      MvPolynomial.aeval
        (fun i ↦ x.val.sectionValue (algebraMap (MvPolynomial σ R) Γ(X, W) (.X i))) P := by
  have hx' := Scheme.preimage_eq_top_of_closedPoint_mem _ hx
  let e := (x.val.appLE W ⊤ hx'.ge ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom
  have h_e (g : Γ(X, W)) : x.val.sectionValue g = e g :=
    Scheme.Hom.sectionValue_of_preimage_eq_top _ hx' g
  have h_comp : e.comp (algebraMap (MvPolynomial σ R) Γ(X, W)) =
      (MvPolynomial.aeval fun i ↦
        x.val.sectionValue (algebraMap (MvPolynomial σ R) Γ(X, W) (.X i))).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun i ↦ ?_
    · rw [RingHom.comp_apply, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
        ← h_e]
      refine (sectionValue_eq_algebraMap hW hρ _ hx' r).trans ?_
      simp
    · simp [h_e]
  rw [h_e]
  exact RingHom.congr_fun h_comp P

/-- In an affine chart `W` over `Spec R`, with `R ⊆ ℂ`, let `R[X₁, …, X_d]` act on `Γ(X, W)` over
`R`, with `Γ(X, W)[1/f]` formally unramified over it, and let `φ` be a family that is an analytic
immersion at `w₀`, with `φ w₀` in the basic open of `f` and specialising to its nearby points.
Then a polynomial whose image vanishes at `φ w₀` is zero: the images of the `Xᵢ` form a submersion
along `φ`, and the polynomial vanishes near `w₀` on it. -/
theorem IsAnalyticImmersionAt.eq_zero_of_sectionValue_algebraMap_eq_zero {W : X.Opens}
    (hW : IsAffineOpen W) [Algebra R Γ(X, W)]
    (hρ : Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, W))) = hW.fromSpec ≫ s)
    (h_inj : Function.Injective (algebraMap R ℂ)) [Algebra (MvPolynomial (Fin d) R) Γ(X, W)]
    [IsScalarTower R (MvPolynomial (Fin d) R) Γ(X, W)] {f : Γ(X, W)}
    [Algebra.FormallyUnramified (MvPolynomial (Fin d) R) (Localization.Away f)]
    (h_imm : IsAnalyticImmersionAt φ w₀) (hf : (φ w₀).val (closedPoint ℂ) ∈ X.basicOpen f)
    (h_spec : ∀ᶠ w in 𝓝 w₀, (φ w₀).val (closedPoint ℂ) ⤳ (φ w).val (closedPoint ℂ))
    {Q : MvPolynomial (Fin d) R}
    (hQ : (φ w₀).val.sectionValue (algebraMap (MvPolynomial (Fin d) R) Γ(X, W) Q) = 0) :
    Q = 0 := by
  have h_an := (isAnalyticImmersionAt_iff.mp h_imm).1
  have hW₀ : (φ w₀).val (closedPoint ℂ) ∈ W := X.basicOpen_le f hf
  -- The coordinates `Z` of the family: the values of the images of the `Xᵢ`.
  let Z : (Fin d → ℂ) → Fin d → ℂ := fun w i ↦
    (φ w).val.sectionValue (algebraMap (MvPolynomial (Fin d) R) Γ(X, W) (MvPolynomial.X i))
  have h_val (w : Fin d → ℂ) (hw : (φ w).val (closedPoint ℂ) ∈ W) (P : MvPolynomial (Fin d) R) :
      (φ w).val.sectionValue (algebraMap (MvPolynomial (Fin d) R) Γ(X, W) P) =
        MvPolynomial.aeval (Z w) P :=
    sectionValue_algebraMap_eq_aeval hW hρ (φ w) hw P
  have h_ev : ∀ᶠ w in 𝓝 w₀, (φ w).val (closedPoint ℂ) ∈ W := h_an.eventually_mem hW₀
  have hZ_an : AnalyticAt ℂ Z w₀ :=
    AnalyticAt.pi (f := fun i w ↦ (φ w).val.sectionValue
      (algebraMap (MvPolynomial (Fin d) R) Γ(X, W) (MvPolynomial.X i)))
      fun i ↦ isAnalyticFamilyAt_iff.mp h_an W hW₀ _
  have hP (P : MvPolynomial (Fin d) R) :
      AnalyticAt ℂ (fun y : Fin d → ℂ ↦ MvPolynomial.aeval y P) (Z w₀) :=
    AnalyticAt.aeval_mvPolynomial (f := fun y : Fin d → ℂ ↦ y)
      (fun i ↦ (ContinuousLinearMap.proj i : (Fin d → ℂ) →L[ℂ] ℂ).analyticAt _) P
  -- The derivative of `Z` at `w₀` is injective, hence surjective.
  have h_der : Function.Injective (fderiv ℂ Z w₀) := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv ↦
      h_imm.eq_zero_of_fderiv_algebraMap_eq_zero (A := MvPolynomial (Fin d) R) hW hf fun P ↦ ?_
    have h_eq : (fun w ↦ (φ w).val.sectionValue (algebraMap (MvPolynomial (Fin d) R) Γ(X, W) P))
        =ᶠ[𝓝 w₀] (fun y : Fin d → ℂ ↦ MvPolynomial.aeval y P) ∘ Z :=
      h_ev.mono fun w hw ↦ h_val w hw P
    rw [h_eq.fderiv_eq, fderiv_comp _ (hP P).differentiableAt hZ_an.differentiableAt,
      ContinuousLinearMap.comp_apply, hv, map_zero]
  have h_surj : (fderiv ℂ Z w₀).range = ⊤ :=
    LinearMap.range_eq_top.mpr <| LinearMap.injective_iff_surjective
      (f := (fderiv ℂ Z w₀ : (Fin d → ℂ) →ₗ[ℂ] Fin d → ℂ)).mp h_der
  refine MvPolynomial.eq_zero_of_eventually_eval_map_comp_eq_zero h_inj
    hZ_an.hasStrictFDerivAt h_surj ?_
  -- `Q` vanishes on the coordinates of the points near `w₀`, which specialise from `φ w₀`.
  filter_upwards [h_ev, h_spec] with w hw hsp
  rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, ← h_val w hw Q]
  by_contra hne
  have hmem : (φ w).val (closedPoint ℂ) ∈
      X.basicOpen (algebraMap (MvPolynomial (Fin d) R) Γ(X, W) Q) :=
    (Scheme.Hom.apply_closedPoint_mem_basicOpen_iff _ _).mpr ⟨hw, Ne.isUnit hne⟩
  exact ((Scheme.Hom.apply_closedPoint_mem_basicOpen_iff _ _).mp
    (hsp.mem_open (X.basicOpen _).isOpen hmem)).2.ne_zero hQ

/-- Let an arc `Spec V ⟶ X` extend `φ w₀` and be given on an affine chart `W` by `α : Γ(X, W) → V`,
let `R[X₁, …, X_d]` act on `Γ(X, W)` over `R` with `Γ(X, W)[1/f]` formally unramified over it, and
let `α f` be a unit. If `φ` is an analytic immersion at `w₀` and `φ w₀` specialises to its nearby
points, then a polynomial whose image is killed by `α` is zero. -/
private lemma eq_zero_of_arc_algebraMap_eq_zero (h_inj : Function.Injective (algebraMap R ℂ))
    (h_imm : IsAnalyticImmersionAt φ w₀)
    (h_spec : ∀ᶠ w in 𝓝 w₀, (φ w₀).val (closedPoint ℂ) ⤳ (φ w).val (closedPoint ℂ))
    {V : ValuationSubring ℂ} {arc : Spec (.of V) ⟶ X}
    (h_arc : Spec.map (CommRingCat.ofHom V.subtype) ≫ arc = (φ w₀).val) {W : X.Opens}
    (hW : IsAffineOpen W) (h_arcW : arc ⁻¹ᵁ W = ⊤) [Algebra R Γ(X, W)]
    (hρ : Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, W))) = hW.fromSpec ≫ s)
    {α : Γ(X, W) ⟶ CommRingCat.of V} (hα : Spec.map α ≫ hW.fromSpec = arc)
    [Algebra (MvPolynomial (Fin d) R) Γ(X, W)] [IsScalarTower R (MvPolynomial (Fin d) R) Γ(X, W)]
    {f : Γ(X, W)} [Algebra.FormallyUnramified (MvPolynomial (Fin d) R) (Localization.Away f)]
    (hαf : IsUnit (α f)) {Q : MvPolynomial (Fin d) R}
    (hQ : α (algebraMap (MvPolynomial (Fin d) R) Γ(X, W) Q) = 0) : Q = 0 := by
  have h_val₀ (b : Γ(X, W)) : (φ w₀).val.sectionValue b = (α b : ℂ) := by
    rw [← h_arc, ← hα, ← Spec.map_comp_assoc, Scheme.Hom.sectionValue_specMap_comp_fromSpec]
    -- `CommRingCat.ofHom V.subtype` applied to `α b` is the coercion of `α b` to `ℂ`
    rfl
  have h_pre₀ : (φ w₀).val ⁻¹ᵁ W = ⊤ := by
    rw [← h_arc, Scheme.Hom.comp_preimage, h_arcW, Scheme.Hom.preimage_top]
  -- membership of `closedPoint ℂ` in the preimage is membership of its image in `W`
  have hW₀ : closedPoint ℂ ∈ (φ w₀).val ⁻¹ᵁ W := by
    rw [h_pre₀]
    trivial
  have hf₀ : (φ w₀).val (closedPoint ℂ) ∈ X.basicOpen f :=
    (Scheme.Hom.apply_closedPoint_mem_basicOpen_iff _ _).mpr
      ⟨hW₀, by rw [h_val₀]; exact hαf.map V.subtype⟩
  refine h_imm.eq_zero_of_sectionValue_algebraMap_eq_zero hW hρ h_inj hf₀ h_spec ?_
  rw [h_val₀, hQ, ZeroMemClass.coe_zero]

omit [Algebra R ℂ] in
/-- Let `W` be an affine chart of `X` over `Spec R`, `f` a function on it and `g` one on
`Γ(X, W)[1/f]`, with `Γ(X, W)[1/f][1/g]` standard smooth of relative dimension `d` over `R`. Then
`s` is smooth of relative dimension `d` on an open set through which the point of `X` given by a
map `α` from `Γ(X, W)` to a local ring factors, if `α` extends to `Γ(X, W)[1/f][1/g]`. -/
private lemma exists_smoothOfRelativeDimension_of_away {W : X.Opens} (hW : IsAffineOpen W)
    [Algebra R Γ(X, W)] (hρ : Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, W))) = hW.fromSpec ≫ s)
    {f : Γ(X, W)} {g : Localization.Away f}
    (h_smooth : Algebra.IsStandardSmoothOfRelativeDimension d R (Localization.Away g))
    {T : CommRingCat.{0}} [IsLocalRing T] (α : Γ(X, W) ⟶ T) (γ : Localization.Away g →+* T)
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
  have h_smooth_c : SmoothOfRelativeDimension d (c ≫ s) := by
    rw [hc, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension d)]
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap d).mpr h_smooth)
  refine ⟨c.opensRange, ?_, ?_⟩
  · have h_fac : Spec.map α ≫ hW.fromSpec = Spec.map (CommRingCat.ofHom γ) ≫ c := by
      simp only [c, ← Spec.map_comp_assoc]
      congr 2
      exact CommRingCat.hom_ext (RingHom.ext fun b ↦ (hγ b).symm)
    refine Scheme.preimage_eq_top_of_closedPoint_mem _ ?_
    rw [h_fac]
    exact ⟨Spec.map (CommRingCat.ofHom γ) (closedPoint T), rfl⟩
  · rw [← Scheme.Hom.isoOpensRange_inv_comp, Category.assoc]
    exact HasRingHomProperty.comp_of_isOpenImmersion _ _ _ h_smooth_c

omit [Algebra R ℂ] in
/-- A point of `X`, locally of finite type over `Spec R`, with values in a local ring lies in an
affine chart `W` on which `s` is given by a ring map `R → Γ(X, W)` of finite type. -/
private lemma exists_chart [LocallyOfFiniteType s] {T : CommRingCat.{0}} [IsLocalRing T]
    (y : Spec T ⟶ X) :
    ∃ (W : X.Opens) (hW : IsAffineOpen W) (ρ : CommRingCat.of R ⟶ Γ(X, W)), y ⁻¹ᵁ W = ⊤ ∧
      Spec.map ρ = hW.fromSpec ≫ s ∧ ρ.hom.FiniteType := by
  obtain ⟨W, hW, hW_mem, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := y (closedPoint T)) (U := ⊤) trivial
  refine ⟨W, hW, Spec.preimage (hW.fromSpec ≫ s),
    Scheme.preimage_eq_top_of_closedPoint_mem y hW_mem, Spec.map_preimage _, ?_⟩
  rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), Spec.map_preimage]
  infer_instance

/-- **Smoothness criterion.** Let `s : X ⟶ Spec R` be locally of finite type over a normal domain
`R ⊆ ℂ`, and let `φ` be a family of complex points with `d` parameters that is an analytic immersion
at `w₀`, whose point at `w₀` specialises to its points nearby. Let `arc : Spec V ⟶ X`, for a
valuation subring `V` of `ℂ`, extend `φ w₀`, and let `ϑ : V → k` be a local map to a field, giving
the point `t = Spec ϑ ≫ arc` at the closed point of the arc. Suppose that `finrank k M ≤ d` whenever
a first-order deformation `τ` of `t` over `k ⊕ M*`, constant over `Spec R`, is constant along
`l : M` only for `l = 0`. Then `s` is smooth of relative dimension `d` on an open set through which
the arc factors. -/
theorem exists_smoothOfRelativeDimension_of_isAnalyticImmersionAt [IsIntegrallyClosed R]
    (h_inj : Function.Injective (algebraMap R ℂ)) [LocallyOfFiniteType s]
    (h_imm : IsAnalyticImmersionAt φ w₀)
    (h_spec : ∀ᶠ w in 𝓝 w₀, (φ w₀).val (closedPoint ℂ) ⤳ (φ w).val (closedPoint ℂ))
    {V : ValuationSubring ℂ} {arc : Spec (.of V) ⟶ X}
    (h_arc : Spec.map (CommRingCat.ofHom V.subtype) ≫ arc = (φ w₀).val)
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
  -- An affine chart `W` around the closed point of the arc, on which `s` and the arc are given by
  -- ring maps `R → Γ(X, W)` and `α : Γ(X, W) → V`.
  have : IsDomain R := h_inj.isDomain _
  obtain ⟨W, hW, ρ, h_arcW, hρ, h_ft⟩ := exists_chart (s := s) arc
  let α : Γ(X, W) ⟶ CommRingCat.of V := arc.appLE W ⊤ h_arcW.ge ≫ (Scheme.ΓSpecIso _).hom
  have hα : Spec.map α ≫ hW.fromSpec = arc :=
    (Scheme.Hom.eq_specMap_comp_fromSpec arc hW h_arcW).symm
  let : Algebra R Γ(X, W) := ρ.hom.toAlgebra
  have : Algebra.FiniteType R Γ(X, W) := h_ft
  replace hρ : Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, W))) = hW.fromSpec ≫ s := hρ
  -- The tangent bound bounds the cotangent space at the closed point of the arc, so `d` functions
  -- `z` make some `Γ(X, W)[1/f]`, with `f` nonzero there, a quotient of a standard étale algebra
  -- over `R[X₁, …, X_d]`.
  let : Algebra Γ(X, W) k := (ϑ.comp α.hom).toAlgebra
  have t_eq : Spec.map (CommRingCat.ofHom (algebraMap Γ(X, W) k)) ≫ hW.fromSpec =
      Spec.map (CommRingCat.ofHom ϑ) ≫ arc := by
    rw [← hα, ← Spec.map_comp_assoc]
    -- `algebraMap Γ(X, W) k` is `ϑ ∘ α` by definition
    rfl
  obtain ⟨z, f, hf_ne, C, π, hπ⟩ := Algebra.exists_standardEtale_away_of_finrank_cotangent_le
    (Scheme.finrank_cotangent_le_of_forall (d := d) (k := k) s hW.fromSpec hρ.symm
      (by simpa only [reassoc_of% t_eq, t_eq] using h_tangent))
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
      h_spec h_arc hW h_arcW hρ hα hαf (by rw [← hβ, ← IsScalarTower.algebraMap_apply]; exact hQ)
  obtain ⟨g, hg, h_smooth⟩ :=
    Algebra.exists_isStandardSmoothOfRelativeDimension_away (R := R) h_injV C π hπ
  obtain ⟨U, hU, h_smoothU⟩ := exists_smoothOfRelativeDimension_of_away hW hρ h_smooth
    (T := .of V) α (IsLocalization.Away.lift g hg) fun b ↦ by
      rw [IsLocalization.Away.lift_eq]
      exact hβ b
  rw [hα] at hU
  exact ⟨U, hU, h_smoothU⟩

end TauCeti.SchemePointTopology
