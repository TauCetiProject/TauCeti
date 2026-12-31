/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.TangentSpace
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.AbelianScheme.Lattice
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.TangentMap
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Topology.Algebra.PointTopology.Scheme.AbelianScheme
import TauCeti.Topology.Algebra.PointTopology.Scheme.Functoriality

/-!
# The uniformising space of a complex abelian scheme is its tangent space

Let `A` be an abelian scheme over `Spec ℂ` and `e : V → A(ℂ)` a uniformisation of `A`
(`TauCeti.SchemePointTopology.IsUniformization`), for instance the chosen one by `ℂᵍ`. The
differential of `e` at `0` is an isomorphism of `V` with the tangent space `T₀A` of `A` at the zero
section, in the sense of algebraic geometry (`AbelianVariety.TangentSpace`). It takes `v` to the
functional `[s] ↦ D (z ↦ s (e z)) (0) v`, for `s` a regular function near zero that vanishes at
zero. It is injective because `e` is an immersion, and `V` and `T₀A` both have dimension `g`.

Through these isomorphisms all uniformisations of `A` become one homomorphism
`exp : T₀A → A(ℂ)`, the exponential map of `A`. Its kernel is the period lattice, now a subgroup of
`T₀A` that does not depend on a choice, and `T₀A / Λ ≃ A(ℂ)`. A homomorphism `f : A ⟶ B` satisfies
`exp (T₀f v) = f (exp v)`, for its algebraic tangent map `T₀f`; the `ℂ`-linear lift of `f` to the
uniformising spaces is `T₀f`, and `f` is determined by `T₀f`.

## Main definitions

The names are in the namespace `TauCeti.AlgebraicGeometry.AbelianScheme`.

* `toAbelianVarietyTangentSpaceEquiv`: the isomorphism `V ≃ T₀A` of a uniformisation.
* `tangentExp`: the exponential map `T₀A → A(ℂ)`.
* `tangentPeriodLattice`: its kernel, and `periodLatticeEquiv`: the isomorphism of the period
  lattice in `ℂᵍ` with it.
* `tangentSpaceQuotientEquiv`: the isomorphism of groups `T₀A / Λ ≃ A(ℂ)`.

## Main results

* `tangentSpaceEquivDual_toAbelianVarietyTangentSpaceEquiv_germ`: the isomorphism on regular
  functions.
* `tangentExp_toAbelianVarietyTangentSpaceEquiv`: every uniformisation is the exponential map.
* `toAbelianVarietyTangentSpaceEquiv_linearLift`, `tangentExp_tangentSpaceMap`: naturality.
* `hom_ext_tangentSpaceMap`: a homomorphism is determined by its tangent map.
* `span_tangentPeriodLattice_eq_top`: the period lattice spans the tangent space over `ℝ`.

## References

* Stanford VIGRE notes, *Complex theory of abelian varieties* (2004), Theorem 1.8 and § 1.2,
  pp. 2–4, <https://math.stanford.edu/~conrad/vigregroup/vigre04/abvaran.pdf>.
* D. Mumford, *Abelian Varieties*, §§1–2, for the uniformisation of a complex abelian variety by
  the exponential map of its tangent space at `0`.
-/

public section

open CategoryTheory AlgebraicGeometry Module MonObj

namespace TauCeti.AlgebraicGeometry.AbelianScheme

open TauCeti.SchemePointTopology

variable {A B : AbelianScheme (Spec (.of ℂ))}

section Uniformization

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {e : V →+ Additive (Points (R := ℂ) A.toOver.hom)}

/-- A uniformisation is a holomorphic immersion at `0`, as a family of points of the scheme
underlying the abelian variety of `A`. -/
-- `e` takes values in the points of `A.toOver.hom`, and the statement regards them as points of
-- `A.toAbelianVariety.toScheme ↘ Spec ℂ`. The two structure morphisms are equal by unfolding the
-- adapter `toAbelianVariety` and the `Over` instance of an abelian variety. They occur in the type
-- of `e`, so a rewrite does not apply, and the term is accepted by definitional unfolding.
private theorem isAnalyticImmersionAt_zero (h : IsUniformization e) :
    IsAnalyticImmersionAt (f := A.toAbelianVariety.toScheme ↘ Spec (.of ℂ))
      (fun v ↦ (e v).toMul) 0 :=
  h.isAnalyticImmersionAt_toMul 0

omit [NormedSpace ℂ V] in
/-- A uniformisation sends `0` to the zero point. -/
private theorem apply_zero_val_closedPoint (e : V →+ Additive (Points (R := ℂ) A.toOver.hom)) :
    (e 0).toMul.val (IsLocalRing.closedPoint ℂ) = A.toAbelianVariety.zeroPoint := by
  rw [map_zero, toMul_zero]
  exact A.one_val_closedPoint

/-- The differential at `0` of a uniformisation, with values in the algebraic tangent space. -/
private noncomputable def uniformizationTangentMap (h : IsUniformization e) :
    V →ₗ[ℂ] A.toAbelianVariety.TangentSpace :=
  A.toAbelianVariety.tangentSpaceEquivDual.symm.toLinearMap ∘ₗ
    (isAnalyticImmersionAt_zero h).isAnalyticFamilyAt.tangentMap (apply_zero_val_closedPoint e)

private theorem uniformizationTangentMap_injective (h : IsUniformization e) :
    Function.Injective (uniformizationTangentMap h) :=
  A.toAbelianVariety.tangentSpaceEquivDual.symm.injective.comp <|
    (IsAnalyticFamilyAt.tangentMap_injective_iff _ _).2 (isAnalyticImmersionAt_zero h)

private theorem finrank_eq_finrank_tangentSpace (h : IsUniformization e) :
    finrank ℂ V = finrank ℂ A.toAbelianVariety.TangentSpace :=
  (A.finrank_eq_of_isUniformization h).trans
    A.finrank_tangentSpace_toAbelianVariety.symm

/-- **The uniformising space is the tangent space.** The differential at `0` of a uniformisation
`e : V → A(ℂ)` of a complex abelian scheme is an isomorphism of `V` with the tangent space of `A`
at zero, in the sense of algebraic geometry. Its value at `v` takes the class of a regular
function `s` vanishing at zero to the derivative of `z ↦ s (e z)` at `0` in the direction `v`
(`tangentSpaceEquivDual_toAbelianVarietyTangentSpaceEquiv_germ`). -/
noncomputable def toAbelianVarietyTangentSpaceEquiv (h : IsUniformization e) :
    V ≃ₗ[ℂ] A.toAbelianVariety.TangentSpace :=
  have : FiniteDimensional ℂ V := .of_injective _ (uniformizationTangentMap_injective h)
  LinearEquiv.ofInjectiveOfFinrankEq (uniformizationTangentMap h)
    (uniformizationTangentMap_injective h) (finrank_eq_finrank_tangentSpace h)

/-- In terms of functionals on the cotangent space, `toAbelianVarietyTangentSpaceEquiv` is the
differential of the uniformisation as an analytic family of points. -/
private theorem tangentSpaceEquivDual_toAbelianVarietyTangentSpaceEquiv
    (h : IsUniformization e) (v : V) :
    A.toAbelianVariety.tangentSpaceEquivDual (toAbelianVarietyTangentSpaceEquiv h v) =
      (isAnalyticImmersionAt_zero h).isAnalyticFamilyAt.tangentMap
        (apply_zero_val_closedPoint e) v := by
  have : FiniteDimensional ℂ V := .of_injective _ (uniformizationTangentMap_injective h)
  have h' : toAbelianVarietyTangentSpaceEquiv h v = uniformizationTangentMap h v :=
    congr($(LinearEquiv.coe_ofInjectiveOfFinrankEq (uniformizationTangentMap h)
      (uniformizationTangentMap_injective h) (finrank_eq_finrank_tangentSpace h)) v)
  rw [h', uniformizationTangentMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply]

/-- **The tangent vector of `v` on regular functions.** If `s` is a regular function on a
neighbourhood of the zero point of `A` that vanishes there, the functional of the tangent vector
corresponding to `v` takes the class of the germ of `s` to the derivative of `z ↦ s (e z)` at `0`
in the direction `v`. -/
theorem tangentSpaceEquivDual_toAbelianVarietyTangentSpaceEquiv_germ
    (h : IsUniformization e) (v : V)
    {U : A.toAbelianVariety.toScheme.Opens} (hU : A.toAbelianVariety.zeroPoint ∈ U)
    (s : Γ(A.toAbelianVariety.toScheme, U))
    (hs : A.toAbelianVariety.toScheme.presheaf.germ U A.toAbelianVariety.zeroPoint hU s ∈
      IsLocalRing.maximalIdeal _) :
    A.toAbelianVariety.tangentSpaceEquivDual (toAbelianVarietyTangentSpaceEquiv h v)
        (Ideal.toCotangent _
          ⟨A.toAbelianVariety.toScheme.presheaf.germ U A.toAbelianVariety.zeroPoint hU s, hs⟩) =
      fderiv ℂ (fun z ↦ (e z).toMul.val.sectionValue s) 0 v := by
  rw [tangentSpaceEquivDual_toAbelianVarietyTangentSpaceEquiv]
  exact IsAnalyticFamilyAt.tangentMap_apply_toCotangent_germ _ _ v hU s hs

variable {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']

/-- **Naturality of the identification of the uniformising space with the tangent space.** For a
homomorphism `f : A ⟶ B` of complex abelian schemes, the `ℂ`-linear lift of `f` to uniformising
spaces corresponds to the tangent map of `f` at zero, in the sense of algebraic geometry. -/
theorem toAbelianVarietyTangentSpaceEquiv_linearLift
    {e' : V' →+ Additive (Points (R := ℂ) B.toOver.hom)}
    (h : IsUniformization e) (h' : IsUniformization e') (f : A ⟶ B) (v : V) :
    toAbelianVarietyTangentSpaceEquiv h' (h.linearLift h' (toOverHom f) v) =
      AbelianVariety.tangentSpaceMap (toAbelianVarietyHom f)
        (toAbelianVarietyTangentSpaceEquiv h v) := by
  have : FiniteDimensional ℂ V := (toAbelianVarietyTangentSpaceEquiv h).symm.finiteDimensional
  let F := (h.linearLift h' (toOverHom f)).toContinuousLinearMap
  let g := AbelianVariety.Hom.toSchemeHom (toAbelianVarietyHom f)
  have he := (isAnalyticImmersionAt_zero h).isAnalyticFamilyAt
  have he' := (isAnalyticImmersionAt_zero h').isAnalyticFamilyAt
  -- The families `e' ∘ F` and `g ∘ e` of points of `B` agree. As in `isAnalyticImmersionAt_zero`,
  -- points of `A.toOver.hom` are regarded as points of `A.toAbelianVariety.toScheme ↘ Spec ℂ`, and
  -- likewise for `B`, by unfolding the adapter `toAbelianVariety`.
  have hfam : (fun v ↦ (e' v).toMul) ∘ F =
      fun z ↦ SchemePointTopology.map g (comp_over g (Spec (.of ℂ))) (e z).toMul := by
    funext z
    refine (congrArg Additive.toMul (h.apply_linearLift h' (toOverHom f) z)).trans
      (Subtype.ext ((map_val _ _ _).trans (Eq.trans ?_ (map_val g _ _).symm)))
    exact congrArg ((e z).toMul.val ≫ ·) (toSchemeHom_toAbelianVarietyHom f).symm
  have hg := he.map g (comp_over g (Spec (.of ℂ)))
  have hx : (((fun v ↦ (e' v).toMul) ∘ F) 0).val (IsLocalRing.closedPoint ℂ) =
      B.toAbelianVariety.zeroPoint := by
    rw [Function.comp_apply, map_zero]
    exact apply_zero_val_closedPoint e'
  apply B.toAbelianVariety.tangentSpaceEquivDual.injective
  rw [AbelianVariety.tangentSpaceEquivDual_tangentSpaceMap,
    tangentSpaceEquivDual_toAbelianVarietyTangentSpaceEquiv,
    tangentSpaceEquivDual_toAbelianVarietyTangentSpaceEquiv,
    ← he.tangentMap_map (apply_zero_val_closedPoint e) g (AbelianVariety.toSchemeHom_zeroPoint _)
      ((congrArg (fun x ↦ x.val (IsLocalRing.closedPoint ℂ)) (congrFun hfam 0)).symm.trans hx) v]
  refine (he'.tangentMap_comp (map_zero F) F.hasFDerivAt (hfam ▸ hg)
    (apply_zero_val_closedPoint e') hx v).symm.trans ?_
  exact DFunLike.congr_fun (IsAnalyticFamilyAt.tangentMap_congr _ hg (.of_eq hfam) hx _) v

/-- **All uniformisations have the same tangent vectors.** If `e'` is `e ∘ F` for a linear map `F`,
the identifications of the uniformising spaces with the tangent space differ by `F`. -/
theorem toAbelianVarietyTangentSpaceEquiv_apply_of_eq
    {e' : V' →+ Additive (Points (R := ℂ) A.toOver.hom)}
    (h : IsUniformization e) (h' : IsUniformization e') {F : V' →ₗ[ℂ] V}
    (hF : ∀ v, e' v = e (F v)) (v : V') :
    toAbelianVarietyTangentSpaceEquiv h (F v) = toAbelianVarietyTangentSpaceEquiv h' v := by
  have hl : F = h'.linearLift h (toOverHom (𝟙 A)) :=
    h'.eq_linearLift h _ fun v ↦ by
      rw [← hF]
      simp only [toOverHom_id, Over.id_left, SchemePointTopology.map_id, ofMul_toMul]
  rw [hl, toAbelianVarietyTangentSpaceEquiv_linearLift, toAbelianVarietyHom_id,
    AbelianVariety.tangentSpaceMap_id, LinearMap.id_apply]

end Uniformization

/-! ### The exponential map -/

variable (A) in
/-- **The exponential map of a complex abelian scheme** `A`: the homomorphism from the algebraic
tangent space at zero to `A(ℂ)` that corresponds to every uniformisation of `A`
(`tangentExp_toAbelianVarietyTangentSpaceEquiv`). -/
noncomputable def tangentExp :
    A.toAbelianVariety.TangentSpace →+ Additive (Points (R := ℂ) A.toOver.hom) :=
  A.uniformization.comp <| LinearMap.toAddMonoidHom
    (toAbelianVarietyTangentSpaceEquiv A.isUniformization_uniformization).symm.toLinearMap

/-- The exponential map is the chosen uniformisation, read on the tangent space. -/
private theorem tangentExp_apply (v : A.toAbelianVariety.TangentSpace) :
    A.tangentExp v = A.uniformization
      ((toAbelianVarietyTangentSpaceEquiv A.isUniformization_uniformization).symm v) :=
  rfl

/-- **Every uniformisation is the exponential map**: if `e : V → A(ℂ)` is a uniformisation, `e v`
is the exponential of the tangent vector corresponding to `v`. -/
@[simp]
theorem tangentExp_toAbelianVarietyTangentSpaceEquiv {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {e : V →+ Additive (Points (R := ℂ) A.toOver.hom)}
    (h : IsUniformization e) (v : V) :
    A.tangentExp (toAbelianVarietyTangentSpaceEquiv h v) = e v := by
  obtain ⟨F, hF⟩ := A.isUniformization_uniformization.exists_linearEquiv h
  rw [← toAbelianVarietyTangentSpaceEquiv_apply_of_eq A.isUniformization_uniformization h
      (F := F.toLinearMap) hF,
    tangentExp_apply, LinearEquiv.symm_apply_apply, hF, LinearEquiv.coe_toLinearMap]

/-- The exponential map is surjective. -/
theorem tangentExp_surjective : Function.Surjective A.tangentExp := fun x ↦
  let ⟨v, hv⟩ := A.isUniformization_uniformization.surjective x
  ⟨toAbelianVarietyTangentSpaceEquiv A.isUniformization_uniformization v, by
    rw [tangentExp_toAbelianVarietyTangentSpaceEquiv, hv]⟩

/-- **The exponential map is natural**: for a homomorphism `f : A ⟶ B` of complex abelian schemes
with tangent map `T₀f`, one has `exp (T₀f v) = f (exp v)`. -/
@[simp]
theorem tangentExp_tangentSpaceMap (f : A ⟶ B) (v : A.toAbelianVariety.TangentSpace) :
    B.tangentExp (AbelianVariety.tangentSpaceMap (toAbelianVarietyHom f) v) =
      .ofMul (map (toOverHom f).left (Over.w (toOverHom f)) (A.tangentExp v).toMul) := by
  obtain ⟨v, rfl⟩ :=
    (toAbelianVarietyTangentSpaceEquiv A.isUniformization_uniformization).surjective v
  rw [← toAbelianVarietyTangentSpaceEquiv_linearLift _ B.isUniformization_uniformization,
    tangentExp_toAbelianVarietyTangentSpaceEquiv, tangentExp_toAbelianVarietyTangentSpaceEquiv,
    IsUniformization.apply_linearLift]

/-- **Linear maps into the tangent space are determined by their exponentials.** -/
theorem linearMap_ext_tangentExp {W : Type*} [AddCommMonoid W] [Module ℂ W]
    {F G : W →ₗ[ℂ] A.toAbelianVariety.TangentSpace}
    (hFG : ∀ w, A.tangentExp (F w) = A.tangentExp (G w)) : F = G := by
  let E := toAbelianVarietyTangentSpaceEquiv A.isUniformization_uniformization
  have h := A.isUniformization_uniformization.linearMap_ext (F := E.symm.toLinearMap ∘ₗ F)
    (G := E.symm.toLinearMap ∘ₗ G) fun w ↦ by
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, E, tangentExp_apply]
        using hFG w
  exact LinearMap.ext fun w ↦ E.symm.injective (LinearMap.congr_fun h w)

/-! ### The period lattice in the tangent space -/

variable (A) in
/-- **The period lattice of a complex abelian scheme in its tangent space**: the kernel of the
exponential map. -/
noncomputable abbrev tangentPeriodLattice : Submodule ℤ A.toAbelianVariety.TangentSpace :=
  A.tangentExp.ker.toIntSubmodule

/-- The periods in the tangent space are the vectors with trivial exponential. -/
theorem mem_tangentPeriodLattice_iff {v : A.toAbelianVariety.TangentSpace} :
    v ∈ A.tangentPeriodLattice ↔ A.tangentExp v = 0 :=
  AddMonoidHom.mem_ker

/-- For a uniformisation `e : V → A(ℂ)`, the vector `v` lies in the kernel of `e` exactly when the
tangent vector corresponding to `v` is a period. Not a simp lemma: `simp` proves it from
`tangentExp_toAbelianVarietyTangentSpaceEquiv`. -/
theorem toAbelianVarietyTangentSpaceEquiv_mem_tangentPeriodLattice_iff {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {e : V →+ Additive (Points (R := ℂ) A.toOver.hom)} (h : IsUniformization e) {v : V} :
    toAbelianVarietyTangentSpaceEquiv h v ∈ A.tangentPeriodLattice ↔ v ∈ e.ker := by
  rw [mem_tangentPeriodLattice_iff, tangentExp_toAbelianVarietyTangentSpaceEquiv,
    AddMonoidHom.mem_ker]

variable (A) in
/-- **The period lattice of the chosen uniformisation is the period lattice in the tangent space**,
under the identification of `ℂᵍ` with `T₀A`. -/
noncomputable def periodLatticeEquiv : A.periodLattice ≃ₗ[ℤ] A.tangentPeriodLattice :=
  LinearEquiv.ofSubmodules
    ((toAbelianVarietyTangentSpaceEquiv A.isUniformization_uniformization).restrictScalars ℤ)
    _ _ <| by
      ext v
      obtain ⟨v, rfl⟩ :=
        (toAbelianVarietyTangentSpaceEquiv A.isUniformization_uniformization).surjective v
      simpa [toAbelianVarietyTangentSpaceEquiv_mem_tangentPeriodLattice_iff] using
        A.mem_periodLattice_iff

/-- The period lattice in the tangent space is a free abelian group. -/
instance free_tangentPeriodLattice : Module.Free ℤ A.tangentPeriodLattice :=
  .of_equiv A.periodLatticeEquiv

/-- The period lattice in the tangent space is finitely generated. -/
instance finite_tangentPeriodLattice : Module.Finite ℤ A.tangentPeriodLattice :=
  .equiv A.periodLatticeEquiv

variable (A) in
/-- **The period lattice in the tangent space has rank `2g`**, for `g` the relative dimension. -/
@[simp]
theorem finrank_tangentPeriodLattice :
    finrank ℤ A.tangentPeriodLattice = 2 * A.relativeDimension (IsLocalRing.closedPoint ℂ) :=
  A.periodLatticeEquiv.finrank_eq.symm.trans A.finrank_periodLattice

/-- If `A` has a uniformisation, its periods span the tangent space over `ℝ`. -/
private theorem span_tangentPeriodLattice_eq_top_of_isUniformization {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] {e : V →+ Additive (Points (R := ℂ) A.toOver.hom)}
    (h : IsUniformization e) :
    Submodule.span ℝ (A.tangentPeriodLattice : Set A.toAbelianVariety.TangentSpace) = ⊤ := by
  let E := toAbelianVarietyTangentSpaceEquiv h
  have hE : (A.tangentPeriodLattice : Set A.toAbelianVariety.TangentSpace) =
      E.toLinearMap.restrictScalars ℝ '' (e.ker : Set V) := by
    refine Set.ext fun v ↦ ⟨fun hv ↦ ?_, ?_⟩
    · obtain ⟨w, rfl⟩ := E.surjective v
      exact ⟨w, (toAbelianVarietyTangentSpaceEquiv_mem_tangentPeriodLattice_iff h).1 hv, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact (toAbelianVarietyTangentSpaceEquiv_mem_tangentPeriodLattice_iff h).2 hw
  rw [hE, ← Submodule.map_span, h.span_ker_eq_top, Submodule.map_top, LinearMap.range_eq_top]
  exact E.surjective

variable (A) in
/-- **The period lattice spans the tangent space over `ℝ`.** With `finrank_tangentPeriodLattice`
this says that it is a full lattice. -/
theorem span_tangentPeriodLattice_eq_top :
    Submodule.span ℝ (A.tangentPeriodLattice : Set A.toAbelianVariety.TangentSpace) = ⊤ :=
  span_tangentPeriodLattice_eq_top_of_isUniformization A.isUniformization_uniformization

/-- The period lattice in the tangent space is zero exactly in relative dimension zero. -/
theorem tangentPeriodLattice_eq_bot_iff :
    A.tangentPeriodLattice = ⊥ ↔ A.relativeDimension (IsLocalRing.closedPoint ℂ) = 0 := by
  rw [← A.periodLattice_eq_bot_iff, ← Submodule.subsingleton_iff_eq_bot,
    ← Submodule.subsingleton_iff_eq_bot, A.periodLatticeEquiv.toEquiv.subsingleton_congr]

/-- The isomorphism of period lattices is the identification of `ℂᵍ` with `T₀A`. -/
@[simp]
theorem coe_periodLatticeEquiv_apply (l : A.periodLattice) :
    (A.periodLatticeEquiv l : A.toAbelianVariety.TangentSpace) =
      toAbelianVarietyTangentSpaceEquiv A.isUniformization_uniformization
        (l : Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ) :=
  (rfl)

/-- The inverse of the isomorphism of period lattices is the identification of `T₀A` with `ℂᵍ`. -/
@[simp]
theorem coe_periodLatticeEquiv_symm_apply (l : A.tangentPeriodLattice) :
    (A.periodLatticeEquiv.symm l : Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ) =
      (toAbelianVarietyTangentSpaceEquiv A.isUniformization_uniformization).symm
        (l : A.toAbelianVariety.TangentSpace) := by
  rw [LinearEquiv.eq_symm_apply, ← coe_periodLatticeEquiv_apply, LinearEquiv.apply_symm_apply]

/-- The tangent map of a homomorphism takes periods to periods. -/
theorem tangentSpaceMap_mem_tangentPeriodLattice (f : A ⟶ B)
    {v : A.toAbelianVariety.TangentSpace} (hv : v ∈ A.tangentPeriodLattice) :
    AbelianVariety.tangentSpaceMap (toAbelianVarietyHom f) v ∈ B.tangentPeriodLattice := by
  rw [mem_tangentPeriodLattice_iff] at hv ⊢
  rw [tangentExp_tangentSpaceMap, hv, toMul_zero, ← mapMonoidHom_apply, map_one, ofMul_one]

/-- **On periods, the tangent map is the map of period lattices.** -/
theorem coe_periodLatticeEquiv_periodLatticeMap (f : A ⟶ B) (l : A.periodLattice) :
    (B.periodLatticeEquiv (periodLatticeMap f l) : B.toAbelianVariety.TangentSpace) =
      AbelianVariety.tangentSpaceMap (toAbelianVarietyHom f) (A.periodLatticeEquiv l) := by
  rw [coe_periodLatticeEquiv_apply, coe_periodLatticeEquiv_apply, coe_periodLatticeMap_apply,
    toAbelianVarietyTangentSpaceEquiv_linearLift]

/-- **A homomorphism of complex abelian schemes is determined by its tangent map at zero.** -/
theorem hom_ext_tangentSpaceMap {f g : A ⟶ B}
    (h : AbelianVariety.tangentSpaceMap (toAbelianVarietyHom f) =
      AbelianVariety.tangentSpaceMap (toAbelianVarietyHom g)) : f = g :=
  periodLatticeMap_injective <| LinearMap.ext fun l ↦ B.periodLatticeEquiv.injective <|
    Subtype.ext <| by
      rw [coe_periodLatticeEquiv_periodLatticeMap, coe_periodLatticeEquiv_periodLatticeMap, h]

variable (A) in
/-- **`A(ℂ)` is `T₀A / Λ`**: the exponential map induces an isomorphism of groups from the quotient
of the tangent space at zero by the period lattice. -/
noncomputable def tangentSpaceQuotientEquiv :
    A.toAbelianVariety.TangentSpace ⧸ A.tangentExp.ker ≃+
      Additive (Points (R := ℂ) A.toOver.hom) :=
  QuotientAddGroup.quotientKerEquivOfSurjective A.tangentExp A.tangentExp_surjective

/-- The isomorphism `T₀A / Λ ≃ A(ℂ)` is induced by the exponential map. -/
@[simp]
theorem tangentSpaceQuotientEquiv_mk (v : A.toAbelianVariety.TangentSpace) :
    A.tangentSpaceQuotientEquiv (QuotientAddGroup.mk v) = A.tangentExp v :=
  (rfl)

end TauCeti.AlgebraicGeometry.AbelianScheme
