/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.CondensedFamily
public import TauCeti.GroupTheory.CrossedCocycle.Splitting
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.GroupTheory.CrossedCocycle.Continuous
import TauCeti.GroupTheory.CrossedCocycle.FiniteWildRamification

/-!
# L-parameters with relatively discrete coefficients

Let `R` be a topological ring, for instance `ℤ_ℓ`, and let a discrete group `Q` act on an affine
group `G` over `R` with coordinate ring `H`, by `ρ : Q →* Aut H`; the main example is the action of
a finite Galois group on the dual group of a reductive group. Let `η : Γ → Q` be a continuous
homomorphism from a topological group, such as the Weil group of a local field. For an `R`-algebra
`A`, without a topology, an *L-parameter* of `Γ` with values in `G(A)` is a crossed cocycle
`c : Γ → G(A)` that is a condensed family of points (`TauCeti.IsCondensedFamily`): each coordinate
of `c` is FG-continuous on the compact subsets of `Γ`.

This is the condition of Fargues and Scholze. They define an L-parameter as a condensed crossed
cocycle with values in the condensed group of points of `G` in the relatively discrete condensed
algebra of `A`. The file `TauCeti/RepresentationTheory/Langlands/LParameter/Condensed.lean` proves
that the two definitions agree.

## Main definitions

* `TauCeti.LParameter ρ η A`: the L-parameters with values in `G(A)`, with the gauge action of
  `G(A)`.
* `TauCeti.LParameter.map`: change of coefficients.
* `TauCeti.LParameter.comap`: restriction along a continuous homomorphism.
* `TauCeti.LParameter.semidirectHomEquiv`: the L-parameters are the lifts of `η` to homomorphisms
  `Γ → G(A) ⋊ Q` whose first coordinate is a condensed family.
* `TauCeti.LParameter.splittingEquiv`: they are also the splittings of `G(A) ⋊ Γ → Γ` with this
  property.

## Main results

* `TauCeti.CrossedCocycle.isCondensedFamily_iff_of_isOpenEmbedding`: a crossed cocycle is a
  condensed family, as an L-parameter has to be, if and only if its restriction to an open subgroup
  is a condensed family.
  `TauCeti.CrossedCocycle.fgContinuousOnCompacts_apply_of_openSubgroup` is the main step, for an
  affine group over another ring than the continuity.
* `TauCeti.LParameter.semidirectHomEquiv_map` and `TauCeti.LParameter.splittingEquiv_map`: the
  descriptions of L-parameters as lifts and as splittings are natural in `A`.
* `TauCeti.LParameter.semidirectHomEquiv_smul` and `TauCeti.LParameter.splittingEquiv_smul`: under
  these descriptions, gauge is conjugation by `G(A)`.
* `TauCeti.LParameter.semidirectHomEquiv_comap`: restriction of an L-parameter is composition of its
  lift.
* `TauCeti.LParameter.isLocallyConstant`: if `H` is of finite type and each element of `A` has an
  open annihilator in `R`, every L-parameter of a locally compact group is locally constant.
* `TauCeti.LParameter.isLocallyConstant_of_hasUnitProOrder`: if `R` is a noetherian ring
  with the `I`-adic topology for an ideal `I` in the Jacobson radical, `H` is of finite type and the
  action of `Γ` has open kernel, every L-parameter of a group with a compact open subgroup of
  invertible pro-order is locally constant.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.1.1.
-/

public section

open CategoryTheory Topology WithConv SemidirectProduct
open TauCeti.CommHopfAlgCat (pointsAction mapValue_pointsAction)

namespace TauCeti

variable {R : Type*} [CommRing R] [TopologicalSpace R]
  {H : _root_.CommHopfAlgCat R} {Γ Δ Q : Type*} [Group Γ] [TopologicalSpace Γ]
  [Group Δ] [TopologicalSpace Δ] [Group Q] [TopologicalSpace Q]
  {A B C : Type*} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]

variable (ρ : Q →* Aut H) (η : Γ →ₜ* Q)

/-- An **L-parameter** of `Γ` with values in `G(A)`, for the affine group `G` of `H` with the action
`ρ` of a discrete group `Q`, and for a continuous homomorphism `η : Γ → Q`: a crossed cocycle
`Γ → G(A)` all of whose coordinates are FG-continuous on compact subsets. -/
structure LParameter (A : Type*) [CommRing A] [Algebra R A] where
  /-- The underlying crossed cocycle. -/
  toCrossedCocycle : CrossedCocycle ((pointsAction ρ A).comp (η : Γ →* Q))
  /-- The underlying crossed cocycle is a condensed family of points. -/
  isCondensedFamily' : IsCondensedFamily toCrossedCocycle

namespace LParameter

variable {ρ η}

noncomputable instance : FunLike (LParameter ρ η A) Γ (WithConv (H →ₐ[R] A)) where
  coe φ := φ.toCrossedCocycle
  coe_injective φ ψ h := by
    cases φ
    cases ψ
    congr
    exact DFunLike.coe_injective h

/-- An L-parameter is determined by its values. -/
@[ext]
theorem ext {φ ψ : LParameter ρ η A} (h : ∀ γ, φ γ = ψ γ) : φ = ψ := DFunLike.ext _ _ h

theorem toCrossedCocycle_injective :
    Function.Injective (toCrossedCocycle (ρ := ρ) (η := η) (A := A)) :=
  fun _ _ h ↦ ext fun γ ↦ congr($h γ)

@[simp]
theorem toCrossedCocycle_apply (φ : LParameter ρ η A) (γ : Γ) : φ.toCrossedCocycle γ = φ γ := (rfl)

@[simp]
theorem mk_apply (c : CrossedCocycle ((pointsAction ρ A).comp (η : Γ →* Q)))
    (hc : IsCondensedFamily c) (γ : Γ) : (⟨c, hc⟩ : LParameter ρ η A) γ = c γ := (rfl)

/-- An L-parameter is a condensed family of points. -/
theorem isCondensedFamily (φ : LParameter ρ η A) : IsCondensedFamily φ := φ.isCondensedFamily'

/-- The crossed cocycle identity of an L-parameter. -/
theorem apply_mul (φ : LParameter ρ η A) (γ δ : Γ) :
    φ (γ * δ) = φ γ * pointsAction ρ A (η γ) (φ δ) := by
  simpa using φ.toCrossedCocycle.apply_mul γ δ

@[simp]
theorem apply_one (φ : LParameter ρ η A) : φ 1 = 1 := φ.toCrossedCocycle.apply_one

/-- The unit crossed cocycle is an L-parameter. -/
noncomputable instance : One (LParameter ρ η A) :=
  ⟨⟨1, by simpa using .const 1⟩⟩

@[simp]
theorem toCrossedCocycle_one : (1 : LParameter ρ η A).toCrossedCocycle = 1 := (rfl)

@[simp]
theorem one_apply (γ : Γ) : (1 : LParameter ρ η A) γ = 1 := (rfl)

/-! ### Change of coefficients -/

/-- Change of coefficients of an L-parameter along an algebra homomorphism. -/
noncomputable def map (f : A →ₐ[R] B) (φ : LParameter ρ η A) : LParameter ρ η B :=
  ⟨φ.toCrossedCocycle.map (AlgHom.mapValue f) fun γ x ↦ mapValue_pointsAction ρ f (η γ) x,
    isCondensedFamily_iff.2 fun h ↦ by
      simpa using isCondensedFamily_iff.1 (φ.isCondensedFamily.mapValue f) h⟩

/-- The underlying crossed cocycle of `φ.map f` is the change of coefficients of the underlying
crossed cocycle of `φ`. -/
@[simp]
theorem toCrossedCocycle_map (f : A →ₐ[R] B) (φ : LParameter ρ η A) :
    (φ.map f).toCrossedCocycle = φ.toCrossedCocycle.map (AlgHom.mapValue f)
      fun γ x ↦ mapValue_pointsAction ρ f (η γ) x := (rfl)

@[simp]
theorem map_apply (f : A →ₐ[R] B) (φ : LParameter ρ η A) (γ : Γ) :
    φ.map f γ = AlgHom.mapValue f (φ γ) := by
  rw [← toCrossedCocycle_apply, toCrossedCocycle_map, CrossedCocycle.map_apply,
    toCrossedCocycle_apply]

@[simp]
theorem map_id (φ : LParameter ρ η A) : φ.map (.id R A) = φ := ext fun γ ↦ by simp

@[simp]
theorem map_map (f : A →ₐ[R] B) (g : B →ₐ[R] C) (φ : LParameter ρ η A) :
    (φ.map f).map g = φ.map (g.comp f) := ext fun γ ↦ by simp [AlgHom.comp_assoc]

@[simp]
theorem map_one (f : A →ₐ[R] B) : (1 : LParameter ρ η A).map f = 1 :=
  ext fun γ ↦ by rw [map_apply, one_apply, one_apply, _root_.map_one]

/-! ### Restriction -/

/-- Restriction of an L-parameter along a continuous homomorphism. -/
-- The action of `Δ` in the type of `CrossedCocycle.comap` is `((pointsAction ρ A).comp η).comp f`.
-- It is `(pointsAction ρ A).comp (η.comp f)` by definition, but not syntactically. So this
-- definition and `comap_apply` use `CrossedCocycle.comap_apply` as a term.
noncomputable def comap (φ : LParameter ρ η A) (f : Δ →ₜ* Γ) : LParameter ρ (η.comp f) A :=
  have h : IsCondensedFamily (φ.toCrossedCocycle.comap (f : Δ →* Γ)) :=
    funext (φ.toCrossedCocycle.comap_apply (f : Δ →* Γ)) ▸ φ.isCondensedFamily.comp f.continuous
  ⟨φ.toCrossedCocycle.comap (f : Δ →* Γ), h⟩

/-- The underlying crossed cocycle of `φ.comap f` is the restriction of the underlying crossed
cocycle of `φ`. -/
-- Not a simp lemma: the actions in the types of the two sides agree by definition, but not
-- syntactically, so `simp` could not apply `CrossedCocycle.comap_apply` to the right-hand side.
theorem toCrossedCocycle_comap (φ : LParameter ρ η A) (f : Δ →ₜ* Γ) :
    (φ.comap f).toCrossedCocycle = φ.toCrossedCocycle.comap (f : Δ →* Γ) := (rfl)

@[simp]
theorem comap_apply (φ : LParameter ρ η A) (f : Δ →ₜ* Γ) (δ : Δ) : φ.comap f δ = φ (f δ) :=
  φ.toCrossedCocycle.comap_apply (f : Δ →* Γ) δ

@[simp]
-- The left-hand side is an L-parameter for `η.comp (.id Γ)`, which is `η` only by definition. So
-- `comap_apply` is used as a term: its type matches the goal up to this reduction.
theorem comap_id (φ : LParameter ρ η A) : φ.comap (.id Γ) = φ :=
  ext fun γ ↦ φ.comap_apply (.id Γ) γ

@[simp]
theorem comap_comap {Θ : Type*} [Group Θ] [TopologicalSpace Θ] (φ : LParameter ρ η A)
    (f : Δ →ₜ* Γ) (g : Θ →ₜ* Δ) : (φ.comap f).comap g = φ.comap (f.comp g) :=
  ext fun _ ↦ by
    rw [comap_apply, comap_apply]
    -- The left-hand side is an L-parameter for `(η.comp f).comp g` and the right-hand side one for
    -- `η.comp (f.comp g)`. These agree by definition, but not syntactically, so `rw` does not find
    -- the third instance of `comap_apply`.
    exact (φ.comap_apply (f.comp g) _).symm

@[simp]
theorem one_comap (f : Δ →ₜ* Γ) : (1 : LParameter ρ η A).comap f = 1 := ext fun _ ↦ by simp

/-- Restriction commutes with change of coefficients. -/
@[simp]
theorem comap_map (f : Δ →ₜ* Γ) (g : A →ₐ[R] B) (φ : LParameter ρ η A) :
    (φ.map g).comap f = (φ.comap f).map g := ext fun _ ↦ by simp

/-! ### Lifts to the semidirect product -/

/-- **L-parameters as lifts.** The L-parameters are the homomorphisms `Γ → G(A) ⋊ Q` that lift `η`
and whose first coordinate is a condensed family of points. An L-parameter `φ` corresponds to
`γ ↦ (φ γ, η γ)`. -/
noncomputable def semidirectHomEquiv : LParameter ρ η A ≃
    {s : Γ →* WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Q //
      rightHom.comp s = (η : Γ →* Q) ∧ IsCondensedFamily fun γ ↦ (s γ).left} where
  toFun φ := ⟨φ.toCrossedCocycle.toSemidirectHom, by simp, by simpa using φ.isCondensedFamily⟩
  invFun s := ⟨.ofSemidirectHom s.val s.property.1, isCondensedFamily_iff.2 fun h ↦ by
    simpa using isCondensedFamily_iff.1 s.property.2 h⟩
  left_inv φ := ext fun γ ↦ by simp
  right_inv s := Subtype.ext <| by
    simpa using congrArg Subtype.val
      (CrossedCocycle.semidirectHomEquiv.apply_symm_apply ⟨s.val, s.property.1⟩)

@[simp]
theorem coe_semidirectHomEquiv_apply (φ : LParameter ρ η A) :
    (semidirectHomEquiv φ).val = φ.toCrossedCocycle.toSemidirectHom := (rfl)

/-- The inverse of `TauCeti.LParameter.semidirectHomEquiv` is the first coordinate. -/
@[simp]
theorem semidirectHomEquiv_symm_apply
    (s : {s : Γ →* WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Q //
      rightHom.comp s = (η : Γ →* Q) ∧ IsCondensedFamily fun γ ↦ (s γ).left}) (γ : Γ) :
    semidirectHomEquiv.symm s γ = (s.val γ).left := by
  simp [semidirectHomEquiv]

/-- The description of L-parameters as lifts is natural in the algebra of values. -/
theorem semidirectHomEquiv_map (f : A →ₐ[R] B) (φ : LParameter ρ η A) :
    (semidirectHomEquiv (φ.map f)).val =
      (SemidirectProduct.map (AlgHom.mapValue f) (.id Q) fun q ↦
        MonoidHom.ext (mapValue_pointsAction ρ f q)).comp (semidirectHomEquiv φ).val := by
  ext γ : 2 <;> simp

/-- The lift of `η.comp f` given by the restriction of an L-parameter along `f` is the composite of
the lift of `η` with `f`. -/
theorem semidirectHomEquiv_comap (f : Δ →ₜ* Γ) (φ : LParameter ρ η A) :
    (semidirectHomEquiv (φ.comap f)).val = (semidirectHomEquiv φ).val.comp (f : Δ →* Γ) := by
  rw [coe_semidirectHomEquiv_apply, coe_semidirectHomEquiv_apply, toCrossedCocycle_comap]
  -- The homomorphism underlying `η.comp f` is the composite of those underlying `η` and `f` by
  -- definition, but not syntactically, so the lemma is used as a term.
  exact CrossedCocycle.toSemidirectHom_comap _ _

/-- **L-parameters as sections.** The L-parameters are the splittings of `G(A) ⋊ Γ → Γ` whose first
coordinate is a condensed family of points. An L-parameter `φ` corresponds to `γ ↦ (φ γ, γ)`. -/
noncomputable def splittingEquiv : LParameter ρ η A ≃
    {s : (toGroupExtension ((pointsAction ρ A).comp (η : Γ →* Q))).Splitting //
      IsCondensedFamily fun γ ↦ (s γ).left} where
  toFun φ := ⟨φ.toCrossedCocycle.toSplitting, by simpa using φ.isCondensedFamily⟩
  invFun s := ⟨s.val.toCrossedCocycle, isCondensedFamily_iff.2 fun h ↦ by
    simpa using isCondensedFamily_iff.1 s.property h⟩
  left_inv φ := ext fun γ ↦ by simp
  right_inv s := by simp

@[simp]
theorem coe_splittingEquiv_apply (φ : LParameter ρ η A) :
    (splittingEquiv φ).val = φ.toCrossedCocycle.toSplitting := (rfl)

/-- The inverse of `TauCeti.LParameter.splittingEquiv` is the first coordinate. -/
@[simp]
theorem splittingEquiv_symm_apply
    (s : {s : (toGroupExtension ((pointsAction ρ A).comp (η : Γ →* Q))).Splitting //
      IsCondensedFamily fun γ ↦ (s γ).left}) (γ : Γ) :
    splittingEquiv.symm s γ = (s.val γ).left := by
  simp [splittingEquiv]

/-- The description of L-parameters as sections of `G(A) ⋊ Γ → Γ` is natural in the algebra of
values. -/
theorem splittingEquiv_map (f : A →ₐ[R] B) (φ : LParameter ρ η A) (γ : Γ) :
    (splittingEquiv (φ.map f)).val γ =
      SemidirectProduct.map (AlgHom.mapValue f) (.id Γ)
        (fun γ ↦ MonoidHom.ext (mapValue_pointsAction ρ f (η γ))) ((splittingEquiv φ).val γ) := by
  rw [coe_splittingEquiv_apply, coe_splittingEquiv_apply, toCrossedCocycle_map,
    CrossedCocycle.toSplitting_map]

/-! ### Gauge -/

variable [IsTopologicalRing R] [DiscreteTopology Q]

/-- Gauge by a point of the group preserves L-parameters. -/
noncomputable instance : SMul (WithConv (H →ₐ[R] A)) (LParameter ρ η A) where
  smul g φ := ⟨g • φ.toCrossedCocycle, isCondensedFamily_iff.2 fun h ↦ by
    simpa using isCondensedFamily_iff.1 (((IsCondensedFamily.const g).mul φ.isCondensedFamily).mul
      ((IsCondensedFamily.const g).pointsAction ρ
        ((IsLocallyConstant.iff_continuous _).2 η.continuous)).inv) h⟩

@[simp]
theorem toCrossedCocycle_smul (g : WithConv (H →ₐ[R] A)) (φ : LParameter ρ η A) :
    (g • φ).toCrossedCocycle = g • φ.toCrossedCocycle := (rfl)

/-- Gauge by a point `g` sends an L-parameter `φ` to `γ ↦ g * φ γ * (η γ • g)⁻¹`. -/
@[simp]
theorem smul_apply (g : WithConv (H →ₐ[R] A)) (φ : LParameter ρ η A) (γ : Γ) :
    (g • φ) γ = g * φ γ * (pointsAction ρ A (η γ) g)⁻¹ := by
  rw [← toCrossedCocycle_apply, toCrossedCocycle_smul, CrossedCocycle.smul_apply,
    toCrossedCocycle_apply, MonoidHom.comp_apply, MonoidHom.coe_ofClass]

/-- Gauge by a point `g` conjugates the lift of `η` of an L-parameter by `g`. -/
theorem semidirectHomEquiv_smul (g : WithConv (H →ₐ[R] A)) (φ : LParameter ρ η A) (γ : Γ) :
    (semidirectHomEquiv (g • φ)).val γ = inl g * (semidirectHomEquiv φ).val γ * (inl g)⁻¹ := by
  rw [coe_semidirectHomEquiv_apply, coe_semidirectHomEquiv_apply, toCrossedCocycle_smul,
    CrossedCocycle.toSemidirectHom_smul]

/-- Gauge by a point `g` conjugates the splitting of an L-parameter by `g`. -/
theorem splittingEquiv_smul (g : WithConv (H →ₐ[R] A)) (φ : LParameter ρ η A) (γ : Γ) :
    (splittingEquiv (g • φ)).val γ = inl g * (splittingEquiv φ).val γ * (inl g)⁻¹ := by
  rw [coe_splittingEquiv_apply, coe_splittingEquiv_apply, toCrossedCocycle_smul,
    CrossedCocycle.toSplitting_smul]

/-- The gauge action of `G(A)` on the L-parameters with values in `G(A)`. -/
noncomputable instance instMulAction : MulAction (WithConv (H →ₐ[R] A)) (LParameter ρ η A) :=
  toCrossedCocycle_injective.mulAction _ toCrossedCocycle_smul

/-- Gauge by a point of the base change of an affine group `Spec H` over `k` to `R`. This is the
gauge action above for the Hopf algebra `baseChange H`. Instance search does not find it, because it
is stated for the underlying type of a bundled Hopf algebra, and that of `baseChange H` reduces to a
tensor product. -/
noncomputable instance instMulActionBaseChange {k : Type*} [CommRing k] [Algebra k R]
    {H : _root_.CommHopfAlgCat k} {ρ : Q →* Aut H} :
    MulAction (WithConv (CommHopfAlgCat.baseChange (K := R) H →ₐ[R] A))
      (LParameter (CommHopfAlgCat.baseChangeAction R ρ) η A) :=
  instMulAction (H := CommHopfAlgCat.baseChange (K := R) H)

/-- Change of coefficients commutes with gauge. -/
@[simp]
theorem map_smul (f : A →ₐ[R] B) (g : WithConv (H →ₐ[R] A)) (φ : LParameter ρ η A) :
    (g • φ).map f = AlgHom.mapValue f g • φ.map f :=
  ext fun γ ↦ by simp only [map_apply, smul_apply, map_mul, map_inv, mapValue_pointsAction]

/-- Restriction commutes with gauge. -/
@[simp]
theorem comap_smul (f : Δ →ₜ* Γ) (g : WithConv (H →ₐ[R] A)) (φ : LParameter ρ η A) :
    (g • φ).comap f = g • φ.comap f := ext fun _ ↦ by simp

section BaseChange

/-! The lemmas on gauge for the instance `TauCeti.LParameter.instMulActionBaseChange`. Like instance
search, `simp` does not apply the lemmas above to `baseChange H`. They are `simp↓` lemmas, because
`simp` otherwise first rewrites the underlying type of `baseChange H` in the type of the point. -/

variable {k : Type*} [CommRing k] [Algebra k R] {H : _root_.CommHopfAlgCat k} {ρ : Q →* Aut H}
  (g : WithConv (CommHopfAlgCat.baseChange (K := R) H →ₐ[R] A))
  (φ : LParameter (CommHopfAlgCat.baseChangeAction R ρ) η A)

/-- The case of `TauCeti.LParameter.toCrossedCocycle_smul` for a base change. -/
@[simp↓]
theorem toCrossedCocycle_smul_baseChange :
    (g • φ).toCrossedCocycle = g • φ.toCrossedCocycle :=
  toCrossedCocycle_smul (H := CommHopfAlgCat.baseChange (K := R) H) g φ

/-- The case of `TauCeti.LParameter.smul_apply` for a base change. -/
@[simp↓]
theorem smul_apply_baseChange (γ : Γ) :
    (g • φ) γ =
      g * φ γ * (pointsAction (CommHopfAlgCat.baseChangeAction R ρ) A (η γ) g)⁻¹ :=
  smul_apply (H := CommHopfAlgCat.baseChange (K := R) H) g φ γ

/-- The case of `TauCeti.LParameter.map_smul` for a base change. -/
@[simp↓]
theorem map_smul_baseChange (f : A →ₐ[R] B) :
    (g • φ).map f = AlgHom.mapValue f g • φ.map f :=
  map_smul (H := CommHopfAlgCat.baseChange (K := R) H) f g φ

/-- The case of `TauCeti.LParameter.comap_smul` for a base change. -/
@[simp↓]
theorem comap_smul_baseChange (f : Δ →ₜ* Γ) : (g • φ).comap f = g • φ.comap f :=
  comap_smul (H := CommHopfAlgCat.baseChange (K := R) H) f g φ

end BaseChange

end LParameter

/-! ### Restriction to an open subgroup -/

/-- **The coordinates of a crossed cocycle are FG-continuous on compact subsets if they are so on an
open subgroup.** The crossed cocycle has values in `G(A)` for an affine group `G` over a commutative
ring `k`, the group `Γ` acts through an action on `G`, and the continuity is over `R`. -/
theorem CrossedCocycle.fgContinuousOnCompacts_apply_of_openSubgroup [IsTopologicalRing R]
    [ContinuousMul Γ] {k : Type*} [CommRing k] {H : _root_.CommHopfAlgCat k} [Algebra k A]
    {Q : Type*} [Monoid Q] {ρ : Q →* Aut H} {η : Γ →* Q}
    (c : CrossedCocycle ((pointsAction ρ A).comp η)) (U : OpenSubgroup Γ)
    (hc : ∀ h : H, FGContinuousOnCompacts R fun u : U ↦ (c u).ofConv h) (h : H) :
    FGContinuousOnCompacts R fun γ ↦ (c γ).ofConv h := by
  -- On a coset `γ U`, the cocycle is the product of the point `c γ` and the family `η γ • c`.
  refine (fgContinuousOnCompacts_iff_openSubgroup U).2 fun γ ↦ ?_
  simp only [c.apply_mul]
  refine fgContinuousOnCompacts_mul_apply (fun _ ↦ .const _) (fun h ↦ ?_) h
  simpa using hc (((ρ (η γ))⁻¹).asIso.hom.hom h)

/-- **A crossed cocycle is a condensed family of points if and only if its restriction to an open
subgroup is one.** The open subgroup is given by an open embedding `ι : Δ → Γ`. If `η` is
continuous, this is a criterion for a crossed cocycle to be an L-parameter. -/
theorem CrossedCocycle.isCondensedFamily_iff_of_isOpenEmbedding [IsTopologicalRing R]
    [ContinuousMul Γ] {Q : Type*} [Monoid Q] {ρ : Q →* Aut H} {η : Γ →* Q} {ι : Δ →* Γ}
    (hι : IsOpenEmbedding ι) (c : CrossedCocycle ((pointsAction ρ A).comp η)) :
    IsCondensedFamily c ↔ IsCondensedFamily fun δ ↦ c (ι δ) := by
  refine ⟨fun hc ↦ hc.comp hι.continuous, fun hc ↦ isCondensedFamily_iff.2 ?_⟩
  let U : OpenSubgroup Γ := ⟨ι.range, hι.isOpen_range⟩
  have hU : IsCondensedFamily fun u : U ↦ c u := by
    let e := hι.isEmbedding.toHomeomorph
    have he (u : U) : ι (e.symm ⟨u, u.property⟩) = u :=
      congrArg Subtype.val (e.apply_symm_apply ⟨u, u.property⟩)
    simpa only [he] using hc.comp (g := fun u : U ↦ e.symm ⟨u, u.property⟩) (by fun_prop)
  exact c.fgContinuousOnCompacts_apply_of_openSubgroup U (isCondensedFamily_iff.1 hU)

/-- Let `H` be of finite type and let each element of `A` have an open annihilator in `R`; for
`R = ℤ_ℓ` this holds if `A` is an `𝔽_ℓ`-algebra. Then every L-parameter of a locally compact group
is locally constant. -/
theorem LParameter.isLocallyConstant [ContinuousAdd R] {ρ : Q →* Aut H} {η : Γ →ₜ* Q}
    [Algebra.FiniteType R H] [WeaklyLocallyCompactSpace Γ]
    (hA : ∀ a : A, IsOpen (Ideal.torsionOf R A a : Set R))
    (φ : LParameter ρ η A) : IsLocallyConstant φ :=
  (isCondensedFamily_iff_isLocallyConstant_of_isOpen_torsionOf hA).1 φ.isCondensedFamily

/-- **L-parameters of a group with a compact open subgroup of invertible pro-order are locally
constant.** Let `R` be a noetherian ring with the `I`-adic topology for an ideal `I` in the Jacobson
radical, for instance `ℤ_ℓ`, and let `H` be of finite type. Let the action `ρ ∘ η` of `Γ` have
open kernel, and let `P` be a compact open subgroup whose pro-order is invertible in `R`, for
instance a pro-`p` group with `p ≠ ℓ`. There is no condition on the algebra `A`. If `R` is compact
and Hausdorff, then `I` can be the Jacobson radical, by `IsNoetherianRing.isAdic_jacobson`. -/
theorem LParameter.isLocallyConstant_of_hasUnitProOrder [IsNoetherianRing R]
    [Algebra.FiniteType R H] [SeparatelyContinuousMul Γ] {I : Ideal R} (hI : IsAdic I)
    (hIj : I ≤ Ring.jacobson R) {ρ : Q →* Aut H} {η : Γ →ₜ* Q}
    (hη : IsOpen ((ρ.comp (η : Γ →* Q)).ker : Set Γ)) {P : Subgroup Γ}
    (hPo : IsOpen (P : Set Γ)) (hPc : IsCompact (P : Set Γ)) (hP : HasUnitProOrder R P)
    (φ : LParameter ρ η A) : IsLocallyConstant φ := by
  have := isCompact_iff_compactSpace.1 hPc
  -- The same cocycle, for the action of `Γ` on `H` instead of the action of `Q`.
  let c : CrossedCocycle ((pointsAction (.id (Aut H)) A).comp (ρ.comp (η : Γ →* Q))) :=
    φ.toCrossedCocycle.comapOfEq (.id Γ) <| by ext; simp
  have hc (γ : Γ) : c γ = φ γ := by simp [c]
  have hcut := (CrossedCocycle.isOpen_wildCutoff_subgroupOf_iff_forall_fgContinuous
    (c := c) hI hIj hPc hP (hη.preimage continuous_subtypeVal)).2 fun h ↦ by
      simpa [hc] using fgContinuousOnCompacts_iff_fgContinuous.1
        (isCondensedFamily_iff.1 (φ.isCondensedFamily.comp continuous_subtypeVal) h)
  have hopen : IsOpen (c.wildCutoff P : Set Γ) := by
    rw [← Subgroup.map_subgroupOf_eq_of_le CrossedCocycle.wildCutoff_le_left, Subgroup.coe_map]
    exact hPo.isOpenMap_subtypeVal _ hcut
  exact (CrossedCocycle.isLocallyConstant_iff_isOpen_ker (c := φ.toCrossedCocycle)).2 <|
    Subgroup.isOpen_mono (fun γ h ↦ CrossedCocycle.mem_ker.2 <|
      (hc γ).symm.trans (CrossedCocycle.apply_eq_one_of_mem_wildCutoff h)) hopen

end TauCeti
