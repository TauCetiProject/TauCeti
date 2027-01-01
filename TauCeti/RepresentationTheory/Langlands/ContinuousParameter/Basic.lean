/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.Splitting
public import TauCeti.GroupTheory.GroupExtension.NonabelianH1
public import TauCeti.RepresentationTheory.Langlands.LGroup.Basic
public import Mathlib.Topology.Algebra.Algebra
import TauCeti.GroupTheory.CrossedCocycle.Continuous
import TauCeti.RepresentationTheory.Langlands.LGroup.Coefficients.Basic
import TauCeti.Topology.Algebra.GroupExtension.SectionClasses
import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# Continuous parameters with values in an L-group over a topological ring

Let a topological group `W` act on an affine group `G = Spec H` over `k` through `σ : W →* Aut H`,
and let `Λ` be a topological `k`-algebra. A *continuous parameter* of `W` over `Λ` is a continuous
homomorphism `W → G(Λ) ⋊ W` over `W`, where `G(Λ)` has the point topology. For the dual group `G` of
a reductive group these are the Weil parameters over `Λ` if `W` is the Weil group of a local field,
and the Galois parameters over `Λ` if `W` is an absolute Galois group. There is no condition of
semisimplicity: a Weil parameter over `ℂ` need not be semisimple, unlike the restriction of a
classical Langlands parameter to the Weil group.

The first coordinate of a continuous parameter is a continuous crossed cocycle `W → G(Λ)`, and this
is a bijection. The group `G(Λ)` acts on parameters by conjugation, which is the gauge action on
crossed cocycles. Parameters can be pushed forward along a continuous homomorphism `Λ → Λ'` and
restricted along a continuous homomorphism `V → W`, both compatibly with conjugation.

For the action on parameters, conjugation by a point of `G(Λ)` has to be continuous on the L-group.
This is the assumption `[SeparatelyContinuousMul (LGroup σ Λ)]`, which holds if `σ` has open kernel
by `TauCeti.Langlands.LGroup.isTopologicalGroup`. The definition of the classes of parameters, their
change of coefficients and their restriction do not need it. The classes are the `G(Λ)`-conjugacy
classes of continuous splittings of the extension `G(Λ) → G(Λ) ⋊ W → W`
(`GroupExtension.ContinuousConjClasses`).

## Main definitions

* `TauCeti.Langlands.ContinuousParameter σ Λ`: the continuous parameters over `Λ`.
* `TauCeti.Langlands.ContinuousParameter.equivCrossedCocycle`: the bijection with continuous crossed
  cocycles.
* `TauCeti.Langlands.ContinuousParameter.splittingEquiv`: the bijection with continuous splittings
  of `G(Λ) ⋊ W → W`.
* `TauCeti.Langlands.ContinuousParameter.equivContinuousMonoidHom`: if `W` acts trivially on `G(Λ)`,
  the parameters are the continuous homomorphisms `W → G(Λ)`.
* `TauCeti.Langlands.ContinuousParameter.map`: change of coefficients.
* `TauCeti.Langlands.ContinuousParameter.comap`: restriction along a continuous homomorphism.
* `TauCeti.Langlands.ContinuousParameterClass σ Λ`: the parameters up to conjugation by `G(Λ)`, with
  `TauCeti.Langlands.ContinuousParameterClass.map` and
  `TauCeti.Langlands.ContinuousParameterClass.comap`.

## Main results

* `TauCeti.Langlands.ContinuousParameter.map_smul` and
  `TauCeti.Langlands.ContinuousParameter.comap_smul`: compatibility with conjugation.
* `TauCeti.Langlands.ContinuousParameter.comap_injective`: a parameter over a Hausdorff ring is
  determined by its restriction along a homomorphism with dense range. If multiplication in the
  L-group is separately continuous, then the same holds for classes
  (`TauCeti.Langlands.ContinuousParameterClass.comap_injective`).
* `TauCeti.Langlands.ContinuousParameterClass.mk_eq_mk_iff_exists_smul_eq`: two parameters have the
  same class if and only if they are in one orbit of `G(Λ)`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.1.
* A. Borel, *Automorphic L-functions*, §8.
-/

public section

noncomputable section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands

universe u

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k}
  {W V U : Type*} [Group W] [TopologicalSpace W] [Group V] [TopologicalSpace V]
  [Group U] [TopologicalSpace U]
  {Λ Λ' Λ'' : Type*} [CommRing Λ] [Algebra k Λ] [TopologicalSpace Λ]
  [CommRing Λ'] [Algebra k Λ'] [TopologicalSpace Λ']
  [CommRing Λ''] [Algebra k Λ''] [TopologicalSpace Λ'']

/-- A **continuous parameter** of `W` over the topological ring `Λ`: a continuous homomorphism
`W → G(Λ) ⋊ W` over `W`, for an affine group `G = Spec H` on which `W` acts through `σ`. For the
Weil group of a local field these are the Weil parameters over `Λ`, and for an absolute Galois group
the Galois parameters. No semisimplicity is required. -/
structure ContinuousParameter (σ : W →* Aut H) (Λ : Type*) [CommRing Λ] [Algebra k Λ]
    [TopologicalSpace Λ] extends W →ₜ* LGroup σ Λ where
  /-- The homomorphism lies over `W`. -/
  rightHom_comp' : rightHom.comp toMonoidHom = .id W

namespace ContinuousParameter

variable {σ : W →* Aut H}

instance : FunLike (ContinuousParameter σ Λ) W (LGroup σ Λ) where
  coe φ := φ.toContinuousMonoidHom
  coe_injective φ ψ h := by
    cases φ
    cases ψ
    congr
    exact DFunLike.coe_injective h

instance : MonoidHomClass (ContinuousParameter σ Λ) W (LGroup σ Λ) where
  map_mul φ := map_mul φ.toContinuousMonoidHom
  map_one φ := map_one φ.toContinuousMonoidHom

instance : ContinuousMapClass (ContinuousParameter σ Λ) W (LGroup σ Λ) where
  map_continuous φ := φ.toContinuousMonoidHom.continuous_toFun

@[simp]
theorem coe_toContinuousMonoidHom (φ : ContinuousParameter σ Λ) :
    ⇑φ.toContinuousMonoidHom = φ := (rfl)

@[simp]
theorem mk_apply (f : W →ₜ* LGroup σ Λ) (h : rightHom.comp f.toMonoidHom = .id W) (w : W) :
    (⟨f, h⟩ : ContinuousParameter σ Λ) w = f w := (rfl)

@[fun_prop]
protected theorem continuous (φ : ContinuousParameter σ Λ) : Continuous φ :=
  φ.toContinuousMonoidHom.continuous_toFun

/-- The second coordinate of a parameter is the identity of `W`. -/
@[simp]
theorem right_apply (φ : ContinuousParameter σ Λ) (w : W) : (φ w).right = w :=
  DFunLike.congr_fun φ.rightHom_comp' w

/-- A parameter is determined by its first coordinate. -/
@[ext]
theorem ext {φ ψ : ContinuousParameter σ Λ} (h : ∀ w, (φ w).left = (ψ w).left) : φ = ψ :=
  DFunLike.ext _ _ fun w ↦ SemidirectProduct.ext (h w) (by simp)

/-! ### Parameters as crossed cocycles -/

/-- The first coordinate of a parameter, as a crossed cocycle. -/
def toCrossedCocycle (φ : ContinuousParameter σ Λ) : CrossedCocycle (pointsAction σ Λ) :=
  CrossedCocycle.ofSemidirectHom (β := pointsAction σ Λ) (η := .id W)
    φ.toContinuousMonoidHom.toMonoidHom φ.rightHom_comp'

@[simp]
theorem toCrossedCocycle_apply (φ : ContinuousParameter σ Λ) (w : W) :
    φ.toCrossedCocycle w = (φ w).left :=
  CrossedCocycle.ofSemidirectHom_apply ..

/-- The crossed cocycle of a parameter is continuous. -/
theorem continuous_toCrossedCocycle (φ : ContinuousParameter σ Λ) :
    Continuous φ.toCrossedCocycle :=
  (continuous_left.comp φ.continuous).congr fun w ↦ (φ.toCrossedCocycle_apply w).symm

/-- The parameter `w ↦ (c w, w)` of a continuous crossed cocycle `c`. -/
def ofCrossedCocycle (c : CrossedCocycle (pointsAction σ Λ)) (hc : Continuous c) :
    ContinuousParameter σ Λ where
  toMonoidHom := c.toSplitting.toMonoidHom
  continuous_toFun := (hc.semidirectProduct_mk continuous_id).congr fun w ↦
    (c.toSplitting_apply w).symm
  rightHom_comp' := MonoidHom.ext c.toSplitting.rightHom_splitting

@[simp]
theorem ofCrossedCocycle_apply (c : CrossedCocycle (pointsAction σ Λ)) (hc : Continuous c) (w : W) :
    ofCrossedCocycle c hc w = ⟨c w, w⟩ :=
  c.toSplitting_apply w

@[simp]
theorem toCrossedCocycle_ofCrossedCocycle (c : CrossedCocycle (pointsAction σ Λ))
    (hc : Continuous c) : (ofCrossedCocycle c hc).toCrossedCocycle = c :=
  CrossedCocycle.ext fun w ↦ by simp

@[simp]
theorem ofCrossedCocycle_toCrossedCocycle (φ : ContinuousParameter σ Λ)
    (hφ : Continuous φ.toCrossedCocycle) : ofCrossedCocycle φ.toCrossedCocycle hφ = φ :=
  ext fun w ↦ by simp

/-- **Parameters as crossed cocycles.** The continuous parameters over `Λ` are the continuous
crossed cocycles `W → G(Λ)`: a parameter corresponds to its first coordinate. -/
def equivCrossedCocycle :
    ContinuousParameter σ Λ ≃ {c : CrossedCocycle (pointsAction σ Λ) // Continuous c} where
  toFun φ := ⟨φ.toCrossedCocycle, φ.continuous_toCrossedCocycle⟩
  invFun c := ofCrossedCocycle c.val c.property
  left_inv φ := by simp
  right_inv c := by simp

@[simp]
theorem coe_equivCrossedCocycle_apply (φ : ContinuousParameter σ Λ) :
    (equivCrossedCocycle φ : CrossedCocycle (pointsAction σ Λ)) = φ.toCrossedCocycle := (rfl)

@[simp]
theorem equivCrossedCocycle_symm_apply
    (c : {c : CrossedCocycle (pointsAction σ Λ) // Continuous c}) :
    equivCrossedCocycle.symm c = ofCrossedCocycle c.val c.property := (rfl)

theorem toCrossedCocycle_injective :
    Function.Injective (toCrossedCocycle (σ := σ) (Λ := Λ)) :=
  Subtype.val_injective.comp equivCrossedCocycle.injective

/-- **Parameters as splittings.** The continuous parameters over `Λ` are the continuous splittings
of the extension `G(Λ) → G(Λ) ⋊ W → W`. -/
def splittingEquiv : ContinuousParameter σ Λ ≃
    {s : (toGroupExtension (pointsAction σ Λ)).Splitting // Continuous s} where
  toFun φ := ⟨φ.toCrossedCocycle.toSplitting, φ.continuous.congr fun w ↦
    SemidirectProduct.ext (by simp) (by simp [CrossedCocycle.toSplitting_apply])⟩
  invFun s := ofCrossedCocycle s.val.toCrossedCocycle <|
    (continuous_left.comp s.property).congr fun w ↦ by simp
  left_inv φ := by simp
  right_inv s := by simp

@[simp]
theorem splittingEquiv_apply (φ : ContinuousParameter σ Λ) (w : W) :
    (splittingEquiv φ).val w = φ w :=
  SemidirectProduct.ext (by simp [splittingEquiv])
    (by simp [splittingEquiv, CrossedCocycle.toSplitting_apply])

@[simp]
theorem splittingEquiv_symm_apply
    (s : {s : (toGroupExtension (pointsAction σ Λ)).Splitting // Continuous s}) (w : W) :
    splittingEquiv.symm s w = s.val w := by
  rw [← splittingEquiv_apply, Equiv.apply_symm_apply]

/-- **Parameters for the trivial action.** If `W` acts trivially on `G(Λ)`, for example for the dual
group of a split group, the parameters are the continuous homomorphisms `W → G(Λ)`. -/
def equivContinuousMonoidHom (hσ : pointsAction σ Λ = 1) :
    ContinuousParameter σ Λ ≃ (W →ₜ* WithConv (H →ₐ[k] Λ)) :=
  (equivCrossedCocycle.trans <|
    (CrossedCocycle.mapEquiv (.refl _) fun w x ↦ by simp [hσ]).subtypeEquiv fun _ ↦
      (CrossedCocycle.continuous_mapEquiv_iff _ (by exact continuous_id)
        (by exact continuous_id)).symm).trans
    CrossedCocycle.equivContinuousMonoidHom

@[simp]
theorem equivContinuousMonoidHom_apply (hσ : pointsAction σ Λ = 1) (φ : ContinuousParameter σ Λ)
    (w : W) :
    equivContinuousMonoidHom hσ φ w = (φ w).left := by
  simp [equivContinuousMonoidHom]

@[simp]
theorem equivContinuousMonoidHom_symm_apply (hσ : pointsAction σ Λ = 1)
    (f : W →ₜ* WithConv (H →ₐ[k] Λ)) (w : W) :
    (equivContinuousMonoidHom hσ).symm f w = ⟨f w, w⟩ := by
  simp [equivContinuousMonoidHom]

/-! ### Change of coefficients -/

/-- **Change of coefficients** of a parameter along a continuous homomorphism `f : Λ → Λ'`. -/
def map (f : Λ →A[k] Λ') (φ : ContinuousParameter σ Λ) : ContinuousParameter σ Λ' :=
  ofCrossedCocycle
    (φ.toCrossedCocycle.map (AlgHom.mapValue (f : Λ →ₐ[k] Λ')) (mapValue_pointsAction σ _))
    (CrossedCocycle.continuous_map _ φ.continuous_toCrossedCocycle
      (AlgHom.continuous_mapValue f.continuous))

@[simp]
theorem map_apply (f : Λ →A[k] Λ') (φ : ContinuousParameter σ Λ) (w : W) :
    φ.map f w = ⟨AlgHom.mapValue (f : Λ →ₐ[k] Λ') (φ w).left, w⟩ := by
  simp [map]

/-- On crossed cocycles, change of coefficients is composition with `G(Λ) → G(Λ')`. -/
@[simp]
theorem toCrossedCocycle_map (f : Λ →A[k] Λ') (φ : ContinuousParameter σ Λ) :
    (φ.map f).toCrossedCocycle =
      φ.toCrossedCocycle.map (AlgHom.mapValue (f : Λ →ₐ[k] Λ')) (mapValue_pointsAction σ _) :=
  toCrossedCocycle_ofCrossedCocycle ..

@[simp]
theorem map_id (φ : ContinuousParameter σ Λ) : φ.map (.id k Λ) = φ :=
  ext fun w ↦ by ext; simp

@[simp]
theorem map_map (f : Λ →A[k] Λ') (g : Λ' →A[k] Λ'') (φ : ContinuousParameter σ Λ) :
    (φ.map f).map g = φ.map (g.comp f) :=
  ext fun w ↦ by ext; simp

/-! ### Restriction -/

/-- **Restriction** of a parameter along a continuous homomorphism `f : V → W`. -/
def comap (φ : ContinuousParameter σ Λ) (f : V →ₜ* W) :
    ContinuousParameter (σ.comp (f : V →* W)) Λ :=
  ofCrossedCocycle
    (φ.toCrossedCocycle.comapOfEq (f : V →* W) (pointsAction_comp σ _ Λ).symm)
    ((φ.continuous_toCrossedCocycle.comp (map_continuous f)).congr fun v ↦ by simp)

@[simp]
theorem comap_apply (φ : ContinuousParameter σ Λ) (f : V →ₜ* W) (v : V) :
    φ.comap f v = ⟨(φ (f v)).left, v⟩ := by
  simp [comap]

/-- On crossed cocycles, restriction of parameters is restriction. -/
@[simp]
theorem toCrossedCocycle_comap (φ : ContinuousParameter σ Λ) (f : V →ₜ* W) :
    (φ.comap f).toCrossedCocycle =
      φ.toCrossedCocycle.comapOfEq (f : V →* W) (pointsAction_comp σ _ Λ).symm :=
  toCrossedCocycle_ofCrossedCocycle ..

@[simp]
theorem comap_id (φ : ContinuousParameter σ Λ) : φ.comap (.id W) = φ :=
  -- `simp` does not identify `σ.comp (.id W)` with `σ`, so the lemma is used as a term.
  ext fun w ↦ (congrArg left (comap_apply φ (.id W) w) :)

@[simp]
theorem comap_comap (φ : ContinuousParameter σ Λ) (f : V →ₜ* W) (g : U →ₜ* V) :
    (φ.comap f).comap g = φ.comap (f.comp g) :=
  -- Both sides are parameters for `σ.comp (f.comp g)` only up to associativity of composition, so
  -- the formula for the right side is used as a term.
  ext fun u ↦ (by simp : ((φ.comap f).comap g u).left = (φ (f (g u))).left).trans
    (congrArg left (comap_apply φ (f.comp g) u)).symm

/-- Restriction commutes with change of coefficients. -/
@[simp]
theorem comap_map (φ : ContinuousParameter σ Λ) (f : V →ₜ* W) (g : Λ →A[k] Λ') :
    (φ.map g).comap f = (φ.comap f).map g :=
  ext fun v ↦ by simp

/-- A parameter over a Hausdorff ring is determined by its restriction along a continuous
homomorphism with dense range. -/
theorem comap_injective [T2Space Λ] {f : V →ₜ* W} (hf : DenseRange f) :
    Function.Injective fun φ : ContinuousParameter σ Λ ↦ φ.comap f := fun φ ψ h ↦ by
  refine toCrossedCocycle_injective (DFunLike.coe_injective (hf.equalizer
    φ.continuous_toCrossedCocycle ψ.continuous_toCrossedCocycle (funext fun v ↦ ?_)))
  simpa using congr(($h v).left)

/-! ### Conjugation -/

section Conjugation

variable [SeparatelyContinuousMul (LGroup σ Λ)]

/-- The group `G(Λ)` acts on parameters by conjugation. -/
instance : SMul (WithConv (H →ₐ[k] Λ)) (ContinuousParameter σ Λ) where
  smul g φ :=
    { toMonoidHom := (MulAut.conj (inl g)).toMonoidHom.comp φ.toContinuousMonoidHom.toMonoidHom
      continuous_toFun := (φ.continuous.const_mul (inl g)).mul_const (inl g)⁻¹
      rightHom_comp' := MonoidHom.ext fun w ↦ by simp }

/-- The action of `G(Λ)` is conjugation in the L-group. -/
@[simp]
theorem smul_apply (g : WithConv (H →ₐ[k] Λ)) (φ : ContinuousParameter σ Λ) (w : W) :
    (g • φ) w = inl g * φ w * (inl g)⁻¹ := (rfl)

/-- On crossed cocycles, conjugation is the gauge action. -/
@[simp]
theorem toCrossedCocycle_smul (g : WithConv (H →ₐ[k] Λ)) (φ : ContinuousParameter σ Λ) :
    (g • φ).toCrossedCocycle = g • φ.toCrossedCocycle :=
  CrossedCocycle.ext fun w ↦ by simp [mul_assoc]

instance : MulAction (WithConv (H →ₐ[k] Λ)) (ContinuousParameter σ Λ) :=
  toCrossedCocycle_injective.mulAction _ toCrossedCocycle_smul

/-- Change of coefficients is compatible with conjugation. -/
@[simp]
theorem map_smul [SeparatelyContinuousMul (LGroup σ Λ')] (f : Λ →A[k] Λ')
    (g : WithConv (H →ₐ[k] Λ)) (φ : ContinuousParameter σ Λ) :
    (g • φ).map f = AlgHom.mapValue (f : Λ →ₐ[k] Λ') g • φ.map f :=
  ext fun w ↦ by
    simp [-AlgHom.mapValue_apply, mapValue_pointsAction]

/-- Restriction is compatible with conjugation. -/
@[simp]
theorem comap_smul (f : V →ₜ* W) [SeparatelyContinuousMul (LGroup (σ.comp (f : V →* W)) Λ)]
    (g : WithConv (H →ₐ[k] Λ)) (φ : ContinuousParameter σ Λ) :
    (g • φ).comap f = g • φ.comap f :=
  toCrossedCocycle_injective (by simp)

end Conjugation

end ContinuousParameter

/-! ### Classes of parameters -/

/-- The continuous parameters over `Λ` up to conjugation by `G(Λ)`: the conjugacy classes of
continuous splittings of the extension `G(Λ) → G(Λ) ⋊ W → W`. -/
abbrev ContinuousParameterClass (σ : W →* Aut H) (Λ : Type*) [CommRing Λ] [Algebra k Λ]
    [TopologicalSpace Λ] : Type _ :=
  (toGroupExtension (pointsAction σ Λ)).ContinuousConjClasses

namespace ContinuousParameterClass

open _root_.GroupExtension (ContinuousConjClasses)

variable {σ : W →* Aut H}

/-- The class of a parameter. -/
def mk (φ : ContinuousParameter σ Λ) : ContinuousParameterClass σ Λ :=
  ContinuousConjClasses.mk (ContinuousParameter.splittingEquiv φ).val
    (ContinuousParameter.splittingEquiv φ).property

/-- Two parameters have the same class if and only if they are conjugate by an element of `G(Λ)`. -/
theorem mk_eq_mk_iff {φ ψ : ContinuousParameter σ Λ} :
    mk φ = mk ψ ↔ ∃ g : WithConv (H →ₐ[k] Λ), ∀ w, φ w = inl g * ψ w * (inl g)⁻¹ := by
  rw [mk, mk, ContinuousConjClasses.mk_eq_mk_iff]
  refine exists_congr fun g ↦ funext_iff.trans (forall_congr' fun w ↦ ?_)
  rw [ContinuousParameter.splittingEquiv_apply, ContinuousParameter.splittingEquiv_apply,
    toGroupExtension_inl]

@[elab_as_elim]
theorem induction_on {motive : ContinuousParameterClass σ Λ → Prop}
    (x : ContinuousParameterClass σ Λ) (mk : ∀ φ : ContinuousParameter σ Λ, motive (mk φ)) :
    motive x := by
  induction x using ContinuousConjClasses.induction_on with
  | mk t ht =>
    obtain ⟨φ, hφ⟩ := ContinuousParameter.splittingEquiv.surjective ⟨t, ht⟩
    have h := mk φ
    simp only [ContinuousParameterClass.mk, hφ] at h
    exact h

/-- Define a function on classes of parameters by a function on parameters that is constant on
`G(Λ)`-conjugacy classes. -/
def lift {β : Sort*} (F : ContinuousParameter σ Λ → β)
    (hF : ∀ φ ψ, mk φ = mk ψ → F φ = F ψ) : ContinuousParameterClass σ Λ → β :=
  ContinuousConjClasses.lift (fun t ht ↦ F (ContinuousParameter.splittingEquiv.symm ⟨t, ht⟩))
    fun t u ht hu h ↦ hF _ _ <| by simpa [mk, ContinuousConjClasses.mk_eq_mk_iff] using h

@[simp]
theorem lift_mk {β : Sort*} (F : ContinuousParameter σ Λ → β)
    (hF : ∀ φ ψ, mk φ = mk ψ → F φ = F ψ) (φ : ContinuousParameter σ Λ) :
    lift F hF (mk φ) = F φ := by
  simp [lift, mk]

section Conjugation

variable [SeparatelyContinuousMul (LGroup σ Λ)]

/-- Two parameters have the same class if and only if they are in one orbit of `G(Λ)`. -/
theorem mk_eq_mk_iff_exists_smul_eq {φ ψ : ContinuousParameter σ Λ} :
    mk φ = mk ψ ↔ ∃ g : WithConv (H →ₐ[k] Λ), g • ψ = φ :=
  mk_eq_mk_iff.trans <| exists_congr fun g ↦
    ⟨fun h ↦ DFunLike.ext _ _ fun w ↦ by rw [ContinuousParameter.smul_apply, h], fun h w ↦ by
      rw [← h, ContinuousParameter.smul_apply]⟩

/-- Conjugation by an element of `G(Λ)` does not change the class of a parameter. -/
@[simp]
theorem mk_smul (g : WithConv (H →ₐ[k] Λ)) (φ : ContinuousParameter σ Λ) : mk (g • φ) = mk φ :=
  mk_eq_mk_iff_exists_smul_eq.2 ⟨g, rfl⟩

end Conjugation

/-- **Change of coefficients** of a class of parameters. -/
def map (f : Λ →A[k] Λ') : ContinuousParameterClass σ Λ → ContinuousParameterClass σ Λ' :=
  ContinuousConjClasses.map
    ⟨LGroup.mapValue σ (f : Λ →ₐ[k] Λ'), LGroup.continuous_mapValue σ f.continuous⟩
    (by
      intro x
      rw [toGroupExtension_rightHom, toGroupExtension_rightHom]
      exact LGroup.mapValue_right σ _ x)

@[simp]
theorem map_mk (f : Λ →A[k] Λ') (φ : ContinuousParameter σ Λ) : map f (mk φ) = mk (φ.map f) := by
  rw [map, mk, mk, ContinuousConjClasses.map_mk]
  congr 1
  refine DFunLike.ext _ _ fun w ↦ SemidirectProduct.ext ?_ ?_ <;> simp

@[simp]
theorem map_id (x : ContinuousParameterClass σ Λ) : map (.id k Λ) x = x := by
  induction x using induction_on with | mk φ => simp

@[simp]
theorem map_map (f : Λ →A[k] Λ') (g : Λ' →A[k] Λ'') (x : ContinuousParameterClass σ Λ) :
    map g (map f x) = map (g.comp f) x := by
  induction x using induction_on with | mk φ => simp

/-- **Restriction** of a class of parameters along a continuous homomorphism. -/
def comap (f : V →ₜ* W) :
    ContinuousParameterClass σ Λ → ContinuousParameterClass (σ.comp (f : V →* W)) Λ :=
  lift (fun φ ↦ mk (φ.comap f)) fun φ ψ h ↦ by
    obtain ⟨g, hg⟩ := mk_eq_mk_iff.1 h
    exact mk_eq_mk_iff.2 ⟨g, fun v ↦ SemidirectProduct.ext
      (by simp [hg, pointsAction_comp]) (by simp)⟩

@[simp]
theorem comap_mk (f : V →ₜ* W) (φ : ContinuousParameter σ Λ) :
    comap f (mk φ) = mk (φ.comap f) :=
  lift_mk ..

@[simp]
theorem comap_id (x : ContinuousParameterClass σ Λ) : comap (.id W) x = x := by
  induction x using induction_on with
  | mk φ =>
    -- `simp` does not identify `σ.comp (.id W)` with `σ`, so the lemmas are used as terms.
    exact (comap_mk _ φ).trans (congrArg mk φ.comap_id)

@[simp]
theorem comap_comap (f : V →ₜ* W) (g : U →ₜ* V) (x : ContinuousParameterClass σ Λ) :
    comap g (comap f x) = comap (f.comp g) x := by
  induction x using induction_on with
  | mk φ =>
    rw [comap_mk, comap_mk]
    -- The two sides are classes for `(σ.comp f).comp g` and `σ.comp (f.comp g)`, which agree by
    -- definition, but not syntactically, so the formula for the right side is used as a term.
    exact (congrArg mk (φ.comap_comap f g)).trans (comap_mk (f.comp g) φ).symm

/-- Restriction commutes with change of coefficients. -/
@[simp]
theorem comap_map (f : V →ₜ* W) (g : Λ →A[k] Λ') (x : ContinuousParameterClass σ Λ) :
    comap f (map g x) = map g (comap f x) := by
  induction x using induction_on with
  | mk φ => simp

/-- Restriction along a homomorphism with dense range is injective on classes of parameters over a
Hausdorff ring, if multiplication in the L-group is separately continuous, for example if `σ` has
open kernel. -/
theorem comap_injective [T2Space Λ] [SeparatelyContinuousMul (LGroup σ Λ)] {f : V →ₜ* W}
    (hf : DenseRange f) : Function.Injective (comap (σ := σ) (Λ := Λ) f) := fun x y h ↦ by
  induction x using induction_on with | mk φ =>
  induction y using induction_on with | mk ψ =>
  rw [comap_mk, comap_mk, mk_eq_mk_iff] at h
  obtain ⟨g, hg⟩ := h
  refine mk_eq_mk_iff_exists_smul_eq.2 ⟨g, ContinuousParameter.comap_injective hf ?_⟩
  exact ContinuousParameter.ext fun v ↦ by simp [hg, pointsAction_comp]

end ContinuousParameterClass

end TauCeti.Langlands
