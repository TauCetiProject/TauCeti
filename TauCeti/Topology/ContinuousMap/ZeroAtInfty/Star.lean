/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Topology.ContinuousMap.Star
public import TauCeti.Topology.ContinuousMap.Ideals
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Curry
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.ExtendByZero

/-!
# Non-unital star-algebra homomorphisms on `C₀(X, A)`

Mathlib defines `ZeroAtInftyContinuousMap.compNonUnitalAlgHom` (`C₀(Y, A) →ₙₐ[𝕜] C₀(X, A)`) along a
cocompact map, and `TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic` provides
`ContinuousMap.liftZeroAtInftyStarAlgEquiv` and `ZeroAtInftyContinuousMap.congrLeftStarAlgEquiv`.
This file supplies the remaining non-unital `⋆`-algebra homomorphisms on `C₀(X, A)` needed for
C⋆-algebras of functions vanishing at infinity:

* `ZeroAtInftyContinuousMap.compNonUnitalStarAlgHom`: precomposition `C₀(Y, A) →⋆ₙₐ[𝕜] C₀(X, A)`
  along a cocompact map `X →co Y`.
* `ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom`: evaluation `C₀(X, A) →⋆ₙₐ[𝕜] A` at `x : X`,
  and `ZeroAtInftyContinuousMap.unitization_ext`, `ZeroAtInftyContinuousMap.matrix_unitization_ext`:
  for nonempty `X`, elements of the unitization of `C₀(X, A)`, and matrices of such elements, are
  determined by their evaluations at the points of `X`.
* `ZeroAtInftyContinuousMap.compLeftNonUnitalStarAlgHom`: postcomposition
  `C₀(X, A) →⋆ₙₐ[𝕜] C₀(X, B)` with a continuous `φ : A →⋆ₙₐ[𝕜] B`.
* `ZeroAtInftyContinuousMap.zeroOnComplRangeSubalgebra` and
  `ZeroAtInftyContinuousMap.extendZeroStarAlgEquiv`: for an open embedding `e : X → Y` into an
  `R₁` space `Y`, the non-unital `⋆`-subalgebra of `C₀(Y, A)` vanishing outside `Set.range e` and
  the `⋆`-algebra isomorphism `C₀(X, A) ≃⋆ₐ[S] zeroOnComplRangeSubalgebra S A e`.
* `ContinuousMap.evalKerStarAlgEquivZeroOnComplRange`: for a compact space `Y` and a map
  `e : X → Y` omitting only `y₀`, the `⋆`-algebra isomorphism
  `evalKerSubalgebra S A y₀ ≃⋆ₐ[S] zeroOnComplRangeSubalgebra S A e` given by
  `liftZeroAtInftyStarAlgEquiv`.
* `ContinuousMap.restrictStarAlgEquivOfRangeComplSingleton`: `⋆`-algebra isomorphism
  `evalKerSubalgebra S A y₀ ≃⋆ₐ[S] C₀(X, A)` for a compact `R₁` space `Y` and an open embedding
  `e : X → Y` omitting only `y₀`, the composite of `evalKerStarAlgEquivZeroOnComplRange` with the
  inverse of `extendZeroStarAlgEquiv`.
* `ZeroAtInftyContinuousMap.uncurryStarAlgEquiv`: for a normed ring `B` with an isometric additive
  involution, uncurrying `ZeroAtInftyContinuousMap.uncurry` as the isometric star isomorphism
  `C₀(X, C₀(Y, B)) ≃⋆ₐ[S] C₀(X × Y, B)`.
* `ZeroAtInftyContinuousMap.flipStarAlgEquiv`: for the same `B`, exchanging the two variables as the
  isometric star isomorphism `C₀(X, C₀(Y, B)) ≃⋆ₐ[S] C₀(Y, C₀(X, B))`.
-/

public section

open Filter Set Topology
open scoped ZeroAtInfty

namespace ZeroAtInftyContinuousMap

local notation α " →co " β => CocompactMap α β

section Precomp

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable (𝕜 A : Type*) [Monoid 𝕜] [TopologicalSpace A] [NonUnitalNonAssocSemiring A]
  [IsTopologicalSemiring A] [DistribMulAction 𝕜 A] [ContinuousConstSMul 𝕜 A]
  [StarAddMonoid A] [ContinuousStar A]

/-- Precomposition with a cocompact map `g : X →co Y` as a non-unital `⋆`-algebra homomorphism
`C₀(Y, A) →⋆ₙₐ[𝕜] C₀(X, A)`. -/
def compNonUnitalStarAlgHom (g : X →co Y) : C₀(Y, A) →⋆ₙₐ[𝕜] C₀(X, A) where
  toFun f := f.comp g
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

@[simp] theorem compNonUnitalStarAlgHom_apply (g : X →co Y) (f : C₀(Y, A)) :
    compNonUnitalStarAlgHom 𝕜 A g f = f.comp g := (rfl)

@[simp] theorem compNonUnitalStarAlgHom_id :
    compNonUnitalStarAlgHom 𝕜 A (CocompactMap.id X) = .id 𝕜 C₀(X, A) :=
  NonUnitalStarAlgHom.ext comp_id

theorem compNonUnitalStarAlgHom_comp (h : Y →co Z) (g : X →co Y) :
    compNonUnitalStarAlgHom 𝕜 A (h.comp g) =
      (compNonUnitalStarAlgHom 𝕜 A g).comp (compNonUnitalStarAlgHom 𝕜 A h) := (rfl)

end Precomp

section Eval

variable {X : Type*} [TopologicalSpace X]
variable (𝕜 A : Type*) [Monoid 𝕜] [TopologicalSpace A] [NonUnitalNonAssocSemiring A]
  [IsTopologicalSemiring A] [DistribMulAction 𝕜 A] [ContinuousConstSMul 𝕜 A]
  [StarAddMonoid A] [ContinuousStar A]

/-- Evaluation at `x : X` as a non-unital `⋆`-algebra homomorphism `C₀(X, A) →⋆ₙₐ[𝕜] A`. -/
def evalNonUnitalStarAlgHom (x : X) : C₀(X, A) →⋆ₙₐ[𝕜] A where
  toFun f := f x
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

@[simp] theorem evalNonUnitalStarAlgHom_apply (x : X) (f : C₀(X, A)) :
    evalNonUnitalStarAlgHom 𝕜 A x f = f x := (rfl)

end Eval

section UnitizationExt

variable {X R A : Type*} [TopologicalSpace X] [Nonempty X] [CommSemiring R] [StarRing R]
  [TopologicalSpace A] [NonUnitalSemiring A] [IsTopologicalSemiring A] [StarRing A]
  [ContinuousStar A] [Module R A] [ContinuousConstSMul R A] [SMulCommClass R A A]
  [IsScalarTower R A A] [StarModule R A]

/-- Two elements of the unitization of `C₀(X, A)`, for a nonempty space `X`, are equal when their
evaluations at every point of `X` agree. -/
theorem unitization_ext {x y : Unitization R C₀(X, A)}
    (h : ∀ t : X, Unitization.starMap (evalNonUnitalStarAlgHom R A t) x =
      Unitization.starMap (evalNonUnitalStarAlgHom R A t) y) :
    x = y := by
  refine Unitization.ext ?_ (ext fun t ↦ ?_)
  · simpa using congrArg (fun a ↦ a.fst) (h (Classical.arbitrary X))
  · simpa using congrArg (fun a ↦ a.snd) (h t)

/-- Two matrices over the unitization of `C₀(X, A)`, for a nonempty space `X`, are equal when their
evaluations at every point of `X` agree. -/
theorem matrix_unitization_ext {m n : Type*} {M N : Matrix m n (Unitization R C₀(X, A))}
    (h : ∀ t : X, M.map (Unitization.starMap (evalNonUnitalStarAlgHom R A t)) =
      N.map (Unitization.starMap (evalNonUnitalStarAlgHom R A t))) :
    M = N :=
  Matrix.ext fun i j ↦ unitization_ext fun t ↦ congr_fun₂ (h t) i j

end UnitizationExt

section Postcomp

variable (X : Type*) {𝕜 A B : Type*} [TopologicalSpace X] [Monoid 𝕜]
variable [TopologicalSpace A] [NonUnitalNonAssocSemiring A] [IsTopologicalSemiring A]
  [DistribMulAction 𝕜 A] [ContinuousConstSMul 𝕜 A] [StarAddMonoid A] [ContinuousStar A]
variable [TopologicalSpace B] [NonUnitalNonAssocSemiring B] [IsTopologicalSemiring B]
  [DistribMulAction 𝕜 B] [ContinuousConstSMul 𝕜 B] [StarAddMonoid B] [ContinuousStar B]

/-- Postcomposition with a continuous `φ : A →⋆ₙₐ[𝕜] B` as a non-unital `⋆`-algebra homomorphism
`C₀(X, A) →⋆ₙₐ[𝕜] C₀(X, B)`. Vanishing at infinity is preserved because `φ 0 = 0` and `φ` is
continuous at `0`. -/
def compLeftNonUnitalStarAlgHom (φ : A →⋆ₙₐ[𝕜] B) (hφ : Continuous φ) :
    C₀(X, A) →⋆ₙₐ[𝕜] C₀(X, B) where
  toFun f :=
    { toFun x := φ (f x)
      continuous_toFun := hφ.comp f.continuous
      zero_at_infty' := by
        simpa only [map_zero, Function.comp_def] using (hφ.tendsto (0 : A)).comp (zero_at_infty f) }
  map_smul' r f := ext fun x => map_smul φ r (f x)
  map_zero' := ext fun _ => map_zero φ
  map_add' f g := ext fun x => map_add φ (f x) (g x)
  map_mul' f g := ext fun x => map_mul φ (f x) (g x)
  map_star' f := ext fun x => map_star φ (f x)

@[simp]
theorem compLeftNonUnitalStarAlgHom_apply (φ : A →⋆ₙₐ[𝕜] B) (hφ : Continuous φ) (f : C₀(X, A))
    (x : X) : compLeftNonUnitalStarAlgHom X φ hφ f x = φ (f x) := (rfl)

@[simp] theorem compLeftNonUnitalStarAlgHom_id :
    compLeftNonUnitalStarAlgHom X (.id 𝕜 A) continuous_id = .id 𝕜 C₀(X, A) :=
  NonUnitalStarAlgHom.ext fun _ => ext fun _ => rfl

theorem compLeftNonUnitalStarAlgHom_comp {C : Type*} [TopologicalSpace C]
    [NonUnitalNonAssocSemiring C] [IsTopologicalSemiring C] [DistribMulAction 𝕜 C]
    [ContinuousConstSMul 𝕜 C] [StarAddMonoid C] [ContinuousStar C]
    (φ : A →⋆ₙₐ[𝕜] B) (ψ : B →⋆ₙₐ[𝕜] C) (hφ : Continuous φ) (hψ : Continuous ψ) :
    compLeftNonUnitalStarAlgHom X (ψ.comp φ) (hψ.comp hφ) =
      (compLeftNonUnitalStarAlgHom X ψ hψ).comp (compLeftNonUnitalStarAlgHom X φ hφ) :=
  NonUnitalStarAlgHom.ext fun _ => ext fun _ => rfl

end Postcomp

section ExtendZero

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [R1Space Y] {e : X → Y}
variable (𝕜 A : Type*) [Monoid 𝕜] [TopologicalSpace A] [NonUnitalNonAssocSemiring A]
  [IsTopologicalSemiring A] [DistribMulAction 𝕜 A] [ContinuousConstSMul 𝕜 A]
  [StarAddMonoid A] [ContinuousStar A]

/-- Extension by `0` outside `Set.range e` along an open embedding `e : X → Y` into an `R₁` space
`Y`, bundled as a non-unital `⋆`-algebra homomorphism `C₀(X, A) →⋆ₙₐ[𝕜] C₀(Y, A)`. -/
noncomputable def extendZeroNonUnitalStarAlgHom (he : IsOpenEmbedding e) :
    C₀(X, A) →⋆ₙₐ[𝕜] C₀(Y, A) where
  toFun := extendZero he
  map_smul' := extendZero_smul he
  map_zero' := extendZero_zero he
  map_add' := extendZero_add he
  map_mul' := extendZero_mul he
  map_star' := extendZero_star he

@[simp] theorem coe_extendZeroNonUnitalStarAlgHom (he : IsOpenEmbedding e) :
    ⇑(extendZeroNonUnitalStarAlgHom 𝕜 A he) = extendZero he := (rfl)

/-- Extending by zero along the identity open embedding `id` is the identity `⋆`-homomorphism on
`C₀(X, A)`. -/
@[simp] theorem extendZeroNonUnitalStarAlgHom_id [R1Space X] :
    extendZeroNonUnitalStarAlgHom 𝕜 A (Topology.IsOpenEmbedding.id (X := X)) = .id 𝕜 C₀(X, A) :=
  NonUnitalStarAlgHom.ext extendZero_id

/-- Extending by zero along a composite open embedding `e₂ ∘ e₁` equals the composite of the
bundled zero-extension `⋆`-homomorphisms along `e₁` and `e₂`. -/
theorem extendZeroNonUnitalStarAlgHom_comp {Z : Type*} [TopologicalSpace Z] [R1Space Z]
    {e₁ : X → Y} {e₂ : Y → Z} (he₂ : IsOpenEmbedding e₂) (he₁ : IsOpenEmbedding e₁) :
    extendZeroNonUnitalStarAlgHom 𝕜 A (he₂.comp he₁) =
      (extendZeroNonUnitalStarAlgHom 𝕜 A he₂).comp (extendZeroNonUnitalStarAlgHom 𝕜 A he₁) :=
  NonUnitalStarAlgHom.ext (extendZero_comp he₂ he₁)

end ExtendZero

section ExtendZeroPostcomp

variable {X Y 𝕜 A B : Type*} [TopologicalSpace X] [TopologicalSpace Y] [R1Space Y] {e : X → Y}
  [Monoid 𝕜] [TopologicalSpace A] [NonUnitalNonAssocSemiring A] [IsTopologicalSemiring A]
  [DistribMulAction 𝕜 A] [ContinuousConstSMul 𝕜 A] [StarAddMonoid A] [ContinuousStar A]
  [TopologicalSpace B] [NonUnitalNonAssocSemiring B] [IsTopologicalSemiring B]
  [DistribMulAction 𝕜 B] [ContinuousConstSMul 𝕜 B] [StarAddMonoid B] [ContinuousStar B]

/-- Postcomposition with a continuous `⋆`-homomorphism `φ : A →⋆ₙₐ[𝕜] B` commutes with extension
by zero along an open embedding `e : X → Y`. -/
theorem compLeftNonUnitalStarAlgHom_comp_extendZeroNonUnitalStarAlgHom
    (he : IsOpenEmbedding e) (φ : A →⋆ₙₐ[𝕜] B) (hφ : Continuous φ) :
    (compLeftNonUnitalStarAlgHom Y φ hφ).comp (extendZeroNonUnitalStarAlgHom 𝕜 A he) =
      (extendZeroNonUnitalStarAlgHom 𝕜 B he).comp (compLeftNonUnitalStarAlgHom X φ hφ) := by
  ext f : 1
  exact eq_of_apply_eq_of_zero_on_compl_range e (fun x => by simp)
    (fun y hy => by simp [hy]) (fun y hy => by simp [hy])

end ExtendZeroPostcomp

section ZeroOnComplRangeSubalgebra

variable {X Y S A : Type*} [TopologicalSpace Y] {e : X → Y}
variable [CommSemiring S] [NonUnitalNonAssocSemiring A] [TopologicalSpace A]
  [IsTopologicalSemiring A] [StarAddMonoid A] [ContinuousStar A] [Module S A]
  [ContinuousConstSMul S A]

variable (S A) in
/-- The non-unital `⋆`-subalgebra `{g : C₀(Y, A) | ∀ y ∉ Set.range e, g y = 0}` of functions
vanishing outside `Set.range e`. -/
def zeroOnComplRangeSubalgebra (e : X → Y) : NonUnitalStarSubalgebra S C₀(Y, A) where
  carrier := {g : C₀(Y, A) | ∀ y ∉ range e, g y = 0}
  mul_mem' {f g} hf hg y hy := by simp [hf y hy, hg y hy]
  add_mem' {f g} hf hg y hy := by simp [hf y hy, hg y hy]
  zero_mem' _ _ := rfl
  smul_mem' c {f} hf y hy := by simp [hf y hy]
  star_mem' {f} hf y hy := by simp [hf y hy]

/-- Membership in `zeroOnComplRangeSubalgebra S A e` means vanishing outside `Set.range e`. -/
@[simp]
theorem mem_zeroOnComplRangeSubalgebra {g : C₀(Y, A)} :
    g ∈ zeroOnComplRangeSubalgebra S A e ↔ ∀ y ∉ range e, g y = 0 := Iff.rfl

/-- The underlying set of `zeroOnComplRangeSubalgebra S A e` is
`{g : C₀(Y, A) | ∀ y ∉ Set.range e, g y = 0}`. -/
@[simp, norm_cast]
theorem coe_zeroOnComplRangeSubalgebra :
    (zeroOnComplRangeSubalgebra S A e : Set C₀(Y, A)) =
      {g : C₀(Y, A) | ∀ y ∉ range e, g y = 0} := (rfl)

variable (S A) in
/-- Extension by zero along an open embedding `e : X → Y` into an `R₁` space `Y` is a
`⋆`-algebra isomorphism from `C₀(X, A)` onto `zeroOnComplRangeSubalgebra S A e`, with inverse
given by `restrictOfZeroOnComplRange`. -/
noncomputable def extendZeroStarAlgEquiv [TopologicalSpace X] [R1Space Y]
    (he : IsOpenEmbedding e) :
    C₀(X, A) ≃⋆ₐ[S] zeroOnComplRangeSubalgebra S A e where
  toFun f := ⟨extendZero he f, fun _ hy => extendZero_apply_of_notMem_range he f hy⟩
  invFun g := restrictOfZeroOnComplRange he.isInducing g.val g.property
  left_inv f := restrictOfZeroOnComplRange_extendZero he f
  right_inv g := Subtype.ext (extendZero_restrictOfZeroOnComplRange he g.val g.property)
  map_mul' f₁ f₂ := Subtype.ext (extendZero_mul he f₁ f₂)
  map_add' f₁ f₂ := Subtype.ext (extendZero_add he f₁ f₂)
  map_smul' c f := Subtype.ext (extendZero_smul he c f)
  map_star' f := Subtype.ext (extendZero_star he f)

@[simp]
theorem coe_extendZeroStarAlgEquiv_apply [TopologicalSpace X] [R1Space Y]
    (he : IsOpenEmbedding e) (f : C₀(X, A)) :
    ((extendZeroStarAlgEquiv S A he f : zeroOnComplRangeSubalgebra S A e) : C₀(Y, A)) =
      extendZero he f := (rfl)

@[simp]
theorem extendZeroStarAlgEquiv_symm_apply [TopologicalSpace X] [R1Space Y]
    (he : IsOpenEmbedding e) (g : zeroOnComplRangeSubalgebra S A e) (x : X) :
    (extendZeroStarAlgEquiv S A he).symm g x = (g : C₀(Y, A)) (e x) :=
  restrictOfZeroOnComplRange_apply he.isInducing g.val g.property x

/-- `extendZeroStarAlgEquiv` is an isometry. -/
theorem isometry_extendZeroStarAlgEquiv [TopologicalSpace X] [R1Space Y] {E : Type*}
    [NonUnitalNonAssocSemiring E] [PseudoMetricSpace E] [IsTopologicalSemiring E]
    [StarAddMonoid E] [ContinuousStar E] [Module S E] [ContinuousConstSMul S E]
    (he : IsOpenEmbedding e) :
    Isometry (extendZeroStarAlgEquiv S E he) :=
  Isometry.of_dist_eq fun f g => by
    rw [Subtype.dist_eq, coe_extendZeroStarAlgEquiv_apply, coe_extendZeroStarAlgEquiv_apply]
    exact (isometry_extendZero (β := E) he).dist_eq f g

/-- `(extendZeroStarAlgEquiv S E he).symm` is an isometry. -/
theorem isometry_extendZeroStarAlgEquiv_symm [TopologicalSpace X] [R1Space Y] {E : Type*}
    [NonUnitalNonAssocSemiring E] [PseudoMetricSpace E] [IsTopologicalSemiring E]
    [StarAddMonoid E] [ContinuousStar E] [Module S E] [ContinuousConstSMul S E]
    (he : IsOpenEmbedding e) :
    Isometry (extendZeroStarAlgEquiv S E he).symm :=
  (isometry_extendZeroStarAlgEquiv he).right_inv (extendZeroStarAlgEquiv S E he).apply_symm_apply

/-- `extendZeroStarAlgEquiv` preserves the supremum norm. -/
theorem norm_extendZeroStarAlgEquiv [TopologicalSpace X] [R1Space Y] {E : Type*}
    [NonUnitalSeminormedRing E] [StarAddMonoid E] [ContinuousStar E] [Module S E]
    [ContinuousConstSMul S E] (he : IsOpenEmbedding e) (f : C₀(X, E)) :
    ‖(extendZeroStarAlgEquiv S E he f : C₀(Y, E))‖ = ‖f‖ :=
  norm_extendZero he f

/-- `(extendZeroStarAlgEquiv S E he).symm` preserves the ambient supremum norm. -/
@[simp]
theorem norm_extendZeroStarAlgEquiv_symm [TopologicalSpace X] [R1Space Y] {E : Type*}
    [NonUnitalSeminormedRing E] [StarAddMonoid E] [ContinuousStar E] [Module S E]
    [ContinuousConstSMul S E] (he : IsOpenEmbedding e) (g : zeroOnComplRangeSubalgebra S E e) :
    ‖(extendZeroStarAlgEquiv S E he).symm g‖ = ‖(g : C₀(Y, E))‖ :=
  norm_restrictOfZeroOnComplRange he.isInducing g.val g.property

end ZeroOnComplRangeSubalgebra

section Uncurry

variable (S X Y B : Type*) [TopologicalSpace X] [TopologicalSpace Y] [Monoid S]
  [NonUnitalNormedRing B] [StarAddMonoid B] [NormedStarGroup B] [DistribMulAction S B]
  [ContinuousConstSMul S B]

/-- **`C₀(X, C₀(Y, B)) ≅ C₀(X × Y, B)`**: uncurrying `ZeroAtInftyContinuousMap.uncurry` as a star
isomorphism. -/
def uncurryStarAlgEquiv : C₀(X, C₀(Y, B)) ≃⋆ₐ[S] C₀(X × Y, B) where
  toFun := uncurry
  invFun := curry
  left_inv := curry_uncurry
  right_inv := uncurry_curry
  map_add' _ _ := by ext; simp
  map_mul' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  map_star' _ := by ext; simp

variable {S X Y B}

@[simp] theorem uncurryStarAlgEquiv_apply (F : C₀(X, C₀(Y, B))) (p : X × Y) :
    uncurryStarAlgEquiv S X Y B F p = F p.1 p.2 :=
  uncurry_apply F p

@[simp] theorem uncurryStarAlgEquiv_symm_apply_apply (G : C₀(X × Y, B)) (x : X) (y : Y) :
    (uncurryStarAlgEquiv S X Y B).symm G x y = G (x, y) :=
  curry_apply_apply G x y

theorem isometry_uncurryStarAlgEquiv : Isometry (uncurryStarAlgEquiv S X Y B) :=
  AddMonoidHomClass.isometry_of_norm (uncurryStarAlgEquiv S X Y B) norm_uncurry

variable (S X Y B) in
/-- **`C₀(X, C₀(Y, B)) ≅ C₀(Y, C₀(X, B))`**: exchanging the two variables, as a star isomorphism. -/
noncomputable def flipStarAlgEquiv : C₀(X, C₀(Y, B)) ≃⋆ₐ[S] C₀(Y, C₀(X, B)) :=
  (uncurryStarAlgEquiv S X Y B).trans <|
    (congrLeftStarAlgEquiv S B (Homeomorph.prodComm X Y)).trans (uncurryStarAlgEquiv S Y X B).symm

@[simp] theorem flipStarAlgEquiv_apply_apply (F : C₀(X, C₀(Y, B))) (y : Y) (x : X) :
    flipStarAlgEquiv S X Y B F y x = F x y := by
  simp [flipStarAlgEquiv]

@[simp] theorem flipStarAlgEquiv_symm :
    (flipStarAlgEquiv S X Y B).symm = flipStarAlgEquiv S Y X B :=
  StarAlgEquiv.ext fun F ↦ StarAlgEquiv.symm_apply_eq _ |>.2 <| by ext; simp

/-- Exchanging the two variables twice gives back the function. -/
@[simp] theorem flipStarAlgEquiv_flipStarAlgEquiv (F : C₀(X, C₀(Y, B))) :
    flipStarAlgEquiv S Y X B (flipStarAlgEquiv S X Y B F) = F := by
  ext; simp

theorem isometry_flipStarAlgEquiv : Isometry (flipStarAlgEquiv S X Y B) :=
  AddMonoidHomClass.isometry_of_norm _ fun F ↦ by
    rw [← norm_uncurry (flipStarAlgEquiv S X Y B F), ← norm_uncurry F,
      ← norm_congrLeftStarAlgEquiv (R := S) (Homeomorph.prodComm X Y) (uncurry F)]
    congr 1
    ext p
    simp

end Uncurry

end ZeroAtInftyContinuousMap

namespace ContinuousMap

section RestrictOfRangeComplSingleton

variable {X Y S A E : Type*} [TopologicalSpace Y] [CompactSpace Y]

section EvalKer

variable [CommSemiring S] [NonUnitalNonAssocSemiring A] [TopologicalSpace A]
  [IsTopologicalSemiring A] [StarAddMonoid A] [ContinuousStar A] [Module S A]
  [ContinuousConstSMul S A] {e : X → Y} {y₀ : Y}

variable (S A) in
/-- On a compact space `Y`, if `e : X → Y` omits only `y₀`, then the continuous functions
vanishing at `y₀` are `⋆`-isomorphic, through `liftZeroAtInftyStarAlgEquiv`, to the functions in
`C₀(Y, A)` vanishing outside `Set.range e`. -/
noncomputable def evalKerStarAlgEquivZeroOnComplRange (hcompl : ∀ y, y ∉ Set.range e ↔ y = y₀) :
    evalKerSubalgebra S A y₀ ≃⋆ₐ[S] ZeroAtInftyContinuousMap.zeroOnComplRangeSubalgebra S A e where
  toFun F :=
    ⟨liftZeroAtInftyStarAlgEquiv S Y A F.val, fun y hy => by
      simpa [(hcompl y).mp hy] using mem_evalKerSubalgebra.mp F.property⟩
  invFun g :=
    ⟨(liftZeroAtInftyStarAlgEquiv S Y A).symm g.val, mem_evalKerSubalgebra.mpr <| by
      simpa using g.property y₀ ((hcompl y₀).mpr rfl)⟩
  left_inv F := Subtype.ext ((liftZeroAtInftyStarAlgEquiv S Y A).left_inv F.val)
  right_inv g := Subtype.ext ((liftZeroAtInftyStarAlgEquiv S Y A).right_inv g.val)
  map_mul' F₁ F₂ := Subtype.ext (map_mul (liftZeroAtInftyStarAlgEquiv S Y A) F₁.val F₂.val)
  map_add' F₁ F₂ := Subtype.ext (map_add (liftZeroAtInftyStarAlgEquiv S Y A) F₁.val F₂.val)
  map_smul' c F := Subtype.ext (map_smul (liftZeroAtInftyStarAlgEquiv S Y A) c F.val)
  map_star' F := Subtype.ext (map_star (liftZeroAtInftyStarAlgEquiv S Y A) F.val)

@[simp]
theorem coe_evalKerStarAlgEquivZeroOnComplRange_apply
    (hcompl : ∀ y, y ∉ Set.range e ↔ y = y₀) (F : evalKerSubalgebra S A y₀) :
    (evalKerStarAlgEquivZeroOnComplRange S A hcompl F : C₀(Y, A)) =
      liftZeroAtInftyStarAlgEquiv S Y A F.val := (rfl)

@[simp]
theorem coe_evalKerStarAlgEquivZeroOnComplRange_symm_apply
    (hcompl : ∀ y, y ∉ Set.range e ↔ y = y₀)
    (g : ZeroAtInftyContinuousMap.zeroOnComplRangeSubalgebra S A e) :
    ((evalKerStarAlgEquivZeroOnComplRange S A hcompl).symm g : C(Y, A)) =
      (liftZeroAtInftyStarAlgEquiv S Y A).symm g := (rfl)

end EvalKer

/-- `evalKerStarAlgEquivZeroOnComplRange` is an isometry. -/
theorem isometry_evalKerStarAlgEquivZeroOnComplRange [CommSemiring S]
    [NonUnitalNonAssocSemiring E] [PseudoMetricSpace E] [IsTopologicalSemiring E]
    [StarAddMonoid E] [ContinuousStar E] [Module S E] [ContinuousConstSMul S E]
    {e : X → Y} {y₀ : Y} (hcompl : ∀ y, y ∉ Set.range e ↔ y = y₀) :
    Isometry (evalKerStarAlgEquivZeroOnComplRange S E hcompl) :=
  Isometry.of_dist_eq fun F G => by
    simp [Subtype.dist_eq, isometry_liftZeroAtInfty.dist_eq]

variable [TopologicalSpace X] [R1Space Y]

variable (S A) in
/-- Restriction along an open embedding `e : X → Y` into a compact `R₁` space omitting only `y₀`
is a `⋆`-algebra isomorphism from `evalKerSubalgebra S A y₀` onto `C₀(X, A)`, with inverse given by
extension by zero. -/
noncomputable def restrictStarAlgEquivOfRangeComplSingleton [CommSemiring S]
    [NonUnitalNonAssocSemiring A] [TopologicalSpace A] [IsTopologicalSemiring A]
    [StarAddMonoid A] [ContinuousStar A] [Module S A] [ContinuousConstSMul S A]
    {e : X → Y} {y₀ : Y} (he : IsOpenEmbedding e) (hcompl : ∀ y, y ∉ Set.range e ↔ y = y₀) :
    evalKerSubalgebra S A y₀ ≃⋆ₐ[S] C₀(X, A) :=
  (evalKerStarAlgEquivZeroOnComplRange S A hcompl).trans
    (ZeroAtInftyContinuousMap.extendZeroStarAlgEquiv S A he).symm

@[simp]
theorem restrictStarAlgEquivOfRangeComplSingleton_apply [CommSemiring S]
    [NonUnitalNonAssocSemiring A] [TopologicalSpace A] [IsTopologicalSemiring A]
    [StarAddMonoid A] [ContinuousStar A] [Module S A] [ContinuousConstSMul S A]
    {e : X → Y} {y₀ : Y} (he : IsOpenEmbedding e) (hcompl : ∀ y, y ∉ Set.range e ↔ y = y₀)
    (F : evalKerSubalgebra S A y₀) (x : X) :
    restrictStarAlgEquivOfRangeComplSingleton S A he hcompl F x = F.val (e x) := by
  simp [restrictStarAlgEquivOfRangeComplSingleton]

@[simp]
theorem coe_restrictStarAlgEquivOfRangeComplSingleton_symm_apply [CommSemiring S]
    [NonUnitalNonAssocSemiring A] [TopologicalSpace A] [IsTopologicalSemiring A]
    [StarAddMonoid A] [ContinuousStar A] [Module S A] [ContinuousConstSMul S A]
    {e : X → Y} {y₀ : Y} (he : IsOpenEmbedding e) (hcompl : ∀ y, y ∉ Set.range e ↔ y = y₀)
    (g : C₀(X, A)) :
    ((restrictStarAlgEquivOfRangeComplSingleton S A he hcompl).symm g : C(Y, A)) =
      (ZeroAtInftyContinuousMap.extendZero he g).toContinuousMap := by
  simp [restrictStarAlgEquivOfRangeComplSingleton]

/-- Extending `restrictStarAlgEquivOfRangeComplSingleton S A he hcompl F` by zero recovers `F`. -/
@[simp]
theorem toContinuousMap_extendZero_restrictStarAlgEquivOfRangeComplSingleton [CommSemiring S]
    [NonUnitalNonAssocSemiring A] [TopologicalSpace A] [IsTopologicalSemiring A]
    [StarAddMonoid A] [ContinuousStar A] [Module S A] [ContinuousConstSMul S A]
    {e : X → Y} {y₀ : Y} (he : IsOpenEmbedding e) (hcompl : ∀ y, y ∉ Set.range e ↔ y = y₀)
    (F : evalKerSubalgebra S A y₀) :
    (ZeroAtInftyContinuousMap.extendZero he
      (restrictStarAlgEquivOfRangeComplSingleton S A he hcompl F)).toContinuousMap = F.val := by
  rw [← coe_restrictStarAlgEquivOfRangeComplSingleton_symm_apply (S := S) he hcompl,
    StarAlgEquiv.symm_apply_apply]

/-- `restrictStarAlgEquivOfRangeComplSingleton` preserves the supremum distance between
`evalKerSubalgebra S A y₀` and `C₀(X, A)`, and is therefore an isometry. -/
theorem isometry_restrictStarAlgEquivOfRangeComplSingleton [CommSemiring S]
    [NonUnitalNonAssocSemiring A] [PseudoMetricSpace A] [IsTopologicalSemiring A]
    [StarAddMonoid A] [ContinuousStar A] [Module S A] [ContinuousConstSMul S A]
    {e : X → Y} {y₀ : Y} (he : IsOpenEmbedding e) (hcompl : ∀ y, y ∉ Set.range e ↔ y = y₀) :
    Isometry (restrictStarAlgEquivOfRangeComplSingleton S A he hcompl) := by
  rw [restrictStarAlgEquivOfRangeComplSingleton, StarAlgEquiv.coe_trans]
  exact (ZeroAtInftyContinuousMap.isometry_extendZeroStarAlgEquiv_symm he).comp
    (isometry_evalKerStarAlgEquivZeroOnComplRange hcompl)

/-- `restrictStarAlgEquivOfRangeComplSingleton` preserves the ambient supremum norm `‖F.val‖` from
`evalKerSubalgebra S E y₀` to `C₀(X, E)`. -/
theorem norm_restrictStarAlgEquivOfRangeComplSingleton [CommSemiring S]
    [NonUnitalSeminormedRing E] [StarAddMonoid E] [ContinuousStar E] [Module S E]
    [ContinuousConstSMul S E] {e : X → Y} {y₀ : Y} (he : IsOpenEmbedding e)
    (hcompl : ∀ y, y ∉ Set.range e ↔ y = y₀) (F : evalKerSubalgebra S E y₀) :
    ‖restrictStarAlgEquivOfRangeComplSingleton S E he hcompl F‖ = ‖F.val‖ := by
  simpa [Subtype.dist_eq] using
    (isometry_restrictStarAlgEquivOfRangeComplSingleton (S := S) he hcompl).dist_eq F 0

end RestrictOfRangeComplSingleton

end ContinuousMap
