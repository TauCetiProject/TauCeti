/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Star
public import TauCeti.Topology.ContinuousMap.Ideals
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
* `ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom`: evaluation `C₀(X, A) →⋆ₙₐ[𝕜] A` at `x : X`.
* `ZeroAtInftyContinuousMap.compLeftNonUnitalStarAlgHom`: postcomposition
  `C₀(X, A) →⋆ₙₐ[𝕜] C₀(X, B)` with a continuous `φ : A →⋆ₙₐ[𝕜] B`.
* `ZeroAtInftyContinuousMap.zeroOnComplRangeSubalgebra` and
  `ZeroAtInftyContinuousMap.extendByZeroStarAlgEquiv`: for an open embedding `e : X → Y` into an
  `R₁` space `Y`, the non-unital `⋆`-subalgebra of `C₀(Y, A)` vanishing outside `Set.range e` and
  the `⋆`-algebra isomorphism `C₀(X, A) ≃⋆ₐ[S] zeroOnComplRangeSubalgebra S A e`.
* `ContinuousMap.restrictStarAlgEquivOfRangeComplSingleton`: `⋆`-algebra isomorphism
  `evalKerSubalgebra S A y₀ ≃⋆ₐ[S] C₀(X, A)` for a compact `R₁` space `Y` and an open embedding
  `e : X → Y` omitting only `y₀`, obtained by composing with `liftZeroAtInftyStarAlgEquiv`.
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

section ExtendByZero

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [R1Space Y] {e : X → Y}
variable (𝕜 A : Type*) [Monoid 𝕜] [TopologicalSpace A] [NonUnitalNonAssocSemiring A]
  [IsTopologicalSemiring A] [DistribMulAction 𝕜 A] [ContinuousConstSMul 𝕜 A]
  [StarAddMonoid A] [ContinuousStar A]

/-- Extension by `0` outside `Set.range e` along an open embedding `e : X → Y` into an `R₁` space
`Y`, bundled as a non-unital `⋆`-algebra homomorphism `C₀(X, A) →⋆ₙₐ[𝕜] C₀(Y, A)`. -/
noncomputable def extendByZeroNonUnitalStarAlgHom (he : IsOpenEmbedding e) :
    C₀(X, A) →⋆ₙₐ[𝕜] C₀(Y, A) where
  toFun := extendByZero he
  map_smul' := extendByZero_smul he
  map_zero' := extendByZero_zero he
  map_add' := extendByZero_add he
  map_mul' := extendByZero_mul he
  map_star' := extendByZero_star he

@[simp] theorem coe_extendByZeroNonUnitalStarAlgHom (he : IsOpenEmbedding e) :
    ⇑(extendByZeroNonUnitalStarAlgHom 𝕜 A he) = extendByZero he := (rfl)

/-- Extending by zero along the identity open embedding `id` is the identity `⋆`-homomorphism on
`C₀(X, A)`. -/
@[simp] theorem extendByZeroNonUnitalStarAlgHom_id [R1Space X] :
    extendByZeroNonUnitalStarAlgHom 𝕜 A (Topology.IsOpenEmbedding.id (X := X)) = .id 𝕜 C₀(X, A) :=
  NonUnitalStarAlgHom.ext extendByZero_id

/-- Extending by zero along a composite open embedding `e₂ ∘ e₁` equals the composite of the
bundled zero-extension `⋆`-homomorphisms along `e₁` and `e₂`. -/
theorem extendByZeroNonUnitalStarAlgHom_comp {Z : Type*} [TopologicalSpace Z] [R1Space Z]
    {e₁ : X → Y} {e₂ : Y → Z} (he₂ : IsOpenEmbedding e₂) (he₁ : IsOpenEmbedding e₁) :
    extendByZeroNonUnitalStarAlgHom 𝕜 A (he₂.comp he₁) =
      (extendByZeroNonUnitalStarAlgHom 𝕜 A he₂).comp (extendByZeroNonUnitalStarAlgHom 𝕜 A he₁) :=
  NonUnitalStarAlgHom.ext (extendByZero_comp he₂ he₁)

end ExtendByZero

section ExtendByZeroPostcomp

variable {X Y 𝕜 A B : Type*} [TopologicalSpace X] [TopologicalSpace Y] [R1Space Y] {e : X → Y}
  [Monoid 𝕜] [TopologicalSpace A] [NonUnitalNonAssocSemiring A] [IsTopologicalSemiring A]
  [DistribMulAction 𝕜 A] [ContinuousConstSMul 𝕜 A] [StarAddMonoid A] [ContinuousStar A]
  [TopologicalSpace B] [NonUnitalNonAssocSemiring B] [IsTopologicalSemiring B]
  [DistribMulAction 𝕜 B] [ContinuousConstSMul 𝕜 B] [StarAddMonoid B] [ContinuousStar B]

/-- Postcomposition with a continuous `⋆`-homomorphism `φ : A →⋆ₙₐ[𝕜] B` commutes with extension
by zero along an open embedding `e : X → Y`. -/
theorem compLeftNonUnitalStarAlgHom_comp_extendByZeroNonUnitalStarAlgHom
    (he : IsOpenEmbedding e) (φ : A →⋆ₙₐ[𝕜] B) (hφ : Continuous φ) :
    (compLeftNonUnitalStarAlgHom Y φ hφ).comp (extendByZeroNonUnitalStarAlgHom 𝕜 A he) =
      (extendByZeroNonUnitalStarAlgHom 𝕜 B he).comp (compLeftNonUnitalStarAlgHom X φ hφ) := by
  ext f : 1
  exact eq_of_apply_eq_of_zero_on_compl_range e (fun x => by simp)
    (fun y hy => by simp [hy]) (fun y hy => by simp [hy])

end ExtendByZeroPostcomp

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
noncomputable def extendByZeroStarAlgEquiv [TopologicalSpace X] [R1Space Y]
    (he : IsOpenEmbedding e) :
    C₀(X, A) ≃⋆ₐ[S] zeroOnComplRangeSubalgebra S A e where
  toFun f := ⟨extendByZero he f, fun _ hy => extendByZero_apply_of_notMem he f hy⟩
  invFun g := restrictOfZeroOnComplRange he.isInducing g.val g.property
  left_inv f := restrictOfZeroOnComplRange_extendByZero he f
  right_inv g := Subtype.ext (extendByZero_restrictOfZeroOnComplRange he g.val g.property)
  map_mul' f₁ f₂ := Subtype.ext (extendByZero_mul he f₁ f₂)
  map_add' f₁ f₂ := Subtype.ext (extendByZero_add he f₁ f₂)
  map_smul' c f := Subtype.ext (extendByZero_smul he c f)
  map_star' f := Subtype.ext (extendByZero_star he f)

@[simp]
theorem coe_extendByZeroStarAlgEquiv_apply [TopologicalSpace X] [R1Space Y]
    (he : IsOpenEmbedding e) (f : C₀(X, A)) :
    ((extendByZeroStarAlgEquiv S A he f : zeroOnComplRangeSubalgebra S A e) : C₀(Y, A)) =
      extendByZero he f := (rfl)

@[simp]
theorem extendByZeroStarAlgEquiv_symm_apply [TopologicalSpace X] [R1Space Y]
    (he : IsOpenEmbedding e) (g : zeroOnComplRangeSubalgebra S A e) (x : X) :
    (extendByZeroStarAlgEquiv S A he).symm g x = (g : C₀(Y, A)) (e x) :=
  restrictOfZeroOnComplRange_apply he.isInducing g.val g.property x

/-- `extendByZeroStarAlgEquiv` is an isometry. -/
theorem isometry_extendByZeroStarAlgEquiv [TopologicalSpace X] [R1Space Y] {E : Type*}
    [NonUnitalNonAssocSemiring E] [PseudoMetricSpace E] [IsTopologicalSemiring E]
    [StarAddMonoid E] [ContinuousStar E] [Module S E] [ContinuousConstSMul S E]
    (he : IsOpenEmbedding e) :
    Isometry (extendByZeroStarAlgEquiv S E he) :=
  Isometry.of_dist_eq fun f g => by
    rw [Subtype.dist_eq]
    exact (isometry_extendByZero (β := E) he).dist_eq f g

/-- `(extendByZeroStarAlgEquiv S E he).symm` is an isometry. -/
theorem isometry_extendByZeroStarAlgEquiv_symm [TopologicalSpace X] [R1Space Y] {E : Type*}
    [NonUnitalNonAssocSemiring E] [PseudoMetricSpace E] [IsTopologicalSemiring E]
    [StarAddMonoid E] [ContinuousStar E] [Module S E] [ContinuousConstSMul S E]
    (he : IsOpenEmbedding e) :
    Isometry (extendByZeroStarAlgEquiv S E he).symm :=
  isometry_restrictOfZeroOnComplRange (β := E) he.isInducing

/-- `extendByZeroStarAlgEquiv` preserves the supremum norm. -/
theorem norm_extendByZeroStarAlgEquiv [TopologicalSpace X] [R1Space Y] {E : Type*}
    [NonUnitalSeminormedRing E] [StarAddMonoid E] [ContinuousStar E] [Module S E]
    [ContinuousConstSMul S E] (he : IsOpenEmbedding e) (f : C₀(X, E)) :
    ‖(extendByZeroStarAlgEquiv S E he f : C₀(Y, E))‖ = ‖f‖ :=
  norm_extendByZero he f

/-- `(extendByZeroStarAlgEquiv S E he).symm` preserves the ambient supremum norm. -/
@[simp]
theorem norm_extendByZeroStarAlgEquiv_symm [TopologicalSpace X] [R1Space Y] {E : Type*}
    [NonUnitalSeminormedRing E] [StarAddMonoid E] [ContinuousStar E] [Module S E]
    [ContinuousConstSMul S E] (he : IsOpenEmbedding e) (g : zeroOnComplRangeSubalgebra S E e) :
    ‖(extendByZeroStarAlgEquiv S E he).symm g‖ = ‖(g : C₀(Y, E))‖ :=
  norm_restrictOfZeroOnComplRange he.isInducing g.val g.property

end ZeroOnComplRangeSubalgebra

end ZeroAtInftyContinuousMap

namespace ContinuousMap

section RestrictOfRangeComplSingleton

variable {X Y S A E : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y] [R1Space Y]

variable (S A) in
/-- Restriction along an open embedding `e : X → Y` into a compact `R₁` space omitting only `y₀`
is a `⋆`-algebra isomorphism from `evalKerSubalgebra S A y₀` onto `C₀(X, A)`, with inverse given by
extension by zero. -/
noncomputable def restrictStarAlgEquivOfRangeComplSingleton [CommSemiring S]
    [NonUnitalNonAssocSemiring A] [TopologicalSpace A] [IsTopologicalSemiring A]
    [StarAddMonoid A] [ContinuousStar A] [Module S A] [ContinuousConstSMul S A]
    {e : X → Y} {y₀ : Y} (he : IsOpenEmbedding e) (hcompl : ∀ y, y ∉ Set.range e ↔ y = y₀) :
    evalKerSubalgebra S A y₀ ≃⋆ₐ[S] C₀(X, A) :=
  let toZeroOnCompl :
      evalKerSubalgebra S A y₀ ≃⋆ₐ[S] ZeroAtInftyContinuousMap.zeroOnComplRangeSubalgebra S A e :=
    { toFun F :=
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
      map_star' F := Subtype.ext (map_star (liftZeroAtInftyStarAlgEquiv S Y A) F.val) }
  toZeroOnCompl.trans (ZeroAtInftyContinuousMap.extendByZeroStarAlgEquiv S A he).symm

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
      (ZeroAtInftyContinuousMap.extendByZero he g).toContinuousMap := by
  simp [restrictStarAlgEquivOfRangeComplSingleton]

/-- `restrictStarAlgEquivOfRangeComplSingleton` preserves the ambient supremum norm `‖F.val‖` from
`evalKerSubalgebra S E y₀` to `C₀(X, E)`. -/
theorem norm_restrictStarAlgEquivOfRangeComplSingleton [CommSemiring S]
    [NonUnitalSeminormedRing E] [StarAddMonoid E] [ContinuousStar E] [Module S E]
    [ContinuousConstSMul S E] {e : X → Y} {y₀ : Y} (he : IsOpenEmbedding e)
    (hcompl : ∀ y, y ∉ Set.range e ↔ y = y₀) (F : evalKerSubalgebra S E y₀) :
    ‖restrictStarAlgEquivOfRangeComplSingleton S E he hcompl F‖ = ‖F.val‖ := by
  simp [restrictStarAlgEquivOfRangeComplSingleton]

/-- `restrictStarAlgEquivOfRangeComplSingleton` preserves the supremum distance between
`evalKerSubalgebra S A y₀` and `C₀(X, A)`, and is therefore an isometry. -/
theorem isometry_restrictStarAlgEquivOfRangeComplSingleton [CommSemiring S]
    [NonUnitalNonAssocSemiring A] [PseudoMetricSpace A] [IsTopologicalSemiring A]
    [StarAddMonoid A] [ContinuousStar A] [Module S A] [ContinuousConstSMul S A]
    {e : X → Y} {y₀ : Y} (he : IsOpenEmbedding e) (hcompl : ∀ y, y ∉ Set.range e ↔ y = y₀) :
    Isometry (restrictStarAlgEquivOfRangeComplSingleton S A he hcompl) :=
  (ZeroAtInftyContinuousMap.isometry_extendByZeroStarAlgEquiv_symm he).comp <|
    Isometry.of_dist_eq fun F G => by
      simp [Subtype.dist_eq, isometry_liftZeroAtInfty.dist_eq]

end RestrictOfRangeComplSingleton

end ContinuousMap
