/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Continuous.TopRep
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
public import TauCeti.Topology.Algebra.Group.Quotient.Section

/-!
# Coinduced topological representations and evaluation at the identity

Given a continuous group homomorphism `φ : J →ₜ* H` and a continuous `J`-representation `π` on
`V`, Mathlib defines the coinduced representation `π.coind φ` on `π.coindV φ ≤ C(H, V)`, the
submodule of continuous functions `f : H → V` satisfying `f (φ j * h) = π j (f h)`, with `H`
acting by right translation `(h • f) x = f (x * h)`.

This file builds the functorial API for `ContRepresentation.coind` and packages it in `TopRep`:

* `ContRepresentation.coindEvalOne` and `TopRep.coindEvalOne`: evaluation at `1 : H` as a
  continuous `J`-intertwining map `(π.coind φ).restrict φ →ⁱL π` (equivariance is the
  membership condition at `h = 1`).
* `ContRepresentation.coindMap`: postcomposition along a `J`-intertwining map, preserving
  identities, composition, and `coindEvalOne`.
* `ContRepresentation.coindSection` and `ContRepresentation.coindEvalOne_surjective_of_section`:
  when the action of `J` on `V` is jointly continuous and `φ` admits a continuous equivariant
  section `w : C(H, J)` with `w (φ j * h) = j * w h` and `w 1 = 1` (for instance, from a
  continuous section of `H → H ⧸ J` for a subgroup `J ≤ H`), `v ↦ (h ↦ π (w h) v)` is a
  continuous linear right inverse to `coindEvalOne`, so `coindEvalOne` is surjective.
* `ContRepresentation.coindEvalOneEquiv` and `TopRep.coindIdIso`: when `φ = id` and the action is
  jointly continuous, `coindEvalOne` is an isomorphism onto `π` with inverse
  `v ↦ (h ↦ π h v)`.
* `TopRep.coind` and `TopRep.coindFunctor`: coinduction as a functor `TopRep k J ⥤ TopRep k H`.
-/

public section

open CategoryTheory

namespace ContRepresentation

section Basic

variable {R J H V W U : Type*}
  [Ring R] [TopologicalSpace R]
  [Group J] [TopologicalSpace J]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [AddCommGroup V] [Module R V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul R V]
  [AddCommGroup W] [Module R W] [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul R W]
  [AddCommGroup U] [Module R U] [TopologicalSpace U] [IsTopologicalAddGroup U] [ContinuousSMul R U]

/-- Evaluation at `1 : H` as a continuous `J`-intertwining map from the restriction along
`φ : J →ₜ* H` of the coinduced representation `π.coind φ` to `π`. -/
@[expose]
def coindEvalOne (φ : J →ₜ* H) (π : ContRepresentation R J V) :
    (π.coind φ).restrict (φ : J →* H) →ⁱL π where
  toContinuousLinearMap :=
    { toFun f := f.val 1
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      cont := (continuous_eval_const 1).comp continuous_subtypeVal }
  isIntertwining' j := by
    ext f
    simpa [one_mul, mul_one] using f.property j 1

/-- Evaluation at `1` sends `f ∈ π.coindV φ` to `f.val 1`. -/
@[simp]
theorem coindEvalOne_apply (φ : J →ₜ* H) (π : ContRepresentation R J V) (f : π.coindV φ) :
    coindEvalOne φ π f = f.val 1 :=
  (rfl)

/-- Postcomposition along a continuous `J`-intertwining map `f : π₁ →ⁱL π₂` induces a
continuous `H`-intertwining map `π₁.coind φ →ⁱL π₂.coind φ`. -/
@[expose]
def coindMap (φ : J →ₜ* H)
    {π₁ : ContRepresentation R J V} {π₂ : ContRepresentation R J W}
    (f : π₁ →ⁱL π₂) : π₁.coind φ →ⁱL π₂.coind φ where
  toContinuousLinearMap :=
    { toFun g := ⟨(f : ContinuousMap V W).comp g.val, fun j h ↦ by
        simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, g.property j h,
          f.isIntertwining]⟩
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp
      cont := ((ContinuousMap.continuous_postcomp (f : ContinuousMap V W)).comp
        continuous_subtypeVal).subtype_mk _ }
  isIntertwining' _ := by ext; simp

/-- Postcomposition on coinduced modules acts pointwise on the underlying continuous functions. -/
@[simp]
theorem coindMap_apply_val_apply (φ : J →ₜ* H)
    {π₁ : ContRepresentation R J V} {π₂ : ContRepresentation R J W}
    (f : π₁ →ⁱL π₂) (g : π₁.coindV φ) (h : H) :
    (coindMap φ f g).val h = f (g.val h) :=
  (rfl)

/-- Postcomposition along the identity intertwining map is the identity. -/
@[simp]
theorem coindMap_id (φ : J →ₜ* H) (π : ContRepresentation R J V) :
    coindMap φ (ContIntertwiningMap.id (π₁ := π)) = ContIntertwiningMap.id := by
  ext g h
  rfl

/-- Postcomposition preserves composition of continuous intertwining maps. -/
theorem coindMap_comp (φ : J →ₜ* H) {π₁ : ContRepresentation R J V}
    {π₂ : ContRepresentation R J W} {π₃ : ContRepresentation R J U}
    (f : π₂ →ⁱL π₃) (g : π₁ →ⁱL π₂) :
    coindMap φ (f.comp g) = (coindMap φ f).comp (coindMap φ g) := by
  ext x h
  rfl

/-- Naturality of `coindEvalOne` with respect to maps on the coefficient representation. -/
theorem comp_coindEvalOne (φ : J →ₜ* H) {π₁ : ContRepresentation R J V}
    {π₂ : ContRepresentation R J W} (f : π₁ →ⁱL π₂) :
    f.comp (coindEvalOne φ π₁) =
      (coindEvalOne φ π₂).comp ((coindMap φ f).restrict (φ : J →* H)) := by
  ext x
  rfl

end Basic

section SectionAndEquiv

variable {R J H V : Type*}
  [Ring R] [TopologicalSpace R]
  [Group J] [TopologicalSpace J]
  [Group H] [TopologicalSpace H]
  [AddCommGroup V] [Module R V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul R V]

/-- Given a jointly continuous `J`-action on `V` and a continuous `J`-equivariant map `w : C(H, J)`
with `w (φ j * h) = j * w h`, sending `v : V` to `h ↦ π (w h) v` defines a continuous `R`-linear
map into `π.coindV φ`. When `w 1 = 1`, this is a right inverse to `coindEvalOne`. -/
@[expose]
def coindSection (φ : J →ₜ* H) (π : ContRepresentation R J V)
    (hπ : Continuous fun p : J × V ↦ π p.1 p.2)
    (w : C(H, J)) (hw : ∀ (j : J) (h : H), w (φ j * h) = j * w h) :
    V →L[R] π.coindV φ where
  toFun v :=
    ⟨⟨fun h ↦ π (w h) v,
        hπ.comp ((w.continuous.comp continuous_id).prodMk continuous_const)⟩,
      fun j h ↦ by simp [hw j h]⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  cont := by
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    exact hπ.comp ((w.continuous.comp continuous_snd).prodMk continuous_fst)

/-- Pointwise evaluation of `coindSection`. -/
@[simp]
theorem coindSection_apply_val_apply (φ : J →ₜ* H) (π : ContRepresentation R J V)
    (hπ : Continuous fun p : J × V ↦ π p.1 p.2)
    (w : C(H, J)) (hw : ∀ (j : J) (h : H), w (φ j * h) = j * w h) (v : V) (h : H) :
    (coindSection φ π hπ w hw v).val h = π (w h) v :=
  (rfl)

variable [IsTopologicalGroup H]

/-- If `w 1 = 1`, then `coindSection` is a right inverse to `coindEvalOne`. -/
theorem coindEvalOne_comp_coindSection (φ : J →ₜ* H) (π : ContRepresentation R J V)
    (hπ : Continuous fun p : J × V ↦ π p.1 p.2)
    (w : C(H, J)) (hw : ∀ (j : J) (h : H), w (φ j * h) = j * w h) (hw1 : w 1 = 1) :
    (coindEvalOne φ π).toContinuousLinearMap.comp (coindSection φ π hπ w hw) =
      ContinuousLinearMap.id R V := by
  ext v
  simp [ContIntertwiningMap.toContinuousLinearMap_apply, hw1]

/-- For a continuous homomorphism `φ : J →ₜ* H` admitting a normalized continuous
`J`-equivariant map `w : C(H, J)` and a jointly continuous `J`-representation `π`, evaluation at
`1` is surjective. -/
theorem coindEvalOne_surjective_of_section (φ : J →ₜ* H) (π : ContRepresentation R J V)
    (hπ : Continuous fun p : J × V ↦ π p.1 p.2)
    (w : C(H, J)) (hw : ∀ (j : J) (h : H), w (φ j * h) = j * w h) (hw1 : w 1 = 1) :
    Function.Surjective (coindEvalOne φ π) := fun v ↦
  ⟨coindSection φ π hπ w hw v, by simp [hw1]⟩

/-- For a subgroup `J ≤ H` whose quotient `H → H ⧸ J` admits a continuous section and a
jointly continuous `J`-representation `π`, evaluation at `1` is surjective. -/
theorem coindEvalOne_surjective_of_quotientSection (J : Subgroup H)
    (π : ContRepresentation R J V) (hπ : Continuous fun p : J × V ↦ π p.1 p.2)
    (s : H ⧸ J → H) (hs : Continuous s)
    (hsec : ∀ x : H ⧸ J, (QuotientGroup.mk (s x) : H ⧸ J) = x) :
    Function.Surjective
      (coindEvalOne (TauCeti.ContinuousMonoidHom.subgroupSubtype J) π) := by
  obtain ⟨w, -, hw, -, -, hwm, -, hw1⟩ :=
    J.exists_continuous_rightCosetFactorization_of_section s hs hsec
  exact coindEvalOne_surjective_of_section (TauCeti.ContinuousMonoidHom.subgroupSubtype J) π hπ
    ⟨w, hw⟩ hwm hw1

variable [IsTopologicalGroup J]

/-- For `φ = id` on `J` and a jointly continuous `J`-action on `V`, evaluation at `1` is an
equivalence `(π.coind (ContinuousMonoidHom.id J)).Equiv π`, with inverse
`v ↦ (j ↦ π j v)`. -/
@[expose]
def coindEvalOneEquiv (π : ContRepresentation R J V)
    (hπ : Continuous fun p : J × V ↦ π p.1 p.2) :
    (π.coind (ContinuousMonoidHom.id J)).Equiv π where
  toContinuousLinearMap := (coindEvalOne (ContinuousMonoidHom.id J) π).toContinuousLinearMap
  invFun := coindSection (ContinuousMonoidHom.id J) π hπ (ContinuousMap.id J)
    (fun _ _ ↦ rfl : ∀ j h : J,
      ContinuousMap.id J (ContinuousMonoidHom.id J j * h) = j * ContinuousMap.id J h)
  left_inv f := Subtype.ext <| ContinuousMap.ext fun j ↦ by
    have h1 : (coindEvalOne (ContinuousMonoidHom.id J) π).toContinuousLinearMap f = f.val 1 := rfl
    have h2 : (coindSection (ContinuousMonoidHom.id J) π hπ (ContinuousMap.id J)
        (fun _ _ ↦ rfl : ∀ j h : J,
          ContinuousMap.id J (ContinuousMonoidHom.id J j * h) = j * ContinuousMap.id J h)
        (f.val 1)).val j = π j (f.val 1) := rfl
    simpa [h1, h2, mul_one] using (f.property j 1).symm
  right_inv v :=
    DFunLike.congr_fun
      (coindEvalOne_comp_coindSection (ContinuousMonoidHom.id J) π hπ (ContinuousMap.id J)
        (fun _ _ ↦ rfl) rfl) v
  continuous_invFun :=
    (coindSection (ContinuousMonoidHom.id J) π hπ (ContinuousMap.id J)
      (fun _ _ ↦ rfl)).continuous
  isIntertwining' := (coindEvalOne (ContinuousMonoidHom.id J) π).isIntertwining'

/-- The forward map of `coindEvalOneEquiv` is evaluation at `1`. -/
@[simp]
theorem coindEvalOneEquiv_apply (π : ContRepresentation R J V)
    (hπ : Continuous fun p : J × V ↦ π p.1 p.2) (f : π.coindV (ContinuousMonoidHom.id J)) :
    coindEvalOneEquiv π hπ f = f.val 1 :=
  (rfl)

/-- The inverse of `coindEvalOneEquiv` sends `v` to the orbit map `j ↦ π j v`. -/
@[simp]
theorem coindEvalOneEquiv_symm_apply_val_apply (π : ContRepresentation R J V)
    (hπ : Continuous fun p : J × V ↦ π p.1 p.2) (v : V) (j : J) :
    ((coindEvalOneEquiv π hπ).symm v).val j = π j v :=
  (rfl)

/-- The intertwining map underlying `coindEvalOneEquiv` is `coindEvalOne`. -/
theorem coindEvalOneEquiv_toContIntertwiningMap (π : ContRepresentation R J V)
    (hπ : Continuous fun p : J × V ↦ π p.1 p.2) :
    (coindEvalOneEquiv π hπ).toContIntertwiningMap =
      coindEvalOne (ContinuousMonoidHom.id J) π :=
  rfl

end SectionAndEquiv

end ContRepresentation

namespace TopRep

universe u v' v w

section Coind

variable {k : Type u} [Ring k] [TopologicalSpace k]
  {J : Type v'} [Group J] [TopologicalSpace J]
  {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- The coinduced topological representation `TopRep.of (X.ρ.coind φ)` along a continuous group
homomorphism `φ : J →ₜ* H`. -/
abbrev coind (φ : J →ₜ* H) (X : TopRep.{w} k J) : TopRep.{max v w} k H :=
  of (X.ρ.coind φ)

variable (k) in
/-- Coinduction along a continuous group homomorphism `φ : J →ₜ* H` as a functor
`TopRep.{w} k J ⥤ TopRep.{max v w} k H`. -/
@[expose]
def coindFunctor (φ : J →ₜ* H) : TopRep.{w} k J ⥤ TopRep.{max v w} k H where
  obj X := coind φ X
  map f := ofHom (ContRepresentation.coindMap φ f.hom)
  map_id X := hom_ext (ContRepresentation.coindMap_id φ X.ρ)
  map_comp f g := hom_ext (ContRepresentation.coindMap_comp φ g.hom f.hom)

/-- The object part of `TopRep.coindFunctor` is `TopRep.coind`. -/
@[simp]
theorem coindFunctor_obj (φ : J →ₜ* H) (X : TopRep.{w} k J) :
    (coindFunctor k φ).obj X = coind φ X :=
  (rfl)

/-- The morphism part of `TopRep.coindFunctor` is `ContRepresentation.coindMap`. -/
theorem coindFunctor_map_hom (φ : J →ₜ* H) {X Y : TopRep.{w} k J} (f : X ⟶ Y) :
    ((coindFunctor k φ).map f).hom = ContRepresentation.coindMap φ f.hom :=
  (rfl)

/-- Evaluation at `1 : H` as a morphism `res φ (coind φ X) ⟶ X` in `TopRep k J`, when `X.V`
already lies in the universe `max v w` of `C(H, X.V)`. -/
@[expose]
def coindEvalOne (φ : J →ₜ* H) (X : TopRep.{max v w} k J) :
    res (φ : J →* H) (coind φ X) ⟶ X :=
  ofHom (X.ρ.coindEvalOne φ)

/-- The underlying intertwining map of `TopRep.coindEvalOne` is
`ContRepresentation.coindEvalOne`. -/
@[simp]
theorem coindEvalOne_hom (φ : J →ₜ* H) (X : TopRep.{max v w} k J) :
    (coindEvalOne φ X).hom = X.ρ.coindEvalOne φ :=
  (rfl)

/-- `TopRep.coindEvalOne` evaluates a coinduced function at `1`. -/
theorem coindEvalOne_apply (φ : J →ₜ* H) (X : TopRep.{max v w} k J) (f : X.ρ.coindV φ) :
    coindEvalOne φ X f = f.val 1 :=
  (rfl)

/-- Naturality of `TopRep.coindEvalOne` with respect to morphisms of `J`-representations. -/
theorem res_coindFunctor_map_comp_coindEvalOne (φ : J →ₜ* H) {X Y : TopRep.{max v w} k J}
    (f : X ⟶ Y) :
    (resFunctor (φ : J →* H)).map ((coindFunctor k φ).map f) ≫ coindEvalOne φ Y =
      coindEvalOne φ X ≫ f :=
  hom_ext (ContRepresentation.comp_coindEvalOne φ f.hom).symm

/-- For `φ = id` on `J` and a jointly continuous action on `X`, coinduction is isomorphic to `X`
via evaluation at `1`. -/
@[expose]
def coindIdIso [IsTopologicalGroup J] (X : TopRep.{max v' w} k J)
    (hX : Continuous fun p : J × X.V ↦ X.ρ p.1 p.2) :
    coind (ContinuousMonoidHom.id J) X ≅ X where
  hom := coindEvalOne (ContinuousMonoidHom.id J) X
  inv := ofHom (ContRepresentation.coindEvalOneEquiv X.ρ hX).symm.toContIntertwiningMap
  hom_inv_id := by
    ext f j
    exact (ContRepresentation.coindEvalOneEquiv X.ρ hX).left_inv f
      |> fun h ↦ congrArg (fun g ↦ g.val j) h
  inv_hom_id := by
    ext x
    exact (ContRepresentation.coindEvalOneEquiv X.ρ hX).right_inv x

/-- The forward morphism of `TopRep.coindIdIso` is evaluation at `1`. -/
@[simp]
theorem coindIdIso_hom [IsTopologicalGroup J] (X : TopRep.{max v' w} k J)
    (hX : Continuous fun p : J × X.V ↦ X.ρ p.1 p.2) :
    (coindIdIso X hX).hom = coindEvalOne (ContinuousMonoidHom.id J) X :=
  (rfl)

end Coind

end TopRep
