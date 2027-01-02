/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Topology.Algebra.Group.UCB.Basic
public import TauCeti.Topology.ContinuousMap.Bounded.Compactification

/-!
# Semigroup compactifications attached to `m`-admissible algebras of functions

Let `M` be a semigroup with a topology in which multiplication is separately continuous, and let
`A` be a closed star subalgebra of `M →ᵇ ℂ`. This file extends the multiplication of `M` to the
compactification `A.Compactification`, the character space of `A`. For `f ∈ A`, the product of two
points `p`, `q` is given by

`(p * q) f = p (x ↦ q (y ↦ f (x * y)))`,

where points are regarded as characters of `A`. The formula makes sense when `A` contains the
translates `y ↦ f (x * y)` of its elements and the inner functions `x ↦ q (y ↦ f (x * y))`. Such
algebras are called *`m`-admissible*, following Berglund, Junghenn and Milnes.

The product is associative and extends that of `M`. It is continuous in the left variable, and
continuous in the right variable when the left variable comes from `M`. The compactification is
universal among the continuous homomorphisms from a monoid `M` to compact Hausdorff monoids with
separately continuous multiplication along which continuous functions pull back to elements of `A`.
The algebras of almost periodic and of weakly almost periodic functions on a group give its Bohr
compactification and its weakly almost periodic compactification.

## Main definitions

* `StarSubalgebra.IsMAdmissible A`: the algebra `A` is translation-invariant and contains the
  functions `x ↦ q (y ↦ f (x * y))`.
* `StarSubalgebra.Compactification.introversion q`: the introversion operator of `q`, which is the
  homomorphism `f ↦ (x ↦ q (y ↦ f (x * y)))` from `A` to itself.
* The instances `Semigroup A.Compactification` and, for a monoid `M`, `Monoid A.Compactification`.
* `StarSubalgebra.toCompactificationHom A`: the canonical continuous homomorphism from `M`.
* `StarSubalgebra.Compactification.liftHom`: the universal property for homomorphisms.

## Main results

* `StarSubalgebra.Compactification.mul_apply`: the formula for the product.
* `StarSubalgebra.Compactification.continuous_mul_const` and
  `StarSubalgebra.Compactification.continuous_toCompactification_mul`: one-sided continuity.
* `StarSubalgebra.Compactification.lift_mul`: the universal property for semigroups, that the
  extension of a multiplicative map is multiplicative.
* `StarSubalgebra.IsMAdmissible.of_compactSpace`: on a compact semigroup, every closed algebra
  invariant under translations on both sides is `m`-admissible.
* `StarSubalgebra.isMAdmissible_top_of_discreteTopology`: on a discrete semigroup, the algebra of
  all bounded functions is `m`-admissible. This gives the semigroup structure on the Stone–Čech
  compactification.

## References

* J. F. Berglund, H. D. Junghenn, P. Milnes, *Analysis on Semigroups*, Wiley 1989.
-/

public section

noncomputable section

open Function
open scoped BoundedContinuousFunction

namespace StarSubalgebra

section Introversion

variable {X : Type*} [TopologicalSpace X] {A : StarSubalgebra ℂ (X →ᵇ ℂ)}
  [IsClosed (A : Set (X →ᵇ ℂ))]

/-- The homomorphism `f ↦ (x ↦ q (L x f))` from `A` to itself, for a family `L` of endomorphisms
of `A` such that these functions belong to `A`. -/
private def Compactification.introversionAux (L : X → A →⋆ₐ[ℂ] A) (q : A.Compactification)
    (h : ∀ f : A, ∃ g : A, ∀ x, (g : X →ᵇ ℂ) x = q (L x f)) : A →⋆ₐ[ℂ] A where
  toFun f := (h f).choose
  map_one' := by ext x; exact ((h 1).choose_spec x).trans (by simp)
  map_mul' f g := by
    ext x
    exact ((h (f * g)).choose_spec x).trans (by simp [(h f).choose_spec x, (h g).choose_spec x])
  map_zero' := by ext x; exact ((h 0).choose_spec x).trans (by simp)
  map_add' f g := by
    ext x
    exact ((h (f + g)).choose_spec x).trans (by simp [(h f).choose_spec x, (h g).choose_spec x])
  commutes' c := by
    ext x
    exact ((h _).choose_spec x).trans (by simp [AlgHomClass.commutes])
  map_star' f := by
    ext x
    exact ((h (star f)).choose_spec x).trans (by simp [(h f).choose_spec x, map_star])

private theorem Compactification.introversionAux_apply (L : X → A →⋆ₐ[ℂ] A)
    (q : A.Compactification) (h : ∀ f : A, ∃ g : A, ∀ x, (g : X →ᵇ ℂ) x = q (L x f)) (f : A)
    (x : X) : (introversionAux L q h f : X →ᵇ ℂ) x = q (L x f) :=
  (h f).choose_spec x

end Introversion

section Mul

variable {M : Type*} [TopologicalSpace M]

/-- An algebra `A` of bounded continuous functions on `M` is *`m`-admissible* if, for every
`f ∈ A`, it contains the translates `y ↦ f (a + y)`, and the function `x ↦ q (y ↦ f (x + y))` for
every point `q` of the compactification attached to `A`, regarded as a character of `A`. -/
class IsAddMAdmissible [Add M] [SeparatelyContinuousAdd M] (A : StarSubalgebra ℂ (M →ᵇ ℂ)) :
    Prop where
  /-- The algebra contains the translates `y ↦ f (a + y)` of its elements. -/
  compContinuous_addLeft_mem {f : M →ᵇ ℂ} (hf : f ∈ A) (a : M) :
    f.compContinuous (ContinuousMap.addLeft a) ∈ A
  /-- The algebra contains the functions `x ↦ q (y ↦ f (x + y))`. -/
  exists_forall_apply_eq (f : A) (q : A.Compactification) :
    ∃ g : A, ∀ x, (g : M →ᵇ ℂ) x = q ⟨_, compContinuous_addLeft_mem f.property x⟩

/-- An algebra `A` of bounded continuous functions on `M` is *`m`-admissible* if, for every
`f ∈ A`, it contains the translates `y ↦ f (a * y)`, and the function `x ↦ q (y ↦ f (x * y))` for
every point `q` of the compactification attached to `A`, regarded as a character of `A`. -/
@[to_additive IsAddMAdmissible]
class IsMAdmissible [Mul M] [SeparatelyContinuousMul M] (A : StarSubalgebra ℂ (M →ᵇ ℂ)) :
    Prop where
  /-- The algebra contains the translates `y ↦ f (a * y)` of its elements. -/
  compContinuous_mulLeft_mem {f : M →ᵇ ℂ} (hf : f ∈ A) (a : M) :
    f.compContinuous (ContinuousMap.mulLeft a) ∈ A
  /-- The algebra contains the functions `x ↦ q (y ↦ f (x * y))`. -/
  exists_forall_apply_eq (f : A) (q : A.Compactification) :
    ∃ g : A, ∀ x, (g : M →ᵇ ℂ) x = q ⟨_, compContinuous_mulLeft_mem f.property x⟩

variable [Mul M] [SeparatelyContinuousMul M] (A : StarSubalgebra ℂ (M →ᵇ ℂ))

/-- Left translation `f ↦ (y ↦ f (a * y))` on an `m`-admissible algebra, as a star algebra
homomorphism. -/
@[to_additive /-- Left translation `f ↦ (y ↦ f (a + y))` on an `m`-admissible algebra, as a
star algebra homomorphism. -/]
def compMulLeft [A.IsMAdmissible] (a : M) : A →⋆ₐ[ℂ] A where
  toFun f := ⟨_, IsMAdmissible.compContinuous_mulLeft_mem f.property a⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

@[to_additive (attr := simp)]
theorem compMulLeft_apply [A.IsMAdmissible] (a : M) (f : A) (x : M) :
    (A.compMulLeft a f : M →ᵇ ℂ) x = (f : M →ᵇ ℂ) (a * x) :=
  (rfl)

@[to_additive]
theorem coe_compMulLeft [A.IsMAdmissible] (a : M) (f : A) :
    (A.compMulLeft a f : M →ᵇ ℂ) = f.val.compContinuous (ContinuousMap.mulLeft a) :=
  (rfl)

variable [IsClosed (A : Set (M →ᵇ ℂ))]

/-- Every algebra of continuous functions on a compact semigroup that is invariant under
translations on both sides is `m`-admissible. -/
@[to_additive /-- Every algebra of continuous functions on a compact additive semigroup that is
invariant under translations on both sides is `m`-admissible. -/]
theorem IsMAdmissible.of_compactSpace {A : StarSubalgebra ℂ (M →ᵇ ℂ)}
    [IsClosed (A : Set (M →ᵇ ℂ))] [CompactSpace M]
    (hl : ∀ f ∈ A, ∀ a, f.compContinuous (ContinuousMap.mulLeft a) ∈ A)
    (hr : ∀ f ∈ A, ∀ a, f.compContinuous (ContinuousMap.mulRight a) ∈ A) : A.IsMAdmissible where
  compContinuous_mulLeft_mem hf a := hl _ hf a
  exists_forall_apply_eq f q := by
    obtain ⟨b, rfl⟩ := A.surjective_toCompactification q
    exact ⟨⟨_, hr f f.property b⟩, fun x ↦ by simp⟩

namespace Compactification

variable {A} [A.IsMAdmissible]

/-- The (left) introversion operator determined by a point `q` of the compactification attached to
an `m`-admissible algebra `A`, regarded as a character of `A`: the homomorphism
`f ↦ (x ↦ q (y ↦ f (x * y)))` from `A` to itself. -/
@[to_additive addIntroversion /-- The (left) introversion operator determined by a point `q` of the
compactification attached to an `m`-admissible algebra `A`, regarded as a character of `A`: the
homomorphism `f ↦ (x ↦ q (y ↦ f (x + y)))` from `A` to itself. -/]
def introversion (q : A.Compactification) : A →⋆ₐ[ℂ] A :=
  introversionAux A.compMulLeft q fun f ↦ IsMAdmissible.exists_forall_apply_eq f q

@[to_additive (attr := simp) addIntroversion_apply]
theorem introversion_apply (q : A.Compactification) (f : A) (x : M) :
    (introversion q f : M →ᵇ ℂ) x = q (A.compMulLeft x f) :=
  introversionAux_apply _ _ _ f x

/-- The product of two points of the compactification attached to an `m`-admissible algebra. It is
determined by `StarSubalgebra.Compactification.mul_apply`. -/
@[to_additive /-- The sum of two points of the compactification attached to an `m`-admissible
algebra. It is determined by `StarSubalgebra.Compactification.add_apply`. -/]
instance : Mul A.Compactification where
  mul p q := A.compactificationHomeomorphCharacterSpace.symm
    (WeakDual.CharacterSpace.compContinuousMap (introversion q)
      (A.compactificationHomeomorphCharacterSpace p))

/-- The product of the compactification: `(p * q) f = p (x ↦ q (y ↦ f (x * y)))` for `f ∈ A`. -/
@[to_additive (attr := simp) /-- The sum of the compactification:
`(p + q) f = p (x ↦ q (y ↦ f (x + y)))` for `f ∈ A`. -/]
theorem mul_apply (p q : A.Compactification) (f : A) : (p * q) f = p (introversion q f) :=
  (A.compactificationHomeomorphCharacterSpace_symm_apply _ f).trans
    (A.compactificationHomeomorphCharacterSpace_apply p (introversion q f))

end Compactification

/-- The multiplication of the compactification extends the multiplication of `M`. -/
@[to_additive (attr := simp) /-- The addition of the compactification extends the addition of
`M`. -/]
theorem toCompactification_mul [A.IsMAdmissible] (x y : M) :
    A.toCompactification (x * y) = A.toCompactification x * A.toCompactification y := by
  ext f
  simp

namespace Compactification

variable {A} [A.IsMAdmissible]

/-- The multiplication of the compactification is continuous in the left variable. -/
@[to_additive /-- The addition of the compactification is continuous in the left variable. -/]
protected theorem continuous_mul_const (q : A.Compactification) : Continuous (· * q) :=
  continuous_iff.2 fun f ↦ by simpa using continuous_eval_const (introversion q f)

/-- Left multiplication by an element of `M` is continuous on the compactification. -/
@[to_additive /-- Left addition of an element of `M` is continuous on the compactification. -/]
theorem continuous_toCompactification_mul (a : M) :
    Continuous fun q : A.Compactification ↦ A.toCompactification a * q :=
  continuous_iff.2 fun f ↦ by simpa using continuous_eval_const (A.compMulLeft a f)

/-- The extension to the compactification of a multiplicative continuous map to a compact Hausdorff
semigroup with separately continuous multiplication is multiplicative. -/
@[to_additive /-- The extension to the compactification of an additive continuous map to a compact
Hausdorff additive semigroup with separately continuous addition is additive. -/]
theorem lift_mul {N : Type*} [Mul N] [TopologicalSpace N] [CompactSpace N] [T2Space N]
    [SeparatelyContinuousMul N] {φ : C(M, N)} (hφ : ∀ x y, φ (x * y) = φ x * φ y)
    (h : ∀ F : C(N, ℂ), (BoundedContinuousFunction.mkOfCompact F).compContinuous φ ∈ A)
    (p q : A.Compactification) : lift φ h (p * q) = lift φ h p * lift φ h q := by
  have hc := (lift φ h).continuous
  -- Both sides are continuous in `q` when `p` comes from `M`, and in `p` for every `q`.
  have hM (x : M) (q : A.Compactification) :
      lift φ h (A.toCompactification x * q) = φ x * lift φ h q :=
    congrFun (hom_ext (hc.comp (continuous_toCompactification_mul x))
      ((continuous_const_mul (φ x)).comp hc) fun y ↦ by simp [← toCompactification_mul, hφ]) q
  exact congrFun (hom_ext (hc.comp (Compactification.continuous_mul_const q))
    ((continuous_mul_const (lift φ h q)).comp hc) fun x ↦ by simp [hM]) p

end Compactification

variable {A} in
/-- A compact semigroup is its own compactification, for every `m`-admissible algebra that separates
its points: the canonical homomorphism is an isomorphism of topological semigroups. -/
@[to_additive /-- A compact additive semigroup is its own compactification, for every `m`-admissible
algebra that separates its points: the canonical homomorphism is an isomorphism of topological
additive semigroups. -/]
def compactificationContinuousMulEquiv [A.IsMAdmissible] [CompactSpace M]
    (hA : Injective A.toCompactification) : M ≃ₜ* A.Compactification where
  __ := (isHomeomorph_toCompactification hA).homeomorph
  map_mul' := A.toCompactification_mul

@[to_additive (attr := simp)]
theorem coe_compactificationContinuousMulEquiv [A.IsMAdmissible] [CompactSpace M]
    (hA : Injective A.toCompactification) :
    ⇑(compactificationContinuousMulEquiv hA) = A.toCompactification :=
  (rfl)

variable {A} in
/-- An `m`-admissible algebra is invariant under right translations. -/
@[to_additive /-- An `m`-admissible algebra is invariant under right translations. -/]
theorem IsMAdmissible.compContinuous_mulRight_mem [A.IsMAdmissible] {f : M →ᵇ ℂ} (hf : f ∈ A)
    (b : M) : f.compContinuous (ContinuousMap.mulRight b) ∈ A := by
  convert (Compactification.introversion (A.toCompactification b) ⟨f, hf⟩).property
  ext x
  simp

/-- On a discrete semigroup, the algebra of all bounded functions is `m`-admissible. This gives the
semigroup structure on the Stone–Čech compactification. -/
@[to_additive isAddMAdmissible_top_of_discreteTopology /-- On a discrete additive semigroup, the
algebra of all bounded functions is `m`-admissible. This gives the additive semigroup structure on
the Stone–Čech compactification. -/]
instance isMAdmissible_top_of_discreteTopology [DiscreteTopology M] :
    (⊤ : StarSubalgebra ℂ (M →ᵇ ℂ)).IsMAdmissible where
  compContinuous_mulLeft_mem _ _ := StarSubalgebra.mem_top
  exists_forall_apply_eq f q :=
    let L (x : M) : (⊤ : StarSubalgebra ℂ (M →ᵇ ℂ)) :=
      ⟨f.val.compContinuous (.mulLeft x), StarSubalgebra.mem_top⟩
    have hL (x : M) : ‖q (L x)‖ ≤ ‖f‖ := (NonUnitalAlgHom.norm_apply_le_self q (L x)).trans <|
      (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun y ↦ f.val.norm_coe_le_norm (x * y)
    ⟨⟨.ofNormedAddCommGroup (fun x ↦ q (L x)) continuous_of_discreteTopology ‖f‖ hL,
      StarSubalgebra.mem_top⟩, fun _ ↦ rfl⟩

/-- On a compact semigroup, the algebra of all continuous functions is `m`-admissible. -/
@[to_additive isAddMAdmissible_top_of_compactSpace /-- On a compact additive semigroup, the algebra
of all continuous functions is `m`-admissible. -/]
instance isMAdmissible_top_of_compactSpace [CompactSpace M] :
    (⊤ : StarSubalgebra ℂ (M →ᵇ ℂ)).IsMAdmissible :=
  .of_compactSpace (fun _ _ _ ↦ StarSubalgebra.mem_top) fun _ _ _ ↦ StarSubalgebra.mem_top

end Mul

section Semigroup

variable {M : Type*} [TopologicalSpace M] [Semigroup M] [SeparatelyContinuousMul M]
  {A : StarSubalgebra ℂ (M →ᵇ ℂ)} [A.IsMAdmissible]

@[to_additive]
theorem compMulLeft_mul_apply (a b : M) (f : A) :
    A.compMulLeft (a * b) f = A.compMulLeft b (A.compMulLeft a f) :=
  Subtype.ext <| BoundedContinuousFunction.ext fun x ↦ by simp [mul_assoc]

namespace Compactification

variable [IsClosed (A : Set (M →ᵇ ℂ))]

@[to_additive addIntroversion_compAddLeft]
theorem introversion_compMulLeft (q : A.Compactification) (a : M) (f : A) :
    introversion q (A.compMulLeft a f) = A.compMulLeft a (introversion q f) :=
  Subtype.ext <| BoundedContinuousFunction.ext fun x ↦ by simp [compMulLeft_mul_apply]

@[to_additive addIntroversion_add_apply]
theorem introversion_mul_apply (p q : A.Compactification) (f : A) :
    introversion (p * q) f = introversion p (introversion q f) :=
  Subtype.ext <| BoundedContinuousFunction.ext fun x ↦ by simp [introversion_compMulLeft]

@[to_additive]
instance : Semigroup A.Compactification where
  mul_assoc p q r := by ext f; simp [introversion_mul_apply]

end Compactification

end Semigroup

section One

variable {M : Type*} [TopologicalSpace M] [One M] (A : StarSubalgebra ℂ (M →ᵇ ℂ))
  [IsClosed (A : Set (M →ᵇ ℂ))]

@[to_additive]
instance : One A.Compactification := ⟨A.toCompactification 1⟩

@[to_additive (attr := simp)]
theorem toCompactification_one : A.toCompactification 1 = 1 := (rfl)

@[to_additive (attr := simp)]
theorem Compactification.one_apply (f : A) : (1 : A.Compactification) f = (f : M →ᵇ ℂ) 1 :=
  A.toCompactification_apply 1 f

end One

section Monoid

variable {M : Type*} [TopologicalSpace M] [Monoid M] [SeparatelyContinuousMul M]
  (A : StarSubalgebra ℂ (M →ᵇ ℂ)) [IsClosed (A : Set (M →ᵇ ℂ))] [A.IsMAdmissible]

@[to_additive]
instance : Monoid A.Compactification where
  one_mul q := by
    rw [← toCompactification_one]
    ext f
    simp only [Compactification.mul_apply, toCompactification_apply,
      Compactification.introversion_apply]
    congr 1
    ext x
    simp
  mul_one p := by
    ext f
    rw [Compactification.mul_apply]
    congr 1
    ext x
    simp

/-- The canonical continuous homomorphism from a monoid to its compactification attached to an
`m`-admissible algebra. -/
@[to_additive toCompactificationAddHom /-- The canonical continuous homomorphism from an additive
monoid to its compactification attached to an `m`-admissible algebra. -/]
def toCompactificationHom : M →ₜ* A.Compactification where
  __ := A.toCompactification
  map_one' := A.toCompactification_one
  map_mul' := A.toCompactification_mul

@[to_additive (attr := simp) coe_toCompactificationAddHom]
theorem coe_toCompactificationHom : ⇑A.toCompactificationHom = A.toCompactification :=
  (rfl)

namespace Compactification

variable {A} {N : Type*} [Monoid N] [TopologicalSpace N] [CompactSpace N] [T2Space N]
  [SeparatelyContinuousMul N]

/-- The universal property of the compactification attached to an `m`-admissible algebra `A`: a
continuous homomorphism `φ` from `M` to a compact Hausdorff monoid `N` with separately continuous
multiplication extends to a continuous homomorphism of the compactification if the continuous
functions on `N` pull back along `φ` to elements of `A`. -/
@[to_additive liftAddHom /-- The universal property of the compactification attached to an
`m`-admissible algebra `A`: a continuous homomorphism `φ` from `M` to a compact Hausdorff additive
monoid `N` with separately continuous addition extends to a continuous homomorphism of the
compactification if the continuous functions on `N` pull back along `φ` to elements of `A`. -/]
def liftHom (φ : M →ₜ* N)
    (h : ∀ F : C(N, ℂ),
      (BoundedContinuousFunction.mkOfCompact F).compContinuous φ.toContinuousMap ∈ A) :
    A.Compactification →ₜ* N where
  __ := lift φ.toContinuousMap h
  map_one' := (lift_toCompactification _ h 1).trans (map_one φ)
  map_mul' := lift_mul (map_mul φ) h

@[to_additive (attr := simp) coe_liftAddHom]
theorem coe_liftHom (φ : M →ₜ* N)
    (h : ∀ F : C(N, ℂ),
      (BoundedContinuousFunction.mkOfCompact F).compContinuous φ.toContinuousMap ∈ A) :
    ⇑(liftHom φ h) = lift φ.toContinuousMap h :=
  (rfl)

/-- A continuous homomorphism on the compactification that restricts to `φ` on `M` is the extension
of `φ`. -/
@[to_additive eq_liftAddHom /-- A continuous homomorphism on the compactification that restricts to
`φ` on `M` is the extension of `φ`. -/]
theorem eq_liftHom {φ : M →ₜ* N}
    (h : ∀ F : C(N, ℂ),
      (BoundedContinuousFunction.mkOfCompact F).compContinuous φ.toContinuousMap ∈ A)
    {ψ : A.Compactification →ₜ* N} (hψ : ∀ x, ψ (A.toCompactification x) = φ x) :
    ψ = liftHom φ h :=
  DFunLike.coe_injective <| hom_ext (map_continuous ψ) (map_continuous _) fun x ↦ by simp [hψ]

end Compactification

end Monoid

end StarSubalgebra
