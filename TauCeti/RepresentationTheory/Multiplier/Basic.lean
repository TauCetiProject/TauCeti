/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Multiplier cocycles and multiplier actions

Let a group `G` act on the left on a type `X`. A **multiplier** `α : G → X → R` acts on functions
`f : X → R` by multiplication followed by pullback along the inverse group element,

`(T(g) f)(x) = α(g, x) f(g⁻¹ • x)`

(Vilenkin–Klimyk, §2.1.6 (4), p. 80; Wawrzyńczyk, (2.2.7)–(2.2.11), pp. 107–108). These operators
satisfy `T(1) = id` and `T(gh) = T(g) T(h)` exactly when `α` is a **multiplier cocycle**:
`α(1, x) = 1` and `α(gh, x) = α(g, x) α(h, g⁻¹ • x)`.

## Main definitions

* `TauCeti.multiplierAction α g f`: the function `x ↦ α(g, x) f(g⁻¹ • x)`.
* `TauCeti.IsMultiplierCocycle α`: the normalized cocycle law.
* `TauCeti.funMultiplierRepresentation hα`: for a cocycle with values in a commutative semiring `k`,
  the representation of `G` on `X → k` given by the multiplier action.
* `TauCeti.continuousMultiplierRepresentation hα hαc`: for continuous multipliers `α g` and an
  action by homeomorphisms, the same representation on the continuous functions `C(X, k)`.

## Main results

* `TauCeti.multiplierAction_law_iff`: the representation law holds on all functions exactly when
  `α` is a multiplier cocycle; the forward direction takes `f ≡ 1`.
* `TauCeti.continuous_continuousMultiplierRepresentation_apply`: for a continuous action of a
  topological group and a jointly continuous multiplier, each orbit map `g ↦ T(g) f` is
  continuous into `C(X, k)` with the compact-open topology. For compact `X` and normed `k`, the
  compact-open topology is the topology of the sup norm, and this is strong continuity of the
  representation on `C(X, k)`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §2.1.6.
* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984, §2.2.

The definitions and the proof of `multiplierAction_law_iff` are ported from lean-SFVK,
`SFVKMathlib/MeasureTheory/Group/Multiplier.lean`, for complex-valued multipliers.
-/

public section

namespace TauCeti

variable {G X R : Type*} [Group G] [MulAction G X]

section Monoid

variable [Monoid R]

/-- The **multiplier action** `(T(g) f)(x) = α(g, x) f(g⁻¹ • x)` on functions. -/
def multiplierAction (α : G → X → R) (g : G) (f : X → R) (x : X) : R :=
  α g x * f (g⁻¹ • x)

/-- The value of the multiplier action at a point. -/
@[simp]
theorem multiplierAction_apply (α : G → X → R) (g : G) (f : X → R) (x : X) :
    multiplierAction α g f x = α g x * f (g⁻¹ • x) :=
  (rfl)

/-- The **multiplier cocycle** identity `α(gh, x) = α(g, x) α(h, g⁻¹ • x)`, normalized by
`α(1, x) = 1`. -/
def IsMultiplierCocycle (α : G → X → R) : Prop :=
  (∀ x, α 1 x = 1) ∧ ∀ g h x, α (g * h) x = α g x * α h (g⁻¹ • x)

/-- A multiplier cocycle is normalized at the identity and satisfies the product law. -/
theorem isMultiplierCocycle_def (α : G → X → R) :
    IsMultiplierCocycle α ↔
      (∀ x, α 1 x = 1) ∧ ∀ g h x, α (g * h) x = α g x * α h (g⁻¹ • x) :=
  Iff.rfl

/-- A multiplier cocycle is normalized: `α(1, x) = 1`. -/
theorem IsMultiplierCocycle.apply_one {α : G → X → R} (hα : IsMultiplierCocycle α) (x : X) :
    α 1 x = 1 :=
  ((isMultiplierCocycle_def α).1 hα).1 x

/-- The product law of a multiplier cocycle: `α(gh, x) = α(g, x) α(h, g⁻¹ • x)`. -/
theorem IsMultiplierCocycle.apply_mul {α : G → X → R} (hα : IsMultiplierCocycle α)
    (g h : G) (x : X) : α (g * h) x = α g x * α h (g⁻¹ • x) :=
  ((isMultiplierCocycle_def α).1 hα).2 g h x

/-- A multiplier cocycle from its normalization and its product law. -/
theorem IsMultiplierCocycle.mk' {α : G → X → R} (h₁ : ∀ x, α 1 x = 1)
    (hmul : ∀ g h x, α (g * h) x = α g x * α h (g⁻¹ • x)) : IsMultiplierCocycle α :=
  (isMultiplierCocycle_def α).2 ⟨h₁, hmul⟩

/-- **Representation law.** `multiplierAction α` is an action on functions exactly when `α` is a
multiplier cocycle. -/
theorem multiplierAction_law_iff (α : G → X → R) :
    ((∀ f x, multiplierAction α 1 f x = f x) ∧
      ∀ g h f x, multiplierAction α (g * h) f x =
        multiplierAction α g (multiplierAction α h f) x) ↔ IsMultiplierCocycle α := by
  constructor
  · rintro ⟨h₁, hmul⟩
    exact .mk' (fun x ↦ by simpa using h₁ (fun _ ↦ 1) x)
      fun g h x ↦ by simpa using hmul g h (fun _ ↦ 1) x
  · intro hα
    exact ⟨fun f x ↦ by simp [hα.apply_one],
      fun g h f x ↦ by simp [hα.apply_mul, mul_smul, mul_assoc]⟩

/-- The multiplier action of a multiplier cocycle at the identity is the identity. -/
theorem IsMultiplierCocycle.multiplierAction_one {α : G → X → R} (hα : IsMultiplierCocycle α)
    (f : X → R) : multiplierAction α 1 f = f :=
  funext (((multiplierAction_law_iff α).2 hα).1 f)

/-- The multiplier action of a multiplier cocycle is multiplicative in the group element. -/
theorem IsMultiplierCocycle.multiplierAction_mul {α : G → X → R} (hα : IsMultiplierCocycle α)
    (g h : G) (f : X → R) :
    multiplierAction α (g * h) f = multiplierAction α g (multiplierAction α h f) :=
  funext (((multiplierAction_law_iff α).2 hα).2 g h f)

end Monoid

section Representation

variable {k : Type*} [CommSemiring k] {α : G → X → k}

/-- The **multiplier representation** of `G` on the functions `X → k` defined by a multiplier
cocycle `α`: `(T(g) f)(x) = α(g, x) f(g⁻¹ • x)`. -/
def funMultiplierRepresentation (hα : IsMultiplierCocycle α) : Representation k G (X → k) where
  toFun g :=
    { toFun := multiplierAction α g
      map_add' _ _ := by
        ext
        simp [mul_add]
      map_smul' _ _ := by
        ext
        simp [mul_left_comm] }
  map_one' := LinearMap.ext hα.multiplierAction_one
  map_mul' g h := LinearMap.ext (hα.multiplierAction_mul g h)

/-- The operators of the multiplier representation are the multiplier action. -/
@[simp]
theorem funMultiplierRepresentation_apply (hα : IsMultiplierCocycle α) (g : G) (f : X → k) :
    funMultiplierRepresentation hα g f = multiplierAction α g f :=
  (rfl)

end Representation

section Continuous

variable {k : Type*} [CommSemiring k] [TopologicalSpace k] [IsTopologicalSemiring k]
  [TopologicalSpace X] [ContinuousConstSMul G X] {α : G → X → k}

/-- The **multiplier representation on continuous functions**: for a multiplier cocycle `α` with
continuous `α g` and an action by continuous maps, `(T(g) f)(x) = α(g, x) f(g⁻¹ • x)` on
`C(X, k)`. -/
def continuousMultiplierRepresentation (hα : IsMultiplierCocycle α)
    (hαc : ∀ g, Continuous (α g)) : Representation k G C(X, k) where
  -- Each field is checked pointwise. Evaluating `⟨multiplierAction α g f, _⟩ : C(X, k)` at `x`
  -- is definitionally `α g x * f (g⁻¹ • x)` (through `ContinuousMap.coe_mk` and
  -- `multiplierAction_apply`, both `rfl`), as are the pointwise `+`, `•`, `1` and `*` on
  -- `C(X, k)` and on `Module.End k C(X, k)`, so the fields close with the pointwise identities.
  toFun g :=
    { toFun f := ⟨multiplierAction α g f,
        (hαc g).mul (f.continuous.comp (continuous_const_smul g⁻¹))⟩
      map_add' _ _ := by
        ext
        exact mul_add _ _ _
      map_smul' _ _ := by
        ext
        exact mul_left_comm _ _ _ }
  map_one' := by
    ext f x
    exact congrFun (hα.multiplierAction_one f) x
  map_mul' g h := by
    ext f x
    exact congrFun (hα.multiplierAction_mul g h f) x

/-- The operators of the multiplier representation on continuous functions are the multiplier
action. -/
@[simp]
theorem continuousMultiplierRepresentation_apply (hα : IsMultiplierCocycle α)
    (hαc : ∀ g, Continuous (α g)) (g : G) (f : C(X, k)) (x : X) :
    continuousMultiplierRepresentation hα hαc g f x = multiplierAction α g f x :=
  (rfl)

/-- **Continuity of the orbit maps on `C(X, k)`.** For a continuous action of a topological group
and a jointly continuous multiplier cocycle, `g ↦ T(g) f` is continuous into `C(X, k)` with the
compact-open topology. For compact `X` and normed `k` this topology is that of the sup norm, so
the representation is strongly continuous. -/
theorem continuous_continuousMultiplierRepresentation_apply [TopologicalSpace G] [ContinuousInv G]
    [ContinuousSMul G X] (hα : IsMultiplierCocycle α) (hαc : ∀ g, Continuous (α g))
    (hαc' : Continuous (Function.uncurry α)) (f : C(X, k)) :
    Continuous fun g ↦ continuousMultiplierRepresentation hα hαc g f := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  simp only [continuousMultiplierRepresentation_apply, multiplierAction_apply]
  exact hαc'.mul (f.continuous.comp (continuous_fst.inv.smul continuous_snd))

end Continuous

end TauCeti
