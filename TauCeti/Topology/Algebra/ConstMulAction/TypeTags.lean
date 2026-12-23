/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.TypeTags
public import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Actions by continuous maps and type tags on the acting type

An additive action of `Γ` on `X` is a multiplicative action of `Multiplicative Γ`, and the other way
round for `Additive Γ`. Each element acts by the same map of `X`, so if one action is by continuous
maps, so is the other. This lets constructions stated for multiplicative actions, such as the
structure groupoid of an action, be applied to translations.
-/

public section

variable {Γ X : Type*} [TopologicalSpace X]

/-- If `Γ` acts additively on `X` by continuous maps, so does `Multiplicative Γ`
multiplicatively. -/
instance Multiplicative.continuousConstSMul [VAdd Γ X] [ContinuousConstVAdd Γ X] :
    ContinuousConstSMul (Multiplicative Γ) X where
  continuous_const_smul c := continuous_const_vadd c.toAdd

/-- If `Γ` acts multiplicatively on `X` by continuous maps, so does `Additive Γ` additively. -/
instance Additive.continuousConstVAdd [SMul Γ X] [ContinuousConstSMul Γ X] :
    ContinuousConstVAdd (Additive Γ) X where
  continuous_const_vadd c := continuous_const_smul c.toMul
