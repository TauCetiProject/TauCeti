/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifting homomorphisms through covering homomorphisms

A continuous homomorphism from a simply connected, locally path connected topological monoid
lifts uniquely through a covering homomorphism. The lift sends the identity to the identity.
Uniqueness of lifts on the product of the source with itself then forces multiplicativity.
Neither commutativity nor separation is needed. The additive version
`IsCoveringMap.existsUnique_continuousAddMonoidHom_lifts` covers lifts through covers such as
`ℝ → AddCircle`.

For topological groups, this is the homomorphism lifting theorem for covering groups. In
particular it applies to real vector groups and to quotient maps by discrete normal subgroups.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press (2002), Section 1.3,
  Propositions 1.33 and 1.34 (existence and uniqueness of lifts).
-/

public section

namespace IsCoveringMap

variable {G H P : Type*} [Monoid G] [Monoid H] [Monoid P]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace P]
  [ContinuousMul G] [ContinuousMul P] {p : G →ₜ* H}

/-- A continuous homomorphism from a simply connected, locally path connected topological monoid
lifts uniquely through a covering homomorphism. -/
@[to_additive /-- A continuous additive homomorphism from a simply connected, locally path connected
additive topological monoid lifts uniquely through a covering additive homomorphism. -/]
theorem existsUnique_continuousMonoidHom_lifts (hp : IsCoveringMap p)
    [SimplyConnectedSpace P] [LocallyPathConnectedSpace P] (f : P →ₜ* H) :
    ∃! F : P →ₜ* G, p.comp F = f := by
  obtain ⟨F, ⟨hF₁, hF⟩, huniq⟩ := hp.existsUnique_continuousMap_lifts
    ⟨f, f.continuous⟩ 1 1 (by simp)
  have hFx (x : P) : p (F x) = f x := congrFun hF x
  have hmul (x y : P) : F (x * y) = F x * F y := by
    -- Both sides, viewed on P × P, lift multiplication after f and agree at (1, 1).
    have heq := hp.eq_of_comp_eq
      (F.continuous.comp continuous_mul)
      ((F.continuous.comp continuous_fst).mul (F.continuous.comp continuous_snd))
      (g₁ := fun z : P × P ↦ F (z.1 * z.2))
      (g₂ := fun z : P × P ↦ F z.1 * F z.2)
      (by ext z; simp only [Function.comp_apply, map_mul, hFx])
      (1, 1) (by simp [hF₁])
    exact congrFun heq (x, y)
  refine ⟨{ toFun := F
            map_one' := hF₁
            map_mul' := hmul
            continuous_toFun := F.continuous }, ?_, fun F' hF' ↦ ?_⟩
  · ext x
    exact congrFun hF x
  · apply ContinuousMonoidHom.ext
    have heq : (⟨F', F'.continuous⟩ : C(P, G)) = F := huniq _ ⟨F'.map_one, by
      ext x
      exact DFunLike.congr_fun hF' x⟩
    exact fun x ↦ DFunLike.congr_fun heq x

end IsCoveringMap
