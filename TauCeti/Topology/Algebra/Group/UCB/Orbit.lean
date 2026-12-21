/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.UCB.Translation

/-!
# Orbit functions in `UCB`

Let a topological group `G` act on a compact space `X`, with the action map `G × X → X` jointly
continuous. For a point `x` of `X` and a continuous real function `φ` on `X`, the *orbit function*
`g ↦ φ (g • x)` lies in `TauCeti.UCB G`. Indeed `(u * g) • x = u • (g • x)`, and by compactness of
`X` and joint continuity of the action, `φ (u • y)` is uniformly close to `φ y` over all `y ∈ X`
once `u` is close to `1`. This file bundles the orbit functions of `x` as a unital algebra
homomorphism

```text
TauCeti.UCB.compOrbitAlgHom x : C(X, ℝ) →ₐ[ℝ] UCB G,   φ ↦ (g ↦ φ (g • x)).
```

Applying a mean on `UCB G` to orbit functions is how means act on `G`-spaces: it produces the
barycenters of orbits used in Day's fixed point theorem. Moving the base point `x` to `g • x` is
right translation by `g`, and left translation by `g` replaces `φ` by `φ ∘ (g⁻¹ • ·)`.

## Main definitions

* `TauCeti.UCB.compOrbitAlgHom x`: the orbit functions `g ↦ φ (g • x)` of a point `x`.

## Main results

* `TauCeti.compContinuous_smul_mem_ucb`: the orbit function `g ↦ φ (g • x)` lies in `ucb G`.
* `TauCeti.UCB.compOrbitAlgHom_apply`: the value of an orbit function.
* `TauCeti.UCB.compOrbitAlgHom_smul`: the orbit functions of `g • x` are the right translates by
  `g` of those of `x`.
* `TauCeti.UCB.leftTranslation_compOrbitAlgHom`: the left translate by `g` of the orbit function
  of `φ` is the orbit function of `φ ∘ (g⁻¹ • ·)`.

## References

* B. Bekka, P. de la Harpe, A. Valette, *Kazhdan's Property (T)*, Appendix G.1.
-/

public section

noncomputable section

open Filter Topology
open scoped BoundedContinuousFunction

namespace TauCeti

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X]

/-- The orbit function `g ↦ φ (g • x)` of a continuous function `φ` on a compact space `X`, for
a jointly continuous action of `G` on `X`, lies in `ucb G`. -/
theorem compContinuous_smul_mem_ucb (φ : C(X, ℝ)) (x : X) :
    (BoundedContinuousFunction.mkOfCompact φ).compContinuous ⟨(· • x), by fun_prop⟩ ∈ ucb G := by
  refine mem_ucb_iff.2 fun ε hε => ?_
  have hc : Continuous fun p : G × X => |φ (p.1 • p.2) - φ p.2| := by fun_prop
  -- By compactness of `X`, `φ (u • y)` is close to `φ y` for all `y` once `u` is near `1`.
  have h := isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun (u : G) y => |φ (u • y) - φ y| < ε) fun y _ =>
      (hc.tendsto (1, y)).eventually_lt_const (by simpa using hε)
  filter_upwards [h] with u hu g
  simpa [mul_smul] using hu (g • x) (Set.mem_univ _)

namespace UCB

/-- The orbit functions `g ↦ φ (g • x)` of a point `x` of a compact space `X` with a jointly
continuous action of `G`, as a unital algebra homomorphism from `C(X, ℝ)` to `UCB G`. -/
def compOrbitAlgHom (x : X) : C(X, ℝ) →ₐ[ℝ] UCB G where
  toFun φ := ⟨_, compContinuous_smul_mem_ucb φ x⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp]
theorem compOrbitAlgHom_apply (x : X) (φ : C(X, ℝ)) (g : G) :
    (compOrbitAlgHom (G := G) x φ : G →ᵇ ℝ) g = φ (g • x) :=
  (rfl)

/-- The orbit functions of `g • x` are the right translates by `g` of the orbit functions of
`x`. -/
theorem compOrbitAlgHom_smul (g : G) (x : X) (φ : C(X, ℝ)) :
    compOrbitAlgHom (g • x) φ = rightTranslation g (compOrbitAlgHom x φ) := by
  ext
  simp [mul_smul]

/-- The left translate by `g` of the orbit function of `φ` is the orbit function of
`φ ∘ (g⁻¹ • ·)`. -/
theorem leftTranslation_compOrbitAlgHom (g : G) (x : X) (φ : C(X, ℝ)) :
    leftTranslation g (compOrbitAlgHom x φ) =
      compOrbitAlgHom x (φ.comp (Homeomorph.smul g⁻¹ : X ≃ₜ X).toContinuousMap) := by
  ext
  simp [mul_smul]

end UCB

end TauCeti
