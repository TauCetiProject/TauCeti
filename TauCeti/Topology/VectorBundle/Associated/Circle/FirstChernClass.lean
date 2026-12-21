/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Associated.Circle
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.Additive
import TauCeti.Topology.VectorBundle.Associated.Equiv
import TauCeti.Topology.VectorBundle.Orientation.Complex.FiberwiseEquiv

/-!
# The first Chern classes of inverses, tensor products and sections of circle bundles

A principal `U(1)`-bundle `P` has the Hermitian line `P ×_{U(1)} ℂ`
(`TauCeti.AssociatedBundle Circle P ℂ`), and its first Chern class is that of this line. The
inverse `P⁻¹` (`TauCeti.PrincipalBundle.Inverse`) and the tensor product `P ⊗ Q`
(`TauCeti.PrincipalBundle.Tensor`) of principal `U(1)`-bundles have as lines the conjugate line and
the tensor product of the lines (`TauCeti.PrincipalBundle.inverseLineEquiv`,
`TauCeti.PrincipalBundle.tensorLineEquiv`). This file computes their first Chern classes:

`c₁(P⁻¹) = -c₁(P)`,  `c₁(P ⊗ Q) = c₁(P) + c₁(Q)`

(`TauCeti.PrincipalBundle.lineFirstChernClass_inverse`,
`TauCeti.PrincipalBundle.lineFirstChernClass_tensor`). The first holds because the Euler class of
a conjugate line is the negative of that of the line
(`TauCeti.complexEulerClass_eq_neg_of_finrank_eq_one_of_conjugateFiberwise`); the second by the
additivity of the first Chern class of a tensor product of lines over an arbitrary base
(`TauCeti.firstChernClass_tensorProduct_eq_add`). So, on the isomorphism classes of principal
`U(1)`-bundles, the first Chern class is a homomorphism to `H²(B; ℤ)`. For instance, for the
canonical circle bundle `K` of an almost Hermitian four-manifold
(`TauCeti.OrthonormalFrameBundle.canonicalBundle`) and a principal `U(1)`-bundle `E`, the twisting
bundle `K ⊗ E⁻¹` of the charge conjugation isomorphism
`conj (s_ω ⊗ E) ≃ s_ω ⊗ (K ⊗ E⁻¹)`
(`TauCeti.OrthonormalFrameBundle.chargeConjTwistEquivTwistCanonicalBundle`) has first Chern class
`c₁(K) - c₁(E)`. The first Chern class depends only on the equivalence class of the principal
`U(1)`-bundle (`TauCeti.PrincipalBundle.Equiv.lineFirstChernClass_eq`), and it vanishes when the
bundle has a continuous global section `s`, since `b ↦ [s b, 1]` is then a nowhere-vanishing
section of the line (`TauCeti.PrincipalBundle.lineFirstChernClass_eq_zero_of_continuous_section`).

## Main results

* `TauCeti.PrincipalBundle.lineFirstChernClass_inverse`: `c₁(P⁻¹) = -c₁(P)`.
* `TauCeti.PrincipalBundle.lineFirstChernClass_tensor`: `c₁(P ⊗ Q) = c₁(P) + c₁(Q)`.
* `TauCeti.PrincipalBundle.Equiv.lineFirstChernClass_eq`: equivalent principal `U(1)`-bundles have
  equal first Chern classes.
* `TauCeti.PrincipalBundle.lineFirstChernClass_eq_zero_of_continuous_section`: a principal
  `U(1)`-bundle with a continuous global section has a line with vanishing first Chern class.

## References

* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 17, §3.
-/

public section

open Bundle Module
open scoped TensorProduct TauCeti.ModuleTopology

namespace TauCeti.PrincipalBundle

variable {B : Type} [TopologicalSpace B]
  (P : B → Type) [TopologicalSpace (TotalSpace Circle P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle Circle P] [∀ b, MulAction Circleᵐᵒᵖ (P b)] [PrincipalBundle Circle P]
  (Q : B → Type) [TopologicalSpace (TotalSpace Circle Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle Circle Q] [∀ b, MulAction Circleᵐᵒᵖ (Q b)] [PrincipalBundle Circle Q]

/-- **The first Chern class of the inverse circle bundle** is the negative: the line of
`P⁻¹ = P ×_{z ↦ z⁻¹} U(1)` is the conjugate of the line of `P`, so `c₁(P⁻¹) = -c₁(P)`. -/
@[simp]
theorem lineFirstChernClass_inverse :
    lineFirstChernClass ℂ (AssociatedBundle Circle (Inverse Circle P) ℂ) (finrank_self ℂ) =
      -lineFirstChernClass ℂ (AssociatedBundle Circle P ℂ) (finrank_self ℂ) := by
  rw [lineFirstChernClass_def, lineFirstChernClass_def,
    complexEulerClass_eq_neg_of_finrank_eq_one_of_conjugateFiberwise (finrank_self ℂ)
      (finrank_self ℂ) (continuous_inverseLineEquiv P), neg_neg]

/-- **The first Chern class of a tensor product of circle bundles** is the sum: the line of
`P ⊗ Q` is the tensor product of the lines of `P` and `Q`, so `c₁(P ⊗ Q) = c₁(P) + c₁(Q)`. -/
@[simp]
theorem lineFirstChernClass_tensor :
    lineFirstChernClass ℂ (AssociatedBundle Circle (Tensor Circle P Q) ℂ) (finrank_self ℂ) =
      lineFirstChernClass ℂ (AssociatedBundle Circle P ℂ) (finrank_self ℂ) +
        lineFirstChernClass ℂ (AssociatedBundle Circle Q ℂ) (finrank_self ℂ) := by
  rw [← firstChernClass_eq_lineFirstChernClass, ← firstChernClass_eq_lineFirstChernClass,
    ← firstChernClass_eq_lineFirstChernClass,
    firstChernClass_eq_of_fiberwise (continuous_tensorLineEquiv P Q)]
  exact firstChernClass_tensorProduct_eq_add (finrank_self ℂ) (finrank_self ℂ)

variable {P Q} in
/-- **Equivalent principal `U(1)`-bundles have equal first Chern classes**: an equivalence
`ψ : P ≃ Q` induces the isomorphism `[p, w] ↦ [ψ p, w]` of their lines, continuous on total
spaces. -/
theorem Equiv.lineFirstChernClass_eq (ψ : Equiv Circle P Q) :
    lineFirstChernClass ℂ (AssociatedBundle Circle P ℂ) (finrank_self ℂ) =
      lineFirstChernClass ℂ (AssociatedBundle Circle Q ℂ) (finrank_self ℂ) := by
  rw [lineFirstChernClass_def, lineFirstChernClass_def]
  exact complexEulerClass_eq_of_fiberwise (finrank_self ℂ) (finrank_self ℂ)
    (ψ.continuous_associatedContinuousLinearEquiv (𝕜 := ℂ) (F := ℂ))

variable {P} in
/-- **A principal circle bundle with a continuous section has a line with vanishing first Chern
class.** If `P` has a global section `s` that is continuous into the total space, the first Chern
class of its line `P ×_{U(1)} ℂ` is zero. -/
theorem lineFirstChernClass_eq_zero_of_continuous_section {s : ∀ b, P b}
    (hs : Continuous fun b ↦ TotalSpace.mk' Circle b (s b)) :
    lineFirstChernClass ℂ (AssociatedBundle Circle P ℂ) (finrank_self ℂ) = 0 := by
  rw [lineFirstChernClass_def]
  -- The section `b ↦ [s b, 1]` of the line vanishes nowhere.
  refine complexEulerClass_eq_zero_of_forall_ne_zero ℂ _ (finrank_self ℂ)
    (s := fun b ↦ AssociatedBundle.mk Circle (s b) (1 : ℂ))
    (hs.totalSpaceMk_associatedBundleMk continuous_const) fun b hb ↦ ?_
  exact one_ne_zero ((AssociatedBundle.mk_bijective (s b)).injective
    (hb.trans (AssociatedBundle.mk_zero (s b)).symm))

end TauCeti.PrincipalBundle
