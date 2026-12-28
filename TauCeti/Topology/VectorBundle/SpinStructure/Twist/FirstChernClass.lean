/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.Additive
public import TauCeti.Topology.VectorBundle.SpinStructure.FirstChernClass
public import TauCeti.Topology.VectorBundle.SpinStructure.Twist.Spinor
import TauCeti.Topology.VectorBundle.SpinStructure.Twist.Transitive

/-!
# The first Chern class of a twisted `Spinᶜ` structure

Let `s` be a `Spinᶜ` structure with determinant line `L`, and let `Q` be a principal
`U(1)`-bundle over the same base, with Hermitian line `E = Q ×_{U(1)} ℂ` and first Chern class
`e = c₁(E)`. The twist `s.twist Q` (`TauCeti.SpinCStructure.twist`) has determinant line
`L ⊗ E ⊗ E` (`TauCeti.SpinCStructure.determinantLineTwistEquiv`), and the first Chern class is
additive on tensor products of lines (`TauCeti.firstChernClass_tensorProduct_eq_add`), so

`c₁(s.twist Q) = c₁(s) + 2 e`

(`TauCeti.SpinCStructure.firstChernClass_twist`). The twist by `E` changes the class of the
determinant line by `2 e`, not by `e`: the central circle of `Spinᶜ(n)` acts with weight two on
the determinant line. For the canonical structure `s_ω` of an almost complex four-manifold, with
`c₁(s_ω) = -κ`, this is the label `l = -κ + 2 e` of `s_ω ⊗ E`
(`TauCeti.OrthonormalFrameBundle.firstChernClass_twist_canonicalSpinCStructure`).

## Main results

* `TauCeti.SpinCStructure.firstChernClass_twist`: `c₁(s.twist Q) = c₁(s) + 2 c₁(E)`.
* `TauCeti.SpinCStructure.exists_firstChernClass_eq_add_two_nsmul`: the first Chern classes of two
  `Spinᶜ` structures with the same orientation differ by twice an integral class.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
* C. Okonek and A. Teleman, *Seiberg–Witten invariants and the Van de Ven conjecture*, 1995, §5.
-/

public section

open Bundle Module
open scoped TensorProduct TauCeti.ModuleTopology

namespace TauCeti

namespace SpinCStructure

variable {X : Type} [TopologicalSpace X] {F : Type*} {V : X → Type}
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F V]
  [VectorBundle ℝ F V]
  (Q : X → Type) [TopologicalSpace (TotalSpace Circle Q)] [∀ x, TopologicalSpace (Q x)]
  [FiberBundle Circle Q] [∀ x, MulAction Circleᵐᵒᵖ (Q x)] [PrincipalBundle Circle Q]
  {n : ℕ} [NeZero n]

/-- **The first Chern class of a twisted `Spinᶜ` structure**: twisting `s` by a principal
`U(1)`-bundle `Q` with Hermitian line `E` tensors its determinant line with `E ⊗ E`, so
`c₁(s.twist Q) = c₁(s) + 2 c₁(E)`. -/
@[simp]
theorem firstChernClass_twist (s : SpinCStructure F V n) :
    (s.twist Q).firstChernClass =
      s.firstChernClass +
        2 • lineFirstChernClass ℂ (AssociatedBundle Circle Q ℂ) (finrank_self ℂ) := by
  have hL := DeterminantModel.finrank_eq_one n
  have hE : finrank ℂ (ProjectiveTensor ℂ ℂ ℂ) = 1 := by
    rw [(ProjectiveTensor.linearEquiv ℂ ℂ ℂ).finrank_eq, finrank_tensorProduct, finrank_self]
  rw [firstChernClass_def, firstChernClass_def, ← firstChernClass_eq_lineFirstChernClass hL,
    ← firstChernClass_eq_lineFirstChernClass hL, ← firstChernClass_eq_lineFirstChernClass,
    firstChernClass_eq_of_fiberwise (continuous_determinantLineTwistEquiv Q s),
    firstChernClass_tensorProduct_eq_add hL hE, firstChernClass_tensorProduct_eq_add
      (finrank_self ℂ) (finrank_self ℂ), two_smul]

/-- **The first Chern classes of two `Spinᶜ` structures with the same orientation differ by twice an
integral class**, since one structure is a twist of the other. -/
theorem exists_firstChernClass_eq_add_two_nsmul [ContinuousFiberNorm F V]
    (s t : SpinCStructure F V n) (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n))
    (h : ∀ x, s.fiberOrientation o x = t.fiberOrientation o x) :
    ∃ v, t.firstChernClass = s.firstChernClass + 2 • v := by
  obtain ⟨Q, _, _, _, _, _, ⟨φ⟩⟩ := (exists_twist_equiv_iff_fiberOrientation_eq s t o).2 h
  exact ⟨_, φ.firstChernClass_eq.symm.trans (firstChernClass_twist Q s)⟩

end SpinCStructure

end TauCeti
