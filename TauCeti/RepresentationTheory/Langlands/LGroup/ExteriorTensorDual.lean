/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.Exterior.TensorDual
public import TauCeti.RepresentationTheory.Langlands.LGroup.Unitary

/-!
# The exterior-power tensor-dual representation of the L-group of a unitary group

The L-group of the quasi-split unitary group in `n + 1` variables is `GL_{n+1}(A) ⋊ W`, by
`TauCeti.Langlands.LGroup.unitaryMulEquiv`. This file transports the representation
`TauCeti.extPowerTensorDualRep`, the extension of `⋀ᵈ ⊗ (⋀ᵈ)*` by the pinned swap, to the L-group,
and computes its trace at the elements over `w` with `ε w = -1`. At an element of the dual torus the
trace is an explicit invariant Laurent polynomial in the coordinates of the relative lattice. If `ε`
is the quadratic character of an unramified quadratic extension, the Frobenius elements have
`ε w = -1`, so these are the traces over Frobenius.

## Main definitions

* `TauCeti.Langlands.LGroup.unitaryExtPowerTensorDualRep`: the representation of the L-group.

## Main results

* `TauCeti.Langlands.LGroup.trace_unitaryExtPowerTensorDualRep`: its trace at an element over `w`
  with `ε w = -1`.
* `TauCeti.Langlands.LGroup.trace_unitaryExtPowerTensorDualRep_diagonal`: its trace at an element
  with diagonal `GL_{n+1}`-coordinate.

## References

* Y. Liu, Y. Tian, L. Xiao, W. Zhang, X. Zhu, *On the Beilinson-Bloch-Kato conjecture for
  Rankin-Selberg motives*, Invent. Math. 228 (2022), Appendix B.1.
-/

public section

noncomputable section

open Matrix
open scoped TensorProduct

namespace TauCeti.Langlands.LGroup

universe u v

variable (R : Type u) [CommRing R] (n d : ℕ) {W : Type*} [Group W] (ε : W →* ℤˣ)
  (A : Type v) [CommRing A] [Algebra R A]

/-- **The exterior-power tensor-dual representation of the L-group of a unitary group**: the
representation `⋀ᵈ ⊗ (⋀ᵈ)*` of `GL_{n+1}(A)`, extended by the pinned swap. -/
def unitaryExtPowerTensorDualRep :
    Representation A (LGroup ((GeneralLinear.typeAGraphAction R n).comp ε) A)
      ((⋀[A]^d (Fin (n + 1) → A)) ⊗[A] Module.Dual A (⋀[A]^d (Fin (n + 1) → A))) :=
  (extPowerTensorDualRep n d A ε).comp (unitaryMulEquiv R n ε A).toMonoidHom

/-- The representation is the one of `GL_{n+1}(A) ⋊ W`, through the identification of the
L-group. -/
theorem unitaryExtPowerTensorDualRep_apply
    (x : LGroup ((GeneralLinear.typeAGraphAction R n).comp ε) A) :
    unitaryExtPowerTensorDualRep R n d ε A x =
      extPowerTensorDualRep n d A ε (unitaryMulEquiv R n ε A x) :=
  (rfl)

variable {n ε A}

/-- **The trace at an element over `w` with `ε w = -1`** is the trace of `⋀ᵈ` at `g θ(g)`, for the
matrix `g` of the element and the pinned graph automorphism `θ`. -/
theorem trace_unitaryExtPowerTensorDualRep
    {x : LGroup ((GeneralLinear.typeAGraphAction R n).comp ε) A} (hx : ε x.right = -1) :
    LinearMap.trace A _ (unitaryExtPowerTensorDualRep R n d ε A x) =
      (extPowerRep A (n + 1) d).character (GeneralLinear.pointsMulEquiv (n + 1) x.left *
        typeAGraphAutomorphism n A (GeneralLinear.pointsMulEquiv (n + 1) x.left)) := by
  rw [unitaryExtPowerTensorDualRep_apply, trace_extPowerTensorDualRep (by simpa using hx),
    unitaryMulEquiv_left]

/-- **The trace at an element of the dual torus over `w` with `ε w = -1`** is the value of the
invariant Laurent polynomial `TauCeti.reversalEsymm` at the ratios `t i / t i.rev`. Equivalently, by
`TauCeti.aeval_reversalEsymm`, it is the sum of the products of these ratios over the subsets of
cardinality `d`. -/
theorem trace_unitaryExtPowerTensorDualRep_diagonal
    {x : LGroup ((GeneralLinear.typeAGraphAction R n).comp ε) A} (hx : ε x.right = -1)
    (t : Fin (n + 1) → Aˣ)
    (ht : GeneralLinear.pointsMulEquiv (n + 1) x.left = GeneralLinearGroup.diagonal t) :
    LinearMap.trace A _ (unitaryExtPowerTensorDualRep R n d ε A x) =
      LaurentRing.aeval (R := A) (fun i : ReversalPair (n + 1) ↦ t i / t (i : Fin (n + 1)).rev)
        (reversalEsymm (n + 1) A d) := by
  rw [← trace_extPowerTensorDualRep_diagonal_eq_aeval (ε := ε) t hx,
    unitaryExtPowerTensorDualRep_apply]
  congr 2
  exact SemidirectProduct.ext (by simpa using ht) (by simp)

end TauCeti.Langlands.LGroup
