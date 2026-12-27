/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Algebra.BigOperators.Pi

/-!
# Locally constant functions on an indexed disjoint union

A locally constant function on one piece `X i` of a disjoint union `Σ i, X i` extends by zero to a
locally constant function on the union, since each piece is open and closed. If there are only
finitely many pieces, every locally constant function on the union is the sum of the extensions by
zero of its restrictions to the pieces.

## Main definitions and results

* `LocallyConstant.sigmaSingle`: extension by zero from the piece `X i`, as an additive map.
* `LocallyConstant.comap_sigmaMk_sigmaSingle_self`,
  `LocallyConstant.comap_sigmaMk_sigmaSingle_of_ne`: its restrictions to the pieces.
* `LocallyConstant.sum_sigmaSingle_comap`: the decomposition of a locally constant function on a
  finite disjoint union.
-/

public section

namespace LocallyConstant

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ i, TopologicalSpace (X i)] {M : Type*}

section AddZeroClass

variable [AddZeroClass M]

/-- Extension by zero of a locally constant function on one piece `X i` of the disjoint union
`Σ i, X i`, as an additive map. -/
def sigmaSingle (i : ι) : LocallyConstant (X i) M →+ LocallyConstant (Σ i, X i) M where
  toFun φ := ⟨fun x ↦ Pi.single (M := fun j ↦ X j → M) i φ x.1 x.2, fun s ↦
    isOpen_sigma_iff.2 fun j ↦ by
      obtain rfl | h := eq_or_ne j i
      · simpa [Set.preimage_preimage] using φ.isLocallyConstant s
      · simp only [Set.preimage_preimage, Pi.single_eq_of_ne h]
        exact IsLocallyConstant.const (0 : M) s⟩
  map_zero' := by
    ext ⟨j, x⟩
    exact congrFun (congrFun (Pi.single_zero (M := fun j ↦ X j → M) i) j) x
  map_add' φ ψ := by
    ext ⟨j, x⟩
    exact congrFun (congrFun (Pi.single_add (f := fun j ↦ X j → M) i φ ψ) j) x

/-- The value of `LocallyConstant.sigmaSingle i φ` at a point of the piece `X j`. -/
theorem sigmaSingle_apply (i : ι) (φ : LocallyConstant (X i) M) (x : Σ i, X i) :
    sigmaSingle i φ x = Pi.single (M := fun j ↦ X j → M) i φ x.1 x.2 :=
  (rfl)

/-- The extension by zero from `X i` restricts to the given function on `X i`. -/
@[simp]
theorem comap_sigmaMk_sigmaSingle_self (i : ι) (φ : LocallyConstant (X i) M) :
    (sigmaSingle i φ).comap ⟨Sigma.mk i, continuous_sigmaMk⟩ = φ := by
  ext x
  simp [sigmaSingle_apply]

/-- The extension by zero from `X i` restricts to zero on every other piece. -/
@[simp]
theorem comap_sigmaMk_sigmaSingle_of_ne {i j : ι} (h : j ≠ i) (φ : LocallyConstant (X i) M) :
    (sigmaSingle i φ).comap ⟨Sigma.mk j, continuous_sigmaMk⟩ = 0 := by
  ext x
  simp [sigmaSingle_apply, Pi.single_eq_of_ne h]

end AddZeroClass

/-- A locally constant function on a finite disjoint union is the sum of the extensions by zero of
its restrictions to the pieces. -/
theorem sum_sigmaSingle_comap [Fintype ι] [AddCommMonoid M] (φ : LocallyConstant (Σ i, X i) M) :
    ∑ i, sigmaSingle i (φ.comap ⟨Sigma.mk i, continuous_sigmaMk⟩) = φ := by
  ext ⟨j, x⟩
  have h := congrFun (congrFun (Finset.univ_sum_single fun i (x : X i) ↦ φ ⟨i, x⟩) j) x
  simp only [Finset.sum_apply] at h
  rw [FunLike.coe_sum, Finset.sum_apply]
  exact h

end LocallyConstant
