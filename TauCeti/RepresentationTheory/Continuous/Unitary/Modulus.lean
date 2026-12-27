/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Modulus
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic

/-!
# The modulus of an intertwining map between unitary representations

Let `T` be a bounded intertwining map from a unitary representation `π` to a unitary
representation `ρ` of a group, both on Hilbert spaces. Its modulus `|T| = (T† T) ^ (1 / 2)`
commutes with `π`, and the vectors `|T| v` and `|T| w` have the same matrix coefficient in `π` as
the vectors `T v` and `T w` have in `ρ`: `⟪|T| v, π g (|T| w)⟫ = ⟪T v, ρ g (T w)⟫`. So every
coefficient of a vector in the range of an intertwining map out of `π` is a coefficient of `π`. This
is the form in which the polar decomposition of an intertwining map is used to compare coefficients;
the partial isometry of the decomposition is not needed.

## Main declarations

* `ContIntertwiningMap.modulus`: the modulus of an intertwining map between unitary
  representations, as an intertwining map of the source with itself.
* `ContIntertwiningMap.inner_modulus_apply_modulus`: the matrix coefficient of `|T| v` and
  `|T| w` is that of `T v` and `T w`.

## References

* B. Bekka, P. de la Harpe and A. Valette, *Kazhdan's Property (T)*, Proposition A.1.4.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace ContIntertwiningMap

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [CompleteSpace W]
  {π : ContRepresentation 𝕜 G V} {ρ : ContRepresentation 𝕜 G W}

/-- The modulus `|T| = (T† T) ^ (1 / 2)` of an intertwining map `T` between unitary representations
intertwines the source with itself. -/
def modulus (T : ContIntertwiningMap π ρ) (hπ : π.IsUnitary) (hρ : ρ.IsUnitary) :
    ContIntertwiningMap π π where
  toContinuousLinearMap := T.toContinuousLinearMap.modulus
  isIntertwining' g := by
    have h := ((T.adjoint hπ hρ).comp T).isIntertwining' g
    rw [toContinuousLinearMap_comp, toContinuousLinearMap_adjoint] at h
    exact (ContinuousLinearMap.commute_modulus_of_commute (S := π g) h.symm).eq.symm

variable (T : ContIntertwiningMap π ρ)

/-- The underlying operator of the modulus of an intertwining map is the modulus of the underlying
operator. -/
@[simp]
theorem toContinuousLinearMap_modulus (hπ : π.IsUnitary) (hρ : ρ.IsUnitary) :
    (T.modulus hπ hρ).toContinuousLinearMap = T.toContinuousLinearMap.modulus :=
  (rfl)

/-- The modulus of an intertwining map applies as the modulus of the underlying operator. -/
@[simp]
theorem modulus_apply (hπ : π.IsUnitary) (hρ : ρ.IsUnitary) (v : V) :
    T.modulus hπ hρ v = T.toContinuousLinearMap.modulus v :=
  (rfl)

/-- **An intertwining map and its modulus have the same coefficients.** The matrix coefficient
of `|T| v` and `|T| w` in the source of an intertwining map `T` between unitary representations is
the matrix coefficient of `T v` and `T w` in the target. -/
theorem inner_modulus_apply_modulus (hπ : π.IsUnitary) (hρ : ρ.IsUnitary) (g : G) (v w : V) :
    ⟪T.toContinuousLinearMap.modulus v, π g (T.toContinuousLinearMap.modulus w)⟫_𝕜 =
      ⟪T v, ρ g (T w)⟫_𝕜 := by
  have hcomm : T.toContinuousLinearMap.modulus (π g w) =
      π g (T.toContinuousLinearMap.modulus w) := by
    simpa only [modulus_apply] using (T.modulus hπ hρ).isIntertwining g w
  rw [← hcomm, ← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_modulus,
    ContinuousLinearMap.modulus_modulus_apply, ContinuousLinearMap.adjoint_inner_left,
    toContinuousLinearMap_apply, toContinuousLinearMap_apply, T.isIntertwining]

end ContIntertwiningMap
