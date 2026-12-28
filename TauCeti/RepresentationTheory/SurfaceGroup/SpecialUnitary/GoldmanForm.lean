/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.AlmostComplex
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.SurfaceGroup.CupPairing
public import TauCeti.RepresentationTheory.SurfaceGroup.SpecialUnitary.GroupCohomology
import TauCeti.Algebra.Lie.Unitary.Adjoint

/-!
# Goldman's symplectic form on the deformation cohomology of the `SU(r)` relation

Let `x = (A₁, B₁, …, A_g, B_g)` be a point of the twisted relation set
`TauCeti.relationSet r ζ g`, `[A₁, B₁] ⋯ [A_g, B_g] = ζ • 1`. Its first deformation cohomology
`TauCeti.SpecialUnitaryDeformation.SurfaceH1 x`, the first-order deformations of `x` preserving
the relation modulo infinitesimal conjugation, is the first cohomology of the closed surface group
`S⁺(g, 0)` with coefficients in `𝔰𝔲(r)` twisted by the adjoint action of `x`
(`TauCeti.SpecialUnitaryDeformation.surfaceH1Equiv`). The invariant metric
`⟪X, Y⟫ = Re tr(X Yᴴ) = -Re tr(X Y)` on `𝔰𝔲(r)` is invariant for this action
(`TauCeti.SpecialUnitaryDeformation.isInvariantForm_reTraceForm_adjointRepresentation`), so the
cup product pairing of `Representation.orientableH1Pairing` gives a bilinear form on
`SurfaceH1 x`: Goldman's symplectic form
(`TauCeti.SpecialUnitaryDeformation.surfaceGoldmanForm`), the form on the tangent spaces of the
moduli space of flat connections, here twisted by the central element `ζ • 1`.

By Poincaré duality for the surface group it is nondegenerate
(`TauCeti.SpecialUnitaryDeformation.nondegenerate_surfaceGoldmanForm`), and it is alternating
(`TauCeti.SpecialUnitaryDeformation.isAlt_surfaceGoldmanForm`), at every point of every twisted
relation set. So `SurfaceH1 x` is a symplectic vector space; for a primitive `r`-th root of unity
`ζ` its dimension is `(2g - 2)(r² - 1)` (`TauCeti.SpecialUnitaryDeformation.finrank_surfaceH1`).
Rescaling the metric by a positive constant, for instance to the normalization
`-tr(X Y) / (4π²)`, rescales the form by the same constant and changes neither statement.

## Main definitions

* `TauCeti.SpecialUnitaryDeformation.surfaceGoldmanForm x`: Goldman's form on `SurfaceH1 x`.
* `TauCeti.SpecialUnitaryDeformation.surfaceSymplecticForm x`: Goldman's form on `SurfaceH1 x`,
  packaged as a `TauCeti.SymplecticForm`.

## Main results

* `TauCeti.SpecialUnitaryDeformation.surfaceGoldmanForm_mk_mk`: on classes of deformations it is
  the cup product pairing of the corresponding one-cocycles of the surface group.
* `TauCeti.SpecialUnitaryDeformation.nondegenerate_surfaceGoldmanForm`: it is nondegenerate.
* `TauCeti.SpecialUnitaryDeformation.isAlt_surfaceGoldmanForm`: it is alternating.

## References

* W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Advances in
  Mathematics 54 (1984), 200–225, §1.
* K. Wehrheim and C. T. Woodward, *Floer field theory for coprime rank and degree*,
  arXiv:1601.04924, §3 (the symplectic form on the moduli space, Remark 3.2.2).
-/

public section

open Matrix groupCohomology TauCeti.SurfaceGroup

namespace TauCeti

namespace SpecialUnitaryDeformation

variable {r g : ℕ} {ζ : ℂ}

/-- **The invariant metric is invariant for the adjoint representation of the surface group.**
The form `⟪X, Y⟫ = Re tr(X Yᴴ)` on `𝔰𝔲(r)` is preserved by the action of `S⁺(g, 0)` through the
adjoint action of `x`, the generators acting by conjugation by the inverses of the entries of
`x`: `a_j` by `Y ↦ A_j⁻¹ Y A_j` and `b_j` by `Y ↦ B_j⁻¹ Y B_j`. -/
theorem isInvariantForm_reTraceForm_adjointRepresentation (x : relationSet r ζ g) :
    Representation.IsInvariantForm (adjointRepresentation x)
      (specialUnitaryLieAlgebra (Fin r)).reTraceForm := by
  rw [Representation.isInvariantForm_iff_of_closure_eq_top (PresentedGroup.closure_range_of _)]
  rintro _ ⟨s, rfl⟩ X Y
  rcases s with j | j | j
  · rw [← Orientable.a_def, adjointRepresentation_a]
    exact (isIsometry_reTraceForm_specialUnitaryGroupAdjointRepresentation _).apply X Y
  · rw [← Orientable.b_def, adjointRepresentation_b]
    exact (isIsometry_reTraceForm_specialUnitaryGroupAdjointRepresentation _).apply X Y
  · exact j.elim0

/-- **Goldman's symplectic form on the first deformation cohomology.** For a point `x` of a twisted
relation set, the cup product pairing on the first cohomology of the surface group with
coefficients in `𝔰𝔲(r)`, for the invariant metric `⟪X, Y⟫ = Re tr(X Yᴴ)`, transported to
`SurfaceH1 x` by `TauCeti.SpecialUnitaryDeformation.surfaceH1Equiv`.

Normalization: on `𝔰𝔲(r)` the metric is `Re tr(X Yᴴ) = -tr(X Y)`, the basic inner product of
Wehrheim–Woodward (*Floer field theory for coprime rank and degree*, §3), with no factor
`1 / (4π²)`. Building the form from the rescaled metric `-tr(X Y) / (4π²)` instead divides it by
the positive constant `4π²`; this changes neither nondegeneracy nor alternation, but it does
change the cohomology class of the resulting symplectic form. -/
noncomputable def surfaceGoldmanForm (x : relationSet r ζ g) :
    LinearMap.BilinForm ℝ (SurfaceH1 x) :=
  LinearMap.BilinForm.congr (surfaceH1Equiv x).symm <|
    Representation.orientableH1Pairing (adjointRepresentation x)
      (specialUnitaryLieAlgebra (Fin r)).reTraceForm
      (isInvariantForm_reTraceForm_adjointRepresentation x)

/-- On the classes of two deformations, Goldman's form is the cup product pairing of the
corresponding one-cocycles of the surface group. -/
@[simp]
theorem surfaceGoldmanForm_mk_mk (x : relationSet r ζ g) (w w' : surfaceCocycles x) :
    surfaceGoldmanForm x (Submodule.Quotient.mk w) (Submodule.Quotient.mk w') =
      Representation.orientableCocyclesPairing (adjointRepresentation x)
        (specialUnitaryLieAlgebra (Fin r)).reTraceForm (surfaceCocyclesEquiv x w)
        (surfaceCocyclesEquiv x w') := by
  rw [surfaceGoldmanForm, LinearMap.BilinForm.congr_apply, LinearEquiv.symm_symm,
    surfaceH1Equiv_mk, surfaceH1Equiv_mk, Representation.orientableH1Pairing_H1π]

/-- **Goldman's form is nondegenerate**, at every point of every twisted relation set: this is
Poincaré duality for the first cohomology of the surface group. -/
theorem nondegenerate_surfaceGoldmanForm (x : relationSet r ζ g) :
    (surfaceGoldmanForm x).Nondegenerate :=
  (LinearMap.BilinForm.nondegenerate_congr_iff _).2 <|
    Representation.nondegenerate_orientableH1Pairing _ (LieSubalgebra.nondegenerate_reTraceForm _)

/-- **Goldman's form is alternating**, so together with
`TauCeti.SpecialUnitaryDeformation.nondegenerate_surfaceGoldmanForm` it makes the first
deformation cohomology a symplectic vector space. -/
theorem isAlt_surfaceGoldmanForm (x : relationSet r ζ g) : (surfaceGoldmanForm x).IsAlt :=
  fun w ↦ by
    rw [surfaceGoldmanForm, LinearMap.BilinForm.congr_apply]
    exact Representation.isAlt_orientableH1Pairing (.of_ne_zero two_ne_zero) _
      (LieSubalgebra.isSymm_reTraceForm _) _

/-- **The first deformation cohomology is a symplectic vector space.** Goldman's form
`TauCeti.SpecialUnitaryDeformation.surfaceGoldmanForm` on the first deformation cohomology of a
point of a twisted relation set, as a symplectic form: it is alternating and nondegenerate. -/
noncomputable def surfaceSymplecticForm (x : relationSet r ζ g) : SymplecticForm (SurfaceH1 x) where
  toBilinForm := surfaceGoldmanForm x
  isAlt := isAlt_surfaceGoldmanForm x
  nondegenerate := nondegenerate_surfaceGoldmanForm x

@[simp]
theorem surfaceSymplecticForm_toBilinForm (x : relationSet r ζ g) :
    (surfaceSymplecticForm x).toBilinForm = surfaceGoldmanForm x := (rfl)

theorem surfaceSymplecticForm_apply (x : relationSet r ζ g) (p q : SurfaceH1 x) :
    surfaceSymplecticForm x p q = surfaceGoldmanForm x p q := (rfl)

end SpecialUnitaryDeformation

end TauCeti
