/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Star.Basic
public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients
public import TauCeti.RepresentationTheory.Smooth.Projective
import TauCeti.LinearAlgebra.SesquilinearForm.Separating
import TauCeti.RepresentationTheory.OfMulAction.SesquilinearForm
import TauCeti.RepresentationTheory.Smooth.Dual.Annihilator
import TauCeti.RepresentationTheory.Smooth.Dual.Biduality
import TauCeti.RepresentationTheory.Smooth.Dual.Exact
import TauCeti.RepresentationTheory.Smooth.Dual.SesquilinearForm

/-!
# Irreducible compact representations are projective and injective

Let `𝕜` be a star-ordered field, for instance `ℚ`, `ℝ` or `ℂ` (for `ℂ` with the order of the scope
`ComplexOrder`), and let `ρ` be an irreducible smooth representation over `𝕜` of a topological group
`G` with compactly supported matrix coefficients. For an open subgroup `K` and a linear form `l ≠ 0`
fixed by `K`, the subgroup `K` is compact, and the matrix coefficients of `l` give an intertwining
map from `ρ` to the permutation representation on `G ⧸ K`
(`Representation.cosetMatrixCoefficient`).

Suppose moreover that `G` has a compact open subgroup. Then such `K` and `l` exist if `ρ` is
irreducible, and the map has a left inverse `[g K] ↦ ρ(g) v` for a suitable vector `v` fixed by `K`.
So `ρ` is a direct summand of the permutation representation on `G ⧸ K`, which is projective. The
smooth dual of `ρ` is again irreducible and compact, and therefore `ρ` is injective as well.

## Main results

* `Representation.exists_cosetLift_comp_cosetMatrixCoefficient_eq_id`: for an irreducible compact
  representation over a star-ordered field, this map has a left inverse.
* `TauCeti.SmoothRep.projective_of_hasCompactMatrixCoefficients` and
  `TauCeti.SmoothRep.injective_of_hasCompactMatrixCoefficients`: an irreducible compact
  representation over a star-ordered field is projective and injective among the smooth
  representations, if the group has a compact open subgroup.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §5, pp. 22–26.
-/

public section

open Function Module
open MonoidAlgebra (sesqForm sesqForm_self_eq_zero sesqForm_single_right star_sesqForm)
open scoped MonoidAlgebra

namespace Representation

variable {𝕜 G V : Type*} [Field 𝕜] [StarRing 𝕜] [PartialOrder 𝕜] [StarOrderedRing 𝕜]
  [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup V] [Module 𝕜 V] {ρ : Representation 𝕜 G V}

/-- **An irreducible compact representation splits off a permutation representation.** Over a
star-ordered field, for instance `ℚ`, `ℝ` or `ℂ`, let `ρ` be irreducible with compactly supported
matrix coefficients, and let `l ≠ 0` be a linear form fixed by the open subgroup `K`. Then there is
a vector `v` fixed by `K` such that `[g K] ↦ ρ g v` is a left inverse of the map given by the matrix
coefficients of `l`. The subgroup `K` is then compact
(`Representation.HasCompactMatrixCoefficients.isCompact_of_le_stabilizer_dual`). -/
theorem exists_cosetLift_comp_cosetMatrixCoefficient_eq_id [HasCompactMatrixCoefficients ρ]
    [ρ.IsIrreducible] (K : OpenSubgroup G)
    {l : Dual 𝕜 V} (hl : (K : Subgroup G) ≤ ρ.dual.stabilizer l) (hl0 : l ≠ 0) :
    ∃ (v : V) (hv : (K : Subgroup G) ≤ ρ.stabilizer v),
      (ρ.cosetLift K v hv).comp (ρ.cosetMatrixCoefficient K l hl) = IntertwiningMap.id ρ := by
  have : CompactSpace K := isCompact_iff_compactSpace.1
    (HasCompactMatrixCoefficients.isCompact_of_le_stabilizer_dual hl hl0)
  have : CharZero 𝕜 := AddMonoidWithOne.toCharZero
  have : SeparatelyContinuousMul K := (K : Subgroup G).toSubmonoid.separatelyContinuousMul
  have := HasCompactMatrixCoefficients.finiteDimensional_invariants (ρ := ρ) K
    (TauCeti.hasUnitProOrder_of_algebra 𝕜)
  let i := ρ.cosetMatrixCoefficient K l hl
  have hi : Injective i := (IsIrreducible.injective_or_eq_zero i).resolve_right
    fun h ↦ hl0 ((ρ.cosetMatrixCoefficient_eq_zero_iff K l hl).1 h)
  -- The form on the permutation representation restricts to a definite invariant form on `ρ`.
  let B := (sesqForm.comp i.toLinearMap).compl₂ i.toLinearMap
  have hdef (x : V) (hx : x ≠ 0) : B x x ≠ 0 :=
    fun h ↦ hx ((map_eq_zero_iff i hi).1 (sesqForm_self_eq_zero.1 h))
  obtain ⟨v, hv, hvl⟩ :=
    (isInvariantSesqForm_sesqForm.comp_compl₂ i).exists_forall_apply_eq hdef K.toSubgroup hl
  replace hvl (w : V) : sesqForm (i v) (i w) = l w := by
    simpa only [LinearMap.compl₂_apply, LinearMap.comp_apply,
      IntertwiningMap.toLinearMap_apply] using hvl w
  refine ⟨v, hv, IntertwiningMap.ext (LinearMap.ext fun w ↦ ?_)⟩
  -- The left inverse is adjoint to `i`.
  have hadj (w' : V) (f : 𝕜[G ⧸ (K : Subgroup G)]) :
      sesqForm (i w') (i (ρ.cosetLift K v hv f)) = sesqForm (i w') f := by
    induction f using MonoidAlgebra.induction_linear with
    | zero => simp
    | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | single x r =>
      induction x using QuotientGroup.induction_on with | H g =>
      have h : sesqForm (i (ρ g v)) (i w') = l (ρ g⁻¹ w') := by
        rw [i.isIntertwining, isInvariantSesqForm_sesqForm.apply_left, ← i.isIntertwining, hvl]
      rw [cosetLift_single, map_smul, map_smul, ← star_sesqForm, h,
        sesqForm_single_right, coeff_cosetMatrixCoefficient_apply, smul_eq_mul]
  -- The form is definite on the image of `i`, so the pairings determine a vector of `ρ`.
  simp only [IntertwiningMap.toLinearMap_apply, IntertwiningMap.comp_apply,
    IntertwiningMap.id_apply]
  exact LinearMap.eq_of_forall_sesq_eq (B := B.flip) hdef fun y ↦ hadj y (i w)

end Representation

open CategoryTheory Opposite Representation

universe u v

namespace TauCeti.SmoothRep

variable {𝕜 : Type u} [Field 𝕜] [StarRing 𝕜] [PartialOrder 𝕜] [StarOrderedRing 𝕜]
  {G : Type v} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

variable (𝕜) in
/-- A star-ordered field has characteristic zero, so every compact open subgroup has invertible
pro-order in it. -/
private theorem hasUnitProOrder_of_isCompact {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G)) :
    HasUnitProOrder 𝕜 U₀ :=
  have : CompactSpace U₀ := isCompact_iff_compactSpace.1 hU₀
  have : CharZero 𝕜 := AddMonoidWithOne.toCharZero
  have : SeparatelyContinuousMul U₀ := (U₀ : Subgroup G).toSubmonoid.separatelyContinuousMul
  hasUnitProOrder_of_algebra 𝕜

/-- **An irreducible compact representation over a star-ordered field**, for instance over `ℚ`, `ℝ`
or `ℂ`, **is projective** in the category of smooth representations, if `G`
has a compact open subgroup. -/
theorem projective_of_hasCompactMatrixCoefficients {U₀ : OpenSubgroup G}
    (hU₀ : IsCompact (U₀ : Set G)) (W : SmoothRep.{max u v} 𝕜 G)
    [HasCompactMatrixCoefficients W.obj.ρ] [W.obj.ρ.IsIrreducible] :
    CategoryTheory.Projective W := by
  have hA := hasUnitProOrder_of_isCompact 𝕜 hU₀
  have := HasCompactMatrixCoefficients.isAdmissible (ρ := W.obj.ρ) hU₀ hA
  -- The smooth dual is irreducible, so it contains a nonzero linear form.
  have := (IsIrreducible.smoothDual (ρ := W.obj.ρ) ‹_› hU₀ hA).nontrivial
  obtain ⟨⟨l, hls⟩, hl0⟩ := exists_ne (0 : W.obj.ρ.dual.smoothVectors.toSubmodule)
  obtain ⟨U, hU⟩ := mem_smoothVectors_iff_exists_openSubgroup.1 hls
  obtain ⟨K, ⟨hK, hKu⟩, hKU⟩ := hA.exists_openSubgroup_le hU₀ U
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hKl : (K : Subgroup G) ≤ W.obj.ρ.dual.stabilizer l := fun _ hx ↦ hU (hKU hx)
  obtain ⟨v, hv, h⟩ := exists_cosetLift_comp_cosetMatrixCoefficient_eq_id K
    hKl fun h ↦ hl0 (Subtype.ext h)
  have := projective_ofMulAction_quotient (A := 𝕜) K hKu
  let r : Retract W (SmoothRep.of (ofMulAction 𝕜 G (G ⧸ (K : Subgroup G)))) :=
    { i := ObjectProperty.homMk (Rep.ofHom (W.obj.ρ.cosetMatrixCoefficient K l hKl))
      r := ObjectProperty.homMk (Rep.ofHom (W.obj.ρ.cosetLift K v hv))
      retract := ObjectProperty.hom_ext _ (Rep.hom_ext h) }
  exact r.projective

private theorem projective_smoothDualObj {U₀ : OpenSubgroup G}
    (hU₀ : IsCompact (U₀ : Set G)) (W : SmoothRep.{max u v} 𝕜 G)
    [HasCompactMatrixCoefficients W.obj.ρ] [W.obj.ρ.IsIrreducible] :
    CategoryTheory.Projective (smoothDualObj.{v} W) := by
  have hA := hasUnitProOrder_of_isCompact 𝕜 hU₀
  have hW : IsAdmissible W.obj.ρ :=
    HasCompactMatrixCoefficients.isAdmissible (ρ := W.obj.ρ) hU₀ hA
  have : HasCompactMatrixCoefficients (smoothDualObj.{v} W).obj.ρ :=
    HasCompactMatrixCoefficients.smoothDual (ρ := W.obj.ρ) hU₀ hA
  have : (smoothDualObj.{v} W).obj.ρ.IsIrreducible :=
    IsIrreducible.smoothDual (ρ := W.obj.ρ) ‹_› hU₀ hA
  exact projective_of_hasCompactMatrixCoefficients hU₀ (smoothDualObj.{v} W)

/-- **An irreducible compact representation over a star-ordered field**, for instance over `ℚ`, `ℝ`
or `ℂ`, **is injective** in the category of smooth representations, if `G`
has a compact open subgroup. -/
theorem injective_of_hasCompactMatrixCoefficients {U₀ : OpenSubgroup G}
    (hU₀ : IsCompact (U₀ : Set G)) (W : SmoothRep.{max u v} 𝕜 G)
    [HasCompactMatrixCoefficients W.obj.ρ] [W.obj.ρ.IsIrreducible] :
    CategoryTheory.Injective W := by
  have hA := hasUnitProOrder_of_isCompact 𝕜 hU₀
  have := HasCompactMatrixCoefficients.isAdmissible (ρ := W.obj.ρ) hU₀ hA
  have := projective_smoothDualObj hU₀ W
  -- `W` is admissible, so it is isomorphic to its smooth bidual.
  exact .of_iso (smoothBidualIso.{v} hU₀ hA W).symm
    (injective_smoothDualObj hU₀ hA (smoothDualObj.{v} W))

end TauCeti.SmoothRep
