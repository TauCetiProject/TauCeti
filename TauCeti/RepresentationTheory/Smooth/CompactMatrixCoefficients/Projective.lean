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
# Lifting and extension for irreducible compact representations

Let `𝕜` be a star-ordered field, for instance `ℚ`, `ℝ` or `ℂ` (for `ℂ` with the order of the scope
`ComplexOrder`), and let `ρ` be an irreducible smooth representation over `𝕜` of a topological group
`G` with compactly supported matrix coefficients. For an open subgroup `K` and a linear form `l ≠ 0`
fixed by `K`, the subgroup `K` is compact, and the matrix coefficients of `l` give an intertwining
map from `ρ` to the permutation representation on `G ⧸ K`
(`Representation.cosetMatrixCoefficient`).

Suppose moreover that the compact open subgroups of `G` form a neighbourhood basis of `1`. Then
such `K` and `l` exist if `ρ` is irreducible, and the map has a left inverse `[g K] ↦ ρ(g) v` for a
suitable vector `v` fixed by `K`. So `ρ` is a direct summand of the permutation representation on
`G ⧸ K`, and intertwining maps out of `ρ` lift along surjections of smooth representations. The
smooth dual of `ρ` is again irreducible and compact, and therefore intertwining maps into `ρ` extend
along injections of smooth representations. In particular `ρ` is injective in the category of smooth
representations. Every compact representation is projective there, irreducible or not
(`TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients.Semisimple`).

## Main results

* `Representation.exists_cosetLift_comp_cosetMatrixCoefficient_eq_id`: for an irreducible compact
  representation over a star-ordered field, this map has a left inverse.
* `Representation.HasCompactMatrixCoefficients.exists_comp_eq_of_surjective_of_isIrreducible` and
  `Representation.HasCompactMatrixCoefficients.exists_comp_eq_of_injective`: the lifting and the
  extension property of an irreducible compact representation.
* `TauCeti.SmoothRep.injective_of_hasCompactMatrixCoefficients`: an irreducible compact
  representation over a star-ordered field is injective among the smooth representations, if the
  compact open subgroups form a neighbourhood basis of `1`.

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

/-- **Lifting out of an irreducible compact representation**: over a star-ordered field, an
intertwining map from an irreducible compact representation to a quotient of a smooth representation
lifts, if the compact open subgroups of `G` form a neighbourhood basis of `1`. -/
theorem HasCompactMatrixCoefficients.exists_comp_eq_of_surjective_of_isIrreducible
    [HasCompactMatrixCoefficients ρ] [ρ.IsIrreducible] (hG : TauCeti.HasCofinalUnitProOrder 𝕜 G)
    {U U' : Type*} [AddCommGroup U] [Module 𝕜 U] [AddCommGroup U'] [Module 𝕜 U']
    {σ : Representation 𝕜 G U} {τ : Representation 𝕜 G U'} [IsSmooth σ]
    (p : σ.IntertwiningMap τ) (hp : Surjective p) (f : ρ.IntertwiningMap τ) :
    ∃ g : ρ.IntertwiningMap σ, p.comp g = f := by
  have := isAdmissible (ρ := ρ) hG
  -- The smooth dual is irreducible, so it contains a nonzero linear form.
  have := (IsIrreducible.smoothDual (ρ := ρ) ‹_› hG).nontrivial
  obtain ⟨⟨l, hls⟩, hl0⟩ := exists_ne (0 : ρ.dual.smoothVectors.toSubmodule)
  obtain ⟨N, hN⟩ := mem_smoothVectors_iff_exists_openSubgroup.1 hls
  obtain ⟨K, hK, hKu, hKN⟩ := hG.exists_le N
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hKl : (K : Subgroup G) ≤ ρ.dual.stabilizer l := fun _ hx ↦ hN (hKN hx)
  -- `ρ` is a retract of `𝕜[G ⧸ K]`, and maps out of `𝕜[G ⧸ K]` lift by averaging over `K`.
  obtain ⟨v, hv, h⟩ := exists_cosetLift_comp_cosetMatrixCoefficient_eq_id K hKl
    fun h ↦ hl0 (Subtype.ext h)
  have hfv : f v ∈ invariants (τ.comp (K : Subgroup G).subtype) :=
    mem_invariants_comp_subtype_iff.2 fun k hk ↦ by
      rw [mem_stabilizer, ← f.isIntertwining, mem_stabilizer.1 (hv hk)]
  have hσ : IsSmooth (σ.comp (K : Subgroup G).subtype) := inferInstance
  obtain ⟨u, hu⟩ := IntertwiningMap.invariantsMap_surjective hKu
    (p.res (K : Subgroup G).subtype) (by rwa [IntertwiningMap.coe_res]) ⟨f v, hfv⟩
  replace hu : p u = f v := by simpa using congrArg Subtype.val hu
  refine ⟨(σ.cosetLift K u (mem_invariants_comp_subtype_iff.1 u.property)).comp
    (ρ.cosetMatrixCoefficient K l hKl), ?_⟩
  have hpu : p.comp (σ.cosetLift K u (mem_invariants_comp_subtype_iff.1 u.property)) =
      f.comp (ρ.cosetLift K v hv) := by
    refine (ofMulActionQuotientMapEquiv τ (K : Subgroup G)).injective (Subtype.ext ?_)
    simp [hu]
  exact IntertwiningMap.ext <| LinearMap.ext fun w ↦ by
    simpa using congr($hpu (ρ.cosetMatrixCoefficient K l hKl w)).trans (congrArg f congr($h w))

/-- **Extension into an irreducible compact representation**: over a star-ordered field, an
intertwining map from a subrepresentation of a smooth representation to an irreducible compact
representation extends, if the compact open subgroups of `G` form a neighbourhood basis of `1`. -/
theorem HasCompactMatrixCoefficients.exists_comp_eq_of_injective [HasCompactMatrixCoefficients ρ]
    [ρ.IsIrreducible] (hG : TauCeti.HasCofinalUnitProOrder 𝕜 G)
    {U U' : Type*} [AddCommGroup U] [Module 𝕜 U] [AddCommGroup U'] [Module 𝕜 U']
    {σ : Representation 𝕜 G U} {τ : Representation 𝕜 G U'} [IsSmooth σ]
    (i : τ.IntertwiningMap σ) (hi : Injective i) (f : τ.IntertwiningMap ρ) :
    ∃ g : σ.IntertwiningMap ρ, g.comp i = f := by
  have : IsAdmissible ρ := isAdmissible hG
  have : IsSmooth τ := .of_injective i hi
  have : HasCompactMatrixCoefficients (V := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual :=
    smoothDual hG
  have : IsIrreducible (V := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual :=
    IsIrreducible.smoothDual (ρ := ρ) ‹_› hG
  -- Lift the transpose of `f` along the transpose of `i`, and transpose back.
  obtain ⟨g, hg⟩ := exists_comp_eq_of_surjective_of_isIrreducible
    (V := ρ.dual.smoothVectors.toSubmodule) (U := σ.dual.smoothVectors.toSubmodule)
    (U' := τ.dual.smoothVectors.toSubmodule) (ρ := ρ.smoothDual) hG i.smoothDualMap
    (i.smoothDualMap_surjective_of_injective hi hG) f.smoothDualMap
  refine ⟨(ρ.smoothBidualEquiv hG).symm.toIntertwiningMap.comp (smoothDualHomEquiv _ _ g),
    IntertwiningMap.ext <| LinearMap.ext fun v ↦ (ρ.smoothBidualEquiv hG).injective ?_⟩
  refine Subtype.ext <| LinearMap.ext fun l ↦ ?_
  simpa using congr(($hg l : Dual 𝕜 U') v)

end Representation

open CategoryTheory Representation

universe u v

namespace TauCeti.SmoothRep

variable {𝕜 : Type u} [Field 𝕜] [StarRing 𝕜] [PartialOrder 𝕜] [StarOrderedRing 𝕜]
  {G : Type v} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- **An irreducible compact representation over a star-ordered field**, for instance over `ℚ`, `ℝ`
or `ℂ`, **is injective** in the category of smooth representations, if the
compact open subgroups of `G` form a neighbourhood basis of `1`. -/
theorem injective_of_hasCompactMatrixCoefficients (hG : HasCofinalUnitProOrder 𝕜 G)
    (W : SmoothRep.{max u v} 𝕜 G) [HasCompactMatrixCoefficients W.obj.ρ]
    [W.obj.ρ.IsIrreducible] : CategoryTheory.Injective W where
  factors {X Y} f i _ := by
    obtain ⟨g, hg⟩ := HasCompactMatrixCoefficients.exists_comp_eq_of_injective hG i.hom.hom
      ((mono_iff_injective i).1 ‹_›) f.hom.hom
    exact ⟨ObjectProperty.homMk (Rep.ofHom g), ObjectProperty.hom_ext _ (Rep.hom_ext hg)⟩

end TauCeti.SmoothRep
