/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactSupport
public import TauCeti.Topology.Algebra.Group.LocallyConstant.CompactSupport
import TauCeti.Data.Finsupp.MapDomain
import TauCeti.LinearAlgebra.Finsupp.LMapDomain

/-!
# Translation of test functions which come from `G ⧸ U`

Let `U` be a compact open subgroup of a topological group `G`. A finitely supported function `φ` on
`G ⧸ U` gives the test function `x ↦ φ (x U)` on `G`
(`LocallyConstant.compactlySupported.ofQuotient`), and the test functions which arise in this way
are those invariant under right translation by `U`. This file describes the left and right
translates of these test functions, and their classes in the coinvariants under left translation.

## Main results

* `TauCeti.compactlySupportedRep_ofQuotient`: the map `φ ↦ (x ↦ φ (x U))` commutes with left
  translation.
* `TauCeti.compactlySupportedRightRep_ofQuotient`: its values are fixed by right translation by `U`.
* `LocallyConstant.compactlySupported.ofQuotient_sub_single_mem_coinvariantsKer`: modulo left
  translations, the test function of `φ` is the indicator function of `U` times the sum of the
  values of `φ`.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §3.
-/

public section

open LocallyConstant

namespace TauCeti

variable {R G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

section Semiring

variable [Semiring R] [AddCommMonoid M] [Module R M]

/-- Left translation by `g` of the test function attached to a finitely supported function on
`G ⧸ U` is translation by `g` on `G ⧸ U`. -/
@[simp]
theorem compactlySupportedRep_ofQuotient {U : OpenSubgroup G} (hU : IsCompact (U : Set G)) (g : G)
    (φ : G ⧸ (U : Subgroup G) →₀ M) :
    compactlySupportedRep R G G M g (compactlySupported.ofQuotient R U hU φ) =
      compactlySupported.ofQuotient R U hU (φ.mapDomain (g • ·)) := by
  ext x
  have h := Finsupp.mapDomain_apply_of_injective (MulAction.injective g) φ
    (g⁻¹ • (x : G ⧸ (U : Subgroup G)))
  rw [smul_inv_smul] at h
  rw [compactlySupportedRep_apply_coe, compactlySupported.ofQuotient_apply,
    compactlySupported.ofQuotient_apply, h, MulAction.Quotient.smul_coe]

/-- The test function attached to a finitely supported function on `G ⧸ U` is fixed by right
translation by `U`. -/
theorem compactlySupportedRightRep_ofQuotient {U : OpenSubgroup G} (hU : IsCompact (U : Set G))
    {u : G} (hu : u ∈ U) (φ : G ⧸ (U : Subgroup G) →₀ M) :
    compactlySupportedRightRep R G M u (compactlySupported.ofQuotient R U hU φ) =
      compactlySupported.ofQuotient R U hU φ :=
  compactlySupported.ext fun x ↦ (compactlySupportedRightRep_apply_coe u _ x).trans <|
    (compactlySupported.mem_range_ofQuotient_iff hU).1 ⟨φ, rfl⟩ u hu x

end Semiring

/-- Modulo left translations, a test function invariant under right translation by a compact open
subgroup `U` is the function supported on `U` whose value there is the sum of its values on the
cosets of `U`. -/
theorem _root_.LocallyConstant.compactlySupported.ofQuotient_sub_single_mem_coinvariantsKer
    [CommRing R] [AddCommGroup M] [Module R M] {U : OpenSubgroup G}
    (hU : IsCompact (U : Set G)) (φ : G ⧸ (U : Subgroup G) →₀ M) :
    compactlySupported.ofQuotient R U hU
        (φ - .single ((1 : G) : G ⧸ (U : Subgroup G)) (φ.sum fun _ m ↦ m)) ∈
      Representation.Coinvariants.ker (compactlySupportedRep R G G M) := by
  -- The sum of the values of the function on `G ⧸ U` is zero, so it is a combination of differences
  -- of functions supported on one coset each, with the same value.
  have h : φ - .single ((1 : G) : G ⧸ (U : Subgroup G)) (φ.sum fun _ m ↦ m) ∈
      LinearMap.ker (Finsupp.lmapDomain M R fun _ : G ⧸ (U : Subgroup G) ↦ ()) := by
    rw [LinearMap.mem_ker, map_sub, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_const, Finsupp.mapDomain_single, sub_self]
  rw [Finsupp.ker_lmapDomain] at h
  refine Submodule.span_le (p := (Representation.Coinvariants.ker
    (compactlySupportedRep R G G M)).comap (compactlySupported.ofQuotient R U hU)) |>.2 ?_ h
  rintro _ ⟨x, y, m, -, rfl⟩
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G y x
  rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, ← Finsupp.mapDomain_single (f := (g • ·)),
    ← compactlySupportedRep_ofQuotient]
  exact Representation.Coinvariants.sub_mem_ker g _

end TauCeti
