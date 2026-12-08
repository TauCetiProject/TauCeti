/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.LocalEvaluation
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
public import TauCeti.Topology.VectorBundle.Orientation.EulerClass

/-!
# Local indices of a section and the Euler number

Let `M` be a topological manifold of dimension `n + 1` without boundary, with a homological
orientation `oM`, and let `E → M` be a real vector bundle of rank `n + 1` with an orientation `o`.
Let `s` be a continuous section of `E`, and let `z` be a point with an open neighbourhood `U`
containing no zero of `s` other than `z`. Then `s` restricts to a map of pairs
`(U, U ∖ {z}) ⟶ (E, E₀)` into the Thom pair, along which the Thom class
`U_E ∈ Hⁿ⁺¹(E, E₀; ℤ)` pulls back to a class of `Hⁿ⁺¹(U, U ∖ {z}; ℤ)`. The *local index* of `s`
at `z` (`TauCeti.VectorBundleOrientation.sectionIndex`) is the Kronecker pairing of this class with
the local orientation `oM z ∈ Hₙ₊₁(M, M ∖ {z}; ℤ)`, read in `Hₙ₊₁(U, U ∖ {z}; ℤ)` through excision:
the local evaluation of the Thom class along `s`, viewed as a map `M → E`
(`TauCeti.HomologicalOrientation.localEval`). It does not depend on `U`
(`TauCeti.VectorBundleOrientation.sectionIndex_eq`), and reversing either orientation negates it.

For `M` compact and `s` with finitely many zeros, the Euler class of `E` evaluated on the
fundamental class of `M` is the sum of the local indices of `s` at its zeros
(`TauCeti.VectorBundleOrientation.evalFundamentalClass_eulerClass_eq_sum_sectionIndex`):
`⟨e(E), [M]⟩ = ∑_{s z = 0} ind_z(s)`. The zero section is homotopic to `s` through `t • s`
(`TauCeti.zeroSectionHomotopy`), so the Euler class is the pull-back along `s` of the image of the
Thom class in `Hⁿ⁺¹(E; ℤ)`, and the formula is the sum formula for local evaluations
(`TauCeti.HomologicalOrientation.evalFundamentalClass_singularCohomologyπ_eq_sum_localEval`), for
the pair `(E, E₀)` and the map `s : M → E`, whose preimage of the zero section is the zero set of
`s`.

## Main definitions

* `TauCeti.VectorBundleOrientation.sectionIndex`: the local index of a section at a point.

## Main results

* `TauCeti.VectorBundleOrientation.sectionIndex_eq`: the local index is the pairing along any open
  neighbourhood containing no other zero; at a point without such a neighbourhood it is `0`
  (`TauCeti.VectorBundleOrientation.sectionIndex_of_not_isolated`), and so it is at a point where
  the section is nonzero (`TauCeti.VectorBundleOrientation.sectionIndex_of_ne_zero`).
* `TauCeti.VectorBundleOrientation.sectionIndex_neg` and
  `TauCeti.VectorBundleOrientation.sectionIndex_neg_manifold`: reversing the orientation of the
  bundle or of the manifold negates the local index.
* `TauCeti.VectorBundleOrientation.evalFundamentalClass_eulerClass_eq_sum_sectionIndex`: the
  Euler number is the sum of the local indices.

## Implementation notes

The manifold and the bundle live in `Type`, as for the fundamental class
(`TauCeti.HomologicalOrientation.fundamentalClass`), and integral coefficients are `ULift ℤ`, as
for the Thom class; the local index is the underlying integer. At a point that is an accumulation
point of zeros of `s`, the local index is `0` by convention.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §11 (the Euler class as the obstruction class of a section, evaluated through
  its zeros).
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3 (fundamental classes along compact sets, Lemma 3.27).
* G. E. Bredon, *Topology and Geometry*, Graduate Texts in Mathematics 139, Springer (1993),
  Chapter VI, §12 (the Euler class and indices of sections).
-/

public section

noncomputable section

open Bundle CategoryTheory Module Set

namespace TauCeti

namespace VectorBundleOrientation

variable {M E' : Type} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [ChartedSpace E' M] {n : ℕ}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {E : M → Type}
  [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  (o : VectorBundleOrientation F E (Fin (n + 1))) (hF : finrank ℝ F = n + 1)
  (oM : HomologicalOrientation M E' (n + 1)) {s : ∀ x, E x}
  (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x))

/-- **The local index of a section at a point.** Let `s` be a continuous section of an oriented
vector bundle `E` of rank `n + 1` over a manifold `M` with orientation `oM`, of dimension `n + 1`.
If `z` has an open neighbourhood `U` containing no zero of `s` other than `z`, then `s` restricts
to a map of pairs `(U, U ∖ {z}) ⟶ (E, E₀)`, and the local index of `s` at `z` is the Kronecker
pairing of the pull-back along it of the Thom class `U_E ∈ Hⁿ⁺¹(E, E₀; ℤ)` with the local
orientation `oM z ∈ Hₙ₊₁(M, M ∖ {z}; ℤ)`, read in `Hₙ₊₁(U, U ∖ {z}; ℤ)` through excision: the
local evaluation of the Thom class along `s` (`TauCeti.HomologicalOrientation.localEval`). It does
not depend on `U` (`TauCeti.VectorBundleOrientation.sectionIndex_eq`). At a point which is an
accumulation point of zeros of `s` it is `0` by convention. -/
def sectionIndex (z : M) : ℤ :=
  (oM.localEval (ModuleCat.of ℤ (ULift.{0} ℤ)) (o.thomClass hF) ⟨_, hs⟩ z).down

/-- At a point which is not an isolated zero of `s`, that is, without an open neighbourhood
containing no zero of `s` other than itself, the local index is `0`. At a point where `s` is
nonzero, see `TauCeti.VectorBundleOrientation.sectionIndex_of_ne_zero`. -/
theorem sectionIndex_of_not_isolated {z : M}
    (h : ¬ ∃ U, IsOpen U ∧ z ∈ U ∧ ∀ x ∈ U, s x = 0 → x = z) : o.sectionIndex hF oM hs z = 0 := by
  rw [sectionIndex, oM.localEval_of_not_isolated _ _ _ fun ⟨U, hU, hz, hUz⟩ ↦
    h ⟨U, hU, hz, fun x hx h0 ↦ hUz x hx fun hx₀ ↦ mem_zeroSectionCompl.1 hx₀ h0⟩,
    ULift.zero_down]

/-- **The local index along any isolating neighbourhood.** For an open neighbourhood `U` of `z`
containing no zero of `s` other than `z`, the local index of `s` at `z` is the Kronecker pairing
of the pull-back of the Thom class along `s : (U, U ∖ {z}) ⟶ (E, E₀)` with the local orientation
`oM z`, read in `Hₙ₊₁(U, U ∖ {z}; ℤ)` through excision. -/
theorem sectionIndex_eq {z : M} {U : Set M} (hU : IsOpen U) (hz : z ∈ U)
    (hUz : ∀ x ∈ U, s x = 0 → x = z) :
    o.sectionIndex hF oM hs z =
      (((TopPair.ofSubset ({⟨z, hz⟩}ᶜ : Set (TopCat.of U))).singularKronecker ℤ (n + 1)
        (TopPair.singularCohomologyMap
          (thomPairMapOfNeZero ⟨fun x : U ↦ TotalSpace.mk' F x.val (s x.val),
            hs.comp continuous_subtypeVal⟩ (S := {⟨z, hz⟩})
            fun x hx h0 ↦ hx (Subtype.ext (hUz x.val x.property h0)))
          (n + 1) (o.thomClass hF))).hom
        ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ))
          hU.isOpenEmbedding_subtypeVal ⟨z, hz⟩ (n + 1)).inv (oM z).val)).down := by
  have hUz' : ∀ x ∈ U, TotalSpace.mk' F x (s x) ∉ zeroSectionCompl F E → x = z :=
    fun x hx h0 ↦ hUz x hx (by_contra fun hx₀ ↦ h0 (mem_zeroSectionCompl.2 hx₀))
  -- `s` restricted to `U`, as a map of pairs into `(E, E₀)`, is `thomPairMapOfNeZero`.
  have hmap : TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.restrict U ⟨_, hs⟩))
      (ContinuousMap.mapsTo_restrict_compl_singleton _ hz hUz') =
      thomPairMapOfNeZero ⟨fun x : U ↦ TotalSpace.mk' F x.val (s x.val),
        hs.comp continuous_subtypeVal⟩ (S := {⟨z, hz⟩})
        fun x hx h0 ↦ hx (Subtype.ext (hUz x.val x.property h0)) :=
    TopPair.hom_ext_of_fst _ <| TopCat.ext fun x ↦ (TopPair.ofSubsetMap_fst_apply _ _ x).trans
      (thomPairMapOfNeZero_fst_apply _ _ x).symm
  rw [sectionIndex, oM.localEval_eq _ _ _ hU hz hUz', hmap]

/-- At a point where `s` is nonzero, the local index of `s` is `0`. -/
theorem sectionIndex_of_ne_zero {z : M} (h : s z ≠ 0) : o.sectionIndex hF oM hs z = 0 := by
  rw [sectionIndex, oM.localEval_of_mem _ _ _ (mem_zeroSectionCompl.2 h), ULift.zero_down]

/-- **Reversing the orientation of the bundle negates the local index.** -/
@[simp]
theorem sectionIndex_neg (z : M) : (-o).sectionIndex hF oM hs z = -o.sectionIndex hF oM hs z := by
  by_cases h : ∃ U, IsOpen U ∧ z ∈ U ∧ ∀ x ∈ U, s x = 0 → x = z
  · obtain ⟨U, hU, hz, hUz⟩ := h
    rw [sectionIndex_eq (-o) hF oM hs hU hz hUz, sectionIndex_eq o hF oM hs hU hz hUz,
      thomClass_neg, map_neg, map_neg]
    simp only [ModuleCat.hom_neg, LinearMap.neg_apply, ULift.neg_down]
  · rw [sectionIndex_of_not_isolated _ _ _ _ h, sectionIndex_of_not_isolated _ _ _ _ h, neg_zero]

/-- **Reversing the orientation of the manifold negates the local index.** -/
@[simp]
theorem sectionIndex_neg_manifold (z : M) :
    o.sectionIndex hF (-oM) hs z = -o.sectionIndex hF oM hs z := by
  by_cases h : ∃ U, IsOpen U ∧ z ∈ U ∧ ∀ x ∈ U, s x = 0 → x = z
  · obtain ⟨U, hU, hz, hUz⟩ := h
    rw [sectionIndex_eq o hF (-oM) hs hU hz hUz, sectionIndex_eq o hF oM hs hU hz hUz,
      HomologicalOrientation.neg_apply, LocalOrientation.coe_neg, map_neg, map_neg]
    simp only [ULift.neg_down]
  · rw [sectionIndex_of_not_isolated _ _ _ _ h, sectionIndex_of_not_isolated _ _ _ _ h, neg_zero]

/-- **The Euler number is the sum of the local indices.** Let `M` be a compact manifold of
dimension `n + 1` with orientation `oM`, and let `s` be a continuous section with finitely many
zeros of a real vector bundle `E → M` of rank `n + 1` with orientation `o`. Then the Euler class of
`E`, evaluated on the fundamental class of `M`, is the sum of the local indices of `s` at its
zeros: `⟨e(E), [M]⟩ = ∑_{s z = 0} ind_z s`. -/
theorem evalFundamentalClass_eulerClass_eq_sum_sectionIndex [CompactSpace M]
    (hE : finrank ℝ E' = n + 1) (hZ : {x | s x = 0}.Finite) :
    (oM.evalFundamentalClass hE (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
      (o.eulerClass hF)).down = ∑ z ∈ hZ.toFinset, o.sectionIndex hF oM hs z := by
  let R := ModuleCat.of ℤ (ULift.{0} ℤ)
  -- The zero section is homotopic to `s` through `t • s`, so the Euler class is the pull-back
  -- along `s` of the image of the Thom class in `Hⁿ⁺¹(E; ℤ)`.
  have h₁ : o.eulerClass hF = TopCat.singularCohomologyMap (TopCat.ofHom ⟨_, hs⟩) (n + 1)
      ((thomPair F E).singularCohomologyπ R ℤ R (n + 1) (o.thomClass hF)) :=
    (eulerClass_def o hF).trans <| (ConcreteCategory.congr_hom
      ((TauCeti.eulerClass_def (R := R) (k := ℤ) (M := R) (F := F) (E := E) (n := n + 1)).trans
        (congrArg ((thomPair F E).singularCohomologyπ R ℤ R (n + 1) ≫ ·)
          ((zeroSectionHomotopy hs).congr_singularCohomologyMap R ℤ R (n + 1))))
      (o.thomClass hF)).trans (ConcreteCategory.comp_apply _ _ _)
  -- The zeros of `s` are the points that `s` does not map into `E₀`.
  have hZ' : ((⟨_, hs⟩ : C(M, TotalSpace F E)) ⁻¹' (zeroSectionCompl F E)ᶜ).Finite :=
    hZ.subset fun _ hx ↦ by_contra fun hx₀ ↦ hx (mem_zeroSectionCompl.2 hx₀)
  -- Term mode: the image of the Thom class lies in the cohomology of the ambient space of the Thom
  -- pair, which is `TopCat.of (TotalSpace F E)` only after unfolding, so `rw` cannot match.
  refine (congrArg (fun c ↦ (oM.evalFundamentalClass hE R (ContinuousMap.id M) c).down) h₁).trans <|
    (congrArg ULift.down ((oM.evalFundamentalClass_id_singularCohomologyMap hE R ⟨_, hs⟩ _).trans
      (oM.evalFundamentalClass_singularCohomologyπ_eq_sum_localEval R _ _ hE hZ'))).trans <|
    (map_sum (ULift.moduleEquiv (R := ℤ)) _ _).trans (Finset.sum_congr ?_ fun _ _ ↦ rfl)
  ext
  simp [mem_zeroSectionCompl]

end VectorBundleOrientation

end TauCeti
