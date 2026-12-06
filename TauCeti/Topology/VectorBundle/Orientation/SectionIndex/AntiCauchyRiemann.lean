/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Orientation.SectionIndex.CauchyRiemann
import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Linear
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear
import TauCeti.Analysis.Complex.Determinant

/-!
# The zero count for sections solving an anti-Cauchy–Riemann inequality

Let `s` be a continuous section of an oriented real plane bundle `E → M` with fibre `ℂ`, over an
oriented surface `M` charted on `ℂ`. Read near a point `z` in a linear trivialization `e` and a
chart `φ`, the section becomes a function `f y = (e (s (φ⁻¹ y))).2` of `y ∈ ℂ`. This file treats
sections whose readings satisfy the Cauchy–Riemann inequality for the complex-linear Wirtinger
derivative,

`‖∂f‖ ≤ K ‖f‖`,

on an open set `Ω ∋ φ z`, for a locally bounded `K`. Such a reading is antiholomorphic up to a
unit, so its zeros count negatively. This is what an element `η` of the kernel of the formal
adjoint `D*` of a real Cauchy–Riemann operator `D` on a complex line bundle looks like: in a chart,
the values `r = η(1)` of the `(0,1)`-form `η` satisfy `‖∂r‖ ≤ C ‖r‖`
(`TauCeti.FiniteBundleAtlas.`
`norm_complexLinearPartL_fderiv_coord_apply_one_le_of_mem_kerFormalAdjoint`).
For a metric connection these elements represent the cokernel of `D`, so bounding their zeros is
the cokernel half of the vanishing theorem for real Cauchy–Riemann operators on line bundles
(McDuff–Salamon, Theorem C.1.10 (iii)).

**Reduction to the Cauchy–Riemann case.** The reading of `s` in the chart `conj ∘ φ` is
`y ↦ f (conj y)`, and `\bar∂ (f ∘ conj) (y) = ∂f(conj y) ∘ conj`
(`TauCeti.conjWirtingerDeriv_comp_conj_apply`), so in this chart `s` solves the Cauchy–Riemann
inequality `‖\bar∂ g‖ ≤ K ‖g‖` of
`TauCeti.Topology.VectorBundle.Orientation.SectionIndex.CauchyRiemann`.
Conjugation reverses the orientations of `ℂ` (`Orientation.map_conjCLE_eq_neg`), so the chart
`conj ∘ φ` is compatible with the same orientations of `E` as `φ` once the orientation of `M` is
reversed. The zero count there bounds the number of zeros by the Euler number for `-[M]`, which is
`-⟨e(E), [M]⟩` (`TauCeti.HomologicalOrientation.evalFundamentalClass_neg`). Hence:

* **The zero count.** On a compact surface, a section with finitely many zeros, satisfying the
  inequality in oriented coordinates at each of them, has at most `-⟨e(E), [M]⟩` zeros
  (`ncard_le_neg_evalFundamentalClass_eulerClass_of_norm_wirtingerDeriv_le` in the namespace
  `TauCeti.VectorBundleOrientation`), so the Euler number is then nonpositive
  (`evalFundamentalClass_eulerClass_nonpos_of_norm_wirtingerDeriv_le`).
* **Unique continuation.** On a connected compact surface, a section satisfying the inequality in
  coordinates around every point which does not vanish identically has finitely many zeros
  (`TauCeti.finite_setOf_section_eq_zero_of_norm_wirtingerDeriv_le`).
* **Vanishing.** Such a section vanishing at more than `-⟨e(E), [M]⟩` points vanishes identically
  (`eq_zero_of_neg_evalFundamentalClass_eulerClass_lt_ncard_of_norm_wirtingerDeriv_le`), and so
  does every such section when `⟨e(E), [M]⟩ > 0`
  (`eq_zero_of_evalFundamentalClass_eulerClass_pos_of_norm_wirtingerDeriv_le`).

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications 52 (2012), Theorem C.1.10 (iii) and its proof (the surjectivity half of the
  vanishing theorem, through the zeros of the kernel of the formal adjoint).
-/

public section

noncomputable section

open Bundle CategoryTheory Complex ComplexConjugate Filter Module Set Topology

namespace TauCeti

/-- The hypotheses on a reading `f` solving `‖∂f‖ ≤ K ‖f‖` on `Ω` pass to the reading
`y ↦ f (conj y)` on `conj ⁻¹' Ω`, which solves `‖\bar∂ g‖ ≤ K' ‖g‖` with `K' y = K (conj y)`. -/
private theorem conj_reading {f : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ 1 f Ω) {K : ℂ → ℝ} (hK : ∀ y ∈ Ω, ∃ B, ∀ᶠ w in 𝓝 y, K w ≤ B)
    (hfK : ∀ y ∈ Ω, ‖wirtingerDeriv f y‖ ≤ K y * ‖f y‖) :
    IsOpen (conj ⁻¹' Ω) ∧ ContDiffOn ℝ 1 (fun y ↦ f (conj y)) (conj ⁻¹' Ω) ∧
      (∀ y ∈ conj ⁻¹' Ω, ∃ B, ∀ᶠ w in 𝓝 y, K (conj w) ≤ B) ∧
      ∀ y ∈ conj ⁻¹' Ω, ‖conjWirtingerDeriv (fun y ↦ f (conj y)) y‖ ≤
        K (conj y) * ‖f (conj y)‖ := by
  refine ⟨hΩ.preimage continuous_conj, ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · exact hf.comp (conjCLE : ℂ ≃L[ℝ] ℂ).contDiff.contDiffOn fun y hy ↦ hy
  · obtain ⟨B, hB⟩ := hK _ hy
    exact ⟨B, (continuous_conj.tendsto y).eventually hB⟩
  · refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_).trans (hfK _ hy)
    rw [conjWirtingerDeriv_comp_conj_apply, ← Complex.norm_conj v]
    exact (wirtingerDeriv f (conj y)).le_opNorm _

section Finite

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M] {E : M → Type}
  [TopologicalSpace (TotalSpace ℂ E)] [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
  {s : ∀ x, E x}

/-- **Unique continuation for sections solving an anti-Cauchy–Riemann inequality.** Let `M` be a
connected compact space and `s` a section of a real plane bundle `E → M` with fibre `ℂ`. Suppose
that around every point `z` there are a chart `φ z` and a linear trivialization `e z` in which `s`,
read as `f y = (e z (s ((φ z)⁻¹ y))).2`, is of class `C¹` on an open set `Ω z ∋ φ z z` and
satisfies `‖∂f‖ ≤ K z ‖f‖` there, for a locally bounded `K z`. If `s` does not vanish
identically, it has finitely many zeros. -/
theorem finite_setOf_section_eq_zero_of_norm_wirtingerDeriv_le
    (φ : M → OpenPartialHomeomorph M ℂ)
    (e : M → Trivialization ℂ (π ℂ E)) [∀ z, (e z).IsLinear ℝ] (hzφ : ∀ z, z ∈ (φ z).source)
    (hze : ∀ z, z ∈ (e z).baseSet) (Ω : M → Set ℂ) (hΩ : ∀ z, IsOpen (Ω z))
    (hzΩ : ∀ z, φ z z ∈ Ω z)
    (hf : ∀ z, ContDiffOn ℝ 1
      (fun y ↦ (e z (TotalSpace.mk' ℂ ((φ z).symm y) (s ((φ z).symm y)))).2) (Ω z))
    (K : M → ℂ → ℝ) (hK : ∀ z, ∀ y ∈ Ω z, ∃ B, ∀ᶠ w in 𝓝 y, K z w ≤ B)
    (hfK : ∀ z, ∀ y ∈ Ω z, ‖wirtingerDeriv
        (fun y ↦ (e z (TotalSpace.mk' ℂ ((φ z).symm y) (s ((φ z).symm y)))).2) y‖ ≤
      K z y * ‖(e z (TotalSpace.mk' ℂ ((φ z).symm y) (s ((φ z).symm y)))).2‖)
    (hne : ∃ x, s x ≠ 0) : {x | s x = 0}.Finite :=
  finite_setOf_section_eq_zero_of_norm_conjWirtingerDeriv_le
    (fun z ↦ (φ z).transHomeomorph (conjCLE : ℂ ≃L[ℝ] ℂ).toHomeomorph) e hzφ hze
    (fun z ↦ conj ⁻¹' Ω z) (fun z ↦ (conj_reading (hΩ z) (hf z) (hK z) (hfK z)).1)
    (fun z ↦ by simpa using hzΩ z) (fun z ↦ (conj_reading (hΩ z) (hf z) (hK z) (hfK z)).2.1)
    (fun z y ↦ K z (conj y)) (fun z ↦ (conj_reading (hΩ z) (hf z) (hK z) (hfK z)).2.2.1)
    (fun z ↦ (conj_reading (hΩ z) (hf z) (hK z) (hfK z)).2.2.2) hne

end Finite

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]

/-- Composing a chart `φ` with complex conjugation and reversing the orientation `oM` of `M`
preserves the compatibility of the chart with an orientation `ω` of `ℂ` at `z`: the local homology
map of `x ↦ conj (φ x) - conj (φ z)` carries the local orientation of `-oM` at `z` to the local
orientation selected by `ω`, when that of `x ↦ φ x - φ z` carries the local orientation of `oM`
there. Both changes reverse orientations. -/
private theorem localHomologyMap_transHomeomorph_conj (oM : HomologicalOrientation M ℂ (1 + 1))
    (φ : OpenPartialHomeomorph M ℂ) {z : M} (hzφ : z ∈ φ.source)
    (ω : Orientation ℝ ℂ (Fin (1 + 1))) (hF : finrank ℝ ℂ = 1 + 1)
    (hφ : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (⟨fun x : φ.source ↦ φ x - φ z, φ.continuousOn.domRestrict.sub continuous_const⟩ :
          C(φ.source, ℂ)) (S := {⟨z, hzφ⟩}) (T := {0})
        (by
          rintro x hx
          exact Subtype.ext (φ.injOn x.property hzφ (sub_eq_zero.1 hx))) (1 + 1)
        ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hzφ⟩
          (1 + 1)).symm (oM z)).val =
      (ω.localOrientation hF).val) :
    let φ' := φ.transHomeomorph (conjCLE : ℂ ≃L[ℝ] ℂ).toHomeomorph
    ∀ hzφ' : z ∈ φ'.source, localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (⟨fun x : φ'.source ↦ φ' x - φ' z, φ'.continuousOn.domRestrict.sub continuous_const⟩ :
          C(φ'.source, ℂ)) (S := {⟨z, hzφ'⟩}) (T := {0})
        (by
          rintro x hx
          exact Subtype.ext (φ'.injOn x.property hzφ' (sub_eq_zero.1 hx))) (1 + 1)
        ((φ'.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hzφ'⟩
          (1 + 1)).symm ((-oM) z)).val =
      (ω.localOrientation hF).val := by
  intro φ' hzφ'
  let c : C(ℂ, ℂ) := ContinuousMap.ofClass ((conjCLE : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ)
  have hj : (⟨fun x : φ'.source ↦ φ' x - φ' z, φ'.continuousOn.domRestrict.sub continuous_const⟩ :
      C(φ'.source, ℂ)) = c.comp ⟨fun x : φ.source ↦ φ x - φ z,
        φ.continuousOn.domRestrict.sub continuous_const⟩ := by
    ext x
    -- `φ' x = conj (φ x)`, and `c` is conjugation, so this is additivity of conjugation.
    exact (map_sub (starRingEnd ℂ) _ _).symm
  have hc : (c : ℂ → ℂ) ⁻¹' {0} ⊆ {0} := fun w hw ↦ by
    simpa [c] using hw
  have hcomp := localHomologyMap_comp (ModuleCat.of ℤ (ULift.{0} ℤ))
    (⟨fun x : φ.source ↦ φ x - φ z, φ.continuousOn.domRestrict.sub continuous_const⟩ :
      C(φ.source, ℂ)) c (S := {⟨z, hzφ⟩}) (T := {0}) (W := {0})
    (by
      rintro x hx
      exact Subtype.ext (φ.injOn x.property hzφ (sub_eq_zero.1 hx))) hc (1 + 1)
  -- The map of `-oM` through `x ↦ φ x - φ z` is `-ω`, and conjugation carries `-ω` to `ω`.
  have key : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) c hc (1 + 1)
      (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (⟨fun x : φ.source ↦ φ x - φ z, φ.continuousOn.domRestrict.sub continuous_const⟩ :
          C(φ.source, ℂ)) (S := {⟨z, hzφ⟩}) (T := {0})
        (by
          rintro x hx
          exact Subtype.ext (φ.injOn x.property hzφ (sub_eq_zero.1 hx))) (1 + 1)
        ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hzφ⟩
          (1 + 1)).symm ((-oM) z)).val) = (ω.localOrientation hF).val := by
    have hE := φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv_neg ⟨z, hzφ⟩
      ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hzφ⟩ (1 + 1)).symm
        (oM z))
    rw [Equiv.apply_symm_apply, ← Equiv.eq_symm_apply] at hE
    rw [HomologicalOrientation.neg_apply, ← hE, LocalOrientation.coe_neg, map_neg, hφ, map_neg,
      ← ContinuousLinearEquiv.singularHomologyMap_complZeroPairIso_hom_eq_localHomologyMap,
      ← LocalOrientation.coe_map, ← Orientation.localOrientation_map _ _ hF hF,
      Orientation.map_conjCLE_eq_neg _ (by simp), Orientation.localOrientation_neg,
      LocalOrientation.coe_neg, neg_neg]
  rw [← ConcreteCategory.comp_apply, hcomp] at key
  simp only [hj]
  -- The sources of `φ'` and `φ` agree by definition, so `key` is the goal.
  exact key

namespace VectorBundleOrientation

variable {E : M → Type}
  [TopologicalSpace (TotalSpace ℂ E)] [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle ℂ E] [VectorBundle ℝ ℂ E]
  (o : VectorBundleOrientation ℂ E (Fin (1 + 1))) (hF : finrank ℝ ℂ = 1 + 1)
  (oM : HomologicalOrientation M ℂ (1 + 1)) {s : ∀ x, E x}
  (hs : Continuous fun x ↦ TotalSpace.mk' ℂ x (s x))

section CompactSpace

variable [CompactSpace M] (φ : M → OpenPartialHomeomorph M ℂ) (e : M → Trivialization ℂ (π ℂ E))
  [∀ z, (e z).IsLinear ℝ] (ω : M → Orientation ℝ ℂ (Fin (1 + 1)))
  (hzφ : ∀ z, s z = 0 → z ∈ (φ z).source) (Ω : M → Set ℂ) (K : M → ℂ → ℝ)

include hs in
/-- **The zero count for sections solving an anti-Cauchy–Riemann inequality.** Let `M` be a
compact surface with orientation `oM`, and let `s` be a continuous section with finitely many zeros
of an oriented real plane bundle `E → M` with fibre `ℂ`. Suppose that at each zero `z` there are a
chart `φ z` and a linear trivialization `e z`, oriented compatibly with `E` and `M` near `z` as in
`TauCeti.VectorBundleOrientation.sectionIndex_eq_analyticOrderNatAt`, in which `s`, read as
`f y = (e z (s ((φ z)⁻¹ y))).2`, is of class `C¹` on an open set `Ω z ∋ φ z z` and satisfies
`‖∂f‖ ≤ K z ‖f‖` there, for a locally bounded `K z`. Then the number of zeros of `s` is at most
minus the Euler class of `E` evaluated on the fundamental class of `M`: each zero has negative
local index. -/
theorem ncard_le_neg_evalFundamentalClass_eulerClass_of_norm_wirtingerDeriv_le
    (hZ : {x | s x = 0}.Finite) (hze : ∀ z, s z = 0 → z ∈ (e z).baseSet)
    (ho : ∀ z, s z = 0 → ∀ᶠ x in 𝓝 z, ∀ hx : x ∈ (e z).baseSet,
      (e z).mapOrientation (Fin (1 + 1)) hx (o x) = ω z)
    (hφ : ∀ z (hz : s z = 0), localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (⟨fun x : (φ z).source ↦ φ z x - φ z z,
          (φ z).continuousOn.domRestrict.sub continuous_const⟩ : C((φ z).source, ℂ))
        (S := {⟨z, hzφ z hz⟩}) (T := {0})
        (by
          rintro x hx
          exact Subtype.ext ((φ z).injOn x.property (hzφ z hz) (sub_eq_zero.1 hx))) (1 + 1)
        (((φ z).open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hzφ z hz⟩
          (1 + 1)).symm (oM z)).val =
      ((ω z).localOrientation hF).val)
    (hΩ : ∀ z, s z = 0 → IsOpen (Ω z)) (hzΩ : ∀ z, s z = 0 → φ z z ∈ Ω z)
    (hf : ∀ z, s z = 0 → ContDiffOn ℝ 1
      (fun y ↦ (e z (TotalSpace.mk' ℂ ((φ z).symm y) (s ((φ z).symm y)))).2) (Ω z))
    (hK : ∀ z, s z = 0 → ∀ y ∈ Ω z, ∃ B, ∀ᶠ w in 𝓝 y, K z w ≤ B)
    (hfK : ∀ z, s z = 0 → ∀ y ∈ Ω z, ‖wirtingerDeriv
        (fun y ↦ (e z (TotalSpace.mk' ℂ ((φ z).symm y) (s ((φ z).symm y)))).2) y‖ ≤
      K z y * ‖(e z (TotalSpace.mk' ℂ ((φ z).symm y) (s ((φ z).symm y)))).2‖) :
    ({x | s x = 0}.ncard : ℤ) ≤ -(oM.evalFundamentalClass hF (ModuleCat.of ℤ (ULift.{0} ℤ))
      (ContinuousMap.id M) (o.eulerClass hF)).down := by
  have h := o.ncard_le_evalFundamentalClass_eulerClass_of_norm_conjWirtingerDeriv_le hF (-oM) hs
    (fun z ↦ (φ z).transHomeomorph (conjCLE : ℂ ≃L[ℝ] ℂ).toHomeomorph) e ω hzφ
    (fun z ↦ conj ⁻¹' Ω z) (fun z y ↦ K z (conj y)) hZ hze ho
    (fun z hz ↦ localHomologyMap_transHomeomorph_conj oM (φ z) (hzφ z hz) (ω z) hF (hφ z hz) _)
    (fun z hz ↦ (conj_reading (hΩ z hz) (hf z hz) (hK z hz) (hfK z hz)).1)
    (fun z hz ↦ by simpa using hzΩ z hz)
    (fun z hz ↦ (conj_reading (hΩ z hz) (hf z hz) (hK z hz) (hfK z hz)).2.1)
    (fun z hz ↦ (conj_reading (hΩ z hz) (hf z hz) (hK z hz) (hfK z hz)).2.2.1)
    (fun z hz ↦ (conj_reading (hΩ z hz) (hf z hz) (hK z hz) (hfK z hz)).2.2.2)
  rwa [HomologicalOrientation.evalFundamentalClass_neg, LinearMap.neg_apply, ULift.neg_down] at h

include hs in
/-- **The Euler number of a plane bundle with a section solving an anti-Cauchy–Riemann inequality
is nonpositive.** Under the hypotheses of
`ncard_le_neg_evalFundamentalClass_eulerClass_of_norm_wirtingerDeriv_le`, which include that the
section has finitely many zeros, the Euler class of `E` evaluated on the fundamental class of `M`
is nonpositive. -/
theorem evalFundamentalClass_eulerClass_nonpos_of_norm_wirtingerDeriv_le
    (hZ : {x | s x = 0}.Finite) (hze : ∀ z, s z = 0 → z ∈ (e z).baseSet)
    (ho : ∀ z, s z = 0 → ∀ᶠ x in 𝓝 z, ∀ hx : x ∈ (e z).baseSet,
      (e z).mapOrientation (Fin (1 + 1)) hx (o x) = ω z)
    (hφ : ∀ z (hz : s z = 0), localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (⟨fun x : (φ z).source ↦ φ z x - φ z z,
          (φ z).continuousOn.domRestrict.sub continuous_const⟩ : C((φ z).source, ℂ))
        (S := {⟨z, hzφ z hz⟩}) (T := {0})
        (by
          rintro x hx
          exact Subtype.ext ((φ z).injOn x.property (hzφ z hz) (sub_eq_zero.1 hx))) (1 + 1)
        (((φ z).open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hzφ z hz⟩
          (1 + 1)).symm (oM z)).val =
      ((ω z).localOrientation hF).val)
    (hΩ : ∀ z, s z = 0 → IsOpen (Ω z)) (hzΩ : ∀ z, s z = 0 → φ z z ∈ Ω z)
    (hf : ∀ z, s z = 0 → ContDiffOn ℝ 1
      (fun y ↦ (e z (TotalSpace.mk' ℂ ((φ z).symm y) (s ((φ z).symm y)))).2) (Ω z))
    (hK : ∀ z, s z = 0 → ∀ y ∈ Ω z, ∃ B, ∀ᶠ w in 𝓝 y, K z w ≤ B)
    (hfK : ∀ z, s z = 0 → ∀ y ∈ Ω z, ‖wirtingerDeriv
        (fun y ↦ (e z (TotalSpace.mk' ℂ ((φ z).symm y) (s ((φ z).symm y)))).2) y‖ ≤
      K z y * ‖(e z (TotalSpace.mk' ℂ ((φ z).symm y) (s ((φ z).symm y)))).2‖) :
    (oM.evalFundamentalClass hF (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
      (o.eulerClass hF)).down ≤ 0 := by
  have := o.ncard_le_neg_evalFundamentalClass_eulerClass_of_norm_wirtingerDeriv_le hF oM hs φ e ω
    hzφ Ω K hZ hze ho hφ hΩ hzΩ hf hK hfK
  omega

end CompactSpace

section ConnectedSpace

variable [CompactSpace M] [ConnectedSpace M] (φ : M → OpenPartialHomeomorph M ℂ)
  (e : M → Trivialization ℂ (π ℂ E)) [∀ z, (e z).IsLinear ℝ] (ω : M → Orientation ℝ ℂ (Fin (1 + 1)))
  (hzφ : ∀ z, z ∈ (φ z).source) (Ω : M → Set ℂ) (K : M → ℂ → ℝ)

include hs in
/-- **A section solving an anti-Cauchy–Riemann inequality and vanishing at more points than minus
the Euler number vanishes identically.** Let `M` be a connected compact surface with orientation
`oM`, and let `s` be a continuous section of an oriented real plane bundle `E → M` with fibre `ℂ`.
Suppose that around every point `z` there are a chart `φ z` and a linear trivialization `e z`,
oriented compatibly with `E` and `M` near `z` as in
`TauCeti.VectorBundleOrientation.sectionIndex_eq_analyticOrderNatAt`, in which `s`, read as
`f y = (e z (s ((φ z)⁻¹ y))).2`, is of class `C¹` on an open set `Ω z ∋ φ z z` and satisfies
`‖∂f‖ ≤ K z ‖f‖` there, for a locally bounded `K z`. If `s` vanishes on a finite set `S` with more
elements than minus the Euler class of `E` evaluated on the fundamental class of `M`, then `s`
vanishes identically. -/
theorem eq_zero_of_neg_evalFundamentalClass_eulerClass_lt_ncard_of_norm_wirtingerDeriv_le
    (hze : ∀ z, z ∈ (e z).baseSet)
    (ho : ∀ z, ∀ᶠ x in 𝓝 z, ∀ hx : x ∈ (e z).baseSet,
      (e z).mapOrientation (Fin (1 + 1)) hx (o x) = ω z)
    (hφ : ∀ z, localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (⟨fun x : (φ z).source ↦ φ z x - φ z z,
          (φ z).continuousOn.domRestrict.sub continuous_const⟩ : C((φ z).source, ℂ))
        (S := {⟨z, hzφ z⟩}) (T := {0})
        (by
          rintro x hx
          exact Subtype.ext ((φ z).injOn x.property (hzφ z) (sub_eq_zero.1 hx))) (1 + 1)
        (((φ z).open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hzφ z⟩
          (1 + 1)).symm (oM z)).val =
      ((ω z).localOrientation hF).val)
    (hΩ : ∀ z, IsOpen (Ω z)) (hzΩ : ∀ z, φ z z ∈ Ω z)
    (hf : ∀ z, ContDiffOn ℝ 1
      (fun y ↦ (e z (TotalSpace.mk' ℂ ((φ z).symm y) (s ((φ z).symm y)))).2) (Ω z))
    (hK : ∀ z, ∀ y ∈ Ω z, ∃ B, ∀ᶠ w in 𝓝 y, K z w ≤ B)
    (hfK : ∀ z, ∀ y ∈ Ω z, ‖wirtingerDeriv
        (fun y ↦ (e z (TotalSpace.mk' ℂ ((φ z).symm y) (s ((φ z).symm y)))).2) y‖ ≤
      K z y * ‖(e z (TotalSpace.mk' ℂ ((φ z).symm y) (s ((φ z).symm y)))).2‖)
    {S : Set M} (hS : ∀ x ∈ S, s x = 0)
    (hlt : -(oM.evalFundamentalClass hF (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
      (o.eulerClass hF)).down < S.ncard) (x : M) :
    s x = 0 := by
  refine o.eq_zero_of_evalFundamentalClass_eulerClass_lt_ncard hF (-oM) hs
    (fun z ↦ (φ z).transHomeomorph (conjCLE : ℂ ≃L[ℝ] ℂ).toHomeomorph) e ω hzφ
    (fun z ↦ conj ⁻¹' Ω z) (fun z y ↦ K z (conj y)) hze ho
    (fun z ↦ localHomologyMap_transHomeomorph_conj oM (φ z) (hzφ z) (ω z) hF (hφ z) _)
    (fun z ↦ (conj_reading (hΩ z) (hf z) (hK z) (hfK z)).1)
    (fun z ↦ by simpa using hzΩ z)
    (fun z ↦ (conj_reading (hΩ z) (hf z) (hK z) (hfK z)).2.1)
    (fun z ↦ (conj_reading (hΩ z) (hf z) (hK z) (hfK z)).2.2.1)
    (fun z ↦ (conj_reading (hΩ z) (hf z) (hK z) (hfK z)).2.2.2) hS ?_ x
  rwa [HomologicalOrientation.evalFundamentalClass_neg, LinearMap.neg_apply, ULift.neg_down]

include hs in
/-- **Vanishing in positive degree for sections solving an anti-Cauchy–Riemann inequality.** Under
the hypotheses of
`eq_zero_of_neg_evalFundamentalClass_eulerClass_lt_ncard_of_norm_wirtingerDeriv_le`, if the Euler
class of `E` evaluated on the fundamental class of `M` is positive, then `s` vanishes
identically. -/
theorem eq_zero_of_evalFundamentalClass_eulerClass_pos_of_norm_wirtingerDeriv_le
    (hze : ∀ z, z ∈ (e z).baseSet)
    (ho : ∀ z, ∀ᶠ x in 𝓝 z, ∀ hx : x ∈ (e z).baseSet,
      (e z).mapOrientation (Fin (1 + 1)) hx (o x) = ω z)
    (hφ : ∀ z, localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (⟨fun x : (φ z).source ↦ φ z x - φ z z,
          (φ z).continuousOn.domRestrict.sub continuous_const⟩ : C((φ z).source, ℂ))
        (S := {⟨z, hzφ z⟩}) (T := {0})
        (by
          rintro x hx
          exact Subtype.ext ((φ z).injOn x.property (hzφ z) (sub_eq_zero.1 hx))) (1 + 1)
        (((φ z).open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hzφ z⟩
          (1 + 1)).symm (oM z)).val =
      ((ω z).localOrientation hF).val)
    (hΩ : ∀ z, IsOpen (Ω z)) (hzΩ : ∀ z, φ z z ∈ Ω z)
    (hf : ∀ z, ContDiffOn ℝ 1
      (fun y ↦ (e z (TotalSpace.mk' ℂ ((φ z).symm y) (s ((φ z).symm y)))).2) (Ω z))
    (hK : ∀ z, ∀ y ∈ Ω z, ∃ B, ∀ᶠ w in 𝓝 y, K z w ≤ B)
    (hfK : ∀ z, ∀ y ∈ Ω z, ‖wirtingerDeriv
        (fun y ↦ (e z (TotalSpace.mk' ℂ ((φ z).symm y) (s ((φ z).symm y)))).2) y‖ ≤
      K z y * ‖(e z (TotalSpace.mk' ℂ ((φ z).symm y) (s ((φ z).symm y)))).2‖)
    (hpos : 0 < (oM.evalFundamentalClass hF (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
      (o.eulerClass hF)).down) (x : M) :
    s x = 0 :=
  o.eq_zero_of_neg_evalFundamentalClass_eulerClass_lt_ncard_of_norm_wirtingerDeriv_le hF oM hs φ e
    ω hzφ Ω K hze ho hφ hΩ hzΩ hf hK hfK (S := ∅) (fun _ h ↦ h.elim) (by simpa using hpos) x

end ConnectedSpace

end VectorBundleOrientation

end TauCeti
