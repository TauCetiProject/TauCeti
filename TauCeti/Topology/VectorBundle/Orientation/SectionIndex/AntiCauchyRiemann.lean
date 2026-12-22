/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Orientation.SectionIndex.CauchyRiemann
import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear.Basic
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
`norm_complexLinearPartL_fderiv_coord_apply_one_le_of_formalAdjoint_eq_zero`).
On a closed Riemann surface, suppose `D` is smooth and uses the complex structure of the atlas,
the metrics are smooth and compatible and the connection preserves the fibre metric. Then the
smooth kernel of `D*` represents the cokernel of `D`. Bounding its elements' zeros is the
zero-count input to the cokernel half of the vanishing theorem for real Cauchy–Riemann operators
on line bundles (McDuff–Salamon, Theorem C.1.10 (iii)). That half also needs the
`E`-valued `(0,1)`-forms realised as an oriented plane bundle with Euler number
`c₁(E)[Σ] + χ(Σ)`, which this file does not construct.

**Reduction to the Cauchy–Riemann case.** The reading of `s` in the chart `conj ∘ φ` is
`y ↦ f (conj y)`, and `\bar∂ (f ∘ conj) (y) = ∂f(conj y) ∘ conj`
(`TauCeti.conjWirtingerDeriv_comp_conj_apply`), so in this chart `s` solves the Cauchy–Riemann
inequality `‖\bar∂ g‖ ≤ K ‖g‖` of
`TauCeti.Topology.VectorBundle.Orientation.SectionIndex.CauchyRiemann`.
Conjugation reverses the orientations of `ℂ` (`Orientation.map_conjCLE_eq_neg`), so the chart
`conj ∘ φ` is compatible with the same orientations of `E` as `φ` once the orientation of `M` is
reversed (`OpenPartialHomeomorph.localHomologyMap_localOrientationEquiv_symm_neg`,
`OpenPartialHomeomorph.localHomologyMap_transHomeomorph_continuousLinearEquiv`). The zero count
there bounds the number of zeros by the Euler number for `-[M]`, which is `-⟨e(E), [M]⟩`
(`TauCeti.HomologicalOrientation.evalFundamentalClass_neg`). Hence:

* **Antiholomorphic zeros count negatively.** A section reading as `v y * conj (y - φ z) ^ k` near
  `φ z`, for `v` continuous and nonzero at `φ z`, has local index `-k` at `z`
  (`TauCeti.VectorBundleOrientation.sectionIndex_eq_neg_of_eventually_eq_mul_conj_pow`).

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

section ConjReading

variable {f : ℂ → ℂ} {Ω : Set ℂ} {K : ℂ → ℝ}

/-- A `C¹` reading `f` on `Ω` gives the `C¹` reading `y ↦ f (conj y)` on `conj ⁻¹' Ω`. -/
private theorem contDiffOn_comp_conj (hf : ContDiffOn ℝ 1 f Ω) :
    ContDiffOn ℝ 1 (fun y ↦ f (conj y)) (conj ⁻¹' Ω) :=
  hf.comp (conjCLE : ℂ ≃L[ℝ] ℂ).contDiff.contDiffOn fun _ hy ↦ hy

/-- A locally bounded `K` on `Ω` gives the locally bounded `y ↦ K (conj y)` on `conj ⁻¹' Ω`. -/
private theorem exists_eventually_comp_conj_le (hK : ∀ y ∈ Ω, ∃ B, ∀ᶠ w in 𝓝 y, K w ≤ B) :
    ∀ y ∈ conj ⁻¹' Ω, ∃ B, ∀ᶠ w in 𝓝 y, K (conj w) ≤ B := fun y hy ↦
  (hK _ hy).imp fun _ hB ↦ (continuous_conj.tendsto y).eventually hB

/-- A reading `f` solving `‖∂f‖ ≤ K ‖f‖` on `Ω` gives the reading `g y = f (conj y)`, which solves
`‖\bar∂ g‖ ≤ K' ‖g‖` on `conj ⁻¹' Ω` with `K' y = K (conj y)`. -/
private theorem norm_conjWirtingerDeriv_comp_conj_le
    (hfK : ∀ y ∈ Ω, ‖wirtingerDeriv f y‖ ≤ K y * ‖f y‖) :
    ∀ y ∈ conj ⁻¹' Ω, ‖conjWirtingerDeriv (fun y ↦ f (conj y)) y‖ ≤
      K (conj y) * ‖f (conj y)‖ := fun y hy ↦ by
  refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_).trans (hfK _ hy)
  rw [conjWirtingerDeriv_comp_conj_apply, ← Complex.norm_conj v]
  exact (wirtingerDeriv f (conj y)).le_opNorm _

end ConjReading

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
    (fun z ↦ conj ⁻¹' Ω z) (fun z ↦ (hΩ z).preimage continuous_conj)
    (fun z ↦ by simpa using hzΩ z) (fun z ↦ contDiffOn_comp_conj (hf z))
    (fun z y ↦ K z (conj y)) (fun z ↦ exists_eventually_comp_conj_le (hK z))
    (fun z ↦ norm_conjWirtingerDeriv_comp_conj_le (hfK z)) hne

end Finite

/-- If the centred chart `x ↦ φ x - φ z` carries the local orientation `o` of `M` at `z` to the
local orientation of `ℂ` selected by `ω`, then the centred chart of `conj ∘ φ` carries `-o` to the
same local orientation: `φ` carries `-o` to the one selected by `-ω`, and conjugation carries
`-ω` to `ω`. -/
private theorem localHomologyMap_transHomeomorph_conjCLE_neg {M : Type} [TopologicalSpace M]
    [T1Space M] (φ : OpenPartialHomeomorph M ℂ) {z : M} (hz : z ∈ φ.source)
    (o : LocalOrientation M z (1 + 1)) (ω : Orientation ℝ ℂ (Fin (1 + 1)))
    (hF : finrank ℝ ℂ = 1 + 1)
    (hφ : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (⟨fun x : φ.source ↦ φ x - φ z, φ.continuousOn.domRestrict.sub continuous_const⟩ :
          C(φ.source, ℂ)) (S := {⟨z, hz⟩}) (T := {0})
        (by
          rintro x hx
          exact Subtype.ext (φ.injOn x.property hz (sub_eq_zero.1 hx))) (1 + 1)
        ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hz⟩
          (1 + 1)).symm o).val =
      (ω.localOrientation hF).val) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (⟨fun x : (φ.transHomeomorph (conjCLE : ℂ ≃L[ℝ] ℂ).toHomeomorph).source ↦
            φ.transHomeomorph (conjCLE : ℂ ≃L[ℝ] ℂ).toHomeomorph x -
              φ.transHomeomorph (conjCLE : ℂ ≃L[ℝ] ℂ).toHomeomorph z,
          (φ.transHomeomorph (conjCLE : ℂ ≃L[ℝ] ℂ).toHomeomorph).continuousOn.domRestrict.sub
            continuous_const⟩ :
          C((φ.transHomeomorph (conjCLE : ℂ ≃L[ℝ] ℂ).toHomeomorph).source, ℂ))
        (S := {⟨z, hz⟩}) (T := {0})
        (by
          rintro x hx
          exact Subtype.ext ((φ.transHomeomorph (conjCLE : ℂ ≃L[ℝ] ℂ).toHomeomorph).injOn
            x.property hz (sub_eq_zero.1 hx))) (1 + 1)
        (((φ.transHomeomorph (conjCLE : ℂ ≃L[ℝ] ℂ).toHomeomorph).open_source
          |>.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hz⟩ (1 + 1)).symm (-o)).val =
      (ω.localOrientation hF).val := by
  have h := φ.localHomologyMap_transHomeomorph_continuousLinearEquiv hz conjCLE _ _ hF hF
    (φ.localHomologyMap_localOrientationEquiv_symm_neg hz _ _ hF hφ) hz
  exact h.trans (by
    rw [Orientation.map_conjCLE_eq_neg _ (by simp), Orientation.localOrientation_neg,
      Orientation.localOrientation_neg, neg_neg])

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]

namespace VectorBundleOrientation

variable {E : M → Type}
  [TopologicalSpace (TotalSpace ℂ E)] [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle ℂ E] [VectorBundle ℝ ℂ E]
  (o : VectorBundleOrientation ℂ E (Fin (1 + 1))) (hF : finrank ℝ ℂ = 1 + 1)
  (oM : HomologicalOrientation M ℂ (1 + 1)) {s : ∀ x, E x}
  (hs : Continuous fun x ↦ TotalSpace.mk' ℂ x (s x))

/-- **The local index of a section at an antiholomorphic zero of order `k` is `-k`.** Let `e` be a
linear trivialization of a real plane bundle `E` with fibre `ℂ` and `φ` a chart of `M` with values
in `ℂ`, both defined at `z`, oriented compatibly with `E` and `M` near `z` as in
`TauCeti.VectorBundleOrientation.sectionIndex_eq_analyticOrderNatAt_of_eventually_eq_mul`. If the
section, read in these coordinates, agrees near `φ z` with `v y * conj (y - φ z) ^ k`, for a
function `v` continuous and nonzero at `φ z`, then the local index of `s` at `z` is `-k`. -/
theorem sectionIndex_eq_neg_of_eventually_eq_mul_conj_pow (e : Trivialization ℂ (π ℂ E))
    [e.IsLinear ℝ] (φ : OpenPartialHomeomorph M ℂ) {z : M} (hze : z ∈ e.baseSet)
    (hzφ : z ∈ φ.source) {ω : Orientation ℝ ℂ (Fin (1 + 1))}
    (ho : ∀ᶠ x in 𝓝 z, ∀ hx : x ∈ e.baseSet, e.mapOrientation (Fin (1 + 1)) hx (o x) = ω)
    (hφ : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (⟨fun x : φ.source ↦ φ x - φ z, φ.continuousOn.domRestrict.sub continuous_const⟩ :
          C(φ.source, ℂ)) (S := {⟨z, hzφ⟩}) (T := {0})
        (by
          rintro x hx
          exact Subtype.ext (φ.injOn x.property hzφ (sub_eq_zero.1 hx))) (1 + 1)
        ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hzφ⟩
          (1 + 1)).symm (oM z)).val =
      (ω.localOrientation hF).val)
    {v : ℂ → ℂ} (hv : ContinuousAt v (φ z)) (hv₀ : v (φ z) ≠ 0) (k : ℕ)
    (hfac : ∀ᶠ y in 𝓝 (φ z),
      (e (TotalSpace.mk' ℂ (φ.symm y) (s (φ.symm y)))).2 = v y * conj (y - φ z) ^ k) :
    o.sectionIndex hF oM hs z = -(k : ℤ) := by
  -- In the chart `ψ = conj ∘ φ`, compatible with the opposite orientation of `M`, the reading is
  -- `v (conj y) * (y - conj (φ z)) ^ k`, a holomorphic zero of order `k`.
  set ψ := φ.transHomeomorph (conjCLE : ℂ ≃L[ℝ] ℂ).toHomeomorph
  have hzψ : z ∈ ψ.source := hzφ
  have hψz : ψ z = conj (φ z) := rfl
  have hA : AnalyticAt ℂ (fun y : ℂ ↦ y - ψ z) (ψ z) := by fun_prop
  have hOrd : analyticOrderNatAt ((fun y : ℂ ↦ y - ψ z) ^ k) (ψ z) = k := by
    rw [analyticOrderNatAt_pow hA k]
    simp [analyticOrderNatAt]
  have hconj : Tendsto (fun y : ℂ ↦ conj y) (𝓝 (ψ z)) (𝓝 (φ z)) := by
    simpa [hψz] using continuous_conj.tendsto (ψ z)
  have h := o.sectionIndex_eq_analyticOrderNatAt_of_eventually_eq_mul hF (-oM) hs e ψ hze hzψ ho
    (localHomologyMap_transHomeomorph_conjCLE_neg φ hzφ _ _ hF hφ)
    (v := fun y ↦ v (conj y))
    (hv.comp_of_eq continuous_conj.continuousAt (by rw [hψz, conj_conj]))
    (by rwa [hψz, conj_conj]) (hA.pow k)
    ((hconj.eventually hfac).mono fun y hy ↦ by
      -- The inverse of `ψ = conj ∘ φ` is `φ⁻¹ ∘ conj` by definition of `transHomeomorph`, as
      -- `conjCLE` is its own inverse.
      change (e ⟨φ.symm (conj y), s (φ.symm (conj y))⟩).2 = _
      rw [hy, Pi.pow_apply, hψz, map_sub, conj_conj])
  rw [o.sectionIndex_neg_manifold, hOrd] at h
  omega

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
minus the Euler class of `E` evaluated on the fundamental class of `M`. -/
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
    (fun z hz ↦ localHomologyMap_transHomeomorph_conjCLE_neg (φ z) (hzφ z hz) _ _ hF (hφ z hz))
    (fun z hz ↦ (hΩ z hz).preimage continuous_conj)
    (fun z hz ↦ by simpa using hzΩ z hz)
    (fun z hz ↦ contDiffOn_comp_conj (hf z hz))
    (fun z hz ↦ exists_eventually_comp_conj_le (hK z hz))
    (fun z hz ↦ norm_conjWirtingerDeriv_comp_conj_le (hfK z hz))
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
    (fun z ↦ localHomologyMap_transHomeomorph_conjCLE_neg (φ z) (hzφ z) _ _ hF (hφ z))
    (fun z ↦ (hΩ z).preimage continuous_conj)
    (fun z ↦ by simpa using hzΩ z)
    (fun z ↦ contDiffOn_comp_conj (hf z))
    (fun z ↦ exists_eventually_comp_conj_le (hK z))
    (fun z ↦ norm_conjWirtingerDeriv_comp_conj_le (hfK z)) hS ?_ x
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
