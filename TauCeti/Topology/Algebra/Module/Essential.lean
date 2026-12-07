/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.MulOpposite
import TauCeti.Topology.Algebra.Module.Span

/-!
# Essential submodules of continuous operator-valued linear maps

Let `𝕜` be a normed field, `A` a topological `𝕜`-module, and `E` a topological `𝕜`-vector space
(with `E →L[𝕜] E` carrying the topology of bounded convergence, which agrees with the operator
norm topology on seminormed spaces). Given a continuous linear map `M : A →L[𝕜] E →L[𝕜] E` into
the bounded-convergence operator space — note that this curried type does not assume joint
continuity of the uncurried map `(a, x) ↦ M a x` — its *essential submodule* is the closed linear
span `ContinuousLinearMap.essentialSubmodule M = closure (span (M · ·))`; for two such maps
`L, R : A →L[𝕜] E →L[𝕜] E`, the two-sided essential submodule is
`ContinuousLinearMap.essentialBimoduleSubmodule L R = closure (span (L · (R · ·)))`.

This file develops the purely topological core: universal properties, invariance under commuting
continuous endomorphisms and under `L` and `R`, symmetry and `⊤`-characterization for pointwise
commuting maps, preservation under precomposition with `MulOpposite.unop` and with continuous
linear maps of dense range, and membership of limits `M e z → z` along a proper filter. Normed
restriction and bounded approximate-identity results live in
`TauCeti.Analysis.Normed.Module.Essential`.

## Main definitions

* `ContinuousLinearMap.essentialSubmodule`: the closed linear span of `M · ·` for a continuous
  linear map `M : A →L[𝕜] E →L[𝕜] E` into the bounded-convergence operator space.
* `ContinuousLinearMap.essentialBimoduleSubmodule`: the closed linear span of `L · (R · ·)` for
  two continuous linear maps `L, R : A →L[𝕜] E →L[𝕜] E` into the bounded-convergence operator
  space.

## Main results

* `ContinuousLinearMap.essentialSubmodule_le_iff` and
  `ContinuousLinearMap.essentialBimoduleSubmodule_le_iff`: universal properties of
  `essentialSubmodule` and `essentialBimoduleSubmodule`.
* `ContinuousLinearMap.apply_mem_essentialSubmodule` and
  `ContinuousLinearMap.apply_mem_essentialSubmodule_of_comm`: invariance of `M.essentialSubmodule`
  under `M` and under any continuous endomorphism commuting with `M`.
* `ContinuousLinearMap.essentialBimoduleSubmodule_comm` and
  `ContinuousLinearMap.essentialBimoduleSubmodule_eq_top_iff`: symmetry and `⊤`-characterization
  for pointwise commuting maps.
* `ContinuousLinearMap.apply_left_apply_right_mem_essentialBimoduleSubmodule`,
  `ContinuousLinearMap.apply_left_mem_essentialBimoduleSubmodule_of_mem_right`,
  `ContinuousLinearMap.apply_right_mem_essentialBimoduleSubmodule_of_mem_left`,
  `ContinuousLinearMap.apply_left_mem_essentialBimoduleSubmodule`, and
  `ContinuousLinearMap.apply_right_mem_essentialBimoduleSubmodule`: generator membership,
  one-sided-to-two-sided entry, and invariance.
* `ContinuousLinearMap.mem_essentialSubmodule_of_tendsto_apply`: pointwise convergence
  `M e z → z` along a proper filter implies `z ∈ M.essentialSubmodule`.
* `ContinuousLinearMap.essentialSubmodule_comp_of_denseRange` and
  `ContinuousLinearMap.essentialBimoduleSubmodule_comp_of_denseRange`: preservation under
  precomposition with a continuous linear map of dense range.

## References

* H. G. Dales, *Banach Algebras and Automatic Continuity*, §2.9.
* V. Runde, *Lectures on Amenability*, Springer, 2002, Proposition 2.1.5.
-/

public section

open Filter Topology Submodule

namespace ContinuousLinearMap

section EssentialSubmodule

variable {𝕜 A E : Type*} [NormedField 𝕜]
  [AddCommMonoid A] [Module 𝕜 A] [TopologicalSpace A]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousConstSMul 𝕜 E]

/-- The essential submodule of a continuous linear map `M : A →L[𝕜] E →L[𝕜] E` into the
bounded-convergence operator space (no joint continuity of `(a, x) ↦ M a x` is assumed), defined
as the closed linear span of `{M a x | a : A, x : E}`. -/
def essentialSubmodule (M : A →L[𝕜] E →L[𝕜] E) : Submodule 𝕜 E :=
  (span 𝕜 (Set.range fun p : A × E ↦ M p.1 p.2)).topologicalClosure

/-- Unfolding lemma for `ContinuousLinearMap.essentialSubmodule`. -/
theorem essentialSubmodule_eq_topologicalClosure_span (M : A →L[𝕜] E →L[𝕜] E) :
    M.essentialSubmodule = (span 𝕜 (Set.range fun p : A × E ↦ M p.1 p.2)).topologicalClosure := by
  unfold essentialSubmodule
  rfl

/-- The essential submodule of `M : A →L[𝕜] E →L[𝕜] E` is closed. -/
theorem isClosed_essentialSubmodule (M : A →L[𝕜] E →L[𝕜] E) :
    IsClosed (M.essentialSubmodule : Set E) :=
  isClosed_topologicalClosure _

/-- Every image `M a x` lies in `M.essentialSubmodule`. -/
@[simp]
theorem apply_mem_essentialSubmodule (M : A →L[𝕜] E →L[𝕜] E) (a : A) (x : E) :
    M a x ∈ M.essentialSubmodule :=
  le_topologicalClosure _ (subset_span ⟨(a, x), rfl⟩)

/-- `M.essentialSubmodule` is the least closed submodule containing every value `M a x`. -/
theorem essentialSubmodule_le_iff {M : A →L[𝕜] E →L[𝕜] E} {p : Submodule 𝕜 E}
    (hp : IsClosed (p : Set E)) :
    M.essentialSubmodule ≤ p ↔ ∀ a x, M a x ∈ p :=
  ⟨fun h a x ↦ h (apply_mem_essentialSubmodule M a x), fun h ↦ by
    rw [essentialSubmodule_eq_topologicalClosure_span]
    exact topologicalClosure_minimal _ (span_le.2 (by rintro _ ⟨⟨a, x⟩, rfl⟩; exact h a x)) hp⟩

/-- A continuous operator `T` commuting with `M` (`M a (T x) = T (M a x)`) leaves
`M.essentialSubmodule` invariant. -/
theorem apply_mem_essentialSubmodule_of_comm {M : A →L[𝕜] E →L[𝕜] E} {T : E →L[𝕜] E}
    (hMT : ∀ a x, M a (T x) = T (M a x)) {x : E} (hx : x ∈ M.essentialSubmodule) :
    T x ∈ M.essentialSubmodule :=
  (essentialSubmodule_le_iff (p := M.essentialSubmodule.comap T.toLinearMap)
    ((isClosed_essentialSubmodule M).preimage T.continuous)).2
    (fun a y ↦ by
      rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, ← hMT]
      exact apply_mem_essentialSubmodule M a (T y))
    hx

/-- The two-sided essential submodule of two continuous linear maps `L, R : A →L[𝕜] E →L[𝕜] E`
into the bounded-convergence operator space (no joint continuity of the uncurried maps is assumed),
defined as the closed linear span of `{L a (R b x) | a b : A, x : E}`. -/
def essentialBimoduleSubmodule (L R : A →L[𝕜] E →L[𝕜] E) : Submodule 𝕜 E :=
  (span 𝕜 (Set.range fun p : A × A × E ↦ L p.1 (R p.2.1 p.2.2))).topologicalClosure

/-- Unfolding lemma for `ContinuousLinearMap.essentialBimoduleSubmodule`. -/
theorem essentialBimoduleSubmodule_eq_topologicalClosure_span (L R : A →L[𝕜] E →L[𝕜] E) :
    essentialBimoduleSubmodule L R =
      (span 𝕜 (Set.range fun p : A × A × E ↦ L p.1 (R p.2.1 p.2.2))).topologicalClosure := by
  unfold essentialBimoduleSubmodule
  rfl

/-- The two-sided essential submodule is closed. -/
theorem isClosed_essentialBimoduleSubmodule (L R : A →L[𝕜] E →L[𝕜] E) :
    IsClosed (essentialBimoduleSubmodule L R : Set E) :=
  isClosed_topologicalClosure _

/-- Every value `L a (R b x)` lies in `essentialBimoduleSubmodule L R`. -/
@[simp]
theorem apply_left_apply_right_mem_essentialBimoduleSubmodule (L R : A →L[𝕜] E →L[𝕜] E)
    (a b : A) (x : E) :
    L a (R b x) ∈ essentialBimoduleSubmodule L R :=
  le_topologicalClosure _ (subset_span ⟨(a, b, x), rfl⟩)

/-- `essentialBimoduleSubmodule L R` is the least closed submodule containing every value
`L a (R b x)`. -/
theorem essentialBimoduleSubmodule_le_iff {L R : A →L[𝕜] E →L[𝕜] E} {p : Submodule 𝕜 E}
    (hp : IsClosed (p : Set E)) :
    essentialBimoduleSubmodule L R ≤ p ↔ ∀ a b x, L a (R b x) ∈ p :=
  ⟨fun h a b x ↦ h (apply_left_apply_right_mem_essentialBimoduleSubmodule L R a b x), fun h ↦ by
    rw [essentialBimoduleSubmodule_eq_topologicalClosure_span]
    exact topologicalClosure_minimal _
      (span_le.2 (by rintro _ ⟨⟨a, b, x⟩, rfl⟩; exact h a b x)) hp⟩

/-- When two maps `L, R : A →L[𝕜] E →L[𝕜] E` commute pointwise, swapping them does not change the
two-sided essential submodule. -/
theorem essentialBimoduleSubmodule_comm {L R : A →L[𝕜] E →L[𝕜] E}
    (hLR : ∀ a b x, L a (R b x) = R b (L a x)) :
    essentialBimoduleSubmodule L R = essentialBimoduleSubmodule R L := by
  refine le_antisymm ?_ ?_
  · exact (essentialBimoduleSubmodule_le_iff (isClosed_essentialBimoduleSubmodule R L)).2
      fun a b x ↦ by
        rw [hLR]
        exact apply_left_apply_right_mem_essentialBimoduleSubmodule R L b a x
  · exact (essentialBimoduleSubmodule_le_iff (isClosed_essentialBimoduleSubmodule L R)).2
      fun a b x ↦ by
        rw [← hLR]
        exact apply_left_apply_right_mem_essentialBimoduleSubmodule L R b a x

/-- Precomposing an action with `MulOpposite.unop` preserves its essential submodule. -/
@[simp]
theorem essentialSubmodule_compUnop (M : A →L[𝕜] E →L[𝕜] E) :
    M.compUnop.essentialSubmodule = M.essentialSubmodule :=
  le_antisymm
    ((essentialSubmodule_le_iff (isClosed_essentialSubmodule M)).2 fun _ _ ↦ by simp)
    ((essentialSubmodule_le_iff (isClosed_essentialSubmodule _)).2 fun a x ↦ by
      simpa using apply_mem_essentialSubmodule M.compUnop (.op a) x)

/-- Precomposing two actions with `MulOpposite.unop` preserves their two-sided essential
submodule. -/
@[simp]
theorem essentialBimoduleSubmodule_compUnop (L R : A →L[𝕜] E →L[𝕜] E) :
    essentialBimoduleSubmodule L.compUnop R.compUnop = essentialBimoduleSubmodule L R :=
  le_antisymm
    ((essentialBimoduleSubmodule_le_iff (isClosed_essentialBimoduleSubmodule L R)).2
      fun _ _ _ ↦ by simp)
    ((essentialBimoduleSubmodule_le_iff (isClosed_essentialBimoduleSubmodule _ _)).2 fun a b x ↦ by
      simpa using apply_left_apply_right_mem_essentialBimoduleSubmodule L.compUnop R.compUnop
        (.op a) (.op b) x)

/-- The two-sided essential submodule is contained in the left essential submodule. -/
theorem essentialBimoduleSubmodule_le_left (L R : A →L[𝕜] E →L[𝕜] E) :
    essentialBimoduleSubmodule L R ≤ L.essentialSubmodule :=
  (essentialBimoduleSubmodule_le_iff (isClosed_essentialSubmodule L)).2 fun a b x ↦
    apply_mem_essentialSubmodule L a (R b x)

/-- The two-sided essential submodule is contained in the right essential submodule when the actions
commute. -/
theorem essentialBimoduleSubmodule_le_right {L R : A →L[𝕜] E →L[𝕜] E}
    (hLR : ∀ a b x, L a (R b x) = R b (L a x)) :
    essentialBimoduleSubmodule L R ≤ R.essentialSubmodule :=
  (essentialBimoduleSubmodule_le_iff (isClosed_essentialSubmodule R)).2 fun a b x ↦ by
    rw [hLR]
    exact apply_mem_essentialSubmodule R b (L a x)

/-- Applying the left action `L a` to an element of `R.essentialSubmodule` lands in the two-sided
essential submodule `essentialBimoduleSubmodule L R`. -/
theorem apply_left_mem_essentialBimoduleSubmodule_of_mem_right {L R : A →L[𝕜] E →L[𝕜] E}
    (a : A) {x : E} (hx : x ∈ R.essentialSubmodule) :
    L a x ∈ essentialBimoduleSubmodule L R :=
  (essentialSubmodule_le_iff
      (p := (essentialBimoduleSubmodule L R).comap (L a).toLinearMap)
      ((isClosed_essentialBimoduleSubmodule L R).preimage (L a).continuous)).2
    (fun b z ↦ apply_left_apply_right_mem_essentialBimoduleSubmodule L R a b z)
    hx

/-- If `L` and `R` commute, applying the right action `R b` to an element of `L.essentialSubmodule`
lands in the two-sided essential submodule `essentialBimoduleSubmodule L R`. -/
theorem apply_right_mem_essentialBimoduleSubmodule_of_mem_left {L R : A →L[𝕜] E →L[𝕜] E}
    (hLR : ∀ a b x, L a (R b x) = R b (L a x)) (b : A) {y : E} (hy : y ∈ L.essentialSubmodule) :
    R b y ∈ essentialBimoduleSubmodule L R := by
  rw [essentialBimoduleSubmodule_comm hLR]
  exact apply_left_mem_essentialBimoduleSubmodule_of_mem_right b hy

/-- The two-sided essential submodule is invariant under the left action `L`. -/
theorem apply_left_mem_essentialBimoduleSubmodule [Mul A] {L R : A →L[𝕜] E →L[𝕜] E}
    (hL : ∀ a b x, L (a * b) x = L a (L b x)) (a : A) {x : E}
    (hx : x ∈ essentialBimoduleSubmodule L R) :
    L a x ∈ essentialBimoduleSubmodule L R :=
  (essentialBimoduleSubmodule_le_iff
      (p := (essentialBimoduleSubmodule L R).comap (L a).toLinearMap)
      ((isClosed_essentialBimoduleSubmodule L R).preimage (L a).continuous)).2
    (fun b c y ↦ by
      rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, ← hL]
      exact apply_left_apply_right_mem_essentialBimoduleSubmodule L R (a * b) c y)
    hx

/-- When `L` and `R` commute, the two-sided essential submodule is invariant under `R`. -/
theorem apply_right_mem_essentialBimoduleSubmodule {L R : A →L[𝕜] E →L[𝕜] E}
    (hLR : ∀ a b x, L a (R b x) = R b (L a x)) (a : A) {x : E}
    (hx : x ∈ essentialBimoduleSubmodule L R) :
    R a x ∈ essentialBimoduleSubmodule L R :=
  apply_right_mem_essentialBimoduleSubmodule_of_mem_left hLR a
    (essentialBimoduleSubmodule_le_left L R hx)

/-- When two maps `L, R : A →L[𝕜] E →L[𝕜] E` commute pointwise, the two-sided essential submodule
`essentialBimoduleSubmodule L R` is `⊤` if and only if both one-sided essential submodules
`L.essentialSubmodule` and `R.essentialSubmodule` are `⊤`. -/
theorem essentialBimoduleSubmodule_eq_top_iff {L R : A →L[𝕜] E →L[𝕜] E}
    (hLR : ∀ a b x, L a (R b x) = R b (L a x)) :
    essentialBimoduleSubmodule L R = ⊤ ↔
      L.essentialSubmodule = ⊤ ∧ R.essentialSubmodule = ⊤ := by
  refine ⟨fun h ↦ ⟨eq_top_iff.2 (h ▸ essentialBimoduleSubmodule_le_left L R),
    eq_top_iff.2 (h ▸ essentialBimoduleSubmodule_le_right hLR)⟩, fun ⟨hL, hR⟩ ↦ ?_⟩
  have hle : L.essentialSubmodule ≤ essentialBimoduleSubmodule L R :=
    (essentialSubmodule_le_iff (isClosed_essentialBimoduleSubmodule L R)).2 fun a x ↦
      apply_left_mem_essentialBimoduleSubmodule_of_mem_right a (hR ▸ Submodule.mem_top)
  exact eq_top_iff.2 (hL ▸ hle)

/-- If `M e z → z` along a proper filter `l`, then `z` lies in `M.essentialSubmodule`. -/
theorem mem_essentialSubmodule_of_tendsto_apply (M : A →L[𝕜] E →L[𝕜] E)
    {l : Filter A} [l.NeBot] {z : E} (h : Tendsto (fun e ↦ M e z) l (𝓝 z)) :
    z ∈ M.essentialSubmodule :=
  (isClosed_essentialSubmodule M).mem_of_tendsto h <| .of_forall fun e ↦
    apply_mem_essentialSubmodule M e z

end EssentialSubmodule

section DenseRange

variable {𝕜 A B E : Type*} [NormedField 𝕜]
  [AddCommMonoid A] [Module 𝕜 A] [TopologicalSpace A]
  [AddCommMonoid B] [Module 𝕜 B] [TopologicalSpace B]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E]

/-- Precomposing an action with a continuous linear map with dense range preserves its essential
submodule. -/
theorem essentialSubmodule_comp_of_denseRange (M : A →L[𝕜] E →L[𝕜] E) {f : B →L[𝕜] A}
    (hf : DenseRange f) :
    (M.comp f).essentialSubmodule = M.essentialSubmodule := by
  simp only [essentialSubmodule_eq_topologicalClosure_span, comp_apply]
  have h₁ : (Set.range fun p : B × E ↦ M (f p.1) p.2) = ⋃ b, Set.range fun x ↦ M (f b) x := by
    ext y
    simp [Prod.exists]
  have h₂ : (Set.range fun p : A × E ↦ M p.1 p.2) = ⋃ a, Set.range fun x ↦ M a x := by
    ext y
    simp [Prod.exists]
  rw [h₁, h₂]
  exact hf.topologicalClosure_span_iUnion_range_comp_eq (L := fun a x ↦ M a x) fun _ ↦ by fun_prop

/-- Precomposing two actions with a continuous linear map with dense range preserves their two-sided
essential submodule. -/
theorem essentialBimoduleSubmodule_comp_of_denseRange (L R : A →L[𝕜] E →L[𝕜] E) {f : B →L[𝕜] A}
    (hf : DenseRange f) :
    essentialBimoduleSubmodule (L.comp f) (R.comp f) = essentialBimoduleSubmodule L R := by
  simp only [essentialBimoduleSubmodule_eq_topologicalClosure_span, comp_apply]
  have h₁ : (Set.range fun p : B × B × E ↦ L (f p.1) (R (f p.2.1) p.2.2)) =
      ⋃ b₁ : B, Set.range fun p : B × E ↦ L (f b₁) (R (f p.1) p.2) := by
    ext y
    simp [Prod.exists]
  have h₂ : (⋃ a : A, Set.range fun p : B × E ↦ L a (R (f p.1) p.2)) =
      ⋃ b : B, Set.range fun p : A × E ↦ L p.1 (R (f b) p.2) := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_range, Prod.exists]
    exact ⟨fun ⟨a, b, x, h⟩ ↦ ⟨b, a, x, h⟩, fun ⟨b, a, x, h⟩ ↦ ⟨a, b, x, h⟩⟩
  have h₃ : (⋃ b : A, Set.range fun p : A × E ↦ L p.1 (R b p.2)) =
      Set.range fun p : A × A × E ↦ L p.1 (R p.2.1 p.2.2) := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_range, Prod.exists]
    exact ⟨fun ⟨b, a, x, h⟩ ↦ ⟨a, b, x, h⟩, fun ⟨a, b, x, h⟩ ↦ ⟨b, a, x, h⟩⟩
  calc
    _ = (span 𝕜 (⋃ b₁ : B, Set.range fun p : B × E ↦
          L (f b₁) (R (f p.1) p.2))).topologicalClosure := by
      rw [h₁]
    _ = (span 𝕜 (⋃ a : A, Set.range fun p : B × E ↦
          L a (R (f p.1) p.2))).topologicalClosure :=
      hf.topologicalClosure_span_iUnion_range_comp_eq
        (L := fun a (p : B × E) ↦ L a (R (f p.1) p.2)) fun _ ↦ by fun_prop
    _ = (span 𝕜 (⋃ b : B, Set.range fun p : A × E ↦
          L p.1 (R (f b) p.2))).topologicalClosure := by
      rw [h₂]
    _ = (span 𝕜 (⋃ b : A, Set.range fun p : A × E ↦ L p.1 (R b p.2))).topologicalClosure :=
      hf.topologicalClosure_span_iUnion_range_comp_eq
        (L := fun b (p : A × E) ↦ L p.1 (R b p.2)) fun _ ↦ by fun_prop
    _ = _ := by rw [h₃]

end DenseRange

end ContinuousLinearMap
