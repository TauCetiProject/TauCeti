/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Variants of the Tietze extension theorem

Let `e : X₁ → X` be a closed embedding into a normal space and let `s` and `t` be disjoint closed
subsets of `X`. A continuous function `f` on `X₁` with values in a space satisfying the Tietze
extension property, equal to `a` on `e ⁻¹' s` and to `b` on `e ⁻¹' t`, extends along `e` to a
continuous function on `X` equal to `a` on all of `s` and to `b` on all of `t`
(`ContinuousMap.exists_extension_eqOn_const`). For `X₁` empty this is Urysohn's lemma.

This relative form of Urysohn's lemma is what proves normality of spaces built by attaching:
a separating function on the old space is extended over the attached space while it separates the
traces of two closed sets there.

Restating the Tietze extension theorem itself, restriction along a closed embedding `e : C(X₁, X)`
into a normal space is surjective on continuous maps into a Tietze extension space
(`ContinuousMap.surjective_comp_of_isClosedEmbedding`), and, for a topological algebra with the
Tietze extension property, the algebra map `ContinuousMap.compRightAlgHom R A e` is surjective
(`ContinuousMap.surjective_compRightAlgHom_of_isClosedEmbedding`).

For a continuous map `p : K → X` from a compact space to a normal Hausdorff space that need not be
injective, a continuous map `f` from `K` to a space with the Tietze extension property is `χ ∘ p`
for a continuous `χ` on `X` exactly when it is constant on the fibres of `p`
(`ContinuousMap.exists_comp_eq_iff_factorsThrough`).

In a locally compact Hausdorff space, a map continuous on a compact set `K`, with values in a
topological real module that has the Tietze extension property, agrees on `K` with a continuous map
of compact support (`ContinuousOn.exists_continuous_hasCompactSupport_eqOn`).

## References

* J. R. Munkres, *Topology*, 2nd ed., Prentice Hall (2000), §35, Theorem 35.1.

## Attribution

`ContinuousMap.exists_comp_eq_iff_factorsThrough` is ported from
`New.SiegelWeil.exists_continuousMap_comp_eq` in `src/Lib/Weil/Periods/DescentVanishing.lean` of
the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean).
-/

public section

open Set

universe u₁ u v

namespace ContinuousMap

variable {X₁ : Type u₁} [TopologicalSpace X₁] {X : Type u} [TopologicalSpace X] [NormalSpace X]
  {Y : Type v} [TopologicalSpace Y] [TietzeExtension.{u, v} Y] {e : X₁ → X}

/-- **Tietze extension with prescribed values.** Let `e` be a closed embedding into a normal
space and let `s` and `t` be disjoint closed sets. A continuous function `f` equal to `a` on
`e ⁻¹' s` and to `b` on `e ⁻¹' t` extends along `e` to a continuous function equal to `a` on `s`
and to `b` on `t`. -/
theorem exists_extension_eqOn_const (he : Topology.IsClosedEmbedding e) (f : C(X₁, Y))
    {s t : Set X} (hs : IsClosed s) (ht : IsClosed t) (hst : Disjoint s t) {a b : Y}
    (hfs : EqOn f (fun _ ↦ a) (e ⁻¹' s)) (hft : EqOn f (fun _ ↦ b) (e ⁻¹' t)) :
    ∃ g : C(X, Y), g ∘ e = f ∧ EqOn g (fun _ ↦ a) s ∧ EqOn g (fun _ ↦ b) t := by
  classical
  obtain ⟨g₀, hg₀⟩ := f.exists_extension' he
  -- The function to extend: `a` on `s`, `b` on `t` and `g₀` elsewhere. It is continuous on each
  -- of the closed sets `range e`, `s` and `t`, hence on their union.
  let φ : X → Y := s.piecewise (fun _ ↦ a) (t.piecewise (fun _ ↦ b) g₀)
  have hφs : EqOn φ (fun _ ↦ a) s := fun x hx ↦ by simp [φ, hx]
  have hφt : EqOn φ (fun _ ↦ b) t := fun x hx ↦ by
    simp [φ, hx, hst.notMem_of_mem_right hx]
  have hφe : EqOn φ g₀ (range e) := by
    rintro _ ⟨x, rfl⟩
    have hg₀x : g₀ (e x) = f x := congrFun hg₀ x
    by_cases hs' : e x ∈ s
    · rw [hφs hs', hg₀x, hfs hs']
    by_cases ht' : e x ∈ t
    · rw [hφt ht', hg₀x, hft ht']
    simp [φ, hs', ht']
  have hC : IsClosed (range e ∪ s ∪ t) := (he.isClosed_range.union hs).union ht
  have hφ : ContinuousOn φ (range e ∪ s ∪ t) :=
    ((g₀.continuous.continuousOn.congr hφe).union_of_isClosed
      (continuousOn_const.congr hφs) he.isClosed_range hs).union_of_isClosed
      (continuousOn_const.congr hφt) (he.isClosed_range.union hs) ht
  obtain ⟨g, hg⟩ := (⟨_, hφ.domRestrict⟩ : C(↥(range e ∪ s ∪ t), Y)).exists_restrict_eq hC
  have hgφ : EqOn g φ (range e ∪ s ∪ t) := fun x hx ↦ congr($hg ⟨x, hx⟩)
  refine ⟨g, funext fun x ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [Function.comp_apply, hgφ (.inl (.inl ⟨x, rfl⟩)), hφe ⟨x, rfl⟩, ← hg₀, Function.comp_apply]
  · rw [hgφ (.inl (.inr hx)), hφs hx]
  · rw [hgφ (.inr hx), hφt hx]

/-- Restriction along a closed embedding into a normal space is surjective on continuous maps into
a space with the Tietze extension property. -/
theorem surjective_comp_of_isClosedEmbedding {e : C(X₁, X)} (he : Topology.IsClosedEmbedding e) :
    Function.Surjective fun f : C(X, Y) ↦ f.comp e :=
  fun f ↦ (f.exists_extension he).imp fun g hg ↦ by ext x; exact congr($hg x)

/-- Let `p : K → X` be a continuous map from a compact space to a normal Hausdorff space. A
continuous map `f` from `K` to a space with the Tietze extension property is `χ ∘ p` for a
continuous `χ` on `X` exactly when it is constant on the fibres of `p`. -/
theorem exists_comp_eq_iff_factorsThrough {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space X] {p : C(K, X)} {f : C(K, Y)} :
    (∃ χ : C(X, Y), χ.comp p = f) ↔ Function.FactorsThrough f p := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨χ, rfl⟩ a b hab
    rw [comp_apply, comp_apply, hab]
  -- `f` descends to the image of `p`, which is closed, and extends from there.
  let q : C(K, Set.range p) := ⟨Set.rangeFactorization p, by fun_prop⟩
  have hq : Topology.IsQuotientMap q := .of_surjective_continuous Set.rangeFactorization_surjective
    q.continuous
  have hfq : Function.FactorsThrough f q := fun a b hab ↦
    h (by simpa [q] using congrArg Subtype.val hab)
  obtain ⟨χ, hχ⟩ := (hq.lift f hfq).exists_restrict_eq (isCompact_range p.continuous).isClosed
  refine ⟨χ, ext fun a ↦ ?_⟩
  have hqa : (q a : X) = p a := by simp [q]
  rw [comp_apply, ← hqa, ← restrict_apply χ, hχ, ← comp_apply, hq.lift_comp]

/-- Restriction along a closed embedding into a normal space is a surjective algebra map on
functions with values in a topological algebra with the Tietze extension property, such as `ℝ`
or `ℂ` (`ContinuousMap.surjective_comp_of_isClosedEmbedding`). -/
theorem surjective_compRightAlgHom_of_isClosedEmbedding (R : Type*) {A : Type v} [CommSemiring R]
    [Semiring A] [Algebra R A] [TopologicalSpace A] [IsTopologicalSemiring A]
    [TietzeExtension.{u, v} A] {e : C(X₁, X)} (he : Topology.IsClosedEmbedding e) :
    Function.Surjective (compRightAlgHom R A e) := fun f ↦ by
  simpa [compRightAlgHom_apply] using surjective_comp_of_isClosedEmbedding he f

end ContinuousMap

/-- **Compactly supported extension.** In a locally compact Hausdorff space, a map continuous on a
compact set `K`, with values in a topological real module that has the Tietze extension property,
agrees on `K` with a continuous map of compact support: extend it to the one-point compactification,
which is normal, and multiply by a compactly supported Urysohn cutoff equal to `1` on `K`. -/
theorem ContinuousOn.exists_continuous_hasCompactSupport_eqOn {X : Type u} {E : Type v}
    [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] [ContinuousSMul ℝ E] [TietzeExtension.{u, v} E] {u : X → E} {K : Set X}
    (hu : ContinuousOn u K) (hK : IsCompact K) :
    ∃ g : X → E, Continuous g ∧ HasCompactSupport g ∧ EqOn g u K := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have he : Topology.IsClosedEmbedding fun x : K ↦ ((x : X) : OnePoint X) :=
    (OnePoint.continuous_coe.comp continuous_subtypeVal).isClosedEmbedding
      (OnePoint.coe_injective.comp Subtype.val_injective)
  obtain ⟨g, hg⟩ := ContinuousMap.exists_extension' he ⟨_, hu.domRestrict⟩
  obtain ⟨χ, hχ, -, hχc, -⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (disjoint_empty _)
  refine ⟨fun x ↦ χ x • g x, χ.continuous.smul (g.continuous.comp OnePoint.continuous_coe),
    hχc.smul_right, fun x hx ↦ ?_⟩
  have h : g x = u x := congrFun hg ⟨x, hx⟩
  simp only [hχ hx, Pi.one_apply, one_smul, h]
