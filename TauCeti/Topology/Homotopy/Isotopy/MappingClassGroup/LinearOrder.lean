/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.Ambient
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.UnitInterval
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Topology.Homotopy.Isotopy.Manifold

/-!
# Ambient mapping classes of linearly ordered spaces

The final homeomorphism of an ambient isotopy of a linearly ordered space is strictly increasing:
two points `a < b` cannot change order along the isotopy, since by the intermediate value theorem
their tracks would meet, while every slice is injective. Hence a strictly decreasing
homeomorphism, such as `x ↦ -x` on `ℝ` or the flip `t ↦ 1 - t` of the unit interval, is not
ambient isotopic to the identity.

On `ℝ` the converse holds: a strictly increasing homeomorphism `f` is joined to the identity by
the straight-line isotopy `(1 - t) x + t f(x)`, whose slices are increasing homeomorphisms. So the
homeomorphisms ambient isotopic to the identity are exactly the increasing ones, and `ℝ` has two
ambient mapping classes.

## Main results

* `TauCeti.AmbientIsotopy.strictMono_final`: the final map of an ambient isotopy of a linearly
  ordered space is strictly increasing.
* `TauCeti.notMem_ambientIsotopicToIdSubgroup_of_strictAnti`: a strictly decreasing
  homeomorphism of a nontrivial linearly ordered space is not ambient isotopic to the identity.
* `TauCeti.mem_ambientIsotopicToIdSubgroup_real_iff`: a homeomorphism of `ℝ` is ambient isotopic
  to the identity exactly when it is strictly increasing.
* `TauCeti.natCard_ambientMappingClassGroup_real`: `ℝ` has two ambient mapping classes.
* `TauCeti.symm_notMem_ambientIsotopicToIdSubgroup`: the flip of the unit interval is not
  ambient isotopic to the identity.
-/

public section

open Set unitInterval

namespace TauCeti

section LinearOrder

variable {Y : Type*} [TopologicalSpace Y] [LinearOrder Y] [OrderClosedTopology Y]

/-- **Ambient isotopies preserve the order.** The final map of an ambient isotopy of a linearly
ordered space is strictly increasing: the tracks of two points `a < b` would otherwise meet by the
intermediate value theorem, while every slice is injective. -/
theorem AmbientIsotopy.strictMono_final (Φ : AmbientIsotopy Y) : StrictMono Φ.final := by
  intro a b hab
  by_contra h
  rw [not_lt] at h
  obtain ⟨t, ht⟩ := intermediate_value_univ₂ (a := (0 : I)) (b := 1)
    (f := fun s ↦ Φ.toContinuousMap (s, a)) (g := fun s ↦ Φ.toContinuousMap (s, b))
    (by fun_prop) (by fun_prop) (by simpa only [Φ.map_zero_left] using hab.le)
    (by simpa only [final_apply] using h)
  exact hab.ne ((Φ.isHomeomorph_apply t).injective ht)

/-- A strictly decreasing homeomorphism of a nontrivial linearly ordered space is not ambient
isotopic to the identity. -/
theorem notMem_ambientIsotopicToIdSubgroup_of_strictAnti [Nontrivial Y] {f : Y ≃ₜ Y}
    (hf : StrictAnti f) : f ∉ ambientIsotopicToIdSubgroup Y := by
  intro hmem
  obtain ⟨Φ, rfl⟩ := mem_ambientIsotopicToIdSubgroup.1 hmem
  obtain ⟨a, b, hab⟩ := exists_pair_lt Y
  have h := Φ.strictMono_final hab
  rw [← AmbientIsotopy.finalHomeomorph_apply, ← AmbientIsotopy.finalHomeomorph_apply] at h
  exact (hf hab).not_gt h

end LinearOrder

section Real

/-- The straight-line homotopy `(1 - t) x + t f(x)` from the identity of `ℝ` to a strictly
increasing map `f` is strictly increasing at every time. -/
private theorem strictMono_lineMap {f : ℝ → ℝ} (hf : StrictMono f) (t : I) :
    StrictMono fun x ↦ (1 - (t : ℝ)) * x + t * f x := by
  intro x y hxy
  rcases (unitInterval.le_one t).lt_or_eq with ht | ht
  · have := mul_lt_mul_of_pos_left hxy (by linarith : (0 : ℝ) < 1 - t)
    have := mul_le_mul_of_nonneg_left (hf hxy).le (unitInterval.nonneg t)
    linarith
  · simp only [ht, sub_self, zero_mul, one_mul, zero_add]
    exact hf hxy

/-- The straight-line homotopy from the identity of `ℝ` to a strictly increasing homeomorphism
`f` is onto at every time. -/
private theorem surjective_lineMap {f : ℝ ≃ₜ ℝ} (hf : StrictMono f) (t : I) :
    Function.Surjective fun x ↦ (1 - (t : ℝ)) * x + t * f x := by
  intro y
  have h0 : 0 ≤ (t : ℝ) := unitInterval.nonneg t
  have h1 : 0 ≤ 1 - (t : ℝ) := by linarith [unitInterval.le_one t]
  set a := min y (f.symm y)
  set b := max y (f.symm y)
  have hfa : f a ≤ y := by
    simpa only [f.apply_symm_apply] using hf.monotone (min_le_right y (f.symm y))
  have hfb : y ≤ f b := by
    simpa only [f.apply_symm_apply] using hf.monotone (le_max_right y (f.symm y))
  have hya : (1 - (t : ℝ)) * a + t * f a ≤ y := by
    have := mul_le_mul_of_nonneg_left (min_le_left y (f.symm y)) h1
    have := mul_le_mul_of_nonneg_left hfa h0
    linarith
  have hyb : y ≤ (1 - (t : ℝ)) * b + t * f b := by
    have := mul_le_mul_of_nonneg_left (le_max_left y (f.symm y)) h1
    have := mul_le_mul_of_nonneg_left hfb h0
    linarith
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (a := a) (b := b) min_le_max
    (f := fun x ↦ (1 - (t : ℝ)) * x + t * f x) (by fun_prop) ⟨hya, hyb⟩
  exact ⟨x, hx⟩

/-- **The ambient isotopy class of a homeomorphism of `ℝ`.** A homeomorphism of `ℝ` is ambient
isotopic to the identity exactly when it is strictly increasing. -/
theorem mem_ambientIsotopicToIdSubgroup_real_iff {f : ℝ ≃ₜ ℝ} :
    f ∈ ambientIsotopicToIdSubgroup ℝ ↔ StrictMono f := by
  refine ⟨?_, fun hf ↦ ?_⟩
  · intro hmem
    obtain ⟨Φ, rfl⟩ := mem_ambientIsotopicToIdSubgroup.1 hmem
    intro a b h
    simpa only [AmbientIsotopy.finalHomeomorph_apply] using Φ.strictMono_final h
  let F : Isotopy ((Homeomorph.refl ℝ : ℝ ≃ₜ ℝ) : C(ℝ, ℝ)) (f : C(ℝ, ℝ)) :=
    { toFun := fun p ↦ (1 - (p.1 : ℝ)) * p.2 + p.1 * f p.2
      continuous_toFun := by fun_prop
      map_zero_left := fun x ↦ by simp
      map_one_left := fun x ↦ by simp
      prop' := fun t ↦ (strictMono_lineMap hf t).isEmbedding_of_ordConnected
        (by rw [(surjective_lineMap hf t).range_eq]; exact ordConnected_univ) }
  obtain ⟨Φ, hΦ⟩ := ambientIsotopic_def.1 <|
    F.ambientIsotopic_of_surjective (E := ℝ) (Homeomorph.refl ℝ) (surjective_lineMap hf)
  refine mem_ambientIsotopicToIdSubgroup.2 ⟨Φ, Homeomorph.ext fun x ↦ ?_⟩
  simpa using congrArg (fun g : C(ℝ, ℝ) ↦ g x) hΦ

/-- **`ℝ` has two ambient mapping classes**, the classes of the identity and of `x ↦ -x`. -/
theorem natCard_ambientMappingClassGroup_real : Nat.card (AmbientMappingClassGroup ℝ) = 2 := by
  have hneg : StrictAnti (Homeomorph.neg ℝ) := fun _ _ h ↦ neg_lt_neg h
  have hne : (QuotientGroup.mk (Homeomorph.neg ℝ) : AmbientMappingClassGroup ℝ) ≠ 1 := by
    rw [ne_eq, QuotientGroup.eq_one_iff]
    exact notMem_ambientIsotopicToIdSubgroup_of_strictAnti hneg
  refine (Nat.card_eq_two_iff' 1).2 ⟨QuotientGroup.mk (Homeomorph.neg ℝ), hne, ?_⟩
  rintro c hc
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective c
  rw [ne_eq, QuotientGroup.eq_one_iff, mem_ambientIsotopicToIdSubgroup_real_iff] at hc
  rcases (f.continuous.strictMono_of_inj f.injective).resolve_left hc with hf
  rw [QuotientGroup.eq, mem_ambientIsotopicToIdSubgroup_real_iff]
  intro x y hxy
  change f.symm (-x) < f.symm (-y)
  exact (hf.lt_iff_gt (a := f.symm (-y)) (b := f.symm (-x))).1 (by simpa using neg_lt_neg hxy)

end Real

/-- **The flip of the unit interval is not ambient isotopic to the identity**: an ambient isotopy
preserves the order. Since the unit interval is simply connected, this shows that the outer
action of the ambient mapping classes on the fundamental group need not be injective. -/
theorem symm_notMem_ambientIsotopicToIdSubgroup :
    (⟨⟨σ, σ, symm_symm, symm_symm⟩, continuous_symm, continuous_symm⟩ : I ≃ₜ I) ∉
      ambientIsotopicToIdSubgroup I :=
  notMem_ambientIsotopicToIdSubgroup_of_strictAnti fun _ _ h ↦ symm_lt_symm.2 h

end TauCeti
