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
import Mathlib.LinearAlgebra.AffineSpace.Ordered
import TauCeti.Topology.Homotopy.Affine
import TauCeti.Topology.Homotopy.Isotopy.Manifold

/-!
# Ambient mapping classes of linearly ordered spaces

The final homeomorphism of an ambient isotopy of a linearly ordered space is strictly increasing:
two points `a < b` cannot change order along the isotopy, since by the intermediate value theorem
their tracks would meet, while every slice is injective. Hence a strictly decreasing
homeomorphism, such as `x ↦ -x` on `ℝ` or the flip `t ↦ 1 - t` of the unit interval, is not
ambient isotopic to the identity. When moreover every strictly increasing homeomorphism is ambient
isotopic to the identity and some homeomorphism is strictly decreasing, there are exactly two
ambient mapping classes.

On `ℝ` and on the unit interval this applies: a strictly increasing homeomorphism `f` is
joined to the identity by the straight-line isotopy `(1 - t) x + t f(x)`
(`ContinuousMap.Homotopy.affine`), whose slices are increasing homeomorphisms. So the
homeomorphisms ambient isotopic to the identity are exactly the increasing ones, and `ℝ` and the
unit interval have two ambient mapping classes each.

## Main results

* `TauCeti.AmbientIsotopy.final_strictMono`: the final map of an ambient isotopy of a linearly
  ordered space is strictly increasing.
* `TauCeti.strictMono_of_mem_ambientIsotopicToIdSubgroup`: a homeomorphism of a linearly ordered
  space that is ambient isotopic to the identity is strictly increasing.
* `TauCeti.notMem_ambientIsotopicToIdSubgroup_of_strictAnti`: a strictly decreasing
  homeomorphism of a nontrivial linearly ordered space is not ambient isotopic to the identity.
* `TauCeti.Isotopy.ofStrictMono`: a homotopy of linearly ordered spaces with strictly increasing,
  onto slices is an isotopy.
* `TauCeti.natCard_ambientMappingClassGroup_eq_two`: a linearly ordered space whose strictly
  increasing homeomorphisms are ambient isotopic to the identity, and which has a strictly
  decreasing homeomorphism, has two ambient mapping classes.
* `TauCeti.mem_ambientIsotopicToIdSubgroup_real_iff`: a homeomorphism of `ℝ` is ambient isotopic
  to the identity exactly when it is strictly increasing.
* `TauCeti.natCard_ambientMappingClassGroup_real`: `ℝ` has two ambient mapping classes.
* `TauCeti.symmHomeomorph_notMem_ambientIsotopicToIdSubgroup`: the flip of the unit interval is
  not ambient isotopic to the identity.
* `TauCeti.natCard_ambientMappingClassGroup_unitInterval`: the unit interval has two ambient
  mapping classes.
-/

public section

open Set unitInterval AffineMap

namespace TauCeti

section LinearOrder

variable {Y : Type*} [TopologicalSpace Y] [LinearOrder Y] [OrderClosedTopology Y]

/-- **Ambient isotopies preserve the order.** The final map of an ambient isotopy of a linearly
ordered space is strictly increasing: the tracks of two points `a < b` would otherwise meet by the
intermediate value theorem, while every slice is injective. -/
theorem AmbientIsotopy.final_strictMono (Φ : AmbientIsotopy Y) : StrictMono Φ.final := by
  intro a b hab
  by_contra h
  rw [not_lt] at h
  obtain ⟨t, ht⟩ := intermediate_value_univ₂ (a := (0 : I)) (b := 1)
    (f := fun s ↦ Φ.toContinuousMap (s, a)) (g := fun s ↦ Φ.toContinuousMap (s, b))
    (by fun_prop) (by fun_prop) (by simpa only [Φ.map_zero_left] using hab.le)
    (by simpa only [final_apply] using h)
  exact hab.ne ((Φ.isHomeomorph_apply t).injective ht)

/-- A homeomorphism of a linearly ordered space that is ambient isotopic to the identity is
strictly increasing. -/
theorem strictMono_of_mem_ambientIsotopicToIdSubgroup {f : Y ≃ₜ Y}
    (hf : f ∈ ambientIsotopicToIdSubgroup Y) : StrictMono f := by
  obtain ⟨Φ, rfl⟩ := mem_ambientIsotopicToIdSubgroup.1 hf
  intro a b h
  simpa only [AmbientIsotopy.finalHomeomorph_apply] using Φ.final_strictMono h

/-- A strictly decreasing homeomorphism of a nontrivial linearly ordered space is not ambient
isotopic to the identity. -/
theorem notMem_ambientIsotopicToIdSubgroup_of_strictAnti [Nontrivial Y] {f : Y ≃ₜ Y}
    (hf : StrictAnti f) : f ∉ ambientIsotopicToIdSubgroup Y := fun hmem ↦
  let ⟨_, _, hab⟩ := exists_pair_lt Y
  (hf hab).not_gt (strictMono_of_mem_ambientIsotopicToIdSubgroup hmem hab)

end LinearOrder

section OrderTopology

variable {X Y : Type*} [TopologicalSpace X] [LinearOrder X] [OrderTopology X]
  [TopologicalSpace Y] [LinearOrder Y] [OrderTopology Y]

/-- A homotopy between maps of linearly ordered spaces whose slices are strictly increasing and
onto is an isotopy: each slice is strictly increasing with order-connected range, hence an
embedding. -/
def Isotopy.ofStrictMono {f₀ f₁ : C(X, Y)} (H : f₀.Homotopy f₁)
    (hmono : ∀ t, StrictMono fun x ↦ H (t, x))
    (hsurj : ∀ t, Function.Surjective fun x ↦ H (t, x)) : Isotopy f₀ f₁ where
  toHomotopy := H
  prop' t := (hmono t).isEmbedding_of_ordConnected
    (by rw [(hsurj t).range_eq]; exact ordConnected_univ)

@[simp]
theorem Isotopy.ofStrictMono_apply {f₀ f₁ : C(X, Y)} (H : f₀.Homotopy f₁)
    (hmono : ∀ t, StrictMono fun x ↦ H (t, x))
    (hsurj : ∀ t, Function.Surjective fun x ↦ H (t, x)) (p : I × X) :
    Isotopy.ofStrictMono H hmono hsurj p = H p :=
  (rfl)

end OrderTopology

section ConditionallyCompleteLinearOrder

variable {Y : Type*} [TopologicalSpace Y] [ConditionallyCompleteLinearOrder Y] [DenselyOrdered Y]
  [OrderTopology Y]

/-- **Two ambient mapping classes.** If every strictly increasing homeomorphism of a nontrivial
densely and completely ordered space is ambient isotopic to the identity, and some homeomorphism
`g` is strictly decreasing, then there are two ambient mapping classes: those of the identity and
of `g`. Every homeomorphism is strictly increasing or strictly decreasing, and the strictly
increasing ones are exactly those ambient isotopic to the identity. -/
theorem natCard_ambientMappingClassGroup_eq_two [Nontrivial Y]
    (hmono : ∀ f : Y ≃ₜ Y, StrictMono f → f ∈ ambientIsotopicToIdSubgroup Y)
    {g : Y ≃ₜ Y} (hg : StrictAnti g) : Nat.card (AmbientMappingClassGroup Y) = 2 := by
  have hne : (QuotientGroup.mk g : AmbientMappingClassGroup Y) ≠ 1 := by
    rw [ne_eq, QuotientGroup.eq_one_iff]
    exact notMem_ambientIsotopicToIdSubgroup_of_strictAnti hg
  refine (Nat.card_eq_two_iff' 1).2 ⟨QuotientGroup.mk g, hne, ?_⟩
  rintro c hc
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective c
  rw [ne_eq, QuotientGroup.eq_one_iff] at hc
  have hf : StrictAnti f :=
    (f.continuous.strictMono_of_inj f.injective).resolve_left (mt (hmono f) hc)
  refine QuotientGroup.eq.2 (hmono _ fun x y hxy ↦ ?_)
  rw [Homeomorph.mul_apply, Homeomorph.mul_apply, Homeomorph.inv_apply, Homeomorph.inv_apply]
  exact (hf.lt_iff_gt (a := f.symm (g y)) (b := f.symm (g x))).1 (by
    simpa only [Homeomorph.apply_symm_apply] using hg hxy)

end ConditionallyCompleteLinearOrder

section Real

/-- **The ambient isotopy class of a homeomorphism of `ℝ`.** A homeomorphism of `ℝ` is ambient
isotopic to the identity exactly when it is strictly increasing. -/
theorem mem_ambientIsotopicToIdSubgroup_real_iff {f : ℝ ≃ₜ ℝ} :
    f ∈ ambientIsotopicToIdSubgroup ℝ ↔ StrictMono f := by
  refine ⟨strictMono_of_mem_ambientIsotopicToIdSubgroup, fun hf ↦ ?_⟩
  -- The straight-line homotopy from the identity to `f`; its slices are increasing and onto.
  let H := ContinuousMap.Homotopy.affine ((Homeomorph.refl ℝ : ℝ ≃ₜ ℝ) : C(ℝ, ℝ))
    (f : C(ℝ, ℝ))
  -- `Homeomorph.refl ℝ x` is `x` by definition.
  have hH (t : I) (x : ℝ) : H (t, x) = lineMap x (f x) (t : ℝ) :=
    ContinuousMap.Homotopy.affine_apply _ _ (t, x)
  have hsurj (t : I) : Function.Surjective fun x ↦ H (t, x) := by
    intro y
    have hfa : f (min y (f.symm y)) ≤ y := by
      simpa only [f.apply_symm_apply] using hf.monotone (min_le_right y (f.symm y))
    have hfb : y ≤ f (max y (f.symm y)) := by
      simpa only [f.apply_symm_apply] using hf.monotone (le_max_right y (f.symm y))
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc min_le_max
      (f := fun x ↦ H (t, x)) (by fun_prop)
      ⟨by simpa only [hH, lineMap_same_apply] using
          lineMap_mono_endpoints (min_le_left y (f.symm y)) hfa (nonneg t) (le_one t),
        by simpa only [hH, lineMap_same_apply] using
          lineMap_mono_endpoints (le_max_left y (f.symm y)) hfb (nonneg t) (le_one t)⟩
    exact ⟨x, hx⟩
  let F := Isotopy.ofStrictMono H (fun t x y hxy ↦ by
    simpa only [hH] using lineMap_strict_mono_endpoints hxy (hf hxy) (nonneg t) (le_one t)) hsurj
  obtain ⟨Φ, hΦ⟩ := ambientIsotopic_def.1 <|
    F.ambientIsotopic_of_surjective (E := ℝ) (Homeomorph.refl ℝ) hsurj
  refine mem_ambientIsotopicToIdSubgroup.2 ⟨Φ, Homeomorph.ext fun x ↦ ?_⟩
  simpa using congrArg (fun g : C(ℝ, ℝ) ↦ g x) hΦ

/-- **`ℝ` has two ambient mapping classes**, the classes of the identity and of `x ↦ -x`. -/
theorem natCard_ambientMappingClassGroup_real : Nat.card (AmbientMappingClassGroup ℝ) = 2 :=
  natCard_ambientMappingClassGroup_eq_two (fun _ ↦ mem_ambientIsotopicToIdSubgroup_real_iff.2)
    (g := Homeomorph.neg ℝ) fun _ _ h ↦ neg_lt_neg h

end Real

section UnitInterval

/-- **The flip of the unit interval is not ambient isotopic to the identity**: an ambient isotopy
preserves the order. Since the unit interval is simply connected, this shows that the outer
action of the ambient mapping classes on the fundamental group need not be injective. -/
theorem symmHomeomorph_notMem_ambientIsotopicToIdSubgroup :
    symmHomeomorph ∉ ambientIsotopicToIdSubgroup I :=
  notMem_ambientIsotopicToIdSubgroup_of_strictAnti fun _ _ h ↦ symm_lt_symm.2 h

/-- **The ambient isotopy class of a homeomorphism of the unit interval.** A homeomorphism of
the unit interval is ambient isotopic to the identity exactly when it is strictly increasing. -/
theorem mem_ambientIsotopicToIdSubgroup_unitInterval_iff {f : I ≃ₜ I} :
    f ∈ ambientIsotopicToIdSubgroup I ↔ StrictMono f := by
  refine ⟨strictMono_of_mem_ambientIsotopicToIdSubgroup, fun hf ↦ ?_⟩
  -- The straight-line homotopy from the identity to `f`; its slices are increasing and onto.
  let H := ContinuousMap.Homotopy.affineOfConvex (convex_Icc (0 : ℝ) 1)
    ((Homeomorph.refl I : I ≃ₜ I) : C(I, I)) (f : C(I, I))
  -- `Homeomorph.refl I x` is `x` by definition.
  have hH (t x : I) : (H (t, x) : ℝ) = lineMap (x : ℝ) (f x : ℝ) (t : ℝ) :=
    ContinuousMap.Homotopy.coe_affineOfConvex _ _ _ (t, x)
  have h0 : f 0 = 0 := le_antisymm
    (by simpa only [f.apply_symm_apply] using hf.monotone (nonneg' : (0 : I) ≤ f.symm 0))
    nonneg'
  have h1 : f 1 = 1 := le_antisymm le_one'
    (by simpa only [f.apply_symm_apply] using hf.monotone (le_one' : f.symm 1 ≤ 1))
  have hsurj (t : I) : Function.Surjective fun x ↦ H (t, x) := by
    refine fun y ↦ intermediate_value_univ 0 1 (by fun_prop) ?_
    rw [Set.mem_Icc, ← Subtype.coe_le_coe, ← Subtype.coe_le_coe, hH, hH, h0, h1]
    simpa only [lineMap_same_apply] using ⟨nonneg y, le_one y⟩
  let F := Isotopy.ofStrictMono H (fun t x y hxy ↦ by
    rw [← Subtype.coe_lt_coe, hH, hH]
    exact lineMap_strict_mono_endpoints hxy (hf hxy) (nonneg t) (le_one t)) hsurj
  have htotal := F.isHomeomorph_totalMap_of_compactSpace (Homeomorph.refl I) hsurj
  refine mem_ambientIsotopicToIdSubgroup.2
    ⟨AmbientIsotopy.ofIsotopy (Homeomorph.refl I) F htotal, Homeomorph.ext fun x ↦ ?_⟩
  simpa using AmbientIsotopy.final_ofIsotopy_apply (Homeomorph.refl I) F htotal x

/-- **The unit interval has two ambient mapping classes**, the classes of the identity and of
the flip. -/
theorem natCard_ambientMappingClassGroup_unitInterval :
    Nat.card (AmbientMappingClassGroup I) = 2 :=
  natCard_ambientMappingClassGroup_eq_two
    (fun _ ↦ mem_ambientIsotopicToIdSubgroup_unitInterval_iff.2) (g := symmHomeomorph)
    fun _ _ h ↦ symm_lt_symm.2 h

end UnitInterval

end TauCeti
