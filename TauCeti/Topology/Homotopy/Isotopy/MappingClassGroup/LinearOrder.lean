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

On `ℝ` and on the unit interval the converse holds: a strictly increasing homeomorphism `f` is
joined to the identity by the straight-line isotopy `(1 - t) x + t f(x)`, whose slices are
increasing homeomorphisms. So the homeomorphisms ambient isotopic to the identity are exactly the
increasing ones, and `ℝ` and the unit interval have two ambient mapping classes each.

## Main results

* `TauCeti.AmbientIsotopy.strictMono_final`: the final map of an ambient isotopy of a linearly
  ordered space is strictly increasing.
* `TauCeti.notMem_ambientIsotopicToIdSubgroup_of_strictAnti`: a strictly decreasing
  homeomorphism of a nontrivial linearly ordered space is not ambient isotopic to the identity.
* `TauCeti.mem_ambientIsotopicToIdSubgroup_real_iff`: a homeomorphism of `ℝ` is ambient isotopic
  to the identity exactly when it is strictly increasing.
* `TauCeti.natCard_ambientMappingClassGroup_real`: `ℝ` has two ambient mapping classes.
* `TauCeti.symmHomeomorph_notMem_ambientIsotopicToIdSubgroup`: the flip of the unit interval is
  not ambient isotopic to the identity.
* `TauCeti.natCard_ambientMappingClassGroup_unitInterval`: the unit interval has two ambient
  mapping classes.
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

section UnitInterval

/-- **The flip of the unit interval is not ambient isotopic to the identity**: an ambient isotopy
preserves the order. Since the unit interval is simply connected, this shows that the outer
action of the ambient mapping classes on the fundamental group need not be injective. -/
theorem symmHomeomorph_notMem_ambientIsotopicToIdSubgroup :
    symmHomeomorph ∉ ambientIsotopicToIdSubgroup I :=
  notMem_ambientIsotopicToIdSubgroup_of_strictAnti fun _ _ h ↦ symm_lt_symm.2 h

/-- The straight-line homotopy `(1 - t) x + t f(x)` on the unit interval. -/
private def lineMapUnitInterval (f : I → I) (t x : I) : I :=
  ⟨(1 - (t : ℝ)) * x + t * f x, by
    have := nonneg t; have := le_one t; have := nonneg x; have := le_one x
    have := nonneg (f x); have := le_one (f x)
    constructor <;> nlinarith⟩

private theorem continuous_lineMapUnitInterval {f : I → I} (hf : Continuous f) :
    Continuous fun p : I × I ↦ lineMapUnitInterval f p.1 p.2 :=
  Continuous.subtype_mk (by fun_prop) _

private theorem strictMono_lineMapUnitInterval {f : I → I} (hf : StrictMono f) (t : I) :
    StrictMono (lineMapUnitInterval f t) := by
  intro x y hxy
  change (1 - (t : ℝ)) * x + t * f x < (1 - (t : ℝ)) * y + t * f y
  have hxy' : (x : ℝ) < y := hxy
  have hfxy : (f x : ℝ) < f y := hf hxy
  rcases (le_one t).lt_or_eq with ht | ht
  · have := mul_lt_mul_of_pos_left hxy' (by linarith : (0 : ℝ) < 1 - t)
    have := mul_le_mul_of_nonneg_left hfxy.le (nonneg t)
    linarith
  · rw [ht, sub_self, zero_mul, zero_mul, one_mul, one_mul, zero_add, zero_add]
    exact hfxy

/-- **The ambient isotopy class of a homeomorphism of the unit interval.** A homeomorphism of
the unit interval is ambient isotopic to the identity exactly when it is strictly increasing. -/
theorem mem_ambientIsotopicToIdSubgroup_unitInterval_iff {f : I ≃ₜ I} :
    f ∈ ambientIsotopicToIdSubgroup I ↔ StrictMono f := by
  refine ⟨?_, fun hf ↦ ?_⟩
  · intro hmem
    obtain ⟨Φ, rfl⟩ := mem_ambientIsotopicToIdSubgroup.1 hmem
    intro a b h
    simpa only [AmbientIsotopy.finalHomeomorph_apply] using Φ.strictMono_final h
  have h0 : f 0 = 0 := le_antisymm
    (by simpa only [f.apply_symm_apply] using hf.monotone (nonneg' : (0 : I) ≤ f.symm 0))
    nonneg'
  have h1 : f 1 = 1 := le_antisymm le_one'
    (by simpa only [f.apply_symm_apply] using hf.monotone (le_one' : f.symm 1 ≤ 1))
  have hsurj (t : I) : Function.Surjective (lineMapUnitInterval f t) := by
    intro y
    have hg0 : lineMapUnitInterval f t 0 = 0 := Subtype.ext (by simp [lineMapUnitInterval, h0])
    have hg1 : lineMapUnitInterval f t 1 = 1 := Subtype.ext (by simp [lineMapUnitInterval, h1])
    refine intermediate_value_univ 0 1 ((continuous_lineMapUnitInterval f.continuous).comp
      (Continuous.prodMk_right t)) ?_
    rw [Set.mem_Icc]
    simp only [Function.comp_apply, hg0, hg1]
    exact ⟨nonneg', le_one'⟩
  let F : Isotopy ((Homeomorph.refl I : I ≃ₜ I) : C(I, I)) (f : C(I, I)) :=
    { toFun := fun p ↦ lineMapUnitInterval f p.1 p.2
      continuous_toFun := continuous_lineMapUnitInterval f.continuous
      map_zero_left := fun x ↦ Subtype.ext (by simp [lineMapUnitInterval])
      map_one_left := fun x ↦ Subtype.ext (by simp [lineMapUnitInterval])
      prop' := fun t ↦ (strictMono_lineMapUnitInterval hf t).isEmbedding_of_ordConnected
        (by rw [(hsurj t).range_eq]; exact ordConnected_univ) }
  have htotal := F.isHomeomorph_totalMap_of_compactSpace (Homeomorph.refl I) hsurj
  refine mem_ambientIsotopicToIdSubgroup.2
    ⟨AmbientIsotopy.ofIsotopy (Homeomorph.refl I) F htotal, Homeomorph.ext fun x ↦ ?_⟩
  simpa using AmbientIsotopy.final_ofIsotopy_apply (Homeomorph.refl I) F htotal x

/-- **The unit interval has two ambient mapping classes**, the classes of the identity and of
the flip. -/
theorem natCard_ambientMappingClassGroup_unitInterval :
    Nat.card (AmbientMappingClassGroup I) = 2 := by
  have hne : (QuotientGroup.mk symmHomeomorph : AmbientMappingClassGroup I) ≠ 1 := by
    rw [ne_eq, QuotientGroup.eq_one_iff]
    exact symmHomeomorph_notMem_ambientIsotopicToIdSubgroup
  refine (Nat.card_eq_two_iff' 1).2 ⟨QuotientGroup.mk symmHomeomorph, hne, ?_⟩
  rintro c hc
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective c
  rw [ne_eq, QuotientGroup.eq_one_iff, mem_ambientIsotopicToIdSubgroup_unitInterval_iff] at hc
  rcases (f.continuous.strictMono_of_inj f.injective).resolve_left hc with hf
  rw [QuotientGroup.eq, mem_ambientIsotopicToIdSubgroup_unitInterval_iff]
  intro x y hxy
  change f.symm (σ x) < f.symm (σ y)
  exact (hf.lt_iff_gt (a := f.symm (σ y)) (b := f.symm (σ x))).1 (by
    simpa only [Homeomorph.apply_symm_apply] using symm_lt_symm.2 hxy)

end UnitInterval

end TauCeti
