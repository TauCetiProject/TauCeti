/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Quasifibration.Basic
import TauCeti.Topology.Homotopy.HomotopyPullback.OpenCover

/-!
# The Dold–Thom criterion for quasifibrations over open covers

Being a quasifibration is a local property of the base in the following sense. Let `(Uᵢ)` be an open
cover of `B` such that a map `p : E → B` restricts to a quasifibration over every nonempty finite
intersection of the sets `Uᵢ`. Then `p` is a quasifibration
(`ContinuousMap.isQuasifibration_of_iUnion_eq_univ`). The cover may be infinite and need not be
numerable.

For two open sets `U` and `V` this follows from the gluing theorem for homotopy-cartesian squares
(`TauCeti.isHomotopyCartesian_restrictPreimage_union_left`): a square of restrictions of `p` between
two sets over which `p` is a quasifibration is homotopy-cartesian, so over `U ∪ V` the homotopy
fibres at the points of `U` are those over `U`, which are the fibres. An induction gives finite
unions, and arbitrary unions follow because the disks which detect a homotopy-cartesian square have
compact image in the base.

The intersections cannot be left out. Slit the sphere `S²` along the open arc
`{z | 1/3 < z < 2/3}` of the real axis of `ℂ ∪ {∞}`, keeping each point of the arc on one of the two
sides. The slit sphere `E` maps to `S²` by a continuous bijection `p`. Over the disks
`U = {|z| < 2/3}` and `V = {|z| > 1/3}` both `E` and the base are contractible, so `p` restricts to
quasifibrations with one-point fibres. Over the annulus `U ∩ V` it does not, because the slit
annulus is contractible. Nor is `p` a quasifibration: `E` is contractible, so the homotopy fibres of
`p` are weakly equivalent to the loop space of `S²`.

## Main results

* `ContinuousMap.IsQuasifibration.restrictPreimage_union`: two open sets.
* `ContinuousMap.isQuasifibration_restrictPreimage_iUnion`: the criterion over the union of a family
  of open sets.
* `ContinuousMap.isQuasifibration_of_iUnion_eq_univ`: **the Dold–Thom criterion for open covers.**

## References

* A. Dold and R. Thom, *Quasifaserungen und unendliche symmetrische Produkte*, Annals of
  Mathematics **67** (1958), 239–281.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.K, Lemma 4K.3(a).
* J. P. May, *Weak equivalences and quasifibrations*, in: Groups of Self-Equivalences and Related
  Topics, Lecture Notes in Mathematics 1425, Springer, 1990, 91–101, Corollary 2.4.
-/

public section

open Set TauCeti

namespace ContinuousMap

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}

/-- **Quasifibrations over a union of two open sets.** If `p` restricts to quasifibrations over the
open sets `U` and `V` and over `U ∩ V`, it restricts to one over `U ∪ V`. -/
theorem IsQuasifibration.restrictPreimage_union {U V : Set B} (hU : IsOpen U) (hV : IsOpen V)
    (hpU : (p.restrictPreimage U).IsQuasifibration)
    (hpV : (p.restrictPreimage V).IsQuasifibration)
    (hpUV : (p.restrictPreimage (U ∩ V)).IsQuasifibration) :
    (p.restrictPreimage (U ∪ V)).IsQuasifibration := by
  have hcart {W : Set B} (hW : (p.restrictPreimage W).IsQuasifibration) (h : U ∩ V ⊆ W) :=
    (hpUV.isHomotopyCartesian_restrictPreimage_comp_inclusion_iff h).2 fun b ↦
      hW.isWeakHomotopyEquivalence_ofFiber _
  have hUUV := (hpU.isHomotopyCartesian_restrictPreimage_comp_inclusion_iff subset_union_left).1
    (isHomotopyCartesian_restrictPreimage_union_left hU hV (hcart hpU _) (hcart hpV _))
  have hVUV := (hpV.isHomotopyCartesian_restrictPreimage_comp_inclusion_iff subset_union_right).1
    (isHomotopyCartesian_restrictPreimage_union_right hU hV (hcart hpU _) (hcart hpV _))
  refine isQuasifibration_iff.2 ?_
  rintro ⟨b, hb | hb⟩
  exacts [hUUV ⟨b, hb⟩, hVUV ⟨b, hb⟩]

/-- The criterion for the union of a finite family of open sets. -/
private theorem isQuasifibration_restrictPreimage_biUnion {ι : Type*} (s : Finset ι)
    (U : ι → Set B) (hU : ∀ i ∈ s, IsOpen (U i))
    (h : ∀ t ⊆ s, t.Nonempty → (p.restrictPreimage (⋂ i ∈ t, U i)).IsQuasifibration) :
    (p.restrictPreimage (⋃ i ∈ s, U i)).IsQuasifibration := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty => exact isQuasifibration_iff.2 fun ⟨b, hb⟩ ↦ by simp at hb
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    refine .restrictPreimage_union (hU a (s.mem_insert_self a))
      (isOpen_biUnion fun i hi ↦ hU i (Finset.mem_insert_of_mem hi)) ?_ ?_ ?_
    · have := h {a} (by simp) (by simp)
      rwa [Finset.set_biInter_singleton] at this
    · exact ih U (fun i hi ↦ hU i (Finset.mem_insert_of_mem hi))
        fun t ht ↦ h t (ht.trans (s.subset_insert a))
    · rw [inter_iUnion₂]
      refine ih _ (fun i hi ↦ (hU a (s.mem_insert_self a)).inter
        (hU i (Finset.mem_insert_of_mem hi))) fun t ht ht₀ ↦ ?_
      have := h (insert a t) (Finset.insert_subset_insert a ht) (t.insert_nonempty a)
      have hinter : ⋂ i ∈ insert a t, U i = ⋂ i ∈ t, U a ∩ U i := by
        obtain ⟨j, hj⟩ := ht₀
        ext x
        simp only [Finset.mem_insert, mem_iInter, mem_inter_iff]
        grind
      rwa [hinter] at this

/-- **The Dold–Thom criterion over a union of open sets.** Let `U i` be open sets such that `p`
restricts to a quasifibration over every nonempty finite intersection of them. Then `p` restricts to
a quasifibration over their union. -/
theorem isQuasifibration_restrictPreimage_iUnion {ι : Type*} {U : ι → Set B}
    (hU : ∀ i, IsOpen (U i))
    (h : ∀ s : Finset ι, s.Nonempty → (p.restrictPreimage (⋂ i ∈ s, U i)).IsQuasifibration) :
    (p.restrictPreimage (⋃ i, U i)).IsQuasifibration := by
  classical
  refine isQuasifibration_iff.2 fun ⟨b, hb⟩ ↦ ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 hb
  have hpi : (p.restrictPreimage (U i)).IsQuasifibration := by
    have := h {i} (by simp)
    rwa [Finset.set_biInter_singleton] at this
  refine (hpi.isHomotopyCartesian_restrictPreimage_comp_inclusion_iff (subset_iUnion U i)).1
    (isHomotopyCartesian_restrictPreimage_of_forall_isCompact _ fun K hK hKc ↦ ?_) ⟨b, hi⟩
  obtain ⟨s, hs⟩ := hKc.elim_finite_subcover U hU hK
  have hiS : U i ⊆ ⋃ j ∈ insert i s, U j := subset_biUnion_of_mem (s.mem_insert_self i)
  refine ⟨_, hiS, iUnion₂_subset fun j _ ↦ subset_iUnion U j,
    hs.trans (biUnion_subset_biUnion_left (s.subset_insert i)), ?_⟩
  exact (hpi.isHomotopyCartesian_restrictPreimage_comp_inclusion_iff hiS).2 fun _ ↦
    (isQuasifibration_restrictPreimage_biUnion _ U (fun j _ ↦ hU j)
      fun t _ ↦ h t).isWeakHomotopyEquivalence_ofFiber _

/-- **The Dold–Thom criterion for open covers.** Let the sets `U i` form an open cover of `B` such
that `p` restricts to a quasifibration over every nonempty finite intersection of them. Then `p` is
a quasifibration. -/
theorem isQuasifibration_of_iUnion_eq_univ {ι : Type*} {U : ι → Set B}
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ)
    (h : ∀ s : Finset ι, s.Nonempty → (p.restrictPreimage (⋂ i ∈ s, U i)).IsQuasifibration) :
    p.IsQuasifibration := by
  have hp := isQuasifibration_restrictPreimage_iUnion hU h
  rw [hcov] at hp
  exact isQuasifibration_restrictPreimage_univ_iff.1 hp

end ContinuousMap
