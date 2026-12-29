/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import TauCeti.RepresentationTheory.Species.SimplyLaced.Basic
import TauCeti.RepresentationTheory.Quiver.PositiveWeight
import TauCeti.RepresentationTheory.Quiver.Reflection.EulerForm
import TauCeti.RepresentationTheory.Quiver.Reflection.Sign

/-!
# Finiteness of simply laced branch systems

For an acyclic simply laced quiver, finiteness of the branch system is equivalent
to positive definiteness of the Tits form. Acyclicity matters for the converse.
A directed triangle has no sinks, so only the three simple vectors are branches,
while the constant vector of ones has Tits form zero.

A reflection at a sink pulls the branches of the new orientation back injectively,
with the exceptional simple set aside. A complete sink ordering returns to the
initial labeling. In finite type all these injections are therefore bijections.
Only one coordinate of the branch sum changes at a step and each vertex occurs once.
Thus each step fixes the sum and its pairing with every simple is two.

## References

* P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
  representation type*, LNM 832 (1980), §3, Theorem 1, p. 237 (acyclic simply laced case).
-/

public section

namespace TauCeti.DimensionSequence.LabeledGraph.IsSimplyLacedLabeling

universe u v

variable {V : Type u} [q : _root_.Quiver.{v} V] [hq : ∀ a b : V, Fintype (a ⟶ b)]
  [DecidableEq V] {G : LabeledGraph V}

/-- Reflecting once at each vertex restores a simply laced labeling, since both
allowed labels are constant under rotation. -/
theorem reflectList_eq_self (h : G.IsSimplyLacedLabeling q) {l : List V} (hnd : l.Nodup)
    (hall : ∀ i, i ∈ l) : G.reflectList l = G := by
  have lab (w : List V) :
      @IsSimplyLacedLabeling V (G.reflectList w) (Quiver.reflectList q w)
        (Quiver.fintypeHomReflectList w q hq) := by
    induction w generalizing G q with
    | nil => exact h
    | cons i _ ih =>
      exact ih (q := Quiver.reflectAt q i) (hq := @Quiver.instFintypeReflectHom V q hq i)
        (h.reflectAt i)
  ext a b : 3
  have hc := @Fintype.card_congr _ _ (Quiver.fintypeHomReflectList l q hq a b) (hq a b)
    (Equiv.cast (Quiver.hom_reflectList_of_forall_mem q hnd hall a b))
  have h₁ := @IsSimplyLacedLabeling.label V _ _ (Quiver.fintypeHomReflectList l q hq)
    (lab l) a b
  have h₂ := h.label a b
  grind

variable [Fintype V]

/-- At the source obtained by reflecting a sink, a branch other than the vertex simple has
nonnegative reflected coordinates. -/
theorem reflection_nonneg_of_mem_branchSystem_reflectAt
    (h : G.IsSimplyLacedLabeling q) {i : V} (hi : Quiver.IsSink i) {x : V → ℤ}
    (hx : x ∈ (G.reflectAt i).branchSystem) (hne : x ≠ Pi.single i 1) :
    0 ≤ G.reflection i x := by
  obtain ⟨hnn, l, hl, j, hj⟩ := (G.reflectAt i).mem_branchSystem_iff.mp hx
  have h' := h.reflectAt i
  have hr : 0 ≤ @vertexPreReflection V (Quiver.reflectAt q i) _
      (@Quiver.instFintypeReflectHom V q hq i) _ i x := by
    let q' := Quiver.reflectAt q i
    let hq' := @Quiver.instFintypeReflectHom V q hq i
    have hadm := (isSinkAdmissible_iff (q := q') (hq := hq') h' l).mp hl
    rw [reflectionList_eq_vertexPreReflectionList (q := q') (hq := hq') h' hadm] at hj
    have hbound := le_sum_outgoing_of_vertexPreReflectionList_eq_single
      (q := q') (hq := hq') hi.isSource_reflectAt hadm hj hnn hne
    intro k
    rcases eq_or_ne k i with rfl | hk
    · have hzero (a : V) : Fintype.card (a ⟶ k) = 0 :=
        Fintype.card_eq_zero_iff.mpr (hi.isSource_reflectAt.isEmpty_hom a)
      rw [vertexPreReflection_apply_self]
      simpa only [Pi.zero_apply, hzero, Nat.cast_zero, add_zero, ← sub_eq_neg_add, sub_nonneg]
        using hbound
    · rw [vertexPreReflection_apply_of_ne V i _ hk]
      exact hnn k
  rw [h.reflection_eq_vertexPreReflection hi]
  intro j
  rw [← vertexPreReflection_reflect_apply (V := V) i i x j]
  exact hr j

/-- Pulling a branch back across a sink reflection gives a branch, apart from the
simple at the new source, which pulls back to its negative. -/
theorem mapsTo_reflection_branchSystem_sdiff (h : G.IsSimplyLacedLabeling q)
    {i : V} (hi : Quiver.IsSink i) :
    Set.MapsTo (G.reflection i) ((G.reflectAt i).branchSystem \ {Pi.single i 1})
      (G.branchSystem \ {Pi.single i 1}) := by
  rintro x ⟨hx, hne⟩
  have hn := h.reflection_nonneg_of_mem_branchSystem_reflectAt hi hx hne
  obtain ⟨hx₀, l, hl, j, hj⟩ := (G.reflectAt i).mem_branchSystem_iff.mp hx
  have hinv : G.reflection i (G.reflection i x) = x := by
    simpa only [reflection_symm] using (G.reflection i).symm_apply_apply x
  refine ⟨G.mem_branchSystem_iff.mpr ⟨hn, i :: l, Quiver.isSinkAdmissible_cons.mpr
    ⟨(h.isSink_iff i).mpr hi, by rwa [← toQuiver_reflectAt]⟩, j, ?_⟩, ?_⟩
  · rw [reflectionList_cons, LinearEquiv.trans_apply, hinv, hj]
  · intro he
    rw [Set.mem_singleton_iff] at he
    rw [he, h.reflection_eq_vertexPreReflection hi,
      vertexPreReflection_single_self V hi.isEmpty_hom_self] at hinv
    rw [← hinv] at hx₀
    simpa using hx₀ i

private theorem encard_branchSystem_reflectAt_le (h : G.IsSimplyLacedLabeling q)
    {i : V} (hi : Quiver.IsSink i) :
    (G.reflectAt i).branchSystem.encard ≤ G.branchSystem.encard := by
  rw [← Set.encard_sdiff_singleton_add_one ((G.reflectAt i).single_mem_branchSystem i),
    ← Set.encard_sdiff_singleton_add_one (G.single_mem_branchSystem i)]
  exact add_le_add_left (Set.encard_le_encard_of_injOn
    (h.mapsTo_reflection_branchSystem_sdiff hi) (G.reflection i).injective.injOn) _

/-- The number of branches cannot increase along an admissible list of sinks. -/
theorem encard_branchSystem_reflectList_le (h : G.IsSimplyLacedLabeling q)
    {l : List V} (hl : Quiver.IsSinkAdmissible q l) :
    (G.reflectList l).branchSystem.encard ≤ G.branchSystem.encard := by
  induction l generalizing G q with
  | nil => exact le_rfl
  | cons i l ih =>
    obtain ⟨hi, ht⟩ := Quiver.isSinkAdmissible_cons.mp hl
    exact (ih (q := Quiver.reflectAt q i) (hq := @Quiver.instFintypeReflectHom V q hq i)
      (h.reflectAt i) ht).trans (h.encard_branchSystem_reflectAt_le hi)

private theorem sum_branchSystem_reflectAt (h : G.IsSimplyLacedLabeling q)
    {i : V} (hi : Quiver.IsSink i) (hf : G.branchSystem.Finite)
    (hc : (G.reflectAt i).branchSystem.encard = G.branchSystem.encard) :
    (∑ᶠ x ∈ G.branchSystem, x) =
      G.reflection i (∑ᶠ x ∈ (G.reflectAt i).branchSystem, x) + 2 • Pi.single i 1 := by
  have hf' := hf.finite_of_encard_le hc.le
  have himg : G.reflection i '' ((G.reflectAt i).branchSystem \ {Pi.single i 1}) =
      G.branchSystem \ {Pi.single i 1} := by
    apply hf.sdiff.eq_of_subset_of_encard_le'
      (h.mapsTo_reflection_branchSystem_sdiff hi).image_subset
    rw [(G.reflection i).injective.encard_image,
      Set.encard_sdiff_singleton_of_mem (G.single_mem_branchSystem i),
      Set.encard_sdiff_singleton_of_mem ((G.reflectAt i).single_mem_branchSystem i), hc]
  have hneg : G.reflection i (Pi.single i (1 : ℤ)) = -Pi.single i 1 := by
    rw [h.reflection_eq_vertexPreReflection hi,
      vertexPreReflection_single_self V hi.isEmpty_hom_self]
  rw [← finsum_mem_add_sdiff (Set.singleton_subset_iff.mpr (G.single_mem_branchSystem i)) hf,
    ← finsum_mem_add_sdiff
      (Set.singleton_subset_iff.mpr ((G.reflectAt i).single_mem_branchSystem i)) hf',
    finsum_mem_singleton, ← himg, finsum_mem_image (G.reflection i).injective.injOn,
    map_add, hneg, two_smul]
  rw [finsum_mem_eq_finite_toFinset_sum _ hf'.sdiff,
    finsum_mem_eq_finite_toFinset_sum _ hf'.sdiff, map_sum]
  abel

-- A repetition-free word updates each coordinate at most once. When the sum returns
-- to its initial value, every individual update must therefore have fixed it.
private theorem sum_branchSystem_reflectList (h : G.IsSimplyLacedLabeling q)
    {l : List V} (hl : Quiver.IsSinkAdmissible q l) (hnd : l.Nodup)
    (hf : G.branchSystem.Finite)
    (hc : (G.reflectList l).branchSystem.encard = G.branchSystem.encard) :
    let d := ∑ᶠ x ∈ G.branchSystem, x
    let d' := ∑ᶠ x ∈ (G.reflectList l).branchSystem, x
    (∀ j ∉ l, d' j = d j) ∧ (d' = d → ∀ j ∈ l, titsPolarForm V (Pi.single j 1) d = 2) := by
  induction l generalizing G q with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi, ht⟩ := Quiver.isSinkAdmissible_cons.mp hl
    obtain ⟨hnot, hnd⟩ := List.nodup_cons.mp hnd
    have hc' := le_antisymm (h.encard_branchSystem_reflectAt_le hi)
      (hc.ge.trans (encard_branchSystem_reflectList_le (q := Quiver.reflectAt q i)
        (hq := @Quiver.instFintypeReflectHom V q hq i) (h.reflectAt i) ht))
    obtain ⟨hout, heq⟩ := ih (q := Quiver.reflectAt q i)
      (hq := @Quiver.instFintypeReflectHom V q hq i) (h.reflectAt i) ht hnd
      (hf.finite_of_encard_le hc'.le) (hc.trans hc'.symm)
    have hstep := h.sum_branchSystem_reflectAt hi hf hc'
    have haway (j : V) (hj : j ≠ i) :
        (∑ᶠ x ∈ (G.reflectAt i).branchSystem, x) j = (∑ᶠ x ∈ G.branchSystem, x) j := by
      rw [hstep]
      simp [reflection_apply_of_ne _ hj, Pi.single_eq_of_ne hj]
    refine ⟨fun j hj => ?_, fun hret j hj => ?_⟩
    · rw [List.mem_cons, not_or] at hj
      obtain ⟨hne, hn⟩ := hj
      exact (hout j hn).trans (haway j hne)
    · have hfix : (∑ᶠ x ∈ (G.reflectAt i).branchSystem, x) = ∑ᶠ x ∈ G.branchSystem, x := by
        funext k
        by_cases hk : k = i
        · subst k
          exact (hout i hnot).symm.trans (congrFun hret i)
        exact haway k hk
      rcases List.mem_cons.mp hj with rfl | hj
      · rw [hfix, h.reflection_eq_vertexPreReflection hi, vertexPreReflection_apply] at hstep
        have hcoord := congrFun hstep j
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same,
          smul_eq_mul, mul_one, two_smul] at hcoord
        omega
      · have htj := heq (hret.trans hfix.symm) j hj
        rw [hfix] at htj
        exact (titsPolarForm_reflect (V := V) i (Pi.single j 1) _).symm.trans htj

/-- In a finite branch system of an acyclic simply laced quiver, the sum of all branches
pairs to two with every simple vector under the polarized Tits form. -/
theorem titsPolarForm_single_sum_branchSystem (h : G.IsSimplyLacedLabeling q)
    (ha : Quiver.IsAcyclic V) (hf : G.branchSystem.Finite) (i : V) :
    titsPolarForm V (Pi.single i 1) (∑ᶠ x ∈ G.branchSystem, x) = 2 := by
  obtain ⟨l, hnd, hall, hl⟩ := ha.exists_isSinkAdmissible
  have hr := h.reflectList_eq_self hnd hall
  exact (h.sum_branchSystem_reflectList hl hnd hf (by rw [hr])).2 (by rw [hr]) i (hall i)

/-- **Simply laced branch criterion.** For an acyclic quiver with a simply laced labeling,
the branch system is finite exactly when the Tits form is positive definite. -/
theorem finite_branchSystem_iff_titsForm_posDef (h : G.IsSimplyLacedLabeling q)
    (ha : Quiver.IsAcyclic V) : G.branchSystem.Finite ↔ (titsForm V).PosDef := by
  refine ⟨fun hf => ?_, h.finite_branchSystem⟩
  apply titsForm_posDef_of_forall_titsPolarForm_single_pos V (d := ∑ᶠ x ∈ G.branchSystem, x)
  · rw [finsum_mem_eq_finite_toFinset_sum _ hf]
    exact Finset.sum_nonneg fun x hx => (G.mem_branchSystem_iff.mp (hf.mem_toFinset.mp hx)).1
  · intro i
    rw [h.titsPolarForm_single_sum_branchSystem ha hf]
    decide

end TauCeti.DimensionSequence.LabeledGraph.IsSimplyLacedLabeling
