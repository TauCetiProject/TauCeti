/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Henselian.IsHenselian
public import TauCeti.RingTheory.Huber.RingOfDefinition
import TauCeti.RingTheory.Henselian.Ideal
import TauCeti.RingTheory.Henselian.Lifting

/-!
# Complete Huber rings are henselian

Let `A` be a complete Hausdorff Huber ring. Then `(A°, A°°)` is a henselian pair, that is, `A` is
henselian in the sense of `TauCeti.Huber.IsHenselian`. No noetherian, Tate or uniformity
hypothesis is needed, and `A°` may be unbounded. By the independence of the henselian datum
(`TauCeti.Huber.henselianRing_of_isOpen_subring`) every open subring `B ⊆ A°` is then henselian
along every ideal of `B` whose elements are topologically nilpotent in `A`; this covers `(A⁺, I)`
for a ring of integral elements `A⁺` and any ideal `I ⊆ A°°`, and `(B, ϖB)` for any topologically
nilpotent `ϖ ∈ B`, for instance a pseudouniformizer of a Tate ring.

The argument uses rings of definition rather than completeness of `A°`. For a pair of definition
`(A₀, J)` the radical of `J` consists of the elements of `A₀` that are topologically nilpotent in
`A`, and `A₀` is `J`-adically complete, hence henselian along `J` and so along its radical.
Finitely many coefficients and the witnesses to the simple-root conditions lie in a single ring
of definition inside `A°`, where the root can be lifted. The same finite containment argument puts
the topologically nilpotent elements in the Jacobson radical of `A°`.

## Main results

* `TauCeti.Huber.PairOfDefinition.henselianRing`: a ring of definition of a complete Hausdorff
  Huber ring is henselian along every ideal of topologically nilpotent elements.
* `TauCeti.Huber.isHenselian_of_completeSpace`: a complete Hausdorff Huber ring is henselian.

## References

* T. Wedhorn, *Adic Spaces*, Corollary 6.4 and Proposition 6.14.
* B. Bhatt, *Lecture notes for a class on perfectoid spaces*, Lemma 7.2.3(5) and its proof.
* Stacks Project, Tag 0FWT, stability of henselian pairs under filtered colimits.
-/

public section

open Polynomial

namespace TauCeti.Huber

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsHuberRing A] [CompleteSpace A] [T0Space A]

omit [IsTopologicalRing A] [IsHuberRing A] in
/-- A ring of definition of a complete Hausdorff Huber ring is henselian along every ideal whose
elements are topologically nilpotent in `A`. -/
theorem PairOfDefinition.henselianRing (P : PairOfDefinition A) {I : Ideal P.ringOfDefinition}
    (hI : ∀ x ∈ I, IsTopologicallyNilpotent (x : A)) :
    HenselianRing P.ringOfDefinition I :=
  Ideal.henselianRing_of_le (I := P.idealOfDefinition.radical)
    fun x hx ↦ P.mem_radical_idealOfDefinition_iff.mpr (hI x hx)

/-- **Complete Huber rings are henselian.** The power-bounded elements of a complete Hausdorff
Huber ring are henselian along the topologically nilpotent ones: `(A°, A°°)` is a henselian pair.
No noetherian, Tate or uniformity hypothesis is needed, and `A°` may be unbounded. -/
instance isHenselian_of_completeSpace : IsHenselian A := by
  classical
  have hopen := isOpen_powerBoundedSubring A
  -- Put finitely many elements of `A°` in one ring of definition.
  have hfin (s : Finset (powerBoundedSubring A)) := exists_pairOfDefinition_finset_subset hopen s
    (fun x _ ↦ mem_powerBoundedSubring.mp x.property)
  refine ⟨⟨fun x hx ↦ Ring.mem_jacobson_iff.mpr fun y ↦ ?_, fun f hf a hfa hu ↦ ?_⟩⟩
  · -- `x` lies in the Jacobson radical of a ring of definition containing `x` and `y`.
    obtain ⟨P, hPB, hs⟩ := hfin {x, y}
    let x₀ : P.ringOfDefinition := ⟨x, hs x (by simp)⟩
    let y₀ : P.ringOfDefinition := ⟨y, hs y (by simp)⟩
    have hx₀ : x₀ ∈ Ring.jacobson P.ringOfDefinition :=
      HenselianRing.jac (I := P.idealOfDefinition.radical)
        (P.mem_radical_idealOfDefinition_iff (a := x₀) |>.mpr
          (mem_topologicallyNilpotentIdeal.mp hx))
    exact (Ring.mem_jacobson_iff.mp hx₀ y₀).map (Subring.inclusion hPB)
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hbc : f.derivative.eval a * b - 1 ∈ topologicallyNilpotentIdeal A := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa using sub_eq_zero.mpr hb
  -- Put the approximate root, the inverse derivative and the coefficients in one ring.
  let s : Finset (powerBoundedSubring A) := {a, b} ∪ f.coeffs
  obtain ⟨P, hPB, hs⟩ := hfin s
  let ι := Subring.inclusion hPB
  have hrange (x : powerBoundedSubring A) (hx : x ∈ s) : x ∈ Set.range ι :=
    ⟨⟨x, hs x hx⟩, Subtype.ext rfl⟩
  have hlift : f ∈ Polynomial.lifts ι := by
    rw [lifts_iff_coeffs_subset_range]
    exact fun x hx ↦ hrange x (Finset.mem_union_right _ hx)
  have := P.henselianRing (I := (topologicallyNilpotentIdeal A).comap ι) fun _ hx ↦
    mem_topologicallyNilpotentIdeal.mp hx
  exact HenselianRing.exists_isRoot_of_lifts hf hlift hfa hbc
    (hrange a (by simp [s])) (hrange b (by simp [s]))

end TauCeti.Huber
