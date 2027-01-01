/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Henselian.IsHenselian
public import TauCeti.RingTheory.Huber.RingOfDefinition
import TauCeti.RingTheory.Henselian.Ideal
import TauCeti.RingTheory.Henselian.Newton
import TauCeti.RingTheory.Huber.Henselian.Independence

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
`A`, and `A₀` is `J`-adically complete, hence henselian along `J` and so along its radical. One
henselian ring of definition already makes `A` henselian
(`TauCeti.Huber.PairOfDefinition.henselianRing_iff_isHenselian`).

## Main results

* `TauCeti.Huber.PairOfDefinition.henselianRing`: a ring of definition of a complete Hausdorff
  Huber ring is henselian along every ideal of topologically nilpotent elements.
* `TauCeti.Huber.PairOfDefinition.exists_isRoot_add_mul_of_eval_eq_mul`: Newton's lemma for a
  polynomial over a ring of definition of a complete Hausdorff Huber ring.
* `TauCeti.Huber.isHenselian_of_completeSpace`: a complete Hausdorff Huber ring is henselian.

## References

* T. Wedhorn, *Adic Spaces*, Corollary 6.4 and Proposition 6.14.
* B. Bhatt, *Lecture notes for a class on perfectoid spaces*, Lemma 7.2.3(5) and its proof.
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

omit [IsTopologicalRing A] [IsHuberRing A] in
/-- **Newton's lemma over a ring of definition.** Let `f` be a polynomial over a complete Hausdorff
Huber ring with coefficients in a ring of definition `A₀`, let `y ∈ A₀`, and suppose
`f(y) = f'(y) ^ 2 * c` with `c ∈ A₀` topologically nilpotent. Then `f` has a root
`y + f'(y) * c * s` with `s ∈ A₀`. -/
theorem PairOfDefinition.exists_isRoot_add_mul_of_eval_eq_mul (P : PairOfDefinition A) {f : A[X]}
    (hf : ∀ i, f.coeff i ∈ P.ringOfDefinition) {y c : A} (hy : y ∈ P.ringOfDefinition)
    (hc : c ∈ P.ringOfDefinition) (hcn : IsTopologicallyNilpotent c)
    (h : f.eval y = f.derivative.eval y ^ 2 * c) :
    ∃ s ∈ P.ringOfDefinition, f.IsRoot (y + f.derivative.eval y * c * s) := by
  obtain ⟨g, rfl⟩ : ∃ g : P.ringOfDefinition[X], g.map P.ringOfDefinition.subtype = f :=
    (mem_lifts _).mp ((lifts_iff_coeff_lifts _).mpr fun i ↦ by simpa using hf i)
  have : HenselianRing P.ringOfDefinition (Ideal.span {⟨c, hc⟩}) := P.henselianRing fun x hx ↦ by
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    exact (P.isBounded_ringOfDefinition.isPowerBounded_of_mem
      a.property).isTopologicallyNilpotent_mul hcn
  have key (z : P.ringOfDefinition) (p : P.ringOfDefinition[X]) :
      (p.map P.ringOfDefinition.subtype).eval (z : A) = (p.eval z : P.ringOfDefinition) :=
    eval_map_apply P.ringOfDefinition.subtype z
  obtain ⟨s, -, hs⟩ := HenselianRing.exists_isRoot_add_mul_of_eval_eq_mul (f := g)
    (J := Ideal.span {⟨c, hc⟩}) (a := ⟨y, hy⟩) (c := ⟨c, hc⟩) (Ideal.mem_span_singleton_self _)
    (Subtype.ext (by simpa [derivative_map, ← key] using h))
  refine ⟨s, s.property, ?_⟩
  have := congrArg Subtype.val hs
  rw [← key] at this
  simpa [derivative_map, ← key] using this

/-- **Complete Huber rings are henselian.** The power-bounded elements of a complete Hausdorff
Huber ring are henselian along the topologically nilpotent ones: `(A°, A°°)` is a henselian pair.
No noetherian, Tate or uniformity hypothesis is needed, and `A°` may be unbounded. -/
instance isHenselian_of_completeSpace : IsHenselian A := by
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  exact P.henselianRing_iff_isHenselian.mp
    (P.henselianRing fun _ hx ↦ P.mem_radical_idealOfDefinition_iff.mp (Ideal.le_radical hx))

end TauCeti.Huber
