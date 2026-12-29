/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Henselian.Basic
public import TauCeti.RingTheory.Huber.RingOfDefinition
public import TauCeti.Topology.Algebra.Ring.MaximalIdeals
import TauCeti.RingTheory.Jacobson.Basic

/-!
# The unit group of a henselian Huber ring is open, and proper ideals stay proper

This is the first half of Wedhorn's Proposition 7.51, whose statement is "*then `𝔪` is closed
and there exists `v ∈ Spa A` with `supp v = 𝔪`*". Only the closedness conjunct is proved here;
the existence conjunct needs nonemptiness of the adic spectrum (Wedhorn Proposition 7.49) and is
carried out in `TauCeti/AlgebraicGeometry/AdicSpace/Spa/Support.lean`, which consumes the openness
of the unit group below.

Wedhorn assumes `A` complete; following Kedlaya–Liu, Lemma 2.2.2, it is enough that `A` is
henselian (`TauCeti.Huber.IsHenselian`), which complete Hausdorff Huber rings are
(`TauCeti.Huber.isHenselian_of_completeSpace`). Henselianity puts `A°°` in the Jacobson radical
of `A°`, so `1 + A°°` consists of units
(`IsTopologicallyNilpotent.isUnit_one_add_of_isHenselian`). The topologically nilpotent elements
of a Huber ring form an open set (`TauCeti.Huber.isOpen_setOf_isTopologicallyNilpotent`). Around a
unit `u` the set of `x` with `u⁻¹x - 1` topologically nilpotent is then an open neighbourhood of
`u` made of units, so the unit group is open. This step uses only that `1 + A°°` consists of units,
and is stated in that form. Closedness of maximal ideals is then immediate from
`Ideal.isClosed_of_isMaximal_of_isOpen_isUnit`, which holds over any topological ring, and so is
the fact that the closure of a proper ideal is proper (`Ideal.closure_ne_top_of_isOpen_isUnit`).

## Why this does not assume a linear topology

`TauCeti.Topology.Algebra.Nonarchimedean.MaximalIdeals` proves the *openness* of maximal ideals, and
everything in it carries `[IsLinearTopology A A]` — a basis of neighbourhoods of zero consisting of
ideals. That is not incidental. An open ideal of a Tate ring is the whole ring
(`TauCeti.Huber.IsTateRing.isOpen_iff_eq_top`), so no *proper* ideal of a nonzero Tate ring is open
and the results in that file are adic-only; over `ℚ_p`, `IsTopologicallyNilpotent.mem_of_isMaximal`
would otherwise put `p` in the zero ideal.

Closedness carries no such hypothesis, so it is available for every henselian Huber ring, Tate
ones included. Getting there does take a different argument from the linear-topology one — see the
Provenance section — but the resulting statements are hypothesis-free, which is what makes this the
form of Proposition 7.51 that survives the Tate case.

## Main results

* `IsTopologicallyNilpotent.isUnit_one_add_powerBoundedSubring` : for a henselian
  nonarchimedean ring, `1 + A°°` consists of units of `A°`.
* `IsTopologicallyNilpotent.isUnit_one_add_of_isHenselian` : in a henselian ring `1 + A°°`
  consists of units.
* `TauCeti.Huber.isOpen_setOf_isUnit_of_forall_isUnit_one_add` : the unit group of a Huber ring is
  open as soon as `1 + A°°` consists of units.
* `TauCeti.Huber.isOpen_setOf_isUnit` : the unit group of a henselian Huber ring is open.
* `TauCeti.Huber.isClosed_of_isMaximal` : **Wedhorn Proposition 7.51, closedness half** — every
  maximal ideal of a henselian Huber ring is closed.

## Provenance

Adapted from AINTLIB (see References), section `OpenUnits` of the source file, where the statement
is `isOpen_units_of_isOpen_topologicallyNilpotent`. (That file's other half, the closedness
argument, is carried over in `TauCeti.Topology.Algebra.Ring.MaximalIdeals`.)

The openness argument is **not** taken over verbatim, and the difference is the point of this
file. AINTLIB covers a unit `u` by the additive translate `u + A°°`, which forces it to rewrite
`u + a = u * (1 + u⁻¹a)` and to know that `u⁻¹a` is again topologically nilpotent — that is
`IsTopologicallyNilpotent.mul_left`, which Mathlib states only under `[IsLinearTopology R R]`, so
AINTLIB carries that hypothesis. It is not removable there: in a Tate ring `A°°` is not an ideal,
and `ℚ_p` is a counterexample, with `p` topologically nilpotent but `p⁻² * p = p⁻¹` not. The
hypothesis is load bearing for that route, not an oversight.

The proof here covers `u` by the *multiplicative* neighbourhood `{x : u⁻¹x - 1 ∈ A°°}` instead. That
needs only continuity of `x ↦ u⁻¹x - 1` and the fact that `1 + A°°` consists of units, which
henselianity supplies (`IsTopologicallyNilpotent.isUnit_one_add_of_isHenselian`), never that `A°°`
absorbs multiplication, so it holds with no linear-topology hypothesis at all and therefore applies
to Tate rings. Separately, this repository already has
`TauCeti.Huber.isOpen_setOf_isTopologicallyNilpotent`, so AINTLIB's `A°°`-openness hypothesis is
discharged rather than carried, and the Huber-level statements need no side conditions.

## References

* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Propositions 5.38, 7.51.
* K. Kedlaya, R. Liu, *Relative p-adic Hodge theory: Foundations*, §2.2, Lemma 2.2.2.
* [C. Birkbeck, *AINTLIB*](https://github.com/CBirkbeck/AINTLIB), branch `dev/adic-spaces`,
  commit `37bbdaeb`, `projects/AdicSpaces/Adic spaces/AdicSpectrum.lean`.
-/

public section

open Topology

open TauCeti.Huber in
/-- In a henselian nonarchimedean ring, adding one to a topologically nilpotent element
of the power-bounded subring gives a unit of that subring. -/
theorem IsTopologicallyNilpotent.isUnit_one_add_powerBoundedSubring {A : Type*} [CommRing A]
    [TopologicalSpace A] [NonarchimedeanRing A] [IsHenselian A] {x : powerBoundedSubring A}
    (ht : IsTopologicallyNilpotent (x : A)) : IsUnit (1 + x) :=
  (TauCeti.Ring.isUnit_add_iff_of_mem_jacobson
    (HenselianRing.jac (I := topologicallyNilpotentIdeal A)
      (mem_topologicallyNilpotentIdeal.mpr ht))).mpr isUnit_one

open TauCeti.Huber in
/-- In a henselian nonarchimedean ring, adding one to a topologically nilpotent element
gives a unit of the ring. -/
theorem IsTopologicallyNilpotent.isUnit_one_add_of_isHenselian {A : Type*} [CommRing A]
    [TopologicalSpace A] [NonarchimedeanRing A] [IsHenselian A] {a : A}
    (ha : IsTopologicallyNilpotent a) : IsUnit (1 + a) :=
  (ha.isUnit_one_add_powerBoundedSubring
    (x := ⟨a, mem_powerBoundedSubring.mpr (.of_isTopologicallyNilpotent ha)⟩)).map
    (powerBoundedSubring A).subtype

namespace TauCeti.Huber

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]

/-- **Open unit group.** The unit group of a Huber ring is open as soon as `1 + a` is a unit for
every topologically nilpotent `a`. -/
theorem isOpen_setOf_isUnit_of_forall_isUnit_one_add
    (h : ∀ a : A, IsTopologicallyNilpotent a → IsUnit (1 + a)) :
    IsOpen {a : A | IsUnit a} := by
  rw [isOpen_iff_forall_mem_open]
  rintro u hu
  obtain ⟨u, rfl⟩ := (hu : IsUnit u)
  refine ⟨(fun x : A ↦ (↑u⁻¹ : A) * x - 1) ⁻¹' {a : A | IsTopologicallyNilpotent a},
    fun x hx ↦ ?_, ?_, ?_⟩
  · have h1 : IsUnit ((↑u⁻¹ : A) * x) := by simpa using h _ hx
    simpa [← mul_assoc, u.mul_inv] using u.isUnit.mul h1
  · exact isOpen_setOf_isTopologicallyNilpotent.preimage
      ((continuous_const.mul continuous_id).sub continuous_const)
  · simp only [Set.mem_preimage, Set.mem_ofPred_eq, u.inv_mul, sub_self]
    exact IsTopologicallyNilpotent.zero

variable [IsHenselian A]

/-- **The unit group of a henselian Huber ring is open**, for instance of a complete Hausdorff
one. -/
theorem isOpen_setOf_isUnit : IsOpen {a : A | IsUnit a} :=
  isOpen_setOf_isUnit_of_forall_isUnit_one_add fun _ ↦
    IsTopologicallyNilpotent.isUnit_one_add_of_isHenselian

/-- **Wedhorn Proposition 7.51, closedness half**: every maximal ideal of a henselian Huber ring,
for instance of a complete Hausdorff one, is closed. Wedhorn states it for a complete affinoid
ring; the affinoid `A⁺` plays no part in the argument, so the plus subring is absent here. -/
theorem isClosed_of_isMaximal (𝔪 : Ideal A) [𝔪.IsMaximal] : IsClosed (𝔪 : Set A) :=
  Ideal.isClosed_of_isMaximal_of_isOpen_isUnit isOpen_setOf_isUnit 𝔪

end TauCeti.Huber

end
