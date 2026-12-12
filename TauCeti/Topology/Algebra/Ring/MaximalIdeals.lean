/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Nonunits
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Algebra.Ring.Ideal

/-!
# Ideals of a topological ring with open unit group

Openness of the unit group makes the closure of a proper ideal proper again: the units are open, so
their complement is a closed set containing the ideal, hence containing its closure. For a maximal
ideal `𝔪` that closure is an ideal squeezed between `𝔪` and the unit ideal, so it is `𝔪` itself and
`𝔪` is closed. So is the Jacobson radical of a ring, as the intersection of its maximal left
ideals; for instance in a normed ring with summable geometric series, such as a Banach algebra.

Openness of the unit group is the only topological input, and it stays a hypothesis so that any
route to it can consume this lemma. `TauCeti.RingTheory.Huber.UnitGroup` supplies one for henselian
Huber rings and reads Wedhorn's Proposition 7.51 off it, but nothing here mentions completeness, a
nonarchimedean topology, or commutativity, and closedness of maximal ideals needs only a topological
semiring: `Ideal A` is the lattice of left ideals of a semiring `A`, and a proper left ideal already
avoids the units.

The same openness controls extension of ideals along a ring homomorphism `f : A → B` with dense
range. The extension `I B` lies in the closure of `f '' I`, since `b f(a)` is a limit of the
elements `f(w a)`. If `f` is moreover a local homomorphism, `f '' I` avoids the units of `B` for a
proper ideal `I`, and so does its closure; hence `I B` is proper, and for a maximal ideal `I` the
contraction of `I B` is `I` again. This applies to a dense subalgebra whose units are exactly the
elements invertible in a complete normed ambient algebra, such as overconvergent power series
inside the Tate algebra.

Contrast `TauCeti.Topology.Algebra.Nonarchimedean.MaximalIdeals`, which proves maximal ideals
*open*. That argument needs a linear topology and is vacuous for a Tate ring, where no proper ideal
is open; closedness is the form that survives.

## Main results

* `Ideal.topologicalClosure_ne_top_of_isOpen_isUnit` : the topological closure of a proper ideal
  of a topological semiring is again proper once the unit group is open.
* `Ideal.closure_ne_top_of_isOpen_isUnit` : the same for `Ideal.closure` over a topological ring.
* `Ideal.isClosed_of_isMaximal_of_isOpen_isUnit` : a maximal ideal of a topological semiring is
  closed once the unit group is open.
* `Ring.isClosed_jacobson_of_isOpen_isUnit` : the Jacobson radical of a topological ring is
  closed once the unit group is open.
* `Ideal.map_subset_closure_image_of_denseRange` : along a ring homomorphism with dense range, the
  extension of an ideal lies in the closure of its image.
* `Ideal.map_ne_top_of_denseRange` : along a dense local homomorphism into a topological ring with
  open unit group, the extension of a proper ideal is proper.
* `Ideal.comap_map_of_isMaximal_of_denseRange` : in that situation, the extension of a maximal
  ideal contracts back to it.

## Provenance

Adapted from AINTLIB (see References), section `MaximalIdealClosed` of the source file, where the
statement is `isClosed_of_isMaximal_of_isOpen_units`. The argument is that file's; the
commutativity hypothesis is dropped and the statement is generalised to semirings, taking the
closure as `Submodule.topologicalClosure` since `Ideal.closure` needs a ring. The properness step,
which uses nothing about maximality, is separated out as
`Ideal.topologicalClosure_ne_top_of_isOpen_isUnit`, with the ring-level `Ideal.closure` form
`Ideal.closure_ne_top_of_isOpen_isUnit` derived from it. The results on dense-range homomorphisms
and on the Jacobson radical do not come from that source.

## References

* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Proposition 7.51.
* [C. Birkbeck, *AINTLIB*](https://github.com/CBirkbeck/AINTLIB), branch `dev/adic-spaces`,
  commit `37bbdaeb`, `projects/AdicSpaces/Adic spaces/AdicSpectrum.lean`.
-/

public section

/-- **The topological closure of a proper ideal of a topological semiring is proper once the unit
group is open.** -/
theorem Ideal.topologicalClosure_ne_top_of_isOpen_isUnit {A : Type*} [Semiring A]
    [TopologicalSpace A] [IsTopologicalSemiring A] (hU : IsOpen {a : A | IsUnit a}) {J : Ideal A}
    (hJ : J ≠ ⊤) : J.topologicalClosure ≠ ⊤ := by
  rw [Ideal.ne_top_iff_one]
  exact fun h1 ↦ closure_minimal (coe_subset_nonunits hJ) hU.isClosed_compl h1 isUnit_one

/-- **The closure of a proper ideal of a topological ring is proper once the unit group is
open.** -/
theorem Ideal.closure_ne_top_of_isOpen_isUnit {A : Type*} [Ring A] [TopologicalSpace A]
    [IsTopologicalRing A] (hU : IsOpen {a : A | IsUnit a}) {J : Ideal A} (hJ : J ≠ ⊤) :
    J.closure ≠ ⊤ := by
  have h : J.closure = J.topologicalClosure :=
    SetLike.ext' (by rw [Ideal.coe_closure, Submodule.topologicalClosure_coe])
  rw [h]
  exact J.topologicalClosure_ne_top_of_isOpen_isUnit hU hJ

/-- **A maximal ideal of a topological semiring is closed once the unit group is open.** -/
theorem Ideal.isClosed_of_isMaximal_of_isOpen_isUnit {A : Type*} [Semiring A]
    [TopologicalSpace A] [IsTopologicalSemiring A] (hU : IsOpen {a : A | IsUnit a}) (𝔪 : Ideal A)
    [h𝔪 : 𝔪.IsMaximal] : IsClosed (𝔪 : Set A) := by
  rw [h𝔪.eq_of_le (𝔪.topologicalClosure_ne_top_of_isOpen_isUnit hU h𝔪.ne_top)
    𝔪.le_topologicalClosure]
  exact 𝔪.isClosed_topologicalClosure

/-- **The Jacobson radical of a topological ring is closed once the unit group is open**, as the
intersection of the maximal left ideals. -/
theorem Ring.isClosed_jacobson_of_isOpen_isUnit {A : Type*} [Ring A] [TopologicalSpace A]
    [IsTopologicalSemiring A] (hU : IsOpen {a : A | IsUnit a}) :
    IsClosed (Ring.jacobson A : Set A) := by
  rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.coe_sInf]
  exact isClosed_biInter fun I (_ : Ideal.IsMaximal I) ↦
    Ideal.isClosed_of_isMaximal_of_isOpen_isUnit hU I

/-- **The extension of an ideal along a ring homomorphism with dense range lies in the closure of
the image of the ideal.** -/
theorem Ideal.map_subset_closure_image_of_denseRange {A B F : Type*} [Semiring A] [Semiring B]
    [TopologicalSpace B] [IsTopologicalSemiring B] [FunLike F A B] [RingHomClass F A B] {f : F}
    (hf : DenseRange f) (I : Ideal A) :
    (Ideal.map (f : A →+* B) I : Set B) ⊆ closure (f '' I) := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact subset_closure hx
  | zero => exact subset_closure ⟨0, I.zero_mem, map_zero f⟩
  | add x y _ _ hx hy =>
    exact map_mem_closure₂ continuous_add hx hy fun _ ⟨a, ha, hax⟩ _ ⟨b, hb, hby⟩ ↦
      ⟨a + b, I.add_mem ha hb, by rw [map_add, hax, hby]⟩
  | smul b x _ hx =>
    refine hf.induction_on (p := fun b ↦ b * x ∈ closure (f '' I)) b
      (isClosed_closure.preimage (continuous_id.mul continuous_const)) fun w ↦ ?_
    exact map_mem_closure (continuous_const.mul continuous_id) hx fun _ ⟨a, ha, hay⟩ ↦
      ⟨w * a, I.mul_mem_left w ha, by rw [map_mul, hay]⟩

/-- **The extension of a proper ideal along a dense local homomorphism is proper**, once the unit
group of the target is open. -/
theorem Ideal.map_ne_top_of_denseRange {A B F : Type*} [Semiring A] [Semiring B]
    [TopologicalSpace B] [IsTopologicalSemiring B] [FunLike F A B] [RingHomClass F A B]
    (hU : IsOpen {b : B | IsUnit b}) {f : F} [IsLocalHom f] (hf : DenseRange f) {I : Ideal A}
    (hI : I ≠ ⊤) : Ideal.map (f : A →+* B) I ≠ ⊤ := by
  rw [Ideal.ne_top_iff_one]
  refine fun h1 ↦ (closure_minimal ?_ hU.isClosed_compl
    (Ideal.map_subset_closure_image_of_denseRange hf I h1)) isUnit_one
  rintro _ ⟨a, ha, rfl⟩ hu
  exact hI (Ideal.eq_top_of_isUnit_mem I ha (isUnit_of_map_unit f a hu))

/-- **The extension of a maximal ideal along a dense local homomorphism contracts back to it**,
once the unit group of the target is open. -/
theorem Ideal.comap_map_of_isMaximal_of_denseRange {A B F : Type*} [Semiring A] [Semiring B]
    [TopologicalSpace B] [IsTopologicalSemiring B] [FunLike F A B] [RingHomClass F A B]
    (hU : IsOpen {b : B | IsUnit b}) {f : F} [IsLocalHom f] (hf : DenseRange f) (I : Ideal A)
    [hI : I.IsMaximal] : (Ideal.map (f : A →+* B) I).comap (f : A →+* B) = I :=
  (hI.eq_of_le (Ideal.comap_ne_top _ (Ideal.map_ne_top_of_denseRange hU hf hI.ne_top))
    Ideal.le_comap_map).symm

end
