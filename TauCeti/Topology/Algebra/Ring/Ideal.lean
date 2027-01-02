/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Topology.Algebra.Algebra.Equiv
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Algebra.Ring.Ideal
public import Mathlib.Topology.Algebra.Group.Quotient
import TauCeti.Topology.Algebra.Group.OpenQuotient

import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.RingTheory.Ideal.Quotient.Coprime

/-!
# The quotient of a topological ring by an ideal

Some facts about `R ⧸ I` that its algebraic theory does not record. It is `T1` exactly when
`I` is closed, and hence `T0`; the closure of zero in it is the image of the closure of `I`; and
when `f : R →+* S` presents `S` as a topological quotient of `R`, the
first isomorphism theorem `R ⧸ ker f ≃+* S` is a homeomorphism, so `S` carries the quotient
topology and not merely a coarser one. Finally, the quotient map by a two-sided ideal and the maps
induced out of the quotient are continuous algebra homomorphisms.

Mathlib proves the corresponding statement for the quotient of a topological group by a
subgroup, as `QuotientGroup.t1Space_iff` and `QuotientGroup.instT1Space`. Those are stated for
`G ⧸ N` with `N : AddSubgroup G` in the additive case, whereas `R ⧸ I` is the quotient by an
`Ideal`. The two quotients are definitionally equal — Mathlib's own
`Ideal.topologicalRing_quotient` builds the additive structure of `R ⧸ I` out of
`QuotientAddGroup.instIsTopologicalAddGroup` — but reaching the group statement from an ideal
still means presenting `I` as `I.toAddSubgroup` and transporting the closedness hypothesis along
that presentation, which unification does not do on its own: with only `IsClosed (I : Set R)` in
context, `T1Space (R ⧸ I)` is not synthesized. So the results below are that transport, and
their proofs delegate to Mathlib rather than reproving anything.

Only separate continuity of addition is needed for the separation results, matching the hypotheses
of the group statements they delegate to; no ring topology and no multiplicative continuity is
used. The first isomorphism theorem below asks for even less: only that `R ⧸ ker f` carries the
coinduced topology, which it does by construction.

## The topological first isomorphism theorem

Algebraically, `RingHom.quotientKerEquivOfSurjective` identifies `R ⧸ ker f` with `S` for any
surjective `f`. Topologically that says nothing: `R ⧸ ker f` carries the quotient topology, and a
continuous surjection can land on a strictly coarser topology than the quotient one, so the
bijection is continuous but need not be open. What closes the gap is exactly the hypothesis that
`f` is a *quotient map*, and with it the algebraic isomorphism becomes a homeomorphism.

Over a Tate ring the quotient-map hypothesis is `LinearMap.isQuotientMap_of_isTateRing`, an open
mapping theorem.

Note that closedness of `ker f` comes for free once `S` is `T1`, since a kernel is the preimage of
a point; it is not a further hypothesis of the theorem but a consequence for its consumers, and
`Ideal.Quotient.instT1Space` above then hands back the separation of `R ⧸ ker f`.

## Main results

* `Ideal.Quotient.eventually_isUnit_mk_span_range`: in a topological commutative ring with
  open unit set, invertibility modulo an ideal persists under small changes
  of both the element and the generators.

* `Ideal.Quotient.t1Space_iff`: `T1Space (R ⧸ I) ↔ IsClosed (I : Set R)`.
* `Ideal.Quotient.instT1Space`: the instance form, so that `T0Space (R ⧸ I)` is found
  automatically once `I` is known to be closed.
* `Ideal.Quotient.mk_mem_closure_zero_iff`: the image of `x` in `R ⧸ I` lies in the closure of
  zero exactly when `x` lies in the closure of `I`.
* `Ideal.Quotient.bddBelow_support_mk`: modulo an open ideal, a family tending to zero at `-∞`
  vanishes for all sufficiently small indices.
* `Ideal.Quotient.isOpenQuotientMap_mk`: the projection to `R ⧸ I` is an open quotient map.
* `Ideal.Quotient.continuous_lift`: a continuous ring homomorphism annihilating a two-sided ideal
  `I` induces a *continuous* homomorphism on `R ⧸ I`, with no hypothesis on `I` beyond
  two-sidedness (in particular, `I` need not be closed).
* `Ideal.Quotient.mkA` and `Ideal.Quotient.liftA`: the quotient map by a two-sided ideal as a
  continuous algebra homomorphism, and the universal property of the quotient for continuous
  algebra homomorphisms; `Ideal.Quotient.continuousAlgHom_ext` says that continuous algebra
  homomorphisms out of `R ⧸ I` are determined by their composites with the quotient map.
* `ContinuousAlgHom.continuous_quotientKerAlgEquivOfSurjective`: the algebraic first isomorphism
  `A ⧸ ker f ≃ B` induced by a continuous surjective algebra homomorphism is continuous.
* `RingHom.isClosed_ker`: the kernel of a continuous ring homomorphism into a `T₁` semiring is
  closed.
* `RingHom.denseRange_quotientMap`: a ring homomorphism with dense range induces a map with
  dense range on quotients by an ideal and its extension.
* `RingHom.isHomeomorph_kerLift`: the map `R ⧸ ker f →+* S` induced by `f` is a homeomorphism when
  `f` is a quotient map. `IsHomeomorph.homeomorph` bundles that as
  `R ⧸ ker f ≃ₜ S`, and the map bundled is the ring homomorphism `RingHom.kerLift`, so the ring
  structure comes along with it and needs no transport of its own.
* `IsOpenQuotientMap.isTopologicalRing`: the target of an open quotient ring homomorphism out of a
  topological ring is a topological ring.
* `Ideal.le_closure`, `Ideal.isClosed_coe_closure` and `Ideal.closure_le_iff`: the topological
  closure of an ideal is the least closed ideal containing it.
* `Ideal.closure_le_ker_of_continuous`: the closure of an ideal contained in the kernel of a
  continuous homomorphism into a `T₁` space stays in the kernel.
* `AlgHom.ker_comp_continuousAlgEquiv`: if `ker π` is the closure of the ideal generated by `F`,
  then `ker (π ∘ θ)` is the closure of the ideal generated by `θ⁻¹ ∘ F`, for a continuous algebra
  equivalence `θ`.
* `Ideal.closure_mul_le`, `Ideal.closure_pow_le`, `Ideal.closure_bot`, `Ideal.closure_pow_eq_bot`:
  products and powers of topological closures of ideals lie inside the closures of products and
  powers, so in a `T₁` topological ring the closure of a nilpotent ideal has the same nilpotency
  exponent.
* `Ideal.isClosed_span_singleton_of_compactSpace`: in a compact Hausdorff topological semiring with
  continuous multiplication, every principal left ideal `Ideal.span {d}` is closed.
* `RingEquiv.isOpen_map_ideal`: a ring equivalence whose inverse is continuous maps open ideals
  to open ideals.

## References

* [Wedhorn, *Adic Spaces*][wedhorn_adic], Example 6.38, where a rational localisation is
  presented as a quotient `C ⧸ 𝔞` and its Hausdorff completion is taken.
-/

public section

namespace Ideal.Quotient

open Filter Topology in
/-- In a topological commutative ring with open unit set, an element that is invertible
modulo a family of generators stays invertible modulo the perturbed generators
when both the element and the family vary sufficiently little. -/
theorem eventually_isUnit_mk_span_range {R ι : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (hU : IsOpen {r : R | IsUnit r}) {g : R} {F : ι → R}
    (h : IsUnit (mk (Ideal.span (Set.range F)) g)) :
    ∀ᶠ p in 𝓝 (g, F), IsUnit (mk (Ideal.span (Set.range p.2)) p.1) := by
  rw [isUnit_mk_iff, Ideal.eq_top_iff_one] at h
  obtain ⟨a, y, hy, hxy⟩ := Ideal.mem_span_singleton_sup.mp h
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
  have hc : Continuous fun p : R × (ι → R) ↦ a * p.1 + (c.sum fun i u ↦ u • p.2 i) := by
    simp only [Finsupp.sum, smul_eq_mul]
    exact (continuous_const.mul continuous_fst).add
      (continuous_finsetSum _ fun i _ ↦
        continuous_const.mul ((continuous_apply i).comp continuous_snd))
  have hu : IsUnit (a * g + (c.sum fun i u ↦ u • F i)) := hxy.symm ▸ isUnit_one
  filter_upwards [hc.continuousAt (x := (g, F)) (hU.mem_nhds hu)] with p hp
  rw [isUnit_mk_iff]
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_singleton_sup.mpr
    ⟨a, _, Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨c, rfl⟩, rfl⟩) hp

section Separation

variable {R : Type*} [TopologicalSpace R] [CommRing R] [SeparatelyContinuousAdd R] (I : Ideal R)

/-- The quotient of a topological ring by an ideal is `T1` exactly when the ideal is closed.
This is `QuotientAddGroup.t1Space_iff` read through the identification of `R ⧸ I` with the
quotient of `R` by `I.toAddSubgroup`. -/
theorem t1Space_iff : T1Space (R ⧸ I) ↔ IsClosed (I : Set R) :=
  QuotientAddGroup.t1Space_iff (N := I.toAddSubgroup)

/-- The quotient of a topological ring by a closed ideal is `T1`, hence `T0`. Stated as an
instance, with the closedness of `I` as an instance argument, so that the separation of `R ⧸ I`
is available to instance search wherever `I` is known to be closed; this follows
`Ideal.Quotient.normedCommRing`, which takes `IsClosed (I : Set R)` the same way. -/
instance instT1Space [IsClosed (I : Set R)] : T1Space (R ⧸ I) := (t1Space_iff I).mpr ‹_›

/-- The image of `x` in `R ⧸ I` lies in the closure of zero exactly when `x` lies in the closure
of `I`. -/
@[simp]
theorem mk_mem_closure_zero_iff {x : R} :
    Ideal.Quotient.mk I x ∈ closure ({0} : Set (R ⧸ I)) ↔ x ∈ closure (I : Set R) := by
  -- The quotient map is open and continuous, so preimages commute with closures, and the
  -- preimage of zero is `I`.
  have hopen : IsOpenMap (Ideal.Quotient.mk I) := QuotientAddGroup.isOpenMap_coe
  have hpre : Ideal.Quotient.mk I ⁻¹' ({0} : Set (R ⧸ I)) = (I : Set R) := by
    ext a
    simp [Ideal.Quotient.eq_zero_iff_mem]
  rw [← hpre, ← hopen.preimage_closure_eq_closure_preimage continuous_quotient_mk',
    Set.mem_preimage]

end Separation

open Filter Topology in
/-- If `a i → 0` as `i → -∞`, then for an open two-sided ideal `I` the residues of `a i` modulo `I`
vanish for all sufficiently small `i`: their support is bounded below. -/
theorem bddBelow_support_mk {ι R : Type*} [LinearOrder ι] [Nonempty ι] [TopologicalSpace R] [Ring R]
    {I : Ideal R} [I.IsTwoSided] (hI : IsOpen (I : Set R)) {a : ι → R}
    (ha : Tendsto a atBot (𝓝 0)) :
    BddBelow (Function.support fun i ↦ Ideal.Quotient.mk I (a i)) := by
  obtain ⟨N, hN⟩ := eventually_atBot.1 (ha.eventually (hI.mem_nhds I.zero_mem))
  exact ⟨N, fun i hi ↦ le_of_not_ge fun h ↦ hi (Ideal.Quotient.eq_zero_iff_mem.2 (hN i h))⟩

/-- The projection to the quotient by a two-sided ideal is an open quotient map. Mathlib's
`QuotientRing.isOpenQuotientMap_mk` is the case of a commutative topological ring. Only the addition
need be continuous, and only in each variable. -/
theorem isOpenQuotientMap_mk {R : Type*} [TopologicalSpace R] [Ring R] [SeparatelyContinuousAdd R]
    (I : Ideal R) [I.IsTwoSided] : IsOpenQuotientMap (Ideal.Quotient.mk I) :=
  -- by definition, this is the projection of the additive group `R` modulo `I.toAddSubgroup`
  QuotientAddGroup.isOpenQuotientMap_mk (N := I.toAddSubgroup)

/-- **A continuous ring homomorphism that kills a two-sided ideal `I` lifts to a continuous map on
`R ⧸ I`.**

No hypothesis on `I` beyond two-sidedness is needed: closedness of `I` is what makes `R ⧸ I`
separated (`Ideal.Quotient.instT1Space` above), which matters for maps *into* `R ⧸ I`, not for
maps out of it. -/
theorem continuous_lift {R : Type*} [TopologicalSpace R] [Ring R] (I : Ideal R) [I.IsTwoSided]
    {S : Type*} [Semiring S] [TopologicalSpace S] {f : R →+* S}
    (hf : Continuous f) (hI : ∀ a ∈ I, f a = 0) :
    Continuous (Ideal.Quotient.lift I f hI) :=
  -- `R ⧸ I` carries the coinduced topology, so continuity of a map out of it is continuity of its
  -- composite with the quotient map, which is `f`.
  continuous_coinduced_dom.mpr hf

section ContinuousAlgHom

variable (R : Type*) {A B : Type*} [CommSemiring R] [Ring A] [TopologicalSpace A] [Algebra R A]
  (I : Ideal A) [I.IsTwoSided]

/-- The quotient map onto the quotient by a two-sided ideal, as a continuous algebra
homomorphism. -/
noncomputable def mkA : A →A[R] A ⧸ I where
  toAlgHom := Ideal.Quotient.mkₐ R I
  cont := continuous_coinduced_rng

@[simp]
theorem mkA_apply (a : A) : mkA R I a = Ideal.Quotient.mk I a :=
  (rfl)

theorem coe_mkA : ⇑(mkA R I) = Ideal.Quotient.mk I :=
  (rfl)

@[simp]
theorem toAlgHom_mkA : (mkA R I : A →ₐ[R] A ⧸ I) = Ideal.Quotient.mkₐ R I :=
  (rfl)

theorem mkA_surjective : Function.Surjective (mkA R I) :=
  Ideal.Quotient.mk_surjective

@[simp]
theorem ker_mkA : RingHom.ker (mkA R I : A →+* A ⧸ I) = I :=
  Ideal.Quotient.mkₐ_ker R I

variable {R} [Semiring B] [TopologicalSpace B] [Algebra R B]

/-- Two continuous algebra homomorphisms out of `A ⧸ I` agree when they agree after composition
with the quotient map. -/
@[ext 1100]
theorem continuousAlgHom_ext {f g : A ⧸ I →A[R] B} (h : f.comp (mkA R I) = g.comp (mkA R I)) :
    f = g :=
  ContinuousAlgHom.coe_inj.mp (Ideal.Quotient.algHom_ext R (congr_arg ContinuousAlgHom.toAlgHom h))

/-- A continuous algebra homomorphism vanishing on a two-sided ideal `I` descends to a continuous
algebra homomorphism on `A ⧸ I`. -/
noncomputable def liftA (f : A →A[R] B) (hI : ∀ a ∈ I, f a = 0) : A ⧸ I →A[R] B where
  toAlgHom := Ideal.Quotient.liftₐ I f hI
  cont := Ideal.Quotient.continuous_lift I f.continuous hI

@[simp]
theorem toAlgHom_liftA (f : A →A[R] B) (hI : ∀ a ∈ I, f a = 0) :
    (liftA I f hI : A ⧸ I →ₐ[R] B) = Ideal.Quotient.liftₐ I f hI :=
  (rfl)

@[simp]
theorem liftA_mk (f : A →A[R] B) (hI : ∀ a ∈ I, f a = 0) (a : A) :
    liftA I f hI (Ideal.Quotient.mk I a) = f a :=
  Ideal.Quotient.lift_mk I (f : A →+* B) hI

@[simp]
theorem liftA_comp_mkA (f : A →A[R] B) (hI : ∀ a ∈ I, f a = 0) :
    (liftA I f hI).comp (mkA R I) = f :=
  ContinuousAlgHom.ext fun a ↦ liftA_mk I f hI a

end ContinuousAlgHom

end Ideal.Quotient

namespace ContinuousAlgHom

variable {R A B : Type*} [CommSemiring R] [Ring A] [TopologicalSpace A] [Algebra R A]
  [Semiring B] [TopologicalSpace B] [Algebra R B]

/-- The algebraic first isomorphism `A ⧸ ker f ≃ B` induced by a continuous surjective algebra
homomorphism `f` is continuous, being the map `Ideal.Quotient.liftA` induced by `f`. -/
theorem continuous_quotientKerAlgEquivOfSurjective (f : A →A[R] B)
    (hf : Function.Surjective f) :
    Continuous (Ideal.quotientKerAlgEquivOfSurjective (f := (f : A →ₐ[R] B)) hf) := by
  have h : ⇑(Ideal.quotientKerAlgEquivOfSurjective (f := (f : A →ₐ[R] B)) hf) =
      ⇑(Ideal.Quotient.liftA (RingHom.ker (f : A →+* B)) f fun _ ↦ id) := by
    funext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.quotientKerAlgEquivOfSurjective_mk]
    exact (Ideal.Quotient.liftA_mk _ f _ a).symm
  rw [h]
  exact (Ideal.Quotient.liftA (RingHom.ker (f : A →+* B)) f fun _ ↦ id).continuous

end ContinuousAlgHom

namespace RingHom

/-- The kernel of a continuous ring homomorphism into a `T₁` semiring is closed. -/
theorem isClosed_ker {R S F : Type*} [Semiring R] [TopologicalSpace R] [Semiring S]
    [TopologicalSpace S] [T1Space S] [FunLike F R S] [RingHomClass F R S] {f : F}
    (hf : Continuous f) : IsClosed (ker (f : R →+* S) : Set R) :=
  ker_eq (f : R →+* S) ▸ isClosed_singleton.preimage hf

/-- A homomorphism with dense range induces a map with dense range on ideal quotients. -/
theorem denseRange_quotientMap {A B : Type*} [CommRing A] [CommRing B]
    [TopologicalSpace B] (f : A →+* B) (hd : DenseRange f)
    (I : Ideal A) :
    DenseRange (Ideal.quotientMap (I.map f) f Ideal.le_comap_map) := by
  have h : DenseRange (fun a : A ↦ Ideal.Quotient.mk (I.map f) (f a)) :=
    (Ideal.Quotient.mk_surjective (I := I.map f)).denseRange.comp hd
      continuous_quotient_mk'
  refine Dense.mono ?_ h
  rintro _ ⟨a, rfl⟩
  exact ⟨Ideal.Quotient.mk I a, Ideal.quotientMap_mk⟩

end RingHom

section FirstIsomorphism

open Topology

variable {R S : Type*} [TopologicalSpace R] [CommRing R] [TopologicalSpace S] [Semiring S]
  {f : R →+* S}

namespace RingHom

/-- **The topological first isomorphism theorem for rings.** A ring homomorphism that is a
quotient map presents its target as the quotient of its source by its kernel, topologically as
well as algebraically.

A continuous surjection is not enough on its own. Surjectivity of `f` makes the lift bijective and
continuity of `f` makes it continuous, but a continuous bijection is open only when the topology it
lands in is no coarser than the one it carries; that `f` is a quotient map is exactly the statement
that it is not coarser.

`IsHomeomorph.homeomorph` turns this into `R ⧸ ker f ≃ₜ S`. What it bundles is `RingHom.kerLift`,
which is a ring homomorphism, so a consumer needing the isomorphism of rings has it already —
`RingHom.quotientKerEquivOfSurjective` is that same map. -/
theorem isHomeomorph_kerLift (hq : IsQuotientMap (f : R → S)) : IsHomeomorph (kerLift f) := by
  -- `f` factors as `kerLift f ∘ mk`, and `mk` coinduces, so the quotient-map hypothesis on `f`
  -- transfers to `kerLift f`; an injective quotient map is a homeomorphism
  have hcomp : ⇑(kerLift f) ∘ ⇑(Ideal.Quotient.mk (ker f)) = ⇑f := funext (kerLift_mk f)
  have hmk : IsCoinducing ⇑(Ideal.Quotient.mk (ker f)) := ⟨rfl⟩
  have hkl : IsQuotientMap ⇑(kerLift f) := .of_comp_of_isCoinducing (hcomp ▸ hq) hmk
  exact isHomeomorph_iff_isQuotientMap_injective.mpr ⟨hkl, kerLift_injective f⟩

end RingHom

end FirstIsomorphism

section OpenQuotient

open Topology

/-- **An open quotient of a topological ring is a topological ring.** If `π : R → B` is a (not
necessarily unital) ring homomorphism that is an open quotient map and `R` is a topological ring,
then addition, multiplication and negation on `B` are continuous, because their composites with the
quotient map `π × π` (resp. `π`) are continuous. -/
theorem IsOpenQuotientMap.isTopologicalRing {F R B : Type*} [NonUnitalNonAssocRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [NonUnitalNonAssocRing B] [TopologicalSpace B]
    [FunLike F R B] [NonUnitalRingHomClass F R B] {π : F}
    (hπ : IsOpenQuotientMap π) : IsTopologicalRing B := by
  have hmul : Continuous fun p : B × B ↦ p.1 * p.2 := by
    rw [← (hπ.prodMap hπ).continuous_comp_iff]
    exact hπ.continuous.comp (continuous_fst.mul continuous_snd) |>.congr fun p ↦ by simp
  have := hπ.isTopologicalAddGroup
  have : ContinuousMul B := ⟨hmul⟩
  exact {}

end OpenQuotient

section Closure

section Basic

variable {R : Type*} [Ring R] [TopologicalSpace R] [IsTopologicalRing R]

/-- An ideal is contained in its topological closure. -/
theorem Ideal.le_closure (I : Ideal R) : I ≤ I.closure := by
  rw [← SetLike.coe_subset_coe, Ideal.coe_closure]
  exact subset_closure

/-- The topological closure of an ideal is closed. -/
theorem Ideal.isClosed_coe_closure (I : Ideal R) : IsClosed (I.closure : Set R) := by
  rw [Ideal.coe_closure]
  exact isClosed_closure

/-- A closed ideal contains the topological closure of `I` exactly when it contains `I`. -/
theorem Ideal.closure_le_iff {I J : Ideal R} (hJ : IsClosed (J : Set R)) :
    I.closure ≤ J ↔ I ≤ J := by
  rw [← SetLike.coe_subset_coe, Ideal.coe_closure, hJ.closure_subset_iff, SetLike.coe_subset_coe]

end Basic

/-- If a continuous ring homomorphism into a `T₁` space vanishes on an ideal `I`, then its kernel
contains `I.closure`. -/
theorem Ideal.closure_le_ker_of_continuous {R S : Type*} [Ring R] [TopologicalSpace R]
    [IsTopologicalRing R] [Semiring S] [TopologicalSpace S] [T1Space S]
    {I : Ideal R} {φ : R →+* S} (hφ : Continuous φ) (hI : I ≤ RingHom.ker φ) :
    I.closure ≤ RingHom.ker φ :=
  (Ideal.closure_le_iff (RingHom.isClosed_ker hφ)).2 hI

/-- If `ker π` is the closure of the ideal generated by a family `F`, and `θ` is a continuous
algebra equivalence, then `ker (π ∘ θ)` is the closure of the ideal generated by `θ⁻¹ ∘ F`. -/
theorem AlgHom.ker_comp_continuousAlgEquiv {A R S C ι : Type*} [CommSemiring A]
    [Ring R] [TopologicalSpace R] [IsTopologicalRing R] [Algebra A R]
    [Ring S] [TopologicalSpace S] [IsTopologicalRing S] [Algebra A S]
    [Semiring C] [Algebra A C] (π : S →ₐ[A] C) (θ : R ≃A[A] S) {F : ι → S}
    (hπ : RingHom.ker (π : S →+* C) = (Ideal.span (Set.range F)).closure) :
    RingHom.ker (π.comp θ.toAlgEquiv.toAlgHom : R →+* C) =
      (Ideal.span (Set.range fun i ↦ θ.symm (F i))).closure := by
  have hspan : Ideal.span (Set.range fun i ↦ θ.symm (F i)) =
      (Ideal.span (Set.range F)).comap θ.toAlgEquiv.toRingEquiv.toRingHom := by
    rw [RingEquiv.toRingHom_eq_coe, ← Ideal.map_symm, Ideal.map_span, ← Set.range_comp]
    -- the coercions of `θ.symm` as a ring equivalence and as a function agree by definition
    rfl
  rw [AlgHom.comp_toRingHom, ← RingHom.comap_ker, hπ, hspan]
  refine SetLike.coe_injective ?_
  simp only [Ideal.coe_comap, Ideal.coe_closure, AlgHom.coe_toRingHom, AlgEquiv.coe_toAlgHom,
    RingEquiv.toRingHom_eq_coe,
    ContinuousAlgEquiv.coe_toAlgEquiv]
  exact θ.preimage_closure _

end Closure

section ClosureMul

open Topology

variable {R : Type*} [Ring R] [TopologicalSpace R] [IsTopologicalRing R]

/-- **The product of the closures of two ideals lies in the closure of their product.** -/
theorem Ideal.closure_mul_le (I J : Ideal R) : I.closure * J.closure ≤ (I * J).closure := by
  refine Ideal.mul_le.mpr fun x hx y hy ↦ ?_
  rw [← SetLike.mem_coe, Ideal.coe_closure] at hx hy ⊢
  exact closure_minimal
    (fun a ha ↦ map_mem_closure (continuous_const_mul a) hy fun b hb ↦ Ideal.mul_mem_mul ha hb)
    (isClosed_closure.preimage (continuous_mul_const y)) hx

/-- In a `T₁` topological ring, the zero ideal is closed. -/
@[simp]
theorem Ideal.closure_bot [T1Space R] : (⊥ : Ideal R).closure = ⊥ :=
  Ideal.closure_eq_of_isClosed ⊥ (by rw [Submodule.bot_coe]; exact isClosed_singleton)

/-- **Every power of the closure of an ideal lies in the closure of that power.** -/
theorem Ideal.closure_pow_le (I : Ideal R) (n : ℕ) : I.closure ^ n ≤ (I ^ n).closure := by
  induction n with
  | zero =>
    rw [Submodule.pow_zero, Submodule.pow_zero]
    exact Ideal.le_closure _
  | succ m ih =>
    rw [Submodule.pow_succ, Submodule.pow_succ]
    exact (Ideal.mul_mono_left ih).trans (Ideal.closure_mul_le _ _)

/-- **In a `T₁` topological ring, the closure of a nilpotent ideal has the same nilpotency
exponent.** -/
theorem Ideal.closure_pow_eq_bot [T1Space R] {I : Ideal R} {n : ℕ} (hI : I ^ n = ⊥) :
    I.closure ^ n = ⊥ :=
  le_bot_iff.mp ((I.closure_pow_le n).trans (by rw [hI, Ideal.closure_bot]))

end ClosureMul

/-- **Every principal left ideal of a compact Hausdorff semiring with continuous multiplication
is closed.** -/
theorem Ideal.isClosed_span_singleton_of_compactSpace {R : Type*} [Semiring R]
    [TopologicalSpace R] [CompactSpace R] [T2Space R] [ContinuousMul R] (d : R) :
    IsClosed (Ideal.span {d} : Set R) := by
  have hset : (Ideal.span {d} : Set R) = (fun r : R ↦ r * d) '' Set.univ := by
    ext y
    simp [Submodule.mem_span_singleton]
  rw [hset]
  exact (isCompact_univ.image (continuous_mul_const d)).isClosed

namespace RingEquiv

/-- A ring equivalence whose inverse is continuous maps open ideals to open ideals. -/
theorem isOpen_map_ideal {R S : Type*} [Semiring R] [TopologicalSpace R] [Semiring S]
    [TopologicalSpace S] (e : R ≃+* S) (he' : Continuous e.symm) (J : Ideal R)
    (hJ : IsOpen (J : Set R)) : IsOpen (Ideal.map (e : R →+* S) J : Set S) := by
  rw [Ideal.map_eq_image_of_surjective (e : R →+* S) e.surjective]
  exact (IsOpenMap.of_inverse he' e.apply_symm_apply e.symm_apply_apply) J hJ

end RingEquiv
