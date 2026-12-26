/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import TauCeti.RingTheory.DeltaRing.Completion
public import TauCeti.RingTheory.DeltaRing.Frobenius.Flat
public import TauCeti.RingTheory.DeltaRing.UniversalDistinguished
public import TauCeti.RingTheory.Prismatic.Hom
public import TauCeti.RingTheory.Prismatic.Orientation
import Mathlib.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Extension
import TauCeti.RingTheory.AdicCompletion.Regular.Sequence
import TauCeti.RingTheory.DeltaRing.DerivedComplete
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# The universal oriented prism

Let `A` be a `δ`-ring and `d ∈ A` a distinguished element such that `(p, d)` is a weakly regular
pair. The `(p, d)`-adic completion `Â` of `A` (`TauCeti.Prism.OrientedCompletion`) carries the
transversal prism `(Â, (d))` with orientation `d`, and every `δ`-map `f` from `A` to a prism
`(B, J)` with `f d ∈ J` extends uniquely to a map of prisms `(Â, (d)) → (B, J)`. The ring `B` is
only derived `(p, J)`-complete and need not be Hausdorff.

The universal case is `TauCeti.DeltaRing.UniversalDistinguishedRing p`, the free `δ`-ring on one
element `d` localized at `δ d` and its Frobenius iterates. Its completion is the **universal
oriented prism** (Bhatt and Scholze, Example 3.4): for every oriented prism `(B, (e))` there is
exactly one map of prisms to `(B, (e))` sending `d` to `e`
(`TauCeti.Prism.universalOrientedLift`, `TauCeti.Prism.universalOriented_hom_ext`). It is
universal among prisms with a chosen orientation, not among orientable prisms.

The free `δ`-ring is taken over `ℤ`, where Bhatt and Scholze take it over `ℤ_(p)`. The universal
property proved here is the one in their Example 3.4. A comparison of the two completions is not
formalized here.

## Main definitions

* `TauCeti.Prism.OrientedCompletion p d`: the `(p, d)`-adic completion of a `δ`-ring, as a `δ`-ring.
* `TauCeti.Prism.orientedCompletion`, `TauCeti.Prism.Orientation.orientedCompletion`: the prism
  `(Â, (d))` and its orientation `d`.
* `TauCeti.Prism.UniversalOrientedRing p`, `TauCeti.Prism.universalOriented p`,
  `TauCeti.Prism.Orientation.universalOriented p`: the universal oriented prism and its orientation.
* `TauCeti.Prism.orientedCompletionLift`: the map of prisms `(Â, (d)) → (B, J)` extending a
  `δ`-map `f : A → B` with `f d ∈ J`.
* `TauCeti.Prism.universalOrientedLift`: the map of prisms from the universal oriented prism to an
  oriented prism `(B, (e))` sending `d` to `e`.

## Main results

* `TauCeti.Prism.isTransversal_orientedCompletion`, `TauCeti.Prism.isTransversal_universalOriented`:
  the quotient by `d` has no `p`-torsion.
* `TauCeti.Prism.orientedCompletion_hom_ext`, `TauCeti.Prism.existsUnique_orientedCompletion_hom`:
  the universal property of `(Â, (d))`.
* `TauCeti.Prism.universalOriented_hom_ext`, `TauCeti.Prism.existsUnique_universalOriented_hom`:
  the universal property of the universal oriented prism.
* `TauCeti.Prism.faithfullyFlat_quotientMap_frobenius_universalOriented`: for the universal oriented
  prism, the map `Â ⧸ (p, d) → Â ⧸ (p, d ^ p)`, `x ↦ x ^ p`, is faithfully flat. Faithful flatness
  of the Frobenius lift of `Â` itself is not asserted.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Example 2.21 and Example 3.4.
-/

public section

noncomputable section

universe u

namespace TauCeti

open DeltaRing RingTheory.Sequence

variable {p : ℕ}

namespace Prism

section OrientedCompletion

variable (p) {A : Type u} [CommRing A] (d : A)

/-- The `(p, d)`-adic completion of a ring `A`. For a `δ`-ring `A` it carries the `δ`-structure
extending that of `A` (`TauCeti.Prism.OrientedCompletion.instDeltaRing`). -/
abbrev OrientedCompletion : Type _ :=
  AdicCompletion (Ideal.span {(p : A), d}) A

namespace OrientedCompletion

private theorem fg_span : (Ideal.span {(p : A), d}).FG :=
  Submodule.fg_span (Set.toFinite _)

private theorem natCast_mem_span : (p : A) ∈ Ideal.span {(p : A), d} :=
  Ideal.subset_span (Set.mem_insert _ _)

/-- The `(p, d)`-adic completion of `A` is derived `(p, d)`-complete as a module over itself. -/
theorem isDerivedComplete : IsDerivedComplete (Ideal.span {(p : OrientedCompletion p d)} ⊔
    Ideal.span {algebraMap A (OrientedCompletion p d) d}) (OrientedCompletion p d) := by
  have h : IsAdicComplete ((Ideal.span {(p : A), d}).map (algebraMap A (OrientedCompletion p d)))
      (OrientedCompletion p d) := AdicCompletion.isAdicComplete_self _ (fg_span p d)
  rw [Ideal.map_span, Set.image_pair, map_natCast] at h
  rw [← Ideal.span_insert]
  exact .of_isAdicComplete

variable {p d}

private theorem isWeaklyRegular (hreg : IsWeaklyRegular A [(p : A), d]) :
    IsWeaklyRegular (OrientedCompletion p d)
      [algebraMap A (OrientedCompletion p d) d, (p : OrientedCompletion p d)] := by
  have h : IsWeaklyRegular (OrientedCompletion p d) [d, (p : A)] := by
    dsimp only [OrientedCompletion]
    rw [← Ideal.ofList_pair]
    exact hreg.adicCompletion_ofList_of_perm (.swap d (p : A) [])
  simpa only [List.map_cons, List.map_nil, map_natCast] using
    (isWeaklyRegular_map_algebraMap_iff (OrientedCompletion p d) (OrientedCompletion p d) _).mpr h

/-- If `(p, d)` is weakly regular in `A`, then `d` is a nonzerodivisor of the `(p, d)`-adic
completion. -/
theorem isRegular_algebraMap (hreg : IsWeaklyRegular A [(p : A), d]) :
    IsRegular (algebraMap A (OrientedCompletion p d) d) :=
  (Commute.isRegular_iff fun _ ↦ Commute.all _ _).mpr
    ((isWeaklyRegular_cons_iff _ _ _).mp (isWeaklyRegular hreg)).1

variable (p d) [DeltaRing p A]

/-- The `δ`-structure `TauCeti.DeltaRing.adicCompletion` on the `(p, d)`-adic completion. -/
instance instDeltaRing : DeltaRing p (OrientedCompletion p d) :=
  DeltaRing.adicCompletion (Ideal.subset_span (Set.mem_insert _ _))

/-- The structure map from a `δ`-ring to its `(p, d)`-adic completion is a `δ`-map. -/
theorem isDeltaMap_algebraMap : IsDeltaMap p (algebraMap A (OrientedCompletion p d)) :=
  isDeltaMap_algebraMap_adicCompletion (natCast_mem_span p d)

variable {p d} [Fact p.Prime]

/-- **Frobenius-twisted faithful flatness.** If the Frobenius lift of `A` is flat, the map
`Â ⧸ (p, d) → Â ⧸ (p, d ^ p)` induced by the Frobenius lift of the `(p, d)`-adic completion `Â` is
faithfully flat. By `TauCeti.DeltaRing.quotientMap_frobenius_eq_frobeniusQuot` it is
`Ideal.frobeniusQuot`, that is, `x ↦ x ^ p`. -/
theorem faithfullyFlat_quotientMap_frobenius (hφ : (frobenius p A).Flat) :
    (Ideal.quotientMap _ (frobenius p (OrientedCompletion p d))
      (span_natCast_pair_le_comap_frobenius
        (algebraMap A (OrientedCompletion p d) d))).FaithfullyFlat := by
  -- The `δ`-structure `instDeltaRing` is `DeltaRing.adicCompletion` by definition.
  refine faithfullyFlat_quotientMap_frobenius_adicCompletion hφ (fg_span p d)
    (natCast_mem_span p d) ?_ ?_ _
  · rw [Ideal.map_span, Set.image_pair, map_natCast]
  · rw [map_frobenius_span_natCast_pair, Ideal.map_span, Set.image_pair, map_natCast, map_pow]

end OrientedCompletion

variable {p d} [Fact p.Prime]

variable {B : Type*} [CommRing B] [DeltaRing p B] {Q : Prism p B} {f : A →+* B}

/-- A prism `(B, J)` is derived `(p, d)`-complete along a ring map `f : A → B` with `f d ∈ J`. -/
private theorem isDerivedComplete_map (hfd : f d ∈ Q.ideal) :
    IsDerivedComplete ((Ideal.span {(p : A), d}).map f) B := by
  refine Q.isDerivedComplete.of_le ?_
  rw [Ideal.map_span, Set.image_pair, map_natCast, Ideal.span_insert]
  exact sup_le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr hfd) _

variable [DeltaRing p A]

variable (hd : IsDistinguished p d) (hreg : IsWeaklyRegular A [(p : A), d])

/-- **The oriented prism `(Â, (d))`** on the `(p, d)`-adic completion `Â` of a `δ`-ring `A`, for a
distinguished element `d` such that `(p, d)` is a weakly regular pair. -/
def orientedCompletion : Prism p (OrientedCompletion p d) :=
  ofIsDistinguished (OrientedCompletion.isRegular_algebraMap hreg)
    (hd.map (OrientedCompletion.isDeltaMap_algebraMap p d))
    (OrientedCompletion.isDerivedComplete p d)

@[simp]
theorem orientedCompletion_ideal : (orientedCompletion hd hreg).ideal =
    Ideal.span {algebraMap A (OrientedCompletion p d) d} :=
  ofIsDistinguished_ideal _ _ _

/-- The orientation `d` of the prism `(Â, (d))`. -/
def Orientation.orientedCompletion : Orientation (orientedCompletion hd hreg) :=
  Orientation.ofIsDistinguished _ _ _

@[simp]
theorem Orientation.orientedCompletion_gen : (Orientation.orientedCompletion hd hreg).gen =
    algebraMap A (OrientedCompletion p d) d :=
  Orientation.ofIsDistinguished_gen _ _ _

/-- The prism `(Â, (d))` is transversal: `Â ⧸ (d)` has no `p`-torsion. -/
theorem isTransversal_orientedCompletion : (orientedCompletion hd hreg).IsTransversal := by
  have h := (OrientedCompletion.isWeaklyRegular hreg).isLeftRegular_mk_ofList (rs := [_])
  rw [Ideal.ofList_singleton, map_natCast] at h
  rwa [isTransversal_iff, orientedCompletion_ideal]

/-- **The universal property of the prism `(Â, (d))`.** Let `(B, J)` be a prism and let `f : A → B`
be a `δ`-map with `f d ∈ J`. This is the map of prisms `(Â, (d)) → (B, J)` extending `f`
(`orientedCompletionLift_algebraMap`). It is unique by `orientedCompletion_hom_ext`. -/
def orientedCompletionLift (hf : IsDeltaMap p f) (hfd : f d ∈ Q.ideal) :
    Hom (orientedCompletion hd hreg) Q :=
  letI : Algebra A B := f.toAlgebra
  let g := (hreg.uniqueAlgHomAdicCompletion
    ((isDerivedComplete_map_iff (S := B)).1 (isDerivedComplete_map hfd))).default
  have hgf : g.toRingHom.comp (algebraMap A (OrientedCompletion p d)) = f := RingHom.ext g.commutes
  -- The `δ`-structure `instDeltaRing` is `DeltaRing.adicCompletion` by definition.
  { toRingHom := g.toRingHom
    isDeltaMap := isDeltaMap_of_comp_algebraMap_adicCompletion (OrientedCompletion.fg_span p d)
      (OrientedCompletion.natCast_mem_span p d) (hgf ▸ isDerivedComplete_map hfd) (hgf ▸ hf)
    map_ideal_le := by
      rw [orientedCompletion_ideal, Ideal.map_span, Set.image_singleton,
        Ideal.span_singleton_le_iff_mem]
      exact (RingHom.congr_fun hgf d).symm ▸ hfd }

/-- The map of prisms `orientedCompletionLift hd hreg hf hfd` extends `f`. -/
@[simp]
theorem orientedCompletionLift_algebraMap (hf : IsDeltaMap p f) (hfd : f d ∈ Q.ideal) (a : A) :
    orientedCompletionLift hd hreg hf hfd (algebraMap A (OrientedCompletion p d) a) = f a :=
  letI : Algebra A B := f.toAlgebra
  -- For the algebra structure `f.toAlgebra`, `algebraMap A B` is `f` by definition.
  AlgHom.commutes _ a

/-- The map of prisms `orientedCompletionLift hd hreg hf hfd` extends `f`. -/
theorem orientedCompletionLift_comp_algebraMap (hf : IsDeltaMap p f) (hfd : f d ∈ Q.ideal) :
    (orientedCompletionLift hd hreg hf hfd).toRingHom.comp (algebraMap A (OrientedCompletion p d)) =
      f :=
  RingHom.ext (orientedCompletionLift_algebraMap hd hreg hf hfd)

variable {hd hreg} in
/-- Two maps of prisms out of `(Â, (d))` that agree on `A` are equal. The target `B` need not be
Hausdorff. -/
@[ext]
theorem orientedCompletion_hom_ext {g g' : Hom (orientedCompletion hd hreg) Q}
    (h : g.toRingHom.comp (algebraMap A (OrientedCompletion p d)) =
      g'.toRingHom.comp (algebraMap A (OrientedCompletion p d))) : g = g' := by
  set f := g.toRingHom.comp (algebraMap A (OrientedCompletion p d))
  have hfd : f d ∈ Q.ideal := g.map_ideal_le <| Ideal.mem_map_of_mem _ <| by
    rw [orientedCompletion_ideal]
    exact Ideal.mem_span_singleton_self _
  let _ : Algebra A B := f.toAlgebra
  let U := hreg.uniqueAlgHomAdicCompletion
    ((isDerivedComplete_map_iff (S := B)).1 (isDerivedComplete_map hfd))
  -- For the algebra structure `f.toAlgebra`, `algebraMap A B` is `f` by definition.
  have h' := (U.uniq { g.toRingHom with commutes' := fun _ ↦ rfl }).trans
    (U.uniq { g'.toRingHom with commutes' := RingHom.congr_fun h.symm }).symm
  exact Hom.ext (RingHom.ext fun x ↦ DFunLike.congr_fun h' x)

/-- **The universal property of the prism `(Â, (d))`**, as unique existence. Let `(B, J)` be a prism
and let `f : A → B` be a `δ`-map with `f d ∈ J`. There is exactly one map of prisms
`(Â, (d)) → (B, J)` extending `f`. -/
theorem existsUnique_orientedCompletion_hom (hf : IsDeltaMap p f) (hfd : f d ∈ Q.ideal) :
    ∃! g : Hom (orientedCompletion hd hreg) Q,
      g.toRingHom.comp (algebraMap A (OrientedCompletion p d)) = f :=
  ⟨orientedCompletionLift hd hreg hf hfd, orientedCompletionLift_comp_algebraMap hd hreg hf hfd,
    fun _ hg ↦ orientedCompletion_hom_ext
      (hg.trans (orientedCompletionLift_comp_algebraMap hd hreg hf hfd).symm)⟩

end OrientedCompletion

section Universal

variable (p) [Fact p.Prime]

/-- The underlying `δ`-ring of the universal oriented prism: the `(p, d)`-adic completion of the
universal `δ`-ring with a distinguished element `d`. -/
abbrev UniversalOrientedRing : Type :=
  OrientedCompletion p (universalDistinguished p)

/-- **The universal oriented prism** (Bhatt and Scholze, Example 3.4). -/
def universalOriented : Prism p (UniversalOrientedRing p) :=
  orientedCompletion (isDistinguished_universalDistinguished p)
    (isWeaklyRegular_natCast_universalDistinguished p)

/-- The universal oriented prism is the prism `(Â, (d))` for the universal `δ`-ring with a
distinguished element `d`. This makes the results on `TauCeti.Prism.orientedCompletion` available
for it. -/
theorem universalOriented_def : universalOriented p =
    orientedCompletion (isDistinguished_universalDistinguished p)
      (isWeaklyRegular_natCast_universalDistinguished p) :=
  (rfl)

@[simp]
theorem universalOriented_ideal : (universalOriented p).ideal =
    Ideal.span {algebraMap _ (UniversalOrientedRing p) (universalDistinguished p)} :=
  orientedCompletion_ideal _ _

/-- The orientation `d` of the universal oriented prism. -/
def Orientation.universalOriented : Orientation (universalOriented p) :=
  Orientation.orientedCompletion _ _

/-- The orientation of the universal oriented prism is the orientation `d` of the prism `(Â, (d))`
to which `TauCeti.Prism.universalOriented_def` identifies it. The two sides are orientations of
propositionally equal prisms, hence the heterogeneous equality. -/
theorem Orientation.universalOriented_def : HEq (Orientation.universalOriented p)
    (Orientation.orientedCompletion (isDistinguished_universalDistinguished p)
      (isWeaklyRegular_natCast_universalDistinguished p)) :=
  (HEq.rfl)

@[simp]
theorem Orientation.universalOriented_gen : (Orientation.universalOriented p).gen =
    algebraMap _ (UniversalOrientedRing p) (universalDistinguished p) :=
  Orientation.orientedCompletion_gen _ _

/-- The universal oriented prism is orientable: this forgets the generator. -/
theorem isOrientable_universalOriented : (universalOriented p).IsOrientable :=
  (Orientation.universalOriented p).isOrientable

/-- The universal oriented prism is transversal: its quotient by `d` has no `p`-torsion. -/
theorem isTransversal_universalOriented : (universalOriented p).IsTransversal :=
  isTransversal_orientedCompletion _ _

/-- For the universal oriented prism `(Â, (d))`, the map `Â ⧸ (p, d) → Â ⧸ (p, d ^ p)` induced by
the Frobenius lift is faithfully flat (Bhatt and Scholze, Example 3.4). By
`TauCeti.DeltaRing.quotientMap_frobenius_eq_frobeniusQuot` it is `Ideal.frobeniusQuot`, that is,
`x ↦ x ^ p`. -/
theorem faithfullyFlat_quotientMap_frobenius_universalOriented :
    (Ideal.quotientMap _ (frobenius p (UniversalOrientedRing p))
      (span_natCast_pair_le_comap_frobenius
        (Orientation.universalOriented p).gen)).FaithfullyFlat := by
  rw! [Orientation.universalOriented_gen]
  exact OrientedCompletion.faithfullyFlat_quotientMap_frobenius
    (flat_frobenius_universalDistinguishedRing p)

variable {p} {B : Type*} [CommRing B] [DeltaRing p B] {Q : Prism p B}

/-- **The universal property of the universal oriented prism** (Bhatt and Scholze, Example 3.4):
the map of prisms to a prism `Q` with an orientation `e` sending the universal generator to `e`
(`universalOrientedLift_gen`). It is unique by `universalOriented_hom_ext`. -/
def universalOrientedLift (e : Orientation Q) : Hom (universalOriented p) Q :=
  -- `universalOriented p` is `orientedCompletion` of the universal distinguished element.
  orientedCompletionLift (isDistinguished_universalDistinguished p)
    (isWeaklyRegular_natCast_universalDistinguished p)
    (UniversalDistinguishedRing.lift p B ⟨e.gen, e.isDistinguished⟩).property
    (by rw [UniversalDistinguishedRing.lift_apply_universalDistinguished]; exact e.gen_mem)

/-- The map of prisms `universalOrientedLift e` sends the universal generator to `e`, stated for the
simp normal form `algebraMap _ _ (universalDistinguished p)` of the generator. -/
@[simp]
theorem universalOrientedLift_algebraMap_universalDistinguished (e : Orientation Q) :
    universalOrientedLift e (algebraMap _ (UniversalOrientedRing p) (universalDistinguished p)) =
      e.gen :=
  (orientedCompletionLift_algebraMap (isDistinguished_universalDistinguished p)
    (isWeaklyRegular_natCast_universalDistinguished p) _ _ _).trans
    (UniversalDistinguishedRing.lift_apply_universalDistinguished _)

/-- The map of prisms `universalOrientedLift e` sends the universal generator to `e`. -/
theorem universalOrientedLift_gen (e : Orientation Q) :
    universalOrientedLift e (Orientation.universalOriented p).gen = e.gen := by
  rw [Orientation.universalOriented_gen, universalOrientedLift_algebraMap_universalDistinguished]

/-- Two maps of prisms out of the universal oriented prism that agree on the universal generator are
equal. -/
@[ext]
theorem universalOriented_hom_ext {g g' : Hom (universalOriented p) Q}
    (h : g (Orientation.universalOriented p).gen = g' (Orientation.universalOriented p).gen) :
    g = g' := by
  rw [Orientation.universalOriented_gen] at h
  exact orientedCompletion_hom_ext <| UniversalDistinguishedRing.isDeltaMap_ext
    (g.isDeltaMap.comp (OrientedCompletion.isDeltaMap_algebraMap p _))
    (g'.isDeltaMap.comp (OrientedCompletion.isDeltaMap_algebraMap p _)) h

/-- **The universal property of the universal oriented prism**, as unique existence (Bhatt and
Scholze, Example 3.4): for every prism `Q` with an orientation `e` there is exactly one map of
prisms to `Q` sending the universal generator to `e`. -/
theorem existsUnique_universalOriented_hom (e : Orientation Q) :
    ∃! g : Hom (universalOriented p) Q, g (Orientation.universalOriented p).gen = e.gen :=
  ⟨universalOrientedLift e, universalOrientedLift_gen e,
    fun _ hg ↦ universalOriented_hom_ext (hg.trans (universalOrientedLift_gen e).symm)⟩

end Universal

end Prism

end TauCeti
