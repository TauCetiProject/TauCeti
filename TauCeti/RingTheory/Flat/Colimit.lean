/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.RingHom.Flat
public import TauCeti.Algebra.Colimit.Ring.Iterate
import Mathlib.Algebra.Category.Ring.FilteredColimits
import TauCeti.Algebra.Colimit.CommonStage
import TauCeti.Algebra.Colimit.DirectLimit
import TauCeti.CategoryTheory.Limits.ConcreteCategory.Basic
import TauCeti.RingTheory.RingHom.Flat

/-!
# Filtered colimits and flatness

A small filtered colimit of flat modules is flat (Stacks, Lemma 10.39.3 (05UU)). The proof uses
the equational criterion for flatness: a relation `∑ fᵢ xᵢ = 0` in the colimit comes from a
relation at some stage, because finitely many elements and the vanishing of one element are
witnessed at a common stage of a filtered diagram. Flatness of that stage makes the relation
trivial there, and the trivialization maps to the colimit.

The same criterion applies when the base ring, rather than the module, is a filtered colimit
`B = colim Bⱼ` of commutative rings: a `B`-module `C` is flat as soon as it is flat over every
`Bⱼ`. A relation `∑ bᵢ xᵢ = 0` in `C` has its finitely many coefficients `bᵢ` at a common stage
`Bⱼ`, where it is trivial, and the trivialization maps to `B`.

Dually, a filtered colimit `colim Cⱼ` of commutative `R`-algebras is flat over `R` as soon as every
`Cⱼ` is: a relation `∑ rᵢ xᵢ = 0` with coefficients in `R` holds at some stage `Cⱼ`, where it is
trivial. The same argument shows that the algebraic `DirectLimit` of a directed system of flat
`R`-algebras, whose stages may be noncommutative and live in any universe, is flat over `R`.

Finally, source and target may vary together: a map of direct limits `colim Aᵢ → colim Bᵢ` that is
induced by compatible flat ring maps `Aᵢ → Bᵢ` is flat. The transition maps need not be flat, so
`Bⱼ` need not be flat over `Aᵢ` for `i < j`, and the results for a fixed base apply only after
replacing every `Bᵢ` by its base change to `colim Aⱼ`. The equational criterion applies directly:
a relation in `colim Bᵢ` with coefficients in `colim Aᵢ` comes from a relation at some stage, which
is trivial there. An example is the map that a flat ring map `g : R → S` induces on the colimits of
`R → R → ⋯` and `S → S → ⋯` along endomorphisms which `g` intertwines.

## Main results

* `Module.Flat.of_isColimit`: the point of a colimit cocone of a small filtered diagram of flat
  modules is flat.
* `RingHom.Flat.of_isColimit`: a ring homomorphism out of the point of a colimit cocone of a small
  filtered diagram of commutative rings is flat if its composite with every leg is flat.
* `RingHom.Flat.of_isColimit_codomain`: a ring homomorphism into the point of a colimit cocone of a
  small filtered diagram of commutative rings is flat if it is induced by compatible flat ring
  homomorphisms into the stages.
* `TauCeti.Module.Flat.directLimit`: the direct limit of a nonempty directed system of flat
  `R`-algebras is flat over `R`.
* `RingHom.Flat.directLimit_map`: a ring homomorphism between direct limits is flat if it is induced
  by compatible flat ring homomorphisms between the stages.
* `RingHom.IterateColimit.map_flat`: the map of iterate colimits induced by a flat ring homomorphism
  is flat.

## References

* [Stacks Project, Tag 05UU](https://stacks.math.columbia.edu/tag/05UU)
-/

public section

open CategoryTheory Limits

universe u

namespace Module.Flat

variable {R : Type u} [CommRing R]

/-- A small filtered colimit of flat modules is flat. -/
@[stacks 05UU]
theorem of_isColimit {J : Type u} [SmallCategory J] [IsFiltered J] {F : J ⥤ ModuleCat.{u} R}
    [∀ j, Module.Flat R (F.obj j)] {c : Cocone F} (hc : IsColimit c) : Module.Flat R c.pt := by
  refine of_forall_isTrivialRelation fun {l f x} hfx => ?_
  -- The finitely many elements `x i` come from a common stage `k`.
  obtain ⟨k, y', hy'⟩ := Concrete.isColimit_exists_rep_fin F hc x
  -- The relation holds at stage `k` up to an element dying in the colimit, so it holds at a
  -- later stage `m`.
  have h0 : c.ι.app k (∑ i, f i • y' i) = c.ι.app k 0 := by
    simp only [map_sum, map_smul, map_zero, hy', hfx]
  obtain ⟨m, g, g', hg⟩ := Concrete.isColimit_exists_of_rep_eq F hc _ _ h0
  have hrel : ∑ i, f i • F.map g (y' i) = 0 := by
    simpa only [map_sum, map_smul, map_zero] using hg
  -- Flatness of the stage `m` trivializes the relation, and the trivialization maps to the
  -- colimit.
  obtain ⟨n, a, z, hz, ha⟩ := isTrivialRelation_of_sum_smul_eq_zero hrel
  refine ⟨n, a, fun t => c.ι.app m (z t), fun i => ?_, ha⟩
  have hi := congrArg (c.ι.app m) (hz i)
  simp only [map_sum, map_smul] at hi
  rw [← hi, ← hy' i, ← c.w g, ConcreteCategory.comp_apply]

end Module.Flat

namespace RingHom.Flat

/-- Let `c` be a colimit cocone of a small filtered diagram of commutative rings. A ring
homomorphism out of its point is flat as soon as its composite with every leg is flat. -/
theorem of_isColimit {J : Type u} [SmallCategory J] [IsFiltered J] {F : J ⥤ CommRingCat.{u}}
    {c : Cocone F} (hc : IsColimit c) {C : Type*} [CommRing C] (g : c.pt →+* C)
    (hg : ∀ j, (g.comp (c.ι.app j).hom).Flat) : g.Flat := by
  algebraize [g]
  refine Module.Flat.of_forall_isTrivialRelation fun {l f x} hfx => ?_
  -- The finitely many coefficients `f i` come from a common stage `k`.
  obtain ⟨k, y', hy'⟩ := Concrete.isColimit_exists_rep_fin F hc f
  -- Over the stage `k`, the relation has coefficients `y' i`, and flatness trivializes it.
  let := (g.comp (c.ι.app k).hom).toAlgebra
  have : Module.Flat (F.obj k) C := hg k
  have hrel : ∑ i, y' i • x i = 0 := by
    simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra, hy'] using hfx
  obtain ⟨n, a, z, hz, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel
  refine ⟨n, fun i t => c.ι.app k (a i t), z, fun i => ?_, fun t => ?_⟩
  · simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hz i
  · simpa [hy'] using congrArg (c.ι.app k) (ha t)

/-- Let `c` be a colimit cocone of a small filtered diagram `F` of commutative rings, and let
`ψ j : R →+* F.obj j` be ring homomorphisms compatible with the transition maps of `F`. If every
`ψ j` is flat, then so is the ring homomorphism `R →+* c.pt` they induce: a filtered colimit of
flat `R`-algebras is flat over `R`. -/
@[stacks 05UU]
theorem of_isColimit_codomain {J : Type u} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ CommRingCat.{u}} {c : Cocone F} (hc : IsColimit c) {R : Type*} [CommRing R]
    (g : R →+* c.pt) (ψ : ∀ j, R →+* F.obj j)
    (hψ : ∀ {j k : J} (t : j ⟶ k), (F.map t).hom.comp (ψ j) = ψ k)
    (hg : ∀ j, (c.ι.app j).hom.comp (ψ j) = g) (hflat : ∀ j, (ψ j).Flat) : g.Flat := by
  algebraize [g]
  have hι (j : J) (r : R) : c.ι.app j (ψ j r) = g r := congr($(hg j) r)
  refine Module.Flat.of_forall_isTrivialRelation fun {l f x} hfx => ?_
  -- The finitely many elements `x i` come from a common stage `k`.
  obtain ⟨k, y', hy'⟩ := Concrete.isColimit_exists_rep_fin F hc x
  -- The relation holds at stage `k` up to an element dying in the colimit, so it holds at a
  -- later stage `m`.
  have h0 : c.ι.app k (∑ i, ψ k (f i) * y' i) = c.ι.app k 0 := by
    simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra, hι, hy'] using hfx
  obtain ⟨m, t, t', ht⟩ := Concrete.isColimit_exists_of_rep_eq F hc _ _ h0
  let := (ψ m).toAlgebra
  have : Module.Flat R (F.obj m) := hflat m
  have hm (r : R) : F.map t (ψ k r) = ψ m r := congr($(hψ t) r)
  have hrel : ∑ i, f i • F.map t (y' i) = 0 := by
    simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra, hm] using ht
  -- Flatness of the stage `m` trivializes the relation, and the trivialization maps to the
  -- colimit.
  obtain ⟨n, a, z, hz, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel
  refine ⟨n, a, fun s => c.ι.app m (z s), fun i => ?_, ha⟩
  have hi := congrArg (c.ι.app m) (hz i)
  simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_sum, map_mul, hι] at hi ⊢
  rw [← hi, ← hy' i, ← c.w t, ConcreteCategory.comp_apply]

end RingHom.Flat

namespace TauCeti.Module

variable {R ι : Type*} [CommRing R] [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
  (B : ι → Type*) [∀ i, Ring (B i)] [∀ i, Algebra R (B i)]
  (f : ∀ i j, i ≤ j → B i →ₐ[R] B j) [DirectedSystem B (f · · ·)]

open _root_.DirectLimit.Algebra TauCeti.DirectLimit.Algebra in
/-- The direct limit of a nonempty directed system of flat `R`-algebras, whose stages may be
noncommutative, is flat over `R`. -/
theorem Flat.directLimit [∀ i, _root_.Module.Flat R (B i)] :
    _root_.Module.Flat R (_root_.DirectLimit B f) := by
  refine _root_.Module.Flat.of_forall_isTrivialRelation fun {l c x} hcx ↦ ?_
  -- Lift the finitely many elements `x k` to a common stage `i`.
  obtain ⟨i, y, hy⟩ := exists_lift x
  -- The relation, lifted to stage `i`, holds at some later stage `m`, where it is trivial by the
  -- equational criterion for flatness.
  obtain ⟨m, him, hm⟩ := (of_eq_zero_iff (f := f) (∑ k, c k • y k)).mp <| by
    simpa only [map_sum, map_smul, hy] using hcx
  simp only [map_sum, map_smul] at hm
  obtain ⟨n, a, w, hw, ha⟩ := _root_.Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hm
  refine ⟨n, a, fun p ↦ of B f m (w p), fun k ↦ ?_, ha⟩
  rw [← hy, ← of_f (hij := him)]
  simpa only [map_sum, map_smul] using congrArg (of B f m) (hw k)

end TauCeti.Module

namespace RingHom

section DirectLimit

variable {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι] {A B : ι → Type*}
  [∀ i, CommRing (A i)] [∀ i, CommRing (B i)] {s : ∀ i j, i ≤ j → A i →+* A j}
  {t : ∀ i j, i ≤ j → B i →+* B j} [DirectedSystem A (s · · ·)] [DirectedSystem B (t · · ·)]

open _root_.DirectLimit.Ring in
/-- **A direct limit of flat ring homomorphisms is flat.** Let `g i : A i →+* B i` be flat ring
homomorphisms that commute with the transition maps of two directed systems of commutative rings.
Then the ring homomorphism `G` that they induce on the direct limits is flat. The transition maps
need not be flat. -/
theorem Flat.directLimit_map (g : ∀ i, A i →+* B i)
    (hg : ∀ i j hij, (g j).comp (s i j hij) = (t i j hij).comp (g i)) (hflat : ∀ i, (g i).Flat)
    (G : DirectLimit A s →+* DirectLimit B t)
    (hG : ∀ i, G.comp (of A s i) = (of B t i).comp (g i)) : G.Flat := by
  have hG' (i : ι) (z : A i) : G (of A s i z) = of B t i (g i z) := congr($(hG i) z)
  have hg' {i j : ι} (hij : i ≤ j) (z : A i) : t i j hij (g i z) = g j (s i j hij z) :=
    congr($(hg i j hij) z).symm
  algebraize [G]
  refine Module.Flat.of_forall_isTrivialRelation fun {l a x} hax ↦ ?_
  simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra] at hax
  -- The coefficients `a n` and the elements `x n` of the relation come from a common stage `k`.
  obtain ⟨k, u, v, hu, hv⟩ : ∃ (k : ι) (u : Fin l → A k) (v : Fin l → B k),
      (∀ n, of A s k (u n) = a n) ∧ ∀ n, of B t k (v n) = x n := by
    classical
    obtain ⟨i, u, hu⟩ := TauCeti.DirectLimit.exists_lift (φ := (of A s ·)) (fun _ _ h ↦ of_f h)
      (fun z ↦ z.induction _ fun i y ↦ ⟨i, y, rfl⟩) (Finset.univ.image a)
    obtain ⟨j, v, hv⟩ := TauCeti.DirectLimit.exists_lift (φ := (of B t ·)) (fun _ _ h ↦ of_f h)
      (fun z ↦ z.induction _ fun i y ↦ ⟨i, y, rfl⟩) (Finset.univ.image x)
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    exact ⟨k, fun n ↦ s i k hik (u (a n)), fun n ↦ t j k hjk (v (x n)),
      fun n ↦ (of_f _ _).trans (hu _ (by simp)), fun n ↦ (of_f _ _).trans (hv _ (by simp))⟩
  -- The relation holds at some later stage `m`, where it is trivial because `g m` is flat.
  have hk : of B t k (∑ n, g k (u n) * v n) = 0 := by
    simpa only [map_sum, map_mul, ← hG', hu, hv] using hax
  rw [of_apply, DirectLimit.exists_eq_zero] at hk
  obtain ⟨m, hkm, hm⟩ := hk
  simp only [map_sum, map_mul, hg'] at hm
  obtain ⟨κ, c, y, hy, hc⟩ := (hflat m).exists_eq_sum_mul_of_sum_mul_eq_zero hm
  refine ⟨κ, fun n r ↦ of A s m (c n r), fun r ↦ of B t m (y r), fun n ↦ ?_, fun r ↦ ?_⟩
  · simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, hG', ← map_mul, ← map_sum, ← hy,
      of_f, hv]
  · simp only [← hu, ← of_f hkm, ← map_mul, ← map_sum, hc, map_zero]

end DirectLimit

/-- The map of iterate colimits induced by a flat ring homomorphism `g`, which intertwines the
endomorphisms `φ` and `ψ`, is flat. The endomorphisms need not be flat. -/
theorem IterateColimit.map_flat {R S : Type*} [CommRing R] [CommRing S] {φ : R →+* R}
    {ψ : S →+* S} {g : R →+* S} (hg : Function.Semiconj g φ ψ) (hflat : g.Flat) :
    (map φ ψ g hg).Flat := by
  refine .directLimit_map (fun _ ↦ g) (fun i j hij ↦ RingHom.ext fun x ↦ ?_) (fun _ ↦ hflat) _
    fun i ↦ RingHom.ext fun x ↦ ?_
  · simpa only [comp_apply, transition_apply] using hg.iterate_right (j - i) x
  · simpa only [comp_apply, DirectLimit.Ring.of_apply, mk_def] using map_mk g hg i x

end RingHom
