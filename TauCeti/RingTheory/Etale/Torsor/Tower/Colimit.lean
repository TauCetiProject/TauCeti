/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import TauCeti.RingTheory.Etale.IndEtale
public import TauCeti.RingTheory.Etale.Torsor.Tower.Basic

import TauCeti.Algebra.Category.CommAlgCat.DirectLimit
import TauCeti.Algebra.Colimit.FinitePresentation
import TauCeti.RingTheory.Etale.Torsor.GeometricFiber
import TauCeti.RingTheory.Etale.Torsor.Splitting
import TauCeti.RingTheory.Etale.Weakly.Frobenius
import TauCeti.RingTheory.Flat.FaithfullyFlat.Colimit
import TauCeti.RingTheory.IntegralClosure.DirectLimit

/-!
# The colimit of a finite étale torsor tower over its base

Let `T` be a finite étale torsor tower over a commutative ring `A`
(`TauCeti.FiniteEtaleTorsorTower`), with levels `A_i` and colimit `A_∞ = colim_i A_i`. This file
describes `A_∞` as an `A`-algebra.

* Every finite étale `A`-algebra `S` becomes totally split over some level `A_i`
  (`TauCeti.FiniteEtaleTorsorTower.exists_level_totallySplit`). By definition, `S` becomes totally
  split over `A_∞`; the point is that this already happens at a finite level. Choose a finite étale
  torsor `P` over which `S` becomes totally split
  (`TauCeti.Algebra.exists_isFiniteEtaleTorsor_isTotallySplit`). As `P` is faithfully flat and
  finite étale over `A` and `A_∞` has no nonsplit finite étale covers, there is an `A`-algebra map
  `P → A_∞` (`TauCeti.Algebra.IsFiniteEtaleTorsor.nonempty_algHom`). Since `P` is of finite type
  and the transition maps are injective, this map factors through some level `A_i`
  (`TauCeti.FiniteEtaleTorsorTower.exists_eq_comp_of_finiteType`, an instance of
  `TauCeti.DirectLimit.Algebra.exists_eq_comp_of_finiteType`), and `S` stays totally split over
  the `P`-algebra `A_i`.
* `A_∞` is a faithfully flat `A`-algebra
  (`TauCeti.FiniteEtaleTorsorTower.faithfullyFlat_colim`), as a directed colimit of the
  faithfully flat levels (`TauCeti.Module.FaithfullyFlat.directLimit`).
* When the index set and the levels live in the universe of `A`, `A_∞` is an ind-étale
  `A`-algebra (`TauCeti.FiniteEtaleTorsorTower.indEtale_colim`): it is the colimit of the directed
  diagram of the finite étale algebras `A_i` in `CommAlgCat A`.
* `A_∞` is the directed union of the images of the levels, which are faithfully flat finite étale
  subalgebras (`TauCeti.FiniteEtaleTorsorTower.exists_subalgebra_of_finite`). So if `p = 0` in `A`
  and `A` is perfect, then `A_∞` is perfect
  (`TauCeti.FiniteEtaleTorsorTower.perfectRing_colim`).

* The images in `A_∞` of subrings of the levels that are compatible with the transition maps have
  a directed union (`TauCeti.FiniteEtaleTorsorTower.mem_iSup_map_toColim`), which is integrally
  closed in `A_∞` if each subring is integrally closed in its level
  (`TauCeti.FiniteEtaleTorsorTower.isIntegrallyClosedIn_iSup_map_toColim`).

Geometrically, `Spec A_∞ → Spec A` is a pro-finite étale cover which is surjective and flat, and
every finite étale cover of `Spec A` becomes a finite disjoint union of clopen subschemes of the
base after pullback to a finite stage of the tower.

## Main results

* `TauCeti.FiniteEtaleTorsorTower.exists_eq_comp_of_finiteType`: an `A`-algebra map from an
  `A`-algebra of finite type into `A_∞` factors through some level.
* `TauCeti.FiniteEtaleTorsorTower.exists_level_totallySplit`: every finite étale `A`-algebra
  becomes totally split over some level.
* `TauCeti.FiniteEtaleTorsorTower.faithfullyFlat_colim`: `A_∞` is faithfully flat over `A`.
* `TauCeti.FiniteEtaleTorsorTower.exists_subalgebra_of_finite`: a finite subset of `A_∞` lies in a
  faithfully flat finite étale subalgebra.
* `TauCeti.FiniteEtaleTorsorTower.perfectRing_colim`: `A_∞` is perfect if `A` is
  perfect and `p = 0` in `A`.
* `TauCeti.FiniteEtaleTorsorTower.indEtale_colim`: `A_∞` is ind-étale over `A`.
* `TauCeti.FiniteEtaleTorsorTower.mem_iSup_map_toColim`: membership in the union of the images of
  compatible subrings of the levels.
* `TauCeti.FiniteEtaleTorsorTower.isIntegrallyClosedIn_iSup_map_toColim`: the union of compatible
  integrally closed subrings is integrally closed in `A_∞`.

## References

* P. Scholze, *Étale cohomology of diamonds*, §15, proof of Lemma 15.3.
* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Lecture 10, proof of
  Lemma 10.1.6.
-/

public section

universe u v w₁ w₂

open TensorProduct

namespace TauCeti.FiniteEtaleTorsorTower

variable {A : Type u} [CommRing A] (T : FiniteEtaleTorsorTower.{u, v, w₁, w₂} A)

section DirectLimit

/-- The colimit of a finite étale torsor tower is the generic directed colimit of its levels as
`A`-algebras, along the `A`-algebra transition maps. -/
private noncomputable def colimAlgEquiv :
    T.colim ≃ₐ[A] _root_.DirectLimit T.level fun _ _ h ↦ T.transition h :=
  .ofCommutes (TauCeti.Ring.DirectLimit.ringEquivOfEq (G := T.level)
      (f := fun _ _ h ↦ T.transition h) (F := fun _ _ h ↦ T.transition h) fun _ _ _ _ ↦ rfl)
    fun a ↦ by
      rw [T.algebraMap_colim_apply (Classical.arbitrary T.ι), toColim_def,
        TauCeti.Ring.DirectLimit.ringEquivOfEq_of]
      exact (_root_.DirectLimit.Algebra.of _ _ _).commutes a

/-- The comparison `colimAlgEquiv` carries the map from a level to `A_∞` to the canonical map
into the generic directed colimit. -/
private theorem colimAlgEquiv_toColim (i : T.ι) (a : T.level i) :
    T.colimAlgEquiv (T.toColim i a) = _root_.DirectLimit.Algebra.of _ _ i a := by
  rw [toColim_def]
  exact TauCeti.Ring.DirectLimit.ringEquivOfEq_of _ _

end DirectLimit

section Subrings

/-- An element of `A_∞` lies in the union of the images of a compatible family of subrings of the
levels if and only if it is the image of an element of the subring at some level. -/
theorem mem_iSup_map_toColim {S : ∀ i, Subring (T.level i)}
    (hS : ∀ ⦃i j⦄ (h : i ≤ j), ∀ a ∈ S i, T.transition h a ∈ S j) {x : T.colim} :
    x ∈ ⨆ i, (S i).map (T.toColim i) ↔ ∃ i, ∃ a ∈ S i, T.toColim i a = x := by
  refine (Subring.mem_iSup_of_directed ?_).trans (by simp only [Subring.mem_map])
  refine directed_of_isDirected_le fun i j h ↦ ?_
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨_, hS h a ha, T.toColim_transition h a⟩

/-- The union of the images of a compatible family of integrally closed subrings of the levels is
integrally closed in the colimit. -/
theorem isIntegrallyClosedIn_iSup_map_toColim {S : ∀ i, Subring (T.level i)}
    [∀ i, IsIntegrallyClosedIn (S i) (T.level i)]
    (hS : ∀ ⦃i j⦄ (h : i ≤ j), ∀ a ∈ S i, T.transition h a ∈ S j) :
    IsIntegrallyClosedIn (⨆ i, (S i).map (T.toColim i) : Subring T.colim) T.colim :=
  TauCeti.DirectLimit.isIntegrallyClosedIn (t := fun _ _ h ↦ (T.transition h).toRingHom)
    (fun _ _ h a ↦ T.toColim_transition h a) T.exists_toColim
    (fun i _ _ hab ↦ ⟨i, le_rfl, congrArg _ (T.toColim_injective i hab)⟩) S
    (fun _ _ h ↦ hS h) (fun i a ha ↦ (T.mem_iSup_map_toColim hS).mpr ⟨i, a, ha, rfl⟩)
    fun _ hx ↦ (T.mem_iSup_map_toColim hS).mp hx

end Subrings

section Splitting

/-- **Maps from algebras of finite type into the colimit factor through a level.** An `A`-algebra
map from an `A`-algebra of finite type into the colimit `A_∞` of a finite étale torsor tower is the
composite of an `A`-algebra map into some level `A_i` with the map `A_i → A_∞`. -/
theorem exists_eq_comp_of_finiteType {P : Type*} [Semiring P] [_root_.Algebra A P]
    [_root_.Algebra.FiniteType A P] (φ : P →ₐ[A] T.colim) :
    ∃ i, ∃ ψ : P →ₐ[A] T.level i, φ = (T.toColimAlgHom i).comp ψ := by
  obtain ⟨i, ψ, hψ⟩ := TauCeti.DirectLimit.Algebra.exists_eq_comp_of_finiteType
    (fun _ _ h ↦ T.transition_injective h) (T.colimAlgEquiv.toAlgHom.comp φ)
  refine ⟨i, ψ, AlgHom.ext fun x ↦ T.colimAlgEquiv.injective ?_⟩
  simpa [colimAlgEquiv_toColim] using congr($hψ x)

/-- **Every finite étale algebra is totally split at some level.** For a finite étale torsor tower
over `A` and a finite étale `A`-algebra `S`, there is a level `A_i` such that `A_i ⊗[A] S` is
totally split over `A_i`. -/
theorem exists_level_totallySplit (S : Type*) [CommRing S] [_root_.Algebra A S]
    [_root_.Algebra.Etale A S] [Module.Finite A S] :
    ∃ i, Algebra.IsTotallySplit (T.level i) (T.level i ⊗[A] S) := by
  -- `S` becomes totally split over a finite étale torsor `P`, which maps to the split ring `A_∞`.
  obtain ⟨G, _, _, P, _, _, _, _, hP, hS⟩ := Algebra.exists_isFiniteEtaleTorsor_isTotallySplit A S
  obtain ⟨φ⟩ := Algebra.IsFiniteEtaleTorsor.nonempty_algHom G (R := A) (A := P) T.colim
  -- The map `P → A_∞` factors through some level `A_i`, over which `S` then stays totally split.
  have := hP.finite
  obtain ⟨i, ψ, -⟩ := T.exists_eq_comp_of_finiteType φ
  exact ⟨i, hS.tensorProduct_of_algHom ψ⟩

end Splitting

section FaithfullyFlat

/-- The levels of a finite étale torsor tower are faithfully flat over the base. -/
private theorem faithfullyFlat_level (i : T.ι) : Module.FaithfullyFlat A (T.level i) :=
  Algebra.IsFiniteEtaleTorsor.faithfullyFlat (G := T.G i)

/-- **The colimit of a finite étale torsor tower is faithfully flat over the base**, as a directed
colimit of the faithfully flat levels. -/
instance faithfullyFlat_colim : Module.FaithfullyFlat A T.colim :=
  have := T.faithfullyFlat_level
  have := TauCeti.Module.FaithfullyFlat.directLimit T.level fun _ _ h ↦ T.transition h
  .of_linearEquiv A _ T.colimAlgEquiv.toLinearEquiv

end FaithfullyFlat

section Subalgebra

/-- **The colimit of a finite étale torsor tower is a union of finite étale subalgebras.** Every
finite subset of `A_∞` lies in an `A`-subalgebra which is finite étale and faithfully flat over
`A`, namely in the image of some level. -/
theorem exists_subalgebra_of_finite {s : Set T.colim} (hs : s.Finite) :
    ∃ B : Subalgebra A T.colim, s ⊆ B ∧ _root_.Algebra.Etale A B ∧ Module.Finite A B ∧
      Module.FaithfullyFlat A B := by
  -- the images of the levels increase with the level, so one of them contains `s`
  have hmono : Monotone fun i ↦ ((T.toColimAlgHom i).range : Set T.colim) := fun i j h ↦ by
    simpa only [← T.toColimAlgHom_comp_transition h] using
      SetLike.coe_subset_coe.2 (AlgHom.range_comp_le_range (T.transition h) (T.toColimAlgHom j))
  lift s to Finset T.colim using hs
  obtain ⟨i, hi⟩ := hmono.directed_le.exists_mem_subset_of_finset_subset_biUnion
    (s := s) fun x _ ↦ by
      obtain ⟨i, a, rfl⟩ := T.exists_toColim x
      exact Set.mem_iUnion.2 ⟨i, a, T.toColimAlgHom_apply i a⟩
  let e : T.level i ≃ₐ[A] (T.toColimAlgHom i).range :=
    .ofInjective _ <| by simpa [Function.Injective] using T.toColim_injective i
  have := Algebra.IsFiniteEtaleTorsor.etale (G := T.G i) (A := A) (B := T.level i)
  have := Algebra.IsFiniteEtaleTorsor.finite (G := T.G i) (A := A) (B := T.level i)
  have := T.faithfullyFlat_level i
  exact ⟨_, hi, .of_equiv e, .equiv e.toLinearEquiv, .of_linearEquiv A _ e.symm.toLinearEquiv⟩

/-- **The colimit of a finite étale torsor tower over a perfect ring in which `p = 0` is perfect**,
as a union of étale subalgebras. -/
theorem perfectRing_colim (p : ℕ) [Fact p.Prime] (hA : (p : A) = 0) [PerfectRing A p] :
    PerfectRing T.colim p := by
  refine ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨B, hB, _, -⟩ := T.exists_subalgebra_of_finite (Set.toFinite {x, y})
    have := Algebra.WeaklyEtale.perfectRing A B p hA
    exact congr(($((PerfectRing.bijective_frobenius (R := B) (p := p)).1
      (a₁ := ⟨x, hB (by simp)⟩) (a₂ := ⟨y, hB (by simp)⟩) (Subtype.ext hxy)) : T.colim))
  · obtain ⟨B, hB, _, -⟩ := T.exists_subalgebra_of_finite (Set.finite_singleton x)
    have := Algebra.WeaklyEtale.perfectRing A B p hA
    obtain ⟨y, hy⟩ := (PerfectRing.bijective_frobenius (R := B) (p := p)).2 ⟨x, hB rfl⟩
    exact ⟨y, congr(($hy : T.colim))⟩

end Subalgebra

section IndEtale

variable (T : FiniteEtaleTorsorTower.{u, u, w₁, u} A)

/-- **The colimit of a finite étale torsor tower is ind-étale over the base**, as the colimit of
the directed diagram of its finite étale levels in `CommAlgCat A`. The index set and the levels
are required to lie in the universe of `A`, as `TauCeti.Algebra.IndEtale` asks of a small filtered
colimit. -/
instance indEtale_colim : Algebra.IndEtale A T.colim :=
  Algebra.IndEtale.of_isColimit
    (D := TauCeti.CommAlgCat.directLimitDiagram.{u, u} T.level fun _ _ h ↦ T.transition h)
    (fun i ↦ Algebra.IsFiniteEtaleTorsor.etale (G := T.G i))
    (TauCeti.CommAlgCat.directLimitIsColimit.{u, u} T.level fun _ _ h ↦ T.transition h)
    T.colimAlgEquiv.symm

end IndEtale

end TauCeti.FiniteEtaleTorsorTower
