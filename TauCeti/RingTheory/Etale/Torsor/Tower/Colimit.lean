/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Etale.IndEtale
public import TauCeti.RingTheory.Etale.Torsor.Tower.Basic

import Mathlib.Data.Fintype.Order
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.Algebra.Category.CommAlgCat.DirectLimit
import TauCeti.Algebra.Colimit.Ring.Ideal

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
  `P → A_∞` (`TauCeti.IsFiniteEtaleSplit.nonempty_algHom`). Since `P` is of finite type and the maps
  `A_i → A_∞` are injective, this map factors through some level `A_i`
  (`TauCeti.FiniteEtaleTorsorTower.exists_eq_comp_of_finiteType`), and `S` stays totally
  split over the `P`-algebra `A_i`.
* `A_∞` is a faithfully flat `A`-algebra
  (`TauCeti.FiniteEtaleTorsorTower.faithfullyFlat_colim`). The levels are faithfully flat and the
  maps `A_i → A_∞` are injective, so a relation `∑ aₖ xₖ = 0` with coefficients in `A` already
  holds at a level, where it is trivial by the equational criterion for flatness, and an ideal
  `I` of `A` with `I A_∞ = A_∞` already satisfies `I A_i = A_i` at some level, so `I = A`.
* When the index set and the levels live in the universe of `A`, `A_∞` is an ind-étale
  `A`-algebra (`TauCeti.FiniteEtaleTorsorTower.indEtale_colim`): it is the colimit of the directed
  diagram of the finite étale algebras `A_i` in `CommAlgCat A`.

Geometrically, `Spec A_∞ → Spec A` is a pro-finite étale cover which is surjective and flat, and
every finite étale cover of `Spec A` becomes a finite disjoint union of clopen subschemes of the
base after pullback to a finite stage of the tower.

## Main results

* `TauCeti.FiniteEtaleTorsorTower.exists_eq_comp_of_finiteType`: an `A`-algebra map from an
  `A`-algebra of finite type into `A_∞` factors through some level.
* `TauCeti.FiniteEtaleTorsorTower.exists_level_totallySplit`: every finite étale `A`-algebra
  becomes totally split over some level.
* `TauCeti.FiniteEtaleTorsorTower.faithfullyFlat_colim`: `A_∞` is faithfully flat over `A`.
* `TauCeti.FiniteEtaleTorsorTower.indEtale_colim`: `A_∞` is ind-étale over `A`.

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

section Splitting

/-- **Maps from algebras of finite type into the colimit factor through a level.** An `A`-algebra
map from an `A`-algebra of finite type into the colimit `A_∞` of a finite étale torsor tower is the
composite of an `A`-algebra map into some level `A_i` with the map `A_i → A_∞`. -/
theorem exists_eq_comp_of_finiteType {P : Type*} [Semiring P] [_root_.Algebra A P]
    [_root_.Algebra.FiniteType A P] (φ : P →ₐ[A] T.colim) :
    ∃ i, ∃ ψ : P →ₐ[A] T.level i, φ = (T.toColimAlgHom i).comp ψ := by
  -- The images of finitely many generators of `P` come from a common level `i`.
  obtain ⟨s, hs⟩ := _root_.Algebra.FiniteType.out (R := A) (A := P)
  choose j y hy using fun x : s ↦ T.exists_toColim (φ x)
  obtain ⟨i, hi⟩ := Finite.exists_le j
  have hrange : φ.range ≤ (T.toColimAlgHom i).range := by
    rw [← Algebra.map_top, ← hs, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨T.transition (hi ⟨x, hx⟩) (y ⟨x, hx⟩), by simp [hy]⟩
  -- As `A_i → A_∞` is injective, `φ` lifts along it.
  have hinj : Function.Injective (T.toColimAlgHom i) := fun a b hab ↦
    T.toColim_injective i (by simpa only [toColimAlgHom_apply] using hab)
  let e := AlgEquiv.ofInjective (T.toColimAlgHom i) hinj
  refine ⟨i, e.symm.toAlgHom.comp (φ.codRestrict _ fun x ↦ hrange ⟨x, rfl⟩),
    AlgHom.ext fun x ↦ ?_⟩
  have hx := congrArg Subtype.val (e.apply_symm_apply ⟨φ x, hrange ⟨x, rfl⟩⟩)
  rw [AlgEquiv.ofInjective_apply] at hx
  exact hx.symm

/-- **Every finite étale algebra is totally split at some level.** For a finite étale torsor tower
over `A` and a finite étale `A`-algebra `S`, there is a level `A_i` such that `A_i ⊗[A] S` is
totally split over `A_i`. -/
theorem exists_level_totallySplit (S : Type*) [CommRing S] [_root_.Algebra A S]
    [_root_.Algebra.Etale A S] [Module.Finite A S] :
    ∃ i, Algebra.IsTotallySplit (T.level i) (T.level i ⊗[A] S) := by
  -- `S` becomes totally split over a finite étale torsor `P`, which maps to the split ring `A_∞`.
  obtain ⟨G, _, _, P, _, _, _, _, hP, hS⟩ := Algebra.exists_isFiniteEtaleTorsor_isTotallySplit A S
  have := hP.etale
  have := hP.finite
  have := hP.faithfullyFlat
  obtain ⟨φ⟩ := IsFiniteEtaleSplit.nonempty_algHom (R := A) T.colim P
  -- The map `P → A_∞` factors through some level `A_i`, over which `S` then stays totally split.
  obtain ⟨i, ψ, -⟩ := T.exists_eq_comp_of_finiteType φ
  let := ψ.toAlgebra
  have : IsScalarTower A P (T.level i) := .of_algHom ψ
  exact ⟨i, hS.tensorProduct_of_isScalarTower⟩

end Splitting

section FaithfullyFlat

/-- The levels of a finite étale torsor tower are faithfully flat over the base. -/
private theorem faithfullyFlat_level (i : T.ι) : Module.FaithfullyFlat A (T.level i) :=
  Algebra.IsFiniteEtaleTorsor.faithfullyFlat (G := T.G i)

/-- The colimit of a finite étale torsor tower is flat over the base: a relation with coefficients
in `A` among finitely many elements of `A_∞` already holds at a level, which is flat. -/
private theorem flat_colim : Module.Flat A T.colim := by
  refine Module.Flat.of_forall_isTrivialRelation fun {l f x} hfx ↦ ?_
  -- Lift the finitely many elements `x k` to a common level `i`.
  choose j y hy using fun k ↦ T.exists_toColim (x k)
  obtain ⟨i, hi⟩ := Finite.exists_le j
  let z k := T.transition (hi k) (y k)
  have hz (k : Fin l) : T.toColimAlgHom i (z k) = x k := by
    rw [toColimAlgHom_apply, toColim_transition, hy]
  -- The relation holds at level `i`, since `A_i → A_∞` is injective, and is trivial there.
  have hrel : ∑ k, f k • z k = 0 := T.toColim_injective i <| by
    rw [map_zero, ← toColimAlgHom_apply, map_sum]
    simpa only [map_smul, hz] using hfx
  have := T.faithfullyFlat_level i
  obtain ⟨n, a, w, hw, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel
  refine ⟨n, a, fun m ↦ T.toColimAlgHom i (w m), fun k ↦ ?_, ha⟩
  rw [← hz, hw, map_sum]
  simp only [map_smul]

/-- **The colimit of a finite étale torsor tower is faithfully flat over the base.** The levels
are faithfully flat over `A` and the maps from the levels to `A_∞` are injective. -/
instance faithfullyFlat_colim : Module.FaithfullyFlat A T.colim := by
  refine (Module.FaithfullyFlat.iff_flat_and_ideal_smul_eq_top A T.colim).mpr
    ⟨T.flat_colim, fun I hI ↦ ?_⟩
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_eq_top_iff] at hI
  -- The extension of `I` to `A_∞` is the colimit of its extensions `I A_i` to the levels.
  let J (i : T.ι) : Ideal (T.level i) := I.map (algebraMap A (T.level i))
  have hJ (i j : T.ι) (hij : i ≤ j) : J i ≤ (J j).comap (T.transition hij : _ →+* _) := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]
    exact le_of_eq (congrArg (I.map ·) (T.transition hij).comp_algebraMap)
  have hmap (i : T.ι) : (J i).map (T.toColim i) = I.map (algebraMap A T.colim) := by
    rw [Ideal.map_map]
    exact congrArg (I.map ·) (RingHom.ext fun a ↦ (T.algebraMap_colim_apply i a).symm)
  have hI' : T.toColim (Classical.arbitrary T.ι) 1 ∈ ⨆ i, (J i).map (T.toColim i) := by
    simp [hmap, hI]
  -- So `1` lies in `I A_j` for some level `j`, and `I = A` as `A_j` is faithfully flat over `A`.
  -- The ideal lemma takes ring homomorphisms as transition maps; forgetting the transition maps
  -- to ring homomorphisms does not change the underlying functions.
  have : DirectedSystem T.level fun _ _ h ↦ ⇑(T.transition h : T.level _ →+* T.level _) :=
    T.directedSystem
  simp only [toColim_def] at hI'
  obtain ⟨j, _, hj⟩ := (TauCeti.Ring.DirectLimit.of_mem_iSup_map_of_iff hJ).mp hI'
  have := T.faithfullyFlat_level j
  rw [map_one, ← Ideal.eq_top_iff_one] at hj
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := T.level j) I]
  exact (congrArg (Ideal.comap _) hj).trans Ideal.comap_top

end FaithfullyFlat

section IndEtale

variable (T : FiniteEtaleTorsorTower.{u, u, w₁, u} A)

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
