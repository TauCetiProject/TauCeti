/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Simple
public import TauCeti.Algebra.Module.ProjectiveCover.ModuleCat
public import TauCeti.Algebra.Module.ProjectiveCover.Semiperfect
public import TauCeti.CategoryTheory.Simple.Classes
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.Algebra.Category.ModuleCat.Simple
import TauCeti.RingTheory.Semisimple.Wedderburn.Jacobson

/-!
# Labelled projective covers of simple modules

A family of labelled covers chooses one simple left module in each isomorphism class,
together with a projective cover of each representative. Labels can later carry a preorder.
Different labels represent nonisomorphic simples even when they lie in the same stratum.

Over a semiperfect ring the blocks of the semisimple radical quotient supply a finite
labelling, including the empty labelling for the zero ring. Conversely, a complete family
of covers in the universe of the ring gives semiperfectness by Bass’ criterion. In
particular the construction applies to semiprimary rings even when the regular module
has infinite length.

## Main results

* `LabelledCovers.exists_fin` constructs a finite family over a semiperfect ring.
* `LabelledCovers.existsUnique_iso_projective_iff` identifies the modules indexed by the
  same labels on the projective side.
* `LabelledCovers.relabel` matches two families. `LabelledCovers.exists_iso_projection`
  lifts a specified isomorphism of the simples to a commuting square of isomorphisms.
* `LabelledCovers.map` transports the entire family along an equivalence of module categories.

## References

* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., §§3, 23–24.
* I. Assem, D. Simson, A. Skowroński, *Elements of the Representation Theory of
  Associative Algebras*, Vol. 1, §I.5.
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

/-- Representatives of all simple left modules without repetition, with chosen projective covers.
The index type is independent of any order or choice of strata. -/
structure LabelledCovers.{u, v, w} (R : Type u) [Ring R] (I : Type w) where
  /-- The simple at each label. -/
  L : I → ModuleCat.{v} R
  /-- The covering projectives. -/
  P : I → ModuleCat.{v} R
  /-- Each representative is simple. -/
  simple (i : I) : Simple (L i)
  /-- Every simple occurs. -/
  complete (M : ModuleCat.{v} R) [Simple M] : ∃ i, Nonempty (M ≅ L i)
  /-- Isomorphic representatives have the same label. -/
  distinct (i j : I) : Nonempty (L i ≅ L j) → i = j
  /-- The chosen maps to the simples. -/
  projection (i : I) : P i ⟶ L i
  /-- The maps are projective covers in the sense of Bass. -/
  cover (i : I) : IsProjectiveCover (projection i).hom

attribute [instance] LabelledCovers.simple

namespace LabelledCovers

universe u v w u' v' w' w''

variable {R : Type u} [Ring R] {I : Type w} (D : LabelledCovers.{u, v} R I)

instance (i : I) : Module.Projective R (D.P i) := (D.cover i).projective

instance (i : I) : Module.Finite R (D.P i) := (D.cover i).finite

instance (i : I) : Epi (D.projection i) := (D.cover i).isEssentialEpi.epi

/-- The labels are in bijection with the simple isomorphism classes. -/
@[expose] noncomputable def simpleClassesEquiv : I ≃ SimpleClasses (ModuleCat.{v} R) :=
  Equiv.ofBijective (fun i ↦ SimpleClasses.classOf (D.L i)) <| by
    refine ⟨fun i j h ↦ D.distinct i j ((SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mp h),
      fun S ↦ ?_⟩
    obtain ⟨i, ⟨a⟩⟩ := D.complete S.repr
    exact ⟨i, (SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr ⟨a.symm⟩ |>.trans
      (SimpleClasses.classOf_repr S)⟩

@[simp]
theorem simpleClassesEquiv_apply (i : I) :
    D.simpleClassesEquiv i = SimpleClasses.classOf (D.L i) := rfl

/-- The chosen cover maps are nonzero because their targets are simple. -/
@[simp]
theorem projection_ne_zero (i : I) : D.projection i ≠ 0 :=
  fun h ↦ id_ne_zero (D.L i) (by rw [← cancel_epi (D.projection i), h]; simp)

section Comparison

variable {J : Type w'} {K : Type w''} (E : LabelledCovers.{u, v} R J)

/-- The unique matching of labels induced by the simple isomorphism classes. -/
noncomputable def relabel : I ≃ J := D.simpleClassesEquiv.trans E.simpleClassesEquiv.symm

/-- The matching label is characterized by the simple it represents. -/
theorem relabel_eq_iff (i : I) (j : J) :
    D.relabel E i = j ↔ Nonempty (D.L i ≅ E.L j) := by
  rw [← SimpleClasses.classOf_eq_iff_nonempty_iso]
  exact E.simpleClassesEquiv.symm_apply_eq

@[simp]
theorem relabel_self : D.relabel D = Equiv.refl I :=
  D.simpleClassesEquiv.self_trans_symm

/-- Relabelling via any intermediate choice gives the same matching. -/
@[simp]
theorem relabel_trans (F : LabelledCovers.{u, v} R K) :
    (D.relabel E).trans (E.relabel F) = D.relabel F := by
  ext i
  simp [relabel]

/-- Any given isomorphism of the simple representatives lifts to an isomorphism of their
covers. The lift need not be unique. -/
theorem exists_iso_projection {i : I} {j : J} (a : D.L i ≅ E.L j) :
    ∃ b : D.P i ≅ E.P j, b.hom ≫ E.projection j = D.projection i ≫ a.hom :=
  ((D.cover i).isEssentialEpi.comp (isEssentialEpi_of_isIso a.hom)).exists_iso
    (E.cover j).isEssentialEpi

/-- Two choices of covers give isomorphic arrows at matching labels. -/
theorem exists_iso_relabel (i : I) :
    ∃ (a : D.L i ≅ E.L (D.relabel E i)) (b : D.P i ≅ E.P (D.relabel E i)),
      b.hom ≫ E.projection (D.relabel E i) = D.projection i ≫ a.hom := by
  obtain ⟨a⟩ := (D.relabel_eq_iff E i _).mp rfl
  exact ⟨a, D.exists_iso_projection E a⟩

/-- A simple module is the head at `i` exactly when it receives a nonzero map from the
cover at `i`. This test works without choosing a division-ring basis. -/
theorem nonempty_iso_simple_iff_exists_ne_zero (i : I) (S : ModuleCat.{v} R) [Simple S] :
    Nonempty (D.L i ≅ S) ↔ ∃ f : D.P i ⟶ S, f ≠ 0 := by
  constructor
  · rintro ⟨a⟩
    exact ⟨D.projection i ≫ a.hom, by simp⟩
  · rintro ⟨f, hf⟩
    obtain ⟨g, hg⟩ := (D.cover i).exists_comp_eq f.hom
    have h : g ≠ 0 := fun h0 ↦ hf (ModuleCat.hom_ext (by rw [← hg, h0]; rfl))
    exact ⟨(LinearEquiv.ofBijective g (LinearMap.bijective_of_ne_zero h)).toModuleIso⟩

/-- Matching the projective sources gives exactly the same relabelling as matching the
simple quotients. -/
theorem relabel_eq_iff_nonempty_iso_projective (i : I) (j : J) :
    D.relabel E i = j ↔ Nonempty (D.P i ≅ E.P j) := by
  rw [D.relabel_eq_iff]
  constructor
  · rintro ⟨a⟩
    obtain ⟨b, -⟩ := D.exists_iso_projection E a
    exact ⟨b⟩
  · rintro ⟨b⟩
    exact (D.nonempty_iso_simple_iff_exists_ne_zero i _).mpr ⟨b.hom ≫ E.projection j, by simp⟩

/-- The covering projectives have no repetitions up to isomorphism. -/
@[simp]
theorem nonempty_iso_projective_iff (i j : I) : Nonempty (D.P i ≅ D.P j) ↔ i = j := by
  rw [← D.relabel_eq_iff_nonempty_iso_projective, relabel_self, Equiv.refl_apply]

/-- Pull a labelling back along an equivalence of index types. This changes the names of
the labels while retaining the actual representatives, projectives and maps. -/
@[expose, simps L P projection]
def reindex (e : J ≃ I) : LabelledCovers.{u, v} R J where
  L j := D.L (e j)
  P j := D.P (e j)
  simple j := D.simple (e j)
  complete M _ := by
    obtain ⟨i, h⟩ := D.complete M
    exact ⟨e.symm i, by simpa using h⟩
  distinct i j h := e.injective (D.distinct _ _ h)
  projection j := D.projection (e j)
  cover j := D.cover (e j)

/-- Matching the reindexed family with the original one recovers the given equivalence. -/
@[simp]
theorem relabel_reindex (e : J ≃ I) : (D.reindex e).relabel D = e :=
  Equiv.ext fun j ↦ ((D.reindex e).relabel_eq_iff D j (e j)).mpr ⟨Iso.refl _⟩

end Comparison

/-- **Classification of the finitely generated indecomposable projectives.** Every such
module has a unique label. To see existence, take a simple quotient, lift it to a surjection
onto the corresponding projective cover and split this surjection. Indecomposability forces
the section to be bijective. -/
theorem existsUnique_iso_projective_iff (M : ModuleCat.{v} R) :
    (∃! i, Nonempty (M ≅ D.P i)) ↔
      Module.Finite R M ∧ Module.Projective R M ∧ IsIndecomposableModule R M := by
  constructor
  · rintro ⟨i, ⟨e⟩, -⟩
    exact ⟨Module.Finite.equiv e.symm.toLinearEquiv,
      Module.Projective.of_equiv e.symm.toLinearEquiv,
      (D.cover i).isIndecomposableModule.of_linearEquiv e.symm.toLinearEquiv⟩
  · rintro ⟨hfin, hproj, hind⟩
    have := hind.nontrivial
    obtain ⟨S, hS, p, hp⟩ := ModuleCat.exists_epi_simple M
      (fun h ↦ not_subsingleton M (ModuleCat.isZero_iff_subsingleton.mp h))
    obtain ⟨i, ⟨a⟩⟩ := D.complete S
    obtain ⟨q, -, hq⟩ := (D.cover i).exists_surjective
      ((ModuleCat.epi_iff_surjective (p ≫ a.hom)).mp inferInstance)
    obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
    have := (D.cover i).isIndecomposableModule.nontrivial
    have hbij := hind.bijective_of_bijective_comp (g := q) (f := s) (by
      rw [hs]
      exact Function.bijective_id)
    let e : D.P i ≅ M := (LinearEquiv.ofBijective s hbij).toModuleIso
    refine ⟨i, ⟨e.symm⟩, ?_⟩
    rintro j ⟨b⟩
    exact (D.nonempty_iso_projective_iff j i).mp ⟨b.symm ≪≫ e.symm⟩

section Existence

variable (R) in
/-- Over a semiperfect ring any prescribed complete family of pairwise nonisomorphic simple
modules can be equipped with projective covers, keeping the chosen representatives. -/
@[expose, simps L]
noncomputable def ofSimples [IsSemiperfectRing R] (L : I → ModuleCat.{u} R)
    (simple : ∀ i, Simple (L i))
    (complete : ∀ (M : ModuleCat.{u} R) [Simple M], ∃ i, Nonempty (M ≅ L i))
    (distinct : ∀ i j, Nonempty (L i ≅ L j) → i = j) : LabelledCovers.{u, u} R I := by
  have h (i : I) : ∃ (P : ModuleCat.{u} R) (p : P ⟶ L i), IsProjectiveCover p.hom := by
    obtain ⟨P, _, _, p, hp⟩ := exists_isProjectiveCover_of_isSimpleModule_of_isSemiperfectRing
      (R := R) (L i)
    exact ⟨ModuleCat.of R P, ModuleCat.ofHom p, hp⟩
  choose P p hp using h
  exact ⟨L, P, simple, complete, distinct, p, hp⟩

variable (R) in
/-- **Existence of a finite labelling.** Use one simple per Wedderburn block of the radical
quotient. Several primitive idempotents in a block can have isomorphic simple heads. -/
theorem exists_fin [IsSemiperfectRing R] :
    ∃ n : ℕ, Nonempty (LabelledCovers.{u, u} R (Fin n)) := by
  obtain ⟨n, K, d, _, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing (R ⧸ Ring.jacobson R)
  obtain ⟨L, hs, hi, hc⟩ := e.exists_simpleSubmodule_quotient_jacobson_of_pi
  refine ⟨n, ⟨ofSimples R (fun i ↦ ModuleCat.of R (L i)) (fun i ↦ ?_) ?_ ?_⟩⟩
  · exact simple_iff_isSimpleModule.mpr (hs i)
  · intro M _
    obtain ⟨i, ⟨a⟩⟩ := hc M
    exact ⟨i, ⟨a.toModuleIso⟩⟩
  · rintro i j ⟨a⟩
    exact hi i j ⟨a.toLinearEquiv⟩

/-- A complete family of covers in the universe of the ring forces semiperfectness.
No finiteness assumption on the set of labels is required. -/
theorem isSemiperfectRing (C : LabelledCovers.{u, u} R I) : IsSemiperfectRing R := by
  apply ((isSemiperfectRing_tfae (R := R)).out 4 1).mp
  intro M _ _ _
  obtain ⟨i, ⟨a⟩⟩ := C.complete (ModuleCat.of R M)
  refine ⟨C.P i, inferInstance, inferInstance, _, (C.cover i).comp a.symm.toLinearEquiv.surjective
    ?_⟩
  rw [LinearMap.ker_eq_bot.mpr a.symm.toLinearEquiv.injective]
  exact isSuperfluous_bot

/-- Even if finiteness was not part of the input, a labelling of all simple modules in
the universe of the ring has a finite index type. -/
theorem finite (C : LabelledCovers.{u, u} R I) : Finite I := by
  have := C.isSemiperfectRing
  obtain ⟨n, ⟨E⟩⟩ := exists_fin R
  exact Finite.of_equiv (Fin n) (E.relabel C)

end Existence

section Equivalence

variable {S : Type u'} [Ring S] [Small.{v'} S]

/-- Transport a labelled family of projective covers along an equivalence of module categories.
Smallness of the target ring in the target module universe lets us recover module projectivity
from categorical projectivity. -/
@[expose, simps L P projection]
def map (e : ModuleCat.{v} R ≌ ModuleCat.{v'} S) : LabelledCovers.{u', v'} S I where
  L i := e.functor.obj (D.L i)
  P i := e.functor.obj (D.P i)
  simple i := simple_obj e.functor (D.L i)
  complete M _ := by
    let _ := simple_obj e.inverse M
    obtain ⟨i, ⟨a⟩⟩ := D.complete (e.inverse.obj M)
    exact ⟨i, ⟨(e.counitIso.app M).symm ≪≫ e.functor.mapIso a⟩⟩
  distinct i j := fun ⟨a⟩ ↦ D.distinct i j ⟨e.functor.preimageIso a⟩
  projection i := e.functor.map (D.projection i)
  cover i := isProjectiveCover_iff_projective_and_isEssentialEpi.mpr
    ⟨(e.map_projective_iff _).mpr (D.cover i).projective_obj,
      (e.functor.isEssentialEpi_map_iff _).mpr (D.cover i).isEssentialEpi⟩

/-- Mapping a labelled family transports its labels by the induced equivalence on simple classes. -/
theorem simpleClassesEquiv_map (e : ModuleCat.{v} R ≌ ModuleCat.{v'} S) :
    (D.map e).simpleClassesEquiv = D.simpleClassesEquiv.trans (SimpleClasses.equiv e) :=
  Equiv.ext fun i ↦ (SimpleClasses.equiv_apply_classOf e (D.L i)).symm

end Equivalence

end LabelledCovers

end TauCeti.StratifiedAlgebras
