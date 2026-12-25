/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Pi.Finset
public import TauCeti.RingTheory.Etale.FiniteEtaleSplit.Colimit
public import TauCeti.RingTheory.Etale.Torsor.PiTensorProduct
public import TauCeti.RingTheory.Etale.Torsor.Splitting
public import TauCeti.RingTheory.Etale.Torsor.Tower.Basic

import TauCeti.Algebra.Group.Pi.Lemmas
import TauCeti.RingTheory.Etale.Small

/-!
# The canonical finite étale torsor tower

Every commutative ring `A` has a finite étale torsor tower (`TauCeti.FiniteEtaleTorsorTower A`)
built from finite tensor products of splitting torsors. Choose a set `T` of representatives of
the isomorphism classes of finite étale `A`-algebras and, for each `S ∈ T`, a finite étale torsor
`P(S)` under a finite group `G(S)` over which `S` becomes totally split
(`TauCeti.Algebra.exists_isFiniteEtaleTorsor_isTotallySplit`). The levels are indexed by the
finite subsets `F ⊆ T`, ordered by inclusion: the level at `F` is `⨂_{S ∈ F} P(S)`, a torsor under
`∏_{S ∈ F} G(S)` (`TauCeti.Algebra.IsFiniteEtaleTorsor.piTensorProduct`), and the transition maps
are the inclusions of tensor factors (`PiTensorProduct.finsetInclusion`) and the restrictions of
group elements. Every finite étale `A`-algebra is isomorphic to some `S ∈ T`, so it becomes
totally split over the level `{S}`, and the colimit has no nonsplit finite étale covers
(`Ring.DirectLimit.isFiniteEtaleSplit_of_forall_exists_isTotallySplit`).

A *finite-subset presentation* of a tower
(`TauCeti.FiniteEtaleTorsorTower.FiniteSubsetPresentation`) records that it has this shape: a set
of pairwise nonisomorphic representatives of all finite étale `A`-algebras, a splitting torsor of
each, an order isomorphism from the index set of the tower onto the finite sets of
representatives, and identifications of each level with the tensor product of the splitting
torsors and of each group with the product of their groups, compatible with the transition maps,
the group surjections and the actions. The canonical tower
`TauCeti.FiniteEtaleTorsorTower.canonical A` is a tower chosen together with such a presentation
(`TauCeti.FiniteEtaleTorsorTower.canonicalPresentation A`); constructions that need to see the
levels as tensor products of splitting torsors start from it.

## Main definitions

* `TauCeti.FiniteEtaleTorsorTower.FiniteSubsetPresentation`: a presentation of a tower by finite
  tensor products of splitting torsors of representatives of the finite étale algebras.
* `TauCeti.FiniteEtaleTorsorTower.canonical`: the canonical finite étale torsor tower over a
  commutative ring, and `TauCeti.FiniteEtaleTorsorTower.canonicalPresentation` its presentation.

## Main results

* `TauCeti.FiniteEtaleTorsorTower.nonempty_finiteSubsetPresentation`: every commutative ring has a
  finite étale torsor tower with a finite-subset presentation.
* `TauCeti.FiniteEtaleTorsorTower.nonempty_tower`: every commutative ring has a finite étale torsor
  tower.
* `TauCeti.FiniteEtaleTorsorTower.FiniteSubsetPresentation.existsUnique_algEquiv`: every finite
  étale `A`-algebra, in any universe, is isomorphic to exactly one representative.
* `TauCeti.FiniteEtaleTorsorTower.FiniteSubsetPresentation.isTotallySplit_level`: a
  representative becomes totally split over every level whose finite set contains it.

## References

* P. Scholze, *Étale cohomology of diamonds*, §15, proof of Lemma 15.3.
* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Lecture 10, proof of
  Lemma 10.1.6.
-/

public section

universe u v w₁ w₂

open TensorProduct PiTensorProduct

namespace TauCeti

namespace FiniteEtaleTorsorTower

section FiniteSubsetPresentation

attribute [local instance] piMulSemiringAction

variable {A : Type u} [CommRing A]

/-- A *finite-subset presentation* of a finite étale torsor tower `T` over `A`: a type `τ` indexing
pairwise nonisomorphic finite étale `A`-algebras `rep t` that represent every finite étale
`A`-algebra up to isomorphism, finite étale torsors `torsor t` under finite groups `H t` over which
`rep t` becomes totally split, an order isomorphism `indexEquiv` from the index set of `T` onto
`Finset τ`, and, for each index `i`, identifications of the level `T.level i` with
`⨂_{t ∈ indexEquiv i} torsor t` and of the group `T.G i` with `∏_{t ∈ indexEquiv i} H t`. These
identify the transition maps of `T` with the inclusions of tensor factors, the group surjections
with the restrictions of group elements, and the action of `T.G i` with the factorwise action. -/
structure FiniteSubsetPresentation (T : FiniteEtaleTorsorTower.{u, v, w₁, w₂} A) where
  /-- The index type of the representatives. -/
  τ : Type u
  /-- Equality of indices is decidable, which the inclusions of tensor factors use. -/
  [decidableEq : DecidableEq τ]
  /-- The representative finite étale `A`-algebra of index `t`. -/
  rep : τ → Type u
  /-- The ring structure of the representative of index `t`. -/
  [repCommRing : ∀ t, CommRing (rep t)]
  /-- The `A`-algebra structure of the representative of index `t`. -/
  [repAlgebra : ∀ t, _root_.Algebra A (rep t)]
  /-- The representative of index `t` is étale over `A`. -/
  [repEtale : ∀ t, _root_.Algebra.Etale A (rep t)]
  /-- The representative of index `t` is finite over `A`. -/
  [repFinite : ∀ t, Module.Finite A (rep t)]
  /-- Isomorphic representatives have the same index. -/
  eq_of_algEquiv : ∀ ⦃s t : τ⦄, (rep s ≃ₐ[A] rep t) → s = t
  /-- Every finite étale `A`-algebra in the universe of `A` is isomorphic to a representative;
  `FiniteSubsetPresentation.existsUnique_algEquiv` gives this in every universe. -/
  exists_algEquiv : ∀ (S : Type u) [CommRing S] [_root_.Algebra A S] [_root_.Algebra.Etale A S]
    [Module.Finite A S], ∃ t, Nonempty (S ≃ₐ[A] rep t)
  /-- The group of the splitting torsor of index `t`. -/
  H : τ → Type u
  /-- The group structure of `H t`. -/
  [instGroupH : ∀ t, Group (H t)]
  /-- The group `H t` is finite. -/
  [finiteH : ∀ t, Finite (H t)]
  /-- The splitting torsor of the representative of index `t`. -/
  torsor : τ → Type u
  /-- The ring structure of the splitting torsor of index `t`. -/
  [torsorCommRing : ∀ t, CommRing (torsor t)]
  /-- The `A`-algebra structure of the splitting torsor of index `t`. -/
  [torsorAlgebra : ∀ t, _root_.Algebra A (torsor t)]
  /-- The action of `H t` on the splitting torsor of index `t`. -/
  [torsorMulSemiringAction : ∀ t, MulSemiringAction (H t) (torsor t)]
  /-- The group `H t` acts on the splitting torsor by `A`-algebra automorphisms. -/
  [torsorSMulCommClass : ∀ t, SMulCommClass (H t) A (torsor t)]
  /-- The splitting torsor of index `t` is a finite étale `H t`-torsor over `A`. -/
  [isFiniteEtaleTorsor : ∀ t, Algebra.IsFiniteEtaleTorsor (H t) A (torsor t)]
  /-- The representative of index `t` becomes totally split over its splitting torsor. -/
  isTotallySplit : ∀ t, Algebra.IsTotallySplit (torsor t) (torsor t ⊗[A] rep t)
  /-- The order isomorphism from the index set of the tower onto the finite sets of indices. -/
  indexEquiv : T.ι ≃o Finset τ
  /-- The level `i` is the tensor product of the splitting torsors of the indices in
  `indexEquiv i`. -/
  levelEquiv : ∀ i, T.level i ≃ₐ[A] ⨂[A] t : indexEquiv i, torsor t
  /-- The group at level `i` is the product of the groups of the indices in `indexEquiv i`. -/
  groupEquiv : ∀ i, T.G i ≃* ∀ t : indexEquiv i, H t
  /-- The transition maps are the inclusions of tensor factors. -/
  levelEquiv_transition : ∀ ⦃i j : T.ι⦄ (h : i ≤ j) (a : T.level i),
    levelEquiv j (T.transition h a) =
      finsetInclusion A torsor (indexEquiv.monotone h) (levelEquiv i a)
  /-- The group surjections are the restrictions of group elements. -/
  groupEquiv_π : ∀ ⦃i j : T.ι⦄ (h : i ≤ j) (g : T.G j),
    groupEquiv i (T.π h g) = Finset.restrict₂ (indexEquiv.monotone h) (groupEquiv j g)
  /-- The group at level `i` acts factorwise. -/
  levelEquiv_smul : ∀ i (g : T.G i) (a : T.level i),
    levelEquiv i (g • a) = groupEquiv i g • levelEquiv i a

namespace FiniteSubsetPresentation

attribute [instance] decidableEq repCommRing repAlgebra repEtale repFinite instGroupH finiteH
  torsorCommRing torsorAlgebra torsorMulSemiringAction torsorSMulCommClass isFiniteEtaleTorsor

attribute [simp] levelEquiv_transition groupEquiv_π levelEquiv_smul

variable {T : FiniteEtaleTorsorTower.{u, v, w₁, w₂} A} (P : T.FiniteSubsetPresentation)

/-- Every finite étale `A`-algebra, in any universe, is isomorphic to exactly one representative
of a finite-subset presentation. -/
theorem existsUnique_algEquiv (S : Type*) [CommRing S] [_root_.Algebra A S]
    [_root_.Algebra.Etale A S] [Module.Finite A S] : ∃! t, Nonempty (S ≃ₐ[A] P.rep t) := by
  -- Pass through a presentation in the universe of `A`.
  obtain ⟨s, ⟨e⟩⟩ := FiniteEtaleSkeleton.exists_algEquiv A S
  obtain ⟨t, ⟨f⟩⟩ := P.exists_algEquiv s.toFGAlgCatSkeleton.eval.obj
  exact ⟨t, ⟨e.trans f⟩, fun t' ⟨g⟩ ↦ P.eq_of_algEquiv ((g.symm.trans e).trans f)⟩

/-- The transition maps are the inclusions of tensor factors, as algebra maps. -/
theorem levelEquiv_comp_transition {i j : T.ι} (h : i ≤ j) :
    (P.levelEquiv j : T.level j →ₐ[A] ⨂[A] t : P.indexEquiv j, P.torsor t).comp (T.transition h) =
      (finsetInclusion A P.torsor (P.indexEquiv.monotone h)).comp (P.levelEquiv i) :=
  AlgHom.ext (P.levelEquiv_transition h)

/-- The group surjections are the restrictions of group elements, as homomorphisms. -/
theorem groupEquiv_comp_π {i j : T.ι} (h : i ≤ j) :
    (P.groupEquiv i : T.G i →* ∀ t : P.indexEquiv i, P.H t).comp (T.π h) =
      (Finset.restrict₂MonoidHom P.H (P.indexEquiv.monotone h)).comp (P.groupEquiv j) :=
  MonoidHom.ext fun g ↦ by
    simpa only [MonoidHom.comp_apply, MonoidHom.coe_ofClass, Finset.coe_restrict₂MonoidHom] using
      P.groupEquiv_π h g

/-- A representative becomes totally split over every level whose finite set of indices contains
its index. -/
theorem isTotallySplit_level {t : P.τ} {i : T.ι} (h : t ∈ P.indexEquiv i) :
    Algebra.IsTotallySplit (T.level i) (T.level i ⊗[A] P.rep t) := by
  -- The splitting torsor of `t` maps into level `i` as the tensor factor of index `t`.
  let f : P.torsor t →ₐ[A] T.level i := (P.levelEquiv i).symm.toAlgHom.comp
    (singleAlgHom (R := A) (A := fun s : P.indexEquiv i ↦ P.torsor s) ⟨t, h⟩)
  let := f.toAlgebra
  have : IsScalarTower A (P.torsor t) (T.level i) := .of_algHom f
  exact (P.isTotallySplit t).tensorProduct_of_isScalarTower

end FiniteSubsetPresentation

end FiniteSubsetPresentation

section OfSplittingFamily

attribute [local instance] piMulSemiringAction

variable {A : Type u} [CommRing A] {τ : Type u} (G : τ → Type u) [∀ t, Group (G t)]
  (P : τ → Type u) [∀ t, CommRing (P t)] [∀ t, _root_.Algebra A (P t)]

/-- If an `A`-algebra `S` becomes totally split over `P t`, then it becomes totally split over the
singleton level `⨂_{s ∈ {t}} P s`. -/
private theorem isTotallySplit_singleton (t : τ) (S : Type u) [CommRing S]
    [_root_.Algebra A S] (hS : Algebra.IsTotallySplit (P t) (P t ⊗[A] S)) :
    Algebra.IsTotallySplit (⨂[A] s : ({t} : Finset τ), P s)
      ((⨂[A] s : ({t} : Finset τ), P s) ⊗[A] S) := by
  classical
  let incl := singleAlgHom (R := A) (A := fun s : ({t} : Finset τ) ↦ P s)
    ⟨t, Finset.mem_singleton_self t⟩
  let := incl.toAlgebra
  have : IsScalarTower A (P t) (⨂[A] s : ({t} : Finset τ), P s) := .of_algHom incl
  exact hS.tensorProduct_of_isScalarTower

open scoped Classical in
variable (A) [∀ t, Finite (G t)] [∀ t, MulSemiringAction (G t) (P t)]
  [∀ t, SMulCommClass (G t) A (P t)] [∀ t, Algebra.IsFiniteEtaleTorsor (G t) A (P t)] in
/-- The finite étale torsor tower of finite tensor products of a family of finite étale torsors
`P t` over `A` under finite groups `G t`, over which every finite étale `A`-algebra becomes totally
split. Its levels are indexed by the finite subsets `F` of the index type: the level at `F` is
`⨂_{t ∈ F} P t`, a torsor under `∏_{t ∈ F} G t`; the transition maps are the inclusions of tensor
factors and the restrictions of group elements. -/
private noncomputable def ofSplittingFamily
    (hsplit : ∀ (S : Type u) [CommRing S] [_root_.Algebra A S] [_root_.Algebra.Etale A S]
      [Module.Finite A S], ∃ t, Algebra.IsTotallySplit (P t) (P t ⊗[A] S)) :
    FiniteEtaleTorsorTower.{u, u, u, u} A where
  ι := Finset τ
  G F := ∀ t : F, G t
  π _ _ h := Finset.restrict₂MonoidHom (fun t ↦ G t) h
  inverseSystem :=
    { map_self _ g := DFunLike.congr_fun (Finset.restrict₂MonoidHom_refl (fun t ↦ G t)) g
      map_map _ _ _ h₁ h₂ g :=
        DFunLike.congr_fun (Finset.restrict₂MonoidHom_comp_restrict₂MonoidHom _ h₁ h₂) g }
  π_surjective F F' h := by
    -- Restriction is evaluation at the points of the injective inclusion `F → F'`.
    rw [Finset.coe_restrict₂MonoidHom]
    exact MonoidHom.pi_evalMonoidHom_surjective_of_injective
      (f := fun t : F ↦ (⟨t, h t.property⟩ : F')) fun _ _ hst ↦
        Subtype.ext (Subtype.mk.inj hst)
  level F := ⨂[A] t : F, P t
  transition _ _ h := finsetInclusion A P h
  transition_smul F F' h g x := by
    -- Restriction is `g ↦ fun t ↦ g (f t)` for the inclusion `f`, as `fiberwiseMul` expects.
    rw [Finset.coe_restrict₂MonoidHom, finsetInclusion_def]
    exact fiberwiseMul_piMulSemiringAction_smul (A := fun t : F' ↦ P t)
      (fun t : F ↦ (⟨t, h t.property⟩ : F')) g x
  isFiniteEtaleSplit := by
    have (F : Finset τ) : _root_.Algebra.Etale A (⨂[A] t : F, P t) :=
      Algebra.IsFiniteEtaleTorsor.etale (G := ∀ t : F, G t)
    have (F : Finset τ) : Module.Finite A (⨂[A] t : F, P t) :=
      Algebra.IsFiniteEtaleTorsor.finite (G := ∀ t : F, G t)
    refine Ring.DirectLimit.isFiniteEtaleSplit_of_forall_exists_isTotallySplit fun S _ _ _ _ ↦ ?_
    obtain ⟨t, ht⟩ := hsplit S
    exact ⟨{t}, isTotallySplit_singleton P t S ht⟩

end OfSplittingFamily

section Existence

variable (A : Type u) [CommRing A]

/-- A finite étale torsor over `A`, with group and algebra in the universe of `A`, over which `S`
becomes totally split. -/
private structure SplittingTorsor (S : Type*) [CommRing S] [_root_.Algebra A S] where
  /-- The group. -/
  G : Type u
  /-- The group structure. -/
  [group : Group G]
  /-- The group is finite. -/
  [finite : Finite G]
  /-- The torsor. -/
  P : Type u
  /-- The ring structure of the torsor. -/
  [commRing : CommRing P]
  /-- The `A`-algebra structure of the torsor. -/
  [algebra : _root_.Algebra A P]
  /-- The action of the group on the torsor. -/
  [mulSemiringAction : MulSemiringAction G P]
  /-- The group acts by `A`-algebra automorphisms. -/
  [smulCommClass : SMulCommClass G A P]
  /-- `P` is a finite étale `G`-torsor over `A`. -/
  [isFiniteEtaleTorsor : Algebra.IsFiniteEtaleTorsor G A P]
  /-- `S` becomes totally split over `P`. -/
  isTotallySplit : Algebra.IsTotallySplit P (P ⊗[A] S)

attribute [instance] SplittingTorsor.group SplittingTorsor.finite SplittingTorsor.commRing
  SplittingTorsor.algebra SplittingTorsor.mulSemiringAction SplittingTorsor.smulCommClass
  SplittingTorsor.isFiniteEtaleTorsor

/-- A chosen splitting torsor of each finite étale quotient presentation. -/
private noncomputable def splittingTorsor (t : FiniteEtaleSkeleton A) :
    SplittingTorsor A t.toFGAlgCatSkeleton.eval.obj :=
  Classical.choice <|
    have ⟨G, _, _, P, _, _, _, _, _, hP⟩ := Algebra.exists_isFiniteEtaleTorsor_isTotallySplit A
      t.toFGAlgCatSkeleton.eval.obj
    ⟨⟨G, P, hP⟩⟩

/-- Finite étale quotient presentations are equivalent when they present isomorphic algebras. -/
private def isoSetoid : Setoid (FiniteEtaleSkeleton A) where
  r s t := Nonempty (s.toFGAlgCatSkeleton.eval.obj ≃ₐ[A] t.toFGAlgCatSkeleton.eval.obj)
  iseqv := ⟨fun _ ↦ ⟨.refl⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ ↦ ⟨e.trans f⟩⟩

/-- The chosen representative of an isomorphism class of finite étale quotient presentations. -/
private abbrev representative (q : Quotient (isoSetoid A)) : Type u :=
  q.out.toFGAlgCatSkeleton.eval.obj

/-- Every finite étale `A`-algebra is isomorphic to the chosen representative of an isomorphism
class of finite étale quotient presentations. -/
private theorem exists_algEquiv_representative (S : Type u) [CommRing S] [_root_.Algebra A S]
    [_root_.Algebra.Etale A S] [Module.Finite A S] :
    ∃ q, Nonempty (S ≃ₐ[A] representative A q) := by
  obtain ⟨t, ⟨e⟩⟩ := FiniteEtaleSkeleton.exists_algEquiv A S
  obtain ⟨f⟩ := Quotient.mk_out (s := isoSetoid A) t
  exact ⟨⟦t⟧, ⟨e.trans f.symm⟩⟩

/-- **Every commutative ring has a finite étale torsor tower with a finite-subset presentation.**
The levels are the finite tensor products of chosen splitting torsors of representatives of the
isomorphism classes of finite étale algebras. -/
theorem nonempty_finiteSubsetPresentation :
    Nonempty (Σ T : FiniteEtaleTorsorTower.{u, u, u, u} A, T.FiniteSubsetPresentation) := by
  let P (q : Quotient (isoSetoid A)) := splittingTorsor A q.out
  refine ⟨⟨ofSplittingFamily A (fun q ↦ (P q).G) (fun q ↦ (P q).P) fun S _ _ _ _ ↦ ?_,
    { τ := Quotient (isoSetoid A)
      decidableEq := Classical.decEq _
      rep := representative A
      eq_of_algEquiv := fun _ _ e ↦ Quotient.out_equiv_out.mp ⟨e⟩
      exists_algEquiv := exists_algEquiv_representative A
      H q := (P q).G
      torsor q := (P q).P
      isTotallySplit q := (P q).isTotallySplit
      indexEquiv := OrderIso.refl _
      levelEquiv _ := AlgEquiv.refl
      groupEquiv _ := MulEquiv.refl _
      levelEquiv_transition _ _ _ _ := rfl
      groupEquiv_π _ _ h g := congrFun (Finset.coe_restrict₂MonoidHom (fun q ↦ (P q).G) h) g
      levelEquiv_smul _ _ _ := rfl }⟩⟩
  obtain ⟨q, ⟨e⟩⟩ := exists_algEquiv_representative A S
  exact ⟨q, (P q).isTotallySplit.of_algEquiv
    (Algebra.TensorProduct.congr (AlgEquiv.refl : (P q).P ≃ₐ[(P q).P] (P q).P) e.symm)⟩

/-- The *canonical finite étale torsor tower* over a commutative ring `A`: a tower, chosen together
with a finite-subset presentation (`TauCeti.FiniteEtaleTorsorTower.canonicalPresentation`), whose
levels are the finite tensor products of splitting torsors of representatives of the isomorphism
classes of finite étale `A`-algebras. -/
noncomputable def canonical : FiniteEtaleTorsorTower.{u, u, u, u} A :=
  (Classical.choice (nonempty_finiteSubsetPresentation A)).1

/-- The finite-subset presentation of the canonical finite étale torsor tower. -/
noncomputable def canonicalPresentation : (canonical A).FiniteSubsetPresentation :=
  (Classical.choice (nonempty_finiteSubsetPresentation A)).2

/-- **Every commutative ring has a finite étale torsor tower.** -/
theorem nonempty_tower : Nonempty (FiniteEtaleTorsorTower.{u, u, u, u} A) :=
  ⟨canonical A⟩

end Existence

end FiniteEtaleTorsorTower

end TauCeti
