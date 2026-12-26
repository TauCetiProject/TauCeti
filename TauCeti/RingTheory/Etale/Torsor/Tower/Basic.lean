/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Colimit.Ring
public import TauCeti.RingTheory.Etale.FiniteEtaleSplit.Basic
public import TauCeti.RingTheory.Etale.Torsor.Basic

/-!
# Towers of finite étale torsors

A *finite étale torsor tower* over a commutative ring `A` (`TauCeti.FiniteEtaleTorsorTower A`) is
a directed system, over a nonempty directed preorder, of finite étale torsors `A_i` over `A` under
finite groups `G_i`, with surjections `G_j → G_i` and `A`-algebra maps `A_i → A_j` equivariant
along them, whose colimit `A_∞ = colim_i A_i` has no nonsplit finite étale covers
(`TauCeti.IsFiniteEtaleSplit`). Geometrically, `Spec A_∞ → Spec A` is a pro-finite étale Galois
cover, under the profinite group `lim_i G_i`, over which every finite étale cover of `Spec A`
becomes totally split: after pullback it is a finite disjoint union of clopen subschemes of the
base, which need not cover it. Its colimit is the ring-theoretic analogue of a separable closure
of a field, but it need not be a field even when `A` is one. The tower is purely algebraic and no
topology is involved.

Every commutative ring has one, built from finite tensor products of splitting torsors
(`TauCeti.FiniteEtaleTorsorTower.nonempty_tower`, in
`TauCeti.RingTheory.Etale.Torsor.Tower.Canonical`).

For `i ≤ j`, the transition map makes `A_j` a finite étale torsor over `A_i` under the kernel of
`G_j → G_i` (`TauCeti.FiniteEtaleTorsorTower.transition_isFiniteEtaleTorsor`); in particular the
transition maps are injective and faithfully flat.

## Main definitions

* `TauCeti.FiniteEtaleTorsorTower A`: a finite étale torsor tower over `A`.
* `TauCeti.FiniteEtaleTorsorTower.colim`: its colimit `A_∞ = colim_i A_i`, with the canonical
  ring maps `TauCeti.FiniteEtaleTorsorTower.toColim` from the levels. It is an `A`-algebra
  through any level (`TauCeti.FiniteEtaleTorsorTower.algebraMap_colim_apply`), and the maps from
  the levels are `A`-algebra maps `TauCeti.FiniteEtaleTorsorTower.toColimAlgHom`.

## Main results

* `TauCeti.FiniteEtaleTorsorTower.transition_isFiniteEtaleTorsor`: for `i ≤ j`, `A_j` is a finite
  étale torsor over `A_i` under the kernel of `G_j → G_i`.
* `TauCeti.FiniteEtaleTorsorTower.transition_injective`,
  `TauCeti.FiniteEtaleTorsorTower.toColim_injective`: the transition maps and the maps to the
  colimit are injective.
* `TauCeti.FiniteEtaleTorsorTower.π_π`, `TauCeti.FiniteEtaleTorsorTower.transition_transition`
  and their identity and `comp` forms: the functoriality of `π` and `transition`.

## References

* P. Scholze, *Étale cohomology of diamonds*, §15, proof of Lemma 15.3.
* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Lecture 10, proof of
  Lemma 10.1.6.
-/

public section

universe u v w₁ w₂

namespace TauCeti

/-- A *finite étale torsor tower* over a commutative ring `A`: a directed system, indexed by a
nonempty directed preorder `ι`, of finite étale torsors `level i` over `A` under finite groups
`G i`, with surjective homomorphisms `π h : G j →* G i` and `A`-algebra maps
`transition h : level i →ₐ[A] level j` for `i ≤ j`, the latter equivariant along the former, such
that the colimit `colim_i level i` has no nonsplit finite étale covers.

The groups form an inverse system and the levels a directed system: `π` and `transition` are the
identity at `i ≤ i` and compatible with composition. The index set, the groups and the levels may
live in universes independent of that of `A`; `FiniteEtaleTorsorTower.nonempty_tower` constructs a
tower with all of them in the universe of `A`. -/
structure FiniteEtaleTorsorTower (A : Type u) [CommRing A] where
  /-- The index set. -/
  ι : Type v
  /-- The order on the index set. -/
  [preorder : Preorder ι]
  /-- The index set is directed. -/
  [isDirectedOrder : IsDirectedOrder ι]
  /-- The index set is nonempty. -/
  [nonempty : Nonempty ι]
  /-- The finite group at level `i`. -/
  G : ι → Type w₁
  /-- The group structure at level `i`. -/
  [instGroup : ∀ i, Group (G i)]
  /-- The group at level `i` is finite. -/
  [finite : ∀ i, Finite (G i)]
  /-- The surjection `G j →* G i` for `i ≤ j`. -/
  π : ∀ ⦃i j : ι⦄, i ≤ j → G j →* G i
  /-- The maps `π` are the identity at `i ≤ i` and compatible with composition. -/
  [inverseSystem : InverseSystem (F := G) fun _ _ h ↦ ⇑(π h)]
  /-- The maps `π` are surjective. -/
  π_surjective : ∀ ⦃i j : ι⦄ (h : i ≤ j), Function.Surjective (π h)
  /-- The finite étale torsor at level `i`. -/
  level : ι → Type w₂
  /-- The ring structure at level `i`. -/
  [commRing : ∀ i, CommRing (level i)]
  /-- The `A`-algebra structure at level `i`. -/
  [algebra : ∀ i, _root_.Algebra A (level i)]
  /-- The action of `G i` on level `i`. -/
  [mulSemiringAction : ∀ i, MulSemiringAction (G i) (level i)]
  /-- The group `G i` acts on level `i` by `A`-algebra automorphisms. -/
  [smulCommClass : ∀ i, SMulCommClass (G i) A (level i)]
  /-- Level `i` is a finite étale `G i`-torsor over `A`. -/
  [isFiniteEtaleTorsor : ∀ i, Algebra.IsFiniteEtaleTorsor (G i) A (level i)]
  /-- The transition map `level i →ₐ[A] level j` for `i ≤ j`. -/
  transition : ∀ ⦃i j : ι⦄, i ≤ j → level i →ₐ[A] level j
  /-- The transition maps are the identity at `i ≤ i` and compatible with composition. -/
  [directedSystem : DirectedSystem level fun _ _ h ↦ ⇑(transition h)]
  /-- The transition maps are equivariant along `π`. -/
  transition_smul : ∀ ⦃i j : ι⦄ (h : i ≤ j) (g : G j) (a : level i),
    transition h (π h g • a) = g • transition h a
  /-- The colimit of the levels has no nonsplit finite étale covers. -/
  isFiniteEtaleSplit : IsFiniteEtaleSplit (Ring.DirectLimit level fun _ _ h ↦ transition h)

namespace FiniteEtaleTorsorTower

attribute [instance] preorder isDirectedOrder nonempty instGroup finite inverseSystem commRing
  algebra mulSemiringAction smulCommClass isFiniteEtaleTorsor directedSystem

section Functoriality

variable {A : Type u} [CommRing A] (T : FiniteEtaleTorsorTower A) {i j k : T.ι}

/-- The group surjection `π` along `i ≤ i` is the identity. -/
@[simp]
theorem π_self (h : i ≤ i) (g : T.G i) : T.π h g = g :=
  InverseSystem.map_self (f := fun _ _ h ↦ ⇑(T.π h)) g

/-- The group surjections `π` compose. -/
@[simp]
theorem π_π (hij : i ≤ j) (hjk : j ≤ k) (g : T.G k) :
    T.π hij (T.π hjk g) = T.π (hij.trans hjk) g :=
  InverseSystem.map_map (f := fun _ _ h ↦ ⇑(T.π h)) hij hjk g

/-- The group surjection `π` along `i ≤ i` is the identity homomorphism. -/
theorem π_self_eq_id (h : i ≤ i) : T.π h = MonoidHom.id (T.G i) :=
  MonoidHom.ext (T.π_self h)

/-- The group surjections `π` compose, as homomorphisms. -/
@[simp]
theorem π_comp_π (hij : i ≤ j) (hjk : j ≤ k) : (T.π hij).comp (T.π hjk) = T.π (hij.trans hjk) :=
  MonoidHom.ext (T.π_π hij hjk)

/-- The transition map along `i ≤ i` is the identity. -/
@[simp]
theorem transition_self (h : i ≤ i) (a : T.level i) : T.transition h a = a :=
  DirectedSystem.map_self (f := fun _ _ h ↦ ⇑(T.transition h)) a

/-- The transition maps compose. -/
@[simp]
theorem transition_transition (hij : i ≤ j) (hjk : j ≤ k) (a : T.level i) :
    T.transition hjk (T.transition hij a) = T.transition (hij.trans hjk) a :=
  DirectedSystem.map_map (f := fun _ _ h ↦ ⇑(T.transition h)) hij hjk a

/-- The transition map along `i ≤ i` is the identity algebra map. -/
theorem transition_self_eq_id (h : i ≤ i) : T.transition h = AlgHom.id A (T.level i) :=
  AlgHom.ext (T.transition_self h)

/-- The transition maps compose, as algebra maps. -/
@[simp]
theorem transition_comp_transition (hij : i ≤ j) (hjk : j ≤ k) :
    (T.transition hjk).comp (T.transition hij) = T.transition (hij.trans hjk) :=
  AlgHom.ext (T.transition_transition hij hjk)

end Functoriality

section Level

variable {A : Type u} [CommRing A] (T : FiniteEtaleTorsorTower A)

/-- The levels of a finite étale torsor tower are finite modules over the base. -/
instance finite_level (i : T.ι) : Module.Finite A (T.level i) :=
  Algebra.IsFiniteEtaleTorsor.finite (G := T.G i)

/-- The levels of a finite étale torsor tower are étale over the base. -/
instance etale_level (i : T.ι) : _root_.Algebra.Etale A (T.level i) :=
  Algebra.IsFiniteEtaleTorsor.etale (G := T.G i)

end Level

section Colimit

variable {A : Type u} [CommRing A] (T : FiniteEtaleTorsorTower A) {i j : T.ι}

/-- The colimit `A_∞ = colim_i level i` of the levels of a finite étale torsor tower. -/
abbrev colim : Type _ :=
  Ring.DirectLimit T.level fun _ _ h ↦ T.transition h

/-- The colimit of a finite étale torsor tower has no nonsplit finite étale covers. -/
instance isFiniteEtaleSplit_colim : IsFiniteEtaleSplit T.colim :=
  T.isFiniteEtaleSplit

/-- The canonical ring homomorphism from level `i` of a finite étale torsor tower to its
colimit. -/
noncomputable def toColim (i : T.ι) : T.level i →+* T.colim :=
  Ring.DirectLimit.of _ _ i

/-- The map from level `i` to the colimit is the canonical map `Ring.DirectLimit.of` into the
direct limit. -/
theorem toColim_def (i : T.ι) : T.toColim i = Ring.DirectLimit.of _ _ i :=
  (rfl)

/-- The maps to the colimit are compatible with the transition maps. -/
@[simp]
theorem toColim_transition (h : i ≤ j) (a : T.level i) :
    T.toColim j (T.transition h a) = T.toColim i a :=
  Ring.DirectLimit.of_f h a

/-- Every element of the colimit comes from some level. -/
theorem exists_toColim (x : T.colim) : ∃ i a, T.toColim i a = x := by
  obtain ⟨i, a, rfl⟩ := Ring.DirectLimit.exists_of x
  exact ⟨i, a, by rw [toColim_def]⟩

/-- The colimit of a finite étale torsor tower is an `A`-algebra through any of its levels
(`algebraMap_colim_apply`). -/
noncomputable instance algebraColim : _root_.Algebra A T.colim :=
  ((T.toColim (Classical.arbitrary T.ι)).comp (algebraMap A (T.level _))).toAlgebra

/-- The structure map `A → A_∞` factors through every level. -/
theorem algebraMap_colim_apply (i : T.ι) (a : A) :
    algebraMap A T.colim a = T.toColim i (algebraMap A (T.level i) a) := by
  obtain ⟨k, hk₀, hk⟩ := exists_ge_ge (Classical.arbitrary T.ι) i
  rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, ← T.toColim_transition hk₀,
    ← T.toColim_transition hk, AlgHom.commutes, AlgHom.commutes]

/-- The canonical map from level `i` to the colimit, as an `A`-algebra map. -/
noncomputable def toColimAlgHom (i : T.ι) : T.level i →ₐ[A] T.colim where
  toRingHom := T.toColim i
  commutes' a := (T.algebraMap_colim_apply i a).symm

/-- The `A`-algebra map from level `i` to the colimit is the canonical ring map `toColim i`. -/
@[simp]
theorem toColimAlgHom_apply (i : T.ι) (a : T.level i) : T.toColimAlgHom i a = T.toColim i a :=
  (rfl)

/-- The `A`-algebra maps to the colimit are compatible with the transition maps. -/
@[simp]
theorem toColimAlgHom_comp_transition (h : i ≤ j) :
    (T.toColimAlgHom j).comp (T.transition h) = T.toColimAlgHom i :=
  AlgHom.ext (T.toColim_transition h)

end Colimit

section Transition

variable {A : Type u} [CommRing A] (T : FiniteEtaleTorsorTower A) {i j : T.ι} (h : i ≤ j)

/-- For `i ≤ j`, the kernel of `π h : G j →* G i` acts on `level j` by `level i`-algebra
automorphisms, for the `level i`-algebra structure given by the transition map. -/
theorem smulCommClass_ker :
    letI := (T.transition h).toAlgebra
    SMulCommClass (T.π h).ker (T.level i) (T.level j) :=
  letI := (T.transition h).toAlgebra
  Algebra.smulCommClass_ker (π := T.π h) fun g a ↦ (T.transition_smul h g a).symm

/-- **Transitions are torsors.** For `i ≤ j`, the transition map makes `level j` a finite étale
torsor over `level i` under the kernel of `π h : G j →* G i`. -/
theorem transition_isFiniteEtaleTorsor :
    letI := (T.transition h).toAlgebra
    haveI := T.smulCommClass_ker h
    Algebra.IsFiniteEtaleTorsor (T.π h).ker (T.level i) (T.level j) := by
  let := (T.transition h).toAlgebra
  have : IsScalarTower A (T.level i) (T.level j) := .of_algHom (T.transition h)
  exact Algebra.IsFiniteEtaleTorsor.of_surjective (A := A) (T.π_surjective h)
    fun g a ↦ (T.transition_smul h g a).symm

/-- The transition maps of a finite étale torsor tower are injective. -/
theorem transition_injective : Function.Injective (T.transition h) := by
  let := (T.transition h).toAlgebra
  have := T.smulCommClass_ker h
  have := (T.transition_isFiniteEtaleTorsor h).faithfullyFlat
  -- The transition map is the algebra map of the induced `level i`-algebra structure.
  have hinj := FaithfulSMul.algebraMap_injective (T.level i) (T.level j)
  rw [RingHom.algebraMap_toAlgebra] at hinj
  exact hinj

/-- The maps from the levels of a finite étale torsor tower to its colimit are injective. -/
theorem toColim_injective (i : T.ι) : Function.Injective (T.toColim i) := by
  rw [toColim_def]
  exact Ring.DirectLimit.of_injective (G := T.level) (fun _ _ h ↦ (T.transition h).toRingHom)
    (fun _ _ h ↦ T.transition_injective h) i

end Transition

end FiniteEtaleTorsorTower

end TauCeti
