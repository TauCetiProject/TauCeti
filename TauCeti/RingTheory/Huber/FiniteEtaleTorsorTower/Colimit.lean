/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Etale.Torsor.Tower.Action
public import TauCeti.RingTheory.Huber.FiniteEtaleTorsorTower.Level
public import TauCeti.RingTheory.Huber.Uniform

import TauCeti.RingTheory.Huber.DirectLimit
import TauCeti.RingTheory.Huber.LocalizationTopology.Away
import TauCeti.RingTheory.Huber.OpenIdeal
import TauCeti.RingTheory.Huber.Pair.Complete
import TauCeti.Topology.Algebra.GroupAction.InvariantBasis

/-!
# The uniform Huber pair of the colimit of a finite étale torsor tower

Let `(A, A⁺)` be a Huber pair with `A` a Tate ring, and `T` a finite étale torsor tower over `A`
with levels `A_i`, colimit `A_∞ = colim_i A_i` and profinite group `G = lim_i G i`. This file makes
`A_∞` a uniform Tate ring and constructs the Huber pair `(A_∞, A_∞⁺)`.

The topology on `A_∞` is the one for which the union `colim_i A_i°` of the images of the
power-bounded subrings of the levels (`TauCeti.FiniteEtaleTorsorTower.colimPowerBounded`) is open
and carries its `ϖ`-adic topology, for a pseudouniformiser `ϖ` of `A`. It does not depend on `ϖ`:
the sets `ϖⁿ • colim_i A_i°` are a basis of neighbourhoods of zero for every pseudouniformiser `ϖ`
of `A` (`TauCeti.FiniteEtaleTorsorTower.hasBasis_nhds_zero_colim`). In general it is coarser than
the topology obtained from compatible rings of definition of the levels, and `A_∞` need not be
Hausdorff or complete.

As each `A_i°` is integrally closed in `A_i`, the subring `colim_i A_i°` is integrally closed in
`A_∞`. It therefore contains `ϖ x` for every power-bounded `x`, since `ϖ x` is topologically
nilpotent. So `A_∞` is uniform, whether or not the levels are.

With `A_∞⁺ = colim_i A_i⁺`, morphisms from `(A_∞, A_∞⁺)` to a uniform Huber pair `(B, B⁺)`
correspond to compatible families of morphisms `(A_i, A_i⁺) → (B, B⁺)`. Uniformity of `B` cannot be
dropped, because the topology on `A_∞` makes `colim_i A_i°` bounded. The group `G` acts
continuously on `A_∞` and preserves `A_∞⁺`.

## Main definitions

* `TauCeti.FiniteEtaleTorsorTower.colimPowerBounded`: the subring `colim_i A_i°` of `A_∞`.
* `TauCeti.FiniteEtaleTorsorTower.topologicalSpaceColim`: the topology on `A_∞`.
* `TauCeti.FiniteEtaleTorsorTower.colimPair`: the Huber pair `(A_∞, A_∞⁺)`.
* `TauCeti.FiniteEtaleTorsorTower.toColimHom`: the morphisms `(A_i, A_i⁺) → (A_∞, A_∞⁺)`.
* `TauCeti.FiniteEtaleTorsorTower.colimStructureHom`: the structure morphism
  `(A, A⁺) → (A_∞, A_∞⁺)`.
* `TauCeti.FiniteEtaleTorsorTower.colimPairLift`: the morphism out of `(A_∞, A_∞⁺)` given by a
  compatible family of morphisms out of the levels.

## Main results

* `TauCeti.FiniteEtaleTorsorTower.hasBasis_nhds_zero_colim`: the sets `ϖⁿ • colim_i A_i°` form a
  basis of neighbourhoods of zero.
* `TauCeti.FiniteEtaleTorsorTower.isTateRing_colim`,
  `TauCeti.FiniteEtaleTorsorTower.isUniform_colim`: `A_∞` is a uniform Tate ring.
* `TauCeti.FiniteEtaleTorsorTower.algebraMap_mul_mem_colimPowerBounded`:
  `ϖ A_∞° ⊆ colim_i A_i°`.
* `TauCeti.FiniteEtaleTorsorTower.continuousSMul_colim`: the action `G × A_∞ → A_∞` is
  continuous.
* `TauCeti.FiniteEtaleTorsorTower.colimPair_hom_ext`: a morphism out of `(A_∞, A_∞⁺)` is
  determined by its restrictions to the levels.

## References

* P. Scholze, *Étale cohomology of diamonds*, §15, Lemma 15.3 and Proposition 15.4.
* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Lecture 10, Lemma 10.1.6.
-/

public section

universe u

open Topology
open scoped Pointwise

namespace TauCeti.FiniteEtaleTorsorTower

open Huber

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  (T : FiniteEtaleTorsorTower A) {i j : T.ι}

/-! ### Unions of compatible subrings of the levels -/

omit [TopologicalSpace A] [IsTopologicalRing A] in
/-- Membership in the union of the images of a compatible family of subrings of the levels. -/
private theorem mem_iSup_map_toColim {S : ∀ i, Subring (T.level i)}
    (hS : ∀ ⦃i j⦄ (h : i ≤ j), ∀ a ∈ S i, T.transition h a ∈ S j) {x : T.colim} :
    x ∈ ⨆ i, (S i).map (T.toColim i) ↔ ∃ i, ∃ a ∈ S i, T.toColim i a = x := by
  refine (Subring.mem_iSup_of_directed ?_).trans (by simp only [Subring.mem_map])
  refine directed_of_isDirected_le fun i j h ↦ ?_
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨_, hS h a ha, T.toColim_transition h a⟩

omit [TopologicalSpace A] [IsTopologicalRing A] in
/-- The union of the images of a compatible family of integrally closed subrings of the levels is
integrally closed in the colimit. -/
private theorem isIntegrallyClosedIn_iSup_map_toColim {S : ∀ i, Subring (T.level i)}
    [∀ i, IsIntegrallyClosedIn (S i) (T.level i)]
    (hS : ∀ ⦃i j⦄ (h : i ≤ j), ∀ a ∈ S i, T.transition h a ∈ S j) :
    IsIntegrallyClosedIn (⨆ i, (S i).map (T.toColim i) : Subring T.colim) T.colim :=
  DirectLimit.isIntegrallyClosedIn (t := fun _ _ h ↦ (T.transition h).toRingHom)
    (fun _ _ h a ↦ T.toColim_transition h a) T.exists_toColim
    (fun i _ _ hab ↦ ⟨i, le_rfl, congrArg _ (T.toColim_injective i hab)⟩) S
    (fun _ _ h ↦ hS h) (fun i a ha ↦ (T.mem_iSup_map_toColim hS).mpr ⟨i, a, ha, rfl⟩)
    fun _ hx ↦ (T.mem_iSup_map_toColim hS).mp hx

/-! ### The topology on the colimit -/

variable [IsTateRing A]

/-- The subring `colim_i A_i°` of the colimit `A_∞` of a finite étale torsor tower: the union of
the images of the power-bounded subrings of the levels. -/
noncomputable def colimPowerBounded : Subring T.colim :=
  ⨆ i, (powerBoundedSubring (T.level i)).map (T.toColim i)

/-- The transition maps preserve power-boundedness. -/
private theorem transition_mem_powerBoundedSubring (h : i ≤ j) {a : T.level i}
    (ha : a ∈ powerBoundedSubring (T.level i)) :
    T.transition h a ∈ powerBoundedSubring (T.level j) :=
  mem_powerBoundedSubring.mpr <| (mem_powerBoundedSubring.mp ha).map_of_isTateRing
    (f := (T.transition h).toRingHom) (T.continuous_transition h).continuousAt

/-- An element of `A_∞` lies in `colim_i A_i°` if and only if it is the image of a power-bounded
element of some level. -/
theorem mem_colimPowerBounded {x : T.colim} :
    x ∈ T.colimPowerBounded ↔ ∃ i, ∃ a : T.level i, IsPowerBounded a ∧ T.toColim i a = x := by
  rw [colimPowerBounded]
  simpa only [mem_powerBoundedSubring] using T.mem_iSup_map_toColim
    (S := fun i ↦ powerBoundedSubring (T.level i))
    fun _ _ h _ ha ↦ T.transition_mem_powerBoundedSubring h ha

/-- The image of a power-bounded element of a level lies in `colim_i A_i°`. -/
theorem toColim_mem_colimPowerBounded {a : T.level i} (ha : IsPowerBounded a) :
    T.toColim i a ∈ T.colimPowerBounded :=
  T.mem_colimPowerBounded.mpr ⟨i, a, ha, rfl⟩

/-- The subring `colim_i A_i°` is integrally closed in `A_∞`. -/
instance isIntegrallyClosedIn_colimPowerBounded :
    IsIntegrallyClosedIn T.colimPowerBounded T.colim :=
  T.isIntegrallyClosedIn_iSup_map_toColim fun _ _ h _ ha ↦
    T.transition_mem_powerBoundedSubring h ha

/-- The image in `A_∞` of a pseudouniformiser of `A` lies in `colim_i A_i°`. -/
private theorem algebraMap_mem_colimPowerBounded {ϖ : A} (hϖ : IsPseudoUniformizer ϖ) :
    algebraMap A T.colim ϖ ∈ T.colimPowerBounded := by
  let i := Classical.arbitrary T.ι
  rw [T.algebraMap_colim_apply i]
  exact T.toColim_mem_colimPowerBounded (.of_isTopologicallyNilpotent
    (hϖ.map (continuous_algebraMap A (T.level i))).isTopologicallyNilpotent)

/-- `A_∞` is the localisation of `colim_i A_i°` away from a pseudouniformiser of `A`. -/
private theorem isLocalization_away_colim {ϖ : A} (hϖ : IsPseudoUniformizer ϖ) :
    IsLocalization.Away (⟨_, T.algebraMap_mem_colimPowerBounded hϖ⟩ : T.colimPowerBounded)
      T.colim :=
  DirectLimit.isLocalization_away (t := fun _ _ h ↦ (T.transition h).toRingHom)
    (φ := T.toColim) (fun _ _ h a ↦ T.toColim_transition h a)
    (fun _ _ h ↦ T.continuous_transition h) (fun i ↦ powerBoundedSubring (T.level i))
    (fun _ ↦ isOpen_powerBoundedSubring _)
    (fun _ _ ha ↦ T.toColim_mem_colimPowerBounded (mem_powerBoundedSubring.mp ha))
    (hϖ.map (continuous_algebraMap A (T.level (Classical.arbitrary T.ι))))
    (T.algebraMap_colim_apply _ ϖ) T.exists_toColim

/-- **The topology on the colimit of a finite étale torsor tower** over a Tate ring `A`: the ring
topology for which `colim_i A_i°` is open and carries its `ϖ`-adic topology, for a
pseudouniformiser `ϖ` of `A`. It does not depend on `ϖ` (`hasBasis_nhds_zero_colim`). -/
@[no_expose] noncomputable instance topologicalSpaceColim : TopologicalSpace T.colim :=
  haveI := T.isLocalization_away_colim (IsTateRing.exists_isPseudoUniformizer (A := A)).choose_spec
  awayTopology (⟨_, T.algebraMap_mem_colimPowerBounded
    (IsTateRing.exists_isPseudoUniformizer (A := A)).choose_spec⟩ : T.colimPowerBounded) T.colim

/-- The colimit of a finite étale torsor tower over a Tate ring is a topological ring. -/
instance isTopologicalRing_colim : IsTopologicalRing T.colim :=
  haveI := T.isLocalization_away_colim (IsTateRing.exists_isPseudoUniformizer (A := A)).choose_spec
  isTopologicalRing_awayTopology

/-- The defining basis of neighbourhoods of zero, for some pseudouniformiser of `A`. -/
private theorem exists_hasBasis_awayNhd : ∃ (ϖ : A) (hϖ : IsPseudoUniformizer ϖ),
    (𝓝 (0 : T.colim)).HasBasis (fun _ : ℕ ↦ True) fun n ↦
      (awayNhd (⟨_, T.algebraMap_mem_colimPowerBounded hϖ⟩ : T.colimPowerBounded) T.colim n :
        Set T.colim) :=
  have hϖ := (IsTateRing.exists_isPseudoUniformizer (A := A)).choose_spec
  haveI := T.isLocalization_away_colim hϖ
  ⟨_, hϖ, hasBasis_nhds_zero_awayTopology⟩

/-- The subring `colim_i A_i°` is open in `A_∞`. -/
theorem isOpen_colimPowerBounded : IsOpen (T.colimPowerBounded : Set T.colim) :=
  have ⟨_, _, h⟩ := T.exists_hasBasis_awayNhd
  isOpen_subring_of_hasBasis h

/-- The subring `colim_i A_i°` is bounded in `A_∞`. -/
theorem isBounded_colimPowerBounded : IsBounded (T.colimPowerBounded : Set T.colim) :=
  have ⟨_, _, h⟩ := T.exists_hasBasis_awayNhd
  isBounded_subring_of_hasBasis h

/-- **The colimit of a finite étale torsor tower over a Tate ring is a Tate ring.** -/
instance isTateRing_colim : IsTateRing T.colim :=
  have ⟨_, hϖ, h⟩ := T.exists_hasBasis_awayNhd
  haveI := T.isLocalization_away_colim hϖ
  isTateRing_of_hasBasis h

/-- The maps from the levels to the colimit are continuous. -/
@[fun_prop]
theorem continuous_toColim (i : T.ι) : Continuous (T.toColim i) := by
  obtain ⟨ϖ, hϖ, h⟩ := T.exists_hasBasis_awayNhd
  exact DirectLimit.continuous_of_hasBasis (t := fun _ _ h ↦ (T.transition h).toRingHom)
    (φ := T.toColim) (fun _ _ h a ↦ T.toColim_transition h a)
    (fun _ _ h ↦ T.continuous_transition h) (fun i ↦ powerBoundedSubring (T.level i))
    (fun _ ↦ isOpen_powerBoundedSubring _)
    (fun _ _ ha ↦ T.toColim_mem_colimPowerBounded (mem_powerBoundedSubring.mp ha))
    (hϖ.map (continuous_algebraMap A (T.level (Classical.arbitrary T.ι))))
    (T.algebraMap_colim_apply _ ϖ) h i

/-- The structure map `A → A_∞` is continuous. -/
instance continuousSMul_colim_base : ContinuousSMul A T.colim :=
  continuousSMul_of_algebraMap A T.colim <| by
    let i := Classical.arbitrary T.ι
    have h : ⇑(algebraMap A T.colim) = T.toColim i ∘ algebraMap A (T.level i) :=
      funext (T.algebraMap_colim_apply i)
    exact h ▸ (T.continuous_toColim i).comp (continuous_algebraMap A (T.level i))

/-- **The topology on `A_∞`.** For every pseudouniformiser `ϖ` of `A`, the sets
`ϖⁿ • colim_i A_i°` form a basis of neighbourhoods of zero in `A_∞`. -/
theorem hasBasis_nhds_zero_colim {ϖ : A} (hϖ : IsPseudoUniformizer ϖ) :
    (𝓝 (0 : T.colim)).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ ϖ ^ n • (T.colimPowerBounded : Set T.colim) := by
  have hϖ' := hϖ.map (continuous_algebraMap A T.colim)
  have h := hϖ'.hasBasis_nhds_zero (PairOfDefinition.ofIsPseudoUniformizer T.colimPowerBounded
    T.isOpen_colimPowerBounded T.isBounded_colimPowerBounded hϖ'
    (T.algebraMap_mem_colimPowerBounded hϖ))
  have hsmul (a : A) : algebraMap A T.colim a • (T.colimPowerBounded : Set T.colim) =
      a • (T.colimPowerBounded : Set T.colim) :=
    Set.image_congr fun x _ ↦ algebraMap_smul T.colim a x
  simpa only [PairOfDefinition.ofIsPseudoUniformizer_ringOfDefinition, ← map_pow, hsmul] using h

/-! ### Uniformity -/

/-- The subring `colim_i A_i°` is a ring of integral elements of `A_∞`. -/
theorem isRingOfIntegralElements_colimPowerBounded :
    IsRingOfIntegralElements T.colimPowerBounded where
  isOpen := T.isOpen_colimPowerBounded
  isIntegrallyClosedIn := inferInstance
  le_powerBoundedSubring _ hx :=
    mem_powerBoundedSubring.mpr (T.isBounded_colimPowerBounded.isPowerBounded_of_mem hx)

/-- **`ϖ A_∞° ⊆ colim_i A_i°`** for every topologically nilpotent `ϖ ∈ A`. -/
theorem algebraMap_mul_mem_colimPowerBounded {ϖ : A} (hϖ : IsTopologicallyNilpotent ϖ)
    {x : T.colim} (hx : IsPowerBounded x) :
    algebraMap A T.colim ϖ * x ∈ T.colimPowerBounded :=
  T.isRingOfIntegralElements_colimPowerBounded.mem_of_isTopologicallyNilpotent <| by
    rw [mul_comm]
    exact hx.isTopologicallyNilpotent_mul (hϖ.map (continuous_algebraMap A T.colim))

/-- **The colimit of a finite étale torsor tower over a Tate ring is uniform.** The base and the
levels need not be uniform. -/
instance isUniform_colim : IsUniform T.colim :=
  have ⟨_, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := T.colim)
  (T.isRingOfIntegralElements_colimPowerBounded.isUniform_iff_isBounded hϖ).mpr
    T.isBounded_colimPowerBounded

/-! ### The Huber pair of the colimit -/

section Pair

variable (P : Pair A)

/-- The transition maps preserve the plus rings of the levels. -/
private theorem transition_mem_levelPair_plus (h : i ≤ j) {a : T.level i}
    (ha : a ∈ (T.levelPair P i).plus) : T.transition h a ∈ (T.levelPair P j).plus := by
  simpa using (T.transitionHom P h).map_mem_plus a ha

/-- Membership in the union of the plus rings of the levels. -/
private theorem mem_iSup_levelPair_plus {x : T.colim} :
    x ∈ ⨆ i, (T.levelPair P i).plus.map (T.toColim i) ↔
      ∃ i, ∃ a ∈ (T.levelPair P i).plus, T.toColim i a = x :=
  T.mem_iSup_map_toColim fun _ _ h _ ha ↦ T.transition_mem_levelPair_plus P h ha

/-- The union of the plus rings of the levels is open: it contains `ϖ • colim_i A_i°`, as `ϖ a` is
topologically nilpotent for a power-bounded element `a` of a level. -/
private theorem isOpen_iSup_levelPair_plus :
    IsOpen ((⨆ i, (T.levelPair P i).plus.map (T.toColim i) : Subring T.colim) :
      Set T.colim) := by
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  refine AddSubgroup.isOpen_of_mem_nhds
    (⨆ i, (T.levelPair P i).plus.map (T.toColim i) : Subring T.colim).toAddSubgroup (g := 0)
    (Filter.mem_of_superset ((T.hasBasis_nhds_zero_colim hϖ).mem_of_mem (i := 1) trivial) ?_)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨i, a, ha, rfl⟩ := T.mem_colimPowerBounded.mp hx
  refine (T.mem_iSup_levelPair_plus P).mpr ⟨i, ϖ • a, ?_, ?_⟩
  · refine (T.levelPair P i).isRingOfIntegralElements.mem_of_isTopologicallyNilpotent ?_
    rw [Algebra.smul_def, mul_comm]
    exact ha.isTopologicallyNilpotent_mul
      (hϖ.isTopologicallyNilpotent.map (continuous_algebraMap A (T.level i)))
  · simp only [← toColimAlgHom_apply, map_smul, pow_one]

/-- **The Huber pair `(A_∞, A_∞⁺)` of the colimit of a finite étale torsor tower**, where `A_∞⁺`
is the union of the images of the plus rings `A_i⁺` of the levels. -/
noncomputable def colimPair : Pair T.colim where
  plus := ⨆ i, (T.levelPair P i).plus.map (T.toColim i)
  isRingOfIntegralElements :=
    { isOpen := T.isOpen_iSup_levelPair_plus P
      isIntegrallyClosedIn :=
        have (i : T.ι) := (T.levelPair P i).isRingOfIntegralElements.isIntegrallyClosedIn
        T.isIntegrallyClosedIn_iSup_map_toColim fun _ _ h _ ha ↦
          T.transition_mem_levelPair_plus P h ha
      le_powerBoundedSubring := fun x hx ↦ by
        obtain ⟨i, a, ha, rfl⟩ := (T.mem_iSup_levelPair_plus P).mp hx
        exact T.isRingOfIntegralElements_colimPowerBounded.le_powerBoundedSubring
          (T.toColim_mem_colimPowerBounded
            ((T.levelPair P i).isRingOfIntegralElements.isPowerBounded_of_mem ha)) }

/-- An element of `A_∞` lies in `A_∞⁺` if and only if it is the image of an element of the plus
ring of some level. -/
theorem mem_colimPair_plus {x : T.colim} :
    x ∈ (T.colimPair P).plus ↔ ∃ i, ∃ a ∈ (T.levelPair P i).plus, T.toColim i a = x :=
  T.mem_iSup_levelPair_plus P

/-- The canonical map from a level to the colimit, as a morphism of Huber pairs
`(A_i, A_i⁺) → (A_∞, A_∞⁺)`. -/
noncomputable def toColimHom (i : T.ι) : Pair.Hom (T.levelPair P i) (T.colimPair P) where
  toRingHom := T.toColim i
  continuous_toRingHom := T.continuous_toColim i
  map_mem_plus a ha := (T.mem_colimPair_plus P).mpr ⟨i, a, ha, rfl⟩

/-- The underlying map of `toColimHom` is `toColim`. -/
@[simp]
theorem toColimHom_toRingHom (i : T.ι) : (T.toColimHom P i).toRingHom = T.toColim i :=
  (rfl)

/-- The morphisms to `(A_∞, A_∞⁺)` are compatible with the transition morphisms. -/
@[simp]
theorem toColimHom_comp_transitionHom (h : i ≤ j) :
    (T.toColimHom P j).comp (T.transitionHom P h) = T.toColimHom P i :=
  Pair.Hom.ext <| RingHom.ext fun a ↦ by simp

/-- The structure morphism `(A, A⁺) → (A_∞, A_∞⁺)`. -/
noncomputable def colimStructureHom : Pair.Hom P (T.colimPair P) where
  toRingHom := algebraMap A T.colim
  continuous_toRingHom := continuous_algebraMap A T.colim
  map_mem_plus a ha := by
    let i := Classical.arbitrary T.ι
    exact (T.mem_colimPair_plus P).mpr ⟨i, algebraMap A (T.level i) a,
      by simpa using (T.levelStructureHom P i).map_mem_plus a ha,
      (T.algebraMap_colim_apply i a).symm⟩

/-- The underlying map of the structure morphism of the colimit is `algebraMap A A_∞`. -/
@[simp]
theorem colimStructureHom_toRingHom :
    (T.colimStructureHom P).toRingHom = algebraMap A T.colim :=
  (rfl)

/-- The structure morphism of the colimit factors through every level. -/
@[simp]
theorem toColimHom_comp_levelStructureHom (i : T.ι) :
    (T.toColimHom P i).comp (T.levelStructureHom P i) = T.colimStructureHom P :=
  Pair.Hom.ext <| RingHom.ext fun a ↦ by simp [T.algebraMap_colim_apply i]

/-! ### The universal property -/

variable {P} {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
  {V : Pair B}

/-- **Uniqueness.** Two morphisms out of `(A_∞, A_∞⁺)` that agree on every level are equal. -/
theorem colimPair_hom_ext {f g : Pair.Hom (T.colimPair P) V}
    (h : ∀ i, f.comp (T.toColimHom P i) = g.comp (T.toColimHom P i)) : f = g :=
  Pair.Hom.ext <| RingHom.ext fun x ↦ by
    obtain ⟨i, a, rfl⟩ := T.exists_toColim x
    simpa using congr(($(h i)).toRingHom a)

variable [IsUniform B] (f : ∀ i, Pair.Hom (T.levelPair P i) V)
  (hf : ∀ ⦃i j⦄ (h : i ≤ j), (f j).comp (T.transitionHom P h) = f i)

/-- The ring homomorphism out of `A_∞` given by a compatible family of morphisms out of the
levels. -/
private noncomputable def colimLiftRingHom : T.colim →+* B :=
  Ring.DirectLimit.lift _ _ B (fun i ↦ (f i).toRingHom) fun i j h a ↦ by
    simpa using congr(($(hf h)).toRingHom a)

omit [IsUniform B] in
private theorem colimLiftRingHom_toColim (i : T.ι) (a : T.level i) :
    T.colimLiftRingHom f hf (T.toColim i a) = (f i).toRingHom a := by
  rw [toColim_def]
  exact Ring.DirectLimit.lift_of ..

/-- The induced map is continuous: it carries `ϖⁿ • colim_i A_i°` into `ϖⁿ B°`, and `B°` is
bounded. -/
private theorem continuous_colimLiftRingHom : Continuous (T.colimLiftRingHom f hf) := by
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  let i₀ := Classical.arbitrary T.ι
  have hϖB : IsTopologicallyNilpotent (T.colimLiftRingHom f hf (algebraMap A T.colim ϖ)) := by
    rw [T.algebraMap_colim_apply i₀, colimLiftRingHom_toColim]
    exact (hϖ.isTopologicallyNilpotent.map (continuous_algebraMap A (T.level i₀))).map
      (f i₀).continuous_toRingHom
  refine continuous_of_continuousAt_zero _ ?_
  rw [ContinuousAt, map_zero, (T.hasBasis_nhds_zero_colim hϖ).tendsto_left_iff]
  intro U hU
  obtain ⟨n, hn⟩ := (IsUniform.isBounded_powerBoundedSubring (A := B)).exists_pow_mul_subset hϖB hU
  refine ⟨n, trivial, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨i, a, ha, rfl⟩ := T.mem_colimPowerBounded.mp hx
  refine hn ⟨_, rfl, (f i).toRingHom a, ?_, ?_⟩
  · exact mem_powerBoundedSubring.mpr
      (ha.map_of_isTateRing (f i).continuous_toRingHom.continuousAt)
  · simp [Algebra.smul_def, colimLiftRingHom_toColim]

/-- **The universal property of `(A_∞, A_∞⁺)`.** A compatible family of morphisms of Huber pairs
`(A_i, A_i⁺) → (B, B⁺)` into a uniform Huber pair induces a morphism `(A_∞, A_∞⁺) → (B, B⁺)`. -/
noncomputable def colimPairLift : Pair.Hom (T.colimPair P) V where
  toRingHom := T.colimLiftRingHom f hf
  continuous_toRingHom := T.continuous_colimLiftRingHom f hf
  map_mem_plus x hx := by
    obtain ⟨i, a, ha, rfl⟩ := (T.mem_colimPair_plus P).mp hx
    rw [colimLiftRingHom_toColim]
    exact (f i).map_mem_plus a ha

/-- The morphism induced by a compatible family restricts to the family on the levels. -/
@[simp]
theorem colimPairLift_comp_toColimHom (i : T.ι) :
    (T.colimPairLift f hf).comp (T.toColimHom P i) = f i :=
  Pair.Hom.ext <| RingHom.ext fun a ↦ by
    simpa [colimPairLift] using T.colimLiftRingHom_toColim f hf i a

end Pair

/-! ### The action of the limit group -/

/-- The limit group preserves the subring `colim_i A_i°`. -/
instance isInvariantSubring_colimPowerBounded :
    IsInvariantSubring T.group T.colimPowerBounded where
  smul_mem g x hx := by
    obtain ⟨i, a, ha, rfl⟩ := T.mem_colimPowerBounded.mp hx
    rw [smul_toColim]
    exact T.toColim_mem_colimPowerBounded (ha.smul _)

/-- The limit group preserves the plus ring `A_∞⁺`. As it acts continuously, it acts on
`(A_∞, A_∞⁺)` by automorphisms of Huber pairs. -/
instance isInvariantSubring_colimPair_plus (P : Pair A) :
    IsInvariantSubring T.group (T.colimPair P).plus where
  smul_mem g x hx := by
    obtain ⟨i, a, ha, rfl⟩ := (T.mem_colimPair_plus P).mp hx
    rw [smul_toColim]
    exact (T.mem_colimPair_plus P).mpr ⟨i, _, IsInvariantSubring.smul_mem _ ha, rfl⟩

/-- **The action of the limit group on the colimit is continuous**: the action map
`G × A_∞ → A_∞` is continuous for the profinite topology of `G`. -/
instance continuousSMul_colim : ContinuousSMul T.group T.colim := by
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  refine continuousSMul_of_isOpen_stabilizer_of_hasBasis T.isOpen_stabilizer
    (T.hasBasis_nhds_zero_colim hϖ) fun n _ g x hx ↦ ?_
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨g • y, IsInvariantSubring.smul_mem g hy, (smul_comm g (ϖ ^ n) y).symm⟩

end TauCeti.FiniteEtaleTorsorTower
