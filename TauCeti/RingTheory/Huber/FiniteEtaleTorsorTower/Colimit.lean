/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Etale.Torsor.Tower.Action
public import TauCeti.RingTheory.Huber.FiniteEtaleTorsorTower.Level
public import TauCeti.RingTheory.Huber.Uniform

import TauCeti.RingTheory.Etale.Torsor.Tower.Colimit
import TauCeti.RingTheory.Huber.DirectLimit
import TauCeti.RingTheory.Huber.LocalizationTopology.Away
import TauCeti.RingTheory.Huber.OpenIdeal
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

The uniformity, the pair and its universal property are the case `A₀ᵢ = A_i°` of the results on
directed colimits of Tate pairs in `TauCeti.RingTheory.Huber.DirectLimit`.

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

/-! ### The topology on the colimit -/

variable [IsTateRing A]

/-- The subring `colim_i A_i°` of the colimit `A_∞` of a finite étale torsor tower: the union of
the images of the power-bounded subrings of the levels. -/
noncomputable def colimPowerBounded : Subring T.colim :=
  ⨆ i, (powerBoundedSubring (T.level i)).map (T.toColim i)

/-- `colim_i A_i°` is the supremum of the images of the power-bounded subrings of the levels. -/
theorem colimPowerBounded_def :
    T.colimPowerBounded = ⨆ i, (powerBoundedSubring (T.level i)).map (T.toColim i) :=
  (rfl)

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
  rw [colimPowerBounded_def]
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

/-- The images of the power-bounded subrings of the levels lie in `colim_i A_i°`. -/
private theorem toColim_mem_of_mem_powerBoundedSubring (i : T.ι) (a : T.level i)
    (ha : a ∈ powerBoundedSubring (T.level i)) : T.toColim i a ∈ T.colimPowerBounded :=
  T.toColim_mem_colimPowerBounded (mem_powerBoundedSubring.mp ha)

/-- Every element of `colim_i A_i°` comes from the power-bounded subring of a level. -/
private theorem exists_mem_powerBoundedSubring_toColim (x : T.colim)
    (hx : x ∈ T.colimPowerBounded) :
    ∃ i, ∃ a ∈ powerBoundedSubring (T.level i), T.toColim i a = x := by
  simpa only [mem_powerBoundedSubring] using T.mem_colimPowerBounded.mp hx

omit [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A] in
/-- Elements of a level with the same image in `A_∞` agree at a later level. -/
private theorem exists_transition_eq_of_toColim_eq (i : T.ι) (a b : T.level i)
    (hab : T.toColim i a = T.toColim i b) :
    ∃ j, ∃ h : i ≤ j, T.transition h a = T.transition h b :=
  ⟨i, le_rfl, congrArg _ (T.toColim_injective i hab)⟩

/-- `A_∞` is the localisation of `colim_i A_i°` away from a pseudouniformiser of `A`. -/
private theorem isLocalization_away_colim {ϖ : A} (hϖ : IsPseudoUniformizer ϖ) :
    IsLocalization.Away (⟨_, T.algebraMap_mem_colimPowerBounded hϖ⟩ : T.colimPowerBounded)
      T.colim :=
  DirectLimit.isLocalization_away (t := fun _ _ h ↦ (T.transition h).toRingHom)
    (φ := T.toColim) (fun _ _ h a ↦ T.toColim_transition h a)
    (fun _ _ h ↦ T.continuous_transition h) (fun i ↦ powerBoundedSubring (T.level i))
    (fun _ ↦ isOpen_powerBoundedSubring _) T.toColim_mem_of_mem_powerBoundedSubring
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
    (fun _ ↦ isOpen_powerBoundedSubring _) T.toColim_mem_of_mem_powerBoundedSubring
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
    IsRingOfIntegralElements T.colimPowerBounded :=
  have ⟨ϖ, hϖ, h⟩ := T.exists_hasBasis_awayNhd
  DirectLimit.isRingOfIntegralElements_ringOfDefinition_of_hasBasis
    (t := fun _ _ h ↦ (T.transition h).toRingHom) (φ := T.toColim)
    (fun _ _ h a ↦ T.toColim_transition h a) (fun _ _ h ↦ T.continuous_transition h)
    (fun i ↦ powerBoundedSubring (T.level i)) (fun _ ↦ isOpen_powerBoundedSubring _)
    T.toColim_mem_of_mem_powerBoundedSubring
    (hϖ.map (continuous_algebraMap A (T.level (Classical.arbitrary T.ι))))
    (T.algebraMap_colim_apply _ ϖ) h T.exists_toColim T.exists_transition_eq_of_toColim_eq
    T.exists_mem_powerBoundedSubring_toColim
    fun _ _ h _ ha ↦ T.transition_mem_powerBoundedSubring h ha

/-- **`ϖ A_∞° ⊆ colim_i A_i°`** for every topologically nilpotent `ϖ ∈ A`. -/
theorem algebraMap_mul_mem_colimPowerBounded {ϖ : A} (hϖ : IsTopologicallyNilpotent ϖ)
    {x : T.colim} (hx : IsPowerBounded x) :
    algebraMap A T.colim ϖ * x ∈ T.colimPowerBounded := by
  obtain ⟨ϖ₀, hϖ₀, h⟩ := T.exists_hasBasis_awayNhd
  let i := Classical.arbitrary T.ι
  rw [T.algebraMap_colim_apply i]
  exact DirectLimit.map_mul_mem_of_hasBasis
    (t := fun _ _ h ↦ (T.transition h).toRingHom) (φ := T.toColim)
    (fun _ _ h a ↦ T.toColim_transition h a) (fun _ _ h ↦ T.continuous_transition h)
    (fun i ↦ powerBoundedSubring (T.level i)) (fun _ ↦ isOpen_powerBoundedSubring _)
    T.toColim_mem_of_mem_powerBoundedSubring
    (hϖ₀.map (continuous_algebraMap A (T.level i)))
    (T.algebraMap_colim_apply i ϖ₀) h T.exists_toColim T.exists_transition_eq_of_toColim_eq
    T.exists_mem_powerBoundedSubring_toColim
    (fun _ _ h _ ha ↦ T.transition_mem_powerBoundedSubring h ha)
    (hϖ.map (continuous_algebraMap A (T.level i))) hx

/-- **The colimit of a finite étale torsor tower over a Tate ring is uniform.** The base and the
levels need not be uniform. -/
instance isUniform_colim : IsUniform T.colim :=
  have ⟨ϖ, hϖ, h⟩ := T.exists_hasBasis_awayNhd
  DirectLimit.isUniform_of_hasBasis
    (t := fun _ _ h ↦ (T.transition h).toRingHom) (φ := T.toColim)
    (fun _ _ h a ↦ T.toColim_transition h a) (fun _ _ h ↦ T.continuous_transition h)
    (fun i ↦ powerBoundedSubring (T.level i)) (fun _ ↦ isOpen_powerBoundedSubring _)
    T.toColim_mem_of_mem_powerBoundedSubring
    (hϖ.map (continuous_algebraMap A (T.level (Classical.arbitrary T.ι))))
    (T.algebraMap_colim_apply _ ϖ) h T.exists_toColim T.exists_transition_eq_of_toColim_eq
    T.exists_mem_powerBoundedSubring_toColim
    fun _ _ h _ ha ↦ T.transition_mem_powerBoundedSubring h ha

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

/-- `ϖ • colim_i A_i°` lies in the union of the plus rings of the levels, as `ϖ a` is
topologically nilpotent for a power-bounded element `a` of a level. -/
private theorem algebraMap_mul_mem_iSup_levelPair_plus {ϖ : A} (hϖ : IsTopologicallyNilpotent ϖ)
    {x : T.colim} (hx : x ∈ T.colimPowerBounded) :
    algebraMap A T.colim ϖ * x ∈ ⨆ i, (T.levelPair P i).plus.map (T.toColim i) := by
  obtain ⟨i, a, ha, rfl⟩ := T.mem_colimPowerBounded.mp hx
  refine (T.mem_iSup_levelPair_plus P).mpr ⟨i, ϖ • a, ?_, ?_⟩
  · refine (T.levelPair P i).isRingOfIntegralElements.mem_of_isTopologicallyNilpotent ?_
    rw [Algebra.smul_def, mul_comm]
    exact ha.isTopologicallyNilpotent_mul (hϖ.map (continuous_algebraMap A (T.level i)))
  · rw [← toColimAlgHom_apply, map_smul, Algebra.smul_def, toColimAlgHom_apply]

/-- **The Huber pair `(A_∞, A_∞⁺)` of the colimit of a finite étale torsor tower**, where `A_∞⁺`
is the union of the images of the plus rings `A_i⁺` of the levels. -/
noncomputable def colimPair : Pair T.colim :=
  have hϖ := (IsTateRing.exists_isPseudoUniformizer (A := A)).choose_spec
  haveI := T.isLocalization_away_colim hϖ
  have (i : T.ι) := (T.levelPair P i).isRingOfIntegralElements.isIntegrallyClosedIn
  DirectLimit.pair (t := fun _ _ h ↦ (T.transition h).toRingHom) (φ := T.toColim)
    (fun _ _ h a ↦ T.toColim_transition h a) (fun _ _ h ↦ T.continuous_transition h)
    (fun i ↦ powerBoundedSubring (T.level i)) (fun _ ↦ isOpen_powerBoundedSubring _)
    T.toColim_mem_of_mem_powerBoundedSubring
    (hϖ.map (continuous_algebraMap A (T.level (Classical.arbitrary T.ι))))
    (T.algebraMap_colim_apply _ _) hasBasis_nhds_zero_awayTopology T.exists_toColim
    T.exists_transition_eq_of_toColim_eq (fun i ↦ (T.levelPair P i).plus)
    (fun i _ ha ↦ (T.levelPair P i).isRingOfIntegralElements.isPowerBounded_of_mem ha)
    (fun _ _ h _ ha ↦ T.transition_mem_levelPair_plus P h ha)
    (Lplus := ⨆ i, (T.levelPair P i).plus.map (T.toColim i))
    (fun i a ha ↦ (T.mem_iSup_levelPair_plus P).mpr ⟨i, a, ha, rfl⟩)
    (fun _ hx ↦ (T.mem_iSup_levelPair_plus P).mp hx) (n := 1) fun x hx ↦ by
      rw [pow_one]
      exact T.algebraMap_mul_mem_iSup_levelPair_plus P hϖ.isTopologicallyNilpotent hx

/-- The plus ring `A_∞⁺` is the supremum of the images of the plus rings of the levels. -/
theorem colimPair_plus : (T.colimPair P).plus = ⨆ i, (T.levelPair P i).plus.map (T.toColim i) := by
  have (i : T.ι) := (T.levelPair P i).isRingOfIntegralElements.isIntegrallyClosedIn
  rw [colimPair]
  exact DirectLimit.pair_plus ..

/-- An element of `A_∞` lies in `A_∞⁺` if and only if it is the image of an element of the plus
ring of some level. -/
@[simp]
theorem mem_colimPair_plus {x : T.colim} :
    x ∈ (T.colimPair P).plus ↔ ∃ i, ∃ a ∈ (T.levelPair P i).plus, T.toColim i a = x := by
  rw [colimPair_plus]
  exact T.mem_iSup_levelPair_plus P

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
  DirectLimit.hom_ext (φ := T.toColim) T.exists_toColim fun i ↦ by
    simpa using congr(($(h i)).toRingHom)

variable [IsUniform B] (f : ∀ i, Pair.Hom (T.levelPair P i) V)
  (hf : ∀ ⦃i j⦄ (h : i ≤ j), (f j).comp (T.transitionHom P h) = f i)

/-- **The universal property of `(A_∞, A_∞⁺)`.** A compatible family of morphisms of Huber pairs
`(A_i, A_i⁺) → (B, B⁺)` into a uniform Huber pair induces a morphism `(A_∞, A_∞⁺) → (B, B⁺)`. -/
noncomputable def colimPairLift : Pair.Hom (T.colimPair P) V :=
  have hϖ := (IsTateRing.exists_isPseudoUniformizer (A := A)).choose_spec
  haveI := T.isLocalization_away_colim hϖ
  DirectLimit.pairLift (t := fun _ _ h ↦ (T.transition h).toRingHom) (φ := T.toColim)
    (fun _ _ h a ↦ T.toColim_transition h a) f
    (fun _ _ h a ↦ by simpa using congr(($(hf h)).toRingHom a))
    T.exists_toColim T.exists_transition_eq_of_toColim_eq
    (A₀ := fun i ↦ powerBoundedSubring (T.level i))
    (fun _ _ ha ↦ mem_powerBoundedSubring.mp ha) T.exists_mem_powerBoundedSubring_toColim
    (hϖ.map (continuous_algebraMap A
      (T.level (Classical.arbitrary T.ι)))).isTopologicallyNilpotent
    (T.algebraMap_colim_apply _ _) hasBasis_nhds_zero_awayTopology
    fun _ hx ↦ (T.mem_colimPair_plus P).mp hx

/-- The morphism induced by a compatible family is given on the image of a level by the member of
the family at that level. -/
@[simp]
theorem colimPairLift_toRingHom_toColim (i : T.ι) (a : T.level i) :
    (T.colimPairLift f hf).toRingHom (T.toColim i a) = (f i).toRingHom a := by
  rw [colimPairLift]
  exact DirectLimit.pairLift_toRingHom_map (φ := T.toColim) (i := i) (a := a) ..

/-- The morphism induced by a compatible family restricts to the family on the levels. -/
@[simp]
theorem colimPairLift_comp_toColimHom (i : T.ι) :
    (T.colimPairLift f hf).comp (T.toColimHom P i) = f i :=
  Pair.Hom.ext <| RingHom.ext fun a ↦ by simp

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
