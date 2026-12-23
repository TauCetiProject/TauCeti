/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.MappingPath.Composition
public import TauCeti.Topology.Homotopy.PiFinite.Basic
import TauCeti.Topology.Homotopy.SerreFibration.Connected
import TauCeti.Topology.Homotopy.SerreFibration.PiFinite

/-!
# π-finite maps and the homotopy diagonal

A map is π-finite when its homotopy fibres are π-finite. The truncation level can vary
across components of the target. Over a π-finite space this is equivalent to π-finiteness
of the source.

For the induction defining higher norms, the key property is that the diagonal of an
`m`-finite map into its homotopy self-pullback is `(m - 1)`-finite. The more general
bound for a factor of a composite is the fibre bound applied to the map of homotopy
fibres. The same sequence gives stability under composition.

## References

* S. Carmeli, T. M. Schlank and L. Yanovski, *Ambidexterity in Chromatic Homotopy Theory*,
  §3.1, Definitions 3.1.3 and 3.1.5.
-/

public section

universe u

open TauCeti TauCeti.TopCat

namespace ContinuousMap

section

variable {X Y X' Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace X'] [TopologicalSpace Y'] {f : C(X, Y)} {m n : ℤ}

/-- An `m`-finite map has `m`-finite homotopy fibres. -/
def IsPiFiniteOfLevel (f : C(X, Y)) (m : ℤ) : Prop :=
  ∀ y, TauCeti.IsPiFiniteOfLevel m (MappingPathFiber f y)

/-- A π-finite map has π-finite homotopy fibres, with no common bound required. -/
def IsPiFinite (f : C(X, Y)) : Prop :=
  ∀ y, TauCeti.IsPiFinite (MappingPathFiber f y)

theorem isPiFiniteOfLevel_iff :
    f.IsPiFiniteOfLevel m ↔ ∀ y, TauCeti.IsPiFiniteOfLevel m (MappingPathFiber f y) :=
  Iff.rfl

theorem isPiFinite_iff : f.IsPiFinite ↔ ∀ y, TauCeti.IsPiFinite (MappingPathFiber f y) :=
  Iff.rfl

theorem IsPiFiniteOfLevel.mono (hf : f.IsPiFiniteOfLevel m) (hmn : m ≤ n) :
    f.IsPiFiniteOfLevel n :=
  fun y ↦ (hf y).mono hmn

theorem IsPiFiniteOfLevel.isPiFinite (hf : f.IsPiFiniteOfLevel m) : f.IsPiFinite :=
  fun y ↦ (hf y).isPiFinite

variable {a : C(X', X)} {b : C(Y', Y)} {f' : C(X', Y')}
  {H : (f.comp a).Homotopy (b.comp f')}

/-- Base change in a homotopy-cartesian square preserves the finiteness level. -/
theorem IsPiFiniteOfLevel.baseChange (hf : f.IsPiFiniteOfLevel m)
    (h : H.IsHomotopyCartesian) : f'.IsPiFiniteOfLevel m :=
  fun y ↦ ((H.isHomotopyCartesian_iff_forall_mappingPathFiber.mp h y).isPiFiniteOfLevel_iff
    m).mpr (hf (b y))

/-- A homotopy pullback of a π-finite map is π-finite. -/
theorem IsPiFinite.baseChange (hf : f.IsPiFinite) (h : H.IsHomotopyCartesian) : f'.IsPiFinite :=
  fun y ↦ ((H.isHomotopyCartesian_iff_forall_mappingPathFiber.mp h y).isPiFinite_iff).mpr
    (hf (b y))

end

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {f : C(X, Y)} {g : C(Y, Z)} {m n : ℤ}

/-- A map from an `m`-finite space to an `n`-finite space is `max m (n - 1)`-finite. -/
theorem isPiFiniteOfLevel_of_source_target (f : C(X, Y))
    (hX : TauCeti.IsPiFiniteOfLevel m X) (hY : TauCeti.IsPiFiniteOfLevel n Y) :
    f.IsPiFiniteOfLevel (max m (n - 1)) := by
  have hp : serreFibrations (_root_.TopCat.ofHom (MappingPathSpace.endpoint f)) :=
    (MappingPathSpace.isHurewiczFibration_endpoint.{0} f).mem_serreFibrations
  have hE := ((MappingPathSpace.isWeakHomotopyEquivalence_incl f).isPiFiniteOfLevel_iff m).mp hX
  intro y
  exact ((MappingPathFiber.endpointHomeomorph f y).isWeakHomotopyEquivalence.isPiFiniteOfLevel_iff
    _).mpr (isPiFiniteOfLevel_fiber_of_mem_serreFibrations hp hE hY y)

/-- Over an `m`-finite target a map is `m`-finite exactly when its source is. -/
theorem isPiFiniteOfLevel_iff_of_target (f : C(X, Y)) (hY : TauCeti.IsPiFiniteOfLevel m Y) :
    f.IsPiFiniteOfLevel m ↔ TauCeti.IsPiFiniteOfLevel m X := by
  have hp : serreFibrations (_root_.TopCat.ofHom (MappingPathSpace.endpoint f)) :=
    (MappingPathSpace.isHurewiczFibration_endpoint.{0} f).mem_serreFibrations
  rw [(MappingPathSpace.isWeakHomotopyEquivalence_incl f).isPiFiniteOfLevel_iff m,
    isPiFiniteOfLevel_iff_of_mem_serreFibrations hp hY]
  exact forall_congr' fun y ↦
    (MappingPathFiber.endpointHomeomorph f y).isWeakHomotopyEquivalence.isPiFiniteOfLevel_iff m

/-- Over a π-finite target a map is π-finite exactly when its source is. -/
theorem isPiFinite_iff_of_target (f : C(X, Y)) (hY : TauCeti.IsPiFinite Y) :
    f.IsPiFinite ↔ TauCeti.IsPiFinite X := by
  have hp : serreFibrations (_root_.TopCat.ofHom (MappingPathSpace.endpoint f)) :=
    (MappingPathSpace.isHurewiczFibration_endpoint.{0} f).mem_serreFibrations
  rw [(MappingPathSpace.isWeakHomotopyEquivalence_incl f).isPiFinite_iff,
    isPiFinite_iff_of_mem_serreFibrations hp hY]
  exact forall_congr' fun y ↦
    (MappingPathFiber.endpointHomeomorph f y).isWeakHomotopyEquivalence.isPiFinite_iff

/-- The bottom level of the induction on maps consists of weak homotopy equivalences. -/
@[simp]
theorem isPiFiniteOfLevel_neg_two_iff (f : C(X, Y)) :
    f.IsPiFiniteOfLevel (-2) ↔ f.IsWeakHomotopyEquivalence := by
  have hp : serreFibrations (_root_.TopCat.ofHom (MappingPathSpace.endpoint f)) :=
    (MappingPathSpace.isHurewiczFibration_endpoint.{0} f).mem_serreFibrations
  have h := (MappingPathSpace.isWeakHomotopyEquivalence_incl f).precomp_iff
    (g := MappingPathSpace.endpoint f)
  rw [MappingPathSpace.endpoint_comp_incl] at h
  refine Iff.trans ?_ (h.trans (isWeakHomotopyEquivalence_iff_of_mem_serreFibrations hp)).symm
  exact forall_congr' fun y ↦
    ((MappingPathFiber.endpointHomeomorph f y).isWeakHomotopyEquivalence.isPiFiniteOfLevel_iff
      (-2)).trans TauCeti.isPiFiniteOfLevel_neg_two_iff

/-- Weak homotopy equivalences have finite homotopy fibres at every level. -/
theorem IsWeakHomotopyEquivalence.isPiFiniteOfLevel (hf : f.IsWeakHomotopyEquivalence)
    (m : ℤ) : f.IsPiFiniteOfLevel m := by
  intro y
  have h := (ContinuousMap.isPiFiniteOfLevel_neg_two_iff f).mpr hf y
  obtain ⟨hne, ht⟩ := TauCeti.isPiFiniteOfLevel_neg_two_iff.mp h
  exact ⟨fun _ ↦ hne, h.finite, fun e k _ ↦ ht e k⟩

/-- Composites of `m`-finite maps are `m`-finite. -/
theorem IsPiFiniteOfLevel.comp (hg : g.IsPiFiniteOfLevel m) (hf : f.IsPiFiniteOfLevel m) :
    (g.comp f).IsPiFiniteOfLevel m := by
  intro z
  have h := (MappingPathFiber.isHomotopyCartesian_proj_comp f g z).symm
  exact (isPiFiniteOfLevel_iff_of_target _ (hg z)).mp
    (hf.baseChange ((isHomotopyCartesian_iff_homotopy _).mp h))

/-- Composites of π-finite maps are π-finite, even without uniform fibre bounds. -/
theorem IsPiFinite.comp (hg : g.IsPiFinite) (hf : f.IsPiFinite) :
    (g.comp f).IsPiFinite := by
  intro z
  have h := (MappingPathFiber.isHomotopyCartesian_proj_comp f g z).symm
  exact (isPiFinite_iff_of_target _ (hg z)).mp
    (hf.baseChange ((isHomotopyCartesian_iff_homotopy _).mp h))

/-- At a single point the bound on the fibre of `f` only involves the two fibres over
`g y`. This allows the levels to vary across the target. -/
theorem isPiFiniteOfLevel_fiber_of_comp (f : C(X, Y)) (g : C(Y, Z)) (y : Y)
    (hg : TauCeti.IsPiFiniteOfLevel n (MappingPathFiber g (g y)))
    (hgf : TauCeti.IsPiFiniteOfLevel m (MappingPathFiber (g.comp f) (g y))) :
    TauCeti.IsPiFiniteOfLevel (max m (n - 1)) (MappingPathFiber f y) := by
  let q : MappingPathFiber g (g y) := ⟨(y, .const _ (g y)), rfl, rfl⟩
  have h := (MappingPathFiber.isHomotopyCartesian_proj_comp f g (g y)).symm
  have he := (isHomotopyCartesian_iff_forall_mappingPathFiber _).mp h q
  have hy : MappingPathFiber.proj g (g y) q = y := MappingPathFiber.proj_apply g (g y) q
  rw [← hy]
  exact (he.isPiFiniteOfLevel_iff _).mp
    (isPiFiniteOfLevel_of_source_target _ hgf hg q)

/-- If `g` is `n`-finite and `g ∘ f` is `m`-finite, then `f` is `max m (n - 1)`-finite. -/
theorem IsPiFiniteOfLevel.of_comp (hg : g.IsPiFiniteOfLevel n)
    (hgf : (g.comp f).IsPiFiniteOfLevel m) : f.IsPiFiniteOfLevel (max m (n - 1)) :=
  fun y ↦ isPiFiniteOfLevel_fiber_of_comp f g y (hg (g y)) (hgf (g y))

/-- With a π-finite second map, the composite is π-finite exactly when the first map is. -/
theorem IsPiFinite.comp_iff (hg : g.IsPiFinite) :
    (g.comp f).IsPiFinite ↔ f.IsPiFinite := by
  refine ⟨fun hgf y ↦ ?_, hg.comp⟩
  obtain ⟨m, hm⟩ := isPiFinite_iff_exists_level.mp (hgf (g y))
  obtain ⟨n, hn⟩ := isPiFinite_iff_exists_level.mp (hg (g y))
  exact (isPiFiniteOfLevel_fiber_of_comp f g y hn hm).isPiFinite

/-- The homotopy diagonal of an `m`-finite map is `(m - 1)`-finite. In particular,
at level `-1` the diagonal is a weak homotopy equivalence. -/
theorem IsPiFiniteOfLevel.diagonal (hf : f.IsPiFiniteOfLevel m) :
    (HomotopyPullback.liftStrict (f := f) (g := f) (α := .id X) (β := .id X)
      rfl).IsPiFiniteOfLevel (m - 1) := by
  have hp : (HomotopyPullback.snd f f).IsPiFiniteOfLevel m := by
    intro x
    have h := (HomotopyPullback.isHurewiczFibration_snd f f : IsHurewiczFibration.{0} _)
    exact ((h.isWeakHomotopyEquivalence_ofFiber x).isPiFiniteOfLevel_iff m).mp
      (((HomotopyPullback.sndFiberHomeomorph f f x).isWeakHomotopyEquivalence.isPiFiniteOfLevel_iff
        m).mpr (hf (f x)))
  refine (hp.of_comp (m := m - 1) ?_).mono (max_le le_rfl le_rfl)
  rw [HomotopyPullback.snd_comp_liftStrict]
  exact IsWeakHomotopyEquivalence.id.isPiFiniteOfLevel _

end ContinuousMap
