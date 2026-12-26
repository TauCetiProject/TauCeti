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

universe u v w

open CategoryTheory TauCeti TauCeti.TopCat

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

/-- Homotopic maps have the same finiteness level. -/
theorem IsPiFiniteOfLevel.of_homotopic {g : C(X, Y)} (hf : f.IsPiFiniteOfLevel m)
    (h : f.Homotopic g) : g.IsPiFiniteOfLevel m :=
  fun y ↦ ((h.some.mappingPathFiberHomotopyEquiv y).isWeakHomotopyEquivalence.isPiFiniteOfLevel_iff
    m).mp (hf y)

/-- A map homotopic to a π-finite map is π-finite. -/
theorem IsPiFinite.of_homotopic {g : C(X, Y)} (hf : f.IsPiFinite)
    (h : f.Homotopic g) : g.IsPiFinite :=
  fun y ↦ (h.some.mappingPathFiberHomotopyEquiv y).isWeakHomotopyEquivalence.isPiFinite_iff.mp
    (hf y)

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

variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {f : C(X, Y)} {g : C(Y, Z)} {m n : ℤ}

-- The mapping path space already lies in the common universe. Only the base needs lifting
-- to apply the Serre fibration results in TopCat.
private noncomputable def liftedEndpoint (f : C(X, Y)) :
    _root_.TopCat.of (MappingPathSpace f) ⟶ _root_.TopCat.of (ULift.{u} Y) :=
  _root_.TopCat.ofHom (Homeomorph.ulift.symm.toContinuousMap.comp (MappingPathSpace.endpoint f))

private theorem serreFibrations_liftedEndpoint (f : C(X, Y)) :
    serreFibrations (liftedEndpoint f) :=
  ((Homeomorph.ulift : ULift.{u} Y ≃ₜ Y).symm.isHurewiczFibration.comp
    (MappingPathSpace.isHurewiczFibration_endpoint.{0} f)).mem_serreFibrations

private noncomputable def liftedEndpointFiberHomeomorph (f : C(X, Y)) (y : Y) :
    MappingPathFiber f y ≃ₜ (liftedEndpoint f).fiber (ULift.up y) :=
  (MappingPathFiber.endpointHomeomorph f y).trans
    ((Homeomorph.refl _).subtype fun _ ↦ ULift.up_inj.symm)

/-- A map from an `m`-finite space to an `n`-finite space is `max m (n - 1)`-finite. -/
theorem isPiFiniteOfLevel_of_source_target (f : C(X, Y))
    (hX : TauCeti.IsPiFiniteOfLevel m X) (hY : TauCeti.IsPiFiniteOfLevel n Y) :
    f.IsPiFiniteOfLevel (max m (n - 1)) := by
  have hp := serreFibrations_liftedEndpoint f
  have hu := (Homeomorph.ulift : ULift.{u} Y ≃ₜ Y).symm.isWeakHomotopyEquivalence
  have hE := ((MappingPathSpace.isWeakHomotopyEquivalence_incl f).isPiFiniteOfLevel_iff m).mp hX
  intro y
  exact ((liftedEndpointFiberHomeomorph f y).isWeakHomotopyEquivalence.isPiFiniteOfLevel_iff
    _).mpr (isPiFiniteOfLevel_fiber_of_mem_serreFibrations hp hE
      ((hu.isPiFiniteOfLevel_iff n).mp hY) (ULift.up y))

/-- Over an `m`-finite target a map is `m`-finite exactly when its source is. -/
theorem isPiFiniteOfLevel_iff_of_target (f : C(X, Y)) (hY : TauCeti.IsPiFiniteOfLevel m Y) :
    f.IsPiFiniteOfLevel m ↔ TauCeti.IsPiFiniteOfLevel m X := by
  have hp := serreFibrations_liftedEndpoint f
  have hu := (Homeomorph.ulift : ULift.{u} Y ≃ₜ Y).symm.isWeakHomotopyEquivalence
  rw [(MappingPathSpace.isWeakHomotopyEquivalence_incl f).isPiFiniteOfLevel_iff m,
    isPiFiniteOfLevel_iff_of_mem_serreFibrations hp ((hu.isPiFiniteOfLevel_iff m).mp hY)]
  exact (Equiv.ulift.{u} (α := Y)).symm.forall_congr fun y ↦
    (liftedEndpointFiberHomeomorph f y).isWeakHomotopyEquivalence.isPiFiniteOfLevel_iff m

/-- Over a π-finite target a map is π-finite exactly when its source is. -/
theorem isPiFinite_iff_of_target (f : C(X, Y)) (hY : TauCeti.IsPiFinite Y) :
    f.IsPiFinite ↔ TauCeti.IsPiFinite X := by
  have hp := serreFibrations_liftedEndpoint f
  have hu := (Homeomorph.ulift : ULift.{u} Y ≃ₜ Y).symm.isWeakHomotopyEquivalence
  rw [(MappingPathSpace.isWeakHomotopyEquivalence_incl f).isPiFinite_iff,
    isPiFinite_iff_of_mem_serreFibrations hp (hu.isPiFinite_iff.mp hY)]
  exact (Equiv.ulift.{u} (α := Y)).symm.forall_congr fun y ↦
    (liftedEndpointFiberHomeomorph f y).isWeakHomotopyEquivalence.isPiFinite_iff

/-- A map into a contractible space is `m`-finite iff its source is `m`-finite. -/
theorem isPiFiniteOfLevel_iff_of_contractibleSpace [ContractibleSpace Y] (f : C(X, Y)) :
    f.IsPiFiniteOfLevel m ↔ TauCeti.IsPiFiniteOfLevel m X :=
  isPiFiniteOfLevel_iff_of_target f (isPiFiniteOfLevel_of_contractibleSpace m)

/-- A map into a contractible space is π-finite iff its source is π-finite. -/
theorem isPiFinite_iff_of_contractibleSpace [ContractibleSpace Y] (f : C(X, Y)) :
    f.IsPiFinite ↔ TauCeti.IsPiFinite X :=
  isPiFinite_iff_of_target f (isPiFiniteOfLevel_of_contractibleSpace 0).isPiFinite

/-- At every level at most `-2`, finite maps are exactly the weak homotopy equivalences. -/
theorem isPiFiniteOfLevel_iff_of_le_neg_two (f : C(X, Y)) (hm : m ≤ -2) :
    f.IsPiFiniteOfLevel m ↔ f.IsWeakHomotopyEquivalence := by
  have hp := serreFibrations_liftedEndpoint f
  have hu := (Homeomorph.ulift : ULift.{u} Y ≃ₜ Y).symm.isWeakHomotopyEquivalence
  have h := (MappingPathSpace.isWeakHomotopyEquivalence_incl f).precomp_iff
    (g := MappingPathSpace.endpoint f)
  rw [MappingPathSpace.endpoint_comp_incl] at h
  have he : f.IsWeakHomotopyEquivalence ↔ (liftedEndpoint f).hom.IsWeakHomotopyEquivalence :=
    h.trans hu.postcomp_iff.symm
  rw [he, isWeakHomotopyEquivalence_iff_of_mem_serreFibrations hp]
  exact (Equiv.ulift.{u} (α := Y)).symm.forall_congr fun y ↦
    ((liftedEndpointFiberHomeomorph f y).isWeakHomotopyEquivalence.isPiFiniteOfLevel_iff
      m).trans (TauCeti.isPiFiniteOfLevel_iff_of_le_neg_two hm)

/-- The bottom level of the induction on maps consists of weak homotopy equivalences. -/
@[simp]
theorem isPiFiniteOfLevel_neg_two_iff (f : C(X, Y)) :
    f.IsPiFiniteOfLevel (-2) ↔ f.IsWeakHomotopyEquivalence :=
  isPiFiniteOfLevel_iff_of_le_neg_two f le_rfl

/-- Weak homotopy equivalences have finite homotopy fibres at every level. -/
theorem IsWeakHomotopyEquivalence.isPiFiniteOfLevel (hf : f.IsWeakHomotopyEquivalence)
    (m : ℤ) : f.IsPiFiniteOfLevel m :=
  ((isPiFiniteOfLevel_iff_of_le_neg_two f (min_le_right m (-2))).mpr hf).mono (min_le_left _ _)

/-- Weak homotopy equivalences are π-finite. -/
theorem IsWeakHomotopyEquivalence.isPiFinite (hf : f.IsWeakHomotopyEquivalence) : f.IsPiFinite :=
  (hf.isPiFiniteOfLevel (-2)).isPiFinite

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

/-- If the homotopy fibres of `g` and `g ∘ f` over `g y` are `n`-finite and `m`-finite,
respectively, then the homotopy fibre of `f` over `y` is `max m (n - 1)`-finite. -/
theorem isPiFiniteOfLevel_mappingPathFiber_of_postcomp (f : C(X, Y)) (g : C(Y, Z)) (y : Y)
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
theorem IsPiFiniteOfLevel.of_postcomp (hg : g.IsPiFiniteOfLevel n)
    (hgf : (g.comp f).IsPiFiniteOfLevel m) : f.IsPiFiniteOfLevel (max m (n - 1)) :=
  fun y ↦ isPiFiniteOfLevel_mappingPathFiber_of_postcomp f g y (hg (g y)) (hgf (g y))

/-- With a π-finite second map, the composite is π-finite exactly when the first map is. -/
theorem IsPiFinite.postcomp_iff (hg : g.IsPiFinite) :
    (g.comp f).IsPiFinite ↔ f.IsPiFinite := by
  refine ⟨fun hgf y ↦ ?_, hg.comp⟩
  obtain ⟨m, hm⟩ := isPiFinite_iff_exists_level.mp (hgf (g y))
  obtain ⟨n, hn⟩ := isPiFinite_iff_exists_level.mp (hg (g y))
  exact (isPiFiniteOfLevel_mappingPathFiber_of_postcomp f g y hn hm).isPiFinite

/-- Postcomposition with a weak homotopy equivalence preserves and reflects `m`-finiteness. -/
theorem IsWeakHomotopyEquivalence.isPiFiniteOfLevel_comp_iff (hg : g.IsWeakHomotopyEquivalence) :
    (g.comp f).IsPiFiniteOfLevel m ↔ f.IsPiFiniteOfLevel m :=
  ⟨fun h ↦ ((hg.isPiFiniteOfLevel m).of_postcomp h).mono (by omega),
    (hg.isPiFiniteOfLevel m).comp⟩

/-- Postcomposition with a weak homotopy equivalence preserves and reflects π-finiteness. -/
theorem IsWeakHomotopyEquivalence.isPiFinite_comp_iff (hg : g.IsWeakHomotopyEquivalence) :
    (g.comp f).IsPiFinite ↔ f.IsPiFinite :=
  hg.isPiFinite.postcomp_iff

/-- Precomposition with a weak homotopy equivalence preserves and reflects the
finiteness level of each homotopy fibre separately. -/
theorem IsWeakHomotopyEquivalence.isPiFiniteOfLevel_mappingPathFiber_comp_iff
    (hf : f.IsWeakHomotopyEquivalence) (g : C(Y, Z)) (z : Z) (m : ℤ) :
    TauCeti.IsPiFiniteOfLevel m (MappingPathFiber (g.comp f) z) ↔
      TauCeti.IsPiFiniteOfLevel m (MappingPathFiber g z) := by
  let H : (g.comp f).Homotopy ((ContinuousMap.id Z).comp (g.comp f)) :=
    (Homotopy.refl _).cast rfl (ContinuousMap.id_comp _).symm
  have h := H.isHomotopyCartesian_of_horiz hf .id
  exact (H.isHomotopyCartesian_iff_forall_mappingPathFiber.mp h z).isPiFiniteOfLevel_iff m

/-- Precomposition with a weak homotopy equivalence preserves and reflects `m`-finiteness. -/
theorem IsWeakHomotopyEquivalence.isPiFiniteOfLevel_comp_iff' (hf : f.IsWeakHomotopyEquivalence) :
    (g.comp f).IsPiFiniteOfLevel m ↔ g.IsPiFiniteOfLevel m :=
  forall_congr' fun z ↦ hf.isPiFiniteOfLevel_mappingPathFiber_comp_iff g z m

/-- Precomposition with a weak homotopy equivalence preserves and reflects π-finiteness. -/
theorem IsWeakHomotopyEquivalence.isPiFinite_comp_iff' (hf : f.IsWeakHomotopyEquivalence) :
    (g.comp f).IsPiFinite ↔ g.IsPiFinite :=
  forall_congr' fun z ↦ by
    rw [isPiFinite_iff_exists_level, isPiFinite_iff_exists_level]
    exact exists_congr (hf.isPiFiniteOfLevel_mappingPathFiber_comp_iff g z)

/-- Pulling back an `m`-finite map gives an `m`-finite second projection. -/
theorem IsPiFiniteOfLevel.snd (hf : f.IsPiFiniteOfLevel m) (k : C(Z, Y)) :
    (HomotopyPullback.snd f k).IsPiFiniteOfLevel m :=
  hf.baseChange (HomotopyPullback.isHomotopyCartesian_homotopy f k)

/-- Pulling back an `m`-finite map gives an `m`-finite first projection. -/
theorem IsPiFiniteOfLevel.fst (hf : f.IsPiFiniteOfLevel m) (k : C(Z, Y)) :
    (HomotopyPullback.fst k f).IsPiFiniteOfLevel m :=
  hf.baseChange (HomotopyPullback.isHomotopyCartesian_homotopy k f).symm

/-- Pulling back a π-finite map gives a π-finite second projection. -/
theorem IsPiFinite.snd (hf : f.IsPiFinite) (k : C(Z, Y)) :
    (HomotopyPullback.snd f k).IsPiFinite :=
  hf.baseChange (HomotopyPullback.isHomotopyCartesian_homotopy f k)

/-- Pulling back a π-finite map gives a π-finite first projection. -/
theorem IsPiFinite.fst (hf : f.IsPiFinite) (k : C(Z, Y)) :
    (HomotopyPullback.fst k f).IsPiFinite :=
  hf.baseChange (HomotopyPullback.isHomotopyCartesian_homotopy k f).symm

/-- The homotopy diagonal of an `m`-finite map is `(m - 1)`-finite. In particular,
at level `-1` the diagonal is a weak homotopy equivalence. -/
theorem IsPiFiniteOfLevel.diagonal (hf : f.IsPiFiniteOfLevel m) :
    (HomotopyPullback.liftStrict (f := f) (g := f) (α := .id X) (β := .id X)
      rfl).IsPiFiniteOfLevel (m - 1) := by
  refine ((hf.snd f).of_postcomp (m := m - 1) ?_).mono (max_le le_rfl le_rfl)
  rw [HomotopyPullback.snd_comp_liftStrict]
  exact IsWeakHomotopyEquivalence.id.isPiFiniteOfLevel _

/-- The homotopy diagonal of a π-finite map is π-finite. -/
theorem IsPiFinite.diagonal (hf : f.IsPiFinite) :
    (HomotopyPullback.liftStrict (f := f) (g := f) (α := .id X) (β := .id X) rfl).IsPiFinite := by
  rw [← (hf.snd f).postcomp_iff, HomotopyPullback.snd_comp_liftStrict]
  exact IsWeakHomotopyEquivalence.id.isPiFinite

end ContinuousMap
