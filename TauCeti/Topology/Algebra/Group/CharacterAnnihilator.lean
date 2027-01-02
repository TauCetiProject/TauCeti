/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Algebra.Group.AddSubgroup.CharacterAnnihilator
public import TauCeti.Topology.Algebra.Group.SmoothCharacter
import TauCeti.Topology.Algebra.ContinuousMonoidHom.TypeTags
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import TauCeti.Topology.Circle.Arc

/-!
# Topology of character annihilators

For a character pairing `(v, w) ↦ ψ (L v w)` and an additive subgroup `U` of `V`, this file
proves that the annihilator `U.characterAnnihilator ψ L` is closed when each `ψ (L u ·)` is
continuous, and open when `U` is compact, `ψ` is circle-valued and the pairing is jointly
continuous. At a finite place of a local field this makes the annihilator of a compact open
lattice open and closed (its compactness also needs a nondegenerate pairing and is not proved
here), and it is what makes the Fourier transform of a compactly supported function
locally constant.

The openness argument is the classical one. If `w₀` lies in the annihilator, the open set of
pairs `(v, w)` with `ψ (L v w)` in the right half of the circle contains `U × {w₀}`, so the tube
lemma gives a neighbourhood `B` of `w₀` with `U × B` inside it. For `w ∈ B` the homomorphism
`u ↦ ψ (L u w)` maps the group `U` into the right half of the circle, and the only such subgroup
of the circle is trivial (Mathlib's `Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two`).
The same argument applied to the quotients `ψ (L v w) / ψ (L v w₀)` shows that every coset
`w₀ + U.characterAnnihilator ψ L` is open, without any assumption on the topology of addition
in `W`.

Compactness of `U` cannot be dropped: over `ℝ` with `ψ x = exp (2πix)` the annihilator of `ℤ`
is `ℤ`, which is closed but not open.

A compact open subgroup `U` is *character-reflexive* when its annihilator is again compact open
and `U` is the annihilator of its annihilator. These are the subgroups in perfect Pontryagin
duality under the pairing, such as the lattices of a nondegenerate pairing of finite-dimensional
spaces over a nonarchimedean local field, and a supply of them is the duality input of the
smooth Stone–von Neumann theorem.

## Main definitions

* `AddSubgroup.IsCharacterReflexive`: `U` and its annihilator are compact open, and `U` is the
  annihilator of its annihilator.
* `LinearMap.HasCharacterReflexiveSubgroups`: character-reflexive subgroups exist inside every
  neighbourhood of `0`, with annihilator inside every neighbourhood of `0`, and with annihilator
  containing any compact set.
* `LinearMap.IsAveragingPairing`: there are enough character-reflexive subgroups, `ψ (L v w)` is
  locally constant in `w`, and distinct values of `ψ` differ by units of a ring.

## Main results

* `AddSubgroup.isClosed_characterAnnihilator`: the annihilator is closed.
* `AddSubgroup.isOpen_setOf_sub_mem_characterAnnihilator`: for compact `U`, each coset of the
  annihilator is open.
* `AddSubgroup.isOpen_characterAnnihilator`: for compact `U`, the annihilator is open.
* `AddSubgroup.IsCharacterReflexive.characterAnnihilator_le_characterAnnihilator_iff`: taking
  annihilators reverses the inclusions into a character-reflexive subgroup.
* `AddSubgroup.IsCharacterReflexive.finite_quotient`,
  `AddSubgroup.IsCharacterReflexive.finite_quotient_characterAnnihilator`: the subquotients of
  character-reflexive subgroups and of their annihilators are finite.
* `LinearMap.HasCharacterReflexiveSubgroups.nonempty`,
  `LinearMap.HasCharacterReflexiveSubgroups.exists_ge_ge`: with enough character-reflexive
  subgroups, they form a nonempty directed family.
* `LinearMap.HasCharacterReflexiveSubgroups.isSmoothCharacter_pairingChar`: with enough
  character-reflexive subgroups, the characters `v ↦ ψ (L v w)` are smooth.
* `LinearMap.HasCharacterReflexiveSubgroups.eq_zero_of_forall_apply_eq_one`: with enough
  character-reflexive subgroups, the characters `v ↦ ψ (L v w)` separate the points of a T1
  space `V`.
-/

public section

open Real Set

variable {R V W : Type*} [CommSemiring R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

namespace AddSubgroup

/-- The annihilator is closed as soon as every `w ↦ ψ (L u w)` with `u ∈ U` is continuous and
points are closed in the codomain of `ψ`. -/
theorem isClosed_characterAnnihilator {M : Type*} [Monoid M] [TopologicalSpace M] [T1Space M]
    [TopologicalSpace W] (U : AddSubgroup V) {ψ : AddChar R M} {L : V →ₗ[R] W →ₗ[R] R}
    (hψL : ∀ u ∈ U, Continuous fun w ↦ ψ (L u w)) :
    IsClosed (U.characterAnnihilator ψ L : Set W) := by
  have h : (U.characterAnnihilator ψ L : Set W) = ⋂ u ∈ U, (fun w ↦ ψ (L u w)) ⁻¹' {1} := by
    ext
    simp
  rw [h]
  exact isClosed_biInter fun u hu ↦ isClosed_singleton.preimage (hψL u hu)

variable {U : AddSubgroup V} {ψ : AddChar R Circle} {L : V →ₗ[R] W →ₗ[R] R}

variable [TopologicalSpace V] [TopologicalSpace W]

/-- For a compact subgroup `U` and a jointly continuous circle-valued pairing, every coset
`{w | w - w₀ ∈ U.characterAnnihilator ψ L}` is open. No compatibility between the topology and
the addition of `W` is needed. -/
theorem isOpen_setOf_sub_mem_characterAnnihilator (hU : IsCompact (U : Set V))
    (hψL : Continuous fun p : V × W ↦ ψ (L p.1 p.2)) (w₀ : W) :
    IsOpen {w | w - w₀ ∈ U.characterAnnihilator ψ L} := by
  have hdiv (u : V) (w : W) : ψ (L u (w - w₀)) = ψ (L u w) / ψ (L u w₀) := by
    simpa using DFunLike.congr_fun (L.pairingChar_sub ψ w w₀) (Multiplicative.ofAdd u)
  -- The pairs whose quotient phase against `w₀` lies in the right half of the circle.
  set S : Set (V × W) :=
    (fun p : V × W ↦ ψ (L p.1 p.2) / ψ (L p.1 w₀)) ⁻¹' Circle.centeredArc (π / 2) with hS
  have hSo : IsOpen S :=
    (Circle.isOpen_centeredArc _).preimage
      (hψL.div' (hψL.comp (continuous_fst.prodMk continuous_const)))
  refine isOpen_iff_forall_mem_open.mpr fun w₁ hw₁ ↦ ?_
  have hsub : (U : Set V) ×ˢ ({w₁} : Set W) ⊆ S := by
    rintro ⟨u, w⟩ ⟨hu, rfl⟩
    simpa [hS, ← hdiv, (mem_characterAnnihilator.mp hw₁) u hu] using
      Circle.one_mem_centeredArc (by positivity)
  obtain ⟨A, B, -, hBo, hUA, hw₁B, hAB⟩ :=
    generalized_tube_lemma hU isCompact_singleton hSo hsub
  refine ⟨B, fun w hw ↦ mem_characterAnnihilator.mpr fun u hu ↦ ?_, hBo,
    hw₁B (mem_singleton w₁)⟩
  -- `n ↦ ψ (L (n • u) (w - w₀))` is the sequence of powers of `ψ (L u (w - w₀))`, and all of
  -- them lie in the right half of the circle.
  refine Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun n _ ↦ ?_
  have hn := hAB (mk_mem_prod (hUA (U.nsmul_mem hu n)) hw)
  rwa [mem_preimage, ← hdiv, map_nsmul, LinearMap.smul_apply,
    AddChar.map_nsmul_eq_pow] at hn

/-- For a compact subgroup `U` and a jointly continuous circle-valued pairing, the annihilator
`U.characterAnnihilator ψ L` is open. -/
theorem isOpen_characterAnnihilator (hU : IsCompact (U : Set V))
    (hψL : Continuous fun p : V × W ↦ ψ (L p.1 p.2)) :
    IsOpen (U.characterAnnihilator ψ L : Set W) := by
  simpa [coe_characterAnnihilator] using isOpen_setOf_sub_mem_characterAnnihilator hU hψL 0

end AddSubgroup

/-! ### Character-reflexive subgroups -/

namespace AddSubgroup

variable [TopologicalSpace V] [TopologicalSpace W] {M : Type*} [Monoid M]

/-- A subgroup `U` of `V` is **character-reflexive** for the pairing `(v, w) ↦ ψ (L v w)` when `U`
and its annihilator `U.characterAnnihilator ψ L` in `W` are compact open subgroups and `U` is in
turn the annihilator of `U.characterAnnihilator ψ L` for the transposed pairing `L.flip`. -/
structure IsCharacterReflexive (U : AddSubgroup V) (ψ : AddChar R M) (L : V →ₗ[R] W →ₗ[R] R) :
    Prop where
  isCompact : IsCompact (U : Set V)
  isOpen : IsOpen (U : Set V)
  isCompact_characterAnnihilator : IsCompact (U.characterAnnihilator ψ L : Set W)
  isOpen_characterAnnihilator : IsOpen (U.characterAnnihilator ψ L : Set W)
  characterAnnihilator_characterAnnihilator_flip :
    (U.characterAnnihilator ψ L).characterAnnihilator ψ L.flip = U

namespace IsCharacterReflexive

variable {U U' : AddSubgroup V} {ψ : AddChar R M} {L : V →ₗ[R] W →ₗ[R] R}

/-- An element `v` of `V` lies in a character-reflexive subgroup `U` exactly when `ψ (L v w) = 1`
for every `w` in the annihilator of `U`. -/
theorem mem_iff (hU : U.IsCharacterReflexive ψ L) {v : V} :
    v ∈ U ↔ ∀ w ∈ U.characterAnnihilator ψ L, ψ (L v w) = 1 := by
  conv_lhs => rw [← hU.characterAnnihilator_characterAnnihilator_flip]
  exact mem_characterAnnihilator

/-- Taking annihilators reverses the inclusions into a character-reflexive subgroup. -/
theorem characterAnnihilator_le_characterAnnihilator_iff (hU' : U'.IsCharacterReflexive ψ L) :
    U'.characterAnnihilator ψ L ≤ U.characterAnnihilator ψ L ↔ U ≤ U' :=
  ⟨fun h _ hv ↦ hU'.mem_iff.2 fun _ hw ↦ mem_characterAnnihilator.1 (h hw) _ hv,
    characterAnnihilator_anti⟩

/-- The cosets of the annihilator of a character-reflexive subgroup are neighbourhoods. -/
theorem eventually_sub_mem_characterAnnihilator [ContinuousSub W]
    (hU : U.IsCharacterReflexive ψ L) (w : W) :
    ∀ᶠ t in nhds w, t - w ∈ U.characterAnnihilator ψ L :=
  (hU.isOpen_characterAnnihilator.preimage (continuous_id.sub continuous_const)).mem_nhds
    (by simp)

/-- For character-reflexive `U` and `U'`, the subquotient `U / U'` is finite. -/
theorem finite_quotient [SeparatelyContinuousAdd V]
    (hU : U.IsCharacterReflexive ψ L) (hU' : U'.IsCharacterReflexive ψ L) :
    Finite (U.toSubgroup ⧸ U'.toSubgroup.subgroupOf U.toSubgroup) :=
  have := Subgroup.isFiniteRelIndex_of_isOpen_of_isCompact (U := U.toSubgroup)
    (U' := U'.toSubgroup) (isOpen_toSubgroup_iff.2 hU'.isOpen)
    (isCompact_toSubgroup_iff.2 hU.isCompact)
  inferInstance

/-- For character-reflexive `U` and `U'`, the subquotient `U'^⊥ / U^⊥` is finite. -/
theorem finite_quotient_characterAnnihilator [SeparatelyContinuousAdd W]
    (hU : U.IsCharacterReflexive ψ L) (hU' : U'.IsCharacterReflexive ψ L) :
    Finite ((U'.characterAnnihilator ψ L).toSubgroup ⧸
      (U.characterAnnihilator ψ L).toSubgroup.subgroupOf
        (U'.characterAnnihilator ψ L).toSubgroup) :=
  have := Subgroup.isFiniteRelIndex_of_isOpen_of_isCompact
    (U := (U'.characterAnnihilator ψ L).toSubgroup) (U' := (U.characterAnnihilator ψ L).toSubgroup)
    (isOpen_toSubgroup_iff.2 hU.isOpen_characterAnnihilator)
    (isCompact_toSubgroup_iff.2 hU'.isCompact_characterAnnihilator)
  inferInstance

end IsCharacterReflexive

end AddSubgroup

namespace LinearMap

variable [TopologicalSpace V] [TopologicalSpace W] {M : Type*} [Monoid M]

/-- The pairing `(v, w) ↦ ψ (L v w)` has **enough character-reflexive subgroups** when
character-reflexive subgroups `U ≤ V` (`AddSubgroup.IsCharacterReflexive`) exist inside every
neighbourhood of `0` in `V`, with annihilator inside every neighbourhood of `0` in `W`, and with
annihilator containing any compact subset of `W`. -/
structure HasCharacterReflexiveSubgroups (L : V →ₗ[R] W →ₗ[R] R) (ψ : AddChar R M) : Prop where
  exists_subset_of_mem_nhds {N : Set V} (hN : N ∈ nhds 0) :
    ∃ U : AddSubgroup V, U.IsCharacterReflexive ψ L ∧ (U : Set V) ⊆ N
  exists_characterAnnihilator_subset_of_mem_nhds {N : Set W} (hN : N ∈ nhds 0) :
    ∃ U : AddSubgroup V, U.IsCharacterReflexive ψ L ∧ (U.characterAnnihilator ψ L : Set W) ⊆ N
  exists_subset_characterAnnihilator_of_isCompact {K : Set W} (hK : IsCompact K) :
    ∃ U : AddSubgroup V, U.IsCharacterReflexive ψ L ∧ K ⊆ U.characterAnnihilator ψ L

/-- A pairing `L` of topological groups `V` and `W` and a character `ψ` with values in the units of
a ring `A` are **adapted to averaging** when vectors of a smooth representation of `V` over `A` can
be averaged against the characters `v ↦ ψ (L v w)`: there are enough character-reflexive subgroups,
`ψ (L v w)` is locally constant in `w`, and distinct values of `ψ` differ by units. Then the compact
subgroups of `V` have invertible pro-order in `A`
(`LinearMap.HasCharacterReflexiveSubgroups.hasUnitProOrder`). -/
structure IsAveragingPairing {A : Type*} [Ring A] (L : V →ₗ[R] W →ₗ[R] R) (ψ : AddChar R Aˣ) :
    Prop where
  hasCharacterReflexiveSubgroups : L.HasCharacterReflexiveSubgroups ψ
  setOf_apply_eq_one_mem_nhds (v : V) : {w | ψ (L v w) = 1} ∈ nhds 0
  isUnit_sub_one (r : R) (hr : ψ r ≠ 1) : IsUnit ((ψ r : A) - 1)

/-- With enough character-reflexive subgroups in a T1 space `V`, the characters `v ↦ ψ (L v w)`
separate the points of `V`: a vector `v` with `ψ (L v w) = 1` for every `w` is `0`. -/
theorem HasCharacterReflexiveSubgroups.eq_zero_of_forall_apply_eq_one [T1Space V]
    {L : V →ₗ[R] W →ₗ[R] R} {ψ : AddChar R M} (hL : L.HasCharacterReflexiveSubgroups ψ) {v : V}
    (hv : ∀ w, ψ (L v w) = 1) : v = 0 := by
  by_contra h
  obtain ⟨U, hU, hUv⟩ := hL.exists_subset_of_mem_nhds (isOpen_compl_singleton.mem_nhds (Ne.symm h))
  exact hUv (hU.mem_iff.2 fun w _ ↦ hv w) rfl

/-- With enough character-reflexive subgroups, there is at least one. -/
theorem HasCharacterReflexiveSubgroups.nonempty {L : V →ₗ[R] W →ₗ[R] R} {ψ : AddChar R M}
    (hL : L.HasCharacterReflexiveSubgroups ψ) :
    Nonempty {U : AddSubgroup V // U.IsCharacterReflexive ψ L} :=
  have ⟨U, hU, _⟩ := hL.exists_subset_of_mem_nhds Filter.univ_mem
  ⟨⟨U, hU⟩⟩

/-- With enough character-reflexive subgroups, any two of them lie in a third. -/
theorem HasCharacterReflexiveSubgroups.exists_ge_ge {L : V →ₗ[R] W →ₗ[R] R} {ψ : AddChar R M}
    (hL : L.HasCharacterReflexiveSubgroups ψ) {U₁ U₂ : AddSubgroup V}
    (h₁ : U₁.IsCharacterReflexive ψ L) (h₂ : U₂.IsCharacterReflexive ψ L) :
    ∃ U : AddSubgroup V, U.IsCharacterReflexive ψ L ∧ U₁ ≤ U ∧ U₂ ≤ U := by
  obtain ⟨U, hU, hUs⟩ := hL.exists_characterAnnihilator_subset_of_mem_nhds <| Filter.inter_mem
    (h₁.isOpen_characterAnnihilator.mem_nhds (zero_mem _))
    (h₂.isOpen_characterAnnihilator.mem_nhds (zero_mem _))
  exact ⟨U, hU, hU.characterAnnihilator_le_characterAnnihilator_iff.1 fun _ hw ↦ (hUs hw).1,
    hU.characterAnnihilator_le_characterAnnihilator_iff.1 fun _ hw ↦ (hUs hw).2⟩

/-- The characters attached to a pairing with enough character-reflexive subgroups are smooth. -/
theorem HasCharacterReflexiveSubgroups.isSmoothCharacter_pairingChar [SeparatelyContinuousAdd V]
    {L : V →ₗ[R] W →ₗ[R] R} {ψ : AddChar R Mˣ} (hL : L.HasCharacterReflexiveSubgroups ψ) (w : W) :
    TauCeti.IsSmoothCharacter (L.pairingChar ψ w) := by
  obtain ⟨U, hU, hw⟩ := hL.exists_subset_characterAnnihilator_of_isCompact
    (isCompact_singleton (x := w))
  refine TauCeti.isSmoothCharacter_iff.2 <| Subgroup.isOpen_mono (H₁ := U.toSubgroup)
    (AddSubgroup.mem_characterAnnihilator_iff_toSubgroup_le_ker.1 (hw rfl))
    (AddSubgroup.isOpen_toSubgroup_iff.2 hU.isOpen)

end LinearMap
