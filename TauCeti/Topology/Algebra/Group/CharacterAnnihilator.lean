/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Algebra.Group.AddSubgroup.CharacterAnnihilator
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

## Main results

* `AddSubgroup.isClosed_characterAnnihilator`: the annihilator is closed.
* `AddSubgroup.isOpen_setOf_sub_mem_characterAnnihilator`: for compact `U`, each coset of the
  annihilator is open.
* `AddSubgroup.isOpen_characterAnnihilator`: for compact `U`, the annihilator is open.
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

/-- A circle-valued character pairing turns a difference in the second variable into a
quotient. -/
private lemma map_sub_right_eq_div (u : V) (w w₀ : W) :
    ψ (L u (w - w₀)) = ψ (L u w) / ψ (L u w₀) :=
  by rw [eq_div_iff_mul_eq', ← AddChar.map_add_eq_mul, ← map_add, sub_add_cancel]

variable [TopologicalSpace V] [TopologicalSpace W]

/-- For a compact subgroup `U` and a jointly continuous circle-valued pairing, every coset
`{w | w - w₀ ∈ U.characterAnnihilator ψ L}` is open. No compatibility between the topology and
the addition of `W` is needed. -/
theorem isOpen_setOf_sub_mem_characterAnnihilator (hU : IsCompact (U : Set V))
    (hψL : Continuous fun p : V × W ↦ ψ (L p.1 p.2)) (w₀ : W) :
    IsOpen {w | w - w₀ ∈ U.characterAnnihilator ψ L} := by
  -- The pairs whose quotient phase against `w₀` lies in the right half of the circle.
  set S : Set (V × W) :=
    (fun p : V × W ↦ ψ (L p.1 p.2) / ψ (L p.1 w₀)) ⁻¹' Circle.centeredArc (π / 2) with hS
  have hSo : IsOpen S :=
    (Circle.isOpen_centeredArc _).preimage
      (hψL.div' (hψL.comp (continuous_fst.prodMk continuous_const)))
  refine isOpen_iff_forall_mem_open.mpr fun w₁ hw₁ ↦ ?_
  have hsub : (U : Set V) ×ˢ ({w₁} : Set W) ⊆ S := by
    rintro ⟨u, w⟩ ⟨hu, rfl⟩
    simpa [hS, ← map_sub_right_eq_div, (mem_characterAnnihilator.mp hw₁) u hu] using
      Circle.one_mem_centeredArc (by positivity)
  obtain ⟨A, B, -, hBo, hUA, hw₁B, hAB⟩ :=
    generalized_tube_lemma hU isCompact_singleton hSo hsub
  refine ⟨B, fun w hw ↦ mem_characterAnnihilator.mpr fun u hu ↦ ?_, hBo,
    hw₁B (mem_singleton w₁)⟩
  -- `n ↦ ψ (L (n • u) (w - w₀))` is the sequence of powers of `ψ (L u (w - w₀))`, and all of
  -- them lie in the right half of the circle.
  refine Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun n _ ↦ ?_
  have hn := hAB (mk_mem_prod (hUA (U.nsmul_mem hu n)) hw)
  rwa [mem_preimage, ← map_sub_right_eq_div, map_nsmul, LinearMap.smul_apply,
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

/-- With enough character-reflexive subgroups in a T1 space `V`, the characters `v ↦ ψ (L v w)`
separate the points of `V`: a vector `v` with `ψ (L v w) = 1` for every `w` is `0`. -/
theorem HasCharacterReflexiveSubgroups.eq_zero_of_forall_apply_eq_one [T1Space V]
    {L : V →ₗ[R] W →ₗ[R] R} {ψ : AddChar R M} (hL : L.HasCharacterReflexiveSubgroups ψ) {v : V}
    (hv : ∀ w, ψ (L v w) = 1) : v = 0 := by
  by_contra h
  obtain ⟨U, hU, hUv⟩ := hL.exists_subset_of_mem_nhds (isOpen_compl_singleton.mem_nhds (Ne.symm h))
  refine hUv ?_ rfl
  rw [← hU.characterAnnihilator_characterAnnihilator_flip]
  exact AddSubgroup.mem_characterAnnihilator.2 fun w _ ↦ hv w

end LinearMap
