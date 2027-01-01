/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.Topology.Algebra.Group.CharacterAnnihilator
public import TauCeti.RepresentationTheory.Smooth.Basic
import TauCeti.GroupTheory.FiniteAbelian.SubgroupAverage
import TauCeti.RepresentationTheory.Coinvariants.CharTwist
import TauCeti.RepresentationTheory.Coinvariants.Restriction
import TauCeti.RepresentationTheory.Smooth.Averaging
import TauCeti.RepresentationTheory.Smooth.Character
import TauCeti.Topology.Algebra.ContinuousMonoidHom.TypeTags
import TauCeti.Topology.Algebra.Group.CharacterAnnihilator.UnitProOrder
import TauCeti.Topology.Algebra.Group.Neighborhood

/-!
# Smooth representations of an abelian group, fibre by fibre

Let `X` and `Y` be commutative topological groups paired by `(x, y) ↦ ψ (L x y)`, where `ψ` is a
character with values in the units of a commutative ring `A`. For example, `X` and `Y` are
finite-dimensional spaces in duality over a nonarchimedean local field `F` and `ψ` is a nontrivial
character of `F`. Let `V` be a smooth representation of `X` over `A`. The **fibre** of `V` at `y` is
its largest quotient on which `X` acts by the character `x ↦ ψ (L x y)`, that is, the quotient by
the coinvariant kernel of the twist of `V` by the inverse character.

This file shows that `V` is the space of compactly supported, locally constant sections of its
fibres over `Y`. In detail, if the pairing is adapted to averaging
(`LinearMap.IsAveragingPairing`), then

* the set of `y` at which a vector `v` has nonzero class is closed and compact,
* a vector with zero class in every fibre is zero, and
* every locally constant family of classes with compact support comes from a vector.

This is the part of the equivalence of Bernstein and Zelevinsky between smooth representations of
`X` and sheaves on its character group which recovers a representation from its fibres. Jacquet
modules of a group with an abelian normal subgroup `X` are studied through it: the group permutes
the fibres.

The proofs average over compact open subgroups `C` of `X` that are the annihilators of compact open
subgroups `C^⊥` of `Y` (`AddSubgroup.IsCharacterReflexive`). On `C` the character of `y` depends
only on the class of `y` modulo `C^⊥`. A vector `v` fixed by such a subgroup `U` has support in
`U^⊥`. If `v` dies in every fibre, then by compactness one `C` serves all `y` in `U^⊥`, so the
averages of `v` against all characters of `C / U` vanish, and Fourier inversion on the finite group
`C / U` gives `v = 0`.

## Main definitions

* `LinearMap.IsAveragingPairing`: the conditions on the pairing and the character under which
  vectors can be averaged against the characters `x ↦ ψ (L x y)`.

## Main results

* `Representation.isOpen_setOf_mem_coinvariantsKer_charTwist_inv`,
  `Representation.isCompact_setOf_notMem_coinvariantsKer_charTwist_inv`: the support of a vector is
  closed and compact.
* `Representation.eq_zero_of_forall_mem_coinvariantsKer_charTwist_inv`: a vector with zero class in
  every fibre is zero.
* `Representation.exists_forall_sub_mem_coinvariantsKer_charTwist_inv`: compactly supported locally
  constant families of classes come from vectors.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Representations of the group `GL(n, F)` where `F` is a
  non-archimedean local field*, Russian Math. Surveys 31:3 (1976), §§1, 2 and 5.
* C. Bushnell and G. Henniart, *The local Langlands conjecture for `GL(2)`*, §8, for `X = F`.
-/

public section

open Multiplicative TauCeti Topology

namespace LinearMap

variable {R X Y : Type*} [CommSemiring R] [AddCommGroup X] [Module R X] [AddCommGroup Y]
  [Module R Y] {L : X →ₗ[R] Y →ₗ[R] R}

/-- A pairing `L` of topological groups `X` and `Y` and a character `ψ` with values in the units of
`A` are **adapted to averaging** when vectors of a smooth representation of `X` over `A` can be
averaged against the characters `x ↦ ψ (L x y)`: there are enough character-reflexive subgroups,
`ψ (L x y)` is locally constant in `y`, and distinct values of `ψ` differ by units. Then the compact
subgroups of `X` have invertible pro-order in `A`
(`LinearMap.HasCharacterReflexiveSubgroups.hasUnitProOrder`). If `A` is a field, these conditions
hold for a nondegenerate form on a finite-dimensional space over a nonarchimedean local field and a
nontrivial locally constant `ψ`. -/
structure IsAveragingPairing {A : Type*} [CommRing A] [TopologicalSpace X] [TopologicalSpace Y]
    (L : X →ₗ[R] Y →ₗ[R] R) (ψ : AddChar R Aˣ) : Prop where
  hasCharacterReflexiveSubgroups : L.HasCharacterReflexiveSubgroups ψ
  setOf_apply_eq_one_mem_nhds (x : X) : {y | ψ (L x y) = 1} ∈ 𝓝 0
  isUnit_sub_one (r : R) (hr : ψ r ≠ 1) : IsUnit ((ψ r : A) - 1)

end LinearMap

namespace Representation

variable {R X Y A V : Type*} [CommSemiring R] [AddCommGroup X] [Module R X] [TopologicalSpace X]
  [AddCommGroup Y] [Module R Y] [TopologicalSpace Y] [CommRing A] [AddCommGroup V] [Module A V]
  {L : X →ₗ[R] Y →ₗ[R] R} {ψ : AddChar R Aˣ} {τ : Representation A (Multiplicative X) V}

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- The value of the character of `y` at `x` is that of `y - t` times that of `t`. The ring `R` may
be a semiring, so this is `LinearMap.pairingChar_add` and not the additivity of `ψ` at a
difference. -/
private theorem apply_eq_apply_sub_mul (x : X) (y t : Y) :
    ψ (L x y) = ψ (L x (y - t)) * ψ (L x t) := by
  simpa using DFunLike.congr_fun (L.pairingChar_add ψ (y - t) t) (ofAdd x)

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- On a subgroup `C`, the twists by two characters which differ by an element of the annihilator
of `C` agree. -/
private theorem charTwist_comp_subtype_congr (τ : Representation A (Multiplicative X) V)
    {C : AddSubgroup X} {y t : Y} (h : y - t ∈ C.characterAnnihilator ψ L) :
    (charTwist (L.pairingChar ψ y)⁻¹ τ).comp C.toSubgroup.subtype =
      (charTwist (L.pairingChar ψ t)⁻¹ τ).comp C.toSubgroup.subtype := by
  ext x v
  have hx := AddSubgroup.mem_characterAnnihilator.1 h _
    ((Multiplicative.mem_toSubgroup _ _).1 x.property)
  simp [apply_eq_apply_sub_mul _ y t, hx]

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- A vector on which a subgroup `C` acts by the character of `t` dies in the fibre at every `y`
whose character differs from that of `t` on `C`. -/
private theorem mem_ker_of_forall_apply_eq_smul (hψ : ∀ r, ψ r ≠ 1 → IsUnit ((ψ r : A) - 1))
    {C : AddSubgroup X} {y t : Y} {m : V}
    (hm : ∀ x ∈ C, τ (ofAdd x) m = (ψ (L x t) : A) • m)
    (h : y - t ∉ C.characterAnnihilator ψ L) :
    m ∈ Coinvariants.ker (charTwist (L.pairingChar ψ y)⁻¹ τ) := by
  rw [AddSubgroup.mem_characterAnnihilator] at h
  push Not at h
  obtain ⟨x, hx, hne⟩ := h
  refine mem_coinvariantsKer_charTwist_inv_of_apply_eq_smul (hm x hx) ?_
  have hsub : (ψ (L x t) : A) - ψ (L x y) = -((ψ (L x (y - t)) - 1) * ψ (L x t)) := by
    rw [apply_eq_apply_sub_mul x y t, Units.val_mul]
    ring
  rw [LinearMap.pairingChar_apply, toAdd_ofAdd, hsub]
  exact ((hψ _ hne).mul (ψ (L x t)).isUnit).neg

omit [TopologicalSpace X] in
/-- **The support of a vector is closed**: the set of `y` such that `v` dies in the fibre at `y` is
open. -/
theorem isOpen_setOf_mem_coinvariantsKer_charTwist_inv [ContinuousSub Y]
    (hLψ : ∀ x, {y | ψ (L x y) = 1} ∈ 𝓝 0) (v : V) :
    IsOpen {y | v ∈ Coinvariants.ker (charTwist (L.pairingChar ψ y)⁻¹ τ)} := by
  refine isOpen_iff_mem_nhds.2 fun y hy ↦ ?_
  -- The vectors which die in the fibres near `y` form a submodule containing the generators.
  let B : Submodule A V :=
    { carrier := {v | ∀ᶠ t in 𝓝 y, v ∈ Coinvariants.ker (charTwist (L.pairingChar ψ t)⁻¹ τ)}
      zero_mem' := .of_forall fun _ ↦ zero_mem _
      add_mem' := fun h h' ↦ (h.and h').mono fun _ h ↦ add_mem h.1 h.2
      smul_mem' := fun a _ h ↦ h.mono fun _ h ↦ Submodule.smul_mem _ a h }
  refine coinvariantsKer_charTwist_inv_le_iff (B := B) |>.2 (fun x w ↦ ?_) hy
  have hx : ∀ᶠ t in 𝓝 y, ψ (L x.toAdd (t - y)) = 1 :=
    ((continuous_id.sub continuous_const).tendsto' y 0 (sub_self y)) (hLψ x.toAdd)
  refine hx.mono fun t ht ↦ ?_
  rw [LinearMap.pairingChar_apply, ← one_mul (ψ (L x.toAdd y)), ← ht, ← apply_eq_apply_sub_mul,
    ← LinearMap.pairingChar_apply]
  exact apply_sub_smul_mem_coinvariantsKer_charTwist_inv x w

section Exhaustion

variable (hL : L.HasCharacterReflexiveSubgroups ψ) (hLψ : ∀ x, {y | ψ (L x y) = 1} ∈ 𝓝 0)

include hL hLψ in
/-- A vector which dies in the fibre at `y` dies in the twisted coinvariants of some
character-reflexive subgroup. -/
private theorem exists_mem_ker_comp {y : Y} {v : V}
    (h : v ∈ Coinvariants.ker (charTwist (L.pairingChar ψ y)⁻¹ τ)) :
    ∃ C : AddSubgroup X, C.IsCharacterReflexive ψ L ∧ v ∈ Coinvariants.ker
      ((charTwist (L.pairingChar ψ y)⁻¹ τ).comp C.toSubgroup.subtype) := by
  generalize charTwist (L.pairingChar ψ y)⁻¹ τ = σ at h ⊢
  let K (C : {C : AddSubgroup X // C.IsCharacterReflexive ψ L}) : Subgroup (Multiplicative X) :=
    C.val.toSubgroup
  have hK : Directed (· ≤ ·) K := fun C₁ C₂ ↦
    have ⟨C, hC, h₁, h₂⟩ := hL.exists_ge_ge C₁.property C₂.property
    ⟨⟨C, hC⟩, AddSubgroup.toSubgroup.monotone h₁, AddSubgroup.toSubgroup.monotone h₂⟩
  have hKtop : (⊤ : Subgroup (Multiplicative X)) = ⨆ C, K C := by
    refine (eq_top_iff.2 fun x _ ↦ ?_).symm
    obtain ⟨C, hC, hx⟩ := hL.exists_mem (hLψ x.toAdd)
    exact le_iSup K ⟨C, hC⟩ ((Multiplicative.mem_toSubgroup _ _).2 hx)
  have := hL.nonempty
  rw [← coinvariantsKer_comp_of_surjective σ (⊤ : Subgroup (Multiplicative X)).subtype
    fun x ↦ ⟨⟨x, Subgroup.mem_top x⟩, rfl⟩,
    σ.mem_coinvariantsKer_comp_subtype_iff_exists hK hKtop] at h
  obtain ⟨C, hC⟩ := h
  exact ⟨C, C.property, hC⟩

end Exhaustion

section Smooth

variable [τ.IsSmooth]

/-- Every vector of a smooth representation is fixed by a character-reflexive subgroup. -/
private theorem exists_isCharacterReflexive_forall_apply_eq
    (hL : L.HasCharacterReflexiveSubgroups ψ) (τ : Representation A (Multiplicative X) V)
    [τ.IsSmooth] (v : V) :
    ∃ U : AddSubgroup X, U.IsCharacterReflexive ψ L ∧ ∀ x ∈ U, τ (ofAdd x) v = v :=
  have ⟨U, hU, h⟩ := hL.exists_subset_of_mem_nhds <|
    ((IsSmooth.isOpen_stabilizer (ρ := τ) v).preimage continuous_ofAdd).mem_nhds (by simp)
  ⟨U, hU, fun _ hx ↦ mem_stabilizer.1 (h hx)⟩

/-- **The support of a vector is compact**: the set of `y` such that `v` does not die in the
fibre at `y` is compact. -/
theorem isCompact_setOf_notMem_coinvariantsKer_charTwist_inv [ContinuousSub Y]
    (hL : L.HasCharacterReflexiveSubgroups ψ) (hLψ : ∀ x, {y | ψ (L x y) = 1} ∈ 𝓝 0)
    (hψ : ∀ r, ψ r ≠ 1 → IsUnit ((ψ r : A) - 1)) (v : V) :
    IsCompact {y | v ∉ Coinvariants.ker (charTwist (L.pairingChar ψ y)⁻¹ τ)} := by
  obtain ⟨U, hU, hUv⟩ := exists_isCharacterReflexive_forall_apply_eq hL τ v
  refine hU.isCompact_characterAnnihilator.of_isClosed_subset
    (isOpen_setOf_mem_coinvariantsKer_charTwist_inv hLψ v).isClosed_compl fun y hy ↦ ?_
  by_contra h
  exact hy (mem_ker_of_forall_apply_eq_smul hψ (C := U) (t := 0)
    (fun x hx ↦ by simp [hUv x hx]) (by simpa using h))

variable [IsTopologicalAddGroup X]

/-- Averaging a vector `u` over a compact open subgroup `C` against the character of `t` gives a
vector on which `C` acts by that character, with the same class as `u` in the fibre at `t`. -/
private theorem exists_forall_apply_eq_smul (hL : L.HasCharacterReflexiveSubgroups ψ)
    (τ : Representation A (Multiplicative X) V) [τ.IsSmooth]
    {C : AddSubgroup X} (hC : C.IsCharacterReflexive ψ L)
    (hCA : HasUnitProOrder A C.toSubgroup) (t : Y) (u : V) :
    ∃ m : V, (∀ x ∈ C, τ (ofAdd x) m = (ψ (L x t) : A) • m) ∧
      m - u ∈ Coinvariants.ker
        ((charTwist (L.pairingChar ψ t)⁻¹ τ).comp C.toSubgroup.subtype) := by
  have : CompactSpace C.toSubgroup := isCompact_iff_compactSpace.1 <|
    AddSubgroup.isCompact_toSubgroup_iff.2 hC.isCompact
  have := (hL.isSmoothCharacter_pairingChar t).inv.isSmooth_charTwist τ
  have : IsSmooth ((charTwist (L.pairingChar ψ t)⁻¹ τ).comp C.toSubgroup.subtype) :=
    IsSmooth.comp continuous_subtypeVal
  refine ⟨smoothAverage _ hCA u, fun x hx ↦ ?_, smoothAverage_apply_sub_mem_ker _ hCA u⟩
  have h := apply_smoothAverage_apply
    ((charTwist (L.pairingChar ψ t)⁻¹ τ).comp C.toSubgroup.subtype) hCA
    ⟨ofAdd x, (Multiplicative.mem_toSubgroup _ _).2 hx⟩ u
  rw [MonoidHom.comp_apply, charTwist_apply_apply] at h
  conv_rhs => rw [← h]
  simp [smul_smul]

variable [IsTopologicalAddGroup Y] (hL : L.HasCharacterReflexiveSubgroups ψ)
  (hLψ : ∀ x, {y | ψ (L x y) = 1} ∈ 𝓝 0) (hψ : ∀ r, ψ r ≠ 1 → IsUnit ((ψ r : A) - 1))

omit [τ.IsSmooth] [IsTopologicalAddGroup X] in
include hL hLψ in
/-- A vector which dies in every fibre dies, at all points of a compact set, in the twisted
coinvariants of one character-reflexive subgroup. -/
private theorem exists_forall_mem_ker_comp {K : Set Y} (hK : IsCompact K) {v : V}
    (hv : ∀ y, v ∈ Coinvariants.ker (charTwist (L.pairingChar ψ y)⁻¹ τ)) :
    ∃ C : AddSubgroup X, C.IsCharacterReflexive ψ L ∧ ∀ y ∈ K, v ∈ Coinvariants.ker
      ((charTwist (L.pairingChar ψ y)⁻¹ τ).comp C.toSubgroup.subtype) := by
  have mono {σ : Representation A (Multiplicative X) V} {C C' : AddSubgroup X} (h : C ≤ C')
      (hy : v ∈ Coinvariants.ker (σ.comp C.toSubgroup.subtype)) :
      v ∈ Coinvariants.ker (σ.comp C'.toSubgroup.subtype) :=
    coinvariantsKer_comp_le (σ.comp C'.toSubgroup.subtype)
      (Subgroup.inclusion (AddSubgroup.toSubgroup.monotone h)) hy
  have := hL.nonempty
  obtain ⟨C, hCK⟩ := hK.elim_directed_cover
    (fun C : {C : AddSubgroup X // C.IsCharacterReflexive ψ L} ↦ {y | v ∈ Coinvariants.ker
      ((charTwist (L.pairingChar ψ y)⁻¹ τ).comp C.val.toSubgroup.subtype)})
    (fun C ↦ isOpen_iff_mem_nhds.2 fun y hy ↦
      (C.property.eventually_sub_mem_characterAnnihilator y).mono fun t ht ↦ by
        rwa [charTwist_comp_subtype_congr τ ht])
    (fun y _ ↦ have ⟨C, hC, hy⟩ := exists_mem_ker_comp hL hLψ (hv y)
      Set.mem_iUnion.2 ⟨⟨C, hC⟩, hy⟩)
    (fun C₁ C₂ ↦ have ⟨C, hC, h₁, h₂⟩ := hL.exists_ge_ge C₁.property C₂.property
      ⟨⟨C, hC⟩, fun _ ↦ mono h₁, fun _ ↦ mono h₂⟩)
  exact ⟨C, C.property, hCK⟩

omit [IsTopologicalAddGroup Y] in
/-- If a vector `v` fixed by `U` dies in the twisted coinvariants of `C` at a point `y` of `U^⊥`,
then its average over `C / U` against the character of `y` vanishes. -/
private theorem sum_inv_smul_apply_out_eq_zero (hL : L.HasCharacterReflexiveSubgroups ψ)
    {C U : AddSubgroup X} (hC : C.IsCharacterReflexive ψ L) (hU : U.IsCharacterReflexive ψ L)
    (hCA : HasUnitProOrder A C.toSubgroup)
    [Fintype (C.toSubgroup ⧸ U.toSubgroup.subgroupOf C.toSubgroup)] {v : V}
    (hUv : ∀ x ∈ U, τ (ofAdd x) v = v) {y : Y} (hy : y ∈ U.characterAnnihilator ψ L)
    (hv : v ∈ Coinvariants.ker ((charTwist (L.pairingChar ψ y)⁻¹ τ).comp C.toSubgroup.subtype)) :
    ∑ a : C.toSubgroup ⧸ U.toSubgroup.subgroupOf C.toSubgroup,
      (((ψ (L (a.out : Multiplicative X).toAdd y))⁻¹ : Aˣ) : A) • τ a.out v = 0 := by
  have : CompactSpace C.toSubgroup := isCompact_iff_compactSpace.1 <|
    AddSubgroup.isCompact_toSubgroup_iff.2 hC.isCompact
  have := (hL.isSmoothCharacter_pairingChar y).inv.isSmooth_charTwist τ
  have : IsSmooth ((charTwist (L.pairingChar ψ y)⁻¹ τ).comp C.toSubgroup.subtype) :=
    IsSmooth.comp continuous_subtypeVal
  have h := relNorm_apply_eq_zero_of_mem_coinvariantsKer
    ((charTwist (L.pairingChar ψ y)⁻¹ τ).comp C.toSubgroup.subtype)
    hCA (H := U.toSubgroup.subgroupOf C.toSubgroup)
    ((AddSubgroup.isOpen_toSubgroup_iff.2 hU.isOpen).preimage continuous_subtypeVal)
    (fun x hx ↦ mem_stabilizer.2 ?_) hv
  · simpa [relNorm_apply] using h
  · have hx' : (x : Multiplicative X).toAdd ∈ U := by
      rwa [Subgroup.mem_subgroupOf, Multiplicative.mem_toSubgroup] at hx
    have h1 := AddSubgroup.mem_characterAnnihilator.1 hy _ hx'
    have h2 := hUv _ hx'
    rw [ofAdd_toAdd] at h2
    simp [h1, h2]

include hL hLψ hψ in
/-- **A vector is determined by its fibres**: a vector of a smooth representation which dies in
every fibre is zero. -/
theorem eq_zero_of_forall_mem_coinvariantsKer_charTwist_inv {v : V}
    (hv : ∀ y, v ∈ Coinvariants.ker (charTwist (L.pairingChar ψ y)⁻¹ τ)) : v = 0 := by
  classical
  obtain ⟨U, hU, hUv⟩ := exists_isCharacterReflexive_forall_apply_eq hL τ v
  obtain ⟨C, hC, hCv⟩ :=
    exists_forall_mem_ker_comp hL hLψ hU.isCompact_characterAnnihilator hv
  obtain ⟨_, _⟩ := hC.finite_quotient hU
  let := Fintype.ofFinite (C.toSubgroup ⧸ U.toSubgroup.subgroupOf C.toSubgroup)
  let := Fintype.ofFinite ((U.characterAnnihilator ψ L).toSubgroup ⧸
    (C.characterAnnihilator ψ L).toSubgroup.subgroupOf (U.characterAnnihilator ψ L).toSubgroup)
  -- By Fourier inversion, the sum of the averages of `v` over `C / U` against the characters in
  -- `U^⊥ / C^⊥` is the order of `U^⊥ / C^⊥` times `v`.
  have hsum := sum_sum_smul_quotient_subgroupOf_out
    (c := fun x ↦ (Units.coeHom A).comp (L.flip.pairingChar ψ x.toAdd)⁻¹)
    (KP := C.toSubgroup) (NP := U.toSubgroup) (KQ := (U.characterAnnihilator ψ L).toSubgroup)
    (NQ := (C.characterAnnihilator ψ L).toSubgroup) (f := fun x ↦ τ x v) (x := v)
    (fun x hx y hy ↦ by
      simpa using AddSubgroup.mem_characterAnnihilator.1
        ((Multiplicative.mem_toSubgroup _ _).1 hy) _ ((Multiplicative.mem_toSubgroup _ _).1 hx))
    (fun x hx y hy ↦ by
      simpa using AddSubgroup.mem_characterAnnihilator.1
        ((Multiplicative.mem_toSubgroup _ _).1 hy) _ ((Multiplicative.mem_toSubgroup _ _).1 hx))
    (fun x _ h ↦ (Multiplicative.mem_toSubgroup _ _).2 <| hU.mem_iff.2 fun y hy ↦ by
      simpa using h (ofAdd y) ((Multiplicative.mem_toSubgroup _ _).2 hy))
    (fun x _ y _ hxy ↦ by
      have hr : ψ (L (-x.toAdd) y.toAdd) = (ψ (L x.toAdd y.toAdd))⁻¹ := by
        simpa using map_inv (L.pairingChar ψ y.toAdd) x
      have hu := hψ (L (-x.toAdd) y.toAdd) fun h ↦ hxy (by simp [← hr, h])
      simpa [hr] using hu.mem_nonZeroDivisors)
    (fun x hx ↦ hUv _ ((Multiplicative.mem_toSubgroup _ _).1 hx))
  rw [Finset.sum_eq_zero fun b _ ↦ ?_, ← Nat.cast_smul_eq_nsmul A, ← Nat.card_eq_fintype_card]
    at hsum
  · refine IsUnit.smul_eq_zero ?_ |>.1 hsum.symm
    refine isUnit_natCard_quotient_of_forall_notMem (L := L.flip) hψ fun y _ hy ↦ ?_
    rw [AddSubgroup.mem_characterAnnihilator] at hy
    push Not at hy
    obtain ⟨x, hx, hxy⟩ := hy
    exact ⟨x, hxy, fun _ h ↦ AddSubgroup.mem_characterAnnihilator.1 h x hx⟩
  · have hb := (Multiplicative.mem_toSubgroup _ _).1 b.out.property
    simpa using sum_inv_smul_apply_out_eq_zero hL hC hU (hL.hasUnitProOrder hψ hC.isCompact) hUv hb
      (hCv _ hb)

include hL hψ in
/-- **Gluing.** Let `w : Y → V` be a family of vectors which die in the fibres outside a compact set
`K`, and whose classes are locally constant along `K`: near each `y ∈ K`, they are the classes of
one vector. Then there is one vector `v` with the same class as `w y` in the fibre at every `y`. -/
theorem exists_forall_sub_mem_coinvariantsKer_charTwist_inv {K : Set Y} (hK : IsCompact K)
    (w : Y → V)
    (hw₀ : ∀ y ∉ K, w y ∈ Coinvariants.ker (charTwist (L.pairingChar ψ y)⁻¹ τ))
    (hw : ∀ y ∈ K, ∃ u, ∀ᶠ t in 𝓝 y,
      u - w t ∈ Coinvariants.ker (charTwist (L.pairingChar ψ t)⁻¹ τ)) :
    ∃ v, ∀ y, v - w y ∈ Coinvariants.ker (charTwist (L.pairingChar ψ y)⁻¹ τ) := by
  classical
  -- One neighbourhood `D` of `0` serves all points of `K`.
  obtain ⟨D, hD, hDw⟩ : ∃ D ∈ 𝓝 (0 : Y), ∀ c ∈ K, ∃ u, ∀ y, y - c ∈ D →
      u - w y ∈ Coinvariants.ker (charTwist (L.pairingChar ψ y)⁻¹ τ) := by
    choose! u hu using hw
    obtain ⟨D, hD, h⟩ := hK.lebesgue_number_lemma_nhds_zero hu
    refine ⟨D, hD, fun c hc ↦ ?_⟩
    obtain ⟨z, -, hz⟩ := h c hc
    exact ⟨u z, fun y hy ↦ by simpa using hz (y - c) hy⟩
  obtain ⟨C, hC, hCD⟩ := hL.exists_characterAnnihilator_subset_of_mem_nhds hD
  choose! u hu using hDw
  -- For each of the finitely many cosets of `C^⊥` meeting `K`, choose a point `c` of `K` in it.
  have hdisc := QuotientAddGroup.discreteTopology hC.isOpen_characterAnnihilator
  have hfin : ((QuotientAddGroup.mk : Y → Y ⧸ C.characterAnnihilator ψ L) '' K).Finite :=
    (hK.image QuotientAddGroup.continuous_mk).finite_of_discrete
  choose! c hcK hc using fun (q : Y ⧸ C.characterAnnihilator ψ L)
    (hq : q ∈ (QuotientAddGroup.mk : Y → Y ⧸ C.characterAnnihilator ψ L) '' K) ↦ hq
  choose m hm hmu using fun q ↦
    exists_forall_apply_eq_smul hL τ hC (hL.hasUnitProOrder hψ hC.isCompact) (c q) (u (c q))
  refine ⟨∑ q ∈ hfin.toFinset, m q, fun y ↦ ?_⟩
  have hoff (q) (hq : q ∈ hfin.toFinset) (hne : q ≠ y) :
      m q ∈ Coinvariants.ker (charTwist (L.pairingChar ψ y)⁻¹ τ) := by
    refine mem_ker_of_forall_apply_eq_smul hψ (hm q) fun h ↦ hne ?_
    rw [← hc q (hfin.mem_toFinset.1 hq)]
    exact QuotientAddGroup.eq.2 (by rwa [neg_add_eq_sub])
  by_cases hy : (y : Y ⧸ C.characterAnnihilator ψ L) ∈ hfin.toFinset
  · rw [← Finset.add_sum_erase _ _ hy, add_sub_right_comm]
    refine add_mem ?_ (Submodule.sum_mem _ fun q hq ↦
      hoff q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq))
    have hyc : y - c y ∈ C.characterAnnihilator ψ L := by
      rw [← neg_add_eq_sub]
      exact QuotientAddGroup.eq.1 (hc _ (hfin.mem_toFinset.1 hy))
    rw [← sub_add_sub_cancel _ (u (c y))]
    refine add_mem (coinvariantsKer_comp_le _ _ (charTwist_comp_subtype_congr τ hyc ▸ hmu y))
      (hu _ (hcK _ (hfin.mem_toFinset.1 hy)) y (hCD hyc))
  · refine sub_mem (Submodule.sum_mem _ fun q hq ↦ hoff q hq fun h ↦ hy (h ▸ hq)) (hw₀ y fun h ↦ ?_)
    exact hy (hfin.mem_toFinset.2 ⟨y, h, rfl⟩)

end Smooth

end Representation
