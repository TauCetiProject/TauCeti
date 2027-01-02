/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import TauCeti.Algebra.Group.Action.End
public import TauCeti.Algebra.Group.Subgroup.Pointwise
public import TauCeti.GroupTheory.DoubleCoset.Basic
public import TauCeti.GroupTheory.DoubleCoset.Finite
public import TauCeti.GroupTheory.DoubleCoset.Orbits
public import TauCeti.GroupTheory.QuotientGroup.Basic
import TauCeti.Algebra.Group.Subgroup.Conjugates

/-!
# The Mackey subgroup

For subgroups `H` and `K` of a group `G` and an element `s : G`, the *Mackey subgroup*

`mackeySubgroup s H K = K ⊓ sHs⁻¹`

is the subgroup on which the summand of the Mackey decomposition attached to the double coset
`KsH` lives: the conjugate representation `{}^s A` is a representation of `sHs⁻¹`, it is restricted
along `mackeySubgroup s H K ≤ sHs⁻¹` and then induced along `mackeySubgroup s H K ≤ K`.  The two
inclusions are pinned here as `TauCeti.mackeyToConjH` and `TauCeti.mackeyToK`; there is no second
intersection with `K`.

The reason the Mackey subgroup is the right object is geometric.  The group `K` acts on `G ⧸ H` by
translation, and the stabilizer of the coset `sH` is exactly `mackeySubgroup s H K`
(`TauCeti.stabilizer_eq_mackeySubgroup_subgroupOf`, resting on the description
`TauCeti.stabilizer_quotientGroup_mk` of the stabilizer in `G` as the conjugate `sHs⁻¹`).  The
`K`-orbit of `sH` is the image of the double coset `KsH`
(`TauCeti.preimage_orbit_eq_doubleCoset`), so the partition of `G ⧸ H` into `K`-orbits is the
partition of `G` into double cosets, and orbit-stabilizer turns each orbit into an index:
`|K·sH| = [K : K ⊓ sHs⁻¹]`.  This is the combinatorial content of the Mackey decomposition, and it
yields the classical double-coset size formula `|KsH| · |K ⊓ sHs⁻¹| = |K| · |H|`
(`TauCeti.card_doubleCoset_mul_card_inf_conj_smul`).  The facts about the translation action
that this rests on are generic group theory and live with the topics they belong to: the
stabilizer description and the orbit size in `TauCeti.GroupTheory.QuotientGroup.Basic`, the
identification of a double coset with an orbit in `TauCeti.GroupTheory.DoubleCoset.Orbits`, and
the double-coset size formulas in `TauCeti.GroupTheory.DoubleCoset.Finite`.

Because the Mackey decomposition is indexed by double cosets while its summands are built from a
*chosen* representative, the dependence on the representative has to be pinned too: replacing `s`
by `k * s * h` with `k ∈ K` and `h ∈ H` conjugates the Mackey subgroup by `k`
(`TauCeti.mackeySubgroup_conj`), so the two subgroups are isomorphic
(`TauCeti.mackeySubgroupCongr`) and in particular have the same index in `K`.  Nothing here asserts
a canonical representative-independent summand; that would need coherent conjugation equivalences
of the representations themselves.

Everything in this file is a statement about subgroups of `G`, with no coefficients and no
representations; it is placed with the induction files because `mackeySubgroup` is the subgroup
along which the restriction and induction in each summand of the Mackey decomposition run.

## Main definitions

* `TauCeti.mackeySubgroup`: the subgroup `K ⊓ sHs⁻¹`.
* `TauCeti.mackeyToK`, `TauCeti.mackeyToConjH`: the two inclusions of the Mackey subgroup, into
  `K` and into `sHs⁻¹`.
* `TauCeti.mackeySubgroupCongr`: the isomorphism between the Mackey subgroups of two
  representatives of one double coset, and `TauCeti.mackeySubgroupOfCongr`, the same isomorphism
  with both sides read as subgroups of `K`.
* `TauCeti.mackeySubgroupSelfEquiv`: the identification of the Mackey subgroup of a representative
  lying in `H` with `H` itself.
* `TauCeti.mackeySubgroupNormalEquiv`: for normal `H`, the same identification at every
  representative.
* `MonoidHom.mackeyComap`: the preimage `f⁻¹(sHs⁻¹)` under a homomorphism `f`.

## Main statements

* `TauCeti.stabilizer_eq_mackeySubgroup_subgroupOf`: the stabilizer of `sH` in `K` is the Mackey
  subgroup.
* `TauCeti.mem_mackeySubgroup_subgroupOf_iff_inclusion_mem`,
  `TauCeti.surjective_mk_inclusion_mackeySubgroup`,
  `TauCeti.exists_inv_mul_mem_mackeySubgroup_of_le`: Mackey subgroups of smaller subgroups.
* `TauCeti.mackeySubgroup_conj`: changing the double-coset representative conjugates the Mackey
  subgroup.
* `TauCeti.relIndex_mackeySubgroup_conj`: that index depends only on the double coset.
* `TauCeti.invMulMulMemEquivMackeySubgroup`, `TauCeti.nonempty_equiv_mackeySubgroup_of_mk_eq`,
  `TauCeti.natCard_inv_mul_mul_mem`, `TauCeti.natCard_inv_mul_mul_mem_eq_ite`,
  `TauCeti.finite_inv_mul_mul_mem`: the `k ∈ K` with `s⁻¹ k s ∈ H` are the Mackey subgroup, and
  for `y` in the double coset `KsH` the `k ∈ K` with `s⁻¹ k y ∈ H` are in bijection with it (and
  empty off `KsH`).
* `TauCeti.nonempty_mulEquiv_mackeySubgroup_of_mk_eq`: two representatives of one double coset
  have isomorphic Mackey subgroups.
* `TauCeti.stabilizer_smul_eq_mackeySubgroup_subgroupOf`: the same stabilizer description for an
  arbitrary `G`-set, at a translate `s • p`.
* `TauCeti.mackeySubgroup_eq_bot_or_conj_smul_le_of_prime_card`: for `H` of prime order the Mackey
  subgroup is `⊥` unless the whole conjugate `sHs⁻¹` lies in `K`.
* `TauCeti.mackeySubgroup_self_eq_bot_or_conj_smul_eq_self_of_prime_card`: at `K = H` that
  dichotomy reads: `H` meets each of its conjugates in `⊥` or in itself.
* `TauCeti.exists_notMem_mackeySubgroup_eq_bot_of_prime_card_of_not_normal`: a non-normal subgroup
  of prime order therefore has a conjugate meeting it trivially.
* `TauCeti.mackeySubgroup_comap`, `TauCeti.finite_mackeySubgroup_comap`: pulling back subgroups
  along a group homomorphism commutes with forming the Mackey subgroup, and preserves finiteness
  when the homomorphism is injective.
* `TauCeti.map_mackeySubgroup`: the image of `K ⊓ sHs⁻¹` under a homomorphism whose kernel lies in
  `K`.
* `MonoidHom.mackeyComap_mul_of_mem`, `MonoidHom.mackeyComap_apply_mul`: dependence of
  `f⁻¹(sHs⁻¹)` on the representative `s` of a double coset.
* `MonoidHom.mackeyComap_subtype`, `MonoidHom.map_mackeyComap`: comparison of `f⁻¹(sHs⁻¹)` with
  the Mackey subgroup.
* `TauCeti.mackeySubgroup_pi`: the Mackey subgroup of a tuple at product subgroups is the product
  of the Mackey subgroups of its coordinates.
* `MonoidHom.natCard_comap_map_stabilizer_dvd`: the preimage under an injective `ψ : Δ →* Q` of the
  `π`-image of the `K`-stabilizer of a coset `g Γ` has order dividing `|Γ ∩ g⁻¹ K g|`.

## References

* [J.-P. Serre, *Linear Representations of Finite Groups*][serre1977], Section 7.3.

## Provenance

`MonoidHom.natCard_comap_map_stabilizer_dvd` is adapted and generalized from
`New.Patching.BaseLevel.card_comap_map_stabilizer_dvd` in `grh/src/Lib/GaloisRep/TaylorWiles.lean`
of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open MulAction
open scoped Pointwise

namespace TauCeti

variable {G : Type*} [Group G]

/-- The **Mackey subgroup** `K ⊓ sHs⁻¹`: the subgroup carrying the summand of the Mackey
decomposition attached to the double coset `KsH`.

It comes with the two inclusions `TauCeti.mackeyToConjH` into `sHs⁻¹`, along which the conjugate
representation `{}^s A` is restricted, and `TauCeti.mackeyToK` into `K`, along which the result is
induced. -/
def mackeySubgroup (s : G) (H K : Subgroup G) : Subgroup G :=
  K ⊓ MulAut.conj s • H

variable {s : G} {H K : Subgroup G}

/-- The Mackey subgroup unfolded: it is the intersection of `K` with the conjugate `sHs⁻¹`. -/
theorem mackeySubgroup_def (s : G) (H K : Subgroup G) :
    mackeySubgroup s H K = K ⊓ MulAut.conj s • H :=
  (rfl)

@[simp]
theorem mem_mackeySubgroup_iff {x : G} :
    x ∈ mackeySubgroup s H K ↔ x ∈ K ∧ s⁻¹ * x * s ∈ H := by
  simp [mackeySubgroup_def]

variable (s H K) in
/-- An element `y` of the Mackey subgroup `K ∩ sHs⁻¹`, read inside `K`, is conjugated into `H`
by `s⁻¹`: `s⁻¹ y s ∈ H`. -/
theorem inv_mul_mul_mem_of_mem_mackeySubgroup (y : (mackeySubgroup s H K).subgroupOf K) :
    s⁻¹ * (K.subtype.comp ((mackeySubgroup s H K).subgroupOf K).subtype) y * s ∈ H :=
  (mem_mackeySubgroup_iff.mp (Subgroup.mem_subgroupOf.mp y.property)).2

section Inclusion

/-! Restriction of Mackey subgroups to smaller subgroups `H' ≤ H` and `K' ≤ K`, when conjugation by
`s⁻¹` sends an element of `K'` that it sends into `H` into `H'`. -/

variable {H' K' : Subgroup G}

/-- If `s⁻¹xs ∈ H'` for every `x ∈ K'` with `s⁻¹xs ∈ H`, then the Mackey subgroup of `H'` and `K'`
is the preimage in `K'` of that of `H` and `K`. -/
theorem mem_mackeySubgroup_subgroupOf_iff_inclusion_mem (hK : K' ≤ K) (hH : H' ≤ H)
    (hs : ∀ x ∈ K', s⁻¹ * x * s ∈ H → s⁻¹ * x * s ∈ H') (x : K') :
    x ∈ (mackeySubgroup s H' K').subgroupOf K' ↔
      Subgroup.inclusion hK x ∈ (mackeySubgroup s H K).subgroupOf K := by
  simp only [Subgroup.mem_subgroupOf, mem_mackeySubgroup_iff, Subgroup.coe_inclusion]
  exact ⟨fun h ↦ ⟨hK h.1, hH h.2⟩, fun h ↦ ⟨x.property, hs x x.property h.2⟩⟩

/-- If `K s H = K' s H` for a subgroup `K' ≤ K`, then `K'` meets every coset of the Mackey subgroup
in `K`. -/
theorem surjective_mk_inclusion_mackeySubgroup (hK : K' ≤ K)
    (hs : ∀ g ∈ K, ∃ x ∈ K', x⁻¹ * g ∈ mackeySubgroup s H K) :
    Function.Surjective fun x : K' ↦
      (Subgroup.inclusion hK x : K ⧸ (mackeySubgroup s H K).subgroupOf K) := fun q ↦ by
  induction q using QuotientGroup.induction_on with | H g => ?_
  obtain ⟨x, hx, h⟩ := hs g g.property
  exact ⟨⟨x, hx⟩, QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 h)⟩

/-- Let `L ≤ K' ≤ K`. If `K s H = L s H`, and `s⁻¹xs ∈ H'` for every `x ∈ K'` with `s⁻¹xs ∈ H`, then
`K' s H' = L s H'`. -/
theorem exists_inv_mul_mem_mackeySubgroup_of_le {L : Subgroup G} (hK : K' ≤ K) (hL : L ≤ K')
    (hs : ∀ x ∈ K', s⁻¹ * x * s ∈ H → s⁻¹ * x * s ∈ H')
    (h : ∀ g ∈ K, ∃ x ∈ L, x⁻¹ * g ∈ mackeySubgroup s H K) :
    ∀ g ∈ K', ∃ x ∈ L, x⁻¹ * g ∈ mackeySubgroup s H' K' := fun g hg ↦ by
  obtain ⟨x, hx, hxg⟩ := h g (hK hg)
  have hxg' := mul_mem (inv_mem (hL hx)) hg
  exact ⟨x, hx, mem_mackeySubgroup_iff.2 ⟨hxg', hs _ hxg' (mem_mackeySubgroup_iff.1 hxg).2⟩⟩

end Inclusion

/-- Enlarging the first subgroup argument enlarges the Mackey subgroup. -/
theorem mackeySubgroup_mono_left {J : Subgroup G} (h : H ≤ J) :
    mackeySubgroup s H K ≤ mackeySubgroup s J K := by
  intro x hx
  exact mem_mackeySubgroup_iff.mpr ((mem_mackeySubgroup_iff.mp hx).imp_right (fun hy ↦ h hy))

/-- The Mackey subgroup is contained in `K`, the second subgroup argument. -/
theorem mackeySubgroup_le_right : mackeySubgroup s H K ≤ K :=
  inf_le_left

/-- The Mackey subgroup is contained in the conjugate `sHs⁻¹` of the first subgroup argument. -/
theorem mackeySubgroup_le_conj : mackeySubgroup s H K ≤ MulAut.conj s • H :=
  inf_le_right

variable (s H K) in
/-- The inclusion of the Mackey subgroup into `K`, along which the Mackey summand is induced. -/
def mackeyToK : mackeySubgroup s H K →* K :=
  Subgroup.inclusion mackeySubgroup_le_right

variable (s H K) in
/-- The inclusion of the Mackey subgroup into `sHs⁻¹`, along which the conjugate representation
`{}^s A` is restricted. -/
def mackeyToConjH : mackeySubgroup s H K →* (MulAut.conj s • H : Subgroup G) :=
  Subgroup.inclusion mackeySubgroup_le_conj

@[simp]
theorem coe_mackeyToK_apply (x : mackeySubgroup s H K) : (mackeyToK s H K x : G) = (x : G) :=
  (rfl)

@[simp]
theorem coe_mackeyToConjH_apply (x : mackeySubgroup s H K) :
    (mackeyToConjH s H K x : G) = (x : G) :=
  (rfl)

theorem mackeyToK_injective : Function.Injective (mackeyToK s H K) :=
  Subgroup.inclusion_injective _

theorem mackeyToConjH_injective : Function.Injective (mackeyToConjH s H K) :=
  Subgroup.inclusion_injective _

section Special

-- Not `@[simp]`: `simp` reaches `K ⊓ H` here through `mackeySubgroup_of_mem` and `one_mem`.
theorem mackeySubgroup_one (H K : Subgroup G) : mackeySubgroup 1 H K = K ⊓ H := by
  rw [mackeySubgroup_def, conj_one_smul]

/-- A representative lying in `H` gives back the plain intersection `K ⊓ H`. -/
@[simp]
theorem mackeySubgroup_of_mem (hs : s ∈ H) : mackeySubgroup s H K = K ⊓ H := by
  rw [mackeySubgroup_def, Subgroup.conj_smul_eq_self_of_mem hs]

/-- A representative lying in `H` has all of `H` for its Mackey subgroup, so the Mackey subgroup
sits inside `H` as the top subgroup. -/
theorem mackeySubgroup_subgroupOf_self_of_mem (hs : s ∈ H) :
    (mackeySubgroup s H H).subgroupOf H = ⊤ := by
  rw [mackeySubgroup_of_mem hs, inf_idem, Subgroup.subgroupOf_self]

/-- The Mackey subgroup of a representative lying in `H`, identified with `H` itself. -/
noncomputable def mackeySubgroupSelfEquiv (hs : s ∈ H) :
    ((mackeySubgroup s H H).subgroupOf H) ≃* H :=
  (MulEquiv.subgroupCongr (mackeySubgroup_subgroupOf_self_of_mem hs)).trans Subgroup.topEquiv

@[simp]
theorem coe_mackeySubgroupSelfEquiv_apply (hs : s ∈ H)
    (y : (mackeySubgroup s H H).subgroupOf H) :
    (mackeySubgroupSelfEquiv hs y : H) = (y : H) :=
  (rfl)

/-- For a representative in `H`, the canonical Mackey-subgroup inclusion covers all of `H`. -/
theorem mackeySubgroup_subgroupOf_subtype_surjective (hs : s ∈ H) :
    Function.Surjective ((mackeySubgroup s H H).subgroupOf H).subtype := by
  intro h
  obtain ⟨y, hy⟩ := (mackeySubgroupSelfEquiv hs).surjective h
  exact ⟨y, (coe_mackeySubgroupSelfEquiv_apply hs y).symm.trans hy⟩

/-- For a normal `H` the Mackey subgroup does not depend on the representative at all: it is
`K ⊓ H` for every `s`.  This is why Clifford theory over a normal subgroup only ever sees the one
intersection. -/
@[simp]
theorem mackeySubgroup_of_normal [H.Normal] : mackeySubgroup s H K = K ⊓ H := by
  rw [mackeySubgroup_def, Subgroup.Normal.conj_smul_eq_self]

/-- For a normal subgroup, the Mackey subgroup at every representative is the whole subgroup.
This is the group equivalence used to read a Mackey intertwining space over `H` itself. -/
noncomputable def mackeySubgroupNormalEquiv (s : G) [H.Normal] :
    ((mackeySubgroup s H H).subgroupOf H) ≃* H :=
  (MulEquiv.subgroupCongr (by
    rw [mackeySubgroup_of_normal, inf_idem, Subgroup.subgroupOf_self])).trans Subgroup.topEquiv

@[simp]
theorem coe_mackeySubgroupNormalEquiv_apply (s : G) [H.Normal]
    (y : (mackeySubgroup s H H).subgroupOf H) :
    (mackeySubgroupNormalEquiv s y : H) = (y : H) := by
  simp [mackeySubgroupNormalEquiv]

/-- The homomorphism underlying `mackeySubgroupNormalEquiv` is the canonical inclusion into `H`. -/
@[simp]
theorem coe_mackeySubgroupNormalEquiv (s : G) [H.Normal] :
    (mackeySubgroupNormalEquiv (H := H) s : ((mackeySubgroup s H H).subgroupOf H) →* H) =
      ((mackeySubgroup s H H).subgroupOf H).subtype := by
  ext y
  exact congrArg Subtype.val (coe_mackeySubgroupNormalEquiv_apply s y)

/-- Inducing from the whole group leaves nothing to intersect: the Mackey subgroup is `K`. -/
-- Not `@[simp]`: `simp` reaches `K` here through `mackeySubgroup_of_mem` and `Subgroup.mem_top`.
theorem mackeySubgroup_top_left (s : G) (K : Subgroup G) : mackeySubgroup s ⊤ K = K := by
  ext x; simp

/-- Restricting to the whole group leaves the bare conjugate `sHs⁻¹`. -/
@[simp]
theorem mackeySubgroup_top_right (s : G) (H : Subgroup G) :
    mackeySubgroup s H ⊤ = MulAut.conj s • H := by
  ext x; simp

end Special

section Representative

/-- **Changing the representative of a double coset conjugates the Mackey subgroup.** Replacing
`s` by `k * s * h`, with `k ∈ K` and `h ∈ H`, leaves the double coset `KsH` unchanged and
replaces `K ⊓ sHs⁻¹` by its conjugate `k (K ⊓ sHs⁻¹) k⁻¹`. -/
theorem mackeySubgroup_conj {k h : G} (hk : k ∈ K) (hh : h ∈ H) :
    mackeySubgroup (k * s * h) H K = MulAut.conj k • mackeySubgroup s H K := by
  rw [mackeySubgroup_def, mackeySubgroup_def, Subgroup.smul_inf,
    Subgroup.conj_smul_eq_self_of_mem hk, conj_mul_smul, conj_mul_smul,
    Subgroup.conj_smul_eq_self_of_mem hh]

/-- The Mackey subgroups of two representatives of one double coset are isomorphic, by
conjugation.  This is the invariance that makes the *index* of the Mackey subgroup, and hence the
dimension of the Mackey summand, a function of the double coset alone. -/
def mackeySubgroupCongr {k h : G} (hk : k ∈ K) (hh : h ∈ H) (s : G) :
    mackeySubgroup s H K ≃* mackeySubgroup (k * s * h) H K :=
  (Subgroup.equivSMul (MulAut.conj k) (mackeySubgroup s H K)).trans
    (MulEquiv.subgroupCongr (mackeySubgroup_conj hk hh).symm)

@[simp]
theorem coe_mackeySubgroupCongr_apply {k h : G} (hk : k ∈ K) (hh : h ∈ H) (s : G)
    (x : mackeySubgroup s H K) :
    (mackeySubgroupCongr hk hh s x : G) = k * (x : G) * k⁻¹ := by
  simp [mackeySubgroupCongr]

@[simp]
theorem coe_mackeySubgroupCongr_symm_apply {k h : G} (hk : k ∈ K) (hh : h ∈ H) (s : G)
    (y : mackeySubgroup (k * s * h) H K) :
    ((mackeySubgroupCongr hk hh s).symm y : G) = k⁻¹ * (y : G) * k := by
  have hy : k * ((mackeySubgroupCongr hk hh s).symm y : G) * k⁻¹ = (y : G) := by
    rw [← coe_mackeySubgroupCongr_apply hk hh s, MulEquiv.apply_symm_apply]
  rw [← hy]
  simp [mul_assoc]

/-- The same isomorphism as `TauCeti.mackeySubgroupCongr`, with both Mackey subgroups read
inside `K` along `TauCeti.mackeySubgroup_le_right`.  That is where the Mackey summands live, so
this is the form in which a change of representative is transported. -/
def mackeySubgroupOfCongr {k h : G} (hk : k ∈ K) (hh : h ∈ H) (s : G) :
    (mackeySubgroup s H K).subgroupOf K ≃* (mackeySubgroup (k * s * h) H K).subgroupOf K :=
  ((Subgroup.subgroupOfEquivOfLe (mackeySubgroup_le_right (s := s) (H := H) (K := K))).trans
      (mackeySubgroupCongr hk hh s)).trans
    (Subgroup.subgroupOfEquivOfLe
      (mackeySubgroup_le_right (s := k * s * h) (H := H) (K := K))).symm

@[simp]
theorem coe_mackeySubgroupOfCongr_apply {k h : G} (hk : k ∈ K) (hh : h ∈ H) (s : G)
    (y : (mackeySubgroup s H K).subgroupOf K) :
    ((mackeySubgroupOfCongr hk hh s y : K) : G) = k * ((y : K) : G) * k⁻¹ := by
  simp [mackeySubgroupOfCongr]

@[simp]
theorem coe_mackeySubgroupOfCongr_symm_apply {k h : G} (hk : k ∈ K) (hh : h ∈ H) (s : G)
    (y : (mackeySubgroup (k * s * h) H K).subgroupOf K) :
    (((mackeySubgroupOfCongr hk hh s).symm y : K) : G) = k⁻¹ * ((y : K) : G) * k := by
  have hy : k * ((((mackeySubgroupOfCongr hk hh s).symm y : K)) : G) * k⁻¹ = ((y : K) : G) := by
    rw [← coe_mackeySubgroupOfCongr_apply hk hh s, MulEquiv.apply_symm_apply]
  rw [← hy]
  simp [mul_assoc]

/-- The `k ∈ K` with `s⁻¹ k s ∈ H` are the elements of the Mackey subgroup `K ⊓ sHs⁻¹`. -/
def invMulMulMemEquivMackeySubgroup (s : G) (H K : Subgroup G) :
    {k : K // s⁻¹ * k * s ∈ H} ≃ mackeySubgroup s H K :=
  (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ K) fun g ↦ s⁻¹ * g * s ∈ H).trans
    (Equiv.subtypeEquivRight fun _ ↦ mem_mackeySubgroup_iff.symm)

/-- `TauCeti.invMulMulMemEquivMackeySubgroup` does not change the underlying element of `G`. -/
@[simp]
theorem coe_invMulMulMemEquivMackeySubgroup_apply (s : G) (H K : Subgroup G)
    (k : {k : K // s⁻¹ * k * s ∈ H}) : (invMulMulMemEquivMackeySubgroup s H K k : G) = k := by
  simp [invMulMulMemEquivMackeySubgroup]

/-- Read in `K` along `TauCeti.mackeyToK`, `TauCeti.invMulMulMemEquivMackeySubgroup` does not
change the element of `K`. -/
@[simp]
theorem mackeyToK_invMulMulMemEquivMackeySubgroup_apply (s : G) (H K : Subgroup G)
    (k : {k : K // s⁻¹ * k * s ∈ H}) :
    mackeyToK s H K (invMulMulMemEquivMackeySubgroup s H K k) = k.val :=
  Subtype.ext (by simp)

/-- The inverse of `TauCeti.invMulMulMemEquivMackeySubgroup` is `TauCeti.mackeyToK` on the
underlying element of `K`. -/
@[simp]
theorem coe_invMulMulMemEquivMackeySubgroup_symm_apply (s : G) (H K : Subgroup G)
    (m : mackeySubgroup s H K) :
    ((invMulMulMemEquivMackeySubgroup s H K).symm m : K) = mackeyToK s H K m :=
  Subtype.ext (by simp [invMulMulMemEquivMackeySubgroup])

/-- On the double coset `KsH`, the `k ∈ K` with `s⁻¹ k y ∈ H` are in bijection with the Mackey
subgroup `K ⊓ sHs⁻¹`, by `k ↦ k k₀` for `y = k₀ s h₀`. -/
theorem nonempty_equiv_mackeySubgroup_of_mk_eq {y : G}
    (h : DoubleCoset.mk K H s = DoubleCoset.mk K H y) :
    Nonempty ({k : K // s⁻¹ * k * y ∈ H} ≃ mackeySubgroup s H K) := by
  obtain ⟨k₀, hk₀, h₀, hh₀, rfl⟩ := DoubleCoset.eq.1 h
  exact ⟨(DoubleCoset.invMulMulMemEquivOfEq s ⟨k₀, hk₀⟩ ⟨h₀, hh₀⟩ rfl).trans
    (invMulMulMemEquivMackeySubgroup s H K)⟩

/-- The Mackey subgroups of two representatives `s`, `t` of one double coset `KsH = KtH` are
isomorphic (by `TauCeti.mackeySubgroupCongr`). -/
theorem nonempty_mulEquiv_mackeySubgroup_of_mk_eq {t : G}
    (h : DoubleCoset.mk K H s = DoubleCoset.mk K H t) :
    Nonempty (mackeySubgroup s H K ≃* mackeySubgroup t H K) := by
  obtain ⟨k₀, hk₀, h₀, hh₀, rfl⟩ := DoubleCoset.eq.1 h
  exact ⟨mackeySubgroupCongr hk₀ hh₀ s⟩

/-- On the double coset `KsH`, the `k ∈ K` with `s⁻¹ k y ∈ H` have the same `Nat.card` as the
Mackey subgroup `K ⊓ sHs⁻¹`; both are `0` when they are infinite. -/
theorem natCard_inv_mul_mul_mem {y : G} (h : DoubleCoset.mk K H s = DoubleCoset.mk K H y) :
    Nat.card {k : K // s⁻¹ * k * y ∈ H} = Nat.card (mackeySubgroup s H K) :=
  Nat.card_congr (nonempty_equiv_mackeySubgroup_of_mk_eq h).some

/-- The number of `k ∈ K` with `s⁻¹ k y ∈ H` is `Nat.card (mackeySubgroup s H K)` when `s` and `y`
lie in the same double coset `KsH = KyH`, and `0` otherwise. -/
theorem natCard_inv_mul_mul_mem_eq_ite [DecidableEq (DoubleCoset.Quotient (K : Set G) H)] (y : G) :
    Nat.card {k : K // s⁻¹ * k * y ∈ H} =
      if DoubleCoset.mk K H s = DoubleCoset.mk K H y then
        Nat.card (mackeySubgroup s H K)
      else 0 := by
  split_ifs with h
  · exact natCard_inv_mul_mul_mem h
  · have := DoubleCoset.isEmpty_inv_mul_mul_mem_of_mk_ne (Ne.symm h)
    exact Nat.card_of_isEmpty

/-- If the Mackey subgroup `K ⊓ sHs⁻¹` is finite, there are finitely many `k ∈ K` with
`s⁻¹ k y ∈ H`, for every `y`. -/
theorem finite_inv_mul_mul_mem [Finite (mackeySubgroup s H K)] (y : G) :
    Finite {k : K // s⁻¹ * k * y ∈ H} := by
  by_cases h : DoubleCoset.mk K H s = DoubleCoset.mk K H y
  · exact Finite.of_equiv _ (nonempty_equiv_mackeySubgroup_of_mk_eq h).some.symm
  · have := DoubleCoset.isEmpty_inv_mul_mul_mem_of_mk_ne (Ne.symm h)
    infer_instance

end Representative

section Orbit

/-- **The Mackey subgroup is a stabilizer**: it is the stabilizer of the coset `sH` for the
translation action of `K` on `G ⧸ H`, read as a subgroup of `K`. -/
@[simp]
theorem stabilizer_eq_mackeySubgroup_subgroupOf (s : G) (H K : Subgroup G) :
    stabilizer (↥K) ((s : G ⧸ H)) = (mackeySubgroup s H K).subgroupOf K := by
  ext g
  -- `K` acts on `G ⧸ H` through `Subgroup.subtype K`, so stabilizing in `K` is stabilizing in
  -- `G` while lying in `K`, and `stabilizer_quotientGroup_mk` identifies the latter with `sHs⁻¹`.
  rw [Subgroup.mem_subgroupOf, mem_mackeySubgroup_iff, mem_stabilizer_iff,
    Subgroup.smul_def, ← mem_stabilizer_iff,
    stabilizer_quotientGroup_mk, mem_conj_smul]
  exact ⟨fun hg => ⟨g.property, hg⟩, fun hg => hg.2⟩

/-- Conjugation by `g` identifies the stabiliser `J ∩ g⁻¹ Γ g` of the coset `g⁻¹ Γ` with
`Γ ∩ g J g⁻¹`, the stabiliser of the coset `g J` in `Γ`. -/
def mackeySubgroupInvEquiv (Γ J : Subgroup G) (g : G) :
    mackeySubgroup g⁻¹ Γ J ≃* mackeySubgroup g J Γ where
  toEquiv := (MulAut.conj g).toEquiv.subtypeEquiv fun x ↦ by
    simp [mul_assoc, and_comm]
  map_mul' x y := Subtype.ext (map_mul (MulAut.conj g) (x : G) (y : G))

/-- The inverse-representative equivalence acts by conjugation by `g` on ambient elements. -/
@[simp]
theorem coe_mackeySubgroupInvEquiv_apply (Γ J : Subgroup G) (g : G)
    (x : mackeySubgroup g⁻¹ Γ J) : (mackeySubgroupInvEquiv Γ J g x : G) = g * (x : G) * g⁻¹ :=
  (rfl)

/-- The level-side stabiliser, read inside `J`, has the same `Nat.card` as its conjugate in `Γ`. -/
theorem natCard_mackeySubgroup_inv_subgroupOf (Γ J : Subgroup G) (g : G) :
    Nat.card ((mackeySubgroup g⁻¹ Γ J).subgroupOf J) = Nat.card (mackeySubgroup g J Γ) :=
  Nat.card_congr ((Subgroup.subgroupOfEquivOfLe mackeySubgroup_le_right).trans
    (mackeySubgroupInvEquiv Γ J g)).toEquiv

/-- If `H` has finite index in `G` then the Mackey subgroup has finite index in `K`, so the Mackey
summand attached to `s` is induced along a finite-index inclusion. -/
instance instIsFiniteRelIndexMackeySubgroup (s : G) (H K : Subgroup G) [H.FiniteIndex] :
    (mackeySubgroup s H K).IsFiniteRelIndex K where
  relIndex_ne_zero := by
    rw [mackeySubgroup_def, ← Subgroup.card_orbit_quotientGroup_mk_eq_relIndex_inf]
    have : Finite (orbit K ((s : G ⧸ H))) := Set.Finite.to_subtype (Set.toFinite _)
    exact Nat.card_ne_zero.2 ⟨⟨⟨_, mem_orbit_self _⟩⟩, this⟩

/-- The index of the Mackey subgroup in `K` depends only on the double coset `KsH`, not on the
representative `s` chosen inside it: the two subgroups are conjugate by an element of `K`
(`TauCeti.mackeySubgroup_conj`), and conjugation fixes `K`, so it preserves the relative index. -/
theorem relIndex_mackeySubgroup_conj {s k h : G} {H K : Subgroup G} (hk : k ∈ K) (hh : h ∈ H) :
    (mackeySubgroup (k * s * h) H K).relIndex K = (mackeySubgroup s H K).relIndex K :=
  calc (mackeySubgroup (k * s * h) H K).relIndex K
      = (MulAut.conj k • mackeySubgroup s H K).relIndex (MulAut.conj k • K) := by
        rw [mackeySubgroup_conj hk hh, Subgroup.conj_smul_eq_self_of_mem hk]
    _ = (mackeySubgroup s H K).relIndex K := Subgroup.relIndex_pointwise_smul _ _ _

section Translate

variable {α : Type*} [MulAction G α]

/-- **The Mackey subgroup is a stabilizer, for an arbitrary action.** For a point `p` of any
`G`-set and `s : G`, the stabilizer of the translate `s • p` in a subgroup `Γ` is the Mackey
subgroup of `Γ` and `stabilizer G p` at `s`, read inside `Γ`.

`stabilizer_eq_mackeySubgroup_subgroupOf` above is the same statement for the translation action
of `Γ` on `G ⧸ H`. Neither implies the other: that one is stated for Mathlib's
`mulLeftCosetsCompSubtypeVal` action on cosets, this one for the restriction of scalars
`Subgroup.instMulAction`, and `MulAction ↥Γ (G ⧸ H)` has both. The general form is the one a sum
over the points of an arbitrary `G`-set needs. -/
theorem stabilizer_smul_eq_mackeySubgroup_subgroupOf (s : G) (Γ : Subgroup G) (p : α) :
    stabilizer (↥Γ) (s • p) = (mackeySubgroup s (stabilizer G p) Γ).subgroupOf Γ := by
  ext g
  rw [Subgroup.mem_subgroupOf, mem_mackeySubgroup_iff, mem_stabilizer_iff, Subgroup.smul_def,
    mem_stabilizer_iff, mul_smul, mul_smul]
  exact ⟨fun hg => ⟨g.property, inv_smul_eq_iff.mpr hg⟩, fun hg => inv_smul_eq_iff.mp hg.2⟩

end Translate

end Orbit

section PrimeCard

/-- **A subgroup of prime order either meets `K` trivially after conjugation, or is carried inside
`K` altogether.** The Mackey subgroup `K ⊓ sHs⁻¹` sits inside the conjugate `sHs⁻¹`, a group of
prime order `Nat.card H`, so read inside `sHs⁻¹` it is `⊥` or `⊤`. -/
theorem mackeySubgroup_eq_bot_or_conj_smul_le_of_prime_card (hp : (Nat.card H).Prime) (s : G)
    (K : Subgroup G) :
    mackeySubgroup s H K = ⊥ ∨ (MulAut.conj s • H : Subgroup G) ≤ K := by
  have _ : Fact (Nat.card (MulAut.conj s • H : Subgroup G)).Prime :=
    ⟨by rw [card_conj_smul_eq]; exact hp⟩
  rcases Subgroup.eq_bot_or_eq_top_of_prime_card
      ((mackeySubgroup s H K).subgroupOf (MulAut.conj s • H)) with h | h
  · exact Or.inl ((Subgroup.subgroupOf_eq_bot.mp h).eq_bot_of_le mackeySubgroup_le_conj)
  · exact Or.inr ((Subgroup.subgroupOf_eq_top.mp h).trans mackeySubgroup_le_right)

/-- **A subgroup of prime order meets each of its conjugates in `⊥` or in itself.** This is
`TauCeti.mackeySubgroup_eq_bot_or_conj_smul_le_of_prime_card` at `K = H`: the containment
`sHs⁻¹ ≤ H` it produces is an equality because conjugate subgroups have the same finite order. -/
theorem mackeySubgroup_self_eq_bot_or_conj_smul_eq_self_of_prime_card (hp : (Nat.card H).Prime)
    (s : G) : mackeySubgroup s H H = ⊥ ∨ (MulAut.conj s • H : Subgroup G) = H := by
  have _ : Finite H := Nat.finite_of_card_ne_zero hp.ne_zero
  refine (mackeySubgroup_eq_bot_or_conj_smul_le_of_prime_card hp s H).imp id fun hle => ?_
  exact Subgroup.eq_of_le_of_card_ge hle (card_conj_smul_eq s H).ge

/-- **A non-normal subgroup of prime order has a conjugate meeting it trivially.** If every
conjugate of `H` were `H` itself, `H` would be normal; so some conjugate is different, and by
`TauCeti.mackeySubgroup_self_eq_bot_or_conj_smul_eq_self_of_prime_card` it then meets `H`
trivially. The conjugating element lies outside `H`, since conjugating by an element of `H`
preserves `H`. -/
theorem exists_notMem_mackeySubgroup_eq_bot_of_prime_card_of_not_normal
    (hp : (Nat.card H).Prime) (hH : ¬ H.Normal) : ∃ s ∉ H, mackeySubgroup s H H = ⊥ := by
  by_contra hcon
  push Not at hcon
  refine hH (Subgroup.Normal.of_conjugate_fixed fun g => ?_)
  by_cases hg : g ∈ H
  · exact Subgroup.conj_smul_eq_self_of_mem hg
  · -- At an element outside `H` the Mackey subgroup is not `⊥`, so the conjugate is `H` itself.
    exact (mackeySubgroup_self_eq_bot_or_conj_smul_eq_self_of_prime_card hp g).resolve_left
      (hcon g hg)

end PrimeCard

section Comap

/-- Pulling back two subgroups along a group homomorphism `f : G' →* G` commutes with forming
the Mackey subgroup. -/
theorem mackeySubgroup_comap {G' : Type*} [Group G'] (f : G' →* G) (h : G') (H K : Subgroup G) :
    mackeySubgroup h (H.comap f) (K.comap f) = (mackeySubgroup (f h) H K).comap f := by
  ext x
  simp [mem_mackeySubgroup_iff, map_mul, map_inv]

/-- If `f : G' →* G` is injective and `mackeySubgroup (f h) H K` is finite, then
`mackeySubgroup h (H.comap f) (K.comap f)` is finite. -/
theorem finite_mackeySubgroup_comap {G' : Type*} [Group G'] {f : G' →* G}
    (hf : Function.Injective f) {h : G'} {H K : Subgroup G}
    [Finite (mackeySubgroup (f h) H K)] :
    Finite (mackeySubgroup h (H.comap f) (K.comap f)) := by
  rw [mackeySubgroup_comap]
  exact Finite.of_injective
    (fun x : (mackeySubgroup (f h) H K).comap f ↦
      (⟨f x.val, x.property⟩ : mackeySubgroup (f h) H K))
    fun x y hxy ↦ Subtype.ext (hf (congrArg Subtype.val hxy))

/-- The image of the Mackey subgroup `K ⊓ sHs⁻¹` under a group homomorphism `φ` whose kernel lies in
`K` is the Mackey subgroup of the images. -/
theorem map_mackeySubgroup {G' : Type*} [Group G'] {φ : G →* G'} {H K : Subgroup G}
    (hφ : φ.ker ≤ K) (s : G) :
    (mackeySubgroup s H K).map φ = mackeySubgroup (φ s) (H.map φ) (K.map φ) := by
  rw [mackeySubgroup_def, mackeySubgroup_def, inf_comm, inf_comm (K.map φ),
    ← Subgroup.map_conj_smul, ← Subgroup.map_inf_comap, Subgroup.comap_map_eq_self hφ]

/-- The Mackey subgroup `(∏ Γ i) ∩ g (∏ K i) g⁻¹` of a tuple `g` is the product of the Mackey
subgroups `Γ i ∩ g_i K i g_i⁻¹` of its coordinates. -/
@[simp]
theorem mackeySubgroup_pi {ι : Type*} {G' : ι → Type*} [∀ i, Group (G' i)]
    (Γ K : ∀ i, Subgroup (G' i)) (g : ∀ i, G' i) :
    mackeySubgroup g (Subgroup.pi Set.univ K) (Subgroup.pi Set.univ Γ) =
      Subgroup.pi Set.univ fun i ↦ mackeySubgroup (g i) (K i) (Γ i) := by
  ext x
  simp only [mem_mackeySubgroup_iff, Subgroup.mem_pi, Set.mem_univ, true_implies, Pi.mul_apply,
    Pi.inv_apply, forall_and]

end Comap

end TauCeti

namespace MonoidHom

section MackeyComap

/-! ### The preimage of a conjugate under a homomorphism -/

variable {G L : Type*} [Group G] [Group L]

/-- The preimage `f⁻¹(sHs⁻¹)` of a conjugate of `H` under a homomorphism `f : L →* G`. It is the
subgroup of `L` that carries the summand of `s` in the Mackey decomposition along `f`. -/
def mackeyComap (f : L →* G) (s : G) (H : Subgroup G) : Subgroup L :=
  (MulAut.conj s • H).comap f

variable {f : L →* G} {s : G} {H H' : Subgroup G}

variable (f s H) in
/-- The subgroup `f.mackeyComap s H` is the preimage of `sHs⁻¹` under `f`. -/
theorem mackeyComap_def : mackeyComap f s H = (MulAut.conj s • H).comap f :=
  (rfl)

/-- An element `l` lies in the preimage of `sHs⁻¹` under `f` exactly when `s⁻¹ f(l) s ∈ H`. -/
@[simp]
theorem mem_mackeyComap_iff {l : L} : l ∈ mackeyComap f s H ↔ s⁻¹ * f l * s ∈ H := by
  simp [mackeyComap_def, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv]

/-- For the inclusion of a subgroup `K`, the preimage of `sHs⁻¹` is the Mackey subgroup
`K ⊓ sHs⁻¹`, read inside `K`. -/
theorem mackeyComap_subtype (s : G) (H K : Subgroup G) :
    mackeyComap K.subtype s H = (TauCeti.mackeySubgroup s H K).subgroupOf K := by
  ext x
  simp [Subgroup.mem_subgroupOf]

variable (f s H) in
/-- The image of `f⁻¹(sHs⁻¹)` under `f` is the Mackey subgroup `f(L) ⊓ sHs⁻¹`. -/
theorem map_mackeyComap : (mackeyComap f s H).map f = TauCeti.mackeySubgroup s H f.range := by
  rw [mackeyComap_def, Subgroup.map_comap_eq, TauCeti.mackeySubgroup_def]

variable (f H) in
/-- At `s = 1` the preimage of `sHs⁻¹` is that of `H`. -/
@[simp]
theorem mackeyComap_one : mackeyComap f 1 H = H.comap f := by
  ext; simp

variable (f s) in
/-- The preimage of a conjugate of the whole group is the whole group. -/
@[simp]
theorem mackeyComap_top : mackeyComap f s ⊤ = ⊤ := by
  ext; simp

variable (s) in
/-- The preimage of a conjugate of the trivial group under an injective homomorphism is trivial. -/
theorem mackeyComap_bot (hf : Function.Injective f) : mackeyComap f s ⊥ = ⊥ := by
  ext
  simp [mul_assoc, inv_mul_eq_one, map_eq_one_iff _ hf]

variable (f s) in
/-- The preimage `f⁻¹(sHs⁻¹)` is monotone in `H`. -/
@[gcongr]
theorem mackeyComap_mono (h : H' ≤ H) : mackeyComap f s H' ≤ mackeyComap f s H :=
  fun _ hl ↦ mem_mackeyComap_iff.2 (h (mem_mackeyComap_iff.1 hl))

variable (f s H) in
/-- Conjugating `H` by `t` translates `s` by `t`: `f⁻¹(s(tHt⁻¹)s⁻¹) = f⁻¹((st)H(st)⁻¹)`. -/
@[simp]
theorem mackeyComap_conj_smul (t : G) :
    mackeyComap f s (MulAut.conj t • H) = mackeyComap f (s * t) H := by
  rw [mackeyComap_def, mackeyComap_def, TauCeti.conj_mul_smul]

variable (f s) in
/-- The preimage `f⁻¹(sHs⁻¹)` depends only on the coset `sH`. -/
theorem mackeyComap_mul_of_mem {h : G} (hh : h ∈ H) :
    mackeyComap f (s * h) H = mackeyComap f s H := by
  rw [← mackeyComap_conj_smul, Subgroup.conj_smul_eq_self_of_mem hh]

variable (f s H) in
/-- Translating `s` on the left by `f l` conjugates the preimage `f⁻¹(sHs⁻¹)` by `l`. -/
theorem mackeyComap_apply_mul (l : L) :
    mackeyComap f (f l * s) H = (mackeyComap f s H).map (MulAut.conj l).toMonoidHom := by
  ext
  simp [Subgroup.map_equiv_eq_comap_symm, mul_assoc]

end MackeyComap

/-- For a coset `g Γ` in `G ⧸ Γ`, the preimage under an injective homomorphism `ψ : Δ →* Q` of the
`π`-image of the `K`-stabilizer of `g Γ` has cardinality dividing
`Nat.card (TauCeti.mackeySubgroup g⁻¹ K Γ)`. -/
theorem natCard_comap_map_stabilizer_dvd {G Q Δ : Type*} [Group G] [Group Q] [Group Δ]
    {Γ K : Subgroup G} (π : K →* Q) {ψ : Δ →* Q} (hψ : Function.Injective ψ) (g : G) :
    Nat.card (((stabilizer K (g : G ⧸ Γ)).map π).comap ψ) ∣
      Nat.card (TauCeti.mackeySubgroup g⁻¹ K Γ) := by
  have h_card := TauCeti.natCard_mackeySubgroup_inv_subgroupOf Γ K g⁻¹
  rw [inv_inv] at h_card
  calc
    Nat.card (((stabilizer K (g : G ⧸ Γ)).map π).comap ψ)
      ∣ Nat.card ((stabilizer K (g : G ⧸ Γ)).map π) :=
        ((stabilizer K (g : G ⧸ Γ)).map π).card_comap_dvd_of_injective _ hψ
    _ ∣ Nat.card (stabilizer K (g : G ⧸ Γ)) := (stabilizer K (g : G ⧸ Γ)).card_map_dvd π
    _ = Nat.card (TauCeti.mackeySubgroup g⁻¹ K Γ) := by
        rw [TauCeti.stabilizer_eq_mackeySubgroup_subgroupOf, h_card]

end MonoidHom

namespace Function.Injective

open TauCeti

/-- At a point `g` with trivial stabilizer `mackeySubgroup g K φ.range`, for an injective `φ`,
`φ h · g · k = g` with `k ∈ K` forces `h = 1` and `k = 1`. -/
theorem eq_one_of_mackeySubgroup_eq_bot_of_map_mul_mul_eq {H G : Type*} [Group H] [Group G]
    {φ : H →* G} (hφ : Function.Injective φ) {K : Subgroup G} {g : G}
    (hfree : mackeySubgroup g K φ.range = ⊥) {h : H} {k : K} (he : φ h * g * k = g) :
    h = 1 ∧ k = 1 := by
  have hconj : g⁻¹ * φ h * g = (k : G)⁻¹ := by
    rw [mul_assoc, eq_mul_inv_of_mul_eq he, inv_mul_cancel_left]
  have hm : φ h ∈ mackeySubgroup g K φ.range :=
    mem_mackeySubgroup_iff.mpr ⟨⟨h, rfl⟩, hconj ▸ K.inv_mem k.property⟩
  rw [hfree, Subgroup.mem_bot] at hm
  refine ⟨(map_eq_one_iff φ hφ).mp hm, Subtype.ext ?_⟩
  simpa [hm] using hconj.symm

end Function.Injective
