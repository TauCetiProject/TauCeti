/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Sylow
public import TauCeti.Topology.Algebra.Group.Profinite.Index.Basic
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic

/-!
# Sylow subgroups of profinite groups

A Sylow pro-`p` subgroup is a closed pro-`p` subgroup whose image in every quotient by an open
normal subgroup has index not divisible by `p`; for a profinite group these quotients are exactly
the finite continuous ones. The predicate is stated for every natural number `p`; when `p` is prime,
not being divisible by `p` is the same as being prime to `p`. This file introduces that predicate
and identifies its finite-level content in two ways: for a profinite group and a prime `p` the index
condition is equivalent to prime-to-`p` supernatural index, and for a discrete group and a prime `p`
the predicate picks out exactly the subgroups of finite index underlying Mathlib's `Sylow`
subgroups.

The finite comparison supplies the nonempty finite-level systems from which profinite Sylow
subgroups are constructed. Existence and conjugacy in an arbitrary profinite group still require
a separate compatible inverse-limit argument.

## Main definitions and results

* `IsProPSylow`: the predicate for a Sylow pro-`p` subgroup.
* `IsProPSylow.toSylow`: the image in a quotient by an open normal subgroup, as a Mathlib
  `Sylow` subgroup of that quotient.
* `IsProPSylow.map_continuousMulEquiv`, `IsProPSylow.map_conj`: the predicate is preserved by
  isomorphisms of topological groups, in particular by conjugation.
* `ContinuousMulEquiv.map_sInf_isProPSylow`: continuous isomorphisms preserve the intersection
  of all Sylow pro-`p` subgroups.
* `isProPSylow_of_not_dvd_index`: a closed pro-`p` subgroup of index not divisible by `p` is Sylow.
* `IsProP.isProPSylow_top`: for `p` prime, a pro-`p` group is its own Sylow pro-`p` subgroup.
* `IsProPSylow.not_dvd_index_of_le`: an open subgroup containing a Sylow pro-`p` subgroup of a
  compact group has index not divisible by `p`.
* `isProPSylow_iff_isClosed_and_isProP_and_not_dvd_profiniteIndex`: its supernatural-index
  formulation, for `p` prime.
* `isProPSylow_iff_isPGroup_and_not_dvd_index`: its specialization to a discrete group.
* `Sylow.isProPSylow`: a Sylow subgroup of finite index in a discrete group satisfies the
  profinite predicate.
* `isProPSylow_iff_exists_sylow_eq`: agreement with Mathlib's bundled `Sylow` subgroups, among
  subgroups of finite index in a discrete group.

## References

* L. Ribes and P. Zalesskii, *Profinite Groups*, Section 2.3.
-/

public section

namespace TauCeti

universe u v

/-- A subgroup `P` of a topological group is a **Sylow pro-`p` subgroup** when it is closed,
is itself pro-`p`, and its image in every quotient by an open normal subgroup has index not
divisible by `p`.

The definition is meaningful for an arbitrary topological group; for a profinite group the
quotients above are exactly the finite continuous ones. Compactness and total disconnectedness
enter the existence and conjugacy theorems, rather than the predicate. -/
def IsProPSylow (p : ℕ) {G : Type u} [Group G] [TopologicalSpace G]
    (P : Subgroup G) : Prop :=
  IsClosed (P : Set G) ∧ IsProP p P ∧
    ∀ U : OpenNormalSubgroup G, ¬ p ∣ (P.map (QuotientGroup.mk' U.toSubgroup)).index

variable {p : ℕ} {G : Type u} [Group G] [TopologicalSpace G] {P : Subgroup G}

/-- A subgroup is Sylow pro-`p` exactly when it is closed, pro-`p`, and its image in every
quotient by an open normal subgroup has index not divisible by `p`. -/
theorem isProPSylow_iff : IsProPSylow p P ↔
    IsClosed (P : Set G) ∧ IsProP p P ∧
      ∀ U : OpenNormalSubgroup G, ¬ p ∣ (P.map (QuotientGroup.mk' U.toSubgroup)).index :=
  Iff.rfl

/-- A closed pro-`p` subgroup of index not divisible by `p` is a Sylow pro-`p` subgroup. -/
theorem isProPSylow_of_not_dvd_index (hclosed : IsClosed (P : Set G)) (hP : IsProP p P)
    (hindex : ¬ p ∣ P.index) : IsProPSylow p P :=
  isProPSylow_iff.mpr ⟨hclosed, hP, fun U hpU ↦
    hindex (hpU.trans (P.index_map_dvd (QuotientGroup.mk'_surjective U.toSubgroup)))⟩

namespace IsProPSylow

/-- A Sylow pro-`p` subgroup is closed. -/
theorem isClosed (hP : IsProPSylow p P) : IsClosed (P : Set G) :=
  (isProPSylow_iff.mp hP).1

/-- A Sylow pro-`p` subgroup is pro-`p` in its subspace topology. -/
theorem isProP (hP : IsProPSylow p P) : IsProP p P :=
  (isProPSylow_iff.mp hP).2.1

/-- The image of a Sylow pro-`p` subgroup in every quotient by an open normal subgroup has
index not divisible by `p`. -/
theorem not_dvd_index (hP : IsProPSylow p P) (U : OpenNormalSubgroup G) :
    ¬ p ∣ (P.map (QuotientGroup.mk' U.toSubgroup)).index :=
  (isProPSylow_iff.mp hP).2.2 U

/-- The image of a Sylow pro-`p` subgroup in the quotient by an open normal subgroup, packaged
as a Mathlib `Sylow` subgroup of that quotient: it is a `p`-group of index prime to `p`. -/
def toSylow [Fact p.Prime] (hP : IsProPSylow p P)
    (U : OpenNormalSubgroup G) : Sylow p (G ⧸ U.toSubgroup) :=
  (hP.isProP.isPGroup_map_mk' U).toSylow (hP.not_dvd_index U)

/-- The underlying subgroup of `IsProPSylow.toSylow` is the image of `P` in the quotient. -/
@[simp]
theorem toSylow_coe [Fact p.Prime] (hP : IsProPSylow p P)
    (U : OpenNormalSubgroup G) :
    (hP.toSylow U : Subgroup (G ⧸ U.toSubgroup)) =
      P.map (QuotientGroup.mk' U.toSubgroup) :=
  IsPGroup.toSylow_coe _ _

/-- The image of a Sylow pro-`p` subgroup under an isomorphism of topological groups is a Sylow
pro-`p` subgroup. -/
theorem map_continuousMulEquiv {H : Type v} [Group H] [TopologicalSpace H]
    (hP : IsProPSylow p P) (e : G ≃ₜ* H) : IsProPSylow p (P.map (e : G →* H)) := by
  refine isProPSylow_iff.mpr ⟨?_, ?_, fun U ↦ ?_⟩
  · rw [Subgroup.coe_map]
    exact e.toHomeomorph.isClosedMap _ hP.isClosed
  · exact hP.isProP.of_surjective ((e : G →* H).subgroupMap P)
      (continuous_induced_rng.mpr (e.continuous.comp continuous_subtypeVal))
      ((e : G →* H).subgroupMap_surjective P)
  · -- The image of `P.map e` in `H ⧸ U` has the same index as the image of `P` in
    -- `G ⧸ U.comap e`, since both indices are those of `P ⊔ U.comap e` transported along `e`.
    let V := OpenNormalSubgroup.comap U (e : G →* H) e.continuous
    have hV : (P.map (QuotientGroup.mk' V.toSubgroup)).index =
        ((P.map (e : G →* H)).map (QuotientGroup.mk' U.toSubgroup)).index := by
      have hU : V.toSubgroup.map (e : G →* H) = U.toSubgroup :=
        (congrArg _ (OpenNormalSubgroup.toSubgroup_comap U _ e.continuous)).trans
          (Subgroup.map_comap_eq_self_of_surjective e.surjective U.toSubgroup)
      calc (P.map (QuotientGroup.mk' V.toSubgroup)).index
          = (P ⊔ V.toSubgroup).index := P.index_map_mk'_eq_index_sup V.toSubgroup
        _ = ((P ⊔ V.toSubgroup).map (e : G →* H)).index :=
          (Subgroup.index_map_equiv _ e.toMulEquiv).symm
        _ = (P.map (e : G →* H) ⊔ U.toSubgroup).index := by rw [Subgroup.map_sup, hU]
        _ = _ := ((P.map (e : G →* H)).index_map_mk'_eq_index_sup U.toSubgroup).symm
    exact hV ▸ hP.not_dvd_index V

/-- A conjugate of a Sylow pro-`p` subgroup is a Sylow pro-`p` subgroup. -/
theorem map_conj [SeparatelyContinuousMul G] (hP : IsProPSylow p P) (g : G) :
    IsProPSylow p (P.map (MulAut.conj g).toMonoidHom) :=
  hP.map_continuousMulEquiv
    { MulAut.conj g with
      continuous_toFun := IsTopologicalGroup.continuous_conj g
      continuous_invFun := (IsTopologicalGroup.continuous_conj g⁻¹).congr fun x ↦ by
        rw [inv_inv]; exact (MulAut.conj_symm_apply g x).symm }

end IsProPSylow

/-- A continuous group isomorphism preserves the intersection of all Sylow pro-`p`
subgroups, including when the family is empty. -/
@[simp]
theorem _root_.ContinuousMulEquiv.map_sInf_isProPSylow {H : Type v} [Group H] [TopologicalSpace H]
    (e : G ≃ₜ* H) (p : ℕ) :
    (sInf {P : Subgroup G | IsProPSylow p P}).map (e : G ≃* H) =
      sInf {P : Subgroup H | IsProPSylow p P} := by
  ext x
  rw [← MulEquiv.toMonoidHom_eq_coe, Subgroup.mem_map_equiv, Subgroup.mem_sInf, Subgroup.mem_sInf]
  constructor
  · intro hx P hP
    have h := hx _ (IsProPSylow.map_continuousMulEquiv hP e.symm)
    exact (Subgroup.mem_map_iff_mem e.symm.injective).mp h
  · intro hx P hP
    exact Subgroup.mem_map_equiv.mp (hx _ (IsProPSylow.map_continuousMulEquiv hP e))

/-- For a prime `p`, a pro-`p` topological group is its own Sylow pro-`p` subgroup: the top
subgroup is closed, is pro-`p`, and its image in every quotient by an open normal subgroup is
everything, hence of index `1`. -/
theorem IsProP.isProPSylow_top [Fact p.Prime] (hG : IsProP p G) :
    IsProPSylow p (⊤ : Subgroup G) := by
  refine isProPSylow_iff.mpr ⟨?_, hG.top, fun U ↦ ?_⟩
  · rw [Subgroup.coe_top]
    exact isClosed_univ
  · rw [Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective U.toSubgroup),
      Subgroup.index_top, Nat.dvd_one]
    exact (Fact.out : p.Prime).ne_one

section ProfiniteIndex

variable [CompactSpace G]

/-- For a prime `q`, a subgroup of a profinite group is Sylow pro-`q` exactly when it is closed, is
pro-`q`, and its supernatural index is prime to `q`. -/
theorem isProPSylow_iff_isClosed_and_isProP_and_not_dvd_profiniteIndex [IsTopologicalGroup G]
    (q : Nat.Primes) :
    IsProPSylow q.val P ↔
      IsClosed (P : Set G) ∧ IsProP q.val P ∧
        ¬ (q : Supernatural) ∣ P.profiniteIndex := by
  rw [isProPSylow_iff, P.not_dvd_profiniteIndex_iff_forall_not_dvd_index q]

/-- An open subgroup containing a Sylow pro-`p` subgroup of a compact group has index not divisible
by `p`. For `p` prime this is the finite-index content of the prime-to-`p` condition in
`isProPSylow_iff_isClosed_and_isProP_and_not_dvd_profiniteIndex`: every open subgroup `V ≥ P` has
`[G : V]` prime to `p`. (The converse fails: for `p` prime, an open subgroup of a profinite group of
index prime to `p` contains some Sylow pro-`p` subgroup, but not necessarily the given `P`.) -/
theorem IsProPSylow.not_dvd_index_of_le [SeparatelyContinuousMul G] (hP : IsProPSylow p P)
    (V : OpenSubgroup G) (hPV : P ≤ V) : ¬ p ∣ V.toSubgroup.index := by
  -- the normal core of `V` is an open normal subgroup `N ≤ V`, and `[G : V]` is the index of the
  -- image of `V` in `G ⧸ N`, which divides the index of the image of `P`
  obtain ⟨N, hNV, -⟩ := V.exists_openNormalSubgroup_le
  intro hdvd
  refine hP.not_dvd_index N (hdvd.trans ?_)
  calc V.toSubgroup.index
      = (V.toSubgroup.map (QuotientGroup.mk' N.toSubgroup)).index := by
        rw [Subgroup.index_map_mk'_eq_index_sup, sup_of_le_left hNV]
    _ ∣ (P.map (QuotientGroup.mk' N.toSubgroup)).index :=
        Subgroup.index_dvd_of_le (Subgroup.map_mono hPV)

end ProfiniteIndex

section Discrete

variable [DiscreteTopology G]

/-- On a discrete group, a subgroup is Sylow pro-`p` exactly when it is a `p`-group of index not
divisible by `p`. -/
@[simp]
theorem isProPSylow_iff_isPGroup_and_not_dvd_index :
    IsProPSylow p P ↔ IsPGroup p P ∧ ¬ p ∣ P.index := by
  constructor
  · intro hP
    refine ⟨isProP_iff_isPGroup.mp hP.isProP, ?_⟩
    let U : OpenNormalSubgroup G := ⊥
    have hindex : (P.map (QuotientGroup.mk' U.toSubgroup)).index = P.index :=
      P.index_map_eq (QuotientGroup.mk'_surjective U.toSubgroup) <| by
        rw [QuotientGroup.ker_mk', OpenNormalSubgroup.toSubgroup_bot]
        exact bot_le
    simpa only [hindex] using hP.not_dvd_index U
  · rintro ⟨hP, hindex⟩
    exact isProPSylow_of_not_dvd_index (isClosed_discrete _) (isProP_iff_isPGroup.mpr hP) hindex

variable [Fact p.Prime]

/-- A Mathlib Sylow subgroup of finite index in a discrete group is a Sylow pro-`p`
subgroup. -/
theorem _root_.Sylow.isProPSylow (Q : Sylow p G) [Q.FiniteIndex] :
    IsProPSylow p (Q : Subgroup G) :=
  isProPSylow_iff_isPGroup_and_not_dvd_index.mpr ⟨Q.isPGroup, Q.not_dvd_index⟩

section FiniteIndex

variable [P.FiniteIndex]

/-- A subgroup of finite index in a discrete group satisfies the profinite predicate exactly
when it is the underlying subgroup of a Mathlib Sylow subgroup. -/
theorem isProPSylow_iff_exists_sylow_eq : IsProPSylow p P ↔
    ∃ Q : Sylow p G, (Q : Subgroup G) = P := by
  constructor
  · intro hP
    obtain ⟨hPp, hPindex⟩ := isProPSylow_iff_isPGroup_and_not_dvd_index.mp hP
    exact ⟨hPp.toSylow hPindex, IsPGroup.toSylow_coe hPp hPindex⟩
  · rintro ⟨Q, rfl⟩
    exact Q.isProPSylow

end FiniteIndex

variable [Finite G]

/-- Every finite discrete group has a Sylow pro-`p` subgroup. This is the finite-level
existence input for the inverse-limit construction of profinite Sylow subgroups. -/
theorem exists_isProPSylow_of_finite : ∃ P : Subgroup G, IsProPSylow p P := by
  let Q : Sylow p G := Sylow.nonempty.some
  exact ⟨(Q : Subgroup G), Q.isProPSylow⟩

end Discrete

end TauCeti
