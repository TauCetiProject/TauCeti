/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Subgroup

/-!
# Continuous homomorphisms between pro-p and pro-q groups

A continuous homomorphism from a pro-`p` group to a profinite pro-`q` group is trivial
when `p` and `q` are coprime. More generally, a continuous homomorphism from a profinite
pro-`p` group into a topological group with an open profinite pro-`q` subgroup has open kernel.
-/

public section

namespace TauCeti.IsProP

variable {p q : ℕ} {G H : Type*} [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- A continuous homomorphism from a pro-`p` group to a profinite pro-`q` group is
trivial when `p` and `q` are coprime. The closure of its range is both pro-`p` and pro-`q`. -/
theorem map_eq_one_of_coprime [CompactSpace H] [TotallyDisconnectedSpace H]
    (hG : IsProP p G) (hH : IsProP q H) (hpq : p.Coprime q) (χ : G →ₜ* H) (g : G) :
    χ g = 1 := by
  let R := χ.toMonoidHom.range
  have hp : IsProP p R :=
    hG.of_surjective χ.toMonoidHom.rangeRestrict (continuous_induced_rng.mpr χ.continuous)
      χ.toMonoidHom.rangeRestrict_surjective
  have hq : IsProP q R.topologicalClosure := hH.subgroup _
  have : CompactSpace R.topologicalClosure :=
    isCompact_iff_compactSpace.mp R.isClosed_topologicalClosure.isCompact
  have : Subsingleton R.topologicalClosure := hp.topologicalClosure.subsingleton_of_coprime hq hpq
  let x : R.topologicalClosure := ⟨χ g, R.le_topologicalClosure ⟨g, rfl⟩⟩
  have hx : x = 1 := Subsingleton.elim _ _
  exact congrArg Subtype.val hx

/-- A continuous homomorphism from a profinite pro-`p` group into a topological group with
an open profinite pro-`q` subgroup has open kernel when `p` and `q` are coprime. -/
theorem isOpen_ker_of_coprime [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (hG : IsProP p G) {P : Subgroup H} [CompactSpace P] [TotallyDisconnectedSpace P]
    (hP : IsProP q P) (hopen : IsOpen (P : Set H)) (hpq : p.Coprime q) (χ : G →ₜ* H) :
    IsOpen (χ.ker : Set G) := by
  let V := P.comap χ.toMonoidHom
  have hV : IsOpen (V : Set G) := hopen.preimage χ.continuous
  let ψ : V →ₜ* P :=
    ⟨(χ.toMonoidHom.comp V.subtype).codRestrict P fun g ↦ g.property,
      continuous_induced_rng.mpr ((map_continuous χ).comp continuous_subtypeVal)⟩
  have hle : V ≤ χ.ker := by
    intro g hg
    have hg' := (hG.subgroup V).map_eq_one_of_coprime hP hpq ψ ⟨g, hg⟩
    exact MonoidHom.mem_ker.mpr (congrArg Subtype.val hg')
  exact Subgroup.isOpen_mono hle hV

end TauCeti.IsProP
