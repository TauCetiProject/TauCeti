/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Data.SetLike.Fintype
import TauCeti.Algebra.Module.Submodule.Quotient.Basic
import TauCeti.Order.Hom.Set

/-!
# The ordered set of finitely generated submodules

Mathlib makes the finitely generated submodules `{P : Submodule R M // P.FG}` of a module `M` a
join-semilattice under inclusion. This file adds its least element `⊥`, shows that it has no maximal
element unless `M` itself is finitely generated, and shows that its covering relation is that of all
submodules. It also describes the intervals. If `R` is Noetherian, then a submodule of a finitely
generated submodule is finitely generated, so the interval `[P, Q]` consists of all submodules
between `P` and `Q`, and is isomorphic to the lattice of submodules of `Q ⧸ P`. If `R` is finite,
then the intervals are finite.

## Main definitions

* `Submodule.instOrderBotSubtypeFG`: the zero submodule is the least finitely generated submodule.
* `Submodule.instLocallyFiniteOrderSubtypeFG`: over a finite semiring, the intervals of finitely
  generated submodules are finite.
* `Submodule.iccSubtypeFGOrderIso`: over a Noetherian ring, the interval `[P, Q]` of finitely
  generated submodules is isomorphic to the lattice of submodules of `Q ⧸ P`.

## Main results

* `Submodule.noMaxOrder_subtype_fg_iff`: every finitely generated submodule of `M` is contained in a
  strictly larger one exactly when `M` is not finitely generated.
* `Submodule.coe_covBy_coe_subtype_fg`: a finitely generated submodule covers another among the
  finitely generated submodules exactly when it does so among all submodules.

## References

* `Submodule.instLocallyFiniteOrderSubtypeFG` generalizes
  `EnumerativeCombinatorics.FinDimSubspace.finite_Icc` in
  `EnumerativeCombinatorics/Definitions.lean` of `AxiomMath/EnumerativeCombinatorics` (Colin
  Defant, Apache-2.0), commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, which concerns the
  finite-dimensional subspaces of `ℕ →₀ F` for a finite field `F`.
* `Submodule.iccSubtypeFGOrderIso` generalizes the first part, up to the choice of a basis of the
  quotient, of `EnumerativeCombinatorics.FinDimSubspace.iccOrderIso` in
  `EnumerativeCombinatorics/FiniteFieldMatrix/SubspaceChains.lean` of the same repository.
-/

public section

namespace Submodule

section Semiring

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- The zero submodule is the least finitely generated submodule. -/
instance instOrderBotSubtypeFG : OrderBot {P : Submodule R M // P.FG} :=
  Subtype.orderBot fg_bot

@[simp, norm_cast]
theorem coe_bot_subtype_fg : ((⊥ : {P : Submodule R M // P.FG}) : Submodule R M) = ⊥ :=
  Subtype.coe_bot fg_bot

/-- A finitely generated submodule is a finitely generated module. -/
instance instFiniteSubtypeFG (P : {P : Submodule R M // P.FG}) : Module.Finite R P.val :=
  .of_fg P.property

/-- If a finitely generated submodule `P` is strictly contained in a submodule `N`, then `N`
contains a finitely generated submodule strictly larger than `P`. -/
theorem exists_subtype_fg_lt_and_le {P : {P : Submodule R M // P.FG}} {N : Submodule R M}
    (h : P.val < N) : ∃ Q : {P : Submodule R M // P.FG}, P < Q ∧ Q.val ≤ N := by
  obtain ⟨x, hxN, hxP⟩ := exists_mem_notMem_of_lt h
  exact ⟨⟨_, P.property.sup (fg_span_singleton x)⟩,
    Subtype.coe_lt_coe.1 (lt_sup_iff_notMem.2 hxP),
    sup_le h.le ((span_singleton_le_iff_mem x N).2 hxN)⟩

/-- Every finitely generated submodule of `M` is contained in a strictly larger one exactly when `M`
is not finitely generated. -/
theorem noMaxOrder_subtype_fg_iff :
    NoMaxOrder {P : Submodule R M // P.FG} ↔ ¬Module.Finite R M := by
  refine ⟨fun _ hM ↦ ?_, fun hM ↦ ⟨fun P ↦ ?_⟩⟩
  · obtain ⟨P, hP⟩ := exists_gt (⟨⊤, hM.fg_top⟩ : {P : Submodule R M // P.FG})
    exact not_top_lt (Subtype.coe_lt_coe.2 hP)
  · have hP : P.val ≠ ⊤ := fun h ↦ hM ⟨h ▸ P.property⟩
    obtain ⟨Q, hPQ, -⟩ := exists_subtype_fg_lt_and_le hP.lt_top
    exact ⟨Q, hPQ⟩

/-- A finitely generated submodule `Q` covers `P` among the finitely generated submodules exactly
when it does so among all submodules. -/
@[simp, norm_cast]
theorem coe_covBy_coe_subtype_fg {P Q : {P : Submodule R M // P.FG}} :
    (P : Submodule R M) ⋖ Q ↔ P ⋖ Q := by
  refine ⟨CovBy.of_image (OrderEmbedding.subtype FG), fun h ↦
    ⟨Subtype.coe_lt_coe.2 h.lt, fun N hPN hNQ ↦ ?_⟩⟩
  obtain ⟨N', hPN', hN'⟩ := exists_subtype_fg_lt_and_le hPN
  exact h.2 hPN' (Subtype.coe_lt_coe.1 (hN'.trans_lt hNQ))

/-- Over a finite semiring, every interval of finitely generated submodules is finite. -/
noncomputable instance instLocallyFiniteOrderSubtypeFG [Finite R] :
    LocallyFiniteOrder {P : Submodule R M // P.FG} :=
  .ofFiniteIcc fun _ Q ↦ by
    have : Finite Q.val := Module.finite_of_finite R
    have : Finite (Set.Iic Q.val) := .of_equiv _ (mapIic _).toEquiv
    exact ((Set.toFinite (Set.Iic Q.val)).preimage Subtype.val_injective.injOn).subset
      fun _ h ↦ h.2

end Semiring

section Ring

variable {R M : Type*} [Ring R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]

/-- For finitely generated submodules `P ≤ Q` over a Noetherian ring, the interval `[P, Q]` of
finitely generated submodules is isomorphic to the lattice of submodules of `Q ⧸ P`. A submodule `N`
with `P ≤ N ≤ Q` corresponds to its image in `Q ⧸ P`. -/
noncomputable def iccSubtypeFGOrderIso {P Q : {P : Submodule R M // P.FG}} (h : P ≤ Q) :
    Set.Icc P Q ≃o Submodule R (Q.val ⧸ P.val.submoduleOf Q.val) :=
  (OrderIso.iccSubtype P Q fun _ _ ↦ Q.property.of_le).trans <|
    iccOrderIsoQuotientOfMapEq _ <| (map_subtype_submoduleOf _ _).trans (inf_eq_left.2 h)

/-- The class of `x ∈ Q` belongs to the submodule of `Q ⧸ P` corresponding to `N ∈ [P, Q]` exactly
when `x` belongs to `N`. -/
@[simp]
theorem mk_mem_iccSubtypeFGOrderIso_iff {P Q : {P : Submodule R M // P.FG}} (h : P ≤ Q)
    (N : Set.Icc P Q) (x : Q.val) :
    Quotient.mk x ∈ iccSubtypeFGOrderIso h N ↔ (x : M) ∈ N.val.val := by
  simp [iccSubtypeFGOrderIso]

/-- An element `x ∈ Q` belongs to the submodule in `[P, Q]` corresponding to a submodule `S` of
`Q ⧸ P` exactly when its class belongs to `S`. -/
@[simp]
theorem mem_iccSubtypeFGOrderIso_symm_apply_iff {P Q : {P : Submodule R M // P.FG}} (h : P ≤ Q)
    (S : Submodule R (Q.val ⧸ P.val.submoduleOf Q.val)) (x : Q.val) :
    (x : M) ∈ ((iccSubtypeFGOrderIso h).symm S).val.val ↔ Quotient.mk x ∈ S := by
  simp [← mk_mem_iccSubtypeFGOrderIso_iff h]

end Ring

end Submodule
