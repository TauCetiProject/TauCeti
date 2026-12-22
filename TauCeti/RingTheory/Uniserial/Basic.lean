/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Radical
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable
public import TauCeti.RingTheory.SimpleModule.Socle

/-!
# Uniserial modules

A module is uniserial when its submodules are totally ordered. We express this by
`Std.Total (α := Submodule R M) (· ≤ ·)`. This convention includes the zero module.

## Main results

* Submodules and quotients of uniserial modules inherit totality of the submodule order
  by typeclass inference.
* `Submodule.le_jacobson_of_ne_top_of_total` places every proper submodule of a uniserial module
  inside its Jacobson radical.
* `TauCeti.isSimpleModule_quotient_jacobson_of_total` and
  `TauCeti.isSimpleModule_socle_of_total` give the simple top and socle of a nonzero
  finite-length uniserial module.

## References

* W. Crawley-Boevey, *Representations of Algebras* (2025), Section 1.11, Lemma (3)(i).
-/

public section

namespace LinearMap

variable {R S M N : Type*} [Semiring R] [Semiring S] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module S N] {σ : R →+* S}

/-- The source of an injective semilinear map into a uniserial module is uniserial when the
scalar homomorphism `σ` is surjective. -/
theorem submodule_le_total_of_injective [RingHomSurjective σ]
    [Std.Total (α := Submodule S N) (· ≤ ·)]
    (f : M →ₛₗ[σ] N) (hf : Function.Injective f) :
    Std.Total (α := Submodule R M) (· ≤ ·) :=
  (OrderEmbedding.ofMapLEIff (Submodule.map f)
    (Submodule.map_le_map_iff_of_injective hf)).total

/-- The target of a surjective semilinear map from a uniserial module is uniserial. -/
theorem submodule_le_total_of_surjective [Std.Total (α := Submodule R M) (· ≤ ·)]
    (f : M →ₛₗ[σ] N) (hf : Function.Surjective f) :
    Std.Total (α := Submodule S N) (· ≤ ·) :=
  (OrderEmbedding.ofMapLEIff (Submodule.comap f)
    (fun U V ↦ hf.preimage_subset_preimage_iff (s := (U : Set N)) (t := (V : Set N)))).total

end LinearMap

/-- Corresponding submodules under a lattice isomorphism are simultaneously uniserial. -/
@[simp]
theorem OrderIso.submodule_le_total_iff {R S M N : Type*} [Semiring R] [Semiring S]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module S N]
    (e : Submodule R M ≃o Submodule S N) (U : Submodule R M) :
    Std.Total (α := Submodule S (e U)) (· ≤ ·) ↔ Std.Total (α := Submodule R U) (· ≤ ·) := by
  let f := U.mapIic.trans ((e.Iic U).trans (e U).mapIic.symm)
  exact ⟨fun _ ↦ f.toRelEmbedding.total, fun _ ↦ f.symm.toRelEmbedding.total⟩

namespace Submodule

/-- The zero module has only one submodule, so its submodule order is total. -/
instance instTotalSubmoduleBot {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] :
    Std.Total (α := Submodule R (⊥ : Submodule R M)) (· ≤ ·) :=
  ⟨fun U V ↦ Or.inl (le_of_eq (Subsingleton.elim U V))⟩

/-- Every submodule of a uniserial module is uniserial. -/
instance instTotalSubmodule {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [Std.Total (α := Submodule R M) (· ≤ ·)]
    (U : Submodule R M) : Std.Total (α := Submodule R U) (· ≤ ·) :=
  U.subtype.submodule_le_total_of_injective U.subtype_injective

/-- A submodule of `P` is uniserial precisely when its image in the ambient module is uniserial. -/
@[simp]
theorem submodule_le_total_map_subtype_iff {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {P : Submodule R M} (W : Submodule R P) :
    Std.Total (α := Submodule R (W.map P.subtype)) (· ≤ ·) ↔
      Std.Total (α := Submodule R W) (· ≤ ·) := by
  let e := orderIsoMapComap (W.equivMapOfInjective P.subtype P.subtype_injective)
  exact ⟨fun _ ↦ e.toRelEmbedding.total, fun _ ↦ e.symm.toRelEmbedding.total⟩

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [Std.Total (α := Submodule R M) (· ≤ ·)]

/-- Every quotient of a uniserial module is uniserial. -/
instance instTotalQuotient (U : Submodule R M) : Std.Total (α := Submodule R (M ⧸ U)) (· ≤ ·) :=
  U.mkQ.submodule_le_total_of_surjective U.mkQ_surjective

/-- Every proper submodule of a uniserial module lies in its Jacobson radical. -/
theorem le_jacobson_of_ne_top_of_total (U : Submodule R M) (hU : U ≠ ⊤) :
    U ≤ Module.jacobson R M := by
  refine le_sInf fun C (hC : IsCoatom C) ↦ ?_
  obtain h | h := total_of (· ≤ ·) U C
  · exact h
  · exact ((hC.le_iff_eq hU).1 h).le

end Submodule

namespace TauCeti

/-- A nonzero uniserial module is indecomposable. -/
theorem isIndecomposableModule_of_total (R M : Type*) [Semiring R] [AddCommMonoid M]
    [Module R M] [Nontrivial M] [Std.Total (α := Submodule R M) (· ≤ ·)] :
    IsIndecomposableModule R M := by
  refine isIndecomposableModule_of_forall_isCompl fun U V h ↦ ?_
  exact (total_of (· ≤ ·) U V).imp h.disjoint.eq_bot_of_le h.disjoint.eq_bot_of_ge

variable (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]
  [Std.Total (α := Submodule R M) (· ≤ ·)]

/-- A nonzero uniserial module with a coatomic submodule lattice has simple top. In particular,
this holds for finitely generated uniserial modules. -/
theorem isSimpleModule_quotient_jacobson_of_total [IsCoatomic (Submodule R M)] [Nontrivial M] :
    IsSimpleModule R (M ⧸ Module.jacobson R M) := by
  rw [isSimpleModule_iff_isCoatom]
  refine ⟨(Module.jacobson_lt_top R M).ne, fun U hU ↦ ?_⟩
  by_contra hne
  exact hU.not_ge (U.le_jacobson_of_ne_top_of_total hne)

/-- A nonzero uniserial module with an atomic submodule lattice has simple socle. In particular,
this holds for Artinian uniserial modules. -/
theorem isSimpleModule_socle_of_total [IsAtomic (Submodule R M)] [Nontrivial M] :
    IsSimpleModule R (socle R M) := by
  obtain ⟨A, hA⟩ := IsAtomic.exists_atom (α := Submodule R M)
  have hS : socle R M = A := le_antisymm (socle_le fun B hB ↦ by
    obtain h | h := total_of (· ≤ ·) B A
    · exact h
    · exact le_of_eq (((isSimpleModule_iff_isAtom.1 hB).le_iff_eq hA.ne_bot).1 h).symm)
    (le_socle (isSimpleModule_iff_isAtom.2 hA))
  rw [hS, isSimpleModule_iff_isAtom]
  exact hA

end TauCeti
