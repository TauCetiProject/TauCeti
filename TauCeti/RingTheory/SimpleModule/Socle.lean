/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.Algebra.Module.Submodule.Essential

/-!
# The socle of a module

The **socle** of a module is the supremum of its simple submodules.  Mathlib already uses the
submodule `sSup {m | IsSimpleModule R m}` as the object measuring how far a module is from being
semisimple — `IsSemisimpleModule.of_sSup_simples_eq_top` and
`sSup_simples_eq_top_iff_isSemisimpleModule` are stated with it — but does not name it.  This file
names it and records the two properties that pin it down: it is itself semisimple, and its
submodules are exactly the semisimple submodules.  So it is the largest semisimple submodule, and it
is everything exactly when the module is semisimple.

## Main definitions

* `TauCeti.socle`: the supremum of the simple submodules of a module.

## Main results

* `TauCeti.le_socle` and `TauCeti.socle_le`: the defining supremum property.
* `LinearEquiv.map_socle`: a semilinear equivalence preserves the socle.
* `TauCeti.socle_le_ker_of_forall_not_injective`: test vanishing on simple submodules.
* `TauCeti.socle_ne_bot_iff_exists_isAtom`: the socle is nonzero exactly when the module has a
  simple submodule, that is, an atom of its submodule lattice.
* `TauCeti.isSemisimpleModule_socle`: the socle is a semisimple module.
* `TauCeti.le_socle_iff_isSemisimpleModule`: a submodule lies in the socle exactly when it is
  semisimple, so the socle is the largest semisimple submodule.
* `TauCeti.socle_eq_top_iff`: the socle is everything exactly for a semisimple module.
* `TauCeti.exists_smul_eq_of_socle_le_span` applies when the submodule lattice of `N` is
  atomic and the socle of `N` lies in the span of `z` over a division semiring. Then
  every nonzero element of `N` has `z` as a nonzero `R`-multiple.
-/

public section

namespace TauCeti

variable (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]

/-- The socle of a module: the supremum of its simple submodules.  It is the largest semisimple
submodule, by `TauCeti.isSemisimpleModule_socle` and `TauCeti.le_socle_iff_isSemisimpleModule`. -/
def socle : Submodule R M :=
  sSup {m : Submodule R M | IsSimpleModule R m}

variable {R M}

/-- Every simple submodule lies in the socle. -/
theorem le_socle {m : Submodule R M} (hm : IsSimpleModule R m) : m ≤ socle R M :=
  le_sSup hm

/-- A submodule containing every simple submodule contains the socle. -/
theorem socle_le {N : Submodule R M} (h : ∀ m : Submodule R M, IsSimpleModule R m → m ≤ N) :
    socle R M ≤ N :=
  sSup_le h

/-- A semilinear equivalence carries the socle onto the socle. -/
theorem _root_.LinearEquiv.map_socle {S N : Type*} [Ring S] [AddCommGroup N] [Module S N]
    {σ : R →+* S} {τ : S →+* R} [RingHomInvPair σ τ] [RingHomInvPair τ σ]
    (e : M ≃ₛₗ[σ] N) : (socle R M).map e.toLinearMap = socle S N := by
  rw [← Submodule.orderIsoMapComap_apply e, socle, socle,
    OrderIso.map_sSup_eq_sSup_symm_preimage]
  congr 1
  ext p
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, isSimpleModule_iff_isAtom, OrderIso.isAtom_iff]

/-- The socle is nonzero exactly when the module has a simple submodule, that is, an atom of its
submodule lattice. -/
theorem socle_ne_bot_iff_exists_isAtom : socle R M ≠ ⊥ ↔ ∃ m : Submodule R M, IsAtom m := by
  refine ⟨fun h ↦ ?_, fun ⟨m, hm⟩ ↦
    ne_bot_of_le_ne_bot hm.ne_bot (le_socle (isSimpleModule_iff_isAtom.2 hm))⟩
  by_contra! hno
  exact h (le_bot_iff.1 (socle_le fun m hm ↦ (hno m (isSimpleModule_iff_isAtom.1 hm)).elim))

/-- **The socle is semisimple.** -/
instance isSemisimpleModule_socle : IsSemisimpleModule R (socle R M) := by
  rw [socle, sSup_eq_iSup]
  exact isSemisimpleModule_biSup_of_isSemisimpleModule_submodule
    fun m (_ : IsSimpleModule R m) ↦ inferInstance

/-- **A submodule lies in the socle exactly when it is semisimple**, so the socle is the largest
semisimple submodule. -/
theorem le_socle_iff_isSemisimpleModule {N : Submodule R M} :
    N ≤ socle R M ↔ IsSemisimpleModule R N := by
  refine ⟨fun h ↦ .of_injective _ (Submodule.inclusion_injective h), fun _ ↦ ?_⟩
  rw [← N.map_subtype_top, ← IsSemisimpleModule.sSup_simples_eq_top R N,
    Submodule.map_le_iff_le_comap]
  refine sSup_le fun m (_ : IsSimpleModule R m) ↦ Submodule.map_le_iff_le_comap.1 (le_socle ?_)
  exact .congr (m.equivMapOfInjective _ N.subtype_injective).symm

/-- The socle is everything exactly for a semisimple module. -/
theorem socle_eq_top_iff : socle R M = ⊤ ↔ IsSemisimpleModule R M :=
  sSup_simples_eq_top_iff_isSemisimpleModule

/-- The socle of a semisimple module is everything. -/
@[simp]
theorem socle_eq_top [IsSemisimpleModule R M] : socle R M = ⊤ :=
  socle_eq_top_iff.2 ‹_›

/-- A linear map kills the socle if its restriction to each simple submodule
fails to be injective. -/
theorem socle_le_ker_of_forall_not_injective {P : Type*} [AddCommGroup P] [Module R P]
    (f : P →ₗ[R] M)
    (h : ∀ S : Submodule R P, IsSimpleModule R S → ¬ Function.Injective (f ∘ₗ S.subtype)) :
    socle R P ≤ LinearMap.ker f := by
  refine socle_le fun S hS ↦ ?_
  have hz := (f ∘ₗ S.subtype).injective_or_eq_zero.resolve_left (h S hS)
  intro x hx
  exact LinearMap.mem_ker.mpr (LinearMap.congr_fun hz ⟨x, hx⟩)

/-- If every nonzero submodule of `N` contains a simple submodule and the socle of `N` lies
in the span of `z` over a division semiring, then `z` is a nonzero `R`-multiple of every
nonzero element of `N`. -/
theorem exists_smul_eq_of_socle_le_span {k : Type*} [DivisionSemiring k] [SMul k R]
    [Module k M] [IsScalarTower k R M] {N : Submodule R M} [IsAtomic (Submodule R N)] {z : M}
    (hN : ((socle R N).map N.subtype).restrictScalars k ≤ Submodule.span k {z})
    {x : N} (hx : x ≠ 0) : ∃ a : R, a • (x : M) = z ∧ z ≠ 0 := by
  have hs : IsEssential (socle R N) :=
    isEssential_of_forall_atom_le fun _ h ↦ le_socle (isSimpleModule_iff_isAtom.mpr h)
  obtain ⟨a, ha, ha0⟩ := isEssential_iff_forall_exists_smul.mp hs x hx
  have hax : a • (x : M) ∈ ((socle R N).map N.subtype).restrictScalars k := ⟨_, ha, rfl⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hN hax)
  have hcz : c • z ≠ 0 := fun h ↦ ha0 (Subtype.ext (hc.symm.trans h))
  refine ⟨c⁻¹ • a, ?_, right_ne_zero_of_smul hcz⟩
  rw [smul_assoc, ← hc, inv_smul_smul₀ (left_ne_zero_of_smul hcz)]

end TauCeti
