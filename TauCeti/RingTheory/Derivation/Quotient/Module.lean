/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.RingTheory.Derivation.CyclicVector

/-!
# Quotients of differential modules

Let `(M, D)` be a differential module over a commutative differential ring `R`
(`TauCeti.IsDifferentialModuleMap R D`). If a submodule `N` is stable under `D`, then `D` induces
an operator `TauCeti.quotientDifferential D N hN` on `M ⧸ N`, which again satisfies the Leibniz
rule, and the quotient map `M → M ⧸ N` is horizontal
(`TauCeti.mkQ_apply_eq_quotientDifferential_mkQ`).
-/

public section

open scoped Differential

namespace TauCeti

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {D : M →+ M}
  {N : Submodule R M}

/-- The operator induced by `D` on the quotient by a `D`-stable submodule. -/
def quotientDifferential (D : M →+ M) (N : Submodule R M) (hN : ∀ m ∈ N, D m ∈ N) :
    M ⧸ N →+ M ⧸ N :=
  -- `M ⧸ N` is by definition the quotient of `M` by the additive subgroup `N.toAddSubgroup`, and
  -- `Submodule.Quotient.mk` is the quotient map of the latter.
  QuotientAddGroup.map N.toAddSubgroup N.toAddSubgroup D hN

@[simp]
theorem quotientDifferential_mk (hN : ∀ m ∈ N, D m ∈ N) (m : M) :
    quotientDifferential D N hN (Submodule.Quotient.mk m) = Submodule.Quotient.mk (D m) :=
  QuotientAddGroup.map_mk N.toAddSubgroup N.toAddSubgroup D hN m

/-- The quotient map by a `D`-stable submodule is horizontal. -/
theorem mkQ_apply_eq_quotientDifferential_mkQ (hN : ∀ m ∈ N, D m ∈ N) (m : M) :
    N.mkQ (D m) = quotientDifferential D N hN (N.mkQ m) := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, quotientDifferential_mk]

/-- The quotient of a differential module by a stable submodule is a differential module. -/
theorem IsDifferentialModuleMap.quotient [Differential R] (hD : IsDifferentialModuleMap R D)
    (hN : ∀ m ∈ N, D m ∈ N) : IsDifferentialModuleMap R (quotientDifferential D N hN) where
  leibniz a x := by
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective N x
    rw [← Submodule.Quotient.mk_smul, quotientDifferential_mk, hD.leibniz, quotientDifferential_mk]
    simp

/-- Iterates of the quotient differential act on coset representatives by iterating `D`. -/
@[simp]
theorem quotientDifferential_iterate_mk (hN : ∀ m ∈ N, D m ∈ N) (n : ℕ) (m : M) :
    (quotientDifferential D N hN)^[n] (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk (D^[n] m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, quotientDifferential_mk]

/-- The quotient differential of the zero map is zero. -/
@[simp]
theorem quotientDifferential_zero :
    quotientDifferential (0 : M →+ M) N (fun _ _ ↦ N.zero_mem) = 0 := by
  ext x
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective N x
  simp

/-- The quotient differential preserves addition of `N`-stable additive endomorphisms. -/
theorem quotientDifferential_add {D₁ D₂ : M →+ M} (h₁ : ∀ m ∈ N, D₁ m ∈ N)
    (h₂ : ∀ m ∈ N, D₂ m ∈ N) :
    quotientDifferential (D₁ + D₂) N (fun m hm ↦ N.add_mem (h₁ m hm) (h₂ m hm)) =
      quotientDifferential D₁ N h₁ + quotientDifferential D₂ N h₂ := by
  ext x
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective N x
  simp [← Submodule.Quotient.mk_add]

/-- The quotient differential preserves negation of `N`-stable additive endomorphisms. -/
theorem quotientDifferential_neg (hN : ∀ m ∈ N, D m ∈ N) :
    quotientDifferential (-D) N (fun m hm ↦ by simpa using N.neg_mem (hN m hm)) =
      -quotientDifferential D N hN := by
  ext x
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective N x
  simp [← Submodule.Quotient.mk_neg]

end TauCeti
