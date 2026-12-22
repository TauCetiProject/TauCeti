/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Artinian.Module

/-!
# Dimensions over a field along a composition series

Let `E` be an algebra over a field `F`, not necessarily commutative, and `M` an `E`-module of
finite dimension over `F`. Then `M` has finite length over `E`. The factors of a composition
series of `M` are simple `E`-modules, so each is isomorphic to `E ⧸ m` for a maximal left ideal
`m` of `E`, and dimensions over `F` add up along the series. So `[M : F]` is a sum of the
dimensions `[E ⧸ m : F]`, possibly with repetitions; when `E` is commutative, these are the
degrees over `F` of the residue fields of `E` at its maximal ideals. This file records it as
membership in additive submonoids of `ℕ`: `[M : F]` lies in every additive submonoid of `ℕ`
containing the numbers `[E ⧸ m : F]` (`TauCeti.finrank_mem_of_forall_isMaximal`). If `M` has
infinite dimension over `F`, then `[M : F] = 0` by convention, which lies in every submonoid.
-/

public section

open Module

namespace TauCeti

/-- **Dimensions along a composition series.** Let `E` be an algebra over a field `F`, not
necessarily commutative. The `F`-dimension of an `E`-module `M` lies in every additive submonoid
of `ℕ` that contains the dimensions `[E ⧸ m : F]` for the maximal left ideals `m` of `E`: if `M`
has finite `F`-dimension, it is a sum of such dimensions, one for each factor of a composition
series of `M`. -/
theorem finrank_mem_of_forall_isMaximal {F E : Type*} (M : Type*) [Field F] [Ring E]
    [Algebra F E] [AddCommGroup M] [Module E M] [Module F M] [IsScalarTower F E M]
    {S : AddSubmonoid ℕ} (hS : ∀ m : Ideal E, m.IsMaximal → finrank F (E ⧸ m) ∈ S) :
    finrank F M ∈ S := by
  induction hd : finrank F M using Nat.strong_induction_on generalizing M with
  | _ d ih =>
  by_cases hfin : Module.Finite F M
  swap
  · rw [← hd, finrank_of_not_finite hfin]
    exact S.zero_mem
  rcases subsingleton_or_nontrivial M with hM | hM
  · rw [← hd, finrank_zero_of_subsingleton]
    exact S.zero_mem
  -- A minimal nonzero submodule `N` is simple, so `N ≅ E ⧸ m` for a maximal left ideal `m`.
  have : IsArtinian E M := isArtinian_of_tower F inferInstance
  obtain ⟨N, hN, -⟩ := (eq_bot_or_exists_atom_le (⊤ : Submodule E M)).resolve_left top_ne_bot
  have : IsSimpleModule E N := isSimpleModule_iff_isAtom.2 hN
  obtain ⟨m, hm, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 this
  have hN' : finrank F N = finrank F (E ⧸ m) := (e.restrictScalars F).finrank_eq
  -- `M` is an extension of `M ⧸ N` by `N`, and `M ⧸ N` is smaller.
  have hsum : finrank F (M ⧸ N) + finrank F N = d := by
    rw [← hd, ← (Submodule.Quotient.restrictScalarsEquiv F N).finrank_eq]
    exact Submodule.finrank_quotient_add_finrank (N.restrictScalars F)
  have : Nontrivial N := Submodule.nontrivial_iff_ne_bot.2 hN.1
  have : Module.Finite F N := .of_injective (N.subtype.restrictScalars F) Subtype.val_injective
  have hpos : 0 < finrank F N := finrank_pos
  rw [← hsum]
  exact S.add_mem (ih _ (by omega) (M ⧸ N) rfl) (hN' ▸ hS m hm)

end TauCeti
