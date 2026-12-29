/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RingTheory.Artinian.Defs
import Mathlib.Order.WellFounded

/-!
# Vectors generating simple submodules for several commuting algebras

Let `A i`, for `i` in a finite set `S`, be algebras of endomorphisms of a module which commute with
each other, and let `M` be a nonzero Artinian submodule stable under all of them, for instance a
finite-dimensional subspace of a vector space. Then `M` contains a nonzero vector `u` such that the
cyclic modules `A i • u` are simple for all `i ∈ S` at once: every nonzero `a u` with `a ∈ A i`
generates it, that is, `u = b (a u)` for some `b ∈ A i`
(`TauCeti.exists_mem_ne_zero_forall_exists_apply_apply_eq`).

If `M` is the tensor product of simple modules `M i` over the `A i`, then the pure tensors of
nonzero vectors are such vectors `u`. The statement here does not need `M` to be simple under the
`A i` together.

The vector `u` is found by treating the algebras one at a time. If `u` has the property for the
algebras in `S`, and `j ∉ S`, choose a nonzero `v = a u` with `a ∈ A j` for which `A j • v` is
minimal. Then `v` has the property for `A j`, and it keeps it for the algebras in `S`, because `a`
commutes with them. The step for one algebra is
`TauCeti.exists_mem_apply_ne_zero_forall_exists_apply_apply_eq`.
-/

public section

namespace TauCeti

variable {ι R E : Type*} [CommSemiring R] [AddCommMonoid E] [Module R E]

/-- If `u` lies in an Artinian submodule stable under an algebra `A` of endomorphisms and `u ≠ 0`,
then some nonzero `a u` with `a ∈ A` generates a simple `A`-module. -/
theorem exists_mem_apply_ne_zero_forall_exists_apply_apply_eq
    {A : Subalgebra R (Module.End R E)} {M : Submodule R E} [IsArtinian R M]
    (hM : ∀ a ∈ A, ∀ x ∈ M, a x ∈ M) {u : E} (huM : u ∈ M) (hu : u ≠ 0) :
    ∃ a ∈ A, a u ≠ 0 ∧ ∀ b ∈ A, b (a u) ≠ 0 → ∃ c ∈ A, c (b (a u)) = a u := by
  -- The cyclic module `A • v`, as a submodule of `M`.
  let orb (v : E) : Submodule R M :=
    ((Subalgebra.toSubmodule A).map (LinearMap.applyₗ (R := R) v)).comap M.subtype
  have mem_orb {v : E} {x : M} : x ∈ orb v ↔ ∃ a ∈ A, a v = x := by
    simp [orb, Submodule.mem_map]
  obtain ⟨a, ⟨ha, hau⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun a : Module.End R E ↦ a ∈ A ∧ a u ≠ 0) (fun a ↦ orb (a u)) ⟨1, A.one_mem, by simpa⟩
  refine ⟨a, ha, hau, fun b hb hbau ↦ ?_⟩
  refine mem_orb.1 (hmin (j := b * a) ⟨A.mul_mem hb ha, hbau⟩ (fun x hx ↦ ?_)
    (mem_orb.2 ⟨1, A.one_mem, rfl⟩ : (⟨a u, hM a ha u huM⟩ : M) ∈ orb (a u)))
  obtain ⟨c, hc, hcx⟩ := mem_orb.1 hx
  exact mem_orb.2 ⟨c * b, A.mul_mem hc hb, hcx⟩

/-- **Vectors generating simple submodules for several commuting algebras.** Let `A i` be algebras
of endomorphisms of a module `E` which commute with each other, and let `M` be a nonzero Artinian
submodule of `E` stable under the `A i` for `i` in a finite set `S`. Then `M` contains a nonzero
vector `u` such that for every `i ∈ S` each nonzero vector of `A i • u` generates `A i • u`; that
is, `A i • u` is a simple `A i`-module. -/
theorem exists_mem_ne_zero_forall_exists_apply_apply_eq (S : Finset ι)
    {A : ι → Subalgebra R (Module.End R E)}
    (hA : (S : Set ι).Pairwise fun i j ↦ ∀ a ∈ A i, ∀ b ∈ A j, Commute a b)
    {M : Submodule R E} [IsArtinian R M] (hM : ∀ i ∈ S, ∀ a ∈ A i, ∀ x ∈ M, a x ∈ M)
    (hM0 : M ≠ ⊥) :
    ∃ u ∈ M, u ≠ 0 ∧ ∀ i ∈ S, ∀ a ∈ A i, a u ≠ 0 → ∃ b ∈ A i, b (a u) = u := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Submodule.ne_bot_iff M).1 hM0
  | insert j S hj ih =>
    obtain ⟨u, huM, hu0, hu⟩ := ih (hA.mono (by simp))
      fun i hi ↦ hM i (Finset.mem_insert_of_mem hi)
    have hMj := hM j (Finset.mem_insert_self j S)
    obtain ⟨a, ha, hau, hj'⟩ := exists_mem_apply_ne_zero_forall_exists_apply_apply_eq hMj huM hu0
    refine ⟨a u, hMj a ha u huM, hau, fun i hi b hb hbau ↦ ?_⟩
    obtain rfl | hi := Finset.mem_insert.1 hi
    · exact hj' b hb hbau
    -- `a` commutes with `A i`, so it carries the property of `u` for `A i` to `a u`.
    have hcomm (c : Module.End R E) (hc : c ∈ A i) (x : E) : c (a x) = a (c x) :=
      LinearMap.congr_fun (hA (by simp [hi]) (by simp) (ne_of_mem_of_not_mem hi hj) c hc a ha).eq x
    obtain ⟨c, hc, hcu⟩ := hu i hi b hb fun h ↦ hbau (by rw [hcomm b hb, h, map_zero])
    exact ⟨c, hc, by rw [hcomm b hb, hcomm c hc, hcu]⟩

end TauCeti
