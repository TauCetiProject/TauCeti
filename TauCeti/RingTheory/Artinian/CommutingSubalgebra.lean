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
# Vectors generating simple submodules for commuting algebras

Let `A i` be a family of algebras of endomorphisms of a module which commute with each other,
indexed by any type, and let `M` be a nonzero Artinian submodule stable under all of them, for
instance a finite-dimensional subspace of a vector space. Then `M` contains a nonzero vector `u`
such that the cyclic modules `A i • u` are simple for all `i` at once: every nonzero `a u` with
`a ∈ A i` generates it, that is, `u = b (a u)` for some `b ∈ A i`
(`TauCeti.exists_mem_ne_zero_forall_exists_apply_apply_eq`).

If `M` is the tensor product of simple modules `M i` over the `A i`, then the pure tensors of
nonzero vectors are such vectors `u`. The statement here does not need `M` to be simple under the
`A i` together.

Finitely many algebras are treated one at a time
(`TauCeti.exists_mem_ne_zero_forall_exists_apply_apply_eq_of_forall_notMem`). If `u` has the
property for some of the algebras, and `A j` is another one, choose a nonzero `v = a u` with
`a ∈ A j` for which `A j • v` is minimal. Then `v` has the property for `A j`, and it keeps it for
the other algebras, because `a` commutes with them. The step for one algebra is
`TauCeti.exists_mem_apply_ne_zero_forall_exists_apply_apply_eq`.

For an infinite family, choose a submodule `W ≠ 0` of `M` which is minimal among those stable under
all but finitely many of the algebras. If `W` is stable under `A i` for all `i` outside the finite
set `T`, and `j ∉ T`, then the kernel on `W` of an element of `A j` is stable under `A i` for all
`i ∉ T ∪ {j}`, so by minimality the element is `0` or injective on `W`. This implies that every
nonzero vector of `W` has the property for `A j`, which leaves the finitely many algebras `A i` with
`i ∈ T`.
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

/-- **Finitely many commuting algebras.** Let `A i` be algebras of endomorphisms of a module which
commute with each other, let `M` be an Artinian submodule stable under the `A i` for `i` in a finite
set `S`, and let `u ∈ M` be a nonzero vector for which `A i • u` is a simple `A i`-module for all
`i ∉ S`. Then `M` contains a nonzero vector with this property for all `i`. -/
theorem exists_mem_ne_zero_forall_exists_apply_apply_eq_of_forall_notMem (S : Finset ι)
    {A : ι → Subalgebra R (Module.End R E)}
    (hA : Pairwise fun i j ↦ ∀ a ∈ A i, ∀ b ∈ A j, Commute a b)
    {M : Submodule R E} [IsArtinian R M] (hM : ∀ i ∈ S, ∀ a ∈ A i, ∀ x ∈ M, a x ∈ M)
    {u : E} (huM : u ∈ M) (hu0 : u ≠ 0)
    (hu : ∀ i ∉ S, ∀ a ∈ A i, a u ≠ 0 → ∃ b ∈ A i, b (a u) = u) :
    ∃ v ∈ M, v ≠ 0 ∧ ∀ i, ∀ a ∈ A i, a v ≠ 0 → ∃ b ∈ A i, b (a v) = v := by
  classical
  induction S using Finset.induction_on generalizing u with
  | empty => exact ⟨u, huM, hu0, fun i ↦ hu i (Finset.notMem_empty i)⟩
  | insert j S hj ih =>
    have hMj := hM j (Finset.mem_insert_self j S)
    obtain ⟨a, ha, hau, hj'⟩ := exists_mem_apply_ne_zero_forall_exists_apply_apply_eq hMj huM hu0
    refine ih (fun i hi ↦ hM i (Finset.mem_insert_of_mem hi)) (hMj a ha u huM) hau
      fun i hi b hb hbau ↦ ?_
    obtain rfl | hij := eq_or_ne i j
    · exact hj' b hb hbau
    -- `a` commutes with `A i`, so it carries the property of `u` for `A i` to `a u`.
    have hcomm (c : Module.End R E) (hc : c ∈ A i) (x : E) : c (a x) = a (c x) :=
      LinearMap.congr_fun (hA hij c hc a ha).eq x
    obtain ⟨c, hc, hcu⟩ := hu i (by simp [hij, hi]) b hb
      fun h ↦ hbau (by rw [hcomm b hb, h, map_zero])
    exact ⟨c, hc, by rw [hcomm b hb, hcomm c hc, hcu]⟩

section Ring

variable {ι R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]
  {A : ι → Subalgebra R (Module.End R E)} {M : Submodule R E}

/-- A nonzero Artinian submodule stable under commuting algebras `A i` contains a nonzero submodule
`W` such that, for all `j` outside a finite set, `W` is stable under `A j` and the elements of `A j`
are `0` or injective on `W`. -/
private theorem exists_ne_bot_forall_notMem_apply_eq_zero
    (hA : Pairwise fun i j ↦ ∀ a ∈ A i, ∀ b ∈ A j, Commute a b) [IsArtinian R M]
    (hM : ∀ i, ∀ a ∈ A i, ∀ x ∈ M, a x ∈ M) (hM0 : M ≠ ⊥) :
    ∃ W ≤ M, W ≠ ⊥ ∧ ∃ T : Finset ι, ∀ j ∉ T, ∀ a ∈ A j, (∀ x ∈ W, a x ∈ W) ∧
      ∀ x ∈ W, x ≠ 0 → a x = 0 → ∀ y ∈ W, a y = 0 := by
  classical
  -- `W` is minimal among the nonzero submodules stable under all but finitely many of the `A i`.
  obtain ⟨W, ⟨hWM, hW0, T, hT⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun W : Submodule R E ↦ W ≤ M ∧ W ≠ ⊥ ∧
      ∃ T : Finset ι, ∀ i ∉ T, ∀ a ∈ A i, ∀ x ∈ W, a x ∈ W)
    (fun W ↦ W.comap M.subtype) ⟨M, le_rfl, hM0, ∅, fun i _ ↦ hM i⟩
  refine ⟨W, hWM, hW0, T, fun j hj a ha ↦ ⟨hT j hj a ha, fun x hx hx0 hax y hy ↦ ?_⟩⟩
  have hker : W ⊓ LinearMap.ker a ≤ M ∧ W ⊓ LinearMap.ker a ≠ ⊥ ∧ ∃ T : Finset ι,
      ∀ i ∉ T, ∀ b ∈ A i, ∀ x ∈ W ⊓ LinearMap.ker a, b x ∈ W ⊓ LinearMap.ker a := by
    refine ⟨inf_le_left.trans hWM, (Submodule.ne_bot_iff _).2 ⟨x, ⟨hx, hax⟩, hx0⟩, insert j T,
      fun i hi b hb z ⟨hz, haz⟩ ↦ ⟨hT i (by simp_all) b hb z hz, ?_⟩⟩
    have hba : b * a = a * b := (hA (by simp_all) b hb a ha).eq
    rw [SetLike.mem_coe, LinearMap.mem_ker, ← mul_apply_eq_comp, ← hba, mul_apply_eq_comp,
      LinearMap.mem_ker.1 haz, map_zero]
  have hyW : (⟨y, hWM hy⟩ : M) ∈ W.comap M.subtype := Submodule.mem_comap.2 hy
  exact LinearMap.mem_ker.1
    (Submodule.mem_comap.1 (hmin hker (Submodule.comap_mono inf_le_left) hyW)).2

/-- **Vectors generating simple submodules for commuting algebras.** Let `A i` be a family of
algebras of endomorphisms of a module `E` which commute with each other, indexed by any type, and
let `M` be a nonzero Artinian submodule of `E` stable under all of them. Then `M` contains a nonzero
vector `u` such that for every `i` each nonzero vector of `A i • u` generates `A i • u`; that is,
`A i • u` is a simple `A i`-module. -/
theorem exists_mem_ne_zero_forall_exists_apply_apply_eq
    (hA : Pairwise fun i j ↦ ∀ a ∈ A i, ∀ b ∈ A j, Commute a b) [IsArtinian R M]
    (hM : ∀ i, ∀ a ∈ A i, ∀ x ∈ M, a x ∈ M) (hM0 : M ≠ ⊥) :
    ∃ u ∈ M, u ≠ 0 ∧ ∀ i, ∀ a ∈ A i, a u ≠ 0 → ∃ b ∈ A i, b (a u) = u := by
  obtain ⟨W, hWM, hW0, T, hT⟩ := exists_ne_bot_forall_notMem_apply_eq_zero hA hM hM0
  obtain ⟨u, huW, hu0⟩ := (Submodule.ne_bot_iff W).1 hW0
  refine exists_mem_ne_zero_forall_exists_apply_apply_eq_of_forall_notMem T hA (fun i _ ↦ hM i)
    (hWM huW) hu0 fun j hj a ha hau ↦ ?_
  -- Some nonzero `c u` generates a simple `A j`-module, so `d (a (c u)) = c u` with `d ∈ A j`.
  obtain ⟨c, hc, hcu, hc'⟩ :=
    exists_mem_apply_ne_zero_forall_exists_apply_apply_eq (hM j) (hWM huW) hu0
  have hcW := (hT j hj c hc).1 u huW
  obtain ⟨d, hd, hdc⟩ := hc' a ha fun h ↦ hau ((hT j hj a ha).2 _ hcW hcu h u huW)
  -- Then `d * a - 1` vanishes at `c u ≠ 0`, so it vanishes on `W`.
  refine ⟨d, hd, sub_eq_zero.1 ?_⟩
  simpa using (hT j hj (d * a - 1) (sub_mem (mul_mem hd ha) (one_mem _))).2 _ hcW hcu
    (by simp [hdc]) u huW

end Ring

end TauCeti
