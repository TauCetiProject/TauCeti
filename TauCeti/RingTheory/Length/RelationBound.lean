/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Length
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import TauCeti.RingTheory.Length

/-!
# Length bounds from linear relations modulo a maximal ideal

Let `R` be a commutative ring, `P` a maximal ideal of `R`, and `M` an `R`-module. If `P`
annihilates `M` and every `m + 1` elements of `M` satisfy an `R`-linear relation with at least one
coefficient outside `P`, then `M` has `R`-length at most `m`
(`TauCeti.length_le_of_forall_linear_relation`): `M` is a vector space over the residue field
`R ⧸ P`, and any such relation witnesses linear dependence over `R ⧸ P`.

For a principal maximal ideal `(ϖ)` and submodules `L, L'` of `M` with `ϖ ^ t • L ≤ L'`, filtering
`L` by the `ϖ`-torsion layers `{x ∈ L | ϖ • x ∈ L'}` and iterating the single-layer bound gives
`Module.length R (↥L ⧸ L'.comap L.subtype) ≤ t * m` whenever every `m + 1` elements of `L` mapped
into `L'` by `ϖ` satisfy a relation modulo `L'` with a coefficient outside `(ϖ)`
(`TauCeti.length_quotient_comap_subtype_le_mul_of_pow_smul_mem`).

## Main results

* `TauCeti.length_le_of_forall_linear_relation`: length bound for a module annihilated by a maximal
  ideal `P`.
* `TauCeti.length_quotient_comap_subtype_le_of_forall_linear_relation`: relative length bound for a
  quotient `T ⧸ (T ⊓ L')` annihilated by a maximal ideal `P`.
* `TauCeti.length_quotient_comap_subtype_le_mul_of_pow_smul_mem`: iterated relative length bound
  when `ϖ ^ t • L ≤ L'` for a principal maximal ideal `(ϖ)`.
* `TauCeti.length_le_mul_of_pow_smul_eq_zero`: ambient-module specialization for a module killed
  by `ϖ ^ t`.

## References

* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0): `New.Lift.relLength_le_of_prime_smul_mem` and `New.Lift.relLength_le_of_relations`
  in `src/Lib/General/Algebra/FittingIdealsAndLengths.lean` (used in
  `src/New/Congruences/Lifting/FewLowJumps.lean`), generalized here from `ℤ_[p]` and coefficient
  `a j = 1` to an arbitrary commutative ring, a maximal ideal `P` (or principal maximal ideal
  `(ϖ)`), and any coefficient outside `P`.
-/

public section

namespace TauCeti

section MaximalIdeal

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- If a maximal ideal `P` annihilates `M` and every `m + 1` elements of `M` satisfy an `R`-linear
relation with at least one coefficient outside `P`, then `M` has `R`-length at most `m`. -/
theorem length_le_of_forall_linear_relation {P : Ideal R} [P.IsMaximal] {m : ℕ}
    (hP : ∀ r ∈ P, ∀ x : M, r • x = 0)
    (hrel : ∀ x : Fin (m + 1) → M,
      ∃ (a : Fin (m + 1) → R) (j : Fin (m + 1)), a j ∉ P ∧ ∑ i, a i • x i = 0) :
    Module.length R M ≤ m := by
  have htor : Module.IsTorsionBySet R M P := fun x r ↦ hP r.val r.property x
  let : Module (R ⧸ P) M := htor.module
  let : Field (R ⧸ P) := Ideal.Quotient.field P
  have hdim : Module.length R M = Cardinal.toENat (Module.rank (R ⧸ P) M) := by
    rw [Module.length_eq_of_surjective (R := R ⧸ P) Ideal.Quotient.mk_surjective,
      Module.length_eq_rank]
  rw [hdim, ← not_lt, ← ENat.natCast_add_one_le_iff, ← Nat.cast_add_one,
    Cardinal.natCast_le_toENat, Module.le_rank_iff]
  rintro ⟨x, hindep⟩
  obtain ⟨a, j, haj, hsum⟩ := hrel x
  have hcomb : ∑ i, Ideal.Quotient.mk P (a i) • x i = 0 := by
    simp only [← Ideal.Quotient.algebraMap_eq, algebraMap_smul, hsum]
  have hzero : Ideal.Quotient.mk P (a j) = 0 :=
    Fintype.linearIndependent_iff.1 hindep (fun i ↦ Ideal.Quotient.mk P (a i)) hcomb j
  exact haj (Ideal.Quotient.eq_zero_iff_mem.1 hzero)

/-- If a maximal ideal `P` maps a submodule `T` into `L'` and every `m + 1` elements of `T` have an
`R`-linear combination in `L'` with at least one coefficient outside `P`, then the relative length
of `T` modulo `L'` is at most `m`. -/
theorem length_quotient_comap_subtype_le_of_forall_linear_relation {P : Ideal R} [P.IsMaximal]
    {T L' : Submodule R M} {m : ℕ}
    (hP : ∀ r ∈ P, ∀ x ∈ T, r • x ∈ L')
    (hrel : ∀ x : Fin (m + 1) → T,
      ∃ (a : Fin (m + 1) → R) (j : Fin (m + 1)), a j ∉ P ∧ ∑ i, a i • (x i : M) ∈ L') :
    Module.length R (↥T ⧸ L'.comap T.subtype) ≤ m := by
  refine length_le_of_forall_linear_relation (P := P) (fun r hr q ↦ ?_) fun x ↦ ?_
  · induction q using Submodule.Quotient.induction_on with
    | H y =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
        Submodule.subtype_apply, SetLike.val_smul]
      exact hP r hr y.val y.property
  · obtain ⟨y, rfl⟩ : ∃ y : Fin (m + 1) → T, (L'.comap T.subtype).mkQ ∘ y = x :=
      (Submodule.mkQ_surjective _).comp_left x
    obtain ⟨a, j, haj, hsum⟩ := hrel y
    refine ⟨a, j, haj, ?_⟩
    simp only [Function.comp_apply, ← map_smul, ← map_sum]
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.subtype_apply, Submodule.coe_sum]
    simp only [SetLike.val_smul, hsum]

/-- Suppose `(ϖ)` is a principal maximal ideal and `ϖ ^ t • L ≤ L'`. If every `m + 1` elements of
`L` mapped into `L'` by `ϖ` admit an `R`-linear combination in `L'` with at least one coefficient
outside `(ϖ)`, then the relative length of `L` modulo `L'` is at most `t * m`. -/
theorem length_quotient_comap_subtype_le_mul_of_pow_smul_mem {ϖ : R}
    [(Ideal.span {ϖ}).IsMaximal] {L L' : Submodule R M} {t m : ℕ}
    (hkill : ∀ x ∈ L, ϖ ^ t • x ∈ L')
    (hrel : ∀ x : Fin (m + 1) → M, (∀ i, x i ∈ L ∧ ϖ • x i ∈ L') →
      ∃ (a : Fin (m + 1) → R) (j : Fin (m + 1)),
        a j ∉ Ideal.span {ϖ} ∧ ∑ i, a i • x i ∈ L') :
    Module.length R (↥L ⧸ L'.comap L.subtype) ≤ ↑(t * m) := by
  induction t generalizing L' with
  | zero =>
    have htop : L'.comap L.subtype = ⊤ := eq_top_iff.2 fun x _ ↦ by
      simpa only [Submodule.mem_comap, Submodule.subtype_apply, pow_zero, one_smul] using
        hkill x.val x.property
    rw [htop, zero_mul, Nat.cast_zero]
    exact le_of_eq (Module.length_eq_zero_iff.2 inferInstance)
  | succ t ih =>
    let T : Submodule R M := L ⊓ L'.comap (LinearMap.lsmul R M ϖ)
    have hmemT (x : M) : x ∈ T ↔ x ∈ L ∧ ϖ • x ∈ L' := by
      simp only [T, Submodule.mem_inf, Submodule.mem_comap, LinearMap.lsmul_apply]
    have htop : Module.length R (↥L ⧸ T.comap L.subtype) ≤ ↑(t * m) := by
      refine ih (fun x hx ↦ (hmemT _).2 ⟨L.smul_mem _ hx, ?_⟩) fun x hx ↦ ?_
      · rw [← mul_smul, ← pow_succ']
        exact hkill x hx
      · obtain ⟨a, j, haj, hsum⟩ := hrel (fun i ↦ ϖ • x i) fun i ↦ (hmemT _).1 (hx i).2
        refine ⟨a, j, haj, (hmemT _).2 ⟨L.sum_mem fun i _ ↦ L.smul_mem _ (hx i).1, ?_⟩⟩
        simp only [Finset.smul_sum, smul_comm ϖ, hsum]
    have hbot : Module.length R (↥T ⧸ L'.comap T.subtype) ≤ m := by
      refine length_quotient_comap_subtype_le_of_forall_linear_relation (P := Ideal.span {ϖ})
        ?_ fun x ↦ hrel (fun i ↦ (x i).val) fun i ↦ (hmemT _).1 (x i).property
      intro r hr x hx
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hr
      rw [mul_comm, mul_smul]
      exact L'.smul_mem c ((hmemT x).1 hx).2
    calc
      Module.length R (↥L ⧸ L'.comap L.subtype)
          = Module.length R (L.map L'.mkQ) := (length_map_mkQ L L').symm
      _ ≤ Module.length R (T.map L'.mkQ) + Module.length R (↥L ⧸ T.comap L.subtype) :=
          length_map_mkQ_le_add_length_quotient L T L'
      _ = Module.length R (↥T ⧸ L'.comap T.subtype) +
            Module.length R (↥L ⧸ T.comap L.subtype) := by rw [length_map_mkQ]
      _ ≤ ↑m + ↑(t * m) := add_le_add hbot htop
      _ = ↑((t + 1) * m) := by rw [add_one_mul, add_comm, Nat.cast_add]

/-- Suppose `(ϖ)` is a principal maximal ideal and `ϖ ^ t` annihilates `M`. If every `m + 1`
elements of `M` killed by `ϖ` satisfy an `R`-linear relation with at least one coefficient outside
`(ϖ)`, then `M` has `R`-length at most `t * m`. -/
theorem length_le_mul_of_pow_smul_eq_zero {ϖ : R} [(Ideal.span {ϖ}).IsMaximal] {t m : ℕ}
    (hkill : ∀ x : M, ϖ ^ t • x = 0)
    (hrel : ∀ x : Fin (m + 1) → M, (∀ i, ϖ • x i = 0) →
      ∃ (a : Fin (m + 1) → R) (j : Fin (m + 1)),
        a j ∉ Ideal.span {ϖ} ∧ ∑ i, a i • x i = 0) :
    Module.length R M ≤ ↑(t * m) := by
  have h := length_quotient_comap_subtype_le_mul_of_pow_smul_mem (ϖ := ϖ)
    (L := (⊤ : Submodule R M)) (L' := (⊥ : Submodule R M))
    (fun x _ ↦ (Submodule.mem_bot R).2 (hkill x))
    (fun x hx ↦ by
      obtain ⟨a, j, haj, hsum⟩ := hrel x fun i ↦ (Submodule.mem_bot R).1 (hx i).2
      exact ⟨a, j, haj, (Submodule.mem_bot R).2 hsum⟩)
  rwa [length_quotient_comap_subtype_top, (Submodule.quotEquivOfEqBot ⊥ rfl).length_eq] at h

end MaximalIdeal

end TauCeti
