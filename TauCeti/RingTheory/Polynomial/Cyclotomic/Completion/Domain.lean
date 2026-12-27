/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Adjacency
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Basic

import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.Localization.Away.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Comaximal
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Map

/-!
# Cyclotomic completions that are domains have connected sets of orders

Habiro showed that, under a separation hypothesis, `R[q]^S` is a domain if `R` is a domain and
`S` is connected. The converse holds without any hypothesis on `R`, if `0 ∉ S`. If `R[q]^S` is a
domain, so is `R`. Suppose that `R` is a domain that is not `p`-adically separated, and that two
orders of `S` have different multiplicities at `p`. Over `R[1/p]` the completion splits along the
multiplicity at `p`. The idempotents of this decomposition need not come from `R[q]^S`, but their
multiples by an element `r ≠ 0` divisible by all powers of `p` do, and these are zero divisors. If
there is no such prime `p`, orders of `S` with non-coprime cyclotomic polynomials are adjacent, so
the comaximal classes of `S` are connected, and there is only one if `R[q]^S` is a domain.

## Main results

* `TauCeti.CycloCompletion.not_isDomain_of_not_isHausdorff_of_factorization_ne`: if `R` is
  not `p`-adically separated, and `S` has positive orders with different multiplicities at `p`,
  then `R[q]^S` is not a domain.
* `TauCeti.CycloCompletion.isCycloAdjConnected_of_isDomain`: if `R[q]^S` is a domain and `0 ∉ S`,
  then `S` is connected.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, Corollary 5.1, p. 1138, for connected sets of orders giving domains.
-/

public section

open Polynomial

namespace TauCeti.CycloCompletion

variable {R : Type*} [CommRing R] {S : Set ℕ}

/-- Let `R` be a ring that is not `p`-adically separated. If two positive orders of `S` have
different multiplicities at `p`, then `R[q]^S` is not a domain. -/
theorem not_isDomain_of_not_isHausdorff_of_factorization_ne {p : ℕ}
    (hp : ¬IsHausdorff (Ideal.span {(p : R)}) R) {m n : ℕ} (hm : m ∈ S) (hm0 : 0 < m) (hn : n ∈ S)
    (hn0 : 0 < n) (hmn : m.factorization p ≠ n.factorization p) :
    ¬IsDomain (CycloCompletion R S) := fun _ ↦ by
  classical
  have : IsDomain R := isDomain_of_isDomain_cycloCompletion S
  have hp0 : (p : R) ≠ 0 := fun h ↦ hp <| by
    rw [h, Ideal.span_singleton_eq_bot.2 rfl]
    infer_instance
  -- Some `r ≠ 0` is divisible by all powers of `p`, so its multiples in `R[1/p]` lie in `R`.
  obtain ⟨r, hr, hr0⟩ : ∃ r : R, (∀ k, (p : R) ^ k ∣ r) ∧ r ≠ 0 := by
    simpa only [IsHausdorff.span_singleton_iff_forall_pow_dvd, not_forall, exists_prop] using hp
  let R' := Localization.Away (p : R)
  have hrange (c : R') : algebraMap R R' r * c ∈ (algebraMap R R').range := by
    simpa [IsLocalization.IsInteger] using
      IsLocalization.Away.isInteger_algebraMap_mul_of_forall_pow_dvd hr c
  have hinj : Function.Injective (algebraMap R R') := IsLocalization.injective R'
    (powers_le_nonZeroDivisors_of_noZeroDivisors hp0)
  have : Nontrivial R' := hinj.nontrivial
  have hunit : IsUnit (p : R') := by
    simpa using IsLocalization.Away.algebraMap_isUnit (S := R') (p : R)
  -- Over `R[1/p]` the completion splits along the multiplicity at `p`.
  let C (i : ℕ) : Set ℕ := {k ∈ S | k.factorization p = i}
  have hC (i j : ℕ) (hij : i ≠ j) (k) (hk : k ∈ C i) (l) (hl : l ∈ C j) :
      IsCoprime (cyclotomic k R') (cyclotomic l R') :=
    isCoprime_cyclotomic_of_factorization_ne hunit (by rwa [hk.2, hl.2])
  have hCS (i : ℕ) : C i ⊆ S := Set.sep_subset _ _
  have hSC : S ⊆ ⋃ i, C i := fun k hk ↦ Set.mem_iUnion.2 ⟨_, hk, rfl⟩
  let e (i : ℕ) := (comaximalEquiv hC hCS hSC).symm (Pi.single i 1)
  have he := orthogonalIdempotents_comaximalEquiv_symm_single hC hCS hSC
  -- The multiple by `r` of the idempotent of a part comes from a nonzero element of `R[q]^S`.
  have key {k : ℕ} (hk : k ∈ S) (hk0 : 0 < k) : ∃ x : CycloCompletion R S, x ≠ 0 ∧
      map (algebraMap R R') S x = algebraMap R' _ (algebraMap R R' r) * e (k.factorization p) := by
    obtain ⟨x, hx⟩ := algebraMap_mul_mem_range_map hrange (e (k.factorization p))
    refine ⟨x, ?_, hx⟩
    rintro rfl
    -- Restricted to the part of `k`, the idempotent is `1`, so `r` vanishes there.
    have h : algebraMap R' (CycloCompletion R' (C (k.factorization p)))
        (algebraMap R R' r) = 0 := by
      simpa [e] using (congrArg (restrict R' (hCS (k.factorization p))) hx).symm
    have hkC : k ∈ C (k.factorization p) := ⟨hk, rfl⟩
    have := nontrivial_of_pos (R := R') hkC hk0
    rw [map_eq_zero_iff _ algebraMap_injective_of_nontrivial, map_eq_zero_iff _ hinj] at h
    exact hr0 h
  obtain ⟨x, hx0, hx⟩ := key hm hm0
  obtain ⟨y, hy0, hy⟩ := key hn hn0
  refine mul_ne_zero hx0 hy0 (map_injective hinj S ?_)
  rw [map_mul, hx, hy, map_zero, mul_mul_mul_comm, he.ortho hmn, mul_zero]

/-- **Domains have connected sets of orders**, the converse of a theorem of Habiro: if `R[q]^S` is a
domain and `0 ∉ S`, then the set of orders `S` is connected. -/
theorem isCycloAdjConnected_of_isDomain (h0 : 0 ∉ S) [IsDomain (CycloCompletion R S)] :
    IsCycloAdjConnected R S := by
  have hpos {k : ℕ} (hk : k ∈ S) : 0 < k := Nat.pos_of_ne_zero fun h ↦ h0 (h ▸ hk)
  have hS : S.Nonempty := by
    refine Set.ne_empty_iff_nonempty.1 ?_
    rintro rfl
    exact not_subsingleton (CycloCompletion R ∅) inferInstance
  refine ⟨hS, fun m hm n hn ↦ reflTransGen_of_cycloComaximalSetoid (m := ⟨m, hm⟩) (n := ⟨n, hn⟩)
    (fun k hk l hl hkl ↦ ?_) ?_⟩
  · -- If `Φ_k` and `Φ_l` are not coprime, `R` is separated at every prime at which `k` and `l` have
    -- different multiplicities, as `R[q]^S` is a domain.
    exact cycloAdjacent_of_not_isCoprime_cyclotomic (fun p _ _ hne ↦ by_contra fun hp ↦
      not_isDomain_of_not_isHausdorff_of_factorization_ne hp hk (hpos hk) hl (hpos hl) hne ‹_›) hkl
  · by_contra hmn
    exact not_isDomain_of_comaximal (pairwise_isCoprime_cyclotomic_cycloComaximalClass R S)
      cycloComaximalClass_subset (iUnion_cycloComaximalClass R S).superset
      (fun h ↦ hmn (Quotient.exact h)) (mem_cycloComaximalClass_mk hm) (hpos hm)
      (mem_cycloComaximalClass_mk hn) (hpos hn) ‹_›

end TauCeti.CycloCompletion
