/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Comaximal

import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Restrict.Injective

/-!
# Restriction of cyclotomic completions and comaximal components

Let the sets of orders `C i` cover a set of orders `S ⊇ C i`, with coprime cyclotomic polynomials
across parts, so that `R[q]^S ≃ ∏ i, R[q]^{C i}`. The restriction to a subset `T ⊆ S` respects this
decomposition: it is the product of the restrictions from `C i` to `T ∩ C i`. So it is injective
exactly when all of these are. It kills the factor of a part that `T` misses, and it is injective
on the factor of a connected part that `T` meets.

Habiro showed that restriction from `S` to `T` is injective if every order of `S` is joined to an
order of `T` by a chain of adjacent orders inside `S`
(`TauCeti.CycloCompletion.restrict_injective_of_chain`). Let `R` be nonzero and `p`-adically
separated for every prime `p` that is not a unit of `R`, for instance a Noetherian domain. Then the
comaximal classes of `S` are connected (`TauCeti.isCycloAdjConnected_cycloComaximalClass`), and the
converse holds: restriction is injective only if every positive order of `S` is joined to an order
of `T` in this way. The order `0` plays no role, as `Φ_0 = 1`.

Without the separation hypothesis a comaximal class need not be connected, and restriction to a set
meeting every class need not be injective. Over `ℤ × ℚ`, which is not `2`-adically separated
although `2` is not a unit, `{1, 2}` is a single class, but its orders are not adjacent, and
restriction from `{1, 2}` to `{1}` is not injective. The converse of Habiro's theorem fails as well:
over `ℤ[1/2] × ℤ[1/3]` no two of the orders `1`, `2`, `3`, `6` are adjacent, but restriction from
`{1, 2, 3, 6}` to `{2, 3}` is injective, as `1` and `6` are joined to `3` and `2` over `ℤ[1/2]`, and
to `2` and `3` over `ℤ[1/3]`.

Habiro also showed that, under a separation hypothesis, `R[q]^S` is a domain if `R` is a domain and
`S` is connected. The converse holds without any hypothesis on `R`, if `0 ∉ S`. If `R[q]^S` is a
domain, so is `R`. Suppose that `R` is a domain that is not `p`-adically separated, and that two
orders of `S` have different multiplicities at `p`. Over `R[1/p]` the completion splits along the
multiplicity at `p`. The idempotents of this decomposition need not come from `R[q]^S`, but their
multiples by an element `r ≠ 0` divisible by all powers of `p` do, and these are zero divisors. If
there is no such prime `p`, orders of `S` with non-coprime cyclotomic polynomials are adjacent, so
the comaximal classes of `S` are connected, and there is only one if `R[q]^S` is a domain.

## Main results

* `TauCeti.CycloCompletion.restrict_eq_zero_iff_forall_inter`: an element vanishes on `T` exactly
  when it vanishes on every `T ∩ C i`.
* `TauCeti.CycloCompletion.restrict_injective_iff_forall_inter`: restriction to `T` is injective
  exactly when restriction from `C i` to `T ∩ C i` is injective for every `i`.
* `TauCeti.CycloCompletion.restrict_not_injective_of_disjoint_of_mem`: over a nonzero ring,
  restriction to a set that misses a part with a positive order is not injective.
* `TauCeti.CycloCompletion.restrict_injective_iff_forall_inter_nonempty_of_isCycloAdjConnected`:
  for connected parts, restriction to `T` is injective exactly when `T` meets every part with a
  positive order.
* `TauCeti.CycloCompletion.restrict_injective_iff_chain`,
  `TauCeti.CycloCompletion.restrict_injective_iff_chain_of_isNoetherianRing`: the converse of
  Habiro's injectivity theorem.
* `TauCeti.CycloCompletion.isDomain_of_isDomain_cycloCompletion`: if `R[q]^S` is a domain, so is
  `R`.
* `TauCeti.CycloCompletion.not_isDomain_of_not_isHausdorff_of_factorization_ne`: if `R` is
  not `p`-adically separated, and `S` has positive orders with different multiplicities at `p`,
  then `R[q]^S` is not a domain.
* `TauCeti.CycloCompletion.isCycloAdjConnected_of_isDomain`: if `R[q]^S` is a domain and `0 ∉ S`,
  then `S` is connected.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, Theorem 4.1, p. 1135, for the injectivity along chains, Corollary 5.1, p. 1138,
  for connected sets of orders giving domains, and §7.5, pp. 1145–1146, for the decomposition of
  cyclotomic completions.
-/

public section

open Polynomial Relation

namespace TauCeti.CycloCompletion

variable {R : Type*} [CommRing R] {S T : Set ℕ} {ι : Type*} {C : ι → Set ℕ}

/-! ### Restriction along a comaximal decomposition -/

/-- Let the sets `C i` have coprime cyclotomic polynomials across parts and cover `T ⊆ S`. An
element of `R[q]^S` restricts to `0` on `T` exactly when it restricts to `0` on every `T ∩ C i`. -/
theorem restrict_eq_zero_iff_forall_inter
    (hC : ∀ i j, i ≠ j → ∀ m ∈ C i, ∀ n ∈ C j, IsCoprime (cyclotomic m R) (cyclotomic n R))
    (hTC : T ⊆ ⋃ i, C i) (hTS : T ⊆ S) {x : CycloCompletion R S} :
    restrict R hTS x = 0 ↔
      ∀ i, restrict R (Set.inter_subset_left.trans hTS : T ∩ C i ⊆ S) x = 0 := by
  rw [← map_eq_zero_iff _ (comaximalEquiv (C := fun i ↦ T ∩ C i)
    (fun i j hij m hm n hn ↦ hC i j hij m hm.2 n hn.2) (fun _ ↦ Set.inter_subset_left)
    (by rwa [← Set.inter_iUnion, Set.subset_inter_iff, and_iff_right subset_rfl])).injective,
    funext_iff]
  simp

/-- Let the sets `C i` have coprime cyclotomic polynomials across parts and cover `T ⊆ S`. An
element of `R[q]^S` restricts to `0` on `T` if it restricts to `0` on every part that `T` meets. -/
theorem restrict_eq_zero_of_forall_restrict_eq_zero
    (hC : ∀ i j, i ≠ j → ∀ m ∈ C i, ∀ n ∈ C j, IsCoprime (cyclotomic m R) (cyclotomic n R))
    (hCS : ∀ i, C i ⊆ S) (hTC : T ⊆ ⋃ i, C i) (hTS : T ⊆ S) {x : CycloCompletion R S}
    (hx : ∀ i, (T ∩ C i).Nonempty → restrict R (hCS i) x = 0) : restrict R hTS x = 0 := by
  refine (restrict_eq_zero_iff_forall_inter hC hTC hTS).2 fun i ↦ ?_
  rcases (T ∩ C i).eq_empty_or_nonempty with h | h
  · have := subsingleton_of_subset_zero (R := R) (h.subset.trans (Set.empty_subset _))
    exact Subsingleton.elim _ _
  · rw [← restrict_restrict Set.inter_subset_right (hCS i), hx i h, map_zero]

/-- Let the sets `C i` cover `S ⊇ C i` with coprime cyclotomic polynomials across parts. Restriction
from `S` to `T` is injective exactly when, for every `i`, restriction from `C i` to `T ∩ C i` is. -/
theorem restrict_injective_iff_forall_inter
    (hC : ∀ i j, i ≠ j → ∀ m ∈ C i, ∀ n ∈ C j, IsCoprime (cyclotomic m R) (cyclotomic n R))
    (hCS : ∀ i, C i ⊆ S) (hSC : S ⊆ ⋃ i, C i) (hTS : T ⊆ S) :
    Function.Injective (restrict R hTS) ↔
      ∀ i, Function.Injective (restrict R (Set.inter_subset_right : T ∩ C i ⊆ C i)) := by
  classical
  simp_rw [injective_iff_map_eq_zero]
  refine ⟨fun h i y hy ↦ ?_, fun h x hx ↦ ?_⟩
  · -- Extend `y` by zero on the other parts.
    suffices hx : (comaximalEquiv hC hCS hSC).symm (Pi.single i y) = 0 by
      simpa using congrArg (restrict R (hCS i)) hx
    refine h _ ((restrict_eq_zero_iff_forall_inter hC (hTS.trans hSC) hTS).2 fun j ↦ ?_)
    rw [← restrict_restrict Set.inter_subset_right (hCS j), restrict_comaximalEquiv_symm]
    rcases eq_or_ne j i with rfl | hj
    · rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hj, map_zero]
  · refine EquivLike.injective (comaximalEquiv hC hCS hSC) (funext fun i ↦ ?_)
    rw [comaximalEquiv_apply, map_zero, Pi.zero_apply]
    refine h i _ ?_
    rw [restrict_restrict, (restrict_eq_zero_iff_forall_inter hC (hTS.trans hSC) hTS).1 hx i]

/-- Let the sets `C i` cover `S ⊇ C i` with coprime cyclotomic polynomials across parts. Over a
nonzero ring, restriction from `S` to a set `T` missing a part with a positive order is not
injective. -/
theorem restrict_not_injective_of_disjoint_of_mem [Nontrivial R]
    (hC : ∀ i j, i ≠ j → ∀ m ∈ C i, ∀ n ∈ C j, IsCoprime (cyclotomic m R) (cyclotomic n R))
    (hCS : ∀ i, C i ⊆ S) (hSC : S ⊆ ⋃ i, C i) (hTS : T ⊆ S) {i : ι} (hTi : Disjoint T (C i))
    {m : ℕ} (hm : m ∈ C i) (hm0 : 0 < m) : ¬Function.Injective (restrict R hTS) := fun h ↦ by
  have := nontrivial_of_pos (R := R) hm hm0
  have := subsingleton_of_subset_zero (R := R) (hTi.inter_eq.subset.trans (Set.empty_subset _))
  exact not_subsingleton _
    ((restrict_injective_iff_forall_inter hC hCS hSC hTS).1 h i).subsingleton

/-- Let connected sets of orders `C i` cover `S ⊇ C i` with coprime cyclotomic polynomials across
parts. Over a nonzero ring, restriction from `S` to `T` is injective exactly when `T` meets every
part with a positive order. -/
theorem restrict_injective_iff_forall_inter_nonempty_of_isCycloAdjConnected [Nontrivial R]
    (hC : ∀ i j, i ≠ j → ∀ m ∈ C i, ∀ n ∈ C j, IsCoprime (cyclotomic m R) (cyclotomic n R))
    (hCS : ∀ i, C i ⊆ S) (hSC : S ⊆ ⋃ i, C i) (hTS : T ⊆ S)
    (hconn : ∀ i, IsCycloAdjConnected R (C i)) :
    Function.Injective (restrict R hTS) ↔ ∀ i, ∀ m ∈ C i, 0 < m → (T ∩ C i).Nonempty := by
  refine ⟨fun h i m hm hm0 ↦ ?_, fun h ↦ ?_⟩
  · contrapose! h
    exact restrict_not_injective_of_disjoint_of_mem hC hCS hSC hTS
      (Set.disjoint_iff_inter_eq_empty.2 h) hm hm0
  refine (restrict_injective_iff_forall_inter hC hCS hSC hTS).2 fun i ↦ ?_
  by_cases hi : C i ⊆ {0}
  · have := subsingleton_of_subset_zero (R := R) hi
    exact Function.injective_of_subsingleton _
  · obtain ⟨m, hm, hm0⟩ := Set.not_subset.1 hi
    exact restrict_injective_of_isCycloAdjConnected (hconn i) (h i m hm (Nat.pos_of_ne_zero hm0)) _

/-! ### The converse of Habiro's injectivity theorem -/

/-- **Converse of Habiro's injectivity theorem.** Let `R` be a nonzero ring that is `p`-adically
separated for every prime `p` that is not a unit of `R`, for instance a Noetherian domain.
Restriction from `S` to `T` is injective exactly when every positive order of `S` is joined to an
order of `T` by a chain of adjacent orders inside `S`. -/
theorem restrict_injective_iff_chain [Nontrivial R]
    (hR : ∀ p : ℕ, p.Prime → ¬IsUnit (p : R) → IsHausdorff (Ideal.span {(p : R)}) R)
    (hTS : T ⊆ S) :
    Function.Injective (restrict R hTS) ↔ ∀ n ∈ S, 0 < n →
      ∃ m ∈ T, ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ CycloAdjacent R a b) m n := by
  rw [restrict_injective_iff_forall_inter_nonempty_of_isCycloAdjConnected
    (pairwise_isCoprime_cyclotomic_cycloComaximalClass R S) cycloComaximalClass_subset
    (iUnion_cycloComaximalClass R S).superset hTS (isCycloAdjConnected_cycloComaximalClass hR)]
  refine ⟨fun h n hn hn0 ↦ ?_, fun h c n hn hn0 ↦ ?_⟩
  · obtain ⟨m, hmT, hm⟩ := h _ n (mem_cycloComaximalClass_mk hn) hn0
    obtain ⟨hmS, hm⟩ := mem_cycloComaximalClass.1 hm
    exact ⟨m, hmT, (cycloComaximalSetoid_iff_reflTransGen hR).1 (Quotient.exact hm)⟩
  · obtain ⟨hnS, rfl⟩ := mem_cycloComaximalClass.1 hn
    obtain ⟨m, hmT, hm⟩ := h n hnS hn0
    exact ⟨m, hmT, mem_cycloComaximalClass.2 ⟨hTS hmT, Quotient.sound
      (cycloComaximalSetoid_of_reflTransGen hm)⟩⟩

/-- Over a Noetherian domain, restriction from `S` to `T` is injective exactly when every positive
order of `S` is joined to an order of `T` by a chain of adjacent orders inside `S`. -/
theorem restrict_injective_iff_chain_of_isNoetherianRing [IsDomain R] [IsNoetherianRing R]
    (hTS : T ⊆ S) :
    Function.Injective (restrict R hTS) ↔ ∀ n ∈ S, 0 < n →
      ∃ m ∈ T, ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ CycloAdjacent R a b) m n :=
  restrict_injective_iff_chain (fun _ _ ↦ isHausdorff_span_singleton_iff_not_isUnit.2) hTS

/-! ### Domains have connected sets of orders -/

/-- If `R` is not separated for the ideal generated by `x`, then some `r ≠ 0` in `R` has all its
multiples in `R[1/x]` in the image of `R`: take `r` divisible by all powers of `x`. -/
private theorem exists_ne_zero_forall_algebraMap_mul_mem_range {x : R}
    (hx : ¬IsHausdorff (Ideal.span {x}) R) :
    ∃ r : R, r ≠ 0 ∧ ∀ c : Localization.Away x,
      algebraMap R (Localization.Away x) r * c ∈ (algebraMap R (Localization.Away x)).range := by
  obtain ⟨r, hr, hr0⟩ : ∃ r : R, (∀ k : ℕ, x ^ k ∣ r) ∧ r ≠ 0 := by
    simpa [isHausdorff_iff, SModEq.zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      using hx
  refine ⟨r, hr0, fun c ↦ ?_⟩
  obtain ⟨a, ⟨_, k, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers x) c
  obtain ⟨s, hs⟩ := hr k
  refine ⟨s * a, ?_⟩
  rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.eq_mk'_iff_mul_eq, ← map_mul, hs]
  congr 1
  ring

/-- If `R[q]^S` is a domain, so is `R`, which embeds in it. -/
theorem isDomain_of_isDomain_cycloCompletion (S : Set ℕ) [IsDomain (CycloCompletion R S)] :
    IsDomain R :=
  Function.Injective.isDomain (algebraMap R (CycloCompletion R S)) fun a b hab ↦
    C_injective <| fromPoly_injective_of_nontrivial (S := S) <| by rw [fromPoly_C, fromPoly_C, hab]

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
  obtain ⟨r, hr0, hr⟩ := exists_ne_zero_forall_algebraMap_mul_mem_range hp
  let R' := Localization.Away (p : R)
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
    obtain ⟨x, hx⟩ := algebraMap_mul_mem_range_map hr (e (k.factorization p))
    refine ⟨x, ?_, hx⟩
    rintro rfl
    have h := congrArg (restrict R' (hCS (k.factorization p))) hx
    rw [map_zero, map_zero, map_mul, AlgHom.commutes, restrict_comaximalEquiv_symm,
      Pi.single_eq_same, mul_one, ← fromPoly_C] at h
    have hkC : k ∈ C (k.factorization p) := ⟨hk, rfl⟩
    exact hr0 (hinj (C_injective (fromPoly_injective hkC hk0 (by rw [← h]; simp))))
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
  · -- If `k` and `l` are not adjacent, `R` is not separated at a prime dividing one of `k / l` and
    -- `l / k`.
    rcases eq_or_ne k l with rfl | hne
    · exact cycloAdjacent_refl k
    by_contra hadj
    rw [isCoprime_cyclotomic_iff_isUnit_cycloAdjIndex (hne.ne_or_ne 0)] at hkl
    rw [cycloAdjacent_iff_isHausdorff (R := R)] at hadj
    rcases cycloAdjIndex_eq_zero_or_eq_one_or_prime k l with h | h | h
    · exact hne (cycloAdjIndex_eq_zero_iff.1 h)
    · simp [h] at hkl
    obtain ⟨-, a, ha, hratio⟩ := (cycloAdjIndex_eq_iff_of_prime h).1 rfl
    refine not_isDomain_of_not_isHausdorff_of_factorization_ne hadj hk (hpos hk) hl (hpos hl) ?_ ‹_›
    generalize cycloAdjIndex k l = p at h hratio
    rcases hratio with rfl | rfl
    · simp [Nat.factorization_mul (hpos hl).ne' (pow_ne_zero a h.ne_zero), h.factorization_self,
        ha.ne']
    · simp [Nat.factorization_mul (hpos hk).ne' (pow_ne_zero a h.ne_zero), h.factorization_self,
        ha.ne']
  · by_contra hmn
    exact not_isDomain_of_comaximal (pairwise_isCoprime_cyclotomic_cycloComaximalClass R S)
      cycloComaximalClass_subset (iUnion_cycloComaximalClass R S).superset
      (fun h ↦ hmn (Quotient.exact h)) (mem_cycloComaximalClass_mk hm) (hpos hm)
      (mem_cycloComaximalClass_mk hn) (hpos hn) ‹_›

end TauCeti.CycloCompletion
