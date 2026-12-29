/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Comaximal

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

## Main results

* `TauCeti.CycloCompletion.restrict_eq_zero_iff_forall_inter`: an element vanishes on `T` exactly
  when it vanishes on every `T ∩ C i`.
* `TauCeti.CycloCompletion.restrict_injective_iff_forall_inter`: restriction to `T` is injective
  exactly when restriction from `C i` to `T ∩ C i` is injective for every `i`.
* `TauCeti.CycloCompletion.restrict_not_injective_of_disjoint_of_mem`: over a nonzero ring,
  restriction to a set that misses a part with a positive order is not injective.
* `TauCeti.CycloCompletion.restrict_injective_iff_forall_inter_nonempty_of_isCycloAdjConnected`:
  over a nonzero ring, for connected parts, restriction to `T` is injective exactly when `T` meets
  every part with a positive order.
* `TauCeti.CycloCompletion.restrict_injective_iff_chain`,
  `TauCeti.CycloCompletion.restrict_injective_iff_chain_of_isNoetherianRing`: the converse of
  Habiro's injectivity theorem.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, Theorem 4.1, p. 1135, for the injectivity along chains, and §7.5,
  pp. 1145–1146, for the decomposition of cyclotomic completions.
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

end TauCeti.CycloCompletion
