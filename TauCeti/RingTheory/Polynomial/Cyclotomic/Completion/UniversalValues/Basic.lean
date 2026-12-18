/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Restrict.Localization

/-!
# Surjectivity and non-injectivity of the universal values

The universal values of Habiro's cyclotomic completion `R[q]^S` at a set of orders `T ⊆ S` are the
residues modulo the cyclotomic polynomials `Φ_n`, `n ∈ T`
(`TauCeti.CycloCompletion.universalValues`). They take values in `∏_{n ∈ T} R[q]/(Φ_n)`.

Suppose the cyclotomic polynomial of every order of `T` is coprime to those of the other orders
of `S`. Then the universal values at `T` are surjective. They factor through the restriction to
`T`, the decomposition of `R[q]^T` into its single orders, and the residues of the single-order
completions. The restriction is surjective (`TauCeti.CycloCompletion.restrict_surjective`), the
decomposition is an isomorphism (`TauCeti.CycloCompletion.piSingletonEquiv`), and the residues are
surjective (`TauCeti.PolyFamilyLimit.proj_surjective`).

Suppose instead that `S` contains a positive order `n` whose cyclotomic polynomial is coprime to
those of the other orders of `S`. Over a nontrivial ring, the universal values then do not
determine the elements of `R[q]^S`. Let `e_n` be the restriction projector of `{n}`
(`TauCeti.CycloCompletion.restrictProjector`), which restricts to `1` on `{n}` and to `0` on
`S \ {n}`. Then `Φ_n e_n` is nonzero, with all universal values `0`. Modulo `Φ_n` the factor `Φ_n`
vanishes, and modulo `Φ_m`, `m ≠ n`, the factor `e_n` does. The restriction of `Φ_n e_n` to `{n}` is
the image of `Φ_n ≠ 0`.

When every order of `S` is a unit of `R`, both coprimality hypotheses hold
(`TauCeti.isCoprime_cyclotomic_of_ne_of_isUnit_of_isUnit`).

Over a nontrivial ring, the universal values at a finite set of orders `T ⊆ S` never determine the
elements of `R[q]^S` when `S` contains a positive order, without any coprimality hypothesis: the
nonzero polynomial `∏_{m ∈ T} Φ_m` has universal values `0`.

## Main results

* `TauCeti.CycloCompletion.universalValues_surjective`: the universal values at `T ⊆ S` are
  surjective when the cyclotomic polynomial of every order of `T` is coprime to those of the other
  orders of `S`.
* `TauCeti.CycloCompletion.universalValues_cyclotomic_mul_restrictProjector_eq_zero`,
  `TauCeti.CycloCompletion.cyclotomic_mul_restrictProjector_ne_zero`: all universal values of
  `Φ_n e_n` are `0`, and over a nontrivial ring `Φ_n e_n ≠ 0` for positive `n`.
* `TauCeti.CycloCompletion.universalValues_not_injective`: over a nontrivial ring, the universal
  values are not injective when `S` contains a positive order whose cyclotomic polynomial is coprime
  to those of the other orders of `S`.
* `TauCeti.CycloCompletion.universalValues_not_injective_of_finite`: over a nontrivial ring, the
  universal values at a finite set of orders are not injective when `S` contains a positive order.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, §7.5, pp. 1145–1146.
-/

public section

open Polynomial

namespace TauCeti.CycloCompletion

open PolyFamilyLimit

variable {R : Type*} [CommRing R] {S T : Set ℕ}

/-- If the cyclotomic polynomial of every order of `T ⊆ S` is coprime to those of the other orders
of `S`, every family of residues modulo the `Φ_n`, `n ∈ T`, is the family of universal values at
`T` of an element of `R[q]^S`. -/
theorem universalValues_surjective (hTS : T ⊆ S)
    (hT : ∀ n ∈ T, ∀ m ∈ S, n ≠ m → IsCoprime (cyclotomic n R) (cyclotomic m R)) :
    Function.Surjective (universalValues R hTS) := by
  have hT' : T.Pairwise fun m n ↦ IsCoprime (cyclotomic m R) (cyclotomic n R) :=
    fun m hm n hn ↦ hT m hm n (hTS hn)
  -- The universal values are the restriction to `T`, followed by the decomposition of `R[q]^T`
  -- into its single orders and the residues of the single-order completions.
  have h : ⇑(universalValues R hTS) = Pi.map (fun n : T ↦
      proj (⟨cyclotomic n R, cyclotomic_mem_cycloIndex rfl⟩ : cycloIndex R {(n : ℕ)})) ∘
        piSingletonEquiv hT' ∘ restrict R hTS := by
    funext x n
    rw [universalValues_apply_eq_proj_restrict, Function.comp_apply, Function.comp_apply,
      Pi.map_apply, piSingletonEquiv_apply, restrict_restrict]
  rw [h]
  exact (Function.Surjective.piMap fun _ ↦ proj_surjective _).comp
    ((piSingletonEquiv hT').surjective.comp (restrict_surjective hTS
      fun m hm n hn ↦ hT m hm n hn.1 (ne_of_mem_of_not_mem hm hn.2)))

/-- Let `e_n` be the restriction projector of a single order `n ∈ S` whose cyclotomic polynomial is
coprime to those of the other orders of `S`, restricting to `1` on `{n}` and to `0` on `S \ {n}`.
All universal values of `Φ_n e_n` are `0`. -/
theorem universalValues_cyclotomic_mul_restrictProjector_eq_zero (hTS : T ⊆ S) {n : ℕ}
    (hn : n ∈ S)
    (h : ∀ m ∈ ({n} : Set ℕ), ∀ k ∈ S \ {n}, IsCoprime (cyclotomic m R) (cyclotomic k R)) :
    universalValues R hTS
      (fromPoly R S (cyclotomic n R) * restrictProjector (Set.singleton_subset_iff.2 hn) h) =
        0 := by
  ext ⟨m, hm⟩ : 1
  rw [universalValues_apply_eq_proj_restrict, Pi.zero_apply, map_mul, map_mul, restrict_fromPoly,
    proj_fromPoly]
  rcases eq_or_ne m n with rfl | hmn
  · -- Modulo `Φ_n`, the factor `Φ_n` vanishes.
    exact mul_eq_zero_of_left AdjoinRoot.mk_self _
  · -- Modulo `Φ_m` for `m ≠ n`, the projector vanishes, as its restriction to `S \ {n}` does.
    rw [← restrict_restrict (Set.singleton_subset_iff.2
      (Set.mem_sdiff_of_mem (hTS hm) (Set.notMem_singleton_iff.2 hmn)))
      Set.sdiff_subset, restrict_sdiff_restrictProjector, map_zero, map_zero, mul_zero]

/-- Over a nontrivial ring, let `e_n` be the restriction projector of a positive order `n ∈ S`
whose cyclotomic polynomial is coprime to those of the other orders of `S`, restricting to `1` on
`{n}` and to `0` on `S \ {n}`. Then `Φ_n e_n` is nonzero: its restriction to `{n}` is the image of
`Φ_n`. -/
theorem cyclotomic_mul_restrictProjector_ne_zero [Nontrivial R] {n : ℕ} (hn : n ∈ S) (hn0 : 0 < n)
    (h : ∀ m ∈ ({n} : Set ℕ), ∀ k ∈ S \ {n}, IsCoprime (cyclotomic m R) (cyclotomic k R)) :
    fromPoly R S (cyclotomic n R) * restrictProjector (Set.singleton_subset_iff.2 hn) h ≠ 0 := by
  intro hx
  have h0 : fromPoly R {n} (cyclotomic n R) = fromPoly R {n} 0 := by
    simpa using congrArg (restrict R (Set.singleton_subset_iff.2 hn)) hx
  exact cyclotomic_ne_zero n R (fromPoly_injective (Set.mem_singleton n) hn0 h0)

/-- Over a nontrivial ring, if `S` contains a positive order `n` whose cyclotomic polynomial is
coprime to those of the other orders of `S`, the universal values at any `T ⊆ S` do not determine
the elements of `R[q]^S`. For the restriction projector `e_n` of `{n}`, `Φ_n e_n` is nonzero, with
all universal values `0`. -/
theorem universalValues_not_injective [Nontrivial R] (hTS : T ⊆ S) {n : ℕ} (hn : n ∈ S)
    (hn0 : 0 < n) (hcop : ∀ m ∈ S, m ≠ n → IsCoprime (cyclotomic n R) (cyclotomic m R)) :
    ¬Function.Injective (universalValues R hTS) := fun hinj ↦ by
  have h : ∀ m ∈ ({n} : Set ℕ), ∀ k ∈ S \ {n}, IsCoprime (cyclotomic m R) (cyclotomic k R) :=
    fun m hm k hk ↦ (Set.mem_singleton_iff.1 hm) ▸ hcop k hk.1 hk.2
  refine cyclotomic_mul_restrictProjector_ne_zero hn hn0 h (hinj ?_)
  rw [universalValues_cyclotomic_mul_restrictProjector_eq_zero hTS hn h, map_zero]

/-- Over a nonzero ring, finitely many orders never determine an element: if `S` contains a
positive order and `T ⊆ S` is finite, the universal values at `T` are not injective on `R[q]^S`. -/
theorem universalValues_not_injective_of_finite [Nontrivial R] (hTS : T ⊆ S) (hT : T.Finite)
    {n : ℕ} (hn : n ∈ S) (hn0 : 0 < n) : ¬Function.Injective (universalValues R hTS) := by
  -- The nonzero polynomial `∏_{m ∈ T} Φ_m` has universal values `0` at `T`.
  intro h
  refine (monic_prod_of_monic hT.toFinset _ fun m _ ↦ cyclotomic.monic m R).ne_zero
    (fromPoly_injective hn hn0 (h (funext fun m ↦ ?_)))
  rw [map_zero, map_zero, Pi.zero_apply, universalValues_apply, proj_fromPoly,
    AdjoinRoot.mk_eq_zero]
  exact Finset.dvd_prod_of_mem _ (hT.mem_toFinset.2 m.property)

end TauCeti.CycloCompletion
