/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.FieldTheory.Finite.Frobenius
import TauCeti.NumberTheory.Multiquadratic.Galois.Group
import TauCeti.NumberTheory.Multiquadratic.Prime.GaloisGroup
import TauCeti.NumberTheory.Multiquadratic.Prime.Radicands

/-!
# Swinnerton-Dyer polynomials

The Swinnerton-Dyer polynomials `S_k ∈ ℤ[X]` are defined by `S₀ = X` and
`S_{k+1}(x) = Res_y(y² - p_k, S_k(x + y))`, where `p₀ = 2, p₁ = 3, …` are the primes. Over `ℝ`,
`S_k = ∏_ε (X + ∑_{i<k} εᵢ √pᵢ)` over the `2^k` sign patterns `ε`. The polynomial `S_k` is
irreducible over `ℚ` of degree `2^k`, yet modulo every prime all its irreducible factors have
degree at most `2`. They show that the number of subsets of modular factors tested by the
Zassenhaus factorization algorithm can be exponential in the degree.

## Main definitions

* `Polynomial.swinnertonDyer`: the `k`-th Swinnerton-Dyer polynomial.

## Main results

* `Polynomial.map_swinnertonDyer_eq_prod`: over a commutative ring containing square roots `r i`
  of the first `k` primes, `S_k = ∏_ε (X + ∑_{i<k} εᵢ rᵢ)`.
* `Polynomial.map_swinnertonDyer_real`: the product form over `ℝ`.
* `Polynomial.swinnertonDyer_monic`, `Polynomial.natDegree_swinnertonDyer`: `S_k` is monic of
  degree `2^k`.
* `Polynomial.irreducible_map_swinnertonDyer_rat`: `S_k` is irreducible over `ℚ`.
* `Polynomial.natDegree_le_two_of_mem_normalizedFactors_swinnertonDyer`: modulo every prime, the
  irreducible factors of `S_k` have degree at most `2`.
* `Polynomial.two_pow_le_card_normalizedFactors_swinnertonDyer`: modulo every prime, `S_k` has
  at least `2^(k-1)` irreducible factors, counted with multiplicity.

## References

* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University
  Press, 2013, §15.3, p. 441.

## Provenance

Adapted from `POLY/FactorizationAlgorithms/Zassenhaus.lean` of B. Braams, `lean-POLY`
<https://github.com/bjbraams/lean-POLY>.
-/

public section

namespace Polynomial

open UniqueFactorizationMonoid

/-- The **Swinnerton-Dyer polynomials** `S_k ∈ ℤ[X]`: `S₀ = X` and
`S_{k+1}(x) = Res_y(y² - p_k, S_k(x + y))`, where `p_k = Nat.nth Nat.Prime k` is the `k`-th prime
counted from `p₀ = 2`. -/
noncomputable def swinnertonDyer : ℕ → ℤ[X]
  | 0 => X
  | k + 1 => resultant (X ^ 2 - C (C (Nat.nth Nat.Prime k : ℤ)))
      (((swinnertonDyer k).map (C : ℤ →+* ℤ[X])).comp (X + C X))

/-- `S₀ = X`. -/
@[simp]
theorem swinnertonDyer_zero : swinnertonDyer 0 = X := by
  rw [swinnertonDyer]

/-- The recursion `S_{k+1}(x) = Res_y(y² - p_k, S_k(x + y))`. -/
theorem swinnertonDyer_succ (k : ℕ) :
    swinnertonDyer (k + 1) = resultant (X ^ 2 - C (C (Nat.nth Nat.Prime k : ℤ)))
      (((swinnertonDyer k).map (C : ℤ →+* ℤ[X])).comp (X + C X)) := by
  rw [swinnertonDyer]

/-- **Product form of `S_k` over a commutative ring with square roots of the first `k` primes.**
If `r i ∈ E` satisfies `r i ^ 2 = p_i` for every `i < k`, then the image of `S_k` in `E[X]` is
`∏_ε (X + ∑_{i<k} εᵢ rᵢ)` over all sign patterns `ε : Fin k → ℤˣ`. -/
theorem map_swinnertonDyer_eq_prod {E : Type*} [CommRing E] (r : ℕ → E)
    (k : ℕ) (hr : ∀ i < k, r i ^ 2 = (Nat.nth Nat.Prime i : E)) :
    (swinnertonDyer k).map (Int.castRingHom E) =
      ∏ ε : Fin k → ℤˣ, (X + C (∑ i, ((ε i : ℤ) : E) * r i)) := by
  induction k with
  | zero => simp [swinnertonDyer_zero]
  | succ k ih =>
    nontriviality E
    specialize ih fun i hi ↦ hr i (Nat.lt_succ_of_lt hi)
    have hB : (((swinnertonDyer k).map C).comp (X + C X)).map (mapRingHom (Int.castRingHom E)) =
        (((swinnertonDyer k).map (Int.castRingHom E)).map C).comp (X + C X) := by
      rw [Polynomial.map_comp, Polynomial.map_map, Polynomial.map_map,
        Subsingleton.elim ((mapRingHom (Int.castRingHom E)).comp C) (C.comp (Int.castRingHom E)),
        Polynomial.map_add, map_X, map_C, coe_mapRingHom, map_X]
    have hA : (X ^ 2 - C (C (Nat.nth Nat.Prime k : ℤ)) : ℤ[X][X]).map
        (mapRingHom (Int.castRingHom E)) = (X - C (C (r k))) * (X + C (C (r k))) := by
      have : (X - C (C (r k))) * (X + C (C (r k))) = X ^ 2 - C (C (r k)) ^ 2 := by ring
      rw [this, ← C_pow, ← C_pow, hr k (Nat.lt_succ_self k), Polynomial.map_sub,
        Polynomial.map_pow, map_X, map_C, coe_mapRingHom, map_C, eq_intCast, Int.cast_natCast]
    have hdeg : (X - C (C (r k))).natDegree + (X + C (C (r k))).natDegree =
        (X ^ 2 - C (C (Nat.nth Nat.Prime k : ℤ)) : ℤ[X][X]).natDegree := by
      rw [natDegree_X_pow_sub_C, natDegree_X_sub_C, natDegree_X_add_C]
    have hev : ∀ c : E[X], eval c ((((swinnertonDyer k).map (Int.castRingHom E)).map C).comp
        (X + C X)) = ∏ ε : Fin k → ℤˣ, (X + C (∑ i, ((ε i : ℤ) : E) * r i) + c) := fun c ↦ by
      -- `comp.eq_1` reads `q.comp x` as `q.eval₂ C x`, the evaluation of `q.map C` at `x`.
      rw [eval_comp, eval_add, eval_X, eval_C, eval_map, ← comp.eq_1, ih, prod_comp]
      refine Finset.prod_congr rfl fun ε _ ↦ ?_
      rw [add_comp, X_comp, C_comp]
      ring
    rw [swinnertonDyer_succ, ← coe_mapRingHom, ← resultant_map_map, hA, ← hdeg,
      resultant_mul_left _ _ _ _ natDegree_map_le, natDegree_X_sub_C, natDegree_X_add_C,
      resultant_X_sub_C_left _ _ _ natDegree_map_le, resultant_X_add_C_left _ _ _ natDegree_map_le,
      hB, hev, hev]
    have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
    rw [← (Fin.snocEquiv fun _ ↦ ℤˣ).prod_comp, Fintype.prod_prod_type, huniv,
      Finset.prod_pair (by decide)]
    congr 1 <;> refine Finset.prod_congr rfl fun η _ ↦ ?_ <;>
      simp only [Fin.sum_univ_castSucc, Fin.snocEquiv_apply, Fin.snoc_castSucc, Fin.snoc_last,
        Fin.val_castSucc, Fin.val_last, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg,
        one_mul, neg_one_mul, C_add, C_neg, add_assoc]

/-- **Product form of `S_k` over `ℝ`**: `S_k = ∏_ε (X + ∑_{i<k} εᵢ √pᵢ)` over all sign patterns
`ε : Fin k → ℤˣ`, where `p₀ = 2, p₁ = 3, …` are the primes. -/
theorem map_swinnertonDyer_real (k : ℕ) :
    (swinnertonDyer k).map (Int.castRingHom ℝ) =
      ∏ ε : Fin k → ℤˣ, (X + C (∑ i, ((ε i : ℤ) : ℝ) * √(Nat.nth Nat.Prime i))) :=
  map_swinnertonDyer_eq_prod (fun i ↦ √(Nat.nth Nat.Prime i)) k
    (fun _ _ ↦ Real.sq_sqrt (Nat.cast_nonneg _))

/-- The Swinnerton-Dyer polynomials are monic. -/
theorem swinnertonDyer_monic (k : ℕ) : (swinnertonDyer k).Monic := by
  refine monic_of_injective (Int.castRingHom ℝ).injective_int ?_
  rw [map_swinnertonDyer_real]
  exact monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _

/-- The `k`-th Swinnerton-Dyer polynomial has degree `2 ^ k`. -/
theorem natDegree_swinnertonDyer (k : ℕ) : (swinnertonDyer k).natDegree = 2 ^ k := by
  rw [← natDegree_map_eq_of_injective (Int.castRingHom ℝ).injective_int, map_swinnertonDyer_real,
    natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _]
  simp only [natDegree_X_add_C, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_units_int, Fintype.card_fin, smul_eq_mul, mul_one]

/-- **The Swinnerton-Dyer polynomials are irreducible over `ℚ`.** The root `∑_{i<k} √pᵢ` has the
`2 ^ k` distinct conjugates under the Galois group `(ℤ/2)^k` of `ℚ(√p₀, …, √p_{k-1})`. -/
theorem irreducible_map_swinnertonDyer_rat (k : ℕ) :
    Irreducible ((swinnertonDyer k).map (Int.castRingHom ℚ)) := by
  classical
  set p : Fin k → ℕ := fun i ↦ Nat.nth Nat.Prime i
  have hinj : Function.Injective p := fun i j h ↦
    Fin.ext (Nat.nth_injective Nat.infinite_setOfPred_prime h)
  set root : Fin k → ℝ := fun i ↦ √(p i : ℝ)
  have hroot : ∀ i, root i ^ 2 = algebraMap ℚ ℝ (p i : ℚ) :=
    fun i ↦ TauCeti.Multiquadratic.sq_sqrt_natCast _
  set K := IntermediateField.adjoin ℚ (Set.range root)
  have : FiniteDimensional ℚ K := TauCeti.Multiquadratic.finiteDimensional_adjoin_range hroot
  set β : K := ∑ i, TauCeti.Multiquadratic.gen root i
  have hβ : (β : ℝ) = ∑ i, root i := by simp [β]
  have hint : IsIntegral ℚ β := Algebra.IsIntegral.isIntegral β
  have hdeg : 2 ^ k ≤ (minpoly ℚ β).natDegree := by
    have hcard := TauCeti.Multiquadratic.card_aut_adjoin_sqrt_primes p
      (fun i ↦ Nat.prime_nth_prime i) hinj
    rw [Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin] at hcard
    rw [← hcard]
    let f : (K ≃ₐ[ℚ] K) → (minpoly ℚ β).rootSet K := fun σ ↦ ⟨σ β, by
      rw [mem_rootSet]
      exact ⟨minpoly.ne_zero hint, by
        rw [aeval_algEquiv, AlgHom.comp_apply, minpoly.aeval, map_zero]⟩⟩
    have hf : Function.Injective f := fun σ τ h ↦ by
      have h' : σ β = τ β := congrArg Subtype.val h
      have := TauCeti.Multiquadratic.aut_eq_one_of_apply_sum_gen_eq hroot
        (fun _ ↦ Real.sqrt_nonneg _) (τ⁻¹ * σ)
        (by rw [AlgEquiv.mul_apply, h', AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply])
      exact (inv_mul_eq_one.mp this).symm
    exact (Nat.card_le_card_of_injective f hf).trans
      ((Nat.card_coe_set_eq _).trans_le (ncard_rootSet_le _ _))
  have hroot0 : aeval β ((swinnertonDyer k).map (Int.castRingHom ℚ)) = 0 := by
    apply Subtype.val_injective
    rw [IntermediateField.coe_zero, ← IntermediateField.algebraMap_apply, ← aeval_algebraMap_apply,
      IntermediateField.algebraMap_apply, hβ, aeval_def, eval₂_eq_eval_map, Polynomial.map_map,
      Subsingleton.elim ((algebraMap ℚ ℝ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℝ),
      map_swinnertonDyer_real, eval_prod]
    refine Finset.prod_eq_zero (i := fun _ ↦ -1) (Finset.mem_univ _) ?_
    rw [eval_add, eval_X, eval_C]
    simp [root, p]
  have hm : ((swinnertonDyer k).map (Int.castRingHom ℚ)).Monic := (swinnertonDyer_monic k).map _
  have heq : minpoly ℚ β = (swinnertonDyer k).map (Int.castRingHom ℚ) :=
    (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hm (minpoly.dvd ℚ β hroot0)
      (by rw [(swinnertonDyer_monic k).natDegree_map, natDegree_swinnertonDyer]; exact hdeg)).symm
  rw [← heq]
  exact minpoly.irreducible hint

/-- **Modulo every prime `p`, every irreducible factor of `S_k` has degree at most `2`**, because
`S_k` splits over the field with `p ^ 2` elements. -/
theorem natDegree_le_two_of_mem_normalizedFactors_swinnertonDyer {p : ℕ} [Fact p.Prime]
    (k : ℕ) {g : (ZMod p)[X]}
    (hg : g ∈ normalizedFactors ((swinnertonDyer k).map (Int.castRingHom (ZMod p)))) :
    g.natDegree ≤ 2 := by
  classical
  have hm : ((swinnertonDyer k).map (Int.castRingHom (ZMod p))).Monic :=
    (swinnertonDyer_monic k).map _
  obtain ⟨hirr, hgm, hgS⟩ := (Polynomial.mem_normalizedFactors_iff hm.ne_zero).1 hg
  let E := AlgebraicClosure (ZMod p)
  choose r hr using fun i ↦ IsAlgClosed.exists_pow_nat_eq (Nat.nth Nat.Prime i : E) two_pos
  have hmap : ((swinnertonDyer k).map (Int.castRingHom (ZMod p))).map (algebraMap (ZMod p) E) =
      (swinnertonDyer k).map (Int.castRingHom E) := by
    rw [Polynomial.map_map, Subsingleton.elim ((algebraMap (ZMod p) E).comp
      (Int.castRingHom (ZMod p))) (Int.castRingHom E)]
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root (g.map (algebraMap (ZMod p) E))
    (by rw [degree_map]; exact (degree_pos_of_irreducible hirr).ne')
  have hβ0 : eval β (∏ ε : Fin k → ℤˣ, (X + C (∑ i, ((ε i : ℤ) : E) * r i))) = 0 := by
    obtain ⟨q, hq⟩ := map_dvd (algebraMap (ZMod p) E) hgS
    rw [← map_swinnertonDyer_eq_prod r k (fun i _ ↦ hr i), ← hmap, hq, eval_mul,
      hβ.eq_zero, zero_mul]
  rw [eval_prod, Finset.prod_eq_zero_iff] at hβ0
  obtain ⟨ε, -, hε⟩ := hβ0
  rw [eval_add, eval_X, eval_C, add_eq_zero_iff_eq_neg] at hε
  have hfix : β ^ Nat.card (ZMod p) ^ 2 = β := by
    rw [hε, Nat.card_zmod, ← iterateFrobenius_def, map_neg, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    have h := TauCeti.FiniteField.pow_natCard_sq_eq_self_of_sq_eq_algebraMap (r := r i)
      (c := (Nat.nth Nat.Prime i : ZMod p)) (by rw [hr, map_natCast])
    rw [Nat.card_zmod] at h
    rw [map_mul, map_intCast, iterateFrobenius_def, h]
  have hgβ : g = minpoly (ZMod p) β :=
    minpoly.eq_of_irreducible_of_monic hirr (by rwa [aeval_def, eval₂_eq_eval_map]) hgm
  have hdvd : g ∣ X ^ Nat.card (ZMod p) ^ 2 - X := by
    rw [hgβ]
    exact minpoly.dvd _ _ (by rw [map_sub, map_pow, aeval_X, hfix, sub_self])
  exact Nat.le_of_dvd two_pos (hirr.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X hdvd)

/-- **Modulo every prime `p`, `S_k` has at least `2 ^ (k - 1)` irreducible factors**, counted
with multiplicity: its degree `2 ^ k` is a sum of factor degrees at most `2`. For `k = 0` the
bound is `2 ^ (0 - 1) = 1` in `ℕ`. -/
theorem two_pow_le_card_normalizedFactors_swinnertonDyer {p : ℕ} [Fact p.Prime] (k : ℕ) :
    2 ^ (k - 1) ≤
      (normalizedFactors ((swinnertonDyer k).map (Int.castRingHom (ZMod p)))).card := by
  classical
  have hm : ((swinnertonDyer k).map (Int.castRingHom (ZMod p))).Monic :=
    (swinnertonDyer_monic k).map _
  have hsum : 2 ^ k = ((normalizedFactors
      ((swinnertonDyer k).map (Int.castRingHom (ZMod p)))).map natDegree).sum := by
    rw [← natDegree_multiset_prod_of_monic _
        fun g hg ↦ ((Polynomial.mem_normalizedFactors_iff hm.ne_zero).1 hg).2.1,
      prod_normalizedFactors_eq hm.ne_zero, hm.normalize_eq_self,
      (swinnertonDyer_monic k).natDegree_map, natDegree_swinnertonDyer]
  have hle := Multiset.sum_map_le_sum_map _ (fun _ ↦ 2) fun g hg ↦
    natDegree_le_two_of_mem_normalizedFactors_swinnertonDyer (p := p) k hg
  rw [← hsum, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul] at hle
  cases k with
  | zero => simp only [pow_zero] at hle ⊢; omega
  | succ m => rw [pow_succ] at hle; simp only [Nat.add_sub_cancel]; omega

end Polynomial
