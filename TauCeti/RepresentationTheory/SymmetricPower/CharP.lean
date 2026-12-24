/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import TauCeti.RepresentationTheory.CoeffTwist.Charpoly
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Semisimplification
public import TauCeti.RepresentationTheory.SymmetricPower
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.LinearAlgebra.Charpoly.Finrank.Two
import TauCeti.LinearAlgebra.Charpoly.TensorProduct
import TauCeti.LinearAlgebra.SymmetricPower.Charpoly
import TauCeti.RepresentationTheory.BrauerNesbitt
import TauCeti.RepresentationTheory.Semisimple

/-!
# Symmetric powers of a two-dimensional representation in characteristic `p`

Let `k` be a perfect field of characteristic `p`, `ρ` a representation of a group `G` on a
two-dimensional `k`-vector space `V`, and `0 < r < p`. Modulo `p` the symmetric power
`Sym^{p+r-1} V` breaks into two blocks: up to semisimplification it is the direct sum of
`det^r ⊗ Sym^{p-r-1} V` and `Frob V ⊗ Sym^{r-1} V`, where `Frob V` is the twist of `V` by the
Frobenius automorphism of `k` (`Representation.coeffTwist (frobeniusEquiv k p) ρ`), on which `g`
acts through the matrix of `ρ g` with every entry raised to the `p`-th power. For instance, for
`r = 1` the semisimplification of `Sym^p V` is that of `det ⊗ Sym^{p-2} V` plus `Frob V`.

Applied to the reduction modulo `p` of a two-dimensional Galois representation, this is the shape
of the residual representation of its `(p + r - 1)`-st symmetric power used in the inductive proof
of symmetric power functoriality, where automorphic lifts of the two blocks are combined into one
of `Sym^{p+r-1}`.

The proof compares characteristic polynomials, which determine semisimplifications by
Brauer–Nesbitt (`Representation.nonempty_equiv_of_charpoly_eq_of_isSemisimpleRepresentation`).
If `ρ g` has eigenvalues `α, β` in an algebraic closure of `k`, then `Sym^n` has the eigenvalues
`α^{n-j} β^j`, `0 ≤ j ≤ n` (`LinearMap.map_charpoly_symmetricPower_map`), `Frob V` has `α^p, β^p`
(`Representation.charpoly_coeffTwist_apply`) and `det^r` is `(αβ)^r`. So the exponents of `β` on
`Sym^{p+r-1} V` split as `[0, r) ∪ [r, p) ∪ [p, p + r)`: the middle range is
`det^r ⊗ Sym^{p-r-1} V`, and the outer ranges are `α^p ⊗ Sym^{r-1} V` and `β^p ⊗ Sym^{r-1} V`.
The identity holds at every `g`, whether or not `ρ g` is semisimple, so no hypothesis on `G` is
needed. The natural submodule `Frob V ⊗ Sym^{r-1} V → Sym^{p+r-1} V`, `v ⊗ m ↦ v^p m`, with
quotient `det^r ⊗ Sym^{p-r-1} V`, realises the decomposition by an exact sequence, which in
general does not split; it is not constructed here.

## Main results

* `Representation.charpoly_symmetricPower_add_sub_one_apply`: at every `g`, the characteristic
  polynomial of `Sym^{p+r-1} ρ` is the product of those of `det^r ⊗ Sym^{p-r-1} ρ` and of
  `Frob ρ ⊗ Sym^{r-1} ρ`.
* `Representation.nonempty_equiv_semisimplification_symmetricPower_add_sub_one`:
  `(Sym^{p+r-1} V)^ss ≅ (det^r ⊗ Sym^{p-r-1} V)^ss ⊕ (Frob V ⊗ Sym^{r-1} V)^ss`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., Mathematical Surveys and
  Monographs 107, AMS (2003), II.2.16, for the submodule `Frob V ⊗ Sym^{r-1} V` of
  `Sym^{p+r-1} V` and its quotient.
* J. A. Thorne, *A p-adic approach to the existence of level-raising congruences*, Proc. Lond.
  Math. Soc. 128 (2024), proof of Proposition 7.4, for the two residual blocks of the
  `(p + r - 1)`-st symmetric power of a residual Galois representation.
-/

public section

open Module Polynomial
open scoped TensorProduct

namespace Representation

-- `k : Type`, as `Representation.symmetricPower` requires its ring of scalars in `Type`.
variable {k : Type} {G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

/-- The eigenvalues `α^{p+r-1-j} β^j` of `Sym^{p+r-1}` sorted by the exponent `j` of `β`:
`j < r` and `j ≥ p` give `α^p` and `β^p` times those of `Sym^{r-1}`, and `r ≤ j < p` gives
`(αβ)^r` times those of `Sym^{p-r-1}`. -/
private theorem prod_X_sub_C_pow_mul_pow_add_sub_one {Ω : Type*} [Field Ω] (α β : Ω) {p r : ℕ}
    (hr : 0 < r) (hrp : r < p) :
    ∏ j ∈ Finset.range (p + r - 1 + 1), (X - C (α ^ (p + r - 1 - j) * β ^ j)) =
      (∏ j ∈ Finset.range (p - r - 1 + 1),
          (X - C ((α * β) ^ r * (α ^ (p - r - 1 - j) * β ^ j)))) *
        ((∏ j ∈ Finset.range (r - 1 + 1), (X - C (α ^ p * (α ^ (r - 1 - j) * β ^ j)))) *
          ∏ j ∈ Finset.range (r - 1 + 1), (X - C (β ^ p * (α ^ (r - 1 - j) * β ^ j)))) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = r + q + 1 := ⟨p - r - 1, by omega⟩
  -- Rewrite the number `p + r` of factors on the left as `r + (q + 1) + r`, so that
  -- `Finset.prod_range_add` splits it into the blocks `j < r`, `r ≤ j < p` and `p ≤ j`, and
  -- simplify the ranges on the right to `q + 1` and `r`.
  rw [show r + q + 1 + r - 1 + 1 = r + (q + 1) + r by omega, Finset.prod_range_add,
    Finset.prod_range_add, show r + q + 1 - r - 1 + 1 = q + 1 by omega,
    show r - 1 + 1 = r by omega]
  have h₁ : ∏ j ∈ Finset.range r, (X - C (α ^ (r + q + 1 + r - 1 - j) * β ^ j)) =
      ∏ j ∈ Finset.range r, (X - C (α ^ (r + q + 1) * (α ^ (r - 1 - j) * β ^ j))) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    -- For `j < r` the exponent of `α` is `p + (r - 1 - j)`, so `α ^ p` factors out.
    rw [show r + q + 1 + r - 1 - j = r + q + 1 + (r - 1 - j) by grind, pow_add,
      mul_assoc]
  have h₂ : ∏ j ∈ Finset.range (q + 1),
        (X - C (α ^ (r + q + 1 + r - 1 - (r + j)) * β ^ (r + j))) =
      ∏ j ∈ Finset.range (q + 1),
        (X - C ((α * β) ^ r * (α ^ (r + q + 1 - r - 1 - j) * β ^ j))) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    -- At `r + j` the exponent of `α` is `r + (p - r - 1 - j)`, so `(α * β) ^ r` factors out.
    rw [show r + q + 1 + r - 1 - (r + j) = r + (r + q + 1 - r - 1 - j) by
      grind, pow_add, pow_add, mul_pow]
    congr 2
    ring
  have h₃ : ∏ j ∈ Finset.range r,
        (X - C (α ^ (r + q + 1 + r - 1 - (r + (q + 1) + j)) * β ^ (r + (q + 1) + j))) =
      ∏ j ∈ Finset.range r, (X - C (β ^ (r + q + 1) * (α ^ (r - 1 - j) * β ^ j))) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    -- At `p + j` the exponents are `r - 1 - j` for `α` and `p + j` for `β`, so `β ^ p` factors
    -- out.
    rw [show r + q + 1 + r - 1 - (r + (q + 1) + j) = r - 1 - j by omega,
      show r + (q + 1) + j = r + q + 1 + j by omega, pow_add]
    congr 2
    ring
  rw [h₁, h₂, h₃]
  ring

variable {p : ℕ} [ExpChar k p] [PerfectRing k p] (ρ : Representation k G V)

/-- **The characteristic polynomial of `Sym^{p+r-1}` modulo `p`.** Let `ρ` be a representation of a
group on a two-dimensional vector space over a perfect field `k` of characteristic `p`, and
`0 < r < p`. At every `g`, the characteristic polynomial of `Sym^{p+r-1} ρ` is the product of
those of `det^r ⊗ Sym^{p-r-1} ρ` and of `Frob ρ ⊗ Sym^{r-1} ρ`, where `Frob ρ` is the twist of `ρ`
by the Frobenius automorphism of `k`. -/
theorem charpoly_symmetricPower_add_sub_one_apply (hV : finrank k V = 2) {r : ℕ} (hr : 0 < r)
    (hrp : r < p) (g : G) :
    (ρ.symmetricPower (p + r - 1) g).charpoly =
      ((ofLinearCharacter (ρ.detChar ^ r)).tprod (ρ.symmetricPower (p - r - 1)) g).charpoly *
        ((ρ.coeffTwist (frobeniusEquiv k p)).tprod (ρ.symmetricPower (r - 1)) g).charpoly := by
  let Ω := AlgebraicClosure k
  have : ExpChar Ω p := expChar_of_injective_algebraMap (algebraMap k Ω).injective p
  obtain ⟨α, β, hαβ, hdet, -⟩ := (ρ g).exists_map_charpoly_eq_mul_of_finrank_eq_two Ω hV
  have hsym (n : ℕ) : ((ρ.symmetricPower n) g).charpoly.map (algebraMap k Ω) =
      ∏ j ∈ Finset.range (n + 1), (X - C (α ^ (n - j) * β ^ j)) := by
    rw [symmetricPower_apply]
    exact (ρ g).map_charpoly_symmetricPower_map hV hαβ n
  have hchar : ((ofLinearCharacter (ρ.detChar ^ r)) g).charpoly.aroots Ω = {(α * β) ^ r} := by
    rw [charpoly_ofLinearCharacter_apply, aroots_X_sub_C, MonoidHom.pow_apply,
      Units.val_pow_eq_pow_val, map_pow, coe_detChar_apply, hdet]
  have hfrob : ((ρ.coeffTwist (frobeniusEquiv k p)) g).charpoly.aroots Ω =
      {α ^ p} + {β ^ p} := by
    have hcomm : (algebraMap k Ω).comp (frobeniusEquiv k p : k →+* k) =
        (frobenius Ω p).comp (algebraMap k Ω) := by
      ext x
      simp [frobenius_def]
    rw [charpoly_coeffTwist_apply, aroots_def, Polynomial.map_map, hcomm, ← Polynomial.map_map,
      hαβ, Polynomial.map_mul]
    simp only [Polynomial.map_sub, map_X, map_C, frobenius_def]
    rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C,
      roots_X_sub_C]
  refine map_injective (algebraMap k Ω) (algebraMap k Ω).injective ?_
  rw [hsym, Polynomial.map_mul, tprod_apply, tprod_apply,
    LinearMap.map_charpoly_tensorProduct_eq_prod (IsAlgClosed.splits _) (hsym _),
    LinearMap.map_charpoly_tensorProduct_eq_prod (IsAlgClosed.splits _) (hsym _), hchar, hfrob]
  simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_singleton, Multiset.prod_singleton]
  exact prod_X_sub_C_pow_mul_pow_add_sub_one α β hr hrp

/-- **Symmetric powers modulo `p` break into two blocks.** Let `ρ` be a representation of a group
on a two-dimensional vector space `V` over a perfect field `k` of characteristic `p`, and
`0 < r < p`. Then `(Sym^{p+r-1} V)^ss ≅ (det^r ⊗ Sym^{p-r-1} V)^ss ⊕ (Frob V ⊗ Sym^{r-1} V)^ss`,
where `Frob V` is the twist of `V` by the Frobenius automorphism of `k`. -/
theorem nonempty_equiv_semisimplification_symmetricPower_add_sub_one (hV : finrank k V = 2)
    {r : ℕ} (hr : 0 < r) (hrp : r < p) :
    Nonempty ((ρ.symmetricPower (p + r - 1)).semisimplification.Equiv
      (((ofLinearCharacter (ρ.detChar ^ r)).tprod
          (ρ.symmetricPower (p - r - 1))).semisimplification.prod
        ((ρ.coeffTwist (frobeniusEquiv k p)).tprod
          (ρ.symmetricPower (r - 1))).semisimplification)) :=
  nonempty_equiv_of_charpoly_eq_of_isSemisimpleRepresentation _ _ fun g => by
    rw [charpoly_semisimplification_apply, charpoly_prod_apply, charpoly_semisimplification_apply,
      charpoly_semisimplification_apply, ρ.charpoly_symmetricPower_add_sub_one_apply hV hr hrp]

end Representation
