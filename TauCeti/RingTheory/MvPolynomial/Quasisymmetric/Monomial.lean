/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Composition
public import TauCeti.Combinatorics.Enumerative.Composition
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Basic
import TauCeti.Data.Finsupp.Single

/-!
# Monomial quasisymmetric polynomials

For a composition `α = (a_0, …, a_(k-1))` of `n` and a finite linearly ordered alphabet `σ`, the
*monomial quasisymmetric polynomial* `M_α` is the sum of the monomials
`x_(φ 0)^(a_0) ⋯ x_(φ (k-1))^(a_(k-1))` over the strictly increasing maps `φ : Fin k → σ`
(`TauCeti.monomialQuasisymmetric`). Its coefficient at an exponent vector `t` is `1` when `t`
is such a monomial and `0` otherwise (`TauCeti.coeff_monomialQuasisymmetric`); since such a
monomial determines its composition, the coefficient of `M_α` at the monomial of a composition
`β` is `1` if `α = β` and `0` otherwise (`TauCeti.coeff_sum_single_monomialQuasisymmetric`). It
is homogeneous of degree `n`, and it vanishes when `α` has more parts than `σ` has letters.

Discarding the letters outside the range of a strictly increasing map of alphabets `τ → σ` turns
`M_α` over `σ` into `M_α` over `τ` (`TauCeti.killCompl_monomialQuasisymmetric`). Two
consequences: `M_α` is quasisymmetric, and setting the last of `d + 1` variables to zero turns
`M_α` in `d + 1` variables into `M_α` in `d` variables, so that the `M_α` in the alphabets `Fin d`
form compatible families, the monomial quasisymmetric functions.

Repeating the letter `φ k` along the block `k` of `α` turns the strictly increasing maps `φ` into
the weakly increasing words `f : Fin n → σ` whose maximal constant runs are the blocks of `α`, so
`M_α` is also the sum of the monomials `x_(f 0) ⋯ x_(f (n-1))` of these words
(`TauCeti.monomialQuasisymmetric_eq_sum_prod_X`).

The `M_α` are the basic examples of quasisymmetric polynomials that are not symmetric: in the
alphabet `Fin 2`, `M_((2,1)) = x_0² x_1`.

## Main definitions

* `TauCeti.monomialQuasisymmetric σ R α`: the monomial quasisymmetric polynomial `M_α`.

## Main results

* `TauCeti.coeff_monomialQuasisymmetric`: the coefficients of `M_α`.
* `TauCeti.coeff_sum_single_monomialQuasisymmetric`: the coefficient of `M_α` at the monomial
  `∏ᵢ x_(φ i)^(bᵢ)` of a composition `β`, for strictly increasing `φ`, is `1` if `α = β` and `0`
  otherwise.
* `TauCeti.killCompl_monomialQuasisymmetric`: discarding letters along a strictly increasing
  map of alphabets preserves `M_α`.
* `TauCeti.isQuasisymmetric_monomialQuasisymmetric`: `M_α` is quasisymmetric.
* `TauCeti.aeval_snoc_zero_monomialQuasisymmetric`: setting the last variable to zero
  preserves `M_α`.
* `TauCeti.isHomogeneous_monomialQuasisymmetric`: `M_α` is homogeneous of degree `n`.
* `TauCeti.monomialQuasisymmetric_eq_sum_prod_X`: `M_β` is the sum of the monomials
  `x_(f 0) ⋯ x_(f (n-1))` of the weakly increasing words `f` whose maximal constant runs are the
  blocks of `β`.

## References

* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984).
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.19.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, Definition 5.1.3.
-/

public section

namespace TauCeti

open Finsupp MvPolynomial

variable (σ R : Type*) [Fintype σ] [LinearOrder σ] [CommSemiring R] {n : ℕ}

/-- The **monomial quasisymmetric polynomial** `M_α` of a composition `α = (a_0, …, a_(k-1))`: the
sum of the monomials `x_(φ 0)^(a_0) ⋯ x_(φ (k-1))^(a_(k-1))` over the strictly increasing maps
`φ : Fin k → σ`. -/
noncomputable def monomialQuasisymmetric (α : Composition n) : MvPolynomial σ R :=
  open Classical in
  ∑ φ ∈ (Finset.univ : Finset (Fin α.length → σ)).filter StrictMono,
    monomial (∑ i, single (φ i) (α.blocksFun i)) 1

open Classical in
/-- `M_α` is the sum of the monomials `x_(φ 0)^(a_0) ⋯ x_(φ (k-1))^(a_(k-1))` over the strictly
increasing maps `φ : Fin k → σ`. -/
theorem monomialQuasisymmetric_def (α : Composition n) :
    monomialQuasisymmetric σ R α =
      ∑ φ ∈ (Finset.univ : Finset (Fin α.length → σ)).filter StrictMono,
        monomial (∑ i, single (φ i) (α.blocksFun i)) 1 :=
  (rfl)

variable {σ R}

omit [Fintype σ] [LinearOrder σ] in
/-- Every letter `φ i` of a monomial `∏ᵢ x_(φ i)^(aᵢ)` of `M_α` occurs in its exponent vector, so
if that exponent vector is pushed forward from some alphabet along `g`, the letter lies in the range
of `g`. -/
private theorem mem_range_of_mapDomain_eq (α : Composition n) {φ : Fin α.length → σ}
    (hφ : Function.Injective φ) {β : Type*} {g : β → σ} {s : β →₀ ℕ}
    (h : (equivFunOnFinite.symm α.blocksFun).mapDomain φ = s.mapDomain g) (i : Fin α.length) :
    φ i ∈ Set.range g := by
  refine mem_range_of_mapDomain_ne_zero (x := s) ?_
  rw [← h, mapDomain_apply_of_injective hφ, coe_equivFunOnFinite_symm]
  exact Nat.pos_iff_ne_zero.mp (α.one_le_blocksFun i)

omit [Fintype σ] in
/-- The exponent vector `∑ᵢ single (φ i) (aᵢ)` of a monomial of `M_α` determines the strictly
increasing map `φ`, since the letters it involves are the range of `φ`. -/
private theorem strictMono_eq_of_sum_single_eq (α : Composition n) {φ ψ : Fin α.length → σ}
    (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (h : ∑ i, single (φ i) (α.blocksFun i) = ∑ i, single (ψ i) (α.blocksFun i)) : φ = ψ := by
  rw [← mapDomain_equivFunOnFinite_symm, ← mapDomain_equivFunOnFinite_symm] at h
  refine Set.range_injOn_strictMono_of_wellFoundedLT hφ hψ (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨i, rfl⟩
    exact mem_range_of_mapDomain_eq α hφ.injective h i
  · rintro _ ⟨i, rfl⟩
    exact mem_range_of_mapDomain_eq α hψ.injective h.symm i

open Classical in
/-- **The coefficients of `M_α`**: the coefficient of `M_α` at an exponent vector `t` is `1` when
`t` is the exponent vector `∑ᵢ single (φ i) (aᵢ)` of `∏ᵢ x_(φ i)^(aᵢ)` for a strictly increasing
map `φ`, and `0` otherwise. -/
theorem coeff_monomialQuasisymmetric (α : Composition n) (t : σ →₀ ℕ) :
    (monomialQuasisymmetric σ R α).coeff t =
      if ∃ φ : Fin α.length → σ, StrictMono φ ∧ ∑ i, single (φ i) (α.blocksFun i) = t
      then 1 else 0 := by
  simp only [monomialQuasisymmetric, coeff_sum, coeff_monomial]
  split_ifs with h
  · obtain ⟨φ, hφ, rfl⟩ := h
    rw [Finset.sum_eq_single_of_mem φ (Finset.mem_filter.mpr ⟨Finset.mem_univ φ, hφ⟩),
      ite_eq_left rfl]
    intro ψ hψ hne
    exact ite_eq_right fun heq =>
      hne (strictMono_eq_of_sum_single_eq α (Finset.mem_filter.mp hψ).2 hφ heq)
  · exact Finset.sum_eq_zero fun ψ hψ =>
      ite_eq_right fun heq => h ⟨ψ, (Finset.mem_filter.mp hψ).2, heq⟩

/-- **The coefficients of `M_α` at the monomials of compositions**: for a composition `β` of `n`
and a strictly increasing map `φ`, the coefficient of `M_α` at the exponent vector of
`∏ᵢ x_(φ i)^(bᵢ)` is `1` when `α = β` and `0` otherwise, since a monomial of this shape determines
its composition. -/
theorem coeff_sum_single_monomialQuasisymmetric (α β : Composition n) {φ : Fin β.length → σ}
    (hφ : StrictMono φ) :
    (monomialQuasisymmetric σ R α).coeff (∑ i, single (φ i) (β.blocksFun i)) =
      if α = β then 1 else 0 := by
  classical
  rw [coeff_monomialQuasisymmetric]
  refine if_congr ⟨fun ⟨ψ, hψ, h⟩ => ?_, ?_⟩ rfl rfl
  · calc α = Composition.ofFinsupp _ (α.degree_sum_single_blocksFun ψ) :=
          (α.ofFinsupp_sum_single hψ).symm
      _ = Composition.ofFinsupp _ (β.degree_sum_single_blocksFun φ) :=
          Composition.ext (by rw [Composition.ofFinsupp_blocks, Composition.ofFinsupp_blocks, h])
      _ = β := β.ofFinsupp_sum_single hφ
  · rintro rfl
    exact ⟨φ, hφ, rfl⟩

/-- The coefficient of `M_α` at the exponent vector of `∏ᵢ x_(φ i)^(aᵢ)`, for a strictly increasing
map `φ`, is `1`. -/
@[simp]
theorem coeff_sum_single_monomialQuasisymmetric_self (α : Composition n) {φ : Fin α.length → σ}
    (hφ : StrictMono φ) :
    (monomialQuasisymmetric σ R α).coeff (∑ i, single (φ i) (α.blocksFun i)) = 1 := by
  rw [coeff_sum_single_monomialQuasisymmetric α α hφ, ite_eq_left rfl]

/-- `M_α` vanishes when `α` has more parts than the alphabet has letters: there is then no strictly
increasing map from `Fin α.length` to the alphabet. -/
theorem monomialQuasisymmetric_eq_zero_of_card_lt (α : Composition n)
    (h : Fintype.card σ < α.length) : monomialQuasisymmetric σ R α = 0 := by
  refine Finset.sum_eq_zero fun φ hφ => absurd h (not_lt.mpr ?_)
  simpa only [Fintype.card_fin] using
    Fintype.card_le_of_injective φ (Finset.mem_filter.mp hφ).2.injective

/-- **Discarding letters preserves `M_α`**: for a strictly increasing map of finite alphabets
`f : τ → σ`, discarding the letters outside the range of `f`, and renaming `x_(f j)` to `x_j`, turns
`M_α` over `σ` into `M_α` over `τ`. -/
theorem killCompl_monomialQuasisymmetric {τ : Type*} [Fintype τ] [LinearOrder τ] {f : τ → σ}
    (hf : StrictMono f) (α : Composition n) :
    killCompl hf.injective (monomialQuasisymmetric σ R α) = monomialQuasisymmetric τ R α := by
  classical
  ext s
  rw [coeff_killCompl, coeff_monomialQuasisymmetric, coeff_monomialQuasisymmetric]
  refine if_congr ?_ rfl rfl
  simp only [← mapDomain_equivFunOnFinite_symm]
  constructor
  · -- The letters of a monomial of `M_α` in the image of `f` all lie in the range of `f`.
    rintro ⟨φ, hφ, h⟩
    choose χ hχ using mem_range_of_mapDomain_eq α hφ.injective h
    have hfχ : f ∘ χ = φ := funext hχ
    refine ⟨χ, fun i j hij => hf.lt_iff_lt.mp ?_, mapDomain_injective hf.injective ?_⟩
    · rw [hχ, hχ]
      exact hφ hij
    · rw [← h, ← mapDomain_comp, hfχ]
  · rintro ⟨χ, hχ, rfl⟩
    exact ⟨f ∘ χ, hf.comp hχ, mapDomain_comp⟩

/-- `M_α` is quasisymmetric. -/
theorem isQuasisymmetric_monomialQuasisymmetric (α : Composition n) :
    (monomialQuasisymmetric σ R α).IsQuasisymmetric :=
  isQuasisymmetric_iff_killCompl.mpr fun _ φ ψ =>
    (killCompl_monomialQuasisymmetric φ.strictMono α).trans
      (killCompl_monomialQuasisymmetric ψ.strictMono α).symm

/-- **Setting the last variable to zero preserves `M_α`**: evaluating `M_α` in `d + 1` variables at
`x_0, …, x_(d-1), 0` gives `M_α` in `d` variables. -/
@[simp]
theorem aeval_snoc_zero_monomialQuasisymmetric (d : ℕ) (α : Composition n) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0)
        (monomialQuasisymmetric (Fin (d + 1)) R α) =
      monomialQuasisymmetric (Fin d) R α := by
  rw [aeval_snoc_X_zero_eq_killCompl]
  exact killCompl_monomialQuasisymmetric Fin.strictMono_castSucc α

/-- `M_α` is homogeneous of degree `n`, the sum of the parts of `α`. -/
theorem isHomogeneous_monomialQuasisymmetric (α : Composition n) :
    (monomialQuasisymmetric σ R α).IsHomogeneous n :=
  IsHomogeneous.sum _ _ _ fun φ _ => isHomogeneous_monomial _ (α.degree_sum_single_blocksFun φ)

/-- Changing the coefficients along a ring homomorphism fixes `M_α`. -/
@[simp]
theorem map_monomialQuasisymmetric {S : Type*} [CommSemiring S] (f : R →+* S)
    (α : Composition n) :
    map f (monomialQuasisymmetric σ R α) = monomialQuasisymmetric σ S α := by
  simp only [monomialQuasisymmetric, map_sum, map_monomial, map_one]

/-! ### `M_β` as a sum over words -/

omit [Fintype σ] [LinearOrder σ] in
/-- The monomial of the word `φ ∘ β.index`, which repeats the letter `φ k` along the block `k` of
`β`, is `∏ₖ x_(φ k)^(β_k)`. -/
theorem prod_X_comp_index (β : Composition n) (φ : Fin β.length → σ) :
    ∏ i, (X (φ (β.index i)) : MvPolynomial σ R) =
      monomial (∑ k, single (φ k) (β.blocksFun k)) 1 := by
  rw [← β.prod_prod_apply_embedding, monomial_sum_one]
  simp only [Composition.index_embedding, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    X_pow_eq_monomial]

open Classical Finset in
/-- **The word description of `M_β`**: `M_β` is the sum of the monomials `x_(f 0) ⋯ x_(f (n-1))`
over the weakly increasing words `f` whose maximal constant runs are the blocks of `β`. -/
theorem monomialQuasisymmetric_eq_sum_prod_X (β : Composition n) :
    monomialQuasisymmetric σ R β =
      ∑ f with Monotone f ∧ ascentComposition f = β, ∏ i, X (f i) := by
  -- A strictly increasing `φ` gives the word `φ ∘ β.index`, which is read back at block starts.
  rw [monomialQuasisymmetric_def]
  refine sum_nbij' (fun φ => φ ∘ β.index) (fun f k => f (β.blockStart k)) ?_ ?_ ?_ ?_ ?_
  · intro φ hφ
    have hφ : StrictMono φ := (mem_filter.mp hφ).2
    exact mem_filter.mpr ⟨mem_univ _, hφ.monotone.comp β.index_mono,
      ascentComposition_comp_index β hφ⟩
  · intro f hf
    obtain ⟨-, hf, hβ⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨mem_univ _, strictMono_apply_blockStart hf hβ⟩
  · intro φ _
    funext k
    simp only [Function.comp_apply, Composition.index_blockStart]
  · intro f hf
    obtain ⟨-, hf, hβ⟩ := mem_filter.mp hf
    funext i
    exact apply_blockStart_index hf hβ i
  · intro φ _
    exact (prod_X_comp_index β φ).symm

end TauCeti
