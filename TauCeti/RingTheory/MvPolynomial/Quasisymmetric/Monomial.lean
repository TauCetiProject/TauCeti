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
import TauCeti.Order.Sum.Fin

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

In the lexicographic sum `σ ⊕ₗ τ` of two alphabets every letter of `σ` precedes every letter of
`τ`, so a strictly increasing choice of `k` letters of `σ ⊕ₗ τ` is a strictly increasing choice of
some number `i ≤ k` of letters of `σ` followed by one of `k - i` letters of `τ`. Accordingly,
writing `x` for the letters of `σ` and `y` for those of `τ`, `M_α` for `α = (a_0, …, a_(k-1))`
splits as `M_α(x, y) = ∑_(i = 0)^k M_((a_0, …, a_(i-1)))(x) M_((a_i, …, a_(k-1)))(y)`
(`TauCeti.monomialQuasisymmetric_sumLex`), the two compositions being `Composition.take α i` and
`Composition.drop α i`. This is the alphabet-splitting identity behind the coproduct
`Δ M_α = ∑_(i = 0)^k M_((a_0, …, a_(i-1))) ⊗ M_((a_i, …, a_(k-1)))` of the quasisymmetric
functions. Unlike its symmetric counterpart it depends on the order of the two alphabets: the
monomial `x_0² y_0` occurs in `M_((2,1))(x, y)` and `y_0² x_0` does not.

The `M_α` are the basic examples of quasisymmetric polynomials that are not symmetric: in the
alphabet `Fin 2`, `M_((2,1)) = x_0² x_1`.

Reversing the order of the alphabet, along a strictly antitone surjection such as `Fin.rev`, turns
`M_α` into `M_(αʳ)` for the reversed composition `αʳ = (a_(k-1), …, a_0)`
(`TauCeti.rename_monomialQuasisymmetric_of_strictAnti`): in `Fin 2`, `M_((2,1)) = x_0² x_1`
becomes `x_1² x_0 = M_((1,2))`.

The product of two of them is a sum of `M_γ` with natural-number multiplicities, acting by
repeated addition (`TauCeti.monomialQuasisymmetric_mul`): the multiplicity of the summand `M_γ` in
`M_α M_β` is the number of quasi-shuffles of `α` and `β` with weight `γ`
(`Composition.quasiShuffles`). Expanding `M_α M_β` gives one monomial
`x_(φ 0)^(a_0) ⋯ x_(ψ 0)^(b_0) ⋯` for each pair of strictly increasing maps `φ`, `ψ`. Each such
pair factors uniquely as `φ = χ ∘ f`, `ψ = χ ∘ g` through a strictly increasing map `χ`, the
increasing enumeration of the union of their images, and a quasi-shuffle `(f, g)` with some weight
`γ`, and its monomial is then the monomial of `M_γ` indexed by `χ`. Different pairs can give the
same monomial, through different quasi-shuffles with the same weight, and this is where the
multiplicities come from.

## Main definitions

* `TauCeti.monomialQuasisymmetric σ R α`: the monomial quasisymmetric polynomial `M_α`.

## Main results

* `TauCeti.coeff_monomialQuasisymmetric`: the coefficients of `M_α`.
* `TauCeti.coeff_sum_single_monomialQuasisymmetric`: the coefficient of `M_α` at the monomial
  `∏ᵢ x_(φ i)^(bᵢ)` of a composition `β`, for strictly increasing `φ`, is `1` if `α = β` and `0`
  otherwise.
* `TauCeti.coeff_monomialQuasisymmetric_eq_ite_ofFinsupp`: the coefficient of `M_α` at an exponent
  vector `t` of degree `n` is `1` if `α` is the composition of `t` and `0` otherwise.
* `TauCeti.killCompl_monomialQuasisymmetric`: discarding letters along a strictly increasing
  map of alphabets preserves `M_α`.
* `TauCeti.isQuasisymmetric_monomialQuasisymmetric`: `M_α` is quasisymmetric.
* `TauCeti.aeval_snoc_zero_monomialQuasisymmetric`: setting the last variable to zero
  preserves `M_α`.
* `TauCeti.isHomogeneous_monomialQuasisymmetric`: `M_α` is homogeneous of degree `n`.
* `TauCeti.rename_monomialQuasisymmetric_orderIso`: renaming the letters along an isomorphism of
  ordered alphabets preserves `M_α`.
* `TauCeti.rename_monomialQuasisymmetric_of_strictAnti`: reversing the alphabet turns `M_α` into
  `M_(αʳ)`.
* `TauCeti.monomialQuasisymmetric_eq_sum_prod_X`: `M_β` is the sum of the monomials
  `x_(f 0) ⋯ x_(f (n-1))` of the weakly increasing words `f` whose maximal constant runs are the
  blocks of `β`.
* `TauCeti.monomialQuasisymmetric_sumLex`: the splitting of `M_α` over an ordered union of two
  alphabets.
* `TauCeti.monomialQuasisymmetric_mul`: the product rule `M_α M_β = ∑_γ c_(αβ)^γ M_γ`, with
  `c_(αβ)^γ` the number of quasi-shuffles of `α` and `β` with weight `γ`.

## References

* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984).
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.19.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, Definition 5.1.3, and Section 5.1
  for the coproduct of the quasisymmetric functions, evaluated on the ordered alphabet
  `x_0 < x_1 < ⋯ < y_0 < y_1 < ⋯`, and for the product rule.
* M. E. Hoffman, *Quasi-shuffle products*, J. Algebraic Combin. 11 (2000), 49–68.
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
  refine (hφ.range_inj_of_wellFoundedLT hψ).mp ?_
  have hs := congrArg Finsupp.support h
  rw [α.support_sum_single_blocksFun hφ.injective,
    α.support_sum_single_blocksFun hψ.injective] at hs
  simpa using congrArg ((↑) : Finset σ → Set σ) hs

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
      hne (strictMono_eq_of_sum_single_eq α (Finset.mem_filter.mp hψ).2 hφ heq.symm)
  · exact Finset.sum_eq_zero fun ψ hψ =>
      ite_eq_right fun heq => h ⟨ψ, (Finset.mem_filter.mp hψ).2, heq.symm⟩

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

/-- **The coefficients of `M_α` through compositions of exponent vectors**: the coefficient of `M_α`
at an exponent vector `t` of degree `n` is `1` when `α` is the composition of `t`, and `0`
otherwise. -/
theorem coeff_monomialQuasisymmetric_eq_ite_ofFinsupp (α : Composition n) (t : σ →₀ ℕ)
    (ht : t.degree = n) :
    (monomialQuasisymmetric σ R α).coeff t = if α = Composition.ofFinsupp t ht then 1 else 0 := by
  conv_lhs => rw [← Composition.sum_single_ofFinsupp_blocksFun t ht]
  exact coeff_sum_single_monomialQuasisymmetric α _ (OrderEmbedding.strictMono _)

/-- The coefficient of `M_α` at the exponent vector of `∏ᵢ x_(φ i)^(aᵢ)`, for a strictly increasing
map `φ`, is `1`. -/
@[simp]
theorem coeff_sum_single_monomialQuasisymmetric_self (α : Composition n) {φ : Fin α.length → σ}
    (hφ : StrictMono φ) :
    (monomialQuasisymmetric σ R α).coeff (∑ i, single (φ i) (α.blocksFun i)) = 1 := by
  rw [coeff_sum_single_monomialQuasisymmetric α α hφ, ite_eq_left rfl]

/-- The monomial quasisymmetric polynomial of the composition of `0` is `1`. -/
@[simp]
theorem monomialQuasisymmetric_zero (α : Composition 0) : monomialQuasisymmetric σ R α = 1 := by
  classical
  have : IsEmpty (Fin α.length) := Fin.isEmpty_iff.mpr (by simp)
  simp [monomialQuasisymmetric_def, Subsingleton.strictMono]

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

/-- **Renaming the letters in order preserves `M_α`**: an isomorphism `e : σ ≃o τ` of finite
linearly ordered alphabets turns `M_α` over `σ` into `M_α` over `τ`. -/
@[simp]
theorem rename_monomialQuasisymmetric_orderIso {τ : Type*} [Fintype τ] [LinearOrder τ]
    (e : σ ≃o τ) (α : Composition n) :
    rename e (monomialQuasisymmetric σ R α) = monomialQuasisymmetric τ R α := by
  have h := killCompl_rename_app e.symm.strictMono.injective
    (rename e (monomialQuasisymmetric σ R α))
  have he : ⇑e.symm ∘ ⇑e = id := funext e.symm_apply_apply
  rw [rename_rename, he, rename_id_apply, killCompl_monomialQuasisymmetric e.symm.strictMono] at h
  exact h.symm

/-- **Reversing the alphabet reverses `M_α`**: for a strictly antitone surjection `f : σ → τ` of
finite linearly ordered alphabets, renaming `x_a` to `x_(f a)` turns `M_α` over `σ`, for
`α = (a_0, …, a_(k-1))`, into `M_(αʳ)` over `τ`, for the reversed composition
`αʳ = (a_(k-1), …, a_0)`. In particular, reversing the order of the variables `Fin d` by
`Fin.rev` turns `M_α` into `M_(αʳ)`. -/
theorem rename_monomialQuasisymmetric_of_strictAnti {τ : Type*} [Fintype τ] [LinearOrder τ]
    {f : σ → τ} (hf : StrictAnti f) (hf' : Function.Surjective f) (α : Composition n) :
    rename f (monomialQuasisymmetric σ R α) = monomialQuasisymmetric τ R α.reverse := by
  obtain ⟨e, rfl⟩ : ∃ e : σ ≃ τ, ⇑e = f :=
    ⟨.ofBijective f ⟨hf.injective, hf'⟩, Equiv.coe_ofBijective _ _⟩
  have he := Function.strictAnti_of_rightInverse hf e.rightInverse_symm
  -- The strictly increasing maps `φ` into `σ` correspond to those into `τ` by `φ ↦ e ∘ φ ∘ r`,
  -- where `r` reads the parts of `αʳ` backwards as parts of `α`.
  let r : Fin α.reverse.length ≃ Fin α.length := (finCongr α.length_reverse).trans Fin.revPerm
  have hr : StrictAnti r :=
    Fin.rev_strictAnti.comp_strictMono (Fin.cast_strictMono α.length_reverse)
  simp only [monomialQuasisymmetric, map_sum, rename_monomial, mapDomain_finsetSum,
    mapDomain_single]
  refine Finset.sum_equiv (r.symm.arrowCongr e) (fun φ => ?_) (fun φ _ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hφ => (hf.comp_strictMono hφ).comp hr, fun hψ => ?_⟩
    simpa [Function.comp_def] using (he.comp_strictMono hψ).comp
      (Function.strictAnti_of_rightInverse hr r.rightInverse_symm)
  · rw [← r.sum_comp]
    simp [r]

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

section SumLex

open Finset

variable {τ : Type*} [Fintype τ] [LinearOrder τ]

open Classical in
/-- `M_α` as a sum over the strictly increasing maps from `Fin m`, for `m` the number of parts. -/
private theorem monomialQuasisymmetric_eq_sum_of_length_eq (α : Composition n) {m : ℕ}
    (h : α.length = m) :
    monomialQuasisymmetric σ R α = ∑ φ : Fin m → σ with StrictMono φ,
      monomial (∑ j, single (φ j) (α.blocksFun (Fin.cast h.symm j))) 1 := by
  subst h
  simp only [monomialQuasisymmetric, Fin.cast_eq_self]

/-- **Splitting the alphabet in `M_α`**: in the ordered union `σ ⊕ₗ τ`, in which every letter of
`σ` precedes every letter of `τ`, the monomial quasisymmetric polynomial `M_α` of
`α = (a_0, …, a_(k-1))` is
`∑_(i = 0)^k M_((a_0, …, a_(i-1)))(x) M_((a_i, …, a_(k-1)))(y)`, where `x` are the letters of `σ`
and `y` those of `τ`. -/
theorem monomialQuasisymmetric_sumLex (α : Composition n) :
    monomialQuasisymmetric (σ ⊕ₗ τ) R α = ∑ i ∈ range (α.length + 1),
      rename (fun a => toLex (Sum.inl a)) (monomialQuasisymmetric σ R (α.take i)) *
        rename (fun b => toLex (Sum.inr b)) (monomialQuasisymmetric τ R (α.drop i)) := by
  classical
  rw [monomialQuasisymmetric, ← sum_fiberwise_of_maps_to
    (g := fun φ : Fin α.length → σ ⊕ₗ τ => #{j | (ofLex (φ j)).isLeft})
    (t := range (α.length + 1)) fun φ _ => mem_range.mpr (Nat.lt_succ_of_le
      ((card_filter_le _ _).trans (by simp)))]
  refine sum_congr rfl fun i hi => ?_
  have hik : i ≤ α.length := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [monomialQuasisymmetric_eq_sum_of_length_eq (α.take i) (by simp [hik] : _ = i),
    monomialQuasisymmetric_eq_sum_of_length_eq (α.drop i) (by simp : _ = α.length - i),
    map_sum, map_sum, sum_mul_sum, ← sum_product']
  symm
  refine sum_bij (fun p _ => Fin.appendLex p.1 p.2) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_product, mem_filter, mem_univ, true_and] at hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (Fin.strictMono_appendLex_iff hik).mpr hp⟩,
      Fin.card_filter_isLeft_appendLex hik p.1 p.2⟩
  · rintro ⟨ψ, χ⟩ - ⟨ψ', χ'⟩ - h
    obtain ⟨rfl, rfl⟩ := (Fin.appendLex_inj hik).mp h
    rfl
  · intro φ hφ
    simp only [mem_filter, mem_univ, true_and] at hφ
    obtain ⟨ψ, χ, rfl⟩ := hφ.1.monotone.exists_appendLex_eq hφ.2
    obtain ⟨hψ, hχ⟩ := (Fin.strictMono_appendLex_iff hik).mp hφ.1
    exact ⟨(ψ, χ), by simp [hψ, hχ], rfl⟩
  · rintro ⟨ψ, χ⟩ -
    simp only [rename_monomial, monomial_mul_monomial, one_mul, mapDomain_finsetSum,
      mapDomain_single]
    rw [← Fin.sum_congr' _ (Nat.add_sub_cancel' hik), Fin.sum_univ_add]
    congr 2
    refine congrArg₂ (· + ·) (sum_congr rfl fun a _ => ?_) (sum_congr rfl fun b _ => ?_)
    · have e : Fin.cast (Nat.add_sub_cancel' hik) (Fin.castAdd (α.length - i) a) =
          ⟨a, a.isLt.trans_le hik⟩ := Fin.ext (by simp)
      simp [e]
    · have e : Fin.cast (Nat.add_sub_cancel' hik) (Fin.natAdd i b) = ⟨i + b, by omega⟩ :=
        Fin.ext (by simp)
      simp [e]

end SumLex

variable (σ R) in
/-- **The product rule for the `M_α`**: `M_α M_β` is the sum of the `M_γ` over the quasi-shuffles
of `α` and `β`, counted with multiplicity. The multiplicity of the summand `M_γ` is the number of
quasi-shuffles of `α` and `β` with weight `γ` (`Composition.quasiShuffles`): the pairs of strictly
increasing maps `f : Fin α.length → Fin γ.length`, `g : Fin β.length → Fin γ.length` with
`γ_t = ∑_(f i = t) α_i + ∑_(g j = t) β_j`. For example,
`M_((1)) M_((1)) = M_((2)) + 2 M_((1,1))`. -/
theorem monomialQuasisymmetric_mul {m : ℕ} (α : Composition n) (β : Composition m) :
    monomialQuasisymmetric σ R α * monomialQuasisymmetric σ R β =
      ∑ γ : Composition (n + m), (α.quasiShuffles β γ).card • monomialQuasisymmetric σ R γ := by
  simp only [monomialQuasisymmetric, Finset.sum_mul_sum, monomial_mul_monomial, one_mul,
    ← Finset.sum_product', Finset.smul_sum]
  simp only [← Finset.sum_const, ← Finset.sum_product']
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun x _ => (x.2.1 ∘ x.2.2.1, x.2.1 ∘ x.2.2.2)) ?_ ?_ ?_ ?_
  · rintro ⟨γ, χ, f, g⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      Composition.mem_quasiShuffles] at hx ⊢
    exact ⟨hx.1.comp hx.2.1, hx.1.comp hx.2.2.1⟩
  · -- `(χ ∘ f, χ ∘ g)` factors uniquely through a quasi-shuffle.
    rintro ⟨γ, χ, f, g⟩ hx ⟨γ', χ', f', g'⟩ hx' h
    simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx hx'
    obtain ⟨hf, hg⟩ := Prod.mk.inj h
    obtain ⟨hfm, hgm, -⟩ := Composition.mem_quasiShuffles.mp hx.2
    exact (Composition.existsUnique_mem_quasiShuffles_comp_eq (hx.1.comp hfm)
      (hx.1.comp hgm)).unique ⟨hx.1, hx.2, rfl, rfl⟩ ⟨hx'.1, hx'.2, hf.symm, hg.symm⟩
  · rintro ⟨φ, ψ⟩ hφψ
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hφψ
    obtain ⟨⟨γ, χ, p⟩, ⟨hχ, hp, hφ, hψ⟩, -⟩ :=
      Composition.existsUnique_mem_quasiShuffles_comp_eq hφψ.1 hφψ.2
    exact ⟨⟨γ, χ, p⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ γ, Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ χ, hχ⟩, hp⟩⟩, Prod.ext hφ hψ⟩
  · rintro ⟨γ, χ, f, g⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_product] at hx
    rw [Composition.sum_single_blocksFun_of_mem_quasiShuffles hx.2.2]
    simp only [Function.comp_apply]

end TauCeti
