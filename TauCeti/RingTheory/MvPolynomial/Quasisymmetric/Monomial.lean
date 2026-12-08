/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Composition
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Basic
import TauCeti.Data.Finsupp.Single

/-!
# Monomial quasisymmetric polynomials

For a composition `α = (a_0, …, a_(k-1))` of `n` and a finite linearly ordered alphabet `σ`, the
*monomial quasisymmetric polynomial* `M_α` is the sum of the monomials
`x_(φ 0)^(a_0) ⋯ x_(φ (k-1))^(a_(k-1))` over the strictly increasing maps `φ : Fin k → σ`
(`TauCeti.monomialQuasisymmetric`). Its coefficient at an exponent vector `t` is `1` when `t`
is such a monomial and `0` otherwise (`TauCeti.coeff_monomialQuasisymmetric`). It is homogeneous
of degree `n`, and it vanishes when `α` has more parts than `σ` has letters.

Discarding the letters outside the range of a strictly increasing map of alphabets `τ → σ` turns
`M_α` over `σ` into `M_α` over `τ` (`TauCeti.killCompl_monomialQuasisymmetric`). Two
consequences: `M_α` is quasisymmetric, and setting the last of `d + 1` variables to zero turns
`M_α` in `d + 1` variables into `M_α` in `d` variables, so that the `M_α` in the alphabets `Fin d`
form compatible families, the monomial quasisymmetric functions.

The `M_α` are the basic examples of quasisymmetric polynomials that are not symmetric: in the
alphabet `Fin 2`, `M_((2,1)) = x_0² x_1`.

The product of two of them is a sum of `M_γ` with natural-number multiplicities, acting by
repeated addition (`TauCeti.monomialQuasisymmetric_mul`): the multiplicity of the summand `M_γ` in
`M_α M_β` is the number of quasi-shuffles of `α` and `β` with weight `γ`
(`Composition.quasiShuffles`). A monomial
`x_(φ 0)^(a_0) ⋯ x_(ψ 0)^(b_0) ⋯` of `M_α M_β` arises from a pair of strictly increasing maps
`φ`, `ψ`; it factors as `φ = χ ∘ f`, `ψ = χ ∘ g` through the increasing enumeration `χ` of the
union of their images and a unique quasi-shuffle `(f, g)`, and is then a monomial of `M_γ`.

## Main definitions

* `TauCeti.monomialQuasisymmetric σ R α`: the monomial quasisymmetric polynomial `M_α`.

## Main results

* `TauCeti.coeff_monomialQuasisymmetric`: the coefficients of `M_α`.
* `TauCeti.killCompl_monomialQuasisymmetric`: discarding letters along a strictly increasing
  map of alphabets preserves `M_α`.
* `TauCeti.isQuasisymmetric_monomialQuasisymmetric`: `M_α` is quasisymmetric.
* `TauCeti.aeval_snoc_zero_monomialQuasisymmetric`: setting the last variable to zero
  preserves `M_α`.
* `TauCeti.isHomogeneous_monomialQuasisymmetric`: `M_α` is homogeneous of degree `n`.
* `TauCeti.monomialQuasisymmetric_mul`: the product rule `M_α M_β = ∑_γ c_(αβ)^γ M_γ`, with
  `c_(αβ)^γ` the number of quasi-shuffles of `α` and `β` with weight `γ`.

## References

* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984).
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.19.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, Definition 5.1.3, and §5.1 for the
  product rule.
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

/-- The coefficient of `M_α` at the exponent vector of `∏ᵢ x_(φ i)^(aᵢ)`, for a strictly increasing
map `φ`, is `1`. -/
@[simp]
theorem coeff_sum_single_monomialQuasisymmetric (α : Composition n) {φ : Fin α.length → σ}
    (hφ : StrictMono φ) :
    (monomialQuasisymmetric σ R α).coeff (∑ i, single (φ i) (α.blocksFun i)) = 1 := by
  classical
  rw [coeff_monomialQuasisymmetric, ite_eq_left ⟨φ, hφ, rfl⟩]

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
  IsHomogeneous.sum _ _ _ fun φ _ => isHomogeneous_monomial _ <| by
    rw [← mapDomain_equivFunOnFinite_symm, degree_mapDomain, degree_eq_sum]
    simp only [coe_equivFunOnFinite_symm, α.sum_blocksFun]

/-- Changing the coefficients along a ring homomorphism fixes `M_α`. -/
@[simp]
theorem map_monomialQuasisymmetric {S : Type*} [CommSemiring S] (f : R →+* S)
    (α : Composition n) :
    map f (monomialQuasisymmetric σ R α) = monomialQuasisymmetric σ S α := by
  simp only [monomialQuasisymmetric, map_sum, map_monomial, map_one]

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
  -- The exponent vector of `x^(γ ∘ χ)` along a quasi-shuffle `(f, g)` with weight `γ` is that of
  -- `x^(α ∘ (χ ∘ f)) x^(β ∘ (χ ∘ g))`.
  have hexp {γ : Composition (n + m)} {p} (hp : p ∈ α.quasiShuffles β γ) (χ : Fin γ.length → σ) :
      ∑ t, single (χ t) (γ.blocksFun t) =
        ∑ i, single (χ (p.1 i)) (α.blocksFun i) + ∑ j, single (χ (p.2 j)) (β.blocksFun j) :=
    Composition.sum_blocksFun_of_mem_quasiShuffles hp fun t => singleAddHom (χ t)
  symm
  refine Finset.sum_bij (fun x _ => (x.2.1 ∘ x.2.2.1, x.2.1 ∘ x.2.2.2)) ?_ ?_ ?_ ?_
  · rintro ⟨γ, χ, f, g⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      Composition.mem_quasiShuffles] at hx ⊢
    exact ⟨hx.1.comp hx.2.1, hx.1.comp hx.2.2.1⟩
  · -- `(χ ∘ f, χ ∘ g)` determines the exponent vector of `x^(γ ∘ χ)`, hence `γ`, then `χ`, then
    -- `f` and `g`, since `χ` is injective.
    rintro ⟨γ, χ, f, g⟩ hx ⟨γ', χ', f', g'⟩ hx' h
    simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx hx'
    obtain ⟨hf, hg⟩ := Prod.mk.inj h
    have he : ∑ t, single (χ t) (γ.blocksFun t) = ∑ t, single (χ' t) (γ'.blocksFun t) := by
      have hf' (i : Fin α.length) : χ (f i) = χ' (f' i) := congrFun hf i
      have hg' (j : Fin β.length) : χ (g j) = χ' (g' j) := congrFun hg j
      simp only [hexp hx.2, hexp hx'.2, hf', hg']
    obtain rfl : γ = γ' := Composition.ext <|
      (γ.blocks_eq_map_sort_support hx.1 he).trans (γ'.blocks_eq_map_sort_support hx'.1 rfl).symm
    obtain rfl : χ = χ' := strictMono_eq_of_sum_single_eq γ hx.1 hx'.1 he
    obtain rfl : f = f' := funext fun i => hx.1.injective (congrFun hf i)
    obtain rfl : g = g' := funext fun j => hx.1.injective (congrFun hg j)
    rfl
  · rintro ⟨φ, ψ⟩ hφψ
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hφψ
    obtain ⟨γ, χ, p, hχ, hp, hφ, hψ⟩ := Composition.exists_mem_quasiShuffles_comp_eq hφψ.1 hφψ.2
    exact ⟨⟨γ, χ, p⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ γ, Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ χ, hχ⟩, hp⟩⟩, Prod.ext hφ hψ⟩
  · rintro ⟨γ, χ, f, g⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_product] at hx
    rw [hexp hx.2.2]
    simp only [Function.comp_apply]

end TauCeti
