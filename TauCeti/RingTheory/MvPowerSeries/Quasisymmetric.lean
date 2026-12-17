/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Fin.Basic
public import Mathlib.RingTheory.MvPowerSeries.Order
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import TauCeti.Combinatorics.Enumerative.Composition
import TauCeti.Data.Finsupp.Single

/-!
# Quasisymmetric power series

A power series in a linearly ordered set `σ` of variables is *quasisymmetric* when, for every
sequence of positive exponents `a_0, …, a_(k-1)`, the monomials
`x_(φ 0)^(a_0) ⋯ x_(φ (k-1))^(a_(k-1))` have the same coefficient for every strictly increasing
choice of variables `φ 0 < ⋯ < φ (k-1)`
(`MvPowerSeries.IsQuasisymmetric`). For polynomials this is `MvPolynomial.IsQuasisymmetric`
(`MvPowerSeries.isQuasisymmetric_coe`).

As for polynomials, quasisymmetry is expressed by the algebra maps `MvPowerSeries.killCompl`, which
keep the variables in the range of an embedding and set the others to zero: a power series is
quasisymmetric exactly when all order embeddings of the same `Fin k` into `σ` give the same result
(`MvPowerSeries.isQuasisymmetric_iff_killCompl`). Hence the quasisymmetric power series over a
commutative semiring form a subalgebra. The definition, the conditions on the coefficients and the
closure under sums, products and scalar multiples need only a semiring. In the variables `ℕ`,
quasisymmetry is checked on the initial segments
(`MvPowerSeries.isQuasisymmetric_iff_forall_killCompl_finValEmbedding`).

No bound on the degree is imposed here. The quasisymmetric functions are the quasisymmetric power
series of bounded degree in the variables `ℕ`.

## Main definitions

* `MvPowerSeries.IsQuasisymmetric`: the coefficient of `∏ᵢ x_(φ i)^(aᵢ)`, for positive exponents
  `a`, does not depend on the order embedding `φ : Fin k ↪o σ`.
* `MvPowerSeries.quasisymmetricSubalgebra σ R`: the subalgebra of quasisymmetric power series.

## Main results

* `MvPowerSeries.isQuasisymmetric_iff_coeff_mapDomain`: the condition also holds for exponents that
  are allowed to vanish.
* `MvPowerSeries.isQuasisymmetric_iff_killCompl`: the form through `MvPowerSeries.killCompl`.
* `MvPowerSeries.IsQuasisymmetric.coeff_eq_coeff_sum_single_ofFinsupp`: the coefficient at an
  exponent vector depends only on its composition.
* `MvPowerSeries.IsQuasisymmetric.killCompl`: setting the variables outside the range of a strictly
  increasing map to zero preserves quasisymmetry.
* `MvPowerSeries.isQuasisymmetric_iff_forall_killCompl_finValEmbedding`: a power series in the
  variables `ℕ` is quasisymmetric exactly when its restrictions to the variables `x₀, …, x_(d-1)`
  are, for all `d`.

## References

* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984), where quasisymmetric functions are introduced, as power
  series.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, Definition 5.1.1, for power series of
  bounded degree.
-/

public section

namespace MvPowerSeries

open Finsupp

variable {σ τ R S : Type*} [LinearOrder σ]

/-! ### The conditions on the coefficients -/

section Semiring

variable [Semiring R] [Semiring S] {f g : MvPowerSeries σ R}

/-- A power series in a linearly ordered set of variables is **quasisymmetric** when, for every
sequence of positive exponents `a : Fin k → ℕ`, the monomial `∏ᵢ x_(φ i)^(aᵢ)` has the same
coefficient for every order embedding `φ : Fin k ↪o σ`, that is, for every strictly increasing
choice of variables. No bound on the degree is imposed. -/
def IsQuasisymmetric (f : MvPowerSeries σ R) : Prop :=
  ∀ (k : ℕ) (a : Fin k → ℕ), (∀ i, 0 < a i) → ∀ φ ψ : Fin k ↪o σ,
    coeff (∑ i, single (φ i) (a i)) f = coeff (∑ i, single (ψ i) (a i)) f

/-- The defining condition of `MvPowerSeries.IsQuasisymmetric`: for positive exponents
`a : Fin k → ℕ`, the coefficient of `∏ᵢ x_(φ i)^(aᵢ)` does not depend on the order embedding
`φ : Fin k ↪o σ`. -/
theorem isQuasisymmetric_iff :
    f.IsQuasisymmetric ↔ ∀ (k : ℕ) (a : Fin k → ℕ), (∀ i, 0 < a i) → ∀ φ ψ : Fin k ↪o σ,
      coeff (∑ i, single (φ i) (a i)) f = coeff (∑ i, single (ψ i) (a i)) f :=
  Iff.rfl

/-- **Moving a monomial along the variables**: a quasisymmetric power series has the same
coefficient at an exponent vector `t` of degree `n` as at the monomial `∏ᵢ x_(φ i)^(aᵢ)` of the
composition `(a_0, …, a_(k-1))` of `t` (`Composition.ofFinsupp`), along any order embedding
`φ : Fin k ↪o σ`. -/
theorem IsQuasisymmetric.coeff_eq_coeff_sum_single_ofFinsupp (hf : f.IsQuasisymmetric) {n : ℕ}
    {t : σ →₀ ℕ} (ht : t.degree = n) (φ : Fin (Composition.ofFinsupp t ht).length ↪o σ) :
    coeff t f = coeff (∑ i, single (φ i) ((Composition.ofFinsupp t ht).blocksFun i)) f := by
  conv_lhs => rw [← Composition.sum_single_ofFinsupp_blocksFun t ht]
  exact hf _ _ (Composition.ofFinsupp t ht).one_le_blocksFun _ _

/-- **Quasisymmetry with vanishing exponents**: a power series is quasisymmetric exactly when, for
every exponent vector `s` on `Fin k`, whose entries may vanish, the coefficients at
`s.mapDomain φ` agree for all order embeddings `φ : Fin k ↪o σ`. -/
theorem isQuasisymmetric_iff_coeff_mapDomain :
    f.IsQuasisymmetric ↔ ∀ (k : ℕ) (φ ψ : Fin k ↪o σ) (s : Fin k →₀ ℕ),
      coeff (s.mapDomain φ) f = coeff (s.mapDomain ψ) f := by
  refine ⟨fun hf k φ ψ s => ?_, fun hf k a _ φ ψ => ?_⟩
  · -- Enumerate the support of `s` increasingly; on it the exponents of `s` are positive.
    rw [Composition.mapDomain_eq_sum_single_ofFinsupp_blocksFun φ s rfl,
      Composition.mapDomain_eq_sum_single_ofFinsupp_blocksFun ψ s rfl]
    let ι := s.support.orderEmbOfFin (Composition.ofFinsupp_length s rfl).symm
    simpa only [RelEmbedding.coe_trans, Function.comp_apply] using
      hf _ _ (Composition.ofFinsupp s rfl).one_le_blocksFun (ι.trans φ) (ι.trans ψ)
  · simpa only [mapDomain_equivFunOnFinite_symm] using hf k φ ψ (equivFunOnFinite.symm a)

namespace IsQuasisymmetric

/-- The coefficients of a quasisymmetric power series at `s.mapDomain φ` and `s.mapDomain ψ` agree,
for order embeddings `φ ψ : Fin k ↪o σ` and any exponent vector `s` on `Fin k`. -/
theorem coeff_mapDomain_eq (hf : f.IsQuasisymmetric) {k : ℕ} (φ ψ : Fin k ↪o σ) (s : Fin k →₀ ℕ) :
    coeff (s.mapDomain φ) f = coeff (s.mapDomain ψ) f :=
  isQuasisymmetric_iff_coeff_mapDomain.mp hf k φ ψ s

/-- Changing the coefficients along a ring homomorphism preserves quasisymmetry. -/
@[simp]
theorem map (hf : f.IsQuasisymmetric) (φ : R →+* S) : (map φ f).IsQuasisymmetric :=
  isQuasisymmetric_iff_coeff_mapDomain.mpr fun _ χ ψ s => by
    rw [coeff_map, coeff_map, hf.coeff_mapDomain_eq χ ψ s]

/-- The homogeneous components of a quasisymmetric power series are quasisymmetric. -/
theorem homogeneousComponent (hf : f.IsQuasisymmetric) (n : ℕ) :
    (homogeneousComponent n f).IsQuasisymmetric :=
  isQuasisymmetric_iff_coeff_mapDomain.mpr fun _ φ ψ s => by
    simp only [coeff_homogeneousComponent, degree_mapDomain, hf.coeff_mapDomain_eq φ ψ s]

@[simp]
theorem C (r : R) : IsQuasisymmetric (C r : MvPowerSeries σ R) := by
  classical
  exact isQuasisymmetric_iff_coeff_mapDomain.mpr fun _ φ ψ s => by
    simp only [coeff_C, ← degree_eq_zero_iff, degree_mapDomain]

@[simp]
theorem zero : IsQuasisymmetric (0 : MvPowerSeries σ R) := fun _ _ _ _ _ => by
  rw [map_zero, map_zero]

@[simp]
theorem one : IsQuasisymmetric (1 : MvPowerSeries σ R) := by
  rw [← map_one MvPowerSeries.C]
  exact .C 1

theorem add (hf : f.IsQuasisymmetric) (hg : g.IsQuasisymmetric) : (f + g).IsQuasisymmetric :=
  fun k a ha φ ψ => by rw [map_add, map_add, hf k a ha φ ψ, hg k a ha φ ψ]

/-- The multiples of a quasisymmetric power series by scalars acting on the coefficients are
quasisymmetric. -/
theorem smul {A : Type*} [Semiring A] [Module A R] (c : A) (hf : f.IsQuasisymmetric) :
    (c • f).IsQuasisymmetric := fun k a ha φ ψ => by
  -- Scalars act on a power series coefficientwise, by definition.
  have key (t : σ →₀ ℕ) : coeff t (c • f) = c • coeff t f := rfl
  rw [key, key, hf k a ha φ ψ]

/-- The product of two quasisymmetric power series is quasisymmetric. -/
theorem mul (hf : f.IsQuasisymmetric) (hg : g.IsQuasisymmetric) : (f * g).IsQuasisymmetric := by
  classical
  refine isQuasisymmetric_iff_coeff_mapDomain.mpr fun k φ ψ s => ?_
  -- The factorizations of the monomial `s.mapDomain χ` are those of `s`, moved along `χ`.
  have key (χ : Fin k ↪o σ) : coeff (s.mapDomain χ) (f * g) = ∑ x ∈ Finset.antidiagonal s,
      coeff (x.1.mapDomain χ) f * coeff (x.2.mapDomain χ) g := by
    have hχ := embDomain_injective (M := ℕ) χ.toEmbedding
    simpa only [embDomain_eq_mapDomain, RelEmbedding.coe_toEmbedding, Prod.map_fst, Prod.map_snd,
      image_prodMap_embDomain_antidiagonal, coeff_mul] using
      Finset.sum_image (s := Finset.antidiagonal s) (hχ.prodMap hχ).injOn
        (f := fun x => coeff x.1 f * coeff x.2 g)
  simp only [key, hf.coeff_mapDomain_eq φ ψ, hg.coeff_mapDomain_eq φ ψ]

end IsQuasisymmetric

end Semiring

namespace IsQuasisymmetric

section Ring

variable [Ring R] {f g : MvPowerSeries σ R}

theorem neg (hf : f.IsQuasisymmetric) : (-f).IsQuasisymmetric :=
  fun k a ha φ ψ => by rw [map_neg, map_neg, hf k a ha φ ψ]

theorem sub (hf : f.IsQuasisymmetric) (hg : g.IsQuasisymmetric) : (f - g).IsQuasisymmetric :=
  fun k a ha φ ψ => by rw [map_sub, map_sub, hf k a ha φ ψ, hg k a ha φ ψ]

end Ring

end IsQuasisymmetric

/-! ### Setting variables to zero, and the subalgebra -/

variable [CommSemiring R] {f : MvPowerSeries σ R}

/-- **Quasisymmetry through `killCompl`**: a power series is quasisymmetric exactly when setting
the variables outside the range of an order embedding `φ : Fin k ↪o σ` to zero, and renaming
`x_(φ i)` to `x_i`, gives a result independent of `φ`. -/
theorem isQuasisymmetric_iff_killCompl :
    f.IsQuasisymmetric ↔ ∀ (k : ℕ) (φ ψ : Fin k ↪o σ),
      killCompl φ.toEmbedding f = killCompl ψ.toEmbedding f := by
  simp only [isQuasisymmetric_iff_coeff_mapDomain, MvPowerSeries.ext_iff, coeff_killCompl,
    embDomain_eq_mapDomain, RelEmbedding.coe_toEmbedding]

variable (σ R) in
/-- The subalgebra of quasisymmetric power series. -/
noncomputable def quasisymmetricSubalgebra : Subalgebra R (MvPowerSeries σ R) where
  carrier := Set.ofPred IsQuasisymmetric
  algebraMap_mem' r := by
    rw [← c_eq_algebraMap]
    exact .C r
  mul_mem' := .mul
  add_mem' := .add

@[simp]
theorem mem_quasisymmetricSubalgebra (f : MvPowerSeries σ R) :
    f ∈ quasisymmetricSubalgebra σ R ↔ f.IsQuasisymmetric :=
  Iff.rfl

namespace IsQuasisymmetric

/-- Setting the variables outside the range of two order embeddings of the same `Fin k` to zero
turns a quasisymmetric power series into the same power series in the variables `Fin k`. -/
theorem killCompl_eq (hf : f.IsQuasisymmetric) {k : ℕ} (φ ψ : Fin k ↪o σ) :
    killCompl φ.toEmbedding f = killCompl ψ.toEmbedding f :=
  isQuasisymmetric_iff_killCompl.mp hf k φ ψ

/-- **Setting variables to zero preserves quasisymmetry**: for a strictly increasing map `e` of
variables, setting the variables outside the range of `e` to zero and renaming `x_(e j)` to `x_j`
sends quasisymmetric power series to quasisymmetric power series. -/
theorem killCompl [LinearOrder τ] (hf : f.IsQuasisymmetric) {e : τ ↪ σ} (he : StrictMono e) :
    (killCompl e f).IsQuasisymmetric :=
  isQuasisymmetric_iff_coeff_mapDomain.mpr fun k φ ψ s => by
    have h := hf.coeff_mapDomain_eq (.ofStrictMono _ (he.comp φ.strictMono))
      (.ofStrictMono _ (he.comp ψ.strictMono)) s
    simp only [OrderEmbedding.coe_ofStrictMono, mapDomain_comp] at h
    simpa only [coeff_killCompl, embDomain_eq_mapDomain] using h

end IsQuasisymmetric

/-- **Quasisymmetry in the variables `ℕ` is checked on the initial segments**: a power series in
the variables `x₀, x₁, …` is quasisymmetric exactly when, for every `d`, setting the variables
`x_d, x_(d+1), …` to zero gives a quasisymmetric power series in `x₀, …, x_(d-1)`. -/
theorem isQuasisymmetric_iff_forall_killCompl_finValEmbedding {f : MvPowerSeries ℕ R} :
    f.IsQuasisymmetric ↔
      ∀ d, (killCompl (Fin.valEmbedding (n := d)) f).IsQuasisymmetric := by
  refine ⟨fun hf d => hf.killCompl (Fin.valOrderEmb d).strictMono, fun hf =>
    isQuasisymmetric_iff_coeff_mapDomain.mpr fun k φ ψ s => ?_⟩
  -- Both choices of variables lie in a common initial segment `Fin d`. The factorization in `key`
  -- holds by `rfl` (`RelEmbedding.codRestrict_apply`, `Fin.orderIsoSubtype_symm_apply`).
  obtain ⟨d, hd⟩ := Finset.exists_nat_subset_range (Finset.univ.image φ ∪ Finset.univ.image ψ)
  have key (χ : Fin k ↪o ℕ) (hχ : ∀ i, χ i < d) :
      ∃ χ' : Fin k ↪o Fin d, ⇑Fin.valEmbedding ∘ ⇑χ' = χ :=
    ⟨(χ.codRestrict {j | j < d} hχ).trans (Fin.orderIsoSubtype (n := d)).symm.toOrderEmbedding,
      rfl⟩
  obtain ⟨φ', hφ'⟩ := key φ fun i => Finset.mem_range.mp (hd (by simp))
  obtain ⟨ψ', hψ'⟩ := key ψ fun i => Finset.mem_range.mp (hd (by simp))
  simpa only [coeff_killCompl, embDomain_eq_mapDomain, ← mapDomain_comp, hφ', hψ'] using
    (hf d).coeff_mapDomain_eq φ' ψ' s

end MvPowerSeries
