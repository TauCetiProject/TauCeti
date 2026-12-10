/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Ideal.Colon
import Mathlib.Algebra.MvPolynomial.CommRing
import TauCeti.RingTheory.Ideal.Operations.TriangularProduct

/-!
# Polynomials with restricted support

Mathlib's `MvPolynomial.basisRestrictSupport R s` is the basis of `MvPolynomial.restrictSupport R s`
indexed by `s`. This file records its coordinates (the coefficients) and its basis vectors (the
monomials with coefficient `1`), and from them the basic theory of these finite polynomial spaces:
coefficient extensionality, the rank, change of coefficients along a ring map, and the comparison
with the native degree spaces.

## Main results

* `MvPolynomial.eq_of_mem_restrictSupport_of_coeff_eq`: two polynomials supported on `s` with
  the same coefficients on `s` are equal.
* `MvPolynomial.mem_submodule_of_support`: a submodule containing every unit monomial in the
  support of a polynomial contains the polynomial.
* `MvPolynomial.finrank_restrictSupport`, `MvPolynomial.finrank_restrictSupport_finset`: the
  rank of `restrictSupport R T` over a ring with the strong rank condition is the number of
  exponents in `T`.
* `MvPolynomial.mapRestrictSupport`: changing coefficients along `f : R →+* S`, as an
  `f`-semilinear map `restrictSupport R s → restrictSupport S s` carrying the monomial basis to the
  monomial basis.
* `MvPolynomial.mem_restrictSupport_iff_degreeOf_le`: the degree box `{μ | ∀ i, μ i ≤ d i}`
  supports exactly the polynomials with `degreeOf i ≤ d i`. Mathlib's `restrictDegree σ R m` is by
  definition the box of the constant bound `m`. The total-degree ball is
  `MvPolynomial.restrictTotalDegree_eq_restrictSupport`
  (`TauCeti/RingTheory/MvPolynomial/RestrictTotalDegree.lean`).
* `MvPolynomial.degreeOf_lt_of_mem_restrictSupport`: a support restriction bounding the exponent
  of one variable bounds `degreeOf`. Conversely, `MvPolynomial.mem_restrictSupport_of_degreeOf_lt`
  gives a support restriction from a strict partial-degree bound.
* `MvPolynomial.uniqueAlgEquiv_mem_degreeLT_iff`, `MvPolynomial.map_restrictSupport_uniqueAlgEquiv`:
  in one variable, the box `{μ | μ default < N}` corresponds to `Polynomial.degreeLT R N` under
  `MvPolynomial.uniqueAlgEquiv`.
* `MvPolynomial.X_mem_colon_restrictSupportIdeal`: if `i ∈ s` and `d i ≤ 1`, then `X i` multiplies
  `∏_{j ∈ s} X j` into the ideal spanned by the monomials not dividing `X^d`.
* `MvPolynomial.mem_restrictSupportIdeal_compl_Iic_iff`: that ideal consists of the polynomials
  with no monomial dividing `X^d`.
* `MvPolynomial.coeff_mul_prod_add_eq_ite`: for factors `Γ t * ∏_{ty j = t} X j + ζ t` whose
  corrections `ζ t`, multiplied by the variables of the earlier types, have no monomial dividing
  `∏_j X j`, the coefficients of `F` times their product at the monomials dividing `∏_j X j`
  vanish, except the top one, which is the constant term of `F * ∏_t Γ t`.
* `MvPolynomial.restrictSupport_inter`: `restrictSupport` on an intersection of exponent sets equals
  the intersection of the corresponding `restrictSupport` submodules.

## Provenance

`MvPolynomial.X_mem_colon_restrictSupportIdeal` follows `New.Selmer.X_mem_colon_nonDivisorIdeal`
in grh-lean (https://github.com/lsernau/grh-lean, at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/New/Congruences/FirstOrder/FittingBlock.lean`, generalized from the monomial `∏_j X_j` to
any exponent `d` with `d i ≤ 1`. `MvPolynomial.coeff_mul_prod_add_eq_ite` follows
`New.Selmer.coeff_mul_prod_of_mem_colon` in the same file, for any assignment of types to the
variables.
-/

public section

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R] {s : Set (σ →₀ ℕ)}

/-- The coordinates of a polynomial in `basisRestrictSupport` are its coefficients. -/
@[simp]
theorem basisRestrictSupport_repr_apply (p : restrictSupport R s) (c : s) :
    (basisRestrictSupport R s).repr p c = (p : MvPolynomial σ R).coeff c :=
  -- `basisRestrictSupport` is defined through `AddMonoidAlgebra.supportedEquivFinsupp`, which
  -- reads off coefficients.
  rfl

/-- The basis vectors of `basisRestrictSupport` are the monomials with coefficient `1`. -/
@[simp]
theorem basisRestrictSupport_apply_coe (c : s) :
    (basisRestrictSupport R s c : MvPolynomial σ R) = monomial (c : σ →₀ ℕ) 1 := by
  classical
  have hc : monomial (c : σ →₀ ℕ) (1 : R) ∈ restrictSupport R s := by simp
  suffices basisRestrictSupport R s c = ⟨_, hc⟩ from congrArg Subtype.val this
  refine (basisRestrictSupport R s).repr.injective (Finsupp.ext fun d ↦ ?_)
  simp [Finsupp.single_apply, coeff_monomial, Subtype.ext_iff]

/-- The basis vector of `basisRestrictSupport` at `c` is the monomial `X ^ c` with coefficient `1`,
as an element of `restrictSupport R s`. -/
theorem basisRestrictSupport_apply (c : s) :
    basisRestrictSupport R s c = ⟨monomial (c : σ →₀ ℕ) 1, by simp⟩ :=
  Subtype.ext (basisRestrictSupport_apply_coe c)

/-- Two polynomials supported on `s` whose coefficients agree on `s` are equal. -/
theorem eq_of_mem_restrictSupport_of_coeff_eq {p q : MvPolynomial σ R}
    (hp : p ∈ restrictSupport R s) (hq : q ∈ restrictSupport R s)
    (h : ∀ μ ∈ s, p.coeff μ = q.coeff μ) : p = q := by
  ext μ
  by_cases hμ : μ ∈ s
  · exact h μ hμ
  · have h0 {r : MvPolynomial σ R} (hr : r ∈ restrictSupport R s) : r.coeff μ = 0 := by
      by_contra hc
      exact hμ (hr (mem_support_iff.2 hc))
    rw [h0 hp, h0 hq]

/-- Elements of `restrictSupport R s` are determined by their coefficients on `s`. -/
theorem restrictSupport_ext {p q : restrictSupport R s}
    (h : ∀ μ ∈ s, (p : MvPolynomial σ R).coeff μ = (q : MvPolynomial σ R).coeff μ) : p = q :=
  Subtype.ext <| eq_of_mem_restrictSupport_of_coeff_eq p.property q.property h

/-- A submodule containing the unit monomials indexed by a polynomial's support contains it. -/
theorem mem_submodule_of_support {p : MvPolynomial σ R} {N : Submodule R (MvPolynomial σ R)}
    (h : ∀ α ∈ p.support, monomial α 1 ∈ N) : p ∈ N := by
  have hp : p ∈ restrictSupport R (p.support : Set (σ →₀ ℕ)) := (mem_restrictSupport_iff R).2 le_rfl
  rw [restrictSupport_eq_span] at hp
  exact Submodule.span_le.2 (Set.image_subset_iff.2 h) hp

variable (R s) in
/-- The rank of `restrictSupport R s` is the number of exponents in `s` (`0` if `s` is infinite).
-/
theorem finrank_restrictSupport [StrongRankCondition R] :
    Module.finrank R (restrictSupport R s) = Nat.card s :=
  Module.finrank_eq_nat_card_basis (basisRestrictSupport R s)

variable (R) in
/-- The rank of the polynomials supported on a finite set `T` of exponents is `#T`. -/
@[simp]
theorem finrank_restrictSupport_finset [StrongRankCondition R] (T : Finset (σ →₀ ℕ)) :
    Module.finrank R (restrictSupport R (T : Set (σ →₀ ℕ))) = T.card := by
  rw [finrank_restrictSupport, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- Changing coefficients along a ring map preserves a support restriction. -/
theorem map_mem_restrictSupport {S : Type*} [CommSemiring S] (f : R →+* S)
    {p : MvPolynomial σ R} (hp : p ∈ restrictSupport R s) : map f p ∈ restrictSupport S s :=
  (mem_restrictSupport_iff S).2 ((Finset.coe_subset.2 (support_map_subset f p)).trans hp)

variable (s) in
/-- Changing the coefficients of the polynomials supported on `s` along a ring map
`f : R →+* S`, as an `f`-semilinear map. -/
noncomputable def mapRestrictSupport {S : Type*} [CommSemiring S] (f : R →+* S) :
    restrictSupport R s →ₛₗ[f] restrictSupport S s where
  toFun p := ⟨map f p, map_mem_restrictSupport f p.property⟩
  map_add' p q := Subtype.ext (map_add (map f) (p : MvPolynomial σ R) q)
  map_smul' a p := Subtype.ext <| by simp [smul_eq_C_mul]

@[simp]
theorem coe_mapRestrictSupport_apply {S : Type*} [CommSemiring S] (f : R →+* S)
    (p : restrictSupport R s) : (mapRestrictSupport s f p : MvPolynomial σ S) = map f p :=
  (rfl)

/-- Changing coefficients sends the monomial basis to the monomial basis. -/
@[simp]
theorem mapRestrictSupport_basisRestrictSupport {S : Type*} [CommSemiring S] (f : R →+* S)
    (c : s) : mapRestrictSupport s f (basisRestrictSupport R s c) = basisRestrictSupport S s c :=
  Subtype.ext <| by simp

/-- The degree box `{μ | ∀ i, μ i ≤ d i}` supports exactly the polynomials of partial degrees
`degreeOf i ≤ d i`. -/
theorem mem_restrictSupport_iff_degreeOf_le {d : σ → ℕ} {p : MvPolynomial σ R} :
    p ∈ restrictSupport R {μ | ∀ i, μ i ≤ d i} ↔ ∀ i, p.degreeOf i ≤ d i := by
  simp only [mem_restrictSupport_iff, Set.subset_def, Finset.mem_coe, Set.mem_ofPred_eq,
    degreeOf_le_iff]
  exact ⟨fun h i μ hμ ↦ h μ hμ i, fun h μ hμ i ↦ h i μ hμ⟩

/-- If every exponent in `s` has `i`-th entry below `B > 0`, then so does the `i`-th partial degree
of every polynomial supported on `s`. -/
theorem degreeOf_lt_of_mem_restrictSupport {p : MvPolynomial σ R} (hp : p ∈ restrictSupport R s)
    {i : σ} {B : ℕ} (hB : 0 < B) (hs : ∀ μ ∈ s, μ i < B) : p.degreeOf i < B :=
  (degreeOf_lt_iff hB).2 fun μ hμ ↦ hs μ (hp hμ)

/-- In one variable, the polynomials supported on the box `{μ | μ default < N}` are those whose
image under `uniqueAlgEquiv` has degree below `N`. -/
theorem uniqueAlgEquiv_mem_degreeLT_iff [Unique σ] {N : ℕ} {p : MvPolynomial σ R} :
    uniqueAlgEquiv R σ p ∈ Polynomial.degreeLT R N ↔
      p ∈ restrictSupport R {μ : σ →₀ ℕ | μ default < N} := by
  rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero, mem_restrictSupport_iff]
  simp only [coeff_uniqueAlgEquiv]
  refine ⟨fun h μ hμ ↦ ?_, fun h m hm ↦ ?_⟩
  · by_contra hN
    have hμ0 := h (μ default) (not_lt.1 hN)
    rw [← Finsupp.unique_single μ] at hμ0
    exact mem_support_iff.1 hμ hμ0
  · by_contra hc
    have := h (mem_support_iff.2 hc)
    simp only [Set.mem_ofPred_eq, Finsupp.single_eq_same] at this
    omega

/-- In one variable, the box `{μ | μ default < N}` corresponds to `Polynomial.degreeLT R N` under
`uniqueAlgEquiv`. -/
theorem map_restrictSupport_uniqueAlgEquiv [Unique σ] (N : ℕ) :
    (restrictSupport R {μ : σ →₀ ℕ | μ default < N}).map (uniqueAlgEquiv R σ).toLinearMap =
      Polynomial.degreeLT R N := by
  ext q
  rw [Submodule.mem_map_equiv, ← uniqueAlgEquiv_mem_degreeLT_iff]
  exact iff_of_eq (congrArg (· ∈ _) ((uniqueAlgEquiv R σ).apply_symm_apply q))

/-- A polynomial of `n`-degree below `d` is supported on the exponents `μ` with `μ n < d`. -/
theorem mem_restrictSupport_of_degreeOf_lt {n : σ} {d : ℕ} {F : MvPolynomial σ R}
    (hF : F.degreeOf n < d) : F ∈ restrictSupport R {μ : σ →₀ ℕ | μ n < d} :=
  (mem_restrictSupport_iff (R := R)).mpr fun μ hμ ↦
    (degreeOf_lt_iff ((Nat.zero_le _).trans_lt hF)).mp hF μ hμ

/-- If `i ∈ s` and `d i ≤ 1`, then `X i` multiplies `∏_{j ∈ s} X j` into the ideal spanned by the
monomials that do not divide `X^d`: the product is a monomial in which `X i` occurs twice. -/
theorem X_mem_colon_restrictSupportIdeal {d : σ →₀ ℕ} {s : Finset σ} {i : σ} (hi : i ∈ s)
    (hd : d i ≤ 1) :
    (X i : MvPolynomial σ R) ∈
      (restrictSupportIdeal R (Set.Iic d)ᶜ (IsLowerSet.Iic d).compl).colon {∏ j ∈ s, X j} := by
  classical
  set d' : σ →₀ ℕ := Finsupp.single i 1 + ∑ j ∈ s, Finsupp.single j 1
  have hmon : X i * ∏ j ∈ s, X j = monomial d' (1 : R) := by
    simp only [d', X, ← monomial_sum_one, monomial_mul_monomial, one_mul]
  have hd' : ¬d' ≤ d := fun h ↦ by
    have h := h i
    simp [d', hi, Finsupp.single_apply] at h
    omega
  rw [Submodule.mem_colon_singleton, smul_eq_mul, hmon]
  intro e he
  rwa [Finset.mem_singleton.1 (support_monomial_subset he)]

/-- The ideal spanned by the monomials that do not divide `X^d` consists of the polynomials with
no monomial dividing `X^d`. -/
theorem mem_restrictSupportIdeal_compl_Iic_iff {d : σ →₀ ℕ} {p : MvPolynomial σ R} :
    p ∈ restrictSupportIdeal R (Set.Iic d)ᶜ (IsLowerSet.Iic d).compl ↔ ∀ e ≤ d, p.coeff e = 0 := by
  rw [← Submodule.restrictScalars_mem R, restrictScalars_restrictSupportIdeal,
    mem_restrictSupport_iff]
  refine ⟨fun h e he ↦ notMem_support_iff.1 fun hs ↦ h hs he, fun h e he hed ↦ ?_⟩
  exact mem_support_iff.1 he (h e hed)

/-- **Leading coefficients of triangular products.** Let each variable `j` have a type `ty j`
in a finite linear order, and let `ζ t` be corrections such that `ζ t * ∏_{ty j < t} X j` has no
monomial dividing `∏_j X j`. Then, at every monomial `X^e` dividing `∏_j X j`, the coefficient of
`F * ∏_t (Γ t * ∏_{ty j = t} X j + ζ t)` is `0`, except at `∏_j X j` itself, where it is the
constant term of `F * ∏_t Γ t`. -/
theorem coeff_mul_prod_add_eq_ite {R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    {T : Type*} [Fintype T] [LinearOrder T] (ty : σ → T) (F : MvPolynomial σ R)
    {Γ ζ : T → MvPolynomial σ R}
    (hζ : ∀ t, ∀ e ≤ ∑ j, Finsupp.single j 1, (ζ t * ∏ j with ty j < t, X j).coeff e = 0)
    {e : σ →₀ ℕ} (he : e ≤ ∑ j, Finsupp.single j 1) :
    (F * ∏ t, (Γ t * ∏ j with ty j = t, X j + ζ t)).coeff e =
      if e = ∑ j, Finsupp.single j 1 then constantCoeff (F * ∏ t, Γ t) else 0 := by
  classical
  set d : σ →₀ ℕ := ∑ j, Finsupp.single j 1
  -- The variables of the types `t' < t` are those `j` with `ty j < t`.
  have hfib (t : T) : ∏ t' ∈ Finset.univ with t' < t, ∏ j with ty j = t',
      (X j : MvPolynomial σ R) = ∏ j with ty j < t, X j := by
    rw [← Finset.prod_fiberwise_of_maps_to (s := {j | ty j < t}) (t := {t' | t' < t}) (g := ty)
      (fun j hj ↦ by simpa using hj)]
    refine Finset.prod_congr rfl fun t' ht' ↦ Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ ⟨h ▸ by simpa using ht', h⟩, And.right⟩
  have hmem := Ideal.prod_mul_add_sub_prod_mul_prod_mem
    (I := restrictSupportIdeal R (Set.Iic d)ᶜ (IsLowerSet.Iic d).compl) (Γ := Γ)
    (m := fun t ↦ ∏ j with ty j = t, (X j : MvPolynomial σ R)) (ζ := ζ) Finset.univ
    fun t _ ↦ by rw [hfib t]; exact mem_restrictSupportIdeal_compl_Iic_iff.2 (hζ t)
  have hcoeff := mem_restrictSupportIdeal_compl_Iic_iff.1 (Ideal.mul_mem_left _ F hmem) e he
  rw [mul_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_eq_zero] at hcoeff
  -- The product of all the variables is the monomial `X^d`.
  have hmon : ∏ t, ∏ j with ty j = t, (X j : MvPolynomial σ R) = monomial d 1 := by
    rw [Finset.prod_fiberwise]
    simp only [d, X, ← monomial_sum_one]
  rw [hcoeff, hmon, ← mul_assoc, coeff_mul_monomial', mul_one]
  by_cases hed : e = d
  · simp [hed, constantCoeff_eq]
  · have hde : ¬d ≤ e := fun h ↦ hed (le_antisymm he h)
    simp [hed, hde]

/-- The restricted-support submodule of an intersection of exponent sets is the intersection of the
corresponding restricted-support submodules. -/
theorem restrictSupport_inter (s t : Set (σ →₀ ℕ)) :
    restrictSupport R (s ∩ t) = restrictSupport R s ⊓ restrictSupport R t :=
  Submodule.ext fun p ↦ by
    simp only [Submodule.mem_inf, mem_restrictSupport_iff, Set.subset_inter_iff]

/-! ### Examples -/

/-- Mathlib's `restrictDegree σ R m` is by definition the degree box of the constant bound `m`, so
it consists of the polynomials all of whose partial degrees are at most `m`. -/
example {m : ℕ} {p : MvPolynomial σ R} : p ∈ restrictDegree σ R m ↔ ∀ i, p.degreeOf i ≤ m :=
  mem_restrictSupport_iff_degreeOf_le

end MvPolynomial
