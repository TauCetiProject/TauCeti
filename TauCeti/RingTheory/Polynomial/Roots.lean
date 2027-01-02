/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Multiset.UnionInter
public import TauCeti.Data.Multiset.Rel
public import TauCeti.RingTheory.Polynomial.Vieta
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Data.Fintype.Fiber.Basic

/-!
# Root sets and multiplicities

This file records several facts about the roots of a polynomial, either in its coefficient field
or after base change to a domain `E`.

First, the root set of a product of polynomials whose base changes to `E` are nonzero is the
union of the root sets of the factors. This is the lemma that decomposes the roots of a
polynomial along a factorisation, for instance the roots of a monic integer polynomial along its
monic irreducible factors. The same holds for the distinct roots of a finite product.
For a separable product, the root sets of the factors are pairwise disjoint.

Second, dividing a polynomial by the linear factor of a simple root removes exactly that root
from the root set. Here `a` only has to be a simple root in `E`: `f a` vanishes and `f' a` does
not vanish after mapping to `E`, so the map `F → E` need not be injective.

Third, translating the variable moves the roots: the roots of `f(X + t)` are the points `x`
with `x + t` a root of `f`, so `x ↦ x + t` is a bijection between the two root sets, and
`f(X + t)` is separable exactly when `f` is.

Fourth, if every root of a nonzero polynomial is among a family of points `θ i`, then its roots
are exactly the `θ i` in which it has positive multiplicity. Over a domain, a nonzero polynomial
has at least `k` roots, counted with multiplicity, exactly when it is divisible by a product of
`k` linear factors `X - x j`.

Fifth, the roots of a product of linear factors over a finite family are the values of the
family, so the multiplicity of a value is the size of its fibre, and those of a product of
powers of linear factors are the values taken with the exponents as multiplicities. So a product
of values `g y` over the roots `y` of such a polynomial in an extension, for instance the
polynomial with linear factors `X - χ y` for a character `χ`, can be computed directly from the
factorization over the ground ring. For split monic polynomials, a relation `Multiset.Rel r`
between the root multisets is the same as a pair of enumerations of the roots, indexed by
`Fin f.natDegree`, factoring the two polynomials into linear factors with entries of equal index
related by `r`.

Finally, the roots of a polynomial gcd form the multiset intersection of the roots of its
inputs. So when the inputs split, the degree of their gcd counts their common roots, each with
the minimum of its two multiplicities. In characteristic zero this identifies the degree lost to
the gcd with the derivative as the number of distinct roots.

Over an algebraically closed field, the product of the `m`-th roots of `s` is read off from the
constant coefficient of `X ^ m - s`.

## Main results

* `Polynomial.nodup_roots_of_forall_derivative_eval_ne_zero`: nonvanishing of the derivative at
  every rational root suffices for the rational root multiset to have no repetitions.
* `Polynomial.rootSet_mul`: the root set of a product of polynomials whose base changes to `E` are
  nonzero is the union of the root sets of the factors.
* `Polynomial.roots_prod_toFinset`: the distinct roots of a finite product of nonzero polynomials
  are those of the factors together.
* `Polynomial.aroots_prod_toFinset`: the distinct roots of a finite product of polynomials whose
  base changes to `E` are nonzero are those of the factors together.
* `Polynomial.exists_mem_aroots_of_degree_pos`: a polynomial of positive degree has a root in
  every algebraically closed field into which its coefficients embed.
* `Polynomial.Separable.pairwiseDisjoint_rootSet`: the factors of a separable product have
  pairwise disjoint root sets.
* `Polynomial.rootSet_divByMonic_X_sub_C`: if `f a = 0` and `f' a ≠ 0` in `E`, then the roots of
  `f /ₘ (X - C a)` are the roots of `f` other than `a`.
* `Polynomial.rootSet_comp_X_add_C`: the roots of `f(X + t)` are the roots of `f` moved by `-t`.
* `Polynomial.rootSetCompXAddCEquiv`: the bijection `x ↦ x + t` from the roots of `f(X + t)` to
  the roots of `f`.
* `Polynomial.separable_comp_X_add_C_iff`: `f(X + t)` is separable exactly when `f` is.
* `Polynomial.finite_setOf_not_isCoprime_comp_X_add_C_mul`: over a field, for nonzero `f`, `g` and
  `a ≠ b`, the translates `f(X + s a)` and `g(X + s b)` fail to be coprime for only finitely many
  `s`.
* `Polynomial.finite_setOf_not_isCoprime_comp_X_add_C`: over a field of characteristic zero,
  nonzero `f(X)` and `g(X + h)` fail to be coprime for only finitely many `h ∈ ℕ`.
* `Polynomial.isRoot_iff_of_rootMultiplicity`: if every root of a nonzero polynomial is among
  the `θ i`, then its roots are the `θ i` in which it has positive multiplicity.
* `Polynomial.le_card_roots_iff_exists_prod_X_sub_C_dvd`: a nonzero polynomial over a domain has
  at least `k` roots exactly when it is divisible by a product of `k` linear factors.
* `Polynomial.roots_prod_X_sub_C_map`: the roots of a product of linear factors over a finite
  family are the values of the family.
* `Polynomial.rootMultiplicity_prod_X_sub_C_map`: the multiplicity of `z` as a root of such a
  product is the number of indices at which the family takes the value `z`.
* `Polynomial.roots_prod_X_sub_C_pow`: the roots of `∏ i ∈ s, (X - x i) ^ l i` are the values
  `x i` with multiplicities `l i`.
* `Polynomial.prod_map_aroots_prod_X_sub_C_pow`: the product of `g y` over the roots `y` in `E`,
  with multiplicity, of `∏ i ∈ s, (X - x i) ^ l i` is `∏ i ∈ s, g (x i) ^ l i`.
* `Polynomial.exists_perm_of_prod_X_sub_C_eq_prod_X_sub_C`: over an integral domain, equal finite
  products `∏ i, (X - C (y i))` and `∏ i, (X - C (y' i))` have root tuples differing by a
  permutation.
* `Polynomial.roots_C_mul_prod_X_sub_C`: the roots of a nonzero constant times a product of
  linear factors over a finite family are the values of the family.
* `Polynomial.roots_eq_map_of_eq_C_mul_prod_X_sub_C`: the same for a nonzero polynomial presented
  as its leading coefficient times such a product.
* `Polynomial.Splits.eq_C_leadingCoeff_mul_prod_X_sub_C`: a separable split polynomial over a domain
  is its leading coefficient times the product of the `X - x` over its set of roots.
* `Polynomial.prod_one_sub_C_inv_mul_X_eq_C_mul_prod_X_sub_C`: over a field, a finite product of
  normalised factors `1 - αᵢ⁻¹ X` with nonzero `αᵢ` factors as `C (∏ (-αᵢ)⁻¹) * ∏ (X - C αᵢ)`.
* `Polynomial.Monic.rel_roots_iff_exists_prod_X_sub_C`: for split monic polynomials, the root
  multisets are related by `Multiset.Rel r` exactly when the polynomials factor over enumerations
  of their roots with entries of equal index related by `r`.
* `Polynomial.rootMultiplicity_gcd`: a root's multiplicity in a gcd is the minimum of its
  multiplicities in the two inputs.
* `Polynomial.card_roots_inter_eq_sum_min_rootMultiplicity`: the common roots counted with
  multiplicity in the multiset intersection are counted with the minimum of their two
  multiplicities.
* `Polynomial.natDegree_gcd_eq_card_roots_inter_of_splits`: the degree of the gcd of two nonzero
  polynomials, one of them split, is the number of their common roots counted with the minimum
  of their multiplicities.
* `Polynomial.natDegree_gcd_eq_card_aroots_inter`: the same count for the common roots in an
  algebraically closed field of two polynomials over a field `k`, with the gcd taken over `k`.
* `Polynomial.natDegree_sub_natDegree_gcd_derivative_eq_card_roots_toFinset`: over an
  algebraically closed field of characteristic zero, degree minus the degree of the derivative
  gcd counts distinct roots.
* `Polynomial.natDegree_sub_natDegree_gcd_derivative_eq_card_aroots_toFinset`: the same count for
  the distinct roots in such a field of a polynomial over a field `k`, with the gcd taken over
  `k`.
* `Polynomial.prod_nthRoots`: over an algebraically closed field, the product of the `m`-th roots
  of `s` is `(-1) ^ (m + 1) * s`.

## References

`Polynomial.prod_map_aroots_prod_X_sub_C_pow` is adapted from
`src/Lib/LocalGL/Green/LabelCharacters.lean` and
`src/Lib/GaloisRep/LocalGlobal/LabelCompatibility.lean` of the community Riemann Hypothesis
repository at `bc0e48a9c6` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace Polynomial

open Finset

variable {F : Type*} [CommRing F] {E : Type*} [CommRing E] [IsDomain E] [Algebra F E] {f : F[X]}

/-- If the derivative is nonzero at every rational root, the rational root multiset has no
repetitions. Unlike separability, this imposes no condition on roots in larger fields. -/
theorem nodup_roots_of_forall_derivative_eval_ne_zero [IsDomain F]
    (h : ∀ x ∈ f.roots, f.derivative.eval x ≠ 0) : f.roots.Nodup := by
  classical
  refine Multiset.nodup_iff_count_le_one.mpr fun x ↦ ?_
  by_cases hx : x ∈ f.roots
  · have hd : f.derivative ≠ 0 := fun he ↦ h x hx (by simp [he])
    have hm := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero f x hd
    rw [rootMultiplicity_eq_zero (h x hx)] at hm
    rw [count_roots]
    omega
  · simp [Multiset.count_eq_zero_of_notMem hx]

/-- The root set of a product of polynomials is the union of the root sets of the factors,
provided neither factor vanishes after base change to `E`. -/
@[simp]
theorem rootSet_mul {g : F[X]} (hf : f.map (algebraMap F E) ≠ 0)
    (hg : g.map (algebraMap F E) ≠ 0) : (f * g).rootSet E = f.rootSet E ∪ g.rootSet E := by
  ext x
  simp only [Set.mem_union, mem_rootSet', Polynomial.map_mul, map_mul, mul_eq_zero, ne_eq, hf, hg,
    or_self, not_false_eq_true, true_and]

/-- The distinct roots of a finite product of nonzero polynomials are those of the factors
together. -/
theorem roots_prod_toFinset [IsDomain F] [DecidableEq F]
    {ι : Type*} (s : Finset ι)
    (f : ι → F[X]) (hf : ∀ k ∈ s, f k ≠ 0) :
    (s.prod f).roots.toFinset = s.biUnion fun k ↦ (f k).roots.toFinset := by
  classical
  rw [roots_prod _ _ (Finset.prod_ne_zero_iff.mpr hf), Finset.bind_toFinset, s.val_toFinset]

/-- The distinct roots in `E` of a finite product of polynomials are those of the factors together,
provided no factor vanishes after base change to `E`. -/
theorem aroots_prod_toFinset [DecidableEq E] {ι : Type*} (s : Finset ι)
    (f : ι → F[X]) (hf : ∀ k ∈ s, (f k).map (algebraMap F E) ≠ 0) :
    ((∏ k ∈ s, f k).aroots E).toFinset = s.biUnion fun k ↦ ((f k).aroots E).toFinset := by
  ext z
  simp only [Multiset.mem_toFinset, Finset.mem_biUnion, mem_aroots', Polynomial.map_prod,
    Finset.prod_ne_zero_iff.2 hf, ne_eq, not_false_eq_true, true_and, map_prod,
    Finset.prod_eq_zero_iff]
  exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, hk, hf k hk, h⟩, fun ⟨k, hk, _, h⟩ ↦ ⟨k, hk, h⟩⟩

/-- A polynomial of positive degree has a root in every algebraically closed field `Ω` into which
its coefficient ring embeds. -/
theorem exists_mem_aroots_of_degree_pos {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra F Ω]
    [FaithfulSMul F Ω] (hf : 0 < f.degree) : ∃ α : Ω, α ∈ f.aroots Ω := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero Ω f hf.ne'
  refine ⟨α, mem_aroots'.2 ⟨?_, hα⟩⟩
  exact (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective F Ω)).2
    (ne_zero_of_degree_gt hf)

/-- The factors of a separable product have pairwise disjoint root sets: a common root of two
factors would be a repeated root of the product. Together with `Polynomial.rootSet_prod`, the
root set of the product is the disjoint union of the root sets of the factors. -/
theorem Separable.pairwiseDisjoint_rootSet {ι : Type*} {s : Finset ι}
    {g : ι → F[X]} (hsep : (∏ i ∈ s, g i).Separable) :
    (s : Set ι).PairwiseDisjoint fun i => (g i).rootSet E := by
  classical
  intro i hi j hj hij
  refine Set.disjoint_left.mpr fun y hyi hyj => ?_
  have hdvd : g i * g j ∣ ∏ k ∈ s, g k := by
    rw [← Finset.prod_pair hij]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.insert_subset hi (by simpa using hj))
  obtain ⟨a, b, hab⟩ := (hsep.of_dvd hdvd).isCoprime
  have := congrArg (aeval y) hab
  simp [(mem_rootSet'.mp hyi).2, (mem_rootSet'.mp hyj).2] at this

/-- Removing the linear factor of a simple root `a` removes exactly that root: if, in `E`, `f a`
vanishes and `f' a` does not, then the roots of `f /ₘ (X - C a)` in `E` are the roots of `f`
other than `a`. -/
@[simp]
theorem rootSet_divByMonic_X_sub_C {a : F} (ha : algebraMap F E (f.eval a) = 0)
    (ha' : algebraMap F E (f.derivative.eval a) ≠ 0) :
    (f /ₘ (X - C a)).rootSet E = f.rootSet E \ {algebraMap F E a} := by
  -- `a` is not a root of the quotient in `E`: the quotient takes the value `f' a` there.
  have hq := congrArg (eval a) (divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative f a)
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hq
  have hq0 : aeval (algebraMap F E a) (f /ₘ (X - C a)) ≠ 0 := by
    rwa [aeval_algebraMap_apply_eq_algebraMap_eval, hq]
  -- In `E`, `f = (X - C a) * (f /ₘ (X - C a))`, since the remainder `f a` vanishes there.
  have hmap : ((X - C a) * (f /ₘ (X - C a))).map (algebraMap F E) = f.map (algebraMap F E) := by
    rw [X_sub_C_mul_divByMonic_eq_sub_modByMonic, modByMonic_X_sub_C_eq_C_eval,
      Polynomial.map_sub, map_C, ha, C_0, sub_zero]
  -- So the roots of `f` are those of the two factors.
  have hsplit : f.rootSet E = (X - C a).rootSet E ∪ (f /ₘ (X - C a)).rootSet E := by
    rw [← rootSet_map E E f, ← hmap, rootSet_map, rootSet_mul ((monic_X_sub_C a).map _).ne_zero
      fun h ↦ hq0 (by rw [← eval_map_algebraMap, h, eval_zero])]
  -- The linear factor contributes only `a`, which is not a root of the quotient.
  ext x
  rw [hsplit]
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff, (monic_X_sub_C a).mem_rootSet,
    map_sub, aeval_X, aeval_C, sub_eq_zero]
  constructor
  · exact fun hx ↦ ⟨Or.inr hx, fun hxa ↦ hq0 (hxa ▸ aeval_eq_zero_of_mem_rootSet hx)⟩
  · rintro ⟨hxa | hx, hxa'⟩
    · exact absurd hxa hxa'
    · exact hx

/-- The roots of `f(X + t)` are the points `x` with `x + t` a root of `f`. -/
theorem rootSet_comp_X_add_C (f : F[X]) (t : F) :
    (f.comp (X + C t)).rootSet E = (· + algebraMap F E t) ⁻¹' f.rootSet E := by
  ext x
  simp [mem_rootSet', map_comp, comp_X_add_C_ne_zero_iff, aeval_comp]

/-- The bijection `x ↦ x + t` from the roots of `f(X + t)` to the roots of `f`. -/
def rootSetCompXAddCEquiv (f : F[X]) (t : F) (E : Type*) [CommRing E]
    [IsDomain E] [Algebra F E] :
    (f.comp (X + C t)).rootSet E ≃ f.rootSet E :=
  (Equiv.addRight (algebraMap F E t)).subtypeEquiv fun x => by
    rw [rootSet_comp_X_add_C, Set.mem_preimage, Equiv.coe_addRight]

/-- The bijection `Polynomial.rootSetCompXAddCEquiv` adds `t`. -/
@[simp]
theorem coe_rootSetCompXAddCEquiv_apply (f : F[X]) (t : F)
    (x : (f.comp (X + C t)).rootSet E) :
    (rootSetCompXAddCEquiv f t E x : E) = x + algebraMap F E t :=
  (rfl)

/-- The inverse of `Polynomial.rootSetCompXAddCEquiv` subtracts `t`. -/
@[simp]
theorem coe_rootSetCompXAddCEquiv_symm_apply (f : F[X]) (t : F)
    (x : f.rootSet E) :
    ((rootSetCompXAddCEquiv f t E).symm x : E) = x - algebraMap F E t := by
  obtain ⟨y, rfl⟩ := (rootSetCompXAddCEquiv f t E).surjective x
  simp

/-- Translating the variable preserves separability. -/
theorem Separable.comp_X_add_C (hf : f.Separable) (t : F) :
    (f.comp (X + C t)).Separable := by
  rw [Separable, derivative_comp, derivative_X_add_C, one_mul]
  exact IsCoprime.map hf (compRingHom (X + C t))

/-- `f(X + t)` is separable exactly when `f` is. -/
@[simp]
theorem separable_comp_X_add_C_iff {t : F} :
    (f.comp (X + C t)).Separable ↔ f.Separable := by
  refine ⟨fun h => ?_, fun h => h.comp_X_add_C t⟩
  simpa [comp_assoc, add_assoc] using h.comp_X_add_C (-t)

/-- For nonzero polynomials `f` and `g` over a field `K` and `a ≠ b` in `K`, the translates
`f(X + s a)` and `g(X + s b)` fail to be coprime for only finitely many `s ∈ K`. -/
theorem finite_setOf_not_isCoprime_comp_X_add_C_mul {K : Type*} [Field K] {f g : K[X]}
    (hf : f ≠ 0) (hg : g ≠ 0) {a b : K} (hab : a ≠ b) :
    {s : K | ¬IsCoprime (f.comp (X + C (s * a))) (g.comp (X + C (s * b)))}.Finite := by
  -- a common root `α` in an algebraic closure gives the roots `u = α + s a` of `f` and
  -- `v = α + s b` of `g`, and then `s = (u - v) / (a - b)`
  let A := AlgebraicClosure K
  refine ((Set.Finite.image2 (fun u v ↦ (u - v) / algebraMap K A (a - b)) (f.rootSet_finite A)
    (g.rootSet_finite A)).preimage (algebraMap K A).injective.injOn).subset fun s hs ↦ ?_
  obtain ⟨α, hα⟩ := not_forall.1 (mt (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K A _ _).2 hs)
  simp only [not_or, not_not, aeval_comp, map_add, aeval_X, aeval_C] at hα
  refine Set.mem_image2.2 ⟨_, (mem_rootSet_of_ne hf).2 hα.1, _, (mem_rootSet_of_ne hg).2 hα.2, ?_⟩
  rw [div_eq_iff ((_root_.map_ne_zero _).2 (sub_ne_zero.2 hab)), add_sub_add_left_eq_sub, ← map_sub,
    ← mul_sub, map_mul]

/-- In characteristic zero, two nonzero polynomials `f` and `g` have a common factor
`gcd (f(X), g(X + h)) ≠ 1` for only finitely many `h ∈ ℕ`. -/
theorem finite_setOf_not_isCoprime_comp_X_add_C {K : Type*} [Field K] [CharZero K]
    {f g : K[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    {h : ℕ | ¬IsCoprime f (g.comp (X + C (h : K)))}.Finite := by
  simpa using (finite_setOf_not_isCoprime_comp_X_add_C_mul hf hg (zero_ne_one' K)).preimage
    (Nat.cast_injective (R := K)).injOn

/-- If every root of a nonzero polynomial `p` is some `θ i`, and the multiplicity of each `θ i`
as a root of `p` is `m i`, then the roots of `p` are the `θ i` with `0 < m i`. -/
theorem isRoot_iff_of_rootMultiplicity {ι : Type*} {p : F[X]} {θ : ι → F}
    {m : ι → ℕ} (hm : ∀ i, p.rootMultiplicity (θ i) = m i)
    (hθ : ∀ t, p.IsRoot t → ∃ i, θ i = t) (hp : p ≠ 0) (t : F) :
    p.IsRoot t ↔ ∃ i, θ i = t ∧ 0 < m i := by
  refine ⟨fun ht ↦ ?_, fun ⟨i, hi, hpos⟩ ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := hθ t ht
    exact ⟨i, rfl, hm i ▸ (rootMultiplicity_pos hp).2 ht⟩
  · rw [← hi, ← rootMultiplicity_pos hp, hm i]
    exact hpos

/-- A nonzero polynomial over a domain has at least `k` roots, counted with multiplicity, exactly
when it is divisible by `∏ j, (X - x j)` for some `x : Fin k → R`. This is
`Multiset.prod_X_sub_C_dvd_iff_le_roots` with the submultiset of roots listed by `Fin k`. -/
theorem le_card_roots_iff_exists_prod_X_sub_C_dvd {R : Type*} [CommRing R]
    [IsDomain R] {p : R[X]} (hp : p ≠ 0) {k : ℕ} :
    k ≤ p.roots.card ↔ ∃ x : Fin k → R, (∏ j, (X - C (x j))) ∣ p := by
  have key (x : Fin k → R) :
      ∏ j, (X - C (x j)) = ((univ.val.map x).map fun a ↦ X - C a).prod := by
    rw [prod_eq_multiset_prod, Multiset.map_map, Function.comp_def]
  constructor
  · -- List the first `k` roots.
    intro h
    set l := p.roots.toList
    have hl : k ≤ l.length := by simpa [l] using h
    refine ⟨fun j ↦ l[j.val], ?_⟩
    rw [key, Multiset.prod_X_sub_C_dvd_iff_le_roots hp, Fin.univ_val_map]
    conv_rhs => rw [← Multiset.coe_toList p.roots]
    have : List.ofFn (fun j : Fin k ↦ l[j.val]) = l.take k :=
      List.ext_getElem (by simp; omega) fun i _ _ ↦ by simp
    rw [this]
    exact Multiset.coe_le.2 (List.take_sublist k l).subperm
  · rintro ⟨x, hx⟩
    rw [key] at hx
    have := roots.le_of_dvd hp hx
    rw [roots_multiset_prod_X_sub_C] at this
    simpa using Multiset.card_le_card this

section Rel

variable [IsDomain F]

/-- The roots of the product of the linear factors of a finite family are the values of the
family, with multiplicity. -/
@[simp]
theorem roots_prod_X_sub_C_map {ι : Type*} (s : Finset ι) (x : ι → F) :
    (∏ i ∈ s, (X - C (x i))).roots = s.val.map x := by
  simp [roots_prod, X_sub_C_ne_zero, prod_ne_zero_iff]

/-- **Fibre size is root multiplicity.** The multiplicity of `z` as a root of the product of the
linear factors of a finite family is the number of indices at which the family takes the value
`z`. The family need not be injective. -/
theorem rootMultiplicity_prod_X_sub_C_map [DecidableEq F] {ι : Type*} (s : Finset ι) (x : ι → F)
    (z : F) : (∏ i ∈ s, (X - C (x i))).rootMultiplicity z = #{i ∈ s | x i = z} := by
  rw [← count_roots, roots_prod_X_sub_C_map, Multiset.count_map, Finset.card_def,
    Finset.filter_val]
  simp_rw [eq_comm]

/-- The roots of a product of powers of linear factors over a finite family are the values of the
family, each with the exponent of its factor as multiplicity: the version with multiplicities of
`Polynomial.roots_prod_X_sub_C_map`. -/
@[simp]
theorem roots_prod_X_sub_C_pow {ι : Type*} (s : Finset ι) (x : ι → F) (l : ι → ℕ) :
    (∏ i ∈ s, (X - C (x i)) ^ l i).roots = ∑ i ∈ s, l i • ({x i} : Multiset F) := by
  rw [roots_prod _ _ (prod_ne_zero_iff.2 fun i _ ↦ pow_ne_zero _ (X_sub_C_ne_zero _))]
  simp only [Multiset.bind, Multiset.join, roots_pow, roots_X_sub_C, Finset.sum_eq_multiset_sum]

omit [IsDomain F] in
/-- The product of `g y` over the roots `y` in `E`, with multiplicity, of
`∏ i ∈ s, (X - x i) ^ l i` is `∏ i ∈ s, g (x i) ^ l i`, with `x i` mapped into `E`. Neither `x`
nor `g` need be injective. Taking `g y = X - C (χ y)` computes the polynomial obtained by applying
a function `χ` to the roots. -/
theorem prod_map_aroots_prod_X_sub_C_pow {ι M : Type*} [CommMonoid M] (s : Finset ι)
    (x : ι → F) (l : ι → ℕ) (g : E → M) :
    (((∏ i ∈ s, (X - C (x i)) ^ l i).aroots E).map g).prod =
      ∏ i ∈ s, g (algebraMap F E (x i)) ^ l i := by
  rw [aroots, Polynomial.map_prod]
  simp_rw [Polynomial.map_pow, Polynomial.map_sub, map_X, map_C]
  rw [roots_prod_X_sub_C_pow, ← Multiset.coe_mapAddMonoidHom, map_sum, Multiset.prod_sum]
  simp [Multiset.map_nsmul, Multiset.prod_nsmul]

/-- **Uniqueness of linear factorization up to permutation.** Over an integral domain `F`, if two
finite products `∏ i, (X - C (y i))` and `∏ i, (X - C (y' i))` are equal, then `y'` is a
permutation of `y`. -/
theorem exists_perm_of_prod_X_sub_C_eq_prod_X_sub_C {ι : Type*} [Fintype ι] {y y' : ι → F}
    (h : ∏ i : ι, (X - C (y i)) = ∏ i : ι, (X - C (y' i))) :
    ∃ σ : Equiv.Perm ι, ∀ i : ι, y' i = y (σ i) := by
  have hroots : Finset.univ.val.map y' = Finset.univ.val.map y := by
    simpa [roots_prod_X_sub_C_map] using congrArg roots h.symm
  obtain ⟨σ, hσ⟩ := Function.exists_perm_of_map_univ_eq hroots
  exact ⟨σ, fun i ↦ (congrFun hσ i).symm⟩

/-- The roots of a nonzero constant times the product of the linear factors of a finite family are
the values of the family, with multiplicity. -/
theorem roots_C_mul_prod_X_sub_C {ι : Type*} (s : Finset ι) (x : ι → F) {c : F}
    (hc : c ≠ 0) : (C c * ∏ i ∈ s, (X - C (x i))).roots = s.val.map x := by
  rw [roots_C_mul _ hc, roots_prod_X_sub_C_map]

/-- The roots of a nonzero polynomial presented as its leading coefficient times the product of the
linear factors of a finite family are the values of the family, with multiplicity. -/
theorem roots_eq_map_of_eq_C_mul_prod_X_sub_C {ι : Type*} {s : Finset ι}
    {x : ι → F} {p : F[X]} (hp : p ≠ 0) (hpx : p = C p.leadingCoeff * ∏ i ∈ s, (X - C (x i))) :
    p.roots = s.val.map x := by
  rw [hpx]
  exact roots_C_mul_prod_X_sub_C s x (leadingCoeff_ne_zero.2 hp)

/-- A separable split polynomial over a domain whose set of roots is the finite set `s` is its
leading coefficient times `∏ x ∈ s, (X - x)`. -/
theorem Splits.eq_C_leadingCoeff_mul_prod_X_sub_C {p : F[X]} (hp : p.Splits) (hsep : p.Separable)
    {s : Finset F} (h : ∀ x, x ∈ s ↔ p.eval x = 0) :
    p = C p.leadingCoeff * ∏ x ∈ s, (X - C x) := by
  have hroots : p.roots = s.val :=
    (Multiset.Nodup.ext (nodup_roots hsep) s.nodup).2 fun x ↦ by
      rw [mem_roots hsep.ne_zero, IsRoot.def, Finset.mem_val, h]
  conv_lhs => rw [hp.eq_prod_roots, hroots]
  rw [Finset.prod_eq_multiset_prod]

/-- **Matching roots as a multiset relation.** For split monic polynomials `f` and `g`, the root
multisets are related by `Multiset.Rel r` exactly when `f` and `g` are the products of the linear
factors of enumerations `a` and `b` of their roots, indexed by `Fin f.natDegree`, with
`r (a i) (b i)` for every `i`. -/
theorem Monic.rel_roots_iff_exists_prod_X_sub_C {f g : F[X]} (hf : f.Monic)
    (hg : g.Monic) (hfs : f.Splits) (hgs : g.Splits) {r : F → F → Prop} :
    f.roots.Rel r g.roots ↔ ∃ a b : Fin f.natDegree → F,
      f = ∏ i, (X - C (a i)) ∧ g = ∏ i, (X - C (b i)) ∧ ∀ i, r (a i) (b i) := by
  refine ⟨fun h => ?_, fun ⟨a, b, hfa, hgb, hab⟩ => ?_⟩
  · obtain ⟨n, a, b, hfa, hgb, hab⟩ := Multiset.rel_iff_exists_fin.1 h
    obtain rfl : n = f.natDegree := by simp [hfs.natDegree_eq_card_roots, hfa]
    exact ⟨a, b, eq_prod_X_sub_C_of_monic_of_roots_eq hf (by simp) hfa,
      eq_prod_X_sub_C_of_monic_of_roots_eq hg (by simp [hgs.natDegree_eq_card_roots, hgb]) hgb,
      hab⟩
  · exact Multiset.rel_iff_exists_fin.2 ⟨_, a, b,
      (congrArg roots hfa).trans (roots_prod_X_sub_C_map _ a),
      (congrArg roots hgb).trans (roots_prod_X_sub_C_map _ b), hab⟩

end Rel

/-- Over a field, a finite product of factors `1 - αᵢ⁻¹ X` with nonzero `αᵢ` equals
`C (∏ (-αᵢ)⁻¹) * ∏ (X - C αᵢ)`. -/
theorem prod_one_sub_C_inv_mul_X_eq_C_mul_prod_X_sub_C {K ι : Type*} [Field K]
    (s : Finset ι) {α : ι → K} (hα : ∀ i ∈ s, α i ≠ 0) :
    ∏ i ∈ s, (1 - C (α i)⁻¹ * X) =
      C (∏ i ∈ s, (-α i)⁻¹) * ∏ i ∈ s, (X - C (α i)) := by
  have hfac : ∀ i ∈ s, 1 - C (α i)⁻¹ * X = C (-α i)⁻¹ * (X - C (α i)) := fun i hi ↦ by
    simp [mul_sub, ← C_mul, hα i hi, inv_neg, neg_add_eq_sub]
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, map_prod]

section Inter

variable [IsDomain F] [DecidableEq F]

/-- The size of the multiset intersection of the roots of two polynomials is the sum, over their
distinct common roots, of the minimum of the two multiplicities. -/
theorem card_roots_inter_eq_sum_min_rootMultiplicity (p q : F[X]) :
    Multiset.card (p.roots ∩ q.roots) =
      ∑ x ∈ p.roots.toFinset ∩ q.roots.toFinset,
        min (p.rootMultiplicity x) (q.rootMultiplicity x) := by
  rw [← Multiset.sum_count_eq_card (s := p.roots.toFinset ∩ q.roots.toFinset)
    fun x hx => by simpa using Multiset.mem_inter.mp hx]
  simp [Multiset.count_inter, count_roots]

end Inter

section GCD

variable {K : Type*} [Field K] [DecidableEq K]

/-- The multiplicity of a root in the gcd of two nonzero polynomials is the minimum of its
multiplicities in the two polynomials. -/
theorem rootMultiplicity_gcd (p q : K[X]) (hp : p ≠ 0) (hq : q ≠ 0)
    (x : K) :
    (EuclideanDomain.gcd p q).rootMultiplicity x =
      min (p.rootMultiplicity x) (q.rootMultiplicity x) := by
  have hg : EuclideanDomain.gcd p q ≠ 0 := by
    intro h
    exact hp (EuclideanDomain.gcd_eq_zero_iff.mp h).1
  apply le_antisymm
  · exact le_min
      (rootMultiplicity_le_rootMultiplicity_of_dvd hp (EuclideanDomain.gcd_dvd_left p q) x)
      (rootMultiplicity_le_rootMultiplicity_of_dvd hq (EuclideanDomain.gcd_dvd_right p q) x)
  · rw [le_rootMultiplicity_iff hg]
    apply EuclideanDomain.dvd_gcd
    · exact (le_rootMultiplicity_iff hp).mp (min_le_left _ _)
    · exact (le_rootMultiplicity_iff hq).mp (min_le_right _ _)

/-- The roots of the gcd of two nonzero polynomials are the multiset intersection of their roots.
Thus a common root occurs with the minimum of its two input multiplicities. -/
theorem roots_gcd (p q : K[X]) (hp : p ≠ 0) (hq : q ≠ 0) :
    (EuclideanDomain.gcd p q).roots = p.roots ∩ q.roots := by
  ext x
  simp [count_roots, rootMultiplicity_gcd p q hp hq]

/-- **Multiplicity formula for common roots.** If `p` and `q` are nonzero and `p` splits, then
the degree of their gcd is the number of their common roots, each counted with the minimum of its
multiplicities in `p` and in `q`. -/
theorem natDegree_gcd_eq_card_roots_inter_of_splits {p q : K[X]} (hp : p ≠ 0)
    (hq : q ≠ 0) (hsplit : p.Splits) :
    (EuclideanDomain.gcd p q).natDegree = Multiset.card (p.roots ∩ q.roots) := by
  rw [← roots_gcd p q hp hq]
  exact (hsplit.of_dvd hp (EuclideanDomain.gcd_dvd_left p q)).natDegree_eq_card_roots

section CharZero

variable [CharZero K]

/-- In characteristic zero, the roots of a polynomial's derivative gcd, together with one copy
of each distinct root, recover all roots with multiplicity. -/
theorem roots_gcd_derivative_add_dedup (p : K[X]) :
    (EuclideanDomain.gcd p p.derivative).roots + p.roots.dedup = p.roots := by
  by_cases hdeg : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hdeg, roots_C, Multiset.dedup_zero, add_zero]
    simp
  · have hp : p ≠ 0 := fun h ↦ hdeg (h ▸ natDegree_zero)
    have hd : p.derivative ≠ 0 := derivative_ne_zero.mpr hdeg
    ext x
    rw [Multiset.count_add, count_roots, rootMultiplicity_gcd p p.derivative hp hd,
      count_roots]
    by_cases hx : p.IsRoot x
    · rw [derivative_rootMultiplicity_of_root hx]
      have hm : 0 < p.rootMultiplicity x := (rootMultiplicity_pos hp).mpr hx
      rw [Multiset.count_dedup, ite_eq_left ((mem_roots hp).mpr hx)]
      omega
    · have hm : p.rootMultiplicity x = 0 := rootMultiplicity_eq_zero hx
      have hmem : x ∉ p.roots := fun h => hx ((mem_roots hp).mp h)
      rw [hm, zero_min, Multiset.count_dedup, ite_eq_right hmem]

/-- For a split polynomial in characteristic zero, the number of distinct entries of `roots` is the
degree minus the degree of the gcd with the derivative. The zero polynomial has empty `roots` and
natural degree `0`, so the formula holds for it as well. -/
theorem natDegree_sub_natDegree_gcd_derivative_eq_card_roots_toFinset_of_splits
    {p : K[X]} (hsplit : p.Splits) :
    p.natDegree - (EuclideanDomain.gcd p p.derivative).natDegree = p.roots.toFinset.card := by
  by_cases hdeg : p.natDegree = 0
  · have hpC : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hdeg
    rw [hdeg, hpC, roots_C]
    simp
  · have hp : p ≠ 0 := fun h ↦ hdeg (h ▸ natDegree_zero)
    have hsplitg : (EuclideanDomain.gcd p p.derivative).Splits :=
      hsplit.of_dvd hp (EuclideanDomain.gcd_dvd_left p p.derivative)
    have hcard := congrArg Multiset.card (roots_gcd_derivative_add_dedup p)
    rw [Multiset.card_add] at hcard
    rw [hsplit.natDegree_eq_card_roots, hsplitg.natDegree_eq_card_roots,
      Multiset.card_toFinset]
    omega

end CharZero

section IsAlgClosed

variable [IsAlgClosed K]

/-- **Multiplicity formula for common roots.** The degree of the gcd of two nonzero polynomials
over a field `k`, taken over `k`, is the number of their common roots in an algebraically closed
field `K`, each counted with the minimum of its two multiplicities. -/
theorem natDegree_gcd_eq_card_aroots_inter {k : Type*} [Field k]
    [DecidableEq k] [Algebra k K] {p q : k[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    (EuclideanDomain.gcd p q).natDegree = Multiset.card (p.aroots K ∩ q.aroots K) := by
  have hinj := (algebraMap k K).injective
  rw [aroots_def, aroots_def, ← natDegree_gcd_eq_card_roots_inter_of_splits
    ((Polynomial.map_ne_zero_iff hinj).2 hp) ((Polynomial.map_ne_zero_iff hinj).2 hq)
    (IsAlgClosed.splits _), gcd_map, natDegree_map]

variable [CharZero K]

/-- Over an algebraically closed field of characteristic zero, the number of distinct entries of
`roots` of a polynomial is its degree minus the degree of its gcd with its derivative. The zero
polynomial has empty `roots` and natural degree `0`, so the formula holds for it as well. -/
theorem natDegree_sub_natDegree_gcd_derivative_eq_card_roots_toFinset
    {p : K[X]} :
    p.natDegree - (EuclideanDomain.gcd p p.derivative).natDegree = p.roots.toFinset.card :=
  natDegree_sub_natDegree_gcd_derivative_eq_card_roots_toFinset_of_splits (IsAlgClosed.splits p)

/-- The number of distinct entries of `aroots` of a polynomial over a field `k` in an
algebraically closed field `K` of characteristic zero is its degree minus the degree of its gcd
with its derivative, both taken over `k`. The zero polynomial has empty `aroots` and natural
degree `0`, so the formula holds for it as well. -/
theorem natDegree_sub_natDegree_gcd_derivative_eq_card_aroots_toFinset
    {k : Type*} [Field k] [DecidableEq k] [Algebra k K] {p : k[X]} :
    p.natDegree - (EuclideanDomain.gcd p p.derivative).natDegree =
      (p.aroots K).toFinset.card := by
  rw [aroots_def, ← natDegree_sub_natDegree_gcd_derivative_eq_card_roots_toFinset,
    derivative_map, gcd_map, natDegree_map, natDegree_map]

end IsAlgClosed

end GCD

section NthRoots

/-- **The product of the `m`-th roots.** Over an algebraically closed field and for `0 < m`, the
product of the `m`-th roots of `s`, counted with multiplicity, is `(-1) ^ (m + 1) * s`: up to the
sign `(-1) ^ m`, it is the constant coefficient `-s` of `X ^ m - s`. -/
theorem prod_nthRoots {K : Type*} [Field K] [IsAlgClosed K] {m : ℕ} (hm : 0 < m) (s : K) :
    (nthRoots m s).prod = (-1) ^ (m + 1) * s := by
  have hc := (IsAlgClosed.splits (X ^ m - C s)).coeff_zero_eq_prod_roots_of_monic
    (monic_X_pow_sub_C s hm.ne')
  simp only [natDegree_X_pow_sub_C, coeff_sub, coeff_X_pow, hm.ne, ↓reduceIte, coeff_C_zero,
    zero_sub] at hc
  rw [nthRoots]
  -- Multiply `hc : -s = (-1) ^ m * ∏ roots` by `(-1) ^ m`, using `(-1) ^ (2 * m) = 1`.
  linear_combination -(-1 : K) ^ m * hc -
    (X ^ m - C s).roots.prod * (even_two_mul m).neg_one_pow (α := K)

end NthRoots

end Polynomial
