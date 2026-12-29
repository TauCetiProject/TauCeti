/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Charpoly.Compound
public import TauCeti.RingTheory.Polynomial.Tschirnhaus
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import TauCeti.FieldTheory.Finite.Minpoly.Orbit
import TauCeti.LinearAlgebra.Lagrange
import TauCeti.RingTheory.AdjoinRoot.Card
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# A resolvent for irreducibility

Let `f` be a monic polynomial of degree `n` over a commutative ring `R`, and `T` a polynomial over
`R`. The *factor resolvent* of `f` by `T` is a monic polynomial over `R` whose formation commutes
with every ring homomorphism, and whose roots, over a domain in which `f` splits, are the products
`∏_{a ∈ S} T(a)` over the sub-multisets `S` of the roots of `f` with `0 < |S| < n`. For a monic
factor `g` of `f` with roots `S`, that product is the resultant of `g` and `T`. So a monic factor
of `f` of degree strictly between `0` and `n` gives a root of the factor resolvent in `R` itself,
and over a domain `f` is irreducible if its factor resolvent has no root.

Conversely, let `f : A →+* K` be a ring homomorphism from a commutative ring to a field, and let
`F` over `A` be monic with irreducible image over `K`. For a suitable `T` over `A`, the image over
`K` of the factor resolvent of `F` by `T` has no root in `K`. This reduces the irreducibility of the
specializations of `F` to the absence of roots of the specializations of one polynomial.

If the image of `A` in `K` is infinite, `T = c - X` serves for all but finitely many images of
`c`: the product `∏_{a ∈ S} (c - a)` is the value at `c` of the factor `∏_{a ∈ S} (X - a)`, whose
coefficients are not all in `K`. If the image is a finite field with `q` elements, `T` is chosen so
that its value `x` at a root of `F` generates the multiplicative group of the extension by that
root; the products are then the powers of `x` with exponent a sum of distinct powers `q ^ i`,
`i < n`.

The resolvents of `TauCeti.ResolventSpec` are different: they are orbit products of a fixed
integral polynomial in the roots, and test the Galois group.

## Main definitions

* `Polynomial.factorResolvent f T`: the factor resolvent of `f` by `T`.

## Main results

* `Polynomial.monic_factorResolvent`, `Polynomial.map_factorResolvent`: the factor resolvent is
  monic, and for monic `f` it commutes with ring homomorphisms.
* `Polynomial.factorResolvent_of_natDegree_le_one`: it is `1` in degree at most one.
* `Polynomial.factorResolvent_eq_prod_roots`, `Polynomial.isRoot_factorResolvent_iff`: its
  factorization and its roots over a domain in which the monic polynomial `f` splits.
* `Polynomial.isRoot_factorResolvent_resultant`: the resultant with `T` of a monic factor of `f`
  of degree strictly between `0` and that of `f` is a root.
* `Polynomial.irreducible_of_forall_not_isRoot_factorResolvent`: a monic polynomial of positive
  degree over a domain is irreducible if one of its factor resolvents has no root.
* `Polynomial.exists_forall_not_isRoot_map_factorResolvent`: a monic polynomial with irreducible
  image over a field `K` has a factor resolvent without a root in `K`.
* `Polynomial.exists_monic_resolvent`: the resulting reduction of irreducibility to the absence of
  roots, for all homomorphisms to domains.

## References

* A. Schinzel, *Polynomials with special regard to reducibility*, Cambridge University Press,
  2000, Section 1.8, Theorem 15, p. 71, and Section 1.9, Lemma 2, p. 77.
* B. Braams, `lean-POLY`, `POLY/Irreducibility/HilbertResolvent.lean`,
  <https://github.com/bjbraams/lean-POLY>: the reduction over an integrally closed domain, with the
  products `∏_{a ∈ S} (c - a)`.
-/

public section

noncomputable section

open Polynomial

namespace Polynomial

universe v

section CommRing

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The **factor resolvent** of `f` by `T`: the product over `0 < d < f.natDegree` of the
characteristic polynomials of the `d`-th compound matrices of the companion matrix of the
Tschirnhaus transform of `f` by `T`. If `f` is monic and splits over a domain, its roots are the
products of the values of `T` at `d` of the roots of `f`, for `0 < d < f.natDegree`
(`Polynomial.isRoot_factorResolvent_iff`). -/
def factorResolvent (f T : R[X]) : R[X] :=
  ∏ d ∈ Finset.Ioo 0 f.natDegree, ((tschirnhausPolynomial f T).companion.compound d).charpoly

theorem factorResolvent_def (f T : R[X]) :
    factorResolvent f T = ∏ d ∈ Finset.Ioo 0 f.natDegree,
      ((tschirnhausPolynomial f T).companion.compound d).charpoly :=
  (rfl)

/-- The factor resolvent is monic. -/
theorem monic_factorResolvent (f T : R[X]) : (factorResolvent f T).Monic := by
  rw [factorResolvent_def]
  exact monic_prod_of_monic _ _ fun _ _ ↦ Matrix.charpoly_monic _

/-- The factor resolvent of a monic polynomial commutes with ring homomorphisms. -/
@[simp]
theorem map_factorResolvent {f : R[X]} (hf : f.Monic) (T : R[X]) (φ : R →+* S) :
    (factorResolvent f T).map φ = factorResolvent (f.map φ) (T.map φ) := by
  nontriviality S
  simp only [factorResolvent_def, Polynomial.map_prod, hf.natDegree_map,
    Matrix.map_charpoly_compound_companion φ (monic_tschirnhausPolynomial hf T)]
  rw [map_tschirnhausPolynomial hf]

/-- A polynomial of degree at most one has no proper factors to detect: its factor resolvent
is `1`. -/
@[simp]
theorem factorResolvent_of_natDegree_le_one {f : R[X]} (hf : f.natDegree ≤ 1) (T : R[X]) :
    factorResolvent f T = 1 := by
  rw [factorResolvent_def]
  exact Finset.prod_eq_one fun d hd ↦ by
    have := Finset.mem_Ioo.1 hd
    lia

end CommRing

section IsDomain

variable {R : Type*} [CommRing R] [IsDomain R] {f : R[X]}

/-- Over a domain in which the monic polynomial `f` splits, the factor resolvent of `f` by `T` is
the product of the `X - ∏_{a ∈ S} T(a)` over the sub-multisets `S` of the roots of `f` with
`0 < |S| < f.natDegree`, counted with multiplicity. -/
theorem factorResolvent_eq_prod_roots (hf : f.Monic) (hs : f.Splits) (T : R[X]) :
    factorResolvent f T = ∏ d ∈ Finset.Ioo 0 f.natDegree,
      ((f.roots.powersetCard d).map fun S ↦ X - C (S.map T.eval).prod).prod := by
  let φ := algebraMap R (FractionRing R)
  have hφ : Function.Injective φ := IsFractionRing.injective R _
  have hs' := splits_tschirnhausPolynomial hs T
  have hcharpoly := charpoly_companion (monic_tschirnhausPolynomial hf T)
  rw [factorResolvent_def]
  refine Finset.prod_congr rfl fun d _ ↦ Polynomial.map_injective φ hφ ?_
  rw [Matrix.map_charpoly_compound φ (by rw [hcharpoly]; exact hs'.map φ), hcharpoly,
    hs'.roots_map_of_injective hφ, roots_tschirnhausPolynomial hs]
  simp only [Multiset.powersetCard_map, Multiset.map_map, Polynomial.map_multiset_prod,
    Function.comp_def, Polynomial.map_sub, map_X, map_C, map_multiset_prod]

/-- Over a domain in which the monic polynomial `f` splits, the roots of the factor resolvent of
`f` by `T` are the products `∏_{a ∈ S} T(a)` over the sub-multisets `S` of the roots of `f` with
`0 < |S| < f.natDegree`. -/
theorem isRoot_factorResolvent_iff (hf : f.Monic) (hs : f.Splits) {T : R[X]} {z : R} :
    (factorResolvent f T).IsRoot z ↔
      ∃ S ≤ f.roots, 0 < S.card ∧ S.card < f.natDegree ∧ (S.map T.eval).prod = z := by
  simp only [factorResolvent_eq_prod_roots hf hs, IsRoot, eval_prod, eval_multiset_prod,
    Finset.prod_eq_zero_iff, Multiset.prod_eq_zero_iff, Finset.mem_Ioo, Multiset.mem_map,
    Multiset.mem_powersetCard, exists_exists_and_eq_and, eval_sub, eval_X, eval_C, sub_eq_zero]
  constructor
  · rintro ⟨_, hd, S, ⟨hS, rfl⟩, rfl⟩
    exact ⟨S, hS, hd.1, hd.2, rfl⟩
  · rintro ⟨S, hS, h0, hlt, rfl⟩
    exact ⟨_, ⟨h0, hlt⟩, S, ⟨hS, rfl⟩, rfl⟩

/-- `Polynomial.isRoot_factorResolvent_resultant` over a domain, by mapping to an algebraic closure
of its fraction field. -/
private theorem isRoot_factorResolvent_resultant_of_isDomain (hf : f.Monic) {g : R[X]}
    (hg : g.Monic) (hdvd : g ∣ f) (h0 : 0 < g.natDegree) (hlt : g.natDegree < f.natDegree)
    (T : R[X]) : (factorResolvent f T).IsRoot (g.resultant T) := by
  let φ := algebraMap R (AlgebraicClosure (FractionRing R))
  have := FaithfulSMul.trans R (FractionRing R) (AlgebraicClosure (FractionRing R))
  have hφ : Function.Injective φ := FaithfulSMul.algebraMap_injective R _
  have hs : (g.map φ).Splits := IsAlgClosed.splits _
  rw [← isRoot_map_iff hφ, map_factorResolvent hf,
    isRoot_factorResolvent_iff (hf.map φ) (IsAlgClosed.splits _)]
  refine ⟨(g.map φ).roots, roots.le_of_dvd (hf.map φ).ne_zero (Polynomial.map_dvd φ hdvd), ?_⟩
  rw [← hs.natDegree_eq_card_roots, hg.natDegree_map, hf.natDegree_map,
    ← resultant_map_of_natDegree_eq φ (hg.natDegree_map φ) (natDegree_map_eq_of_injective hφ T),
    resultant_eq_prod_eval _ _ _ le_rfl hs, (hg.map φ).leadingCoeff, one_pow, one_mul]
  exact ⟨h0, hlt, rfl⟩

end IsDomain

section Factor

variable {R : Type*} [CommRing R] {f : R[X]}

/-- If a monic polynomial `f` over a commutative ring has a monic factor `g` with
`0 < g.natDegree < f.natDegree`, then the resultant of `g` and `T` is a root of the factor
resolvent of `f` by `T`. -/
theorem isRoot_factorResolvent_resultant (hf : f.Monic) {g : R[X]} (hg : g.Monic) (hdvd : g ∣ f)
    (h0 : 0 < g.natDegree) (hlt : g.natDegree < f.natDegree) (T : R[X]) :
    (factorResolvent f T).IsRoot (g.resultant T) := by
  nontriviality R
  obtain ⟨k, rfl⟩ := hdvd
  -- Lift the factorization to a polynomial ring over `ℤ`, which is a domain.
  let φ : MvPolynomial R ℤ →+* R := (MvPolynomial.aeval id).toRingHom
  have hφ : Function.Surjective φ := fun r ↦ ⟨.X r, MvPolynomial.aeval_X _ r⟩
  obtain ⟨g', rfl, hgdeg, hg'⟩ := lifts_and_natDegree_eq_and_monic (mem_lifts_of_surjective hφ g) hg
  obtain ⟨k', rfl, -, hk'⟩ := lifts_and_natDegree_eq_and_monic (mem_lifts_of_surjective hφ k)
    (hg.of_mul_monic_left hf)
  obtain ⟨T', rfl⟩ := map_surjective φ hφ T
  rw [← Polynomial.map_mul, (hg'.mul hk').natDegree_map, hg'.natDegree_map] at hlt
  have h := (isRoot_factorResolvent_resultant_of_isDomain (hg'.mul hk') hg' (dvd_mul_right g' k')
    (hgdeg ▸ h0) hlt T').map (f := φ)
  rwa [map_factorResolvent (hg'.mul hk'), Polynomial.map_mul, ← resultant_map_map,
    ← hg'.natDegree_map φ, hg.resultant_of_le natDegree_map_le] at h

/-- A monic polynomial of positive degree over a domain is irreducible if one of its factor
resolvents has no root. -/
theorem irreducible_of_forall_not_isRoot_factorResolvent [NoZeroDivisors R] (hf : f.Monic)
    (hdeg : f.natDegree ≠ 0) {T : R[X]} (h : ∀ z, ¬ (factorResolvent f T).IsRoot z) :
    Irreducible f := by
  refine hf.irreducible_iff_natDegree.2 ⟨?_, fun g k hg hk hgk ↦ ?_⟩
  · rintro rfl
    exact hdeg natDegree_one
  by_contra! hne
  have hadd : g.natDegree + k.natDegree = f.natDegree := by rw [← hgk, hg.natDegree_mul hk]
  exact h _ (isRoot_factorResolvent_resultant hf hg (hgk ▸ dvd_mul_right g k)
    (by lia) (by lia) T)

end Factor

section Infinite

variable {K : Type*} [Field K] {Ω : Type*} [CommRing Ω] [IsDomain Ω] [Algebra K Ω]

/-- For an irreducible polynomial `G` over a field `K` and an infinite set `s` in `K`, some
`c ∈ s` has all the products `∏_{a ∈ S} (c - a)` over proper nonempty sub-multisets `S` of the
roots of `G` in an extension `Ω` outside `K`. -/
private theorem exists_forall_prod_aeval_notMem_range_of_infinite {G : K[X]} (hirr : Irreducible G)
    {s : Set K} (hs : s.Infinite) :
    ∃ c ∈ s, ∀ S ≤ G.aroots Ω, 0 < S.card → S.card < G.natDegree →
      (S.map fun a ↦ aeval a (C c - X)).prod ∉ (algebraMap K Ω).range := by
  classical
  let P (S : Multiset Ω) : Ω[X] := (S.map fun a ↦ X - C a).prod
  let M := (G.aroots Ω).powerset.toFinset.filter fun S ↦ 0 < S.card ∧ S.card < G.natDegree
  have hfin (S) (hS : S ∈ M) :
      {x : K | (P S).eval (algebraMap K Ω x) ∈ (algebraMap K Ω).range}.Finite := by
    obtain ⟨hS, h0, hlt⟩ := Finset.mem_filter.1 hS
    rw [Multiset.mem_toFinset, Multiset.mem_powerset] at hS
    by_contra hinf
    -- By interpolation `P S` is the image of a factor of `G`, of degree the size of `S`.
    obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf ((P S).natDegree + 1)
    obtain ⟨q, hq⟩ := exists_map_eq_of_forall_eval_mem_range (algebraMap K Ω) (P := P S) (s := t)
      (by rw [hcard]; exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _))
      fun x hx ↦ ht hx
    have hdeg : q.natDegree = S.card := by
      rw [← natDegree_map (algebraMap K Ω), hq, natDegree_multiset_prod_X_sub_C_eq_card]
    have hdvd : q ∣ G := by
      have hinj := (algebraMap K Ω).injective
      have hqm : q.Monic := monic_of_injective hinj (hq ▸ monic_multisetProd_X_sub_C S)
      rw [← map_dvd_map _ hinj hqm, hq,
        Multiset.prod_X_sub_C_dvd_iff_le_roots (map_ne_zero hirr.ne_zero)]
      exact hS
    rcases hirr.dvd_iff.1 hdvd with hu | ha
    · exact h0.ne' (hdeg ▸ natDegree_eq_zero_of_isUnit hu)
    · exact hlt.ne (hdeg ▸ (natDegree_eq_of_degree_eq (degree_eq_degree_of_associated ha)).symm)
  obtain ⟨c, hcs, hc⟩ := (hs.sdiff (M.finite_toSet.biUnion hfin)).nonempty
  refine ⟨c, hcs, fun S hS h0 hlt hmem ↦ hc (Set.mem_biUnion (x := S) ?_ ?_)⟩
  · simpa [M] using ⟨hS, h0, hlt⟩
  · simpa [P, eval_multiset_prod, Multiset.map_map, Function.comp_def] using hmem

end Infinite

section Finite

open IntermediateField

/-- If `u` has order `q ^ n - 1` and `e` is the sum of the `q ^ i` over a proper nonempty set of
exponents `i < n`, then `u ^ e` is not fixed by the `q`-th power map. -/
private theorem pow_pow_sum_pow_ne {q n : ℕ} (hq : 1 < q) {G : Type*} [Group G] {u : G}
    (hu : orderOf u = q ^ n - 1) {I : Finset ℕ} (hI : I ⊂ Finset.range n) (h0 : I.Nonempty) :
    (u ^ q) ^ ∑ i ∈ I, q ^ i ≠ u ^ ∑ i ∈ I, q ^ i := by
  intro h
  set e := ∑ i ∈ I, q ^ i
  have hpos : 0 < e := Finset.sum_pos (fun i _ ↦ by positivity) h0
  have hlt : e < ∑ i ∈ Finset.range n, q ^ i := by
    obtain ⟨j, hj, hjI⟩ := Finset.exists_of_ssubset hI
    exact Finset.sum_lt_sum_of_subset hI.subset hj hjI (by positivity) fun _ _ _ ↦ by positivity
  have hdvd : q ^ n - 1 ∣ (q - 1) * e := by
    rw [← hu]
    refine orderOf_dvd_of_pow_eq_one (mul_right_cancel (b := u ^ e) ?_)
    rw [one_mul, ← pow_add, ← add_one_mul, Nat.sub_add_cancel hq.le, pow_mul, h]
  refine (Nat.le_of_dvd (Nat.mul_pos (by lia) hpos) hdvd).not_gt ?_
  rw [Nat.geomSum_eq hq] at hlt
  calc (q - 1) * e < (q - 1) * ((q ^ n - 1) / (q - 1)) := Nat.mul_lt_mul_of_pos_left hlt (by lia)
    _ = q ^ n - 1 := Nat.mul_div_cancel' (Nat.sub_one_dvd_pow_sub_one q n)

variable {k : Type*} [Field k] [Finite k] {G : k[X]}

/-- Some polynomial in a root `a` of an irreducible polynomial of degree `n` over a finite field
with `q` elements has multiplicative order `q ^ n - 1`. -/
private theorem exists_units_eq_aeval_and_orderOf_eq {B : Type*} [CommRing B] [Nontrivial B]
    [Algebra k B] (hirr : Irreducible G) {a : B} (ha : aeval a G = 0) :
    ∃ (T : k[X]) (v : Bˣ), v = aeval a T ∧ orderOf v = Nat.card k ^ G.natDegree - 1 := by
  have : Fact (Irreducible G) := ⟨hirr⟩
  have hcard := AdjoinRoot.natCard_eq_pow_natDegree (leadingCoeff_ne_zero.2 hirr.ne_zero).isUnit
  have : Finite (AdjoinRoot G) := Nat.finite_of_card_ne_zero (by
    rw [hcard]
    exact pow_ne_zero _ Nat.card_pos.ne')
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (AdjoinRoot G)ˣ)
  obtain ⟨T, hT⟩ := AdjoinRoot.mk_surjective (u : AdjoinRoot G)
  let ψ : AdjoinRoot G →ₐ[k] B := AdjoinRoot.liftAlgHom G (Algebra.ofId k B) a ha
  refine ⟨T, Units.map ψ u, ?_, ?_⟩
  · rw [Units.coe_map, ← hT]
    exact AdjoinRoot.liftAlgHom_mk _ _ _ ha _
  · rw [orderOf_injective (Units.map (ψ : AdjoinRoot G →* B))
      (Units.map_injective ψ.toRingHom.injective), hu, Nat.card_units, hcard]

/-- A sub-multiset of the roots of an irreducible polynomial over a finite field with `q` elements
consists of the powers `a ^ q ^ i` of one root `a` over a set of exponents `i`. -/
private theorem exists_finset_eq_map_pow_of_le_aroots {B : Type*} [CommRing B] [IsDomain B]
    [Algebra k B] (hirr : Irreducible G) {a : B} (ha : aeval a G = 0) {S : Multiset B}
    (hS : S ≤ G.aroots B) :
    ∃ I ⊆ Finset.range G.natDegree, S = I.val.map fun i ↦ a ^ Nat.card k ^ i := by
  have := Fintype.ofFinite k
  have h := Multiset.mem_powersetCard.2 ⟨hS, rfl⟩
  rw [TauCeti.FiniteField.aroots_eq_map_pow_card_pow hirr ha, Multiset.powersetCard_map] at h
  obtain ⟨I, hI, hIS⟩ := Multiset.mem_map.1 h
  replace hI := (Multiset.mem_powersetCard.1 hI).1
  refine ⟨⟨I, Multiset.nodup_of_le hI (Multiset.nodup_range _)⟩, ?_, ?_⟩
  · exact fun i hi ↦ Finset.mem_range.2 (Multiset.mem_range.1 (Multiset.mem_of_le hI hi))
  · simpa [Nat.card_eq_fintype_card] using hIS.symm

/-- For a polynomial `G` over a finite field `k` there is a polynomial `T` over `k` such that, for
every proper nonempty sub-multiset `S` of the roots of `G` in an extension `Ω`, `G` is reducible
over the field generated by `∏_{a ∈ S} T(a)`. -/
private theorem exists_forall_not_irreducible_map_adjoin_prod_aeval (G : k[X]) (Ω : Type*)
    [Field Ω] [Algebra k Ω] :
    ∃ T : k[X], ∀ S ≤ G.aroots Ω, 0 < S.card → S.card < G.natDegree →
      ¬ Irreducible (G.map (algebraMap k k⟮(S.map fun a ↦ aeval a T).prod⟯)) := by
  by_cases hirr' : Irreducible G
  swap
  · refine ⟨0, fun S _ _ _ h ↦ hirr' ?_⟩
    have hG : G ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap k _).injective).1 h.ne_zero
    exact ((isPrimitive_iff_ne_zero G).2 hG).irreducible_of_irreducible_map_of_leadingCoeff_ne_zero
      ((_root_.map_ne_zero _).2 (leadingCoeff_ne_zero.2 hG)) h
  rcases (G.aroots Ω).empty_or_exists_mem with h0 | ⟨a, ha⟩
  · exact ⟨0, fun S hS hpos ↦ absurd (Multiset.card_le_card hS) (by
      simpa [h0] using Multiset.card_pos.1 hpos)⟩
  replace ha : aeval a G = 0 := (mem_aroots.1 ha).2
  obtain ⟨T, v, hv, hvo⟩ := exists_units_eq_aeval_and_orderOf_eq hirr' ha
  have := Fintype.ofFinite k
  have hfrob (i : ℕ) : aeval (a ^ Nat.card k ^ i) T = v ^ Nat.card k ^ i := by
    have h := aeval_algHom_apply (FiniteField.frobeniusAlgHom k Ω ^ i) a T
    simpa [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, hv,
      Nat.card_eq_fintype_card] using h
  refine ⟨T, fun S hS h0 hlt hirr ↦ ?_⟩
  obtain ⟨I, hI, rfl⟩ := exists_finset_eq_map_pow_of_le_aroots hirr' ha hS
  have hprod : ((I.val.map fun i ↦ a ^ Nat.card k ^ i).map fun a ↦ aeval a T).prod =
      (v : Ω) ^ ∑ i ∈ I, Nat.card k ^ i := by
    rw [Multiset.map_map, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ ↦ hfrob i
  rw [hprod] at hirr
  refine pow_pow_sum_pow_ne Finite.one_lt_card hvo (I := I) ?_ ?_ (Units.ext ?_)
  · exact hI.ssubset_of_ne (by rintro rfl; simp at hlt)
  · exact Finset.card_pos.1 (by simpa using h0)
  -- With `e = ∑ i ∈ I, q ^ i` and `K` the field generated by `v ^ e`, the polynomial
  -- `T ^ e - v ^ e` over `K` vanishes at `a`, hence also at the conjugate `a ^ q` of `a` over `K`.
  set e := ∑ i ∈ I, Nat.card k ^ i
  let K := k⟮(v : Ω) ^ e⟯
  let g : K[X] := T.map (algebraMap k K) ^ e - C (IntermediateField.AdjoinSimple.gen k _)
  have hg (b : Ω) : aeval b g = aeval b T ^ e - (v : Ω) ^ e := by simp [g]
  have hdvd : G.map (algebraMap k K) ∣ g := by
    refine (dvd_mul_right _ (C (G.map (algebraMap k K)).leadingCoeff⁻¹)).trans ?_
    rw [minpoly.eq_of_irreducible hirr (x := a) (by rwa [aeval_map_algebraMap])]
    exact minpoly.dvd K a (by rw [hg, ← hv, sub_self])
  have h := aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (x := a ^ Nat.card k ^ 1) (by
    rw [aeval_map_algebraMap]
    exact TauCeti.FiniteField.aeval_pow_card_pow_eq_zero ha 1)
  rw [hg, sub_eq_zero, hfrob, pow_one] at h
  simpa using h

end Finite

section Existence

variable {A K : Type*} [CommRing A] [Field K] {F : A[X]}

/-- If the image of a monic polynomial `F` over `A` under a ring homomorphism `f` to a field `K` is
irreducible, then `F` has a factor resolvent whose image under `f` has no root in `K`. -/
theorem exists_forall_not_isRoot_map_factorResolvent (f : A →+* K) (hF : F.Monic)
    (hirr : Irreducible (F.map f)) :
    ∃ T : A[X], ∀ z, ¬ ((factorResolvent F T).map f).IsRoot z := by
  let Ω := AlgebraicClosure K
  suffices h : ∃ T : A[X], ∀ S ≤ (F.map f).aroots Ω, 0 < S.card → S.card < (F.map f).natDegree →
      (S.map fun a ↦ aeval a (T.map f)).prod ∉ (algebraMap K Ω).range by
    obtain ⟨T, hT⟩ := h
    refine ⟨T, fun z hz ↦ ?_⟩
    rw [map_factorResolvent hF, ← isRoot_map_iff (algebraMap K Ω).injective,
      map_factorResolvent (hF.map f), isRoot_factorResolvent_iff ((hF.map f).map _)
        (IsAlgClosed.splits _), natDegree_map] at hz
    obtain ⟨S, hS, h0, hlt, hz⟩ := hz
    exact hT S hS h0 hlt ⟨z, by simp only [← hz, eval_map_algebraMap]⟩
  rcases (f.range : Set K).finite_or_infinite with hfin | hinf
  · have : Finite f.range := hfin
    classical
    let := Fintype.ofFinite f.range
    let := Fintype.fieldOfDomain f.range
    have hmap (P : A[X]) : (P.map f.rangeRestrict).map (algebraMap f.range K) = P.map f := by
      rw [Polynomial.map_map]
      exact congrArg P.map (RingHom.ext fun x ↦ f.coe_rangeRestrict x)
    obtain ⟨T, hT⟩ := exists_forall_not_irreducible_map_adjoin_prod_aeval (F.map f.rangeRestrict) Ω
    obtain ⟨T, rfl⟩ := map_surjective _ f.rangeRestrict_surjective T
    refine ⟨T, fun S hS h0 hlt hmem ↦ ?_⟩
    simp only [← hmap, aroots_map, aeval_map_algebraMap, natDegree_map] at hS hlt hmem hirr
    -- The field generated by the product embeds into `K`, over which `F` is irreducible.
    let ι := IsScalarTower.toAlgHom f.range K Ω
    have hle := (IntermediateField.adjoin_simple_le_iff (K := ι.fieldRange)).2 hmem
    let j := (AlgEquiv.ofInjectiveField ι).symm.toAlgHom.comp (IntermediateField.inclusion hle)
    refine hT S hS h0 hlt (Monic.irreducible_of_irreducible_map (j : _ →+* K) _
      ((hF.map _).map _) ?_)
    rwa [Polynomial.map_map, j.comp_algebraMap]
  · obtain ⟨_, ⟨c, rfl⟩, hc⟩ :=
      exists_forall_prod_aeval_notMem_range_of_infinite (Ω := Ω) hirr hinf
    exact ⟨C c - X, by simpa using hc⟩

/-- **The resolvent reduction.** Let `F` be a monic polynomial over a commutative ring `A` whose
image under a ring homomorphism `f` to a field `K` is irreducible, for instance over the fraction
field of a domain `A`. There is a monic polynomial `R` over `A` whose image under `f` has no root in
`K`, such that, for every ring homomorphism `φ` from `A` to a domain `L`, the image of `F` under
`φ` is irreducible whenever that of `R` has no root in `L`. -/
theorem exists_monic_resolvent (f : A →+* K) (hF : F.Monic) (hirr : Irreducible (F.map f)) :
    ∃ R : A[X], R.Monic ∧ (∀ z, ¬ (R.map f).IsRoot z) ∧
      ∀ (L : Type v) [CommRing L] [NoZeroDivisors L] (φ : A →+* L),
        (∀ z, ¬ (R.map φ).IsRoot z) → Irreducible (F.map φ) := by
  obtain ⟨T, hT⟩ := exists_forall_not_isRoot_map_factorResolvent f hF hirr
  refine ⟨factorResolvent F T, monic_factorResolvent F T, hT, fun L _ _ φ h ↦ ?_⟩
  have : Nontrivial L := not_subsingleton_iff_nontrivial.1 fun _ ↦ h 0 (Subsingleton.elim _ _)
  refine irreducible_of_forall_not_isRoot_factorResolvent (T := T.map φ) (hF.map φ) ?_ ?_
  · rw [hF.natDegree_map φ, ← hF.natDegree_map f]
    exact hirr.natDegree_pos.ne'
  · rwa [← map_factorResolvent hF]

end Existence

end Polynomial
