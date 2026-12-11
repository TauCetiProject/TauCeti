/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Idempotents
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Map
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.Idempotents.Product
import TauCeti.RingTheory.Polynomial.Cyclotomic.Comaximal

/-!
# Comaximal decomposition of cyclotomic completions

Let the sets of orders `C i`, `i : ι`, cover a set of orders `S ⊇ C i`, and suppose the cyclotomic
polynomials of orders in different parts are coprime over `R`. Then Habiro's cyclotomic
completion splits as the product of the completions along the parts,
`R[q]^S ≃ ∏ i, R[q]^{C i}`, a homeomorphism of topological `R`-algebras whose components are the
order restrictions (`TauCeti.CycloCompletion.comaximalEquiv`). For two parts this is
`R[q]^{S ∪ T} ≃ R[q]^S × R[q]^T` (`TauCeti.CycloCompletion.comaximalProdEquiv`). When the
cyclotomic polynomials of distinct orders of `S` are coprime, for instance when every order of `S`
is a unit of `R` (`TauCeti.isCoprime_cyclotomic_of_isUnit`), the parts can be the single orders:
`R[q]^S ≃ ∏_{n ∈ S} R[q]^{n}` (`TauCeti.CycloCompletion.piSingletonEquiv`), where `R[q]^{n}` is the
`(Φ_n)`-adic completion of `R[q]` (`TauCeti.CycloCompletion.adicCompletionEquiv`).

No hypothesis on `R` is needed, and the parts need not be disjoint. The elements restricting to
`1` on one part and to `0` on all other parts are orthogonal idempotents of `R[q]^S`, which sum to
`1` when there are finitely many parts. Over a nontrivial ring the idempotent of a part containing
a positive order is nonzero. If a different part also contains a positive order, the idempotent is
not `1` and is a zero divisor, its product with the nonzero idempotent of the other part being `0`.
So two different parts containing positive orders give nontrivial idempotents and zero divisors,
and `R[q]^S` is not a domain. In particular `R[q]^S` is not a domain when every order of `S` is a
unit of `R` and `S` has two orders.

For a single order `n`, the residue modulo `Φ_n` maps `R[q]^{n}` onto `R[q]/(Φ_n)`. So when the
cyclotomic polynomials of distinct orders of `S` are coprime, the universal values
`R[q]^S → ∏_{n ∈ S} R[q]/(Φ_n)`, the residues modulo all `Φ_n`
(`TauCeti.CycloCompletion.universalValues`), are surjective. Over a nontrivial ring they are not
injective once `S` contains a positive order `n`: the product of `Φ_n` with the idempotent of `{n}`
is nonzero, with all universal values `0`.

`TauCeti.isCoprime_cyclotomic_iff_isUnit_cycloAdjIndex` decides when two cyclotomic polynomials
are coprime. For instance over `ℤ` the orders `1` and `6` are, as `Φ₆ - q Φ₁ = 1`, so
`ℤ[q]^{1, 6} ≃ ℤ[q]^{1} × ℤ[q]^{6}`; the orders `1` and `2` are not.

## Main definitions

* `TauCeti.CycloCompletion.comaximalEquiv`: `R[q]^S ≃ ∏ i, R[q]^{C i}` for parts covering `S` with
  coprime cyclotomic polynomials across parts.
* `TauCeti.CycloCompletion.comaximalProdEquiv`: `R[q]^{S ∪ T} ≃ R[q]^S × R[q]^T` when every
  cyclotomic polynomial of an order in `S` is coprime to every one of an order in `T`.
* `TauCeti.CycloCompletion.piSingletonEquiv`: `R[q]^S ≃ ∏_{n ∈ S} R[q]^{n}` when the cyclotomic
  polynomials of distinct orders of `S` are coprime.

## Main results

* `TauCeti.CycloCompletion.comaximalEquiv_apply`,
  `TauCeti.CycloCompletion.comaximalProdEquiv_apply`: the components of both decompositions are
  the order restrictions.
* `TauCeti.CycloCompletion.restrict_comaximalEquiv_symm`,
  `TauCeti.CycloCompletion.restrict_union_left_comaximalProdEquiv_symm`,
  `TauCeti.CycloCompletion.restrict_union_right_comaximalProdEquiv_symm`: the inverses of both
  decompositions have the prescribed restrictions.
* `TauCeti.CycloCompletion.orthogonalIdempotents_comaximalEquiv_symm_single`,
  `TauCeti.CycloCompletion.completeOrthogonalIdempotents_comaximalEquiv_symm_single`: the elements
  restricting to `1` on one part and to `0` on the others are orthogonal idempotents, complete
  for finitely many parts.
* `TauCeti.CycloCompletion.comaximalEquiv_symm_single_ne_zero`: over a nontrivial ring, the
  idempotent of a part containing a positive order is nonzero.
* `TauCeti.CycloCompletion.comaximalEquiv_symm_single_ne_one`,
  `TauCeti.CycloCompletion.comaximalEquiv_symm_single_notMem_nonZeroDivisors`: over a nontrivial
  ring, the idempotent of a part is not `1` and is a zero divisor once a different part contains a
  positive order.
* `TauCeti.CycloCompletion.not_isDomain_of_comaximal`: two different parts containing positive
  orders make `R[q]^S` fail to be a domain.
* `TauCeti.CycloCompletion.piSingletonEquiv_apply`,
  `TauCeti.CycloCompletion.restrict_piSingletonEquiv_symm`: the components of the decomposition into
  single orders are the restrictions, and its inverse has the prescribed restrictions.
* `TauCeti.CycloCompletion.not_isDomain_of_forall_isUnit`: if every order of `S` is a unit of `R`
  and `S` has two orders, `R[q]^S` is not a domain.
* `TauCeti.CycloCompletion.universalValues_surjective`,
  `TauCeti.CycloCompletion.universalValues_not_injective`: when the cyclotomic polynomials of
  distinct orders of `S` are coprime, the universal values are surjective, and over a nontrivial
  ring not injective once `S` contains a positive order.

## Implementation notes

Every index of `S` is a finite product `∏ i ∈ s, g i` of indices `g i` of the parts
(`TauCeti.exists_prod_eq_of_mem_cycloIndex_iUnion`), and indices of different parts are coprime
(`TauCeti.isCoprime_of_mem_cycloIndex`). The Chinese remainder theorem for these products gives
the bijectivity of the restrictions. The inverse is continuous because the residue modulo each
index of `S` depends on the residues of the parts modulo the finitely many factors `g i`. The
two-part decomposition is the one for the parts `![S, T]` indexed by `Fin 2`, followed by
`RingEquiv.piFinTwo`, and the decomposition into single orders the one for the parts `{n}` indexed
by the orders `n ∈ S`.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, Lemma 4.1(2), p. 1134, and §7.5, pp. 1145–1146.
-/

public section

open Polynomial

namespace TauCeti.CycloCompletion

open PolyFamilyLimit

variable {R : Type*} [CommRing R] {S : Set ℕ} {ι : Type*} {C : ι → Set ℕ}

/-- An element of `R[q]^S` vanishes modulo a product `∏ i ∈ s, g i` of indices `g i` of parts
`C i ⊆ S` with coprime cyclotomic polynomials across parts, once each restriction to `C i`
vanishes modulo `g i`. -/
private theorem proj_eq_zero_of_forall_proj_restrict_eq_zero
    (hC : ∀ i j, i ≠ j → ∀ m ∈ C i, ∀ n ∈ C j, IsCoprime (cyclotomic m R) (cyclotomic n R))
    (hCS : ∀ i, C i ⊆ S) {x : CycloCompletion R S} {s : Finset ι} {g : ∀ i, cycloIndex R (C i)}
    {f : cycloIndex R S} (hf : ∏ i ∈ s, (g i : R[X]) = f)
    (hx : ∀ i ∈ s, proj (g i) (restrict R (hCS i) x) = 0) : proj f x = 0 := by
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (proj f x)
  rw [← hp, AdjoinRoot.mk_eq_zero, ← hf]
  refine Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦
    isCoprime_of_mem_cycloIndex (hC i j hij) (g i).property (g j).property) fun i hi ↦ ?_
  have hgf : (g i : R[X]) ∣ f := hf ▸ Finset.dvd_prod_of_mem _ hi
  have h := proj_eq_mk_of_dvd (f := Submonoid.inclusion (cycloIndex_mono (hCS i)) (g i))
    (by simpa only [Submonoid.coe_inclusion] using hgf) hp.symm
  rw [← proj_restrict (hCS i), hx i hi] at h
  simpa using AdjoinRoot.mk_eq_zero.1 h.symm

/-- For parts with coprime cyclotomic polynomials across parts, a polynomial agreeing with given
elements `y i` of the completions along the parts modulo every index of a part dividing an index
`f` of the union of the parts is unique modulo `f`. -/
private theorem dvd_sub_of_forall_mk_eq
    (hC : ∀ i j, i ≠ j → ∀ m ∈ C i, ∀ n ∈ C j, IsCoprime (cyclotomic m R) (cyclotomic n R))
    {y : ∀ i, CycloCompletion R (C i)} {f : cycloIndex R (⋃ i, C i)} {p p' : R[X]}
    (hp : ∀ i (h : cycloIndex R (C i)), (h : R[X]) ∣ f → AdjoinRoot.mk (h : R[X]) p = proj h (y i))
    (hp' : ∀ i (h : cycloIndex R (C i)), (h : R[X]) ∣ f →
      AdjoinRoot.mk (h : R[X]) p' = proj h (y i)) :
    (f : R[X]) ∣ p - p' := by
  obtain ⟨s, g, hgC, hf⟩ := exists_prod_eq_of_mem_cycloIndex_iUnion f.property
  rw [← hf]
  refine Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦
    isCoprime_of_mem_cycloIndex (hC i j hij) (hgC i) (hgC j)) fun i hi ↦ ?_
  have hgf : g i ∣ f := hf ▸ Finset.dvd_prod_of_mem g hi
  rw [← AdjoinRoot.mk_eq_mk, hp i ⟨g i, hgC i⟩ hgf, hp' i ⟨g i, hgC i⟩ hgf]

/-- For parts with coprime cyclotomic polynomials across parts, given elements `y i` of the
completions along the parts, every index `f` of the union of the parts has a polynomial agreeing
with each `y i` modulo every index of `C i` dividing `f`. -/
private theorem exists_forall_mk_eq
    (hC : ∀ i j, i ≠ j → ∀ m ∈ C i, ∀ n ∈ C j, IsCoprime (cyclotomic m R) (cyclotomic n R))
    (y : ∀ i, CycloCompletion R (C i)) (f : cycloIndex R (⋃ i, C i)) :
    ∃ p : R[X], ∀ i (h : cycloIndex R (C i)), (h : R[X]) ∣ f →
      AdjoinRoot.mk (h : R[X]) p = proj h (y i) := by
  classical
  obtain ⟨s, g, hgC, hf⟩ := exists_prod_eq_of_mem_cycloIndex_iUnion f.property
  have hcop {i j : ι} (hij : i ≠ j) {a b : R[X]} (ha : a ∈ cycloIndex R (C i))
      (hb : b ∈ cycloIndex R (C j)) : IsCoprime a b :=
    isCoprime_of_mem_cycloIndex (hC i j hij) ha hb
  -- The Chinese remainder theorem for the pairwise coprime factors `g i`, `i ∈ s`.
  choose q hq using fun i ↦ AdjoinRoot.mk_surjective (proj ⟨g i, hgC i⟩ (y i))
  obtain ⟨p, hp⟩ := Ideal.exists_forall_sub_mem_ideal (I := fun i : s ↦ Ideal.span {g i})
    (fun i j hij ↦ (Ideal.isCoprime_span_singleton_iff _ _).2
      (hcop (Subtype.coe_injective.ne hij) (hgC i) (hgC j))) fun i ↦ q i
  refine ⟨p, fun i h hhf ↦ ?_⟩
  by_cases hi : i ∈ s
  · -- `h` is coprime to the factors of the other parts, so it divides `g i`.
    rw [← hf, ← Finset.mul_prod_erase s g hi] at hhf
    have hhg : (h : R[X]) ∣ g i := (IsCoprime.prod_right fun j hj ↦
      hcop (Finset.ne_of_mem_erase hj).symm h.property (hgC j)).dvd_of_dvd_mul_right hhf
    rw [proj_eq_mk_of_dvd (g := ⟨g i, hgC i⟩) hhg (hq i).symm, AdjoinRoot.mk_eq_mk]
    exact hhg.trans (Ideal.mem_span_singleton.1 (hp ⟨i, hi⟩))
  · -- `h` is coprime to `f` and divides it, so it is a unit.
    have hu : IsUnit (h : R[X]) := (IsCoprime.prod_right fun j hj ↦
      hcop (fun hij : i = j ↦ hi (hij ▸ hj)) h.property (hgC j)).isUnit_of_dvd' dvd_rfl
        (hf ▸ hhf)
    obtain ⟨r, hr⟩ := AdjoinRoot.mk_surjective (proj h (y i))
    rw [← hr, AdjoinRoot.mk_eq_zero.2 hu.dvd, AdjoinRoot.mk_eq_zero.2 hu.dvd]

/-- The restrictions to parts `C i ⊆ S` covering `S`, with coprime cyclotomic polynomials across
parts, form a bijection `R[q]^S → ∏ i, R[q]^{C i}`. -/
private theorem bijective_pi_restrict
    (hC : ∀ i j, i ≠ j → ∀ m ∈ C i, ∀ n ∈ C j, IsCoprime (cyclotomic m R) (cyclotomic n R))
    (hCS : ∀ i, C i ⊆ S) (hSC : S ⊆ ⋃ i, C i) :
    Function.Bijective (AlgHom.pi fun i ↦ restrict R (hCS i)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ext fun f ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨s, g, hgC, hf⟩ :=
      exists_prod_eq_of_mem_cycloIndex_iUnion (cycloIndex_mono hSC f.property)
    rw [map_zero]
    refine proj_eq_zero_of_forall_proj_restrict_eq_zero hC hCS (g := fun i ↦ ⟨g i, hgC i⟩) hf
      fun i _ ↦ ?_
    have hxi := congrFun hx i
    rw [AlgHom.pi_apply, Pi.zero_apply] at hxi
    rw [hxi, map_zero]
  · choose p hp using fun f : cycloIndex R S ↦
      exists_forall_mk_eq hC y ⟨f, cycloIndex_mono hSC f.property⟩
    refine ⟨⟨fun f ↦ AdjoinRoot.mk (f : R[X]) (p f), mem_polyFamilyCompat.2 fun f f' hff' ↦ ?_⟩,
      funext fun i ↦ ext fun h ↦ ?_⟩
    · rw [AdjoinRoot.algHomOfDvd_mk, AdjoinRoot.mk_eq_mk]
      exact dvd_sub_of_forall_mk_eq hC (f := ⟨f, cycloIndex_mono hSC f.property⟩)
        (fun i h hh ↦ hp f' i h (hh.trans hff')) (hp f)
    · rw [AlgHom.pi_apply, proj_restrict, proj_mk]
      exact hp _ i h dvd_rfl

/-- **Comaximal decomposition** of the cyclotomic completion: if the parts `C i ⊆ S` cover `S` and
the cyclotomic polynomials of orders in different parts are coprime, then
`R[q]^S ≃ ∏ i, R[q]^{C i}` by the order restrictions, as topological `R`-algebras. -/
noncomputable def comaximalEquiv
    (hC : ∀ i j, i ≠ j → ∀ m ∈ C i, ∀ n ∈ C j, IsCoprime (cyclotomic m R) (cyclotomic n R))
    (hCS : ∀ i, C i ⊆ S) (hSC : S ⊆ ⋃ i, C i) :
    CycloCompletion R S ≃A[R] ∀ i, CycloCompletion R (C i) where
  toAlgEquiv := AlgEquiv.ofBijective _ (bijective_pi_restrict hC hCS hSC)
  continuous_toFun := continuous_pi fun i ↦ continuous_restrict (hCS i)
  continuous_invFun := by
    rw [AlgEquiv.invFun_eq_symm]
    refine continuous_iff.2 fun f ↦ ?_
    obtain ⟨s, g, hgC, hf⟩ :=
      exists_prod_eq_of_mem_cycloIndex_iUnion (cycloIndex_mono hSC f.property)
    have he (y : ∀ i, CycloCompletion R (C i)) (i : ι) :
        restrict R (hCS i) ((AlgEquiv.ofBijective _ (bijective_pi_restrict hC hCS hSC)).symm y) =
          y i := by
      have h := congrFun
        ((AlgEquiv.ofBijective _ (bijective_pi_restrict hC hCS hSC)).apply_symm_apply y) i
      rwa [AlgEquiv.ofBijective_apply, AlgHom.pi_apply] at h
    -- The residue modulo `f` only depends on the residues of the parts modulo the `g i`.
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun y ↦ ?_
    filter_upwards [(Filter.eventually_all_finset s).2 fun i _ ↦
      ((isLocallyConstant_proj ⟨g i, hgC i⟩).comp_continuous (continuous_apply i)).eventually_eq
        y] with y' hy'
    rw [Function.comp_apply, Function.comp_apply, ← sub_eq_zero, ← map_sub, ← map_sub]
    refine proj_eq_zero_of_forall_proj_restrict_eq_zero hC hCS (g := fun i ↦ ⟨g i, hgC i⟩) hf
      fun i hi ↦ ?_
    rw [he, Pi.sub_apply, map_sub, sub_eq_zero]
    exact hy' i hi

/-- The components of the comaximal decomposition are the order restrictions. -/
@[simp]
theorem comaximalEquiv_apply
    (hC : ∀ i j, i ≠ j → ∀ m ∈ C i, ∀ n ∈ C j, IsCoprime (cyclotomic m R) (cyclotomic n R))
    (hCS : ∀ i, C i ⊆ S) (hSC : S ⊆ ⋃ i, C i) (x : CycloCompletion R S) (i : ι) :
    comaximalEquiv hC hCS hSC x i = restrict R (hCS i) x := by
  simp [comaximalEquiv]

/-- The element of `R[q]^S` with given restrictions `y i` to the parts restricts to `y i`. -/
@[simp]
theorem restrict_comaximalEquiv_symm
    (hC : ∀ i j, i ≠ j → ∀ m ∈ C i, ∀ n ∈ C j, IsCoprime (cyclotomic m R) (cyclotomic n R))
    (hCS : ∀ i, C i ⊆ S) (hSC : S ⊆ ⋃ i, C i) (y : ∀ i, CycloCompletion R (C i)) (i : ι) :
    restrict R (hCS i) ((comaximalEquiv hC hCS hSC).symm y) = y i := by
  rw [← comaximalEquiv_apply hC hCS hSC, ContinuousAlgEquiv.apply_symm_apply]

/-- The elements of `R[q]^S` restricting to `1` on one part and to `0` on all other parts are
orthogonal idempotents. -/
theorem orthogonalIdempotents_comaximalEquiv_symm_single [DecidableEq ι]
    (hC : ∀ i j, i ≠ j → ∀ m ∈ C i, ∀ n ∈ C j, IsCoprime (cyclotomic m R) (cyclotomic n R))
    (hCS : ∀ i, C i ⊆ S) (hSC : S ⊆ ⋃ i, C i) :
    OrthogonalIdempotents fun i ↦ (comaximalEquiv hC hCS hSC).symm (Pi.single i 1) :=
  (OrthogonalIdempotents.single fun i ↦ CycloCompletion R (C i)).map
    ((comaximalEquiv hC hCS hSC).symm : (∀ i, CycloCompletion R (C i)) →+* CycloCompletion R S)

/-- For finitely many parts, the elements of `R[q]^S` restricting to `1` on one part and to `0` on
all other parts are complete orthogonal idempotents: they also sum to `1`. -/
theorem completeOrthogonalIdempotents_comaximalEquiv_symm_single [Fintype ι] [DecidableEq ι]
    (hC : ∀ i j, i ≠ j → ∀ m ∈ C i, ∀ n ∈ C j, IsCoprime (cyclotomic m R) (cyclotomic n R))
    (hCS : ∀ i, C i ⊆ S) (hSC : S ⊆ ⋃ i, C i) :
    CompleteOrthogonalIdempotents fun i ↦ (comaximalEquiv hC hCS hSC).symm (Pi.single i 1) :=
  (CompleteOrthogonalIdempotents.single fun i ↦ CycloCompletion R (C i)).map
    ((comaximalEquiv hC hCS hSC).symm : (∀ i, CycloCompletion R (C i)) →+* CycloCompletion R S)

/-- Over a nontrivial ring, the element of `R[q]^S` restricting to `1` on a part containing a
positive order and to `0` on all other parts is nonzero. -/
theorem comaximalEquiv_symm_single_ne_zero [DecidableEq ι] [Nontrivial R]
    (hC : ∀ i j, i ≠ j → ∀ m ∈ C i, ∀ n ∈ C j, IsCoprime (cyclotomic m R) (cyclotomic n R))
    (hCS : ∀ i, C i ⊆ S) (hSC : S ⊆ ⋃ i, C i) {i : ι} {m : ℕ} (hm : m ∈ C i) (hm0 : 0 < m) :
    (comaximalEquiv hC hCS hSC).symm (Pi.single i 1) ≠ 0 := by
  have := nontrivial_of_pos (R := R) hm hm0
  intro h
  simpa using congrArg (restrict R (hCS i)) h

/-- Over a nontrivial ring, the element of `R[q]^S` restricting to `1` on a part `C i` and to `0`
on all other parts is a zero divisor once a different part `C j` contains a positive order: its
product with the nonzero idempotent of `C j` is `0`. -/
theorem comaximalEquiv_symm_single_notMem_nonZeroDivisors [DecidableEq ι] [Nontrivial R]
    (hC : ∀ i j, i ≠ j → ∀ m ∈ C i, ∀ n ∈ C j, IsCoprime (cyclotomic m R) (cyclotomic n R))
    (hCS : ∀ i, C i ⊆ S) (hSC : S ⊆ ⋃ i, C i) {i j : ι} (hij : i ≠ j) {n : ℕ} (hn : n ∈ C j)
    (hn0 : 0 < n) :
    (comaximalEquiv hC hCS hSC).symm (Pi.single i 1) ∉ nonZeroDivisors (CycloCompletion R S) :=
  fun h ↦ comaximalEquiv_symm_single_ne_zero hC hCS hSC hn hn0 <|
    (mul_left_mem_nonZeroDivisors_eq_zero_iff h).1
      ((orthogonalIdempotents_comaximalEquiv_symm_single hC hCS hSC).ortho hij)

/-- Over a nontrivial ring, the element of `R[q]^S` restricting to `1` on a part `C i` and to `0`
on all other parts is not `1` once a different part `C j` contains a positive order. -/
theorem comaximalEquiv_symm_single_ne_one [DecidableEq ι] [Nontrivial R]
    (hC : ∀ i j, i ≠ j → ∀ m ∈ C i, ∀ n ∈ C j, IsCoprime (cyclotomic m R) (cyclotomic n R))
    (hCS : ∀ i, C i ⊆ S) (hSC : S ⊆ ⋃ i, C i) {i j : ι} (hij : i ≠ j) {n : ℕ} (hn : n ∈ C j)
    (hn0 : 0 < n) : (comaximalEquiv hC hCS hSC).symm (Pi.single i 1) ≠ 1 := fun h ↦
  comaximalEquiv_symm_single_notMem_nonZeroDivisors hC hCS hSC hij hn hn0 (h ▸ one_mem _)

/-- If two different parts `C i ⊆ S` covering `S`, with coprime cyclotomic polynomials across
parts, contain positive orders, then `R[q]^S` is not a domain. -/
theorem not_isDomain_of_comaximal
    (hC : ∀ i j, i ≠ j → ∀ m ∈ C i, ∀ n ∈ C j, IsCoprime (cyclotomic m R) (cyclotomic n R))
    (hCS : ∀ i, C i ⊆ S) (hSC : S ⊆ ⋃ i, C i) {i j : ι} (hij : i ≠ j) {m n : ℕ} (hm : m ∈ C i)
    (hm0 : 0 < m) (hn : n ∈ C j) (hn0 : 0 < n) : ¬ IsDomain (CycloCompletion R S) := by
  classical
  intro hS
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact false_of_nontrivial_of_subsingleton (CycloCompletion R S)
  exact comaximalEquiv_symm_single_notMem_nonZeroDivisors hC hCS hSC hij hn hn0
    (mem_nonZeroDivisors_of_ne_zero (comaximalEquiv_symm_single_ne_zero hC hCS hSC hm hm0))

/-- **Two-part comaximal decomposition**: if every cyclotomic polynomial of an order in `S` is
coprime to every one of an order in `T`, then `R[q]^{S ∪ T} ≃ R[q]^S × R[q]^T` by the order
restrictions, as topological `R`-algebras. -/
noncomputable def comaximalProdEquiv {T : Set ℕ}
    (hST : ∀ m ∈ S, ∀ n ∈ T, IsCoprime (cyclotomic m R) (cyclotomic n R)) :
    CycloCompletion R (S ∪ T) ≃A[R] CycloCompletion R S × CycloCompletion R T :=
  (comaximalEquiv (C := ![S, T])
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun h ↦ (h rfl).elim, fun _ ↦ hST⟩,
      Fin.forall_fin_two.2 ⟨fun _ m hm n hn ↦ (hST n hn m hm).symm, fun h ↦ (h rfl).elim⟩⟩)
    (Fin.forall_fin_two.2 ⟨Set.subset_union_left, Set.subset_union_right⟩)
    (Set.union_subset (Set.subset_iUnion _ 0) (Set.subset_iUnion _ 1))).trans
  { toAlgEquiv := AlgEquiv.ofCommutes (RingEquiv.piFinTwo fun i ↦ CycloCompletion R (![S, T] i))
      fun _ ↦ rfl
    continuous_toFun := (Homeomorph.piFinTwo fun i ↦ CycloCompletion R (![S, T] i)).continuous
    continuous_invFun :=
      (Homeomorph.piFinTwo fun i ↦ CycloCompletion R (![S, T] i)).symm.continuous }

/-- The components of the two-part comaximal decomposition are the order restrictions. -/
@[simp]
theorem comaximalProdEquiv_apply {T : Set ℕ}
    (hST : ∀ m ∈ S, ∀ n ∈ T, IsCoprime (cyclotomic m R) (cyclotomic n R))
    (x : CycloCompletion R (S ∪ T)) :
    comaximalProdEquiv hST x =
      (restrict R Set.subset_union_left x, restrict R Set.subset_union_right x) := by
  -- The components of `RingEquiv.piFinTwo` are the coordinates at `0` and `1`, which are the
  -- restrictions to `![S, T] 0 = S` and `![S, T] 1 = T`.
  rw [comaximalProdEquiv]
  rfl

/-- The element of `R[q]^{S ∪ T}` with restrictions `z.1` to `S` and `z.2` to `T` restricts to
`z.1` on `S`. -/
@[simp]
theorem restrict_union_left_comaximalProdEquiv_symm {T : Set ℕ}
    (hST : ∀ m ∈ S, ∀ n ∈ T, IsCoprime (cyclotomic m R) (cyclotomic n R))
    (z : CycloCompletion R S × CycloCompletion R T) :
    restrict R Set.subset_union_left ((comaximalProdEquiv hST).symm z) = z.1 :=
  congrArg Prod.fst ((comaximalProdEquiv_apply hST _).symm.trans
    ((comaximalProdEquiv hST).apply_symm_apply z))

/-- The element of `R[q]^{S ∪ T}` with restrictions `z.1` to `S` and `z.2` to `T` restricts to
`z.2` on `T`. -/
@[simp]
theorem restrict_union_right_comaximalProdEquiv_symm {T : Set ℕ}
    (hST : ∀ m ∈ S, ∀ n ∈ T, IsCoprime (cyclotomic m R) (cyclotomic n R))
    (z : CycloCompletion R S × CycloCompletion R T) :
    restrict R Set.subset_union_right ((comaximalProdEquiv hST).symm z) = z.2 :=
  congrArg Prod.snd ((comaximalProdEquiv_apply hST _).symm.trans
    ((comaximalProdEquiv hST).apply_symm_apply z))

/-! ### Pairwise coprime orders -/

/-- If the cyclotomic polynomials of distinct orders of `S` are coprime, so are those of orders in
different parts `{n}`, `n ∈ S`. -/
private theorem isCoprime_of_mem_singleton
    (hS : S.Pairwise fun m n ↦ IsCoprime (cyclotomic m R) (cyclotomic n R)) (i j : S) (hij : i ≠ j)
    (m : ℕ) (hm : m ∈ ({(i : ℕ)} : Set ℕ)) (n : ℕ) (hn : n ∈ ({(j : ℕ)} : Set ℕ)) :
    IsCoprime (cyclotomic m R) (cyclotomic n R) := by
  rw [Set.mem_singleton_iff] at hm hn
  exact hm ▸ hn ▸ hS i.property j.property (Subtype.coe_ne_coe.2 hij)

/-- **Singleton decomposition**: if the cyclotomic polynomials of distinct orders of `S` are
coprime, then `R[q]^S ≃ ∏_{n ∈ S} R[q]^{n}` by the restrictions to the single orders, as
topological `R`-algebras. -/
noncomputable def piSingletonEquiv
    (hS : S.Pairwise fun m n ↦ IsCoprime (cyclotomic m R) (cyclotomic n R)) :
    CycloCompletion R S ≃A[R] ∀ n : S, CycloCompletion R {(n : ℕ)} :=
  comaximalEquiv (isCoprime_of_mem_singleton hS) (fun n ↦ Set.singleton_subset_iff.2 n.property)
    fun n hn ↦ Set.mem_iUnion.2 ⟨⟨n, hn⟩, rfl⟩

/-- The components of the singleton decomposition are the restrictions to the single orders. -/
@[simp]
theorem piSingletonEquiv_apply
    (hS : S.Pairwise fun m n ↦ IsCoprime (cyclotomic m R) (cyclotomic n R))
    (x : CycloCompletion R S) (n : S) :
    piSingletonEquiv hS x n = restrict R (Set.singleton_subset_iff.2 n.property) x :=
  comaximalEquiv_apply _ _ _ x n

/-- The element of `R[q]^S` with given restrictions `y n` to the single orders restricts to
`y n`. -/
@[simp]
theorem restrict_piSingletonEquiv_symm
    (hS : S.Pairwise fun m n ↦ IsCoprime (cyclotomic m R) (cyclotomic n R))
    (y : ∀ n : S, CycloCompletion R {(n : ℕ)}) (n : S) :
    restrict R (Set.singleton_subset_iff.2 n.property) ((piSingletonEquiv hS).symm y) = y n := by
  rw [← piSingletonEquiv_apply hS, ContinuousAlgEquiv.apply_symm_apply]

/-- If the cyclotomic polynomials of distinct orders of `S` are coprime, every family of residues
modulo the `Φ_n`, `n ∈ S`, is the family of universal values of an element of `R[q]^S`. -/
theorem universalValues_surjective
    (hS : S.Pairwise fun m n ↦ IsCoprime (cyclotomic m R) (cyclotomic n R)) :
    Function.Surjective (universalValues R (Set.Subset.refl S)) := fun a ↦ by
  -- Lift each residue to the completion at its single order, and glue the lifts.
  choose y hy using fun n : S ↦
    proj_surjective (g := fun f : cycloIndex R {(n : ℕ)} ↦ (f : R[X]))
      ⟨cyclotomic n R, cyclotomic_mem_cycloIndex rfl⟩ (a n)
  refine ⟨(piSingletonEquiv hS).symm y, funext fun n ↦ ?_⟩
  rw [universalValues_apply, ← hy n, ← restrict_piSingletonEquiv_symm hS y n, proj_restrict]
  rfl

/-- The universal values of the product of `Φ_n` with the element restricting to `1` on `{n}` and
to `0` on the other orders of `S` are all `0`. -/
theorem universalValues_cyclotomic_mul_piSingletonEquiv_symm_single
    (hS : S.Pairwise fun m n ↦ IsCoprime (cyclotomic m R) (cyclotomic n R)) {n : ℕ} (hn : n ∈ S) :
    universalValues R (Set.Subset.refl S) (fromPoly R S (cyclotomic n R) *
      (piSingletonEquiv hS).symm (Pi.single ⟨n, hn⟩ 1)) = 0 := by
  classical
  funext m
  rw [Pi.zero_apply, universalValues_apply, map_mul]
  rcases eq_or_ne m ⟨n, hn⟩ with rfl | hmn
  · -- Modulo `Φ_n`, the factor `Φ_n` vanishes.
    rw [proj_fromPoly]
    exact mul_eq_zero_of_left AdjoinRoot.mk_self _
  · -- Modulo `Φ_m` for `m ≠ n`, the other factor vanishes, as its restriction to `{m}` does.
    have h := proj_restrict (Set.singleton_subset_iff.2 m.property)
      (⟨cyclotomic m R, cyclotomic_mem_cycloIndex rfl⟩ : cycloIndex R {(m : ℕ)})
      ((piSingletonEquiv hS).symm (Pi.single ⟨n, hn⟩ 1))
    rw [restrict_piSingletonEquiv_symm, Pi.single_eq_of_ne hmn, map_zero] at h
    exact mul_eq_zero_of_right _ h.symm

/-- Over a nontrivial ring, for a positive order `n ∈ S`, the product of `Φ_n` with the element
restricting to `1` on `{n}` and to `0` on the other orders is nonzero: its restriction to `{n}` is
the image of `Φ_n`. -/
theorem cyclotomic_mul_piSingletonEquiv_symm_single_ne_zero [Nontrivial R]
    (hS : S.Pairwise fun m n ↦ IsCoprime (cyclotomic m R) (cyclotomic n R)) {n : ℕ} (hn : n ∈ S)
    (hn0 : 0 < n) :
    fromPoly R S (cyclotomic n R) * (piSingletonEquiv hS).symm (Pi.single ⟨n, hn⟩ 1) ≠ 0 := by
  classical
  intro hx
  have h := congrArg (restrict R (Set.singleton_subset_iff.2 hn)) hx
  rw [map_mul, restrict_fromPoly, restrict_piSingletonEquiv_symm hS _ ⟨n, hn⟩, Pi.single_eq_same,
    mul_one, map_zero] at h
  exact cyclotomic_ne_zero n R
    (fromPoly_injective (Set.mem_singleton n) hn0 (h.trans (map_zero _).symm))

/-- Over a nontrivial ring, if the cyclotomic polynomials of distinct orders of `S` are coprime
and `S` contains a positive order `n`, the universal values do not determine the elements of
`R[q]^S`: the product of `Φ_n` with the element restricting to `1` on `{n}` and to `0` on the
other orders is nonzero, with all universal values `0`. -/
theorem universalValues_not_injective [Nontrivial R]
    (hS : S.Pairwise fun m n ↦ IsCoprime (cyclotomic m R) (cyclotomic n R)) {n : ℕ} (hn : n ∈ S)
    (hn0 : 0 < n) : ¬Function.Injective (universalValues R (Set.Subset.refl S)) := fun hinj ↦
  cyclotomic_mul_piSingletonEquiv_symm_single_ne_zero hS hn hn0 <| hinj <| by
    rw [universalValues_cyclotomic_mul_piSingletonEquiv_symm_single, map_zero]

/-- If every order of `S` is a unit of `R` and `S` has two orders, then `R[q]^S` is not a domain:
the cyclotomic polynomials of distinct orders of `S` are coprime, and over a nontrivial ring the
orders are positive. -/
theorem not_isDomain_of_forall_isUnit (hS : ∀ n ∈ S, IsUnit (n : R)) (hS2 : S.Nontrivial) :
    ¬IsDomain (CycloCompletion R S) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact fun h ↦ not_nontrivial (CycloCompletion R S) h.toNontrivial
  obtain ⟨m, hm, n, hn, hmn⟩ := hS2
  -- Over a nontrivial ring the orders of `S` are positive, as `0` is not a unit.
  have hpos {k : ℕ} (hk : k ∈ S) : 0 < k :=
    Nat.pos_of_ne_zero fun hk0 ↦ by simpa [hk0] using hS k hk
  exact not_isDomain_of_comaximal (C := fun k : S ↦ {(k : ℕ)})
    (isCoprime_of_mem_singleton fun k hk l hl hkl ↦
      isCoprime_cyclotomic_of_isUnit hkl (hS k hk) (hS l hl))
    (fun k ↦ Set.singleton_subset_iff.2 k.property) (fun k hk ↦ Set.mem_iUnion.2 ⟨⟨k, hk⟩, rfl⟩)
    (i := ⟨m, hm⟩) (j := ⟨n, hn⟩) (Subtype.coe_ne_coe.1 hmn) rfl (hpos hm) rfl (hpos hn)

end TauCeti.CycloCompletion
