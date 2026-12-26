/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Element.Conj
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Element.Orbit
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Number
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Weyl.CoprimeExponents
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Weyl.Coxeter.Element
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Exponents
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import TauCeti.LinearAlgebra.RootSystem.Basic
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.BaseChange
import TauCeti.RepresentationTheory.SymmetricAlgebra.Weyl.Molien
import TauCeti.RingTheory.Polynomial.Roots

/-!
# The Coxeter number and the exponents of a Weyl group

Let `b` be a base of a finite irreducible reduced crystallographic root system of rank `r`, on a
finite-dimensional space over a field `K` of characteristic zero. Let `c` be a Coxeter element, a
product of the `r` simple reflections in some order, and let `h` be its order, the **Coxeter
number**. This file proves:

* the number of roots is `|Φ| = r h`, equivalently `|Φ⁺| = r h / 2`, here over an algebraically
  closed field containing `ℝ`;
* the multiset of basic-invariant exponents `dᵢ - 1` equals `(classifiedDynkinType b).exponents`,
  and the multiset of invariant degrees `dᵢ` equals `(classifiedDynkinType b).degrees`;
* every exponent `dᵢ - 1`, for the degrees `dᵢ` of a homogeneous basic invariant system, is less
  than `h`;
* every `a < h` coprime to `h` is an exponent.

With the computation of the eigenvalues of the bipartite Coxeter element at a regular
eigenvector (`RootPairing.exists_isPrimitiveRoot_charpoly_bipartiteCoxeterElement_eq_prod`), the
exponents are first identified over an algebraically closed field `K` containing `ℝ`, such as `ℂ`:
the eigenvalues of `c` are `ζ ^ eᵢ` for a primitive `h`-th root of unity `ζ`, with exponents
`1 ≤ eᵢ < h` (the lower bound is `RootPairing.two_le_of_injective_aeval_weylGroupRootRep_dual`).
Comparing this rational characteristic polynomial with the Coxeter-matrix factorization from
`TauCeti.Coxeter.map_charpoly_coxeterElement_eq_prod` then identifies the basic-invariant exponents
and degrees with the Dynkin-type lists `exponents` and `degrees`.

Over an arbitrary field of characteristic zero, the degrees are those of the pinned model of the
same Dynkin type over `ℂ` (`TauCeti.DynkinType.rootSystemBaseChange`), since root systems whose
bases have the same Cartan matrix have the same degrees
(`RootPairing.map_univ_eq_of_cartanMatrix_eq`, from Molien's formula). The coprime statement
then follows from the corresponding property of the exponent lists
(`TauCeti.DynkinType.mem_exponents_of_coprime`), as the order of a Coxeter element is the Coxeter
number of the classified type over any such field
(`RootPairing.Base.orderOf_wordProd_eq_coxeterNumber_classifiedDynkinType`).

## The argument over an algebraically closed field

The bipartite Coxeter element `c` has a regular eigenvector for a primitive `h`-th root of unity
`ζ`, and since its characteristic polynomial is rational, the eigenvalue computation there holds
with `ζ` replaced by any primitive `h`-th root of unity
(`RootPairing.charpoly_weylGroupRootRep_of_isRegularWeight_of_isPrimitiveRoot`). Using `ζ` and
`ζ⁻¹` shows that the exponents `eᵢ` modulo `h` are stable under `e ↦ -e`, with multiplicity.
None of them is `0` modulo `h`, as `1` is not an eigenvalue of `c`, so they pair off and
`2 ∑ᵢ (eᵢ % h) = r h`. On the other hand `∑ᵢ eᵢ = |Φ⁺|`
(`RootPairing.sum_sub_one_eq_ncard_posRoots_of_bijective_aeval_weylGroupRootRep_dual`) and every
`⟨c⟩`-orbit of roots meets the inversion set of `c`, which has `r` elements, within `h` steps,
so `2 |Φ⁺| = |Φ| ≤ r h` (`TauCeti.natCard_le_orderOf_wordProd_mul_length`). As `eᵢ % h ≤ eᵢ`,
all these inequalities are equalities: `|Φ| = r h` and `eᵢ % h = eᵢ`. Since all Coxeter elements
are conjugate, the results hold for every Coxeter element.

## Main results

* `RootPairing.natCard_eq_finrank_mul_orderOf_wordProd`: the number of roots is the rank times the
  order of any Coxeter element.
* `RootPairing.map_sub_one_eq_exponents_classifiedDynkinType`: the multiset of exponents `dᵢ - 1`
  of any homogeneous basic invariant system equals
  `Multiset.ofList (classifiedDynkinType b).exponents`.
* `RootPairing.map_eq_degrees_classifiedDynkinType`: the multiset of degrees `dᵢ` of any
  homogeneous basic invariant system equals `Multiset.ofList (classifiedDynkinType b).degrees`.
* `RootPairing.degree_sub_one_lt_orderOf_wordProd`: every exponent `dᵢ - 1` of a homogeneous basic
  invariant system is less than the order of any Coxeter element.
* `RootPairing.exists_degree_eq_of_coprime`: every `a` less than and coprime to the order of a
  Coxeter element is an exponent.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Ch. V, §6, no. 2.
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge University Press (1990),
  §§3.18–3.20.
* R. Steinberg, *Finite reflection groups*, Trans. Amer. Math. Soc. **91** (1959), 493–504,
  Corollary 4.3.
* T. A. Springer, *Regular elements of finite reflection groups*, Invent. Math. **25** (1974),
  159–198, §4.
-/

public section

open Polynomial SymmetricAlgebra TauCeti TauCeti.SymmetricAlgebra

namespace RootPairing

section IsAlgClosed

variable {ι K M N κ : Type*} [Field K] [CharZero K] [Algebra ℝ K] [IsAlgClosed K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  (P : RootPairing ι K M N) [Finite ι] [Nonempty ι] [P.IsCrystallographic] [P.IsReduced]
  [P.IsIrreducible]

/-- The two results of this file for the bipartite Coxeter element: `|Φ| = r h` and `eᵢ < h`. -/
private theorem natCard_eq_and_degree_sub_one_lt_orderOf_bipartiteCoxeterElement
    [FiniteDimensional K M] [Finite κ]
    (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    {f : κ → P.weylGroupRootRep.dual.symmetricAlgebraInvariants} {d : κ → ℕ}
    (hf : ∀ k, (f k : SymmetricAlgebra K (Module.Dual K M)) ∈
      homogeneousSubmodule K (Module.Dual K M) (d k))
    (hbij : Function.Bijective (MvPolynomial.aeval (R := K) f)) :
    Nat.card ι =
        Module.finrank K M * orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) ∧
      ∀ k, d k - 1 < orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) := by
  classical
  have := Fintype.ofFinite κ
  set g := (weylCoxeterSystem P b).bipartiteCoxeterElement c
  have := P.finite_weylGroup_of_isCrystallographic
  have : NeZero (orderOf g) := ⟨(orderOf_pos g).ne'⟩
  -- Springer's formula holds for every primitive `h`-th root of unity, so the eigenvalues
  -- `ζ ^ eᵢ` of `c` are stable under inversion.
  obtain ⟨x, ζ, hx, hgx, hζ⟩ :=
    P.exists_isRegularWeight_bipartiteCoxeterElement_smul_eq_smul_isPrimitiveRoot b c
  have hchar {ξ : K} (hξ : IsPrimitiveRoot ξ (orderOf g)) :=
    P.charpoly_weylGroupRootRep_of_isRegularWeight_of_isPrimitiveRoot b hf hbij hx hgx hζ hξ
  have hsym := (hchar hζ).symm.trans (hchar hζ.inv)
  obtain ⟨l₁, l₂, -, -, hnd, hall, hw⟩ :=
    (weylCoxeterSystem P b).exists_wordProd_eq_bipartiteCoxeterElement c
  rw [weylCoxeterSystem_wordProd] at hw
  -- No exponent is divisible by `h`, since `1` is not an eigenvalue of `c`.
  have hdvd (k : κ) : ¬ orderOf g ∣ d k - 1 := fun hk ↦ by
    refine not_hasEigenvalue_one_wordProd b hnd hall ?_
    rw [hw, Module.End.hasEigenvalue_iff_isRoot_charpoly, hchar hζ, IsRoot.def, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [(hζ.pow_eq_one_iff_dvd _).2 hk])
  have hpair := hζ.two_mul_sum_mod_eq_mul_card hdvd hsym
  have hcard : Fintype.card κ = Module.finrank K M := by
    rw [← Nat.card_eq_fintype_card,
      P.natCard_eq_finrank_of_bijective_aeval_weylGroupRootRep_dual hbij]
  have hlen : (l₁ ++ l₂).length = Module.finrank K M := by
    rw [Module.finrank_eq_card_basis b.toWeightBasis, ← List.toFinset_card_of_nodup hnd,
      Finset.eq_univ_iff_forall.mpr fun i ↦ List.mem_toFinset.mpr (hall i), Finset.card_univ]
  have hle := natCard_le_orderOf_wordProd_mul_length b hnd hall
  rw [hw, hlen] at hle
  have hsum := P.sum_sub_one_eq_ncard_posRoots_of_bijective_aeval_weylGroupRootRep_dual b hf hbij
  have htwo := two_mul_ncard_posRoots P b
  have hmod : ∑ k, (d k - 1) % orderOf g ≤ ∑ k, (d k - 1) :=
    Finset.sum_le_sum fun k _ ↦ Nat.mod_le _ _
  rw [hcard] at hpair
  -- `2 ∑ (eᵢ % h) = r h ≥ |Φ| = 2 ∑ eᵢ ≥ 2 ∑ (eᵢ % h)`, so all are equal.
  have heq : ∑ k, (d k - 1) % orderOf g = ∑ k, (d k - 1) := by
    rw [mul_comm] at hle
    linarith
  refine ⟨by rw [mul_comm]; linarith, fun k ↦ ?_⟩
  have := (Finset.sum_eq_sum_iff_of_le fun k _ ↦ Nat.mod_le (d k - 1) (orderOf g)).mp heq k
    (Finset.mem_univ k)
  rw [← this]
  exact Nat.mod_lt _ (orderOf_pos g)

/-- **The Coxeter number is the number of roots divided by the rank.** For a base of a finite
irreducible reduced crystallographic root system over an algebraically closed field containing
`ℝ`, the number of roots is the rank `r` times the order `h`
of any Coxeter element, a product of all the simple reflections, each exactly once. Equivalently
(`TauCeti.two_mul_ncard_posRoots`), there are `r h / 2` positive roots. -/
theorem natCard_eq_finrank_mul_orderOf_wordProd (b : P.Base) {l : List b.support}
    (hl : l.Nodup) (hl' : ∀ i, i ∈ l) :
    Nat.card ι = Module.finrank K M * orderOf (wordProd P b l) := by
  have := P.finite_weight_of_isRootSystem
  obtain ⟨f, hfd, hbij⟩ := P.exists_bijective_aeval_weylGroupRootRep_dual_of_isCrystallographic
  choose d _ hd using hfd
  obtain ⟨c⟩ := nonempty_coloring_graph_coxeterMatrixOfBase P b
  rw [← P.orderOf_bipartiteCoxeterElement_eq_orderOf_wordProd b c hl hl']
  exact (P.natCard_eq_and_degree_sub_one_lt_orderOf_bipartiteCoxeterElement b c hd hbij).1

/-- The exponents of a basic invariant system are those of the classified Dynkin type, over an
algebraically closed field containing `ℝ`. -/
private theorem map_sub_one_eq_exponents_classifiedDynkinType_of_isAlgClosed [Fintype κ]
    (b : P.Base)
    {f : κ → P.weylGroupRootRep.dual.symmetricAlgebraInvariants} {d : κ → ℕ}
    (hf : ∀ k, (f k : SymmetricAlgebra K (Module.Dual K M)) ∈
      homogeneousSubmodule K (Module.Dual K M) (d k))
    (hbij : Function.Bijective (MvPolynomial.aeval (R := K) f)) :
    Finset.univ.val.map (fun k ↦ d k - 1) = Multiset.ofList (classifiedDynkinType b).exponents := by
  classical
  have := P.finite_weight_of_isRootSystem
  obtain ⟨c⟩ := nonempty_coloring_graph_coxeterMatrixOfBase P b
  have := P.finite_weylGroup_of_isCrystallographic
  obtain ⟨ζ, hζ, hchar⟩ :=
    P.exists_isPrimitiveRoot_charpoly_bipartiteCoxeterElement_eq_prod b c hf hbij
  obtain ⟨l₁, l₂, -, -, hnd, hall, hw⟩ :=
    (weylCoxeterSystem P b).exists_wordProd_eq_bipartiteCoxeterElement c
  rw [weylCoxeterSystem_wordProd] at hw
  set l := l₁ ++ l₂
  set g := (weylCoxeterSystem P b).bipartiteCoxeterElement c
  let t := classifiedDynkinType b
  have ht : t.Valid := valid_classifiedDynkinType b
  have hct : HasCartanType P b t := hasCartanType_classifiedDynkinType b
  have hh : orderOf g = t.coxeterNumber := by
    rw [← hw]
    exact b.orderOf_wordProd_eq_coxeterNumber_classifiedDynkinType hnd hall
  have hcharCox : (P.weylGroupRootRep g).charpoly =
      (Matrix.coxeterElement t.cartanMatrix).charpoly.map (Int.castRingHom K) := by
    rw [← hw, (b.actsBy_wordProd l).charpoly_weylGroupRootRep,
      Coxeter.charpoly_of_hasCartanType_of_actsBy hct hnd hall (b.actsBy_wordProd l)]
  have hprodK := hchar.symm.trans (hcharCox.trans
    (Coxeter.map_charpoly_coxeterElement_eq_prod ht (hh ▸ hζ)))
  have hrootsEq := congrArg Polynomial.roots hprodK
  simp only [roots_prod_X_sub_C_map] at hrootsEq
  let s₁ : Multiset ℕ := Finset.univ.val.map fun k ↦ d k - 1
  let s₂ : Multiset ℕ := Finset.univ.val.map fun i : Fin t.exponents.length ↦ t.exponents[i]
  have hs₂ : s₂ = Multiset.ofList t.exponents := by
    dsimp only [s₂]
    rw [Fin.univ_val_map]
    exact congrArg Multiset.ofList List.ofFn_getElem
  rw [← hs₂]
  have hlt_bipartite :=
    (P.natCard_eq_and_degree_sub_one_lt_orderOf_bipartiteCoxeterElement b c hf hbij).2
  have hlt₁ : ∀ a ∈ s₁, a < orderOf g := by
    intro a ha
    rw [Multiset.mem_map] at ha
    obtain ⟨k, -, rfl⟩ := ha
    exact hlt_bipartite k
  have hlt₂ : ∀ a ∈ s₂, a < orderOf g := by
    intro a ha
    rw [hs₂, Multiset.mem_coe] at ha
    exact hh ▸ t.lt_coxeterNumber_of_mem_exponents ht ha
  have hfin : s₁.pmap Fin.mk hlt₁ = s₂.pmap Fin.mk hlt₂ := by
    refine Multiset.map_injective
      (fun a b hab ↦ Fin.ext (hζ.pow_inj a.isLt b.isLt hab)) ?_
    simpa [s₁, s₂, Multiset.map_pmap, Multiset.pmap_eq_map, Multiset.map_map,
      Function.comp_def] using hrootsEq
  simpa [Multiset.map_pmap, Multiset.pmap_eq_map] using congrArg (Multiset.map Fin.val) hfin

end IsAlgClosed

section CharZero

variable {ι K M N κ : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] (P : RootPairing ι K M N) [Finite ι] [Nonempty ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]

/-- **The basic-invariant exponents of `Sym(M*)^W` equal the exponents of the classified Dynkin
type.** For any base `b` of a finite irreducible reduced crystallographic root system over a field
of characteristic zero, and any finite homogeneous basic invariant system of `Sym(M*)^W` with
degrees `d`, the multiset of exponents `d k - 1` equals
`Multiset.ofList (classifiedDynkinType b).exponents`. -/
theorem map_sub_one_eq_exponents_classifiedDynkinType [Fintype κ] (b : P.Base)
    {f : κ → P.weylGroupRootRep.dual.symmetricAlgebraInvariants} {d : κ → ℕ}
    (hf : ∀ k, (f k : SymmetricAlgebra K (Module.Dual K M)) ∈
      homogeneousSubmodule K (Module.Dual K M) (d k))
    (hbij : Function.Bijective (MvPolynomial.aeval (R := K) f)) :
    Finset.univ.val.map (fun k ↦ d k - 1) =
      Multiset.ofList (classifiedDynkinType b).exponents := by
  -- Compare with the pinned model of the same Dynkin type over `ℂ`, whose base has the same
  -- Cartan matrix, so whose basic invariants have the same degrees.
  set t := classifiedDynkinType b
  have ht : t.Valid := valid_classifiedDynkinType b
  have : Nonempty (Fin t.numRoots) := ⟨⟨0, DynkinType.numRoots_pos ht⟩⟩
  set P₂ := t.rootSystemBaseChange ht ℂ
  set b₂ := t.baseChangeBase ht ℂ
  obtain ⟨e, he⟩ := (hasCartanType_classifiedDynkinType b).exists_supportEquiv_cartanMatrix_eq
    (t.hasCartanType_baseChange ht ℂ)
  obtain ⟨f₂, hfd₂, hbij₂⟩ := P₂.exists_bijective_aeval_weylGroupRootRep_dual_of_isCrystallographic
  choose d₂ _ hd₂ using hfd₂
  have hdeg := P.map_univ_eq_of_cartanMatrix_eq b b₂ e he hf hbij hd₂ hbij₂
  have hexp := P₂.map_sub_one_eq_exponents_classifiedDynkinType_of_isAlgClosed b₂ hd₂ hbij₂
  rw [(t.hasCartanType_baseChange ht ℂ).classifiedDynkinType_eq ht] at hexp
  rw [← hexp]
  simpa only [Multiset.map_map, Function.comp_def] using congrArg (Multiset.map (· - 1)) hdeg

/-- **The basic invariant degrees of `Sym(M*)^W` equal the fundamental degrees of the classified
Dynkin type.** For any base `b` of a finite irreducible reduced crystallographic root system over
a field of characteristic zero, and any finite homogeneous basic invariant system of
`Sym(M*)^W` with degrees `d`, the multiset of degrees `d k` equals
`Multiset.ofList (classifiedDynkinType b).degrees`. -/
theorem map_eq_degrees_classifiedDynkinType [Fintype κ] (b : P.Base)
    {f : κ → P.weylGroupRootRep.dual.symmetricAlgebraInvariants} {d : κ → ℕ}
    (hf : ∀ k, (f k : SymmetricAlgebra K (Module.Dual K M)) ∈
      homogeneousSubmodule K (Module.Dual K M) (d k))
    (hbij : Function.Bijective (MvPolynomial.aeval (R := K) f)) :
    Finset.univ.val.map d = Multiset.ofList (classifiedDynkinType b).degrees := by
  have heq : (Finset.univ.val.map (fun k ↦ d k - 1)).map (· + 1) =
      (Multiset.ofList (classifiedDynkinType b).exponents).map (· + 1) :=
    congrArg (Multiset.map (· + 1)) (P.map_sub_one_eq_exponents_classifiedDynkinType b hf hbij)
  rw [Multiset.map_coe, ← DynkinType.degrees_def, Multiset.map_map] at heq
  refine (Multiset.map_congr rfl fun k _ ↦ ?_).symm.trans heq
  have h2 := P.two_le_of_injective_aeval_weylGroupRootRep_dual hf hbij.injective k
  dsimp only [Function.comp_apply]
  omega

/-- **The exponents are less than the Coxeter number.** For a base of a finite irreducible reduced
crystallographic root system over a field of characteristic zero, every exponent `d k - 1` of a
finite homogeneous basic invariant system of `Sym(M*)^W` is less than the order of any Coxeter
element. -/
theorem degree_sub_one_lt_orderOf_wordProd [Finite κ] (b : P.Base) {l : List b.support}
    (hl : l.Nodup) (hl' : ∀ i, i ∈ l)
    {f : κ → P.weylGroupRootRep.dual.symmetricAlgebraInvariants} {d : κ → ℕ}
    (hf : ∀ k, (f k : SymmetricAlgebra K (Module.Dual K M)) ∈
      homogeneousSubmodule K (Module.Dual K M) (d k))
    (hbij : Function.Bijective (MvPolynomial.aeval (R := K) f)) (k : κ) :
    d k - 1 < orderOf (wordProd P b l) := by
  have := Fintype.ofFinite κ
  rw [b.orderOf_wordProd_eq_coxeterNumber_classifiedDynkinType hl hl']
  refine DynkinType.lt_coxeterNumber_of_mem_exponents (valid_classifiedDynkinType b) ?_
  rw [← Multiset.mem_coe, ← P.map_sub_one_eq_exponents_classifiedDynkinType b hf hbij]
  exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val k)

/-- **The coprime exponents.** For a base of a finite irreducible reduced crystallographic root
system over a field of characteristic zero, let `h` be the order of a Coxeter element, a product
of all the simple reflections, each exactly once. Every `a < h` coprime to `h` is an exponent:
`a + 1` is the degree of some member of any finite homogeneous basic invariant system of
`Sym(M*)^W`. -/
theorem exists_degree_eq_of_coprime [Finite κ] (b : P.Base) {l : List b.support}
    (hl : l.Nodup) (hl' : ∀ i, i ∈ l)
    {f : κ → P.weylGroupRootRep.dual.symmetricAlgebraInvariants} {d : κ → ℕ}
    (hf : ∀ k, (f k : SymmetricAlgebra K (Module.Dual K M)) ∈
      homogeneousSubmodule K (Module.Dual K M) (d k))
    (hbij : Function.Bijective (MvPolynomial.aeval (R := K) f)) {a : ℕ}
    (ha : a < orderOf (wordProd P b l)) (hcop : a.Coprime (orderOf (wordProd P b l))) :
    ∃ k, d k = a + 1 := by
  have := Fintype.ofFinite κ
  rw [b.orderOf_wordProd_eq_coxeterNumber_classifiedDynkinType hl hl'] at ha hcop
  have hmem := DynkinType.mem_exponents_of_coprime (valid_classifiedDynkinType b) ha hcop
  rw [← Multiset.mem_coe, ← P.map_sub_one_eq_exponents_classifiedDynkinType b hf hbij] at hmem
  obtain ⟨k, -, hk⟩ := Multiset.mem_map.1 hmem
  have h2 := P.two_le_of_injective_aeval_weylGroupRootRep_dual hf hbij.injective k
  exact ⟨k, by omega⟩

end CharZero

end RootPairing
