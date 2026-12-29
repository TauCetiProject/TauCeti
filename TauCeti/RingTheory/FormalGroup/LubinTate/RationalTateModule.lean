/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.LubinTate.Character.Basic
public import TauCeti.RingTheory.FormalGroup.Module.UniversalCover.RationalTateModule
public import TauCeti.Topology.Algebra.TopologicallyNilpotent.Basic
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# The rational Tate module of a Lubin–Tate formal module

Let `O` be a complete discrete valuation ring with uniformizer `π` and residue field of cardinality
`q`, let `f` be a Lubin–Tate polynomial for `π`, and let `S` be a complete Hausdorff linearly
topologised domain containing `O` in which `π` is topologically nilpotent. The points of the
Lubin–Tate formal module of `f` over `S` killed by `π ^ m` are the roots in `S` of the `m`-th
iterate of `f`. If all iterates split over `S`, then the rational Tate module of the formal module
along `π` (`TauCeti.FormalModule.rationalTateModule`) is a one-dimensional vector space over
`K = O[1/π]`, and continuous `O`-algebra automorphisms of `S` act on it through the Lubin–Tate
character.

The theory of the division fields evaluates `[a]_f` at a root of an iterate algebraically, by
Weierstrass division (`Polynomial.IsDistinguishedAt.aevalRoot`), while the points of the formal
module over `S` evaluate it as a convergent series. `val_smul_eq_aevalRoot` identifies the two.

## Main results

All names are in the namespace `TauCeti.IsLubinTatePolynomial`.

* `pow_smul_topNilpotentPoint_eq_zero_iff`: torsion points are roots of the iterates.
* `val_smul_eq_aevalRoot`: the two evaluations of `[a]_f` at a torsion point agree.
* `finrank_rationalTateModule`: the rational Tate module is one-dimensional.
* `mapUniversalCover_eq_character_smul`: automorphisms of `S` act on the rational Tate module
  through the Lubin–Tate character.

## References

* J. Lubin and J. Tate, *Formal complex multiplication in local fields*, Ann. of Math. 81
  (1965), 380–387, Theorem 2.
* P. Scholze and J. Weinstein, *Moduli of p-divisible groups*, Camb. J. Math. 1 (2013), §3.1.
-/

public section

noncomputable section

open Polynomial IsLocalRing

namespace TauCeti.IsLubinTatePolynomial

open FormalGroup

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {π : O} {f : O[X]}
  {S : Type*} [CommRing S] [Algebra O S] [UniformSpace S] [IsUniformAddGroup S]
  [CompleteSpace S] [T2Space S] [IsTopologicalRing S] [IsLinearTopology S S]
  (hπ : Irreducible π) (hf : IsLubinTatePolynomial π (Nat.card (ResidueField O)) f)

/-! ### Torsion points and roots of the iterates -/

section Torsion

omit [IsUniformAddGroup S] [CompleteSpace S] [T2Space S] in
include hπ hf in
/-- The roots of the iterates of a Lubin–Tate polynomial are topologically nilpotent, in every
algebra in which the uniformizer is. -/
theorem isTopologicallyNilpotent_of_aeval_iterate_eq_zero
    (hS : IsTopologicallyNilpotent (algebraMap O S π)) {m : ℕ} {s : S}
    (hs : aeval s (f.comp^[m] X) = 0) : IsTopologicallyNilpotent s := by
  have hq : Nat.card (ResidueField O) ^ m ≠ 0 :=
    pow_ne_zero m hf.isLubinTateSeries.exponent_ne_zero
  have hd := (hf.isDistinguishedAt_iterate m).toIsWeaklyEisensteinAt
  rw [hπ.maximalIdeal_eq] at hd
  -- `s ^ (q ^ m)` is a multiple of `π`, since the iterate reduces to `X ^ (q ^ m)`.
  obtain ⟨y, -, hy⟩ := hd.exists_mem_adjoin_mul_eq_pow_natDegree_le hs
    (hf.isMonicOfDegree_iterate m).monic (Nat.card (ResidueField O) ^ m)
    (natDegree_map_le.trans (hf.isMonicOfDegree_iterate m).natDegree_eq.le)
  exact (isTopologicallyNilpotent_pow_iff hq).1 (hy ▸ hS.mul_right y)

/-- On the points of the Lubin–Tate module of `f`, the scalar `π ^ m` is evaluation of the `m`-th
iterate of `f`. -/
theorem val_pow_smul_topNilpotentPoint (m : ℕ)
    (x : (hf.isLubinTateSeries.formalGroup hπ).TopNilpotentPoint S) :
    letI := (hf.isLubinTateSeries.formalModule hπ).topNilpotentPointModule S
    (π ^ m • x).val = aeval x.val (f.comp^[m] X) := by
  let _ : UniformSpace O := ⊥
  rw [FormalModule.smul_topNilpotentPoint, FormalGroupHom.val_toTopNilpotentPointHom,
    hf.formalModule_act_uniformizer_pow hπ, PowerSeries.eval₂_coe, aeval_def]

/-- The points of the Lubin–Tate module of `f` killed by `π ^ m` are the roots of the `m`-th iterate
of `f`. -/
theorem pow_smul_topNilpotentPoint_eq_zero_iff {m : ℕ}
    {x : (hf.isLubinTateSeries.formalGroup hπ).TopNilpotentPoint S} :
    letI := (hf.isLubinTateSeries.formalModule hπ).topNilpotentPointModule S
    π ^ m • x = 0 ↔ aeval x.val (f.comp^[m] X) = 0 := by
  rw [TopNilpotentPoint.ext_iff, hf.val_pow_smul_topNilpotentPoint hπ, TopNilpotentPoint.val_zero]

/-- On a point of the Lubin–Tate module of `f` killed by `π ^ m`, the action of `a ∈ O` by a
convergent series is the evaluation of `[a]_f` at a root of the `m`-th iterate. -/
theorem val_smul_eq_aevalRoot [IsAdicComplete (maximalIdeal O) O] {m : ℕ}
    {x : (hf.isLubinTateSeries.formalGroup hπ).TopNilpotentPoint S}
    (hx : aeval x.val (f.comp^[m] X) = 0) (a : O) :
    letI := (hf.isLubinTateSeries.formalModule hπ).topNilpotentPointModule S
    (a • x).val = (hf.isDistinguishedAt_iterate m).aevalRoot hx
      ((hf.isLubinTateSeries.formalModule hπ).act a).toPowerSeries := by
  let _ : UniformSpace O := ⊥
  have : ContinuousSMul O S := continuousSMul_of_algebraMap O S continuous_of_discreteTopology
  rw [FormalModule.smul_topNilpotentPoint, FormalGroupHom.val_toTopNilpotentPointHom,
    ← PowerSeries.coe_aeval x.hasEval, ← (hf.isDistinguishedAt_iterate m).eq_aevalRoot hx
      (φ := PowerSeries.aeval x.hasEval)
      (by rw [← Polynomial.coe_X, PowerSeries.aeval_coe, aeval_X])]

/-- If `x` is not killed by `π ^ (m - 1)`, then `a • x` determines `a` modulo `π ^ m`. -/
theorem sub_mem_of_smul_topNilpotentPoint_eq {m : ℕ}
    {x : (hf.isLubinTateSeries.formalGroup hπ).TopNilpotentPoint S}
    (hx : letI := (hf.isLubinTateSeries.formalModule hπ).topNilpotentPointModule S
      π ^ (m - 1) • x ≠ 0) {a b : O}
    (h : letI := (hf.isLubinTateSeries.formalModule hπ).topNilpotentPointModule S
      a • x = b • x) :
    a - b ∈ Ideal.span {π ^ m} := by
  let _ := (hf.isLubinTateSeries.formalModule hπ).topNilpotentPointModule S
  by_contra hmem
  obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (fun h ↦ hmem (h ▸ zero_mem _) : a - b ≠ 0) hπ
  have hk : k ≤ m - 1 := by
    by_contra hk
    exact hmem (Ideal.mem_span_singleton.2 (hu ▸ (pow_dvd_pow π (by omega)).mul_left _))
  have h₀ : π ^ k • x = 0 := by
    rw [← u.isUnit.smul_eq_zero, smul_smul, ← hu, sub_smul, h, sub_self]
  exact hx (by rw [← Nat.sub_add_cancel hk, pow_add, mul_smul, h₀, smul_zero])

/-- If `x` is killed by `π ^ m` but not by `π ^ (m - 1)`, then every point killed by `π ^ m` is a
multiple of `x`. -/
theorem exists_smul_topNilpotentPoint_eq [IsDomain S] {m : ℕ}
    {x y : (hf.isLubinTateSeries.formalGroup hπ).TopNilpotentPoint S}
    (hx : letI := (hf.isLubinTateSeries.formalModule hπ).topNilpotentPointModule S
      π ^ m • x = 0)
    (hx' : letI := (hf.isLubinTateSeries.formalModule hπ).topNilpotentPointModule S
      π ^ (m - 1) • x ≠ 0)
    (hy : letI := (hf.isLubinTateSeries.formalModule hπ).topNilpotentPointModule S
      π ^ m • y = 0) :
    letI := (hf.isLubinTateSeries.formalModule hπ).topNilpotentPointModule S
    ∃ a : O, a • x = y := by
  classical
  let _ := (hf.isLubinTateSeries.formalModule hπ).topNilpotentPointModule S
  -- The points killed by `π ^ m` are roots of a polynomial of degree `q ^ m`.
  let R := ((f.comp^[m] X).map (algebraMap O S)).roots.toFinset
  let T := {z : (hf.isLubinTateSeries.formalGroup hπ).TopNilpotentPoint S // π ^ m • z = 0}
  let ι (z : T) : R := ⟨z.val.val, by
    rw [Multiset.mem_toFinset, mem_roots ((hf.isMonicOfDegree_iterate m).monic.map _).ne_zero,
      IsRoot.def, eval_map_algebraMap]
    exact (hf.pow_smul_topNilpotentPoint_eq_zero_iff hπ).1 z.property⟩
  have hι : Function.Injective ι := fun z z' h ↦
    Subtype.ext (TopNilpotentPoint.ext (congrArg Subtype.val h))
  have : Finite T := .of_injective ι hι
  have hR : Nat.card T ≤ Nat.card (ResidueField O) ^ m :=
    calc Nat.card T ≤ Nat.card R := Nat.card_le_card_of_injective ι hι
      _ = R.card := Nat.card_eq_finsetCard R
      _ ≤ _ := Multiset.toFinset_card_le _
      _ ≤ _ := card_roots' _
      _ ≤ (f.comp^[m] X).natDegree := natDegree_map_le
      _ = _ := (hf.isMonicOfDegree_iterate m).natDegree_eq
  -- The `q ^ m` classes of scalars modulo `π ^ m` give different multiples of `x`.
  let g (c : O ⧸ Ideal.span {π ^ m}) : T :=
    ⟨Function.surjInv Ideal.Quotient.mk_surjective c • x, by rw [smul_comm, hx, smul_zero]⟩
  have hg : Function.Injective g := fun c c' h ↦ by
    rw [← Function.surjInv_eq Ideal.Quotient.mk_surjective c,
      ← Function.surjInv_eq Ideal.Quotient.mk_surjective c']
    exact Ideal.Quotient.eq.2
      (hf.sub_mem_of_smul_topNilpotentPoint_eq hπ hx' (congrArg Subtype.val h))
  have hbij := hg.bijective_of_nat_card_le <| by
    rwa [← Submodule.cardQuot_apply, TauCeti.IsDiscreteValuationRing.cardQuot_span_pow hπ]
  obtain ⟨c, hc⟩ := hbij.surjective ⟨y, hy⟩
  exact ⟨_, congrArg Subtype.val hc⟩

/-- If the iterate of index `m + 1` splits over `S`, then there is a point killed by `π ^ (m + 1)`
but not by `π ^ m`. -/
theorem exists_pow_succ_smul_topNilpotentPoint_eq_zero [FaithfulSMul O S]
    (hS : IsTopologicallyNilpotent (algebraMap O S π)) {m : ℕ}
    (hsplit : ((f.comp^[m + 1] X).map (algebraMap O S)).Splits) :
    letI := (hf.isLubinTateSeries.formalModule hπ).topNilpotentPointModule S
    ∃ x : (hf.isLubinTateSeries.formalGroup hπ).TopNilpotentPoint S,
      π ^ (m + 1) • x = 0 ∧ π ^ m • x ≠ 0 := by
  -- Find a primitive root in a quotient domain `S ⧸ P` containing `O`, and lift it to a root
  -- in `S`.
  obtain ⟨P, hP, hPO⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes_of_injective
    (FaithfulSMul.algebraMap_injective O S) ⊥ (by simp [IsDomain.minimalPrimes_eq_singleton_bot])
  have : FaithfulSMul O (S ⧸ P) := (faithfulSMul_iff_algebraMap_injective _ _).2 <|
    (injective_iff_map_eq_zero _).2 fun a ha ↦ by
      rw [IsScalarTower.algebraMap_apply O S, Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, hPO] at ha
      exact ha
  have hquot : ((f.comp^[m + 1] X).map (algebraMap O (S ⧸ P))) =
      ((f.comp^[m + 1] X).map (algebraMap O S)).map (Ideal.Quotient.mk P) := by
    rw [Polynomial.map_map, ← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
  obtain ⟨t, ht, ht'⟩ := exists_aeval_iterate_succ_eq_zero_and_ne_zero (B := S ⧸ P) hπ hf
    (hquot ▸ hsplit.map _)
  obtain ⟨r, hr⟩ := splits_iff_exists_multiset.1 hsplit
  rw [((hf.isMonicOfDegree_iterate _).monic.map _).leadingCoeff, C_1, one_mul] at hr
  obtain ⟨s, hs, rfl⟩ : ∃ s ∈ r, Ideal.Quotient.mk P s = t := by
    rw [← eval_map_algebraMap, hquot, hr, Polynomial.map_multiset_prod, eval_multiset_prod,
      Multiset.prod_eq_zero_iff] at ht
    simp only [Multiset.map_map, Multiset.mem_map, Function.comp_apply, Polynomial.map_sub, map_X,
      map_C, eval_sub, eval_X, eval_C, sub_eq_zero] at ht
    exact ht.imp fun _ h ↦ ⟨h.1, h.2.symm⟩
  have hs₀ : aeval s (f.comp^[m + 1] X) = 0 := by
    rw [← eval_map_algebraMap, hr, eval_multiset_prod, Multiset.map_map]
    exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨s, hs, by simp⟩)
  refine ⟨⟨s, hf.isTopologicallyNilpotent_of_aeval_iterate_eq_zero hπ hS hs₀⟩, ?_⟩
  rw [ne_eq, hf.pow_smul_topNilpotentPoint_eq_zero_iff hπ,
    hf.pow_smul_topNilpotentPoint_eq_zero_iff hπ]
  refine ⟨hs₀, fun h ↦ ht' ?_⟩
  rw [← Ideal.Quotient.mkₐ_eq_mk O, aeval_algHom_apply, h, map_zero]

/-- If the iterate of index `m + 1` splits over a domain `S`, then every point killed by `π ^ m` is
divisible by `π`. -/
theorem exists_uniformizer_smul_topNilpotentPoint_eq [IsDomain S] {m : ℕ}
    (hsplit : ((f.comp^[m + 1] X).map (algebraMap O S)).Splits)
    {y : (hf.isLubinTateSeries.formalGroup hπ).TopNilpotentPoint S}
    (hy : letI := (hf.isLubinTateSeries.formalModule hπ).topNilpotentPointModule S
      π ^ m • y = 0) :
    letI := (hf.isLubinTateSeries.formalModule hπ).topNilpotentPointModule S
    ∃ x : (hf.isLubinTateSeries.formalGroup hπ).TopNilpotentPoint S, π • x = y := by
  let _ := (hf.isLubinTateSeries.formalModule hπ).topNilpotentPointModule S
  obtain rfl | hy₀ := eq_or_ne y 0
  · exact ⟨0, smul_zero π⟩
  -- The coordinate of `y ≠ 0` is a primitive root of an iterate, so `S` contains `O`.
  obtain ⟨k, hk, hk'⟩ : ∃ k, π ^ k • y = 0 ∧ π ^ (k - 1) • y ≠ 0 := by
    classical
    have hex : ∃ k, π ^ k • y = 0 := ⟨m, hy⟩
    refine ⟨Nat.find hex, Nat.find_spec hex, Nat.find_min hex (Nat.sub_one_lt fun h ↦ hy₀ ?_)⟩
    simpa only [h, pow_zero, one_smul] using Nat.find_spec hex
  rw [ne_eq, hf.pow_smul_topNilpotentPoint_eq_zero_iff hπ] at hk'
  rw [hf.pow_smul_topNilpotentPoint_eq_zero_iff hπ] at hk
  have := hf.faithfulSMul_of_aeval_iterate_ne_zero hk hk'
  -- It is also a root of an Eisenstein polynomial, so it divides `π`, which is therefore
  -- topologically nilpotent.
  have hS : IsTopologicallyNilpotent (algebraMap O S π) := by
    obtain ⟨g, -, -, hg₀, hg⟩ := exists_isEisensteinAt_aeval_eq_zero hπ hf hk hk'
    rw [← X_mul_divX_add g, hg₀, map_add, map_mul, aeval_X, aeval_C] at hg
    rw [eq_neg_of_add_eq_zero_right hg, ← mul_neg]
    exact ((PowerSeries.hasEval_def _).1 y.hasEval).mul_right _
  obtain ⟨t, ht, ht'⟩ := hf.exists_pow_succ_smul_topNilpotentPoint_eq_zero hπ hS hsplit
  obtain ⟨a, ha⟩ := hf.exists_smul_topNilpotentPoint_eq hπ ht ht' (y := y)
    (by rw [pow_succ', mul_smul, hy, smul_zero])
  -- The scalar `a` is not a unit, since otherwise `t` would be killed by `π ^ m`.
  have ha' : a ∈ maximalIdeal O := fun hu ↦ ht' <| by
    rw [← hu.smul_eq_zero, smul_comm, ha, hy]
  rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton'] at ha'
  obtain ⟨b, rfl⟩ := ha'
  exact ⟨b • t, by rw [smul_smul, mul_comm, ha]⟩

end Torsion

/-! ### The rational Tate module is one-dimensional -/

section RankOne

variable [IsAdicComplete (maximalIdeal O) O] [IsDomain S]

/-- Let `t` and `y` be points of the Tate module, that is, points of the universal cover with
zeroth coordinate `0`. If the first coordinate of `t` is not `0`, then `y` is an `O`-multiple of
`t`. -/
theorem exists_smul_universalCover_eq
    {t y : (hf.isLubinTateSeries.formalModule hπ).universalCover π S}
    (ht : (t : ℕ → (hf.isLubinTateSeries.formalGroup hπ).TopNilpotentPoint S) 0 = 0)
    (ht' : (t : ℕ → (hf.isLubinTateSeries.formalGroup hπ).TopNilpotentPoint S) 1 ≠ 0)
    (hy : (y : ℕ → (hf.isLubinTateSeries.formalGroup hπ).TopNilpotentPoint S) 0 = 0) :
    letI := (hf.isLubinTateSeries.formalModule hπ).topNilpotentPointModule S
    ∃ a : O, a • t = y := by
  let _ := (hf.isLubinTateSeries.formalModule hπ).topNilpotentPointModule S
  have hzero {z : (hf.isLubinTateSeries.formalModule hπ).universalCover π S}
      (hz : (z : ℕ → (hf.isLubinTateSeries.formalGroup hπ).TopNilpotentPoint S) 0 = 0) (n : ℕ) :
      π ^ n • (z : ℕ → (hf.isLubinTateSeries.formalGroup hπ).TopNilpotentPoint S) n = 0 := by
    simpa only [Nat.zero_add, hz] using FormalModule.pow_smul_universalCover_coe_add z 0 n
  -- The coordinate `t (n + 1)` has exact level `n + 1`.
  have hprim (n : ℕ) :
      π ^ n • (t : ℕ → (hf.isLubinTateSeries.formalGroup hπ).TopNilpotentPoint S) (n + 1) ≠ 0 := by
    rwa [Nat.add_comm, FormalModule.pow_smul_universalCover_coe_add]
  -- Hence `y (n + 1) = a n • t (n + 1)`, and `a n` is determined modulo `π ^ (n + 1)`.
  choose a ha using fun n ↦
    hf.exists_smul_topNilpotentPoint_eq hπ (hzero ht (n + 1)) (hprim n) (hzero hy (n + 1))
  have hcauchy (n : ℕ) : a (n + 1) - a n ∈ maximalIdeal O ^ n • (⊤ : Submodule O O) := by
    rw [smul_eq_mul, Ideal.mul_top, ← hπ.span_pow_eq_maximalIdeal_pow]
    refine Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow π n.le_succ) <|
      hf.sub_mem_of_smul_topNilpotentPoint_eq hπ (hprim n) ?_
    rw [ha, ← FormalModule.smul_universalCover_coe_succ t (n + 1), smul_comm, ha,
      FormalModule.smul_universalCover_coe_succ]
  obtain ⟨b, hb⟩ := IsPrecomplete.exists_forall_sub_mem_of_succ_sub_mem hcauchy
  refine ⟨b, FormalModule.universalCover_ext 1 fun n hn ↦ congrArg TopNilpotentPoint.val ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  -- Compare at the index `n + 2`, where `b` agrees with `a (n + 1)` modulo `π ^ (n + 1)`.
  have h : (a (n + 1) - b) •
      (t : ℕ → (hf.isLubinTateSeries.formalGroup hπ).TopNilpotentPoint S) (n + 1) = 0 := by
    have hmem := hb (n + 1)
    rw [smul_eq_mul, Ideal.mul_top, ← hπ.span_pow_eq_maximalIdeal_pow,
      Ideal.mem_span_singleton'] at hmem
    obtain ⟨c, hc⟩ := hmem
    rw [← hc, mul_smul, hzero ht, smul_zero]
  rw [Submodule.coe_smul, Pi.smul_apply, ← sub_eq_zero.1 ((sub_smul _ _ _).symm.trans h),
    ← FormalModule.smul_universalCover_coe_succ t (n + 1), smul_comm, ha,
    FormalModule.smul_universalCover_coe_succ]

variable (K : Type*) [Field K] [Algebra O K] [IsLocalization.Away π K] [FaithfulSMul O S]

/-- **The rational Tate module of a Lubin–Tate formal module is one-dimensional** over
`K = O[1/π]`, over a domain `S` in which all iterates of `f` split. -/
theorem finrank_rationalTateModule (hS : IsTopologicallyNilpotent (algebraMap O S π))
    (hsplit : ∀ m, ((f.comp^[m] X).map (algebraMap O S)).Splits) :
    letI := (hf.isLubinTateSeries.formalModule hπ).topNilpotentPointModule S
    letI := (hf.isLubinTateSeries.formalModule hπ).universalCoverModule π S K
    Module.finrank K ((hf.isLubinTateSeries.formalModule hπ).rationalTateModule π S K) = 1 := by
  let _ := (hf.isLubinTateSeries.formalModule hπ).topNilpotentPointModule S
  let _ := (hf.isLubinTateSeries.formalModule hπ).universalCoverModule π S K
  have := (hf.isLubinTateSeries.formalModule hπ).isScalarTower_universalCoverModule π S K
  -- Lift a nonzero point killed by `π` to a point `z` of the rational Tate module.
  obtain ⟨y, hy, hy'⟩ := hf.exists_pow_succ_smul_topNilpotentPoint_eq_zero hπ hS (hsplit 1)
  rw [pow_zero, one_smul] at hy'
  obtain ⟨z, hz, hzy⟩ := FormalModule.exists_mem_rationalTateModule_coe_zero_eq (E := K)
    (fun k _ h ↦ hf.exists_uniformizer_smul_topNilpotentPoint_eq hπ (hsplit (k + 1)) h) hy
  -- Then `t = π • z` has `t 0 = 0` and `t 1 = y ≠ 0`, and it spans the rational Tate module.
  have ht₀ : ((π • z : (hf.isLubinTateSeries.formalModule hπ).universalCover π S) :
      ℕ → (hf.isLubinTateSeries.formalGroup hπ).TopNilpotentPoint S) 0 = 0 := by
    rw [Submodule.coe_smul, Pi.smul_apply, hzy, ← hy, Nat.zero_add, pow_one]
  have ht₁ : ((π • z : (hf.isLubinTateSeries.formalModule hπ).universalCover π S) :
      ℕ → (hf.isLubinTateSeries.formalGroup hπ).TopNilpotentPoint S) 1 ≠ 0 := by
    rwa [Submodule.coe_smul, Pi.smul_apply, FormalModule.smul_universalCover_coe_succ, hzy]
  have htmem : π • z ∈ (hf.isLubinTateSeries.formalModule hπ).rationalTateModule π S K := by
    rw [← algebraMap_smul K]
    exact Submodule.smul_mem _ _ hz
  refine finrank_eq_one (⟨π • z, htmem⟩ :
    (hf.isLubinTateSeries.formalModule hπ).rationalTateModule π S K) ?_ ?_
  · intro h
    have h' : π • z = 0 := congrArg Subtype.val h
    exact ht₁ (by rw [h', Submodule.coe_zero, Pi.zero_apply])
  · rintro ⟨w, hw⟩
    obtain ⟨k, hk⟩ := FormalModule.mem_rationalTateModule_iff_exists_pow_smul.1 hw
    obtain ⟨a, ha⟩ := hf.exists_smul_universalCover_eq hπ ht₀ ht₁ hk
    have hπK : algebraMap O K (π ^ k) ≠ 0 := by
      rw [map_pow]
      exact ((IsLocalization.Away.algebraMap_isUnit π).pow k).ne_zero
    refine ⟨(algebraMap O K (π ^ k))⁻¹ * algebraMap O K a, Subtype.ext ?_⟩
    rw [Submodule.coe_smul, mul_smul, algebraMap_smul, ha, ← algebraMap_smul K (π ^ k) w,
      inv_smul_smul₀ hπK]

end RankOne

/-! ### Automorphisms act through the Lubin–Tate character -/

section Character

variable [IsAdicComplete (maximalIdeal O) O] [IsDomain S] [FaithfulSMul O S]
  (hsplit : ∀ m, ((f.comp^[m] X).map (algebraMap O S)).Splits)

/-- **Automorphisms act on the torsion points through the Lubin–Tate character.** -/
theorem map_topNilpotentPoint_eq_character_smul (σ : S ≃A[O] S) {m : ℕ}
    {x : (hf.isLubinTateSeries.formalGroup hπ).TopNilpotentPoint S}
    (hx : letI := (hf.isLubinTateSeries.formalModule hπ).topNilpotentPointModule S
      π ^ m • x = 0) :
    letI := (hf.isLubinTateSeries.formalModule hπ).topNilpotentPointModule S
    TopNilpotentPoint.map _ (σ : S →A[O] S) x =
      (character O hπ hf hsplit (σ : S ≃ₐ[O] S) : O) • x := by
  rw [hf.pow_smul_topNilpotentPoint_eq_zero_iff hπ] at hx
  refine TopNilpotentPoint.ext ?_
  rw [TopNilpotentPoint.val_map, hf.val_smul_eq_aevalRoot hπ hx]
  exact apply_eq_aevalRoot_character hπ hf hsplit (σ : S ≃ₐ[O] S) hx

/-- **Automorphisms act on the rational Tate module through the Lubin–Tate character.** -/
theorem mapUniversalCover_eq_character_smul (K : Type*) [CommRing K] [Algebra O K]
    [IsLocalization.Away π K] (σ : S ≃A[O] S)
    {x : (hf.isLubinTateSeries.formalModule hπ).universalCover π S}
    (hx : letI := (hf.isLubinTateSeries.formalModule hπ).topNilpotentPointModule S
      letI := (hf.isLubinTateSeries.formalModule hπ).universalCoverModule π S K
      x ∈ (hf.isLubinTateSeries.formalModule hπ).rationalTateModule π S K) :
    letI := (hf.isLubinTateSeries.formalModule hπ).topNilpotentPointModule S
    (hf.isLubinTateSeries.formalModule hπ).mapUniversalCover π (σ : S →A[O] S) x =
      (character O hπ hf hsplit (σ : S ≃ₐ[O] S) : O) • x := by
  let _ := (hf.isLubinTateSeries.formalModule hπ).topNilpotentPointModule S
  refine FormalModule.universalCover_ext 0 fun n _ ↦ congrArg TopNilpotentPoint.val ?_
  obtain ⟨m, hm⟩ := (FormalModule.mem_rationalTateModule_iff_coe n).1 hx
  rw [FormalModule.coe_mapUniversalCover,
    hf.map_topNilpotentPoint_eq_character_smul hπ hsplit σ hm, Submodule.coe_smul, Pi.smul_apply]

end Character

end TauCeti.IsLubinTatePolynomial
