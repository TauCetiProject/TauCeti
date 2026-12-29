/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.LubinTate.Character.Basic
public import TauCeti.RingTheory.FormalGroup.Module.UniversalCover.RationalTateModule
public import TauCeti.Topology.Algebra.TopologicallyNilpotent.Basic
import TauCeti.Algebra.Module.Torsion.Basic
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

/-- The roots of the iterates of a Lubin–Tate polynomial are topologically nilpotent, in every
algebra in which the uniformizer is. -/
theorem isTopologicallyNilpotent_of_aeval_iterate_eq_zero {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {π : O} {q : ℕ} {f : O[X]} {S : Type*} [CommRing S] [Algebra O S]
    [TopologicalSpace S] [IsTopologicalRing S] [IsLinearTopology S S] (hπ : Irreducible π)
    (hf : IsLubinTatePolynomial π q f) (hS : IsTopologicallyNilpotent (algebraMap O S π)) {m : ℕ}
    {s : S} (hs : aeval s (f.comp^[m] X) = 0) : IsTopologicallyNilpotent s := by
  have hq : q ^ m ≠ 0 := pow_ne_zero m hf.isLubinTateSeries.exponent_ne_zero
  have hd := (hf.isDistinguishedAt_iterate m).toIsWeaklyEisensteinAt
  rw [hπ.maximalIdeal_eq] at hd
  -- `s ^ (q ^ m)` is a multiple of `π`, since the iterate reduces to `X ^ (q ^ m)`.
  obtain ⟨y, -, hy⟩ := hd.exists_mem_adjoin_mul_eq_pow_natDegree_le hs
    (hf.isMonicOfDegree_iterate m).monic (q ^ m)
    (natDegree_map_le.trans (hf.isMonicOfDegree_iterate m).natDegree_eq.le)
  exact (isTopologicallyNilpotent_pow_iff hq).1 (hy ▸ hS.mul_right y)

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {π : O} {f : O[X]}
  {S : Type*} [CommRing S] [Algebra O S] [UniformSpace S] [IsUniformAddGroup S]
  [CompleteSpace S] [T2Space S] [IsTopologicalRing S] [IsLinearTopology S S]
  (hπ : Irreducible π) (hf : IsLubinTatePolynomial π (Nat.card (ResidueField O)) f)

/-! ### Torsion points and roots of the iterates -/

section Torsion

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
  let _ := (hf.isLubinTateSeries.formalModule hπ).topNilpotentPointModule S
  -- The points killed by `π ^ m` are roots of a polynomial of degree `q ^ m`.
  let R := (f.comp^[m] X).rootSet S
  let T := {z : (hf.isLubinTateSeries.formalGroup hπ).TopNilpotentPoint S // π ^ m • z = 0}
  let ι (z : T) : R := ⟨z.val.val, (hf.isMonicOfDegree_iterate m).monic.mem_rootSet.2 <|
    (hf.pow_smul_topNilpotentPoint_eq_zero_iff hπ).1 z.property⟩
  have hι : Function.Injective ι := fun z z' h ↦
    Subtype.ext (TopNilpotentPoint.ext (congrArg Subtype.val h))
  have : Finite T := .of_injective ι hι
  have hR : Nat.card T ≤ Nat.card (ResidueField O) ^ m :=
    calc Nat.card T ≤ Nat.card R := Nat.card_le_card_of_injective ι hι
      _ = R.ncard := Nat.card_coe_set_eq R
      _ ≤ (f.comp^[m] X).natDegree := ncard_rootSet_le _ S
      _ = _ := (hf.isMonicOfDegree_iterate m).natDegree_eq
  -- The `q ^ m` classes of scalars modulo `π ^ m` give different multiples of `x`.
  let g (c : O ⧸ Ideal.span {π ^ m}) : T :=
    ⟨Function.surjInv Ideal.Quotient.mk_surjective c • x, by rw [smul_comm, hx, smul_zero]⟩
  have hg : Function.Injective g := fun c c' h ↦ by
    rw [← Function.surjInv_eq Ideal.Quotient.mk_surjective c,
      ← Function.surjInv_eq Ideal.Quotient.mk_surjective c']
    refine Ideal.Quotient.eq.2 <| (Ideal.torsionOf_eq_span_pow_of_prime hπ.prime hx hx').le ?_
    rw [Ideal.mem_torsionOf_iff, sub_smul, sub_eq_zero]
    exact congrArg Subtype.val h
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
  obtain ⟨s, hs, hs'⟩ := exists_aeval_iterate_succ_eq_zero_and_ne_zero hπ hf hsplit
  refine ⟨⟨s, hf.isTopologicallyNilpotent_of_aeval_iterate_eq_zero hπ hS hs⟩, ?_⟩
  rw [ne_eq, hf.pow_smul_topNilpotentPoint_eq_zero_iff hπ,
    hf.pow_smul_topNilpotentPoint_eq_zero_iff hπ]
  exact ⟨hs, hs'⟩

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
      (Ideal.torsionOf_eq_span_pow_of_prime hπ.prime (hzero ht (n + 1)) (hprim n)).le ?_
    rw [Ideal.mem_torsionOf_iff, sub_smul, sub_eq_zero, ha,
      ← FormalModule.smul_universalCover_coe_succ t (n + 1), smul_comm, ha,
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
  -- Lift a nonzero point killed by `π` to a point `z` of the rational Tate module.
  obtain ⟨y, hy, hy'⟩ := hf.exists_pow_succ_smul_topNilpotentPoint_eq_zero hπ hS (hsplit 1)
  rw [pow_zero, one_smul] at hy'
  obtain ⟨z, -, hzy⟩ := FormalModule.exists_mem_rationalTateModule_coe_zero_eq (E := K)
    (fun k _ h ↦ hf.exists_uniformizer_smul_topNilpotentPoint_eq hπ (hsplit (k + 1)) h) hy
  -- Then `t = π • z` has `t 0 = 0` and `t 1 = y ≠ 0`, and it spans the Tate module.
  have ht₀ : ((π • z : (hf.isLubinTateSeries.formalModule hπ).universalCover π S) :
      ℕ → (hf.isLubinTateSeries.formalGroup hπ).TopNilpotentPoint S) 0 = 0 := by
    rw [Submodule.coe_smul, Pi.smul_apply, hzy, ← hy, Nat.zero_add, pow_one]
  have ht₁ : ((π • z : (hf.isLubinTateSeries.formalModule hπ).universalCover π S) :
      ℕ → (hf.isLubinTateSeries.formalGroup hπ).TopNilpotentPoint S) 1 ≠ 0 := by
    rwa [Submodule.coe_smul, Pi.smul_apply, FormalModule.smul_universalCover_coe_succ, hzy]
  have hker : LinearMap.ker
      ((hf.isLubinTateSeries.formalModule hπ).universalCoverProj π S 0).toLinearMap =
        Submodule.span O {π • z} := by
    refine le_antisymm (Submodule.le_span_singleton_iff.2 fun w hw ↦ ?_)
      ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
    · exact hf.exists_smul_universalCover_eq hπ ht₀ ht₁ (by simpa using hw)
    · simpa using ht₀
  rw [FormalModule.rationalTateModule_eq_span hker]
  refine finrank_span_singleton fun h ↦ ht₁ ?_
  rw [h, Submodule.coe_zero, Pi.zero_apply]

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
