/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.LubinTate.DivisionField
public import TauCeti.RingTheory.FormalGroup.Module.Point
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.Algebra.Module.Torsion.Basic

/-!
# Torsion points of a Lubin–Tate formal module

Let `O` be a discrete valuation ring with uniformizer `π` and residue field of cardinality `q`, let
`f` be a Lubin–Tate polynomial for `π`, and let `S` be a complete Hausdorff linearly topologised
algebra over `O`. The points of the Lubin–Tate formal module of `f` over `S` killed by `π ^ m` are
the topologically nilpotent roots in `S` of the `m`-th iterate of `f`; these are all its roots if
`π` is topologically nilpotent in `S`. Over a domain in which the iterates split they form a cyclic
`O`-module, and multiplication by `π` maps the points killed by `π ^ (m + 1)` onto those killed by
`π ^ m`.

The theory of the division fields evaluates `[a]_f` at a root of an iterate algebraically, by
Weierstrass division (`Polynomial.IsDistinguishedAt.aevalRoot`), while the points of the formal
module over `S` evaluate it as a convergent series. `val_smul_eq_aevalRoot` identifies the two.

## Main results

All names are in the namespace `TauCeti.IsLubinTatePolynomial`.

* `isTopologicallyNilpotent_of_aeval_iterate_eq_zero`: roots of the iterates are topologically
  nilpotent if `π` is.
* `pow_smul_topNilpotentPoint_eq_zero_iff`: torsion points are roots of the iterates.
* `val_smul_eq_aevalRoot`: the two evaluations of `[a]_f` at a torsion point agree.
* `exists_smul_topNilpotentPoint_eq`: over a domain, a point of exact level `m` generates the points
  killed by `π ^ m`.
* `exists_pow_succ_smul_topNilpotentPoint_eq_zero_and_ne_zero`:
  points of exact level `m + 1` exist if `S` contains `O`, `π` is topologically nilpotent in `S` and
  the iterate of index `m + 1` splits.
* `exists_uniformizer_smul_topNilpotentPoint_eq`: over a domain in which the iterate of index
  `m + 1` splits, the points killed by `π ^ m` are divisible by `π`.

## References

* J. Lubin and J. Tate, *Formal complex multiplication in local fields*, Ann. of Math. 81
  (1965), 380–387, Theorem 2.
-/

public section

open Filter Polynomial IsLocalRing

namespace TauCeti.IsLubinTatePolynomial

open FormalGroup

/-- The roots of the iterates of a Lubin–Tate polynomial are topologically nilpotent, in every
linearly topologised algebra in which the uniformizer is. -/
theorem isTopologicallyNilpotent_of_aeval_iterate_eq_zero {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {π : O} {q : ℕ} {f : O[X]} {S : Type*} [CommRing S] [Algebra O S]
    [TopologicalSpace S] [IsLinearTopology S S] (hπ : Irreducible π)
    (hf : IsLubinTatePolynomial π q f) (hS : IsTopologicallyNilpotent (algebraMap O S π)) {m : ℕ}
    {s : S} (hs : aeval s (f.comp^[m] X) = 0) : IsTopologicallyNilpotent s := by
  have hd := (hf.isDistinguishedAt_iterate m).toIsWeaklyEisensteinAt
  rw [hπ.maximalIdeal_eq] at hd
  -- `s ^ (q ^ m)` is a multiple of `π`, since the iterate reduces to `X ^ (q ^ m)`.
  obtain ⟨y, -, hy⟩ := hd.exists_mem_adjoin_mul_eq_pow_natDegree_le hs
    (hf.isMonicOfDegree_iterate m).monic (q ^ m)
    (natDegree_map_le.trans (hf.isMonicOfDegree_iterate m).natDegree_eq.le)
  refine IsLinearTopology.hasBasis_ideal.tendsto_right_iff.2 fun J hJ ↦ ?_
  obtain ⟨n, hn⟩ := (hS.mul_right y).exists_pow_mem_of_mem_nhds hJ
  rw [hy, ← pow_mul] at hn
  exact eventually_atTop.2 ⟨_, fun k hk ↦ J.pow_mem_of_pow_mem hn hk⟩

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {π : O} {f : O[X]}
  {S : Type*} [CommRing S] [Algebra O S] [UniformSpace S] [IsUniformAddGroup S]
  [CompleteSpace S] [T2Space S] [IsTopologicalRing S] [IsLinearTopology S S]
  (hπ : Irreducible π) (hf : IsLubinTatePolynomial π (Nat.card (ResidueField O)) f)

/-- On the points of the Lubin–Tate module of `f`, the scalar `π ^ m` is evaluation of the `m`-th
iterate of `f`. -/
theorem val_pow_smul_topNilpotentPoint (m : ℕ)
    (x : (hf.isLubinTateSeries.formalGroup hπ).TopNilpotentPoint S) :
    letI := (hf.isLubinTateSeries.formalModule hπ).topNilpotentPointModule S
    (π ^ m • x).val = aeval x.val (f.comp^[m] X) := by
  let _ : UniformSpace O := ⊥
  rw [FormalModule.smul_topNilpotentPoint, FormalGroupHom.val_toTopNilpotentPointHom,
    hf.formalModule_act_uniformizer_pow hπ, PowerSeries.eval₂_coe, aeval_def]

/-- A point of the Lubin–Tate module of `f` is killed by `π ^ m` exactly when its coordinate is a
root of the `m`-th iterate of `f`. -/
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

/-- Over a domain, if `x` is killed by `π ^ m` but not by `π ^ (m - 1)`, then every point killed by
`π ^ m` is a multiple of `x`. -/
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
  let T := Submodule.torsionBy O ((hf.isLubinTateSeries.formalGroup hπ).TopNilpotentPoint S) (π ^ m)
  let ι (z : T) : R := ⟨z.val.val, (hf.isMonicOfDegree_iterate m).monic.mem_rootSet.2 <|
    (hf.pow_smul_topNilpotentPoint_eq_zero_iff hπ).1 <|
      (Submodule.mem_torsionBy_iff _ _).1 z.property⟩
  have hι : Function.Injective ι := fun z z' h ↦
    Subtype.ext (TopNilpotentPoint.ext (congrArg Subtype.val h))
  have : Finite T := .of_injective ι hι
  have hT : Nat.card T ≤ Nat.card (ResidueField O) ^ m :=
    calc Nat.card T ≤ Nat.card R := Nat.card_le_card_of_injective ι hι
      _ = R.ncard := Nat.card_coe_set_eq R
      _ ≤ (f.comp^[m] X).natDegree := ncard_rootSet_le _ S
      _ = _ := (hf.isMonicOfDegree_iterate m).natDegree_eq
  -- The submodule generated by `x` is `O ⧸ (π ^ m)`, which has `q ^ m` elements.
  have hspan : Nat.card (O ∙ x) = Nat.card (ResidueField O) ^ m := by
    rw [← Nat.card_congr (Ideal.quotTorsionOfEquivSpanSingleton O _ x).toEquiv,
      Ideal.torsionOf_eq_span_pow_of_prime hπ.prime hx hx', ← Submodule.cardQuot_apply,
      TauCeti.IsDiscreteValuationRing.cardQuot_span_pow hπ]
  have hle : O ∙ x ≤ T := (Submodule.span_singleton_le_iff_mem _ _).2 <|
    (Submodule.mem_torsionBy_iff _ _).2 hx
  obtain ⟨z, hz⟩ := ((Submodule.inclusion_injective hle).bijective_of_nat_card_le
    (hT.trans hspan.ge)).surjective ⟨y, (Submodule.mem_torsionBy_iff _ _).2 hy⟩
  obtain rfl : (z : _) = y := congrArg Subtype.val hz
  exact Submodule.mem_span_singleton.1 z.property

/-- If `S` contains `O`, `π` is topologically nilpotent in `S` and the iterate of index `m + 1`
splits over `S`, then there is a point killed by `π ^ (m + 1)` but not by `π ^ m`. -/
theorem exists_pow_succ_smul_topNilpotentPoint_eq_zero_and_ne_zero [FaithfulSMul O S]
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
  obtain ⟨n, hk', hk⟩ := exists_pow_smul_ne_zero_and_smul_eq_zero hy₀ ⟨m, hy⟩
  rw [← mul_smul, ← pow_succ', hf.pow_smul_topNilpotentPoint_eq_zero_iff hπ] at hk
  rw [ne_eq, hf.pow_smul_topNilpotentPoint_eq_zero_iff hπ] at hk'
  have := hf.faithfulSMul_of_aeval_iterate_ne_zero hk hk'
  -- It is also a root of an Eisenstein polynomial, so it divides `π`, which is therefore
  -- topologically nilpotent.
  have hS : IsTopologicallyNilpotent (algebraMap O S π) := by
    obtain ⟨g, -, -, hg₀, hg⟩ := exists_isEisensteinAt_aeval_eq_zero hπ hf hk hk'
    rw [← X_mul_divX_add g, hg₀, map_add, map_mul, aeval_X, aeval_C] at hg
    rw [eq_neg_of_add_eq_zero_right hg, ← mul_neg]
    exact ((PowerSeries.hasEval_def _).1 y.hasEval).mul_right _
  obtain ⟨t, ht, ht'⟩ :=
    hf.exists_pow_succ_smul_topNilpotentPoint_eq_zero_and_ne_zero hπ hS hsplit
  obtain ⟨a, ha⟩ := hf.exists_smul_topNilpotentPoint_eq hπ ht ht' (y := y)
    (pow_smul_eq_zero_of_le m.le_succ hy)
  -- The scalar `a` is not a unit, since otherwise `t` would be killed by `π ^ m`.
  have ha' : a ∈ maximalIdeal O := fun hu ↦ ht' <| by
    rw [← hu.smul_eq_zero, smul_comm, ha, hy]
  rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton'] at ha'
  obtain ⟨b, rfl⟩ := ha'
  exact ⟨b • t, by rw [smul_smul, mul_comm, ha]⟩

end TauCeti.IsLubinTatePolynomial
