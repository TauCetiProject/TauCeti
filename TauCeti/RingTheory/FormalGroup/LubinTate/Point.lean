/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.LubinTate.DivisionField
public import TauCeti.RingTheory.FormalGroup.LubinTate.FormalModule
public import TauCeti.RingTheory.FormalGroup.Module.Point
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.RingTheory.FormalGroup.LubinTate.Polynomial

/-!
# Torsion points of a Lubin–Tate formal module

Let `O` be a discrete valuation ring with uniformizer `π` and residue field of cardinality `q`, let
`f` be a Lubin–Tate polynomial for `π`, and let `S` be a complete Hausdorff linearly topologised
algebra over `O`. The points of the Lubin–Tate formal module of `f` over `S` killed by `π ^ m` are
the topologically nilpotent roots in `S` of the `m`-th iterate of `f`; these are all its roots if
`π` is topologically nilpotent in `S`.

The formal module of an arbitrary Lubin–Tate series `g` for `π` is isomorphic to that of `f`, so its
points killed by `π ^ m` correspond to the same roots. Over a domain in which the iterates of `f`
split they form a cyclic `O`-module, and multiplication by `π` maps the points killed by
`π ^ (m + 1)` onto those killed by `π ^ m`.

The theory of the division fields evaluates `[a]_f` at a root of an iterate algebraically, by
Weierstrass division (`Polynomial.IsDistinguishedAt.aevalRoot`), while the points of the formal
module over `S` evaluate it as a convergent series.
`TauCeti.IsLubinTatePolynomial.val_smul_eq_aevalRoot` identifies the two.

## Main results

For a Lubin–Tate polynomial, in the namespace `TauCeti.IsLubinTatePolynomial`:

* `isTopologicallyNilpotent_of_aeval_iterate_eq_zero`: roots of the iterates are topologically
  nilpotent if `π` is.
* `pow_smul_topNilpotentPoint_eq_zero_iff`: torsion points are roots of the iterates.
* `val_smul_eq_aevalRoot`: the two evaluations of `[a]_f` at a torsion point agree.

For a Lubin–Tate series, in the namespace `TauCeti.IsLubinTateSeries`:

* `pow_smul_topNilpotentPoint_eq_zero_iff`: torsion points correspond to roots of the iterates of a
  Lubin–Tate polynomial.
* `exists_smul_topNilpotentPoint_eq`: over a domain, a point of exact level `m` generates the points
  killed by `π ^ m`.
* `exists_pow_succ_smul_topNilpotentPoint_eq_zero_and_ne_zero`: points of exact level `m + 1` exist
  if `S` contains `O`, `π` is topologically nilpotent in `S` and the iterate of index `m + 1` of a
  Lubin–Tate polynomial splits.
* `exists_uniformizer_smul_topNilpotentPoint_eq`: over a domain in which that iterate splits, the
  points killed by `π ^ m` are divisible by `π`.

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
  refine (hf.isDistinguishedAt_iterate m).isTopologicallyNilpotent_of_aeval_eq_zero
    (fun a ha ↦ ?_) hs
  rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton'] at ha
  obtain ⟨b, rfl⟩ := ha
  rw [map_mul]
  exact hS.mul_left _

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

end TauCeti.IsLubinTatePolynomial

namespace TauCeti.IsLubinTateSeries

open FormalGroup

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {π : O}
  {S : Type*} [CommRing S] [Algebra O S] [UniformSpace S] [IsUniformAddGroup S]
  [CompleteSpace S] [T2Space S] [IsTopologicalRing S] [IsLinearTopology S S]
  (hπ : Irreducible π) {g : PowerSeries O}
  (hg : IsLubinTateSeries π (Nat.card (ResidueField O)) g)

/-- The isomorphism `[u]_(f, g)` between the Lubin–Tate modules of two series, evaluated on points,
commutes with the scalars in `O`. -/
theorem toTopNilpotentPointEquiv_formalGroupIso_smul {f : PowerSeries O}
    (hf : IsLubinTateSeries π (Nat.card (ResidueField O)) f) (u : Oˣ) (a : O)
    (x : (hg.formalGroup hπ).TopNilpotentPoint S) :
    letI := (hf.formalModule hπ).topNilpotentPointModule S
    letI := (hg.formalModule hπ).topNilpotentPointModule S
    (hf.formalGroupIso hg hπ u).toTopNilpotentPointEquiv S (a • x) =
      a • (hf.formalGroupIso hg hπ u).toTopNilpotentPointEquiv S x := by
  let _ := (hf.formalModule hπ).topNilpotentPointModule S
  let _ := (hg.formalModule hπ).topNilpotentPointModule S
  simpa only [FormalGroupIso.toTopNilpotentPointEquiv_apply, formalGroupIso_toHom,
    FormalModule.Hom.toTopNilpotentPointContinuousLinearMap_apply] using
      map_smul ((hf.formalModuleHom hg hπ u).toTopNilpotentPointContinuousLinearMap S) a x

/-- A point of the Lubin–Tate module of the series `g` is killed by `π ^ m` exactly when the
isomorphism `[1]_(f, g)` to the Lubin–Tate module of a polynomial `f` carries its coordinate to a
root of the `m`-th iterate of `f`. -/
theorem pow_smul_topNilpotentPoint_eq_zero_iff {f : O[X]}
    (hf : IsLubinTatePolynomial π (Nat.card (ResidueField O)) f) {m : ℕ}
    {x : (hg.formalGroup hπ).TopNilpotentPoint S} :
    letI := (hg.formalModule hπ).topNilpotentPointModule S
    π ^ m • x = 0 ↔ aeval ((hf.isLubinTateSeries.formalGroupIso hg hπ 1).toTopNilpotentPointEquiv S
      x).val (f.comp^[m] X) = 0 := by
  let _ := (hg.formalModule hπ).topNilpotentPointModule S
  let _ := (hf.isLubinTateSeries.formalModule hπ).topNilpotentPointModule S
  rw [← hf.pow_smul_topNilpotentPoint_eq_zero_iff hπ,
    ← hg.toTopNilpotentPointEquiv_formalGroupIso_smul hπ hf.isLubinTateSeries,
    EmbeddingLike.map_eq_zero_iff]

/-- Over a domain, if `x` is killed by `π ^ m` but not by `π ^ (m - 1)`, then every point killed by
`π ^ m` is a multiple of `x`. -/
theorem exists_smul_topNilpotentPoint_eq [IsDomain S] {m : ℕ}
    {x y : (hg.formalGroup hπ).TopNilpotentPoint S}
    (hx : letI := (hg.formalModule hπ).topNilpotentPointModule S
      π ^ m • x = 0)
    (hx' : letI := (hg.formalModule hπ).topNilpotentPointModule S
      π ^ (m - 1) • x ≠ 0)
    (hy : letI := (hg.formalModule hπ).topNilpotentPointModule S
      π ^ m • y = 0) :
    letI := (hg.formalModule hπ).topNilpotentPointModule S
    ∃ a : O, a • x = y := by
  let _ := (hg.formalModule hπ).topNilpotentPointModule S
  have := hg.finite_residueField
  -- The points killed by `π ^ m` correspond to roots of a polynomial of degree `q ^ m`.
  have hf := isLubinTatePolynomial_uniformizerPolynomial hπ.not_isUnit
    (Finite.one_lt_card (α := ResidueField O))
  let R := ((LubinTate.uniformizerPolynomial π (Nat.card (ResidueField O))).comp^[m] X).rootSet S
  let T := Submodule.torsionBy O ((hg.formalGroup hπ).TopNilpotentPoint S) (π ^ m)
  let ι (z : T) : R := ⟨_, (hf.isMonicOfDegree_iterate m).monic.mem_rootSet.2 <|
    (hg.pow_smul_topNilpotentPoint_eq_zero_iff hπ hf).1 <|
      (Submodule.mem_torsionBy_iff _ _).1 z.property⟩
  have hι : Function.Injective ι := fun z z' h ↦ Subtype.ext <|
    (FormalGroupIso.toTopNilpotentPointEquiv _ S).injective <|
      TopNilpotentPoint.ext (congrArg Subtype.val h)
  have : Finite T := .of_injective ι hι
  have hT : Nat.card T ≤ Nat.card (ResidueField O) ^ m :=
    calc Nat.card T ≤ Nat.card R := Nat.card_le_card_of_injective ι hι
      _ = R.ncard := Nat.card_coe_set_eq R
      _ ≤ _ := ncard_rootSet_le _ S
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

/-- If `S` contains `O`, `π` is topologically nilpotent in `S` and the iterate of index `m + 1` of a
Lubin–Tate polynomial for `π` splits over `S`, then there is a point killed by `π ^ (m + 1)` but not
by `π ^ m`. -/
theorem exists_pow_succ_smul_topNilpotentPoint_eq_zero_and_ne_zero [FaithfulSMul O S] {f : O[X]}
    (hf : IsLubinTatePolynomial π (Nat.card (ResidueField O)) f)
    (hS : IsTopologicallyNilpotent (algebraMap O S π)) {m : ℕ}
    (hsplit : ((f.comp^[m + 1] X).map (algebraMap O S)).Splits) :
    letI := (hg.formalModule hπ).topNilpotentPointModule S
    ∃ x : (hg.formalGroup hπ).TopNilpotentPoint S, π ^ (m + 1) • x = 0 ∧ π ^ m • x ≠ 0 := by
  obtain ⟨s, hs, hs'⟩ :=
    IsLubinTatePolynomial.exists_aeval_iterate_succ_eq_zero_and_ne_zero hπ hf hsplit
  refine ⟨((hf.isLubinTateSeries.formalGroupIso hg hπ 1).toTopNilpotentPointEquiv S).symm
    ⟨s, hf.isTopologicallyNilpotent_of_aeval_iterate_eq_zero hπ hS hs⟩, ?_⟩
  rw [ne_eq, hg.pow_smul_topNilpotentPoint_eq_zero_iff hπ hf,
    hg.pow_smul_topNilpotentPoint_eq_zero_iff hπ hf, AddEquiv.apply_symm_apply]
  exact ⟨hs, hs'⟩

/-- If the iterate of index `m + 1` of a Lubin–Tate polynomial for `π` splits over a domain `S`,
then every point killed by `π ^ m` is divisible by `π`. -/
theorem exists_uniformizer_smul_topNilpotentPoint_eq [IsDomain S] {f : O[X]}
    (hf : IsLubinTatePolynomial π (Nat.card (ResidueField O)) f) {m : ℕ}
    (hsplit : ((f.comp^[m + 1] X).map (algebraMap O S)).Splits)
    {y : (hg.formalGroup hπ).TopNilpotentPoint S}
    (hy : letI := (hg.formalModule hπ).topNilpotentPointModule S
      π ^ m • y = 0) :
    letI := (hg.formalModule hπ).topNilpotentPointModule S
    ∃ x : (hg.formalGroup hπ).TopNilpotentPoint S, π • x = y := by
  let _ := (hg.formalModule hπ).topNilpotentPointModule S
  obtain rfl | hy₀ := eq_or_ne y 0
  · exact ⟨0, smul_zero π⟩
  -- The point `y ≠ 0` corresponds to a primitive root of an iterate, so `S` contains `O`.
  obtain ⟨n, hk', hk⟩ := exists_pow_smul_ne_zero_and_smul_eq_zero hy₀ ⟨m, hy⟩
  rw [← mul_smul, ← pow_succ', hg.pow_smul_topNilpotentPoint_eq_zero_iff hπ hf] at hk
  rw [ne_eq, hg.pow_smul_topNilpotentPoint_eq_zero_iff hπ hf] at hk'
  have := hf.faithfulSMul_of_aeval_iterate_ne_zero hk hk'
  -- The root is topologically nilpotent and a root of an Eisenstein polynomial with constant
  -- coefficient `π`, so `π` is topologically nilpotent.
  have hS : IsTopologicallyNilpotent (algebraMap O S π) := by
    obtain ⟨h, -, -, hh₀, hh⟩ :=
      IsLubinTatePolynomial.exists_isEisensteinAt_aeval_eq_zero hπ hf hk hk'
    have hmem := Ideal.coeff_zero_mem_comap_of_root_mem
      (IsTopologicallyNilpotent.mem_topologicalNilradical_iff.2
        ((PowerSeries.hasEval_def _).1 (TopNilpotentPoint.hasEval _))) hh
    rwa [hh₀, Ideal.mem_comap, IsTopologicallyNilpotent.mem_topologicalNilradical_iff] at hmem
  obtain ⟨t, ht, ht'⟩ :=
    hg.exists_pow_succ_smul_topNilpotentPoint_eq_zero_and_ne_zero hπ hf hS hsplit
  obtain ⟨a, ha⟩ := hg.exists_smul_topNilpotentPoint_eq hπ ht ht' (y := y)
    (pow_smul_eq_zero_of_le m.le_succ hy)
  -- The scalar `a` is not a unit, since otherwise `t` would be killed by `π ^ m`.
  have ha' : a ∈ maximalIdeal O := fun hu ↦ ht' <| by
    rw [← hu.smul_eq_zero, smul_comm, ha, hy]
  rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton'] at ha'
  obtain ⟨b, rfl⟩ := ha'
  exact ⟨b • t, by rw [smul_smul, mul_comm, ha]⟩

end TauCeti.IsLubinTateSeries
