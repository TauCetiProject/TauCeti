/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.LubinTate.Character.Basic
public import TauCeti.RingTheory.FormalGroup.LubinTate.Point
public import TauCeti.RingTheory.FormalGroup.Module.UniversalCover.RationalTateModule
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# The rational Tate module of a Lubin–Tate formal module

Let `O` be a complete discrete valuation ring with uniformizer `π` and residue field of cardinality
`q`, let `f` be a Lubin–Tate polynomial for `π`, and let `S` be a complete Hausdorff linearly
topologised domain containing `O` in which `π` is topologically nilpotent. If all iterates of `f`
split over `S`, then the rational Tate module along `π` of the Lubin–Tate formal module of `f`
(`TauCeti.FormalModule.rationalTateModule`) is a one-dimensional vector space over `K = O[1/π]`, and
continuous `O`-algebra automorphisms of `S` act on it through the Lubin–Tate character.

## Main results

All names are in the namespace `TauCeti.IsLubinTatePolynomial`.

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

/-! ### The rational Tate module is one-dimensional -/

section RankOne

variable [IsAdicComplete (maximalIdeal O) O] [IsDomain S]

/-- Let `S` be a domain, and let `t` and `y` be points of the Tate module, that is, points of the
universal cover with zeroth coordinate `0`. If the first coordinate of `t` is not `0`, then `y` is an
`O`-multiple of `t`. -/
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
`K = O[1/π]`, over a domain `S` containing `O` in which `π` is topologically nilpotent and all
iterates of `f` split. -/
theorem finrank_rationalTateModule (hS : IsTopologicallyNilpotent (algebraMap O S π))
    (hsplit : ∀ m, ((f.comp^[m] X).map (algebraMap O S)).Splits) :
    letI := (hf.isLubinTateSeries.formalModule hπ).topNilpotentPointModule S
    letI := (hf.isLubinTateSeries.formalModule hπ).universalCoverModule π S K
    Module.finrank K ((hf.isLubinTateSeries.formalModule hπ).rationalTateModule π S K) = 1 := by
  let _ := (hf.isLubinTateSeries.formalModule hπ).topNilpotentPointModule S
  let _ := (hf.isLubinTateSeries.formalModule hπ).universalCoverModule π S K
  -- Lift a nonzero point killed by `π` to a point `z` of the rational Tate module.
  obtain ⟨y, hy, hy'⟩ :=
    hf.exists_pow_succ_smul_topNilpotentPoint_eq_zero_and_ne_zero hπ hS (hsplit 1)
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
