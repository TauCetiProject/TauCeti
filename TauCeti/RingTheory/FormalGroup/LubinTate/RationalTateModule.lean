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
`q`, let `g` be a Lubin–Tate series for `π`, and let `S` be a complete Hausdorff linearly
topologised domain containing `O` in which `π` is topologically nilpotent. If all iterates of a
Lubin–Tate polynomial `f` for `π` split over `S`, then the rational Tate module along `π` of the
Lubin–Tate formal module of `g` (`TauCeti.FormalModule.rationalTateModule`) is a one-dimensional
vector space over `K = O[1/π]`, and continuous `O`-algebra automorphisms of `S` act on it through
the Lubin–Tate character. The splitting hypothesis does not depend on the choice of `f`
(`TauCeti.IsLubinTatePolynomial.splits_map_iterate_of_splits`), and neither does the character
(`TauCeti.IsLubinTatePolynomial.character_eq_character`).

## Main results

All names are in the namespace `TauCeti.IsLubinTateSeries`.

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

namespace TauCeti.IsLubinTateSeries

open FormalGroup

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {π : O}
  {S : Type*} [CommRing S] [Algebra O S] [UniformSpace S] [IsUniformAddGroup S]
  [CompleteSpace S] [T2Space S] [IsTopologicalRing S] [IsLinearTopology S S]
  (hπ : Irreducible π) {g : PowerSeries O}
  (hg : IsLubinTateSeries π (Nat.card (ResidueField O)) g)

/-! ### The rational Tate module is one-dimensional -/

section RankOne

variable [IsAdicComplete (maximalIdeal O) O] [IsDomain S]

/-- Let `S` be a domain, and let `t` and `y` be points of the Tate module, that is, points of the
universal cover with zeroth coordinate `0`. If the first coordinate of `t` is not `0`, then `y` is
an `O`-multiple of `t`. -/
theorem exists_smul_universalCover_eq
    {t y : (hg.formalModule hπ).universalCover π S}
    (ht : (t : ℕ → (hg.formalGroup hπ).TopNilpotentPoint S) 0 = 0)
    (ht' : (t : ℕ → (hg.formalGroup hπ).TopNilpotentPoint S) 1 ≠ 0)
    (hy : (y : ℕ → (hg.formalGroup hπ).TopNilpotentPoint S) 0 = 0) :
    letI := (hg.formalModule hπ).topNilpotentPointModule S
    ∃ a : O, a • t = y := by
  let _ := (hg.formalModule hπ).topNilpotentPointModule S
  have hzero {z : (hg.formalModule hπ).universalCover π S}
      (hz : (z : ℕ → (hg.formalGroup hπ).TopNilpotentPoint S) 0 = 0) (n : ℕ) :
      π ^ n • (z : ℕ → (hg.formalGroup hπ).TopNilpotentPoint S) n = 0 := by
    simpa only [Nat.zero_add, hz] using FormalModule.pow_smul_universalCover_coe_add z 0 n
  -- The coordinate `t (n + 1)` has exact level `n + 1`.
  have hprim (n : ℕ) :
      π ^ n • (t : ℕ → (hg.formalGroup hπ).TopNilpotentPoint S) (n + 1) ≠ 0 := by
    rwa [Nat.add_comm, FormalModule.pow_smul_universalCover_coe_add]
  -- Hence scalars agree on `t (n + 1)` exactly when they agree modulo `π ^ (n + 1)`.
  have hann (n : ℕ) {b c : O} : b - c ∈ maximalIdeal O ^ (n + 1) ↔
      b • (t : ℕ → (hg.formalGroup hπ).TopNilpotentPoint S) (n + 1) =
        c • (t : ℕ → (hg.formalGroup hπ).TopNilpotentPoint S) (n + 1) := by
    rw [← hπ.span_pow_eq_maximalIdeal_pow,
      ← Ideal.torsionOf_eq_span_pow_of_prime hπ.prime (hzero ht (n + 1)) (hprim n),
      Ideal.mem_torsionOf_iff, sub_smul, sub_eq_zero]
  -- Write `y (n + 1) = a n • t (n + 1)`. Then also `y (n + 1) = a (n + 1) • t (n + 1)`.
  choose a ha using fun n ↦
    hg.exists_smul_topNilpotentPoint_eq hπ (hzero ht (n + 1)) (hprim n) (hzero hy (n + 1))
  have hdesc (n : ℕ) : a (n + 1) • (t : ℕ → (hg.formalGroup hπ).TopNilpotentPoint S) (n + 1) =
      (y : ℕ → (hg.formalGroup hπ).TopNilpotentPoint S) (n + 1) := by
    rw [← FormalModule.smul_universalCover_coe_succ t (n + 1), smul_comm, ha,
      FormalModule.smul_universalCover_coe_succ]
  have hcauchy (n : ℕ) : a (n + 1) - a n ∈ maximalIdeal O ^ n • (⊤ : Submodule O O) := by
    rw [smul_eq_mul, Ideal.mul_top]
    exact Ideal.pow_le_pow_right n.le_succ <| (hann n).2 <| (hdesc n).trans (ha n).symm
  obtain ⟨b, hb⟩ := IsPrecomplete.exists_forall_sub_mem_of_succ_sub_mem hcauchy
  refine ⟨b, FormalModule.universalCover_ext 1 fun n hn ↦ congrArg TopNilpotentPoint.val ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  -- The limit `b` agrees with `a (n + 1)` modulo `π ^ (n + 1)`.
  have hmem := hb (n + 1)
  rw [smul_eq_mul, Ideal.mul_top] at hmem
  rw [Submodule.coe_smul, Pi.smul_apply, ← (hann n).1 hmem, hdesc]

variable (K : Type*) [Field K] [Algebra O K] [IsLocalization.Away π K] [FaithfulSMul O S]

/-- **The rational Tate module of a Lubin–Tate formal module is one-dimensional** over
`K = O[1/π]`, over a domain `S` containing `O` in which `π` is topologically nilpotent and all
iterates of some Lubin–Tate polynomial `f` for `π` split. -/
theorem finrank_rationalTateModule {f : O[X]}
    (hf : IsLubinTatePolynomial π (Nat.card (ResidueField O)) f)
    (hS : IsTopologicallyNilpotent (algebraMap O S π))
    (hsplit : ∀ m, ((f.comp^[m] X).map (algebraMap O S)).Splits) :
    letI := (hg.formalModule hπ).topNilpotentPointModule S
    letI := (hg.formalModule hπ).universalCoverModule π S K
    Module.finrank K ((hg.formalModule hπ).rationalTateModule π S K) = 1 := by
  let _ := (hg.formalModule hπ).topNilpotentPointModule S
  let _ := (hg.formalModule hπ).universalCoverModule π S K
  -- Lift a nonzero point killed by `π` to a point `z` of the rational Tate module.
  obtain ⟨y, hy, hy'⟩ :=
    hg.exists_pow_succ_smul_topNilpotentPoint_eq_zero_and_ne_zero hπ hf hS (hsplit 1)
  rw [pow_zero, one_smul] at hy'
  obtain ⟨z, -, hzy⟩ := FormalModule.exists_mem_rationalTateModule_coe_zero_eq (E := K)
    (fun k _ h ↦ hg.exists_uniformizer_smul_topNilpotentPoint_eq hπ hf (hsplit (k + 1)) h) hy
  -- Then `t = π • z` has `t 0 = 0` and `t 1 = y ≠ 0`, and it spans the Tate module.
  have ht₀ : ((π • z : (hg.formalModule hπ).universalCover π S) :
      ℕ → (hg.formalGroup hπ).TopNilpotentPoint S) 0 = 0 := by
    rw [Submodule.coe_smul, Pi.smul_apply, hzy, ← hy, Nat.zero_add, pow_one]
  have ht₁ : ((π • z : (hg.formalModule hπ).universalCover π S) :
      ℕ → (hg.formalGroup hπ).TopNilpotentPoint S) 1 ≠ 0 := by
    rwa [Submodule.coe_smul, Pi.smul_apply, FormalModule.smul_universalCover_coe_succ, hzy]
  have hker : LinearMap.ker
      ((hg.formalModule hπ).universalCoverProj π S 0).toLinearMap =
        Submodule.span O {π • z} := by
    refine le_antisymm (Submodule.le_span_singleton_iff.2 fun w hw ↦ ?_)
      ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
    · exact hg.exists_smul_universalCover_eq hπ ht₀ ht₁ (by simpa using hw)
    · simpa using ht₀
  rw [FormalModule.rationalTateModule_eq_span hker]
  refine finrank_span_singleton fun h ↦ ht₁ ?_
  rw [h, Submodule.coe_zero, Pi.zero_apply]

end RankOne

/-! ### Automorphisms act through the Lubin–Tate character -/

section Character

variable [IsAdicComplete (maximalIdeal O) O] [IsDomain S] [FaithfulSMul O S] {f : O[X]}
  (hf : IsLubinTatePolynomial π (Nat.card (ResidueField O)) f)
  (hsplit : ∀ m, ((f.comp^[m] X).map (algebraMap O S)).Splits)

/-- **Automorphisms act on the torsion points through the Lubin–Tate character.** -/
theorem map_topNilpotentPoint_eq_character_smul (σ : S ≃A[O] S) {m : ℕ}
    {x : (hg.formalGroup hπ).TopNilpotentPoint S}
    (hx : letI := (hg.formalModule hπ).topNilpotentPointModule S
      π ^ m • x = 0) :
    letI := (hg.formalModule hπ).topNilpotentPointModule S
    TopNilpotentPoint.map _ (σ : S →A[O] S) x =
      (hf.character O hπ hsplit (σ : S ≃ₐ[O] S) : O) • x := by
  let _ := (hg.formalModule hπ).topNilpotentPointModule S
  let _ := (hf.isLubinTateSeries.formalModule hπ).topNilpotentPointModule S
  rw [hg.pow_smul_topNilpotentPoint_eq_zero_iff hπ hf] at hx
  -- Compare the images in the Lubin–Tate module of `f`, where `σ` acts on roots of the iterates.
  refine ((hf.isLubinTateSeries.formalGroupIso hg hπ 1).toTopNilpotentPointEquiv S).injective <|
    TopNilpotentPoint.ext ?_
  rw [hg.toTopNilpotentPointEquiv_formalGroupIso_smul hπ hf.isLubinTateSeries,
    hf.val_smul_eq_aevalRoot hπ hx,
    ← hf.apply_eq_aevalRoot_character hπ hsplit (σ : S ≃ₐ[O] S) hx,
    FormalGroupIso.toTopNilpotentPointEquiv_apply, FormalGroupHom.toTopNilpotentPointHom_map,
    TopNilpotentPoint.val_map, FormalGroupIso.toTopNilpotentPointEquiv_apply,
    ContinuousAlgEquiv.coe_toAlgEquiv, ContinuousAlgEquiv.coe_apply]

/-- **Automorphisms act on the rational Tate module through the Lubin–Tate character.** -/
theorem mapUniversalCover_eq_character_smul (K : Type*) [CommRing K] [Algebra O K]
    [IsLocalization.Away π K] (σ : S ≃A[O] S)
    {x : (hg.formalModule hπ).universalCover π S}
    (hx : letI := (hg.formalModule hπ).topNilpotentPointModule S
      letI := (hg.formalModule hπ).universalCoverModule π S K
      x ∈ (hg.formalModule hπ).rationalTateModule π S K) :
    letI := (hg.formalModule hπ).topNilpotentPointModule S
    (hg.formalModule hπ).mapUniversalCover π (σ : S →A[O] S) x =
      (hf.character O hπ hsplit (σ : S ≃ₐ[O] S) : O) • x := by
  let _ := (hg.formalModule hπ).topNilpotentPointModule S
  refine FormalModule.universalCover_ext 0 fun n _ ↦ congrArg TopNilpotentPoint.val ?_
  obtain ⟨m, hm⟩ := (FormalModule.mem_rationalTateModule_iff_coe n).1 hx
  rw [FormalModule.coe_mapUniversalCover,
    hg.map_topNilpotentPoint_eq_character_smul hπ hf hsplit σ hm, Submodule.coe_smul,
    Pi.smul_apply]

end Character

end TauCeti.IsLubinTateSeries
