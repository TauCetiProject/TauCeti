/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.Module.UniversalCover.Reduction
import TauCeti.Topology.Algebra.TopologicallyNilpotent.Basic

/-!
# Lifting points of a formal module along a reduction map

Let `ρ` be a formal `A`-module over an `A`-algebra `R` and let `φ : S → T` be an open surjective map
of complete Hausdorff linearly topologised `R`-algebras, such that the image of `a ∈ A` in `T` is
topologically nilpotent and the powers of the kernel of `φ` tend to zero. If `a` acts bijectively on
the points of `ρ` over `T`, then reduction of points along `φ` has exactly one `A`-linear section.
It sends `x` to the limit of `aⁿ • tₙ`, where `tₙ` is any lift of `a⁻ⁿ • x`.

## Main definitions

* `TauCeti.FormalModule.topNilpotentPointLift`: the `A`-linear section of reduction, under the
  hypotheses above.

## Main results

* `TauCeti.FormalModule.map_topNilpotentPointLift`: it is a section of reduction.
* `TauCeti.FormalModule.eq_topNilpotentPointLift`: it is the only `A`-linear section.
* `TauCeti.FormalModule.tendsto_pow_smul_topNilpotentPointLift`: it is the limit of `aⁿ • tₙ` when
  `aⁿ • tₙ` reduces to `x` for all `n`.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), §1.2.
* P. Scholze and J. Weinstein, *Moduli of p-divisible groups*, Camb. J. Math. 1 (2013),
  Proposition 3.1.3.
-/

public section

noncomputable section

open Filter Topology

namespace TauCeti.FormalModule

open FormalGroup

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] {F : FormalGroup R}
variable (ρ : FormalModule A F) {a : A}
variable {S T : Type*} [CommRing S] [Algebra R S] [UniformSpace S] [IsUniformAddGroup S]
  [CompleteSpace S] [T2Space S] [IsTopologicalRing S] [IsLinearTopology S S]
  [CommRing T] [Algebra R T] [UniformSpace T] [IsUniformAddGroup T]
  [CompleteSpace T] [T2Space T] [IsTopologicalRing T] [IsLinearTopology T T]

/-- If the series of `a` becomes `X ^ q` over `T`, with `q` positive, and every element of `T` has
exactly one `q`-th root, then `a` acts bijectively on the points over `T`. -/
theorem bijective_toTopNilpotentPointHom_act_of_map_eq_X_pow {q : ℕ} (hq : q ≠ 0)
    (h : (ρ.act a).toPowerSeries.map (algebraMap R T) = PowerSeries.X ^ q)
    (hT : Function.Bijective fun t : T ↦ t ^ q) :
    Function.Bijective ((ρ.act a).toTopNilpotentPointHom T) := by
  refine ⟨fun x y hxy ↦ TopNilpotentPoint.ext (hT.injective ?_), fun x ↦ ?_⟩
  · simpa only [FormalGroupHom.val_toTopNilpotentPointHom_of_map_eq_X_pow _ h] using
      congrArg TopNilpotentPoint.val hxy
  · obtain ⟨t, ht : t ^ q = x.val⟩ := hT.surjective x.val
    refine ⟨⟨t, (isTopologicallyNilpotent_pow_iff hq).1 (ht ▸ x.hasEval)⟩, TopNilpotentPoint.ext ?_⟩
    rw [FormalGroupHom.val_toTopNilpotentPointHom_of_map_eq_X_pow _ h]
    exact ht

variable (φ : S →A[R] T)
  (ha : IsTopologicallyNilpotent (φ (algebraMap R S (algebraMap A R a))))
  (hker : ∀ U ∈ 𝓝 (0 : S), ∃ n : ℕ, ((RingHom.ker (φ : S →+* T) ^ n : Ideal S) : Set S) ⊆ U)
  (hφ : IsOpenMap φ) (hφs : Function.Surjective φ)
  (hb : Function.Bijective ((ρ.act a).toTopNilpotentPointHom T))

/-- Let `φ : S → T` be an open surjective map of complete `R`-algebras such that the image of `a` in
`T` is topologically nilpotent and every neighbourhood of zero contains a power of the kernel of
`φ`. If `a` acts bijectively on the points over `T`, this is the `A`-linear section of the reduction
of points along `φ`: it sends `x` to the zeroth coordinate of the compatible system over `S` that
reduces to `(a⁻ⁿ • x)ₙ`. -/
def topNilpotentPointLift :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule S
    letI := ρ.topNilpotentPointModule T
    F.TopNilpotentPoint T →ₗ[A] F.TopNilpotentPoint S :=
  letI := ρ.isComm
  letI := ρ.topNilpotentPointModule S
  letI := ρ.topNilpotentPointModule T
  (ρ.universalCoverProj a S 0).toLinearMap ∘ₗ
    (ρ.universalCoverReductionEquiv φ ha hker hφ hφs).symm.toLinearEquiv.toLinearMap ∘ₗ
      (LinearEquiv.ofBijective (ρ.universalCoverProj a T 0).toLinearMap
        (ρ.bijective_universalCoverProj_zero hb)).symm.toLinearMap

/-- The lift of the reduction of the zeroth coordinate of a compatible system over `S` is this
coordinate. -/
theorem topNilpotentPointLift_map_coe_zero (x : ρ.universalCover a S) :
    ρ.topNilpotentPointLift φ ha hker hφ hφs hb
      (TopNilpotentPoint.map F φ ((x : ℕ → F.TopNilpotentPoint S) 0)) =
      (x : ℕ → F.TopNilpotentPoint S) 0 := by
  let _ := ρ.isComm
  let _ := ρ.topNilpotentPointModule S
  let _ := ρ.topNilpotentPointModule T
  have h : (LinearEquiv.ofBijective (ρ.universalCoverProj a T 0).toLinearMap
      (ρ.bijective_universalCoverProj_zero hb)).symm
        (TopNilpotentPoint.map F φ ((x : ℕ → F.TopNilpotentPoint S) 0)) =
      ρ.mapUniversalCover a φ x := by
    rw [LinearEquiv.symm_apply_eq]
    simp
  simp [topNilpotentPointLift, h]

include ha hker hφ hφs hb in
/-- Every point over `T` is the reduction of the zeroth coordinate of a compatible system over
`S`. -/
private theorem exists_map_coe_zero_eq (x : F.TopNilpotentPoint T) :
    ∃ y : ρ.universalCover a S,
      TopNilpotentPoint.map F φ ((y : ℕ → F.TopNilpotentPoint S) 0) = x := by
  obtain ⟨z, rfl⟩ := (ρ.bijective_universalCoverProj_zero hb).surjective x
  refine ⟨(ρ.universalCoverReductionEquiv φ ha hker hφ hφs).symm z, ?_⟩
  rw [← coe_mapUniversalCover, mapUniversalCover_universalCoverReductionEquiv_symm,
    universalCoverProj_apply]

/-- The lift of a point reduces to this point. -/
@[simp]
theorem map_topNilpotentPointLift (x : F.TopNilpotentPoint T) :
    TopNilpotentPoint.map F φ (ρ.topNilpotentPointLift φ ha hker hφ hφs hb x) = x := by
  obtain ⟨y, rfl⟩ := ρ.exists_map_coe_zero_eq φ ha hker hφ hφs hb x
  rw [topNilpotentPointLift_map_coe_zero]

/-- The lift of points is injective. -/
theorem topNilpotentPointLift_injective :
    Function.Injective (ρ.topNilpotentPointLift φ ha hker hφ hφs hb) :=
  Function.LeftInverse.injective (ρ.map_topNilpotentPointLift φ ha hker hφ hφs hb)

/-- The lift is the only `A`-linear section of the reduction of points along `φ`. -/
theorem eq_topNilpotentPointLift
    (s : letI := ρ.isComm
      letI := ρ.topNilpotentPointModule S
      letI := ρ.topNilpotentPointModule T
      F.TopNilpotentPoint T →ₗ[A] F.TopNilpotentPoint S)
    (hs : ∀ x, TopNilpotentPoint.map F φ (s x) = x) :
    s = ρ.topNilpotentPointLift φ ha hker hφ hφs hb := by
  let _ := ρ.isComm
  let _ := ρ.topNilpotentPointModule S
  let _ := ρ.topNilpotentPointModule T
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨z, rfl⟩ := (ρ.bijective_universalCoverProj_zero hb).surjective x
  let y : ρ.universalCover a S := ⟨fun n ↦ s ((z : ℕ → F.TopNilpotentPoint T) n),
    ρ.mem_universalCover.2 fun n ↦ by rw [← map_smul, smul_universalCover_coe_succ]⟩
  have h := ρ.topNilpotentPointLift_map_coe_zero φ ha hker hφ hφs hb y
  rw [hs] at h
  rw [universalCoverProj_apply]
  exact h.symm

/-- If `aⁿ • tₙ` reduces to `x` for every `n`, then `aⁿ • tₙ` tends to the lift of `x`. -/
theorem tendsto_pow_smul_topNilpotentPointLift {x : F.TopNilpotentPoint T}
    {t : ℕ → F.TopNilpotentPoint S}
    (ht : letI := ρ.isComm
      letI := ρ.topNilpotentPointModule S
      ∀ n, TopNilpotentPoint.map F φ (a ^ n • t n) = x) :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule S
    Tendsto (fun n ↦ a ^ n • t n) atTop (𝓝 (ρ.topNilpotentPointLift φ ha hker hφ hφs hb x)) := by
  let _ := ρ.isComm
  let _ := ρ.topNilpotentPointModule S
  let _ := ρ.topNilpotentPointModule T
  obtain ⟨y, rfl⟩ := ρ.exists_map_coe_zero_eq φ ha hker hφ hφs hb x
  rw [topNilpotentPointLift_map_coe_zero]
  have hinj (n : ℕ) : Function.Injective fun z : F.TopNilpotentPoint T ↦ a ^ n • z := by
    rw [← smul_iterate]
    exact Function.Injective.iterate (by simpa using hb.injective) n
  have hy (n : ℕ) :
      a ^ n • (y : ℕ → F.TopNilpotentPoint S) n = (y : ℕ → F.TopNilpotentPoint S) 0 := by
    simpa using pow_smul_universalCover_coe_add y 0 n
  have hmap (n : ℕ) (z : F.TopNilpotentPoint S) :
      TopNilpotentPoint.map F φ (a ^ n • z) = a ^ n • TopNilpotentPoint.map F φ z := by
    simpa only [mapTopNilpotentPoint_apply] using map_smul (ρ.mapTopNilpotentPoint φ) (a ^ n) z
  let d (n : ℕ) : F.TopNilpotentPoint S := t n - (y : ℕ → F.TopNilpotentPoint S) n
  -- The error `d n` reduces to zero, so `aⁿ • d n` is small.
  have hd (n : ℕ) : (d n).val ∈ RingHom.ker (φ : S →+* T) := by
    have h : TopNilpotentPoint.map F φ (d n) = 0 := by
      rw [map_sub, sub_eq_zero]
      refine hinj n ?_
      beta_reduce
      rw [← hmap, ← hmap, ht, hy]
    simpa using congrArg TopNilpotentPoint.val h
  have hK := IsLinearTopology.exists_pow_sup_span_singleton_subset hker <|
    IsLinearTopology.isTopologicallyNilpotent_of_map (f := (φ : S →+* T)) hφ
      (fun _ ↦ Ideal.isTopologicallyNilpotent_of_mem hker) ha
  have hsmall : Tendsto (fun n ↦ a ^ n • d n) atTop (𝓝 0) := by
    refine TopNilpotentPoint.isEmbedding_val.tendsto_nhds_iff.2 fun U hU ↦ ?_
    obtain ⟨k, hk⟩ := hK U (by simpa using hU)
    refine mem_map.2 ((eventually_ge_atTop k).mono fun n hn ↦ hk ?_)
    have h := ρ.pow_smul_mem_idealPointSubmodule (a := a)
      (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) ⊥ n
      ((ρ.mem_idealPointSubmodule _ (d n)).2 (Ideal.mem_sup_left (Ideal.mem_sup_left (hd n))))
    rw [sup_bot_eq, mem_idealPointSubmodule] at h
    exact Ideal.pow_le_pow_right (hn.trans n.le_succ) h
  have h := hsmall.add_const ((y : ℕ → F.TopNilpotentPoint S) 0)
  rw [_root_.zero_add] at h
  refine h.congr fun n ↦ ?_
  rw [smul_sub, hy, sub_add_cancel]

end TauCeti.FormalModule
