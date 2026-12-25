/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.Module.UniversalCover.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import TauCeti.Topology.Algebra.Nonarchimedean.LinearTopology
import TauCeti.Topology.Algebra.TopologicallyNilpotent.Basic

/-!
# The universal cover of a formal module is insensitive to reduction

Let `ρ` be a formal `A`-module over an `A`-algebra `R` and let `φ : S → T` be an open surjective map
of complete Hausdorff linearly topologised `R`-algebras. Suppose that `a ∈ A` maps into the kernel
`K` of `φ` and that the powers of `K` tend to zero. Then `φ` induces an isomorphism of topological
`A`-modules from the `S`-points to the `T`-points of the universal cover of `ρ` along `a`. For
instance, `S` may be an `a`-adically complete ring with its `a`-adic topology and `T` the discrete
quotient `S/a`.

The reason is that `[a](X) = a X + X² (⋯)`, so multiplication by `a` carries points with coordinate
in `Kⁿ` to points with coordinate in `Kⁿ⁺¹` for `n ≥ 1`. A compatible system `(xₙ)` satisfies
`xₙ = aᵐ • xₙ₊ₘ`, so it is determined by its reduction. Conversely, if `yₙ ∈ F(S)` are arbitrary
lifts of a compatible system over `T`, then `aᵐ • yₙ₊ₘ` converges as `m` grows, and the limits form
a compatible system over `S`.

## Main results

* `TauCeti.FormalModule.universalCoverReductionEquiv`: the isomorphism of universal covers induced
  by `φ`.

## References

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
variable (φ : S →A[R] T) (ha : φ (algebraMap R S (algebraMap A R a)) = 0)
  (hker : ∀ U ∈ 𝓝 (0 : S), ∃ n : ℕ, ((RingHom.ker (φ : S →+* T) ^ n : Ideal S) : Set S) ⊆ U)

omit [IsUniformAddGroup T] [CompleteSpace T] [T2Space T] [IsTopologicalRing T]
  [IsLinearTopology T T] in
include ha hker in
/-- For every neighbourhood `U` of zero there is an `m` such that a point of the universal cover has
its `n`-th coordinate in `U` as soon as the reduction of its `(n + m)`-th coordinate lies in a
suitable neighbourhood of zero. -/
private theorem exists_val_coe_mem (hφ : IsOpenMap φ) {U : Set S} (hU : U ∈ 𝓝 0) :
    ∃ m : ℕ, ∃ V ∈ 𝓝 (0 : T), ∀ (x : ρ.universalCover a S) (n : ℕ),
      φ ((x : ℕ → F.TopNilpotentPoint S) (n + m)).val ∈ V →
        ((x : ℕ → F.TopNilpotentPoint S) n).val ∈ U := by
  let _ := ρ.isComm
  let _ := ρ.topNilpotentPointModule S
  obtain ⟨J, hJ, hJU⟩ := IsLinearTopology.hasBasis_ideal.mem_iff.1 hU
  obtain ⟨m, hm⟩ := hker J hJ
  refine ⟨m, φ '' J, map_zero φ ▸ hφ.image_mem_nhds hJ, fun x n ⟨y, hyJ, hy⟩ ↦ hJU ?_⟩
  have hx : (x : ℕ → F.TopNilpotentPoint S) (n + m) ∈
      ρ.idealPointSubmodule (RingHom.ker (φ : S →+* T) ⊔ J) := by
    rw [mem_idealPointSubmodule, ← sub_add_cancel ((x : ℕ → F.TopNilpotentPoint S) (n + m)).val y]
    exact Submodule.add_mem_sup (by simp [RingHom.mem_ker, hy]) hyJ
  have h := ρ.pow_smul_mem_idealPointSubmodule (RingHom.mem_ker.2 ha) J m hx
  rw [pow_smul_universalCover_coe_add, mem_idealPointSubmodule] at h
  exact (sup_le ((Ideal.pow_le_pow_right m.le_succ).trans hm) le_rfl) h

include ha hker in
private theorem isInducing_mapUniversalCover (hφ : IsOpenMap φ) :
    IsInducing (ρ.mapUniversalCover a φ) := by
  let _ := ρ.isComm
  let _ := ρ.topNilpotentPointModule S
  let _ := ρ.topNilpotentPointModule T
  refine IsTopologicalAddGroup.isInducing_iff_nhds_zero.2 <|
    le_antisymm ((ρ.mapUniversalCover a φ).continuous.tendsto' 0 0 (map_zero _)).le_comap ?_
  refine tendsto_id'.1 <| isEmbedding_val_universalCover.tendsto_nhds_iff.2 <|
    tendsto_pi_nhds.2 fun n U hU ↦ ?_
  obtain ⟨m, V, hV, h⟩ := ρ.exists_val_coe_mem φ ha hker hφ hU
  -- The condition that the `(n + m)`-th coordinate lies in `V` defines a neighbourhood of zero.
  have hW := (TopNilpotentPoint.continuous_val.comp
    (ρ.universalCoverProj a T (n + m)).cont).tendsto' 0 0 (by simp) hV
  exact ⟨_, hW, fun x hx ↦ h x n (by simpa using hx)⟩

include ha hker in
private theorem mapUniversalCover_surjective (hφ : IsOpenMap φ) (hφs : Function.Surjective φ) :
    Function.Surjective (ρ.mapUniversalCover a φ) := by
  let _ := ρ.isComm
  let _ := ρ.topNilpotentPointModule S
  let _ := ρ.topNilpotentPointModule T
  intro y
  -- An element of `S` is topologically nilpotent as soon as its reduction is, so every point lifts.
  have hlift (s : S) (t : F.TopNilpotentPoint T) (h : φ s = t.val) : PowerSeries.HasEval s :=
    IsLinearTopology.isTopologicallyNilpotent_of_map (f := (φ : S →+* T)) hφ hker (by
      simpa only [RingHom.coe_coe, h] using t.hasEval)
  choose b hb using fun n ↦ hφs ((y : ℕ → F.TopNilpotentPoint T) n).val
  let z (n : ℕ) : F.TopNilpotentPoint S := ⟨b n, hlift _ _ (hb n)⟩
  have hz (n : ℕ) : ρ.mapTopNilpotentPoint φ (z n) = (y : ℕ → F.TopNilpotentPoint T) n :=
    TopNilpotentPoint.ext <| by simpa using hb n
  -- Reduction of coordinates is the coordinate of a linear map of points.
  have hred (w : F.TopNilpotentPoint S) : φ w.val = (ρ.mapTopNilpotentPoint φ w).val := by simp
  -- The approximations `aᵐ • zₙ₊ₘ` to the `n`-th coordinate reduce to `yₙ` for every `m`.
  let t (n m : ℕ) : F.TopNilpotentPoint S := a ^ m • z (n + m)
  have ht (n m : ℕ) : φ (t n m).val = ((y : ℕ → F.TopNilpotentPoint T) n).val := by
    simp only [t, hred, map_smul, hz, pow_smul_universalCover_coe_add]
  have hstep (n m : ℕ) : (t n (m + 1)).val - (t n m).val ∈ RingHom.ker (φ : S →+* T) ^ (m + 1) := by
    refine F.val_sub_val_mem_of_sub_mem_idealPointSubgroup ?_
    have hmem : a • z (n + m + 1) - z (n + m) ∈
        ρ.idealPointSubmodule (RingHom.ker (φ : S →+* T) ⊔ ⊥) := by
      rw [sup_bot_eq, mem_idealPointSubmodule, RingHom.mem_ker, RingHom.coe_coe, hred]
      simp only [map_sub, map_smul, hz, smul_universalCover_coe_succ, sub_self,
        TopNilpotentPoint.val_zero]
    have h := ρ.pow_smul_mem_idealPointSubmodule (RingHom.mem_ker.2 ha) ⊥ m hmem
    rw [sup_bot_eq, smul_sub, smul_smul, ← pow_succ] at h
    exact (F.mem_idealPointSubgroup _ _).2 ((ρ.mem_idealPointSubmodule _ _).1 h)
  have := IsLinearTopology.nonarchimedeanAddGroup S (M := S)
  have hcauchy (n : ℕ) : CauchySeq fun m ↦ (t n m).val := by
    refine NonarchimedeanAddGroup.cauchySeq_of_tendsto_sub_nhds_zero fun U hU ↦ ?_
    obtain ⟨k, hk⟩ := hker U hU
    refine mem_map.2 ((eventually_ge_atTop k).mono fun m hm ↦ ?_)
    exact hk (Ideal.pow_le_pow_right (hm.trans m.le_succ) (hstep n m))
  choose l hl using fun n ↦ cauchySeq_tendsto_of_complete (hcauchy n)
  have hφl (n : ℕ) : φ (l n) = ((y : ℕ → F.TopNilpotentPoint T) n).val :=
    tendsto_nhds_unique ((φ.cont.tendsto _).comp (hl n)) (by simp [Function.comp_def, ht])
  let x (n : ℕ) : F.TopNilpotentPoint S := ⟨l n, hlift _ _ (hφl n)⟩
  have hx (n : ℕ) : Tendsto (t n) atTop (𝓝 (x n)) :=
    TopNilpotentPoint.isEmbedding_val.tendsto_nhds_iff.2 (hl n)
  refine ⟨⟨x, ρ.mem_universalCover.2 fun n ↦ ?_⟩,
    universalCover_ext 0 fun n _ ↦ by simpa using hφl n⟩
  -- Pass to the limit in `a • tₙ₊₁,ₘ = tₙ,ₘ₊₁`.
  refine tendsto_nhds_unique (f := fun m ↦ a • t (n + 1) m) (l := atTop) ?_
    (((tendsto_add_atTop_iff_nat 1).2 (hx n)).congr fun m ↦ ?_)
  · simp only [smul_topNilpotentPoint]
    exact ((ρ.act a).continuous_toTopNilpotentPointHom.tendsto _).comp (hx (n + 1))
  · simp only [t]
    rw [smul_smul, ← pow_succ', add_right_comm, add_assoc]

/-- Let `φ : S → T` be an open surjective map of complete `R`-algebras such that `a` maps into the
kernel of `φ` and every neighbourhood of zero contains a power of the kernel. Then `φ` induces an
isomorphism from the `S`-points to the `T`-points of the universal cover along `a`. -/
def universalCoverReductionEquiv (hφ : IsOpenMap φ) (hφs : Function.Surjective φ) :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule S
    letI := ρ.topNilpotentPointModule T
    ρ.universalCover a S ≃L[A] ρ.universalCover a T :=
  letI := ρ.isComm
  letI := ρ.topNilpotentPointModule S
  letI := ρ.topNilpotentPointModule T
  have h := ρ.isInducing_mapUniversalCover φ ha hker hφ
  let e := LinearEquiv.ofBijective (ρ.mapUniversalCover a φ).toLinearMap
    ⟨h.injective, ρ.mapUniversalCover_surjective φ ha hker hφ hφs⟩
  { e with
    continuous_toFun := (ρ.mapUniversalCover a φ).continuous
    continuous_invFun := h.continuous_iff.2 <|
      continuous_id.congr fun x ↦ (e.apply_symm_apply x).symm }

@[simp]
theorem universalCoverReductionEquiv_apply (hφ : IsOpenMap φ) (hφs : Function.Surjective φ)
    (x : ρ.universalCover a S) :
    ρ.universalCoverReductionEquiv φ ha hker hφ hφs x = ρ.mapUniversalCover a φ x :=
  (rfl)

@[simp]
theorem mapUniversalCover_universalCoverReductionEquiv_symm (hφ : IsOpenMap φ)
    (hφs : Function.Surjective φ) (y : ρ.universalCover a T) :
    ρ.mapUniversalCover a φ ((ρ.universalCoverReductionEquiv φ ha hker hφ hφs).symm y) = y := by
  let _ := ρ.isComm
  let _ := ρ.topNilpotentPointModule S
  let _ := ρ.topNilpotentPointModule T
  rw [← ρ.universalCoverReductionEquiv_apply φ ha hker hφ hφs,
    ContinuousLinearEquiv.apply_symm_apply]

end TauCeti.FormalModule
