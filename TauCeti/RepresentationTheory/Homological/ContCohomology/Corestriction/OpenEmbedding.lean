/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Product.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.Conjugation.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Naturality
import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Pullback
import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Transitivity
import TauCeti.RepresentationTheory.Homological.ContCohomology.ProjectionFormula
import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic

/-!
# Corestriction along an open embedding

Let `φ : H → G` be an open embedding of topological groups whose image has finite index, and let
`f : N → M` be a continuous homomorphism from an `H`-module to a `G`-module with
`f (h • n) = φ h • f n`. This file defines the corestriction

`H^i(H, N) → H^i(G, M)`, for `i = 1, 2`,

on explicit continuous cohomology. It transports a class of `H` to the image of `φ` and applies `f`
and the corestriction of that subgroup. Both maps of the pair `(φ, f)` go from `H` to `G`, while for
the pullback along `φ` the map of coefficients goes from `M` to `N`.

The main example is the map `G_L → G_K` of absolute Galois groups of a finite field extension
`L / K`, given by an embedding `Kˢ → Lˢ`. There `G_L` is not a subgroup of `G_K`, and it acts on a
different coefficient module. The results below say that the corestriction does not depend on the
embedding, that it is transitive in towers, and that it satisfies the projection formula.

## Main definitions

* `TauCeti.ContCohomology.explicitCorMap1`, `TauCeti.ContCohomology.explicitCorMap2`: the
  corestriction along an open embedding in degrees one and two.

## Main results

* `TauCeti.ContCohomology.explicitCorMap1_apply`, `TauCeti.ContCohomology.explicitCorMap2_apply`:
  the definition, for any presentation of the image and of the inverse of `φ` on it.
* `TauCeti.ContCohomology.explicitCorMap1_explicitMap1_of_range`,
  `TauCeti.ContCohomology.explicitCorMap2_explicitMap2_of_range`: on a class pulled back from the
  image `U` of `φ`, along a map `f'` of coefficients with `f ∘ f' = id`, it is the corestriction of
  `U`.
* `TauCeti.ContCohomology.explicitCorMap1_explicitMap1`,
  `TauCeti.ContCohomology.explicitCorMap2_explicitMap2`: on a class pulled back from `G`,
  along a map `f'` of coefficients with `f ∘ f' = id`, it is multiplication by the index of the
  image.
* `TauCeti.ContCohomology.explicitMap1_id_explicitCorMap1`,
  `TauCeti.ContCohomology.explicitMap2_id_explicitCorMap2`: naturality in the coefficients `M`.
* `TauCeti.ContCohomology.explicitCorMap1_explicitMap1_id`,
  `TauCeti.ContCohomology.explicitCorMap2_explicitMap2_id`: naturality in the coefficients `N`.
* `TauCeti.ContCohomology.explicitCorMap1_explicitCorMap1`,
  `TauCeti.ContCohomology.explicitCorMap2_explicitCorMap2`: transitivity.
* `TauCeti.ContCohomology.explicitCorMap1_eq_of_conj`,
  `TauCeti.ContCohomology.explicitCorMap2_eq_of_conj`: invariance under conjugation by `G`.
* `TauCeti.ContCohomology.explicitCorMap2_explicitCup11_explicitMap1`: the projection formula
  `cor (res a ⌣ b) = a ⌣ cor b` for classes `a` and `b` of degree one.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., I §5.
-/

public section

noncomputable section

namespace TauCeti.ContCohomology

open Topology

universe uG uH uK uM uN uP

section Defs

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type uH} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {M : Type uM} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]
  {N : Type uN} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
  [DistribMulAction H N] [ContinuousSMul H N]
  (φ : H →ₜ* G) (hφ : IsOpenEmbedding φ) [(φ : H →* G).range.FiniteIndex]
  (f : N →+ M) (hf : Continuous f) (hequiv : ∀ (h : H) (n : N), f (h • n) = φ h • f n)

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [(φ : H →* G).range.FiniteIndex] in
include hφ in
/-- The image of an open embedding is open, stated for the image as a subgroup. -/
private theorem isOpen_coe_range : IsOpen ((φ : H →* G).range : Set G) := by
  simpa using hφ.isOpen_range

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [(φ : H →* G).range.FiniteIndex] in
include hφ in
/-- The inverse of an open embedding `φ` on a subgroup `U` equal to its image. -/
private theorem exists_rangeInv (U : Subgroup G) (hU : (φ : H →* G).range = U) :
    ∃ κ : U →ₜ* H, (∀ u : U, φ (κ u) = u) ∧ Function.Surjective κ := by
  subst hU
  exact ⟨(φ.equivRangeOfIsEmbedding hφ.isEmbedding).symm.toContinuousMonoidHom, by simp,
    (φ.equivRangeOfIsEmbedding hφ.isEmbedding).symm.surjective⟩

/-- **Corestriction in degree two along an open embedding** `φ : H → G` with image of finite index,
and along a map `f : N → M` of coefficients with `f (h • n) = φ h • f n`. -/
def explicitCorMap2 : H2 H N →+ H2 G M :=
  (explicitCor2 G M (φ : H →* G).range (isOpen_coe_range φ hφ)).comp
    (explicitMap2 H N (φ : H →* G).range M
      (φ.equivRangeOfIsEmbedding hφ.isEmbedding).symm.toContinuousMonoidHom f hf
      fun u n ↦ by simp [hequiv, Subgroup.smul_def])

/-- **Corestriction in degree one along an open embedding** `φ : H → G` with image of finite index,
and along a map `f : N → M` of coefficients with `f (h • n) = φ h • f n`. -/
def explicitCorMap1 : H1 H N →+ H1 G M :=
  (explicitCor1 G M (φ : H →* G).range (isOpen_coe_range φ hφ)).comp
    (explicitMap1 H N (φ : H →* G).range M
      (φ.equivRangeOfIsEmbedding hφ.isEmbedding).symm.toContinuousMonoidHom f hf
      fun u n ↦ by simp [hequiv, Subgroup.smul_def])

omit [IsTopologicalGroup H] in
/-- The corestriction along `φ` in degree one is computed by any subgroup `U` equal to the image of
`φ` and any homomorphism `κ : U → H` inverse to `φ`. -/
theorem explicitCorMap1_apply (U : Subgroup G) [U.FiniteIndex] (hU : IsOpen (U : Set G))
    (hrange : (φ : H →* G).range = U) (κ : U →ₜ* H) (hκ : ∀ u : U, φ (κ u) = u) (x : H1 H N) :
    explicitCorMap1 φ hφ f hf hequiv x =
      explicitCor1 G M U hU
        (explicitMap1 H N U M κ f hf (fun u n ↦ by rw [hequiv, hκ, Subgroup.smul_def]) x) := by
  subst hrange
  obtain rfl : (φ.equivRangeOfIsEmbedding hφ.isEmbedding).symm.toContinuousMonoidHom = κ :=
    ContinuousMonoidHom.ext fun u ↦ hφ.injective (by simp [hκ])
  -- this is now the definition, which uses the whole image of `φ`
  rfl

/-- The corestriction along `φ` in degree two is computed by any subgroup `U` equal to the image of
`φ` and any homomorphism `κ : U → H` inverse to `φ`. -/
theorem explicitCorMap2_apply (U : Subgroup G) [U.FiniteIndex] (hU : IsOpen (U : Set G))
    (hrange : (φ : H →* G).range = U) (κ : U →ₜ* H) (hκ : ∀ u : U, φ (κ u) = u) (x : H2 H N) :
    explicitCorMap2 φ hφ f hf hequiv x =
      explicitCor2 G M U hU
        (explicitMap2 H N U M κ f hf (fun u n ↦ by rw [hequiv, hκ, Subgroup.smul_def]) x) := by
  subst hrange
  obtain rfl : (φ.equivRangeOfIsEmbedding hφ.isEmbedding).symm.toContinuousMonoidHom = κ :=
    ContinuousMonoidHom.ext fun u ↦ hφ.injective (by simp [hκ])
  -- this is now the definition, which uses the whole image of `φ`
  rfl

omit [IsTopologicalGroup H] in
/-- Corestriction along an open embedding `φ`, after pullback along the map `φ' : H → U` onto its
image, is the corestriction of `U`, if the coefficient maps `f' : M → N` of the pullback and
`f : N → M` of the corestriction satisfy `f ∘ f' = id`. -/
theorem explicitCorMap1_explicitMap1_of_range (U : Subgroup G) [U.FiniteIndex]
    (hU : IsOpen (U : Set G)) (hrange : (φ : H →* G).range = U) (φ' : H →ₜ* U)
    (hφ' : ∀ h, (φ' h : G) = φ h) (f' : M →+ N) (hf' : Continuous f')
    (hequiv' : ∀ (h : H) (m : M), f' (φ' h • m) = h • f' m) (hff' : ∀ m, f (f' m) = m)
    (x : H1 U M) :
    explicitCorMap1 φ hφ f hf hequiv (explicitMap1 U M H N φ' f' hf' hequiv' x) =
      explicitCor1 G M U hU x := by
  obtain ⟨κ, hκ, -⟩ := exists_rangeInv φ hφ U hrange
  rw [explicitCorMap1_apply φ hφ f hf hequiv U hU hrange κ hκ]
  congr 1
  refine DFunLike.congr_fun ((explicitMap1_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm.trans
    ((explicitMap1_congr_of_eq _ _ _ _ _ _ _ _ ?_ ?_).trans (explicitMap1_id U M))) x
  · ext u
    simp [hφ', hκ]
  · ext m
    simp [hff']

/-- Corestriction along an open embedding `φ`, after pullback along the map `φ' : H → U` onto its
image, is the corestriction of `U`, if the coefficient maps `f' : M → N` of the pullback and
`f : N → M` of the corestriction satisfy `f ∘ f' = id`. -/
theorem explicitCorMap2_explicitMap2_of_range (U : Subgroup G) [U.FiniteIndex]
    (hU : IsOpen (U : Set G)) (hrange : (φ : H →* G).range = U) (φ' : H →ₜ* U)
    (hφ' : ∀ h, (φ' h : G) = φ h) (f' : M →+ N) (hf' : Continuous f')
    (hequiv' : ∀ (h : H) (m : M), f' (φ' h • m) = h • f' m) (hff' : ∀ m, f (f' m) = m)
    (x : H2 U M) :
    explicitCorMap2 φ hφ f hf hequiv (explicitMap2 U M H N φ' f' hf' hequiv' x) =
      explicitCor2 G M U hU x := by
  obtain ⟨κ, hκ, -⟩ := exists_rangeInv φ hφ U hrange
  rw [explicitCorMap2_apply φ hφ f hf hequiv U hU hrange κ hκ]
  congr 1
  refine DFunLike.congr_fun ((explicitMap2_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm.trans
    ((explicitMap2_congr_of_eq _ _ _ _ _ _ _ _ ?_ ?_).trans (explicitMap2_id U M))) x
  · ext u
    simp [hφ', hκ]
  · ext m
    simp [hff']

omit [IsTopologicalGroup H] in
/-- **Corestriction along an open embedding, after restriction along it, is multiplication by the
index** of the image, in degree one, if the coefficient maps `f' : M → N` of the restriction and
`f : N → M` of the corestriction satisfy `f ∘ f' = id`. -/
theorem explicitCorMap1_explicitMap1 (f' : M →+ N) (hf' : Continuous f')
    (hequiv' : ∀ (h : H) (m : M), f' (φ h • m) = h • f' m) (hff' : ∀ m, f (f' m) = m)
    (x : H1 G M) :
    explicitCorMap1 φ hφ f hf hequiv (explicitMap1 G M H N φ f' hf' hequiv' x) =
      (φ : H →* G).range.index • x := by
  let φ' : H →ₜ* (φ : H →* G).range :=
    ⟨(φ : H →* G).rangeRestrict, φ.continuous.subtype_mk _⟩
  have hφ' (h : H) : (φ' h : G) = φ h := rfl
  rw [← explicitCor1_comp_res1 G M _ (isOpen_coe_range φ hφ),
    ← explicitCorMap1_explicitMap1_of_range φ hφ f hf hequiv _ _ rfl φ' hφ' f' hf'
      (fun h m ↦ by rw [Subgroup.smul_def, hφ', hequiv']) hff',
    explicitRes1_eq_explicitMap1]
  congr 1
  refine DFunLike.congr_fun ((explicitMap1_congr_of_eq _ _ _ _ _ _ _ _ ?_ ?_).trans
    (explicitMap1_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _)) x
  · ext h
    exact (hφ' h).symm
  · ext m
    simp

/-- **Corestriction along an open embedding, after restriction along it, is multiplication by the
index** of the image, in degree two, if the coefficient maps `f' : M → N` of the restriction and
`f : N → M` of the corestriction satisfy `f ∘ f' = id`. -/
theorem explicitCorMap2_explicitMap2 (f' : M →+ N) (hf' : Continuous f')
    (hequiv' : ∀ (h : H) (m : M), f' (φ h • m) = h • f' m) (hff' : ∀ m, f (f' m) = m)
    (x : H2 G M) :
    explicitCorMap2 φ hφ f hf hequiv (explicitMap2 G M H N φ f' hf' hequiv' x) =
      (φ : H →* G).range.index • x := by
  let φ' : H →ₜ* (φ : H →* G).range :=
    ⟨(φ : H →* G).rangeRestrict, φ.continuous.subtype_mk _⟩
  have hφ' (h : H) : (φ' h : G) = φ h := rfl
  rw [← explicitCor2_comp_res2 G M _ (isOpen_coe_range φ hφ),
    ← explicitCorMap2_explicitMap2_of_range φ hφ f hf hequiv _ _ rfl φ' hφ' f' hf'
      (fun h m ↦ by rw [Subgroup.smul_def, hφ', hequiv']) hff',
    explicitRes2_eq_explicitMap2]
  congr 1
  refine DFunLike.congr_fun ((explicitMap2_congr_of_eq _ _ _ _ _ _ _ _ ?_ ?_).trans
    (explicitMap2_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _)) x
  · ext h
    exact (hφ' h).symm
  · ext m
    simp

omit [IsTopologicalGroup H] in
/-- **Corestriction along an open embedding is natural in the coefficients**, in degree one: a
`G`-equivariant map `p : M → M'` applied after the corestriction along `(φ, f)` gives the
corestriction along `(φ, p ∘ f)`. -/
theorem explicitMap1_id_explicitCorMap1 {M' : Type*} [AddCommGroup M'] [TopologicalSpace M']
    [IsTopologicalAddGroup M'] [DistribMulAction G M'] [ContinuousSMul G M'] (p : M →+ M')
    (hp : Continuous p) (hequivp : ∀ (g : G) (m : M), p (g • m) = g • p m) (x : H1 H N) :
    explicitMap1 G M G M' (ContinuousMonoidHom.id G) p hp (fun g m ↦ by simpa using hequivp g m)
        (explicitCorMap1 φ hφ f hf hequiv x) =
      explicitCorMap1 φ hφ (p.comp f) (hp.comp hf) (fun h n ↦ by simp [hequiv, hequivp]) x := by
  obtain ⟨κ, hκ, -⟩ := exists_rangeInv φ hφ _ rfl
  have hU := isOpen_coe_range φ hφ
  rw [explicitCorMap1_apply φ hφ f hf hequiv _ hU rfl κ hκ,
    explicitCorMap1_apply φ hφ (p.comp f) _ _ _ hU rfl κ hκ,
    ← explicitCor1_explicitMap1_id G M _ hU p hp hequivp]
  congr 1
  exact (DFunLike.congr_fun (explicitMap1_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _) x).symm

/-- **Corestriction along an open embedding is natural in the coefficients**, in degree two: a
`G`-equivariant map `p : M → M'` applied after the corestriction along `(φ, f)` gives the
corestriction along `(φ, p ∘ f)`. -/
theorem explicitMap2_id_explicitCorMap2 {M' : Type*} [AddCommGroup M'] [TopologicalSpace M']
    [IsTopologicalAddGroup M'] [DistribMulAction G M'] [ContinuousSMul G M'] (p : M →+ M')
    (hp : Continuous p) (hequivp : ∀ (g : G) (m : M), p (g • m) = g • p m) (x : H2 H N) :
    explicitMap2 G M G M' (ContinuousMonoidHom.id G) p hp (fun g m ↦ by simpa using hequivp g m)
        (explicitCorMap2 φ hφ f hf hequiv x) =
      explicitCorMap2 φ hφ (p.comp f) (hp.comp hf) (fun h n ↦ by simp [hequiv, hequivp]) x := by
  obtain ⟨κ, hκ, -⟩ := exists_rangeInv φ hφ _ rfl
  have hU := isOpen_coe_range φ hφ
  rw [explicitCorMap2_apply φ hφ f hf hequiv _ hU rfl κ hκ,
    explicitCorMap2_apply φ hφ (p.comp f) _ _ _ hU rfl κ hκ,
    ← explicitCor2_explicitMap2_id G M _ hU p hp hequivp]
  congr 1
  exact (DFunLike.congr_fun (explicitMap2_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _) x).symm

omit [IsTopologicalGroup H] in
/-- Corestriction along `(φ, f)` after an `H`-equivariant map `p : N' → N` of coefficients is the
corestriction along `(φ, f ∘ p)`, in degree one. -/
theorem explicitCorMap1_explicitMap1_id {N' : Type*} [AddCommGroup N'] [TopologicalSpace N']
    [IsTopologicalAddGroup N'] [DistribMulAction H N'] [ContinuousSMul H N'] (p : N' →+ N)
    (hp : Continuous p) (hequivp : ∀ (h : H) (n : N'), p (h • n) = h • p n) (x : H1 H N') :
    explicitCorMap1 φ hφ f hf hequiv (explicitMap1 H N' H N (ContinuousMonoidHom.id H) p hp
        (fun h n ↦ by simpa using hequivp h n) x) =
      explicitCorMap1 φ hφ (f.comp p) (hf.comp hp) (fun h n ↦ by simp [hequiv, hequivp]) x := by
  obtain ⟨κ, hκ, -⟩ := exists_rangeInv φ hφ _ rfl
  have hU := isOpen_coe_range φ hφ
  rw [explicitCorMap1_apply φ hφ f hf hequiv _ hU rfl κ hκ,
    explicitCorMap1_apply φ hφ (f.comp p) _ _ _ hU rfl κ hκ]
  congr 1
  exact (DFunLike.congr_fun (explicitMap1_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _) x).symm

/-- Corestriction along `(φ, f)` after an `H`-equivariant map `p : N' → N` of coefficients is the
corestriction along `(φ, f ∘ p)`, in degree two. -/
theorem explicitCorMap2_explicitMap2_id {N' : Type*} [AddCommGroup N'] [TopologicalSpace N']
    [IsTopologicalAddGroup N'] [DistribMulAction H N'] [ContinuousSMul H N'] (p : N' →+ N)
    (hp : Continuous p) (hequivp : ∀ (h : H) (n : N'), p (h • n) = h • p n) (x : H2 H N') :
    explicitCorMap2 φ hφ f hf hequiv (explicitMap2 H N' H N (ContinuousMonoidHom.id H) p hp
        (fun h n ↦ by simpa using hequivp h n) x) =
      explicitCorMap2 φ hφ (f.comp p) (hf.comp hp) (fun h n ↦ by simp [hequiv, hequivp]) x := by
  obtain ⟨κ, hκ, -⟩ := exists_rangeInv φ hφ _ rfl
  have hU := isOpen_coe_range φ hφ
  rw [explicitCorMap2_apply φ hφ f hf hequiv _ hU rfl κ hκ,
    explicitCorMap2_apply φ hφ (f.comp p) _ _ _ hU rfl κ hκ]
  congr 1
  exact (DFunLike.congr_fun (explicitMap2_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _) x).symm

end Defs

section Transitivity

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type uH} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {K : Type uK} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  {M : Type uM} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]
  {N : Type uN} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
  [DistribMulAction H N] [ContinuousSMul H N]
  {P : Type uP} [AddCommGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P]
  [DistribMulAction K P] [ContinuousSMul K P]
  (φ : H →ₜ* G) (hφ : IsOpenEmbedding φ) [(φ : H →* G).range.FiniteIndex]
  (f : N →+ M) (hf : Continuous f) (hequiv : ∀ (h : H) (n : N), f (h • n) = φ h • f n)
  (ψ : K →ₜ* H) (hψ : IsOpenEmbedding ψ) [(ψ : K →* H).range.FiniteIndex]
  (g : P →+ N) (hg : Continuous g) (hequivg : ∀ (k : K) (p : P), g (k • p) = ψ k • g p)

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup K]
  [(φ : H →* G).range.FiniteIndex] [(ψ : K →* H).range.FiniteIndex] in
include hφ hψ in
/-- The subgroups and maps which compute the corestrictions along open embeddings `K → H → G` and
along their composite `χ`. Here `U` and `W` are the images of `φ` and `χ` in `G`, and `V` is the
image of `ψ` in `H`; `ρ`, `σ` and `τ` are the inverses on them, and `κ : W → V` and the bijection
`U ⧸ W ≃ H ⧸ V` are induced by `ρ`. -/
private theorem exists_ranges_comp (χ : K →ₜ* G) (hχ : IsOpenEmbedding χ)
    (hχφ : ∀ k, χ k = φ (ψ k)) (U W : Subgroup G) (V : Subgroup H) (hU : (φ : H →* G).range = U)
    (hV : (ψ : K →* H).range = V) (hW : (χ : K →* G).range = W) :
    ∃ (hWU : W ≤ U) (ρ : U →ₜ* H) (σ : V →ₜ* K) (τ : W →ₜ* K) (κ : W.subgroupOf U →ₜ* V)
      (e : U ⧸ W.subgroupOf U ≃ H ⧸ V),
      (∀ u, φ (ρ u) = u) ∧ (∀ v, ψ (σ v) = v) ∧ (∀ w, χ (τ w) = w) ∧
      (∀ w, (κ w : H) = ρ w) ∧ (∀ u : U, e u = (ρ u : H ⧸ V)) ∧
      ∀ w, σ (κ w) = τ (Subgroup.subgroupOfContinuousMulEquivOfLe hWU w) := by
  obtain ⟨ρ, hρ, hρs⟩ := exists_rangeInv φ hφ U hU
  obtain ⟨σ, hσ, -⟩ := exists_rangeInv ψ hψ V hV
  obtain ⟨τ, hτ, -⟩ := exists_rangeInv χ hχ W hW
  have hWU : W ≤ U := by
    subst hU hW
    rintro _ ⟨k, rfl⟩
    exact ⟨ψ k, (hχφ k).symm⟩
  have hker : (ρ : U →* H).ker ≤ W.subgroupOf U := fun u hu ↦ by
    have hρu : ρ u = 1 := by simpa using hu
    have : (u : G) = 1 := by rw [← hρ, hρu, map_one]
    exact Subgroup.mem_subgroupOf.2 (this ▸ W.one_mem)
  have hmap : (W.subgroupOf U).map (ρ : U →* H) = V := by
    subst hV hW
    ext h
    constructor
    · rintro ⟨u, ⟨k, hk⟩, rfl⟩
      exact ⟨k, hφ.injective ((hχφ k).symm.trans (hk.trans (hρ u).symm))⟩
    · rintro ⟨k, rfl⟩
      obtain ⟨u, hu⟩ := hρs (ψ k)
      exact ⟨u, ⟨k, (hχφ k).trans (hu ▸ hρ u)⟩, hu⟩
  have hκ (w : W.subgroupOf U) : ρ w ∈ V := hmap ▸ ⟨w, w.property, rfl⟩
  let κ : W.subgroupOf U →ₜ* V :=
    ⟨((ρ : U →* H).comp (W.subgroupOf U).subtype).codRestrict V hκ,
      (ρ.continuous.comp continuous_subtypeVal).subtype_mk hκ⟩
  have hκ' (w : W.subgroupOf U) : (κ w : H) = ρ w := rfl
  exact ⟨hWU, ρ, σ, τ, κ, QuotientGroup.congrOfSurjectiveOfKerLe (ρ : U →* H) hρs hker hmap,
    hρ, hσ, hτ, hκ', QuotientGroup.congrOfSurjectiveOfKerLe_mk _ hρs hker hmap,
    fun w ↦ hχ.injective (by simp [hχφ (σ _), hσ, hκ', hρ, hτ])⟩

omit [IsTopologicalGroup K] in
/-- **Transitivity of corestriction along open embeddings** `K → H → G`, in degree one. The
composite `χ` and its map `q` of coefficients are given together with their values. -/
theorem explicitCorMap1_explicitCorMap1 (χ : K →ₜ* G) (hχ : IsOpenEmbedding χ)
    [(χ : K →* G).range.FiniteIndex] (hχφ : ∀ k, χ k = φ (ψ k))
    (q : P →+ M) (hq : Continuous q) (hequivq : ∀ (k : K) (p : P), q (k • p) = χ k • q p)
    (hqf : ∀ p, q p = f (g p)) (x : H1 K P) :
    explicitCorMap1 φ hφ f hf hequiv (explicitCorMap1 ψ hψ g hg hequivg x) =
      explicitCorMap1 χ hχ q hq hequivq x := by
  obtain ⟨hWU, ρ, σ, τ, κ, e, hρ, hσ, hτ, hκ, he, hστ⟩ :=
    exists_ranges_comp φ hφ ψ hψ χ hχ hχφ _ _ _ rfl rfl rfl
  have hU := isOpen_coe_range φ hφ
  have hW := isOpen_coe_range χ hχ
  rw [explicitCorMap1_apply φ hφ f hf hequiv _ hU rfl ρ hρ,
    explicitCorMap1_apply ψ hψ g hg hequivg _ (isOpen_coe_range ψ hψ) rfl σ hσ,
    explicitCor1_pullback _ _ ρ κ hκ e he _ _ _ _ (Subgroup.subgroupOf_isOpen _ _ hW),
    explicitCorMap1_apply χ hχ q hq hequivq _ hW rfl τ hτ,
    explicitCor1_trans G M _ _ hWU hU, AddMonoidHom.comp_apply, explicitCor1Le_apply]
  congr 2
  refine explicitMap1_explicitMap1_of_comp_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ x
  · ext w
    simp [hστ]
  · ext p
    simp [hqf]

/-- **Transitivity of corestriction along open embeddings** `K → H → G`, in degree two. The
composite `χ` and its map `q` of coefficients are given together with their values. -/
theorem explicitCorMap2_explicitCorMap2 (χ : K →ₜ* G) (hχ : IsOpenEmbedding χ)
    [(χ : K →* G).range.FiniteIndex] (hχφ : ∀ k, χ k = φ (ψ k))
    (q : P →+ M) (hq : Continuous q) (hequivq : ∀ (k : K) (p : P), q (k • p) = χ k • q p)
    (hqf : ∀ p, q p = f (g p)) (x : H2 K P) :
    explicitCorMap2 φ hφ f hf hequiv (explicitCorMap2 ψ hψ g hg hequivg x) =
      explicitCorMap2 χ hχ q hq hequivq x := by
  obtain ⟨hWU, ρ, σ, τ, κ, e, hρ, hσ, hτ, hκ, he, hστ⟩ :=
    exists_ranges_comp φ hφ ψ hψ χ hχ hχφ _ _ _ rfl rfl rfl
  have hU := isOpen_coe_range φ hφ
  have hW := isOpen_coe_range χ hχ
  rw [explicitCorMap2_apply φ hφ f hf hequiv _ hU rfl ρ hρ,
    explicitCorMap2_apply ψ hψ g hg hequivg _ (isOpen_coe_range ψ hψ) rfl σ hσ,
    explicitCor2_pullback _ _ ρ κ hκ e he _ _ _ _ (Subgroup.subgroupOf_isOpen _ _ hW),
    explicitCorMap2_apply χ hχ q hq hequivq _ hW rfl τ hτ,
    explicitCor2_trans G M _ _ hWU hU, AddMonoidHom.comp_apply, explicitCor2Le_apply]
  congr 2
  refine DFunLike.congr_fun ((explicitMap2_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm.trans <|
    (explicitMap2_congr_of_eq _ _ _ _ _ _ _ _ ?_ ?_).trans <|
      explicitMap2_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _) x
  · ext w
    simp [hστ]
  · ext p
    simp [hqf]

end Transitivity

section Conjugation

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type uH} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {M : Type uM} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]
  {N : Type uN} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
  [DistribMulAction H N] [ContinuousSMul H N]
  (φ : H →ₜ* G) (hφ : IsOpenEmbedding φ) [(φ : H →* G).range.FiniteIndex]
  (f : N →+ M) (hf : Continuous f) (hequiv : ∀ (h : H) (n : N), f (h • n) = φ h • f n)
  (ψ : H →ₜ* G) (hψ : IsOpenEmbedding ψ) [(ψ : H →* G).range.FiniteIndex]
  (q : N →+ M) (hq : Continuous q) (hequivq : ∀ (h : H) (n : N), q (h • n) = ψ h • q n)

omit [IsTopologicalAddGroup M] in
/-- Conjugation by `g` as an open embedding `c : G → G`, with the actions `s` of `g` and `t` of
`g⁻¹` on the coefficients. -/
private theorem exists_inner (g : G) : ∃ (c : G →ₜ* G) (s t : M →+ M),
    (∀ x, c x = g * x * g⁻¹) ∧ (∀ m, s m = g • m) ∧ (∀ m, t m = g⁻¹ • m) ∧
    IsOpenEmbedding c ∧ (c : G →* G).range = ⊤ ∧ Continuous s ∧ Continuous t ∧
    (∀ x m, s (x • m) = c x • s m) ∧ ∀ x m, t (c x • m) = x • t m :=
  ⟨(ContinuousAut.conj g).toContinuousMonoidHom, DistribSMul.toAddMonoidHom M g,
    DistribSMul.toAddMonoidHom M g⁻¹, ContinuousAut.conj_apply g, fun _ ↦ rfl, fun _ ↦ rfl,
    (ContinuousAut.conj g).toHomeomorph.isOpenEmbedding,
    MonoidHom.range_eq_top.2 (ContinuousAut.conj g).surjective, continuous_const_smul g,
    continuous_const_smul g⁻¹, fun x m ↦ by simp [smul_smul],
    fun x m ↦ by simp [smul_smul, mul_assoc]⟩

omit [IsTopologicalGroup H] in
/-- **Corestriction does not change when the open embedding is conjugated**, in degree one: the
pairs `(φ, f)` and `(ψ, q)` with `ψ h = g φ(h) g⁻¹` and `q n = g • f n` have the same
corestriction. -/
theorem explicitCorMap1_eq_of_conj (g : G) (hconj : ∀ h, ψ h = g * φ h * g⁻¹)
    (hqf : ∀ n, q n = g • f n) :
    explicitCorMap1 ψ hψ q hq hequivq = explicitCorMap1 φ hφ f hf hequiv := by
  obtain ⟨c, s, t, hc, hs, ht, hco, hrange, hsc, htc, hequivs, hequivt⟩ := exists_inner (M := M) g
  have : (c : G →* G).range.FiniteIndex := hrange ▸ inferInstance
  refine AddMonoidHom.ext fun x ↦ ?_
  rw [← explicitCorMap1_explicitCorMap1 c hco s hsc hequivs φ hφ f hf hequiv ψ hψ
    (by simp [hc, hconj]) q hq hequivq (by simp [hqf, hs])]
  -- the pullback along `c` is the identity, and `c` is surjective
  generalize explicitCorMap1 φ hφ f hf hequiv x = y
  have hy : explicitMap1 G M G M c t htc hequivt y = y := by
    rw [explicitMap1_eq_of_conj G M G M (ContinuousMonoidHom.id G) c (.id M) t
      continuous_id (by simp) g⁻¹ (by simp [hc]) (by simp [ht]), explicitMap1_id G M,
      AddMonoidHom.id_apply]
  conv_lhs => rw [← hy]
  rw [explicitCorMap1_explicitMap1 _ _ _ _ _ _ _ _ (by simp [hs, ht]), hrange,
    Subgroup.index_top, one_smul]

/-- **Corestriction does not change when the open embedding is conjugated**, in degree two: the
pairs `(φ, f)` and `(ψ, q)` with `ψ h = g φ(h) g⁻¹` and `q n = g • f n` have the same
corestriction. -/
theorem explicitCorMap2_eq_of_conj (g : G) (hconj : ∀ h, ψ h = g * φ h * g⁻¹)
    (hqf : ∀ n, q n = g • f n) :
    explicitCorMap2 ψ hψ q hq hequivq = explicitCorMap2 φ hφ f hf hequiv := by
  obtain ⟨c, s, t, hc, hs, ht, hco, hrange, hsc, htc, hequivs, hequivt⟩ := exists_inner (M := M) g
  have : (c : G →* G).range.FiniteIndex := hrange ▸ inferInstance
  refine AddMonoidHom.ext fun x ↦ ?_
  rw [← explicitCorMap2_explicitCorMap2 c hco s hsc hequivs φ hφ f hf hequiv ψ hψ
    (by simp [hc, hconj]) q hq hequivq (by simp [hqf, hs])]
  -- the pullback along `c` is the identity, and `c` is surjective
  generalize explicitCorMap2 φ hφ f hf hequiv x = y
  have hy : explicitMap2 G M G M c t htc hequivt y = y := by
    rw [explicitMap2_eq_of_conj G M G M (ContinuousMonoidHom.id G) c (.id M) t
      continuous_id htc (by simp) hequivt g⁻¹ (by simp [hc]) (by simp [ht]), explicitMap2_id G M,
      AddMonoidHom.id_apply]
  conv_lhs => rw [← hy]
  rw [explicitCorMap2_explicitMap2 _ _ _ _ _ _ _ _ (by simp [hs, ht]), hrange,
    Subgroup.index_top, one_smul]

end Conjugation

section ProjectionFormula

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]
  {N : Type*} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
  [DistribMulAction G N] [ContinuousSMul G N]
  {P : Type*} [AddCommGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P]
  [DistribMulAction G P] [ContinuousSMul G P]
  (μ : M →+ N →+ P) (hμ : Continuous fun p : M × N ↦ μ p.1 p.2)
  (hequiv : ∀ (g : G) (m : M) (n : N), μ (g • m) (g • n) = g • μ m n)
  {H : Type uH} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {M' : Type*} [AddCommGroup M'] [TopologicalSpace M'] [IsTopologicalAddGroup M']
  [DistribMulAction H M'] [ContinuousSMul H M']
  {N' : Type*} [AddCommGroup N'] [TopologicalSpace N'] [IsTopologicalAddGroup N']
  [DistribMulAction H N'] [ContinuousSMul H N']
  {P' : Type*} [AddCommGroup P'] [TopologicalSpace P'] [IsTopologicalAddGroup P']
  [DistribMulAction H P'] [ContinuousSMul H P']
  (μ' : M' →+ N' →+ P') (hμ' : Continuous fun p : M' × N' ↦ μ' p.1 p.2)
  (hequiv' : ∀ (h : H) (m : M') (n : N'), μ' (h • m) (h • n) = h • μ' m n)
  (φ : H →ₜ* G) (hφ : IsOpenEmbedding φ) [(φ : H →* G).range.FiniteIndex]
  (r : M →+ M') (hr : Continuous r) (hequivr : ∀ (h : H) (m : M), r (φ h • m) = h • r m)
  (f : N' →+ N) (hf : Continuous f) (hequivf : ∀ (h : H) (n : N'), f (h • n) = φ h • f n)
  (q : P' →+ P) (hq : Continuous q) (hequivq : ∀ (h : H) (p : P'), q (h • p) = φ h • q p)
  (hpair : ∀ (m : M) (n : N'), q (μ' (r m) n) = μ m (f n))

include hpair in
/-- **The projection formula along an open embedding** `φ : H → G` in bidegree `(1, 1)`:
`cor (res a ⌣ b) = a ⌣ cor b`. The restriction uses `r : M → M'`, and the corestrictions use
`f : N' → N` and `q : P' → P`; these are compatible with the pairings by
`q (μ' (r m) n) = μ m (f n)`. -/
theorem explicitCorMap2_explicitCup11_explicitMap1 (a : H1 G M) (b : H1 H N') :
    explicitCorMap2 φ hφ q hq hequivq
        (explicitCup11 H M' N' P' μ' hμ' hequiv' (explicitMap1 G M H M' φ r hr hequivr a) b) =
      explicitCup11 G M N P μ hμ hequiv a (explicitCorMap1 φ hφ f hf hequivf b) := by
  obtain ⟨ρ, hρ, -⟩ := exists_rangeInv φ hφ _ rfl
  have hU := isOpen_coe_range φ hφ
  rw [explicitCorMap2_apply φ hφ q hq hequivq _ hU rfl ρ hρ,
    explicitCorMap1_apply φ hφ f hf hequivf _ hU rfl ρ hρ, ← explicitCup_projection11]
  congr 1
  induction a using QuotientAddGroup.induction_on with
  | _ x =>
    induction b using QuotientAddGroup.induction_on with
    | _ y =>
      simp only [explicitCup11_mk, explicitMap1_mk, explicitMap2_mk, explicitRes1_mk]
      refine congrArg _ (Subtype.ext ?_)
      ext ⟨u, v⟩
      simp [hpair, hequivf, hρ, Subgroup.smul_def]

end ProjectionFormula

end TauCeti.ContCohomology
