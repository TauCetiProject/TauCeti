/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Product.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.Conjugation.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Pullback
import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Transitivity
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Naturality
import TauCeti.RepresentationTheory.Homological.ContCohomology.ProjectionFormula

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
  image `U` of `φ`, it is the corestriction of `U`.
* `TauCeti.ContCohomology.explicitCorMap2_explicitMap2`: on a class pulled back from `G`, it is
  multiplication by the index of the image.
* `TauCeti.ContCohomology.explicitCorMap2_explicitCorMap2`: transitivity.
* `TauCeti.ContCohomology.explicitCorMap2_eq_of_conj`: invariance under conjugation by `G`.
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

/-- The inverse of an open embedding of groups, on its image. -/
private def rangeInv : (φ : H →* G).range →ₜ* H :=
  (φ.equivRangeOfIsEmbedding hφ.isEmbedding).symm.toContinuousMonoidHom

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [(φ : H →* G).range.FiniteIndex] in
/-- `φ` inverts `rangeInv`. -/
private theorem apply_rangeInv (u : (φ : H →* G).range) : φ (rangeInv φ hφ u) = u := by
  have := φ.equivRangeOfIsEmbedding_apply hφ.isEmbedding (rangeInv φ hφ u)
  rw [rangeInv] at this ⊢
  simpa using (congrArg Subtype.val this).symm

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [(φ : H →* G).range.FiniteIndex] in
include hφ in
/-- The image of an open embedding is open, stated for the image as a subgroup. -/
private theorem isOpen_coe_range : IsOpen ((φ : H →* G).range : Set G) := by
  simpa using hφ.isOpen_range

/-- **Corestriction in degree two along an open embedding** `φ : H → G` with image of finite index,
and along a map `f : N → M` of coefficients with `f (h • n) = φ h • f n`. -/
def explicitCorMap2 : H2 H N →+ H2 G M :=
  (explicitCor2 G M (φ : H →* G).range (isOpen_coe_range φ hφ)).comp
    (explicitMap2 H N (φ : H →* G).range M (rangeInv φ hφ) f hf fun u n ↦ by
      rw [hequiv, apply_rangeInv, Subgroup.smul_def])

/-- **Corestriction in degree one along an open embedding** `φ : H → G` with image of finite index,
and along a map `f : N → M` of coefficients with `f (h • n) = φ h • f n`. -/
def explicitCorMap1 : H1 H N →+ H1 G M :=
  (explicitCor1 G M (φ : H →* G).range (isOpen_coe_range φ hφ)).comp
    (explicitMap1 H N (φ : H →* G).range M (rangeInv φ hφ) f hf fun u n ↦ by
      rw [hequiv, apply_rangeInv, Subgroup.smul_def])

omit [IsTopologicalGroup H] in
/-- The corestriction along `φ` in degree one is computed by any subgroup `U` equal to the image of
`φ` and any homomorphism `κ : U → H` inverse to `φ`. -/
theorem explicitCorMap1_apply (U : Subgroup G) [U.FiniteIndex] (hU : IsOpen (U : Set G))
    (hrange : (φ : H →* G).range = U) (κ : U →ₜ* H) (hκ : ∀ u : U, φ (κ u) = u) (x : H1 H N) :
    explicitCorMap1 φ hφ f hf hequiv x =
      explicitCor1 G M U hU
        (explicitMap1 H N U M κ f hf (fun u n ↦ by rw [hequiv, hκ, Subgroup.smul_def]) x) := by
  subst hrange
  have h : rangeInv φ hφ = κ := by
    ext u
    exact hφ.injective ((apply_rangeInv φ hφ u).trans (hκ u).symm)
  subst h
  -- the definition uses the whole image of `φ` and `rangeInv φ hφ`
  rfl

/-- The corestriction along `φ` in degree two is computed by any subgroup `U` equal to the image of
`φ` and any homomorphism `κ : U → H` inverse to `φ`. -/
theorem explicitCorMap2_apply (U : Subgroup G) [U.FiniteIndex] (hU : IsOpen (U : Set G))
    (hrange : (φ : H →* G).range = U) (κ : U →ₜ* H) (hκ : ∀ u : U, φ (κ u) = u) (x : H2 H N) :
    explicitCorMap2 φ hφ f hf hequiv x =
      explicitCor2 G M U hU
        (explicitMap2 H N U M κ f hf (fun u n ↦ by rw [hequiv, hκ, Subgroup.smul_def]) x) := by
  subst hrange
  have h : rangeInv φ hφ = κ := by
    ext u
    exact hφ.injective ((apply_rangeInv φ hφ u).trans (hκ u).symm)
  subst h
  -- the definition uses the whole image of `φ` and `rangeInv φ hφ`
  rfl

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [(φ : H →* G).range.FiniteIndex] in
include hφ in
/-- The image of an open embedding `φ`, as an open subgroup, with the inverse of `φ` on it. -/
private theorem exists_rangeInv :
    ∃ U : Subgroup G, IsOpen (U : Set G) ∧ (φ : H →* G).range = U ∧
      ∃ κ : U →ₜ* H, (∀ u : U, φ (κ u) = u) ∧ Function.Surjective κ :=
  ⟨_, isOpen_coe_range φ hφ, rfl, rangeInv φ hφ, apply_rangeInv φ hφ,
    (φ.equivRangeOfIsEmbedding hφ.isEmbedding).symm.surjective⟩

omit [IsTopologicalGroup H] in
/-- Corestriction along an open embedding `φ`, after pullback along the map `φ' : H → U` onto its
image, is the corestriction of `U`. -/
theorem explicitCorMap1_explicitMap1_of_range (U : Subgroup G) [U.FiniteIndex]
    (hU : IsOpen (U : Set G)) (hrange : (φ : H →* G).range = U) (φ' : H →ₜ* U)
    (hφ' : ∀ h, (φ' h : G) = φ h) (f' : M →+ N) (hf' : Continuous f')
    (hequiv' : ∀ (h : H) (m : M), f' (φ' h • m) = h • f' m) (hff' : ∀ m, f (f' m) = m)
    (x : H1 U M) :
    explicitCorMap1 φ hφ f hf hequiv (explicitMap1 U M H N φ' f' hf' hequiv' x) =
      explicitCor1 G M U hU x := by
  let κ : U →ₜ* H := (rangeInv φ hφ).comp
    ⟨Subgroup.inclusion hrange.ge, continuous_inclusion hrange.ge⟩
  have hκ (u : U) : φ (κ u) = u := apply_rangeInv φ hφ _
  rw [explicitCorMap1_apply φ hφ f hf hequiv U hU hrange κ hκ]
  congr 1
  refine DFunLike.congr_fun ((explicitMap1_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm.trans
    ((explicitMap1_congr_of_eq _ _ _ _ _ _ _ _ ?_ ?_).trans (explicitMap1_id U M))) x
  · ext u
    simp [hφ', hκ]
  · ext m
    simp [hff']

/-- Corestriction along an open embedding `φ`, after pullback along the map `φ' : H → U` onto its
image, is the corestriction of `U`. -/
theorem explicitCorMap2_explicitMap2_of_range (U : Subgroup G) [U.FiniteIndex]
    (hU : IsOpen (U : Set G)) (hrange : (φ : H →* G).range = U) (φ' : H →ₜ* U)
    (hφ' : ∀ h, (φ' h : G) = φ h) (f' : M →+ N) (hf' : Continuous f')
    (hequiv' : ∀ (h : H) (m : M), f' (φ' h • m) = h • f' m) (hff' : ∀ m, f (f' m) = m)
    (x : H2 U M) :
    explicitCorMap2 φ hφ f hf hequiv (explicitMap2 U M H N φ' f' hf' hequiv' x) =
      explicitCor2 G M U hU x := by
  let κ : U →ₜ* H := (rangeInv φ hφ).comp
    ⟨Subgroup.inclusion hrange.ge, continuous_inclusion hrange.ge⟩
  have hκ (u : U) : φ (κ u) = u := apply_rangeInv φ hφ _
  rw [explicitCorMap2_apply φ hφ f hf hequiv U hU hrange κ hκ]
  congr 1
  refine DFunLike.congr_fun ((explicitMap2_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm.trans
    ((explicitMap2_congr_of_eq _ _ _ _ _ _ _ _ ?_ ?_).trans (explicitMap2_id U M))) x
  · ext u
    simp [hφ', hκ]
  · ext m
    simp [hff']

/-- **Corestriction along an open embedding, after restriction along it, is multiplication by the
index** of the image. -/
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

/-- **Transitivity of corestriction along open embeddings** `K → H → G`. The composite `χ` and its
map `q` of coefficients are given together with their values. -/
theorem explicitCorMap2_explicitCorMap2 (χ : K →ₜ* G) (hχ : IsOpenEmbedding χ)
    [(χ : K →* G).range.FiniteIndex] (hχφ : ∀ k, χ k = φ (ψ k))
    (q : P →+ M) (hq : Continuous q) (hequivq : ∀ (k : K) (p : P), q (k • p) = χ k • q p)
    (hqf : ∀ p, q p = f (g p)) (x : H2 K P) :
    explicitCorMap2 φ hφ f hf hequiv (explicitCorMap2 ψ hψ g hg hequivg x) =
      explicitCorMap2 χ hχ q hq hequivq x := by
  obtain ⟨U, hUo, hU, ρ, hρ, hρs⟩ := exists_rangeInv φ hφ
  obtain ⟨V, hVo, hV, σ, hσ, hσs⟩ := exists_rangeInv ψ hψ
  obtain ⟨W, hWo, hW, τ, hτ, -⟩ := exists_rangeInv χ hχ
  have hUf : U.FiniteIndex := hU ▸ inferInstance
  have hVf : V.FiniteIndex := hV ▸ inferInstance
  have hWf : W.FiniteIndex := hW ▸ inferInstance
  have hWU : W ≤ U := by
    subst hU hW
    rintro _ ⟨k, rfl⟩
    exact ⟨ψ k, (hχφ k).symm⟩
  have hker : (ρ : U →* H).ker ≤ W.subgroupOf U := fun u hu ↦ by
    have : (u : G) = 1 := by rw [← hρ, show ρ u = 1 from hu, map_one]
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
  rw [explicitCorMap2_apply φ hφ f hf hequiv U hUo hU ρ hρ,
    explicitCorMap2_apply ψ hψ g hg hequivg V hVo hV σ hσ,
    explicitCor2_pullback V (W.subgroupOf U) ρ κ hκ'
      (QuotientGroup.congrOfSurjectiveOfKerLe (ρ : U →* H) hρs hker hmap)
      (QuotientGroup.congrOfSurjectiveOfKerLe_mk _ hρs hker hmap) _ _ _ _
      (Subgroup.subgroupOf_isOpen U W hWo),
    explicitCorMap2_apply χ hχ q hq hequivq W hWo hW τ hτ,
    explicitCor2_trans G M U W hWU hUo, AddMonoidHom.comp_apply, explicitCor2Le_apply]
  congr 2
  refine DFunLike.congr_fun ((explicitMap2_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm.trans <|
    (explicitMap2_congr_of_eq _ _ _ _ _ _ _ _ ?_ ?_).trans <|
      explicitMap2_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _) x
  · ext w
    exact hχ.injective (by simp [hχφ (σ _), hσ, hκ', hρ, hτ])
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

omit [IsTopologicalGroup H] in
/-- Corestriction along an inner automorphism of `G`, with the action of the same element on the
coefficients, is the identity. -/
private theorem explicitCorMap2_inner (g : G) (c : G →ₜ* G) (hc : ∀ x, c x = g * x * g⁻¹)
    (hco : IsOpenEmbedding c) [(c : G →* G).range.FiniteIndex] (s : M →+ M) (hs : ∀ m, s m = g • m)
    (hsc : Continuous s) (hequivs : ∀ (x : G) (m : M), s (x • m) = c x • s m) (x : H2 G M) :
    explicitCorMap2 c hco s hsc hequivs x = x := by
  have hrange : (c : G →* G).range = ⊤ :=
    MonoidHom.range_eq_top.2 fun y ↦ ⟨g⁻¹ * y * g, by simp [hc, mul_assoc]⟩
  obtain ⟨t, ht⟩ : ∃ t : M →+ M, ∀ m, t m = g⁻¹ • m :=
    ⟨DistribSMul.toAddMonoidHom M g⁻¹, fun _ ↦ rfl⟩
  have htc : Continuous t := by simpa [funext ht] using continuous_const_smul g⁻¹
  have hequivt (x : G) (m : M) : t (c x • m) = x • t m := by simp [hc, ht, smul_smul, mul_assoc]
  have hx : explicitMap2 G M G M c t htc hequivt x = x := by
    rw [explicitMap2_eq_of_conj G M G M (ContinuousMonoidHom.id G) c (.id M) t
      continuous_id htc (by simp) hequivt g⁻¹ (by simp [hc]) (by simp [ht]), explicitMap2_id G M,
      AddMonoidHom.id_apply]
  conv_lhs => rw [← hx]
  rw [explicitCorMap2_explicitMap2 _ _ _ _ _ _ _ _ (by simp [hs, ht]), hrange, Subgroup.index_top,
    one_smul]

/-- **Corestriction does not change when the open embedding is conjugated**: the pairs `(φ, f)` and
`(ψ, q)` with `ψ h = g φ(h) g⁻¹` and `q n = g • f n` have the same corestriction. -/
theorem explicitCorMap2_eq_of_conj (g : G) (hconj : ∀ h, ψ h = g * φ h * g⁻¹)
    (hqf : ∀ n, q n = g • f n) :
    explicitCorMap2 ψ hψ q hq hequivq = explicitCorMap2 φ hφ f hf hequiv := by
  let c : G →ₜ* G := ⟨(MulAut.conj g).toMonoidHom,
    ((continuous_const_mul g).mul_const g⁻¹).congr fun x ↦ (MulAut.conj_apply g x).symm⟩
  have hc (x : G) : c x = g * x * g⁻¹ := MulAut.conj_apply g x
  have hco : IsOpenEmbedding c := by
    convert ((Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)).isOpenEmbedding using 1
    exact funext fun x ↦ by simp [hc]
  have hrange : (c : G →* G).range = ⊤ :=
    MonoidHom.range_eq_top.2 fun y ↦ ⟨g⁻¹ * y * g, by simp [hc, mul_assoc]⟩
  have : (c : G →* G).range.FiniteIndex := hrange ▸ inferInstance
  obtain ⟨s, hs⟩ : ∃ s : M →+ M, ∀ m, s m = g • m :=
    ⟨DistribSMul.toAddMonoidHom M g, fun _ ↦ rfl⟩
  have hsc : Continuous s := by simpa [funext hs] using continuous_const_smul g
  have hequivs (x : G) (m : M) : s (x • m) = c x • s m := by simp [hc, hs, smul_smul]
  refine AddMonoidHom.ext fun x ↦ ?_
  rw [← explicitCorMap2_explicitCorMap2 c hco s hsc hequivs φ hφ f hf hequiv ψ hψ
    (by simp [hc, hconj]) q hq hequivq (by simp [hqf, hs]), explicitCorMap2_inner g c hc hco s hs]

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
  obtain ⟨U, hUo, hU, ρ, hρ, -⟩ := exists_rangeInv φ hφ
  have hUf : U.FiniteIndex := hU ▸ inferInstance
  rw [explicitCorMap2_apply φ hφ q hq hequivq U hUo hU ρ hρ,
    explicitCorMap1_apply φ hφ f hf hequivf U hUo hU ρ hρ, ← explicitCup_projection11]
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
