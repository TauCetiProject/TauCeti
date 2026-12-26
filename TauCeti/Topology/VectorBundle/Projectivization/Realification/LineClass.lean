/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.BaseChange
public import TauCeti.Topology.VectorBundle.Projectivization.ComplexLineClass
public import TauCeti.Topology.VectorBundle.Projectivization.LineClass
public import TauCeti.Topology.VectorBundle.Projectivization.Realification.Basic
import TauCeti.Topology.FiberBundle.Trivial
import TauCeti.Topology.VectorBundle.RestrictScalars
import TauCeti.Topology.VectorBundle.Subbundle.Orthogonal
import TauCeti.Topology.VectorBundle.TrivialEmbedding

/-!
# The line classes under the complex span

Let `E → B` be a complex vector bundle over a compact Hausdorff space, `P(E)` its projectivization
and `P(E_ℝ)` the projectivization of the underlying real vector bundle. Let `a ∈ H²(P(E); ℤ)` be the
line class of the first, the first Chern class of the tautological complex line bundle, and
`x ∈ H¹(P(E_ℝ); 𝔽₂)` that of the second, the first Stiefel–Whitney class of the tautological real
line bundle. This file proves that the complex span
`q : P(E_ℝ) → P(E)` (`TauCeti.ProjectiveBundle.spanComplex`) satisfies

`q^*(a mod 2) = x²`

(`TauCeti.ProjectiveBundle.singularCohomologyMap_spanComplex_complexLineClass`).

By naturality it is enough to treat a bundle over a point, of rank at least two: a bundle over a
compact Hausdorff space embeds in a trivial one, whose projectivizations map to those of the fibre.
Over a point `x²` is the only nonzero class of degree two
(`TauCeti.ProjectiveBundle.eq_singularCohomologyPow_modTwoLineClass_of_ne_zero`), so the statement
says that `q^*(a mod 2)` does not vanish. This has two parts.

* The class `a mod 2` is not zero
  (`TauCeti.ProjectiveBundle.singularCohomologyRingCoefficientMap_complexLineClass_ne_zero`).
* The map `q^*` is injective on mod `2` cohomology. The real projectivization of the tautological
  complex line bundle `H → P(E)` projects to `P(E)`, and this projection is injective on mod `2`
  cohomology. It factors through `q`, since a real line of a fibre of `H` is a real line of `E`.

## Main results

* `TauCeti.ProjectiveBundle.singularCohomologyInjective_spanComplex`: the complex span is injective
  on mod `2` cohomology.
* `TauCeti.ProjectiveBundle.singularCohomologyMap_spanComplex_complexLineClass`:
  `q^*(a mod 2) = x²`.

## References

* A. Hatcher, [*Vector Bundles and K-Theory*](https://pi.math.cornell.edu/~hatcher/VBKT/VB.pdf),
  Section 3.1 (Stiefel–Whitney and Chern classes from the projective relations).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Bundle Module
open scoped LinearAlgebra.Projectivization DirectSum

namespace TauCeti.ProjectiveBundle

-- Cohomology with unit coefficients `ℤ` is taken with the `ℤ`-linear structure
-- `ModuleCat.instLinear` of a category of modules, which the cohomology rings use.
attribute [local instance 1100] ModuleCat.instLinear

variable {B : Type} [TopologicalSpace B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  {E : B → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] [FiniteDimensional ℂ F] [FiniteDimensional ℝ F]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V] [Fact (finrank ℂ V = finrank ℂ F)]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [FiniteDimensional ℝ W] [Fact (finrank ℝ W = finrank ℝ F)]

variable (V W) in
/-- Let `L` be a complex vector bundle of positive rank over a compact space `Q`, with injective
maps into the fibres of `E` over a map `g : Q → P(E)` that take their values in the tautological
lines. Then a mod `2` class of `P(E)` that vanishes on the real projectivization of `E` has pullback
`0` along `g`. -/
private theorem singularCohomologyMap_eq_zero_of_spanComplex
    {Q : Type} [TopologicalSpace Q] [CompactSpace Q]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    {L : Q → Type} [∀ x, NormedAddCommGroup (L x)] [∀ x, InnerProductSpace ℂ (L x)]
    [TopologicalSpace (TotalSpace G L)] [FiberBundle G L] [VectorBundle ℂ G L]
    [ContinuousFiberNorm G L] (hG : 0 < finrank ℂ G)
    (g : C(Q, TotalSpace (ℙ ℂ V) (ProjectiveBundle ℂ F E V)))
    (ψ : ∀ x, L x →ₗ[ℂ] E (g x).proj) (hψ : ∀ x, Function.Injective (ψ x))
    (hmem : ∀ x v, ψ x v ∈ tautologicalLine (g x))
    (hc : Continuous fun v : TotalSpace G L ↦ TotalSpace.mk' F (g v.proj).proj (ψ v.proj v.snd))
    {n : ℕ} {c : (TopCat.of (TotalSpace (ℙ ℂ V) (ProjectiveBundle ℂ F E V))).singularCohomology
      (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) n}
    (h : TopCat.singularCohomologyMap
      (TopCat.ofHom ⟨spanComplex (F := F) (E := E) (W := W) V, continuous_spanComplex⟩) n c = 0) :
    TopCat.singularCohomologyMap (TopCat.ofHom g) n c = 0 := by
  let : ∀ x, InnerProductSpace ℝ (L x) := fun _ ↦ InnerProductSpace.complexToReal
  have : VectorBundle ℝ G L := VectorBundle.restrictScalars ℝ ℂ _ _
  have : FiniteDimensional ℝ G := FiniteDimensional.complexToReal G
  let U := EuclideanSpace ℝ (Fin (finrank ℝ G))
  have : Fact (finrank ℝ U = finrank ℝ G) := ⟨by simp [U]⟩
  obtain ⟨t, ht⟩ := exists_spanComplex_eq_comp_proj (U := U) W g
    (fun x ↦ (ψ x).restrictScalars ℝ) hψ hmem hc
  -- The projection `P(L) → Q` followed by `g` factors through the complex span.
  have hG' : 0 < finrank ℝ G := by
    rw [finrank_real_of_complex]
    omega
  have hcomp : TopCat.ofHom t ≫
      TopCat.ofHom ⟨spanComplex (F := F) (E := E) (W := W) V, continuous_spanComplex⟩ =
        projHom ℝ G L U ≫ TopCat.ofHom g := TopCat.hom_ext (ContinuousMap.ext ht)
  apply (TopCat.singularCohomologyInjective_iff _).1
    (singularCohomologyInjective_projHom (F := G) (E := L) (V := U) hG') n
  have h₁ := congrArg (fun m ↦ TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2)))
    (k := ZMod 2) (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) m n c) hcomp
  simp only [TopCat.singularCohomologyMap_comp] at h₁
  have h₂ := (congrArg (TopCat.singularCohomologyMap (TopCat.ofHom t) n) h).trans (map_zero _)
  exact h₁.symm.trans (h₂.trans (map_zero _).symm)

/-- **The complex span is injective on mod `2` cohomology.** For a complex vector bundle `E` over a
compact base, `q^* : Hⁿ(P(E); 𝔽₂) → Hⁿ(P(E_ℝ); 𝔽₂)` is injective for every `n`. -/
theorem singularCohomologyInjective_spanComplex [CompactSpace B] :
    TopCat.singularCohomologyInjective (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2)))
      (TopCat.ofHom ⟨spanComplex (F := F) (E := E) (W := W) V, continuous_spanComplex⟩) := by
  have : ContinuousFiberNorm (Fin 1 → ℂ) (TautologicalBundle ℂ F E V) :=
    continuousFiberNorm_subbundle F _ _
  refine (TopCat.singularCohomologyInjective_iff _).2 fun n ↦
    (injective_iff_map_eq_zero _).2 fun c hc ↦ ?_
  have h := singularCohomologyMap_eq_zero_of_spanComplex (E := E) V W
    (L := TautologicalBundle ℂ F E V) (by simp) (ContinuousMap.id _)
    (fun y ↦ (pullbackTautologicalLine ℂ F E V y).subtype)
    (fun y ↦ Subtype.val_injective) (fun y v ↦ mem_pullbackTautologicalLine_iff.1 v.property)
    continuous_tautologicalBundle_inclusion hc
  exact (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id _ n) c).symm.trans h

/-- The case of `TauCeti.ProjectiveBundle.singularCohomologyMap_spanComplex_complexLineClass` of a
bundle of rank at least two over a point. -/
private theorem singularCohomologyMap_spanComplex_complexLineClass_of_unique
    [Unique B] (h : 1 < finrank ℂ F) :
    TopCat.singularCohomologyMap
        (TopCat.ofHom ⟨spanComplex (F := F) (E := E) (W := W) V, continuous_spanComplex⟩) 2
        ((TopCat.of _).singularCohomologyRingCoefficientMap (Int.castRingHom (ZMod 2)) 2
          (complexLineClass F E V)) =
      TopCat.singularCohomologyPow (modTwoLineClass F E W) 2 (mul_one 2) := by
  refine eq_singularCohomologyPow_modTwoLineClass_of_ne_zero fun h0 ↦
    singularCohomologyRingCoefficientMap_complexLineClass_ne_zero (E := E) (V := V) h ?_
  exact (TopCat.singularCohomologyInjective_iff _).1
    (singularCohomologyInjective_spanComplex (E := E) (V := V) (W := W)) 2
      (h0.trans (map_zero _).symm)

omit [NormedSpace ℝ F] [∀ x, InnerProductSpace ℝ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [VectorBundle ℝ F E] [ContinuousFiberNorm F E] [FiniteDimensional ℝ F] in
/-- A complex vector bundle over a compact Hausdorff space embeds in a trivial bundle, which can be
taken of rank at least two. -/
private theorem exists_injective_trivial_fin_sum_two [CompactSpace B] [T2Space B] :
    ∃ (N : ℕ) (φ : ∀ b, E b →ₗ[ℂ] Trivial B (EuclideanSpace ℂ (Fin N ⊕ Fin 2)) b),
      (∀ b, Function.Injective (φ b)) ∧ Continuous fun v : TotalSpace F E ↦
        TotalSpace.mk' (EuclideanSpace ℂ (Fin N ⊕ Fin 2)) v.proj (φ v.proj v.snd) := by
  obtain ⟨N, j, hj, hinj⟩ := exists_continuous_injective_fin_of_compactSpace (𝕜 := ℂ) (F := F)
    (E := E)
  refine ⟨N, ?_⟩
  let G := EuclideanSpace ℂ (Fin N ⊕ Fin 2)
  -- Extension by zero from `Fin N` to `Fin N ⊕ Fin 2`.
  let ι : (Fin N → ℂ) →ₗ[ℂ] G := (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap ∘ₗ
    (LinearEquiv.sumArrowLequivProdArrow (Fin N) (Fin 2) ℂ ℂ).symm.toLinearMap ∘ₗ
      LinearMap.inl ℂ _ _
  have hι : Function.Injective ι := (WithLp.linearEquiv 2 ℂ _).symm.injective.comp
    ((LinearEquiv.sumArrowLequivProdArrow (Fin N) (Fin 2) ℂ ℂ).symm.injective.comp
      LinearMap.inl_injective)
  let φ (b : B) : E b →ₗ[ℂ] Trivial B G b := ι ∘ₗ (j b).toLinearMap
  refine ⟨φ, fun b ↦ hι.comp (hinj b), (Trivial.isInducing_toProd B G).continuous_iff.2
    ((FiberBundle.continuous_proj F E).prodMk (ι.continuous_of_finiteDimensional.comp hj))⟩

variable (V W) in
/-- **The complex span and the line classes.** The complex span `q : P(E_ℝ) → P(E)` pulls the
reduction mod `2` of the complex line class back to the square of the real line class:
`q^*(a mod 2) = x²`. The base is Hausdorff because the proof embeds `E` in a trivial bundle. -/
theorem singularCohomologyMap_spanComplex_complexLineClass [CompactSpace B] [T2Space B] :
    TopCat.singularCohomologyMap
        (TopCat.ofHom ⟨spanComplex (F := F) (E := E) (W := W) V, continuous_spanComplex⟩) 2
        ((TopCat.of _).singularCohomologyRingCoefficientMap (Int.castRingHom (ZMod 2)) 2
          (complexLineClass F E V)) =
      TopCat.singularCohomologyPow (modTwoLineClass F E W) 2 (mul_one 2) := by
  obtain ⟨N, φ, hφ, hφc⟩ := exists_injective_trivial_fin_sum_two (F := F) (E := E)
  let G := EuclideanSpace ℂ (Fin N ⊕ Fin 2)
  let ψ (b : B) : E b →ₗ[ℝ] Trivial B G b := (φ b).restrictScalars ℝ
  have hΦ : Continuous fun x : TotalSpace G (Trivial B G) ↦
      TotalSpace.mk' G (E := Trivial Unit G) (ContinuousMap.const B () x.proj) x.snd :=
    Trivial.continuous_totalSpaceMap continuous_const continuous_id
  have : Fact (finrank ℂ G = finrank ℂ G) := ⟨rfl⟩
  have : Fact (finrank ℝ G = finrank ℝ G) := ⟨rfl⟩
  have hψc : Continuous fun v : TotalSpace F E ↦ TotalSpace.mk' G v.proj (ψ v.proj v.snd) := hφc
  -- The maps `P(E) → P(B × G) → P(G)` of complex and of real projectivizations.
  let mC := TopCat.ofHom ⟨mapOfInjective (F := F) (V := V) G G φ hφ,
    continuous_mapOfInjective φ hφ hφc⟩ ≫
      TopCat.ofHom ⟨map (𝕜 := ℂ) (E := Trivial Unit G) G G G (ContinuousMap.const B ())
        (fun _ ↦ .refl ℂ G), continuous_map _ _ hΦ⟩
  let mR := TopCat.ofHom ⟨mapOfInjective (F := F) (V := W) G G ψ hφ,
    continuous_mapOfInjective ψ hφ hψc⟩ ≫
      TopCat.ofHom ⟨map (𝕜 := ℝ) (E := Trivial Unit G) G G G (ContinuousMap.const B ())
        (fun _ ↦ .refl ℝ G), continuous_map _ _ hΦ⟩
  let q := TopCat.ofHom ⟨spanComplex (F := F) (E := E) (W := W) V, continuous_spanComplex⟩
  let q₀ := TopCat.ofHom ⟨spanComplex (F := G) (E := Trivial Unit G) (W := G) G,
    continuous_spanComplex⟩
  have hsq : mR ≫ q₀ = q ≫ mC := by
    refine TopCat.hom_ext (ContinuousMap.ext fun y ↦ ?_)
    refine (spanComplex_map _ (fun _ ↦ .refl ℂ G) _ (fun _ _ ↦ rfl) _).trans ?_
    exact congrArg _ (spanComplex_mapOfInjective φ hφ ψ hφ (fun _ _ ↦ rfl) y)
  have hC : TopCat.singularCohomologyMap mC 2 (complexLineClass G (Trivial Unit G) G) =
      complexLineClass F E V := by
    refine (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp _ _ 2) _).trans
      ((congrArg _ (singularCohomologyMap_map_complexLineClass hΦ)).trans ?_)
    exact singularCohomologyMap_mapOfInjective_complexLineClass hφc
  have hR : TopCat.singularCohomologyMap mR 1 (modTwoLineClass G (Trivial Unit G) G) =
      modTwoLineClass F E W := by
    refine (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp _ _ 1) _).trans
      ((congrArg _ (singularCohomologyMap_map_modTwoLineClass hΦ)).trans ?_)
    exact singularCohomologyMap_mapOfInjective_modTwoLineClass hψc
  have h₀ := singularCohomologyMap_spanComplex_complexLineClass_of_unique
    (F := G) (E := Trivial Unit G) (V := G) (W := G) (by simp [G])
  rw [← hC, ← hR, TopCat.singularCohomologyRingCoefficientMap_naturality,
    ← TopCat.singularCohomologyMap_singularCohomologyPow, ← h₀]
  have hq := congrArg (fun m ↦ TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2)))
    (k := ZMod 2) (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) m 2
    ((TopCat.of _).singularCohomologyRingCoefficientMap (Int.castRingHom (ZMod 2)) 2
      (complexLineClass G (Trivial Unit G) G))) hsq
  simp only [TopCat.singularCohomologyMap_comp] at hq
  exact hq.symm

end TauCeti.ProjectiveBundle
