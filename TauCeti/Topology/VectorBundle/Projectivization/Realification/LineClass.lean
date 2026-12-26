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
import TauCeti.AlgebraicTopology.Cohomology.BaseChange.Cup
import TauCeti.AlgebraicTopology.Cohomology.Point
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
Over a point `x²` is the only nonzero class of degree two, so the statement says that `q^*(a mod 2)`
does not vanish. This has two parts.

* The class `a mod 2` is not zero: otherwise `a` would be divisible by `2`, but by the
  Leray–Hirsch theorem it is an element of a basis.
* The map `q^*` is injective on mod `2` cohomology. The real projectivization of the tautological
  complex line bundle `H → P(E)` projects to `P(E)`, and this projection is injective on mod `2`
  cohomology. It factors through `q`, since a real line of a fibre of `H` is a real line of `E`.

## Main results

* `TauCeti.ProjectiveBundle.singularCohomologyRingCoefficientMap_complexLineClass_ne_zero`: the
  class `a mod 2` is not zero for bundles of rank at least two.
* `TauCeti.ProjectiveBundle.singularCohomologyInjective_spanComplex`: the complex span is injective
  on mod `2` cohomology.
* `TauCeti.ProjectiveBundle.eq_singularCohomologyPow_modTwoLineClass_of_ne_zero`: over a compact
  contractible base every nonzero class of the real projectivization is a power of `x`.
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

omit [NormedSpace ℝ F] [∀ x, InnerProductSpace ℝ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [VectorBundle ℝ F E] [FiniteDimensional ℝ F] in
/-- The reduction mod `2` of the line class of a complex projective bundle is not zero, for a bundle
of rank at least two over a nonempty compact base. -/
theorem singularCohomologyRingCoefficientMap_complexLineClass_ne_zero [CompactSpace B]
    [Nonempty B] (h : 1 < finrank ℂ F) :
    (TopCat.of _).singularCohomologyRingCoefficientMap (Int.castRingHom (ZMod 2)) 2
      (complexLineClass F E V) ≠ 0 := by
  intro h0
  obtain ⟨b, hb⟩ := ((TopCat.of _).singularCohomologyRingCoefficientMap_eq_zero_iff
    (Int.castRingHom (ZMod 2)) (ZMod.ringHom_surjective _) (r := 2)
    (mem_nonZeroDivisors_of_ne_zero two_ne_zero) (ZMod.ker_intCastRingHom 2)).1 h0
  obtain ⟨N, hN⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : finrank ℂ F ≠ 0)
  have hLH := lerayHirsch_singularCohomologyPow_complexLineClass_bijective (E := E) (V := V) hN 2
  obtain ⟨ξ, hξ⟩ := hLH.2 b
  let j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = 2}, {i : ℕ // i ≤ N ∧ 2 * i = pq.val.1} :=
    ⟨⟨(2, 0), rfl⟩, ⟨1, by omega, rfl⟩⟩
  have hj := TopCat.lerayHirsch_lof (projHom ℂ F E V) 2
    (fun d (i : {i : ℕ // i ≤ N ∧ 2 * i = d}) ↦
        TopCat.singularCohomologyPow (complexLineClass F E V) i.val
          ((mul_comm _ _).trans i.property.2)) 2 0 rfl ⟨1, by omega, rfl⟩
    (TopCat.of B).singularCohomologyZeroOne
  rw [singularCohomologyMap_singularCohomologyZeroOne,
    TopCat.singularCup_singularCohomologyZeroOne_left, TopCat.singularCohomologyPow_one] at hj
  -- `a = b + b`, so the coordinate `1` of `a` at `a¹` is twice the coordinate of `b`.
  have hj' := congrArg (fun x ↦ x j) (hLH.1 (hj.trans ((hb.trans (two_smul ℤ b)).trans
    ((congrArg₂ (· + ·) hξ hξ).symm.trans (map_add _ ξ ξ).symm))))
  simp only [DirectSum.lof_eq_of] at hj'
  have h1 := congrArg (singularCohomologyZeroEval (Classical.arbitrary B))
    ((DirectSum.of_eq_same j _).symm.trans (hj'.trans (DirectSum.add_apply ξ ξ j)))
  rw [singularCohomologyZeroEval_singularCohomologyZeroOne, map_add] at h1
  generalize singularCohomologyZeroEval (Classical.arbitrary B) (ξ j) = m at h1
  replace h1 : (1 : ℤ) = m + m := h1
  omega

variable (V W) in
/-- Let `L` be a complex vector bundle of positive rank over a compact space `Q`, with injective
maps into the fibres of `E` over a map `g : Q → P(E)` that take their values in the tautological
lines. Then a mod `2` class of `P(E)` that vanishes on the real projectivization of `E` has pullback
`0` along `g`: the projection of the real projectivization of `L` to `Q`, followed by `g`, factors
through the complex span. -/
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

/-- **The complex span is injective on mod `2` cohomology.** The projection of the real
projectivization of the tautological line bundle of `P(E)` is injective on mod `2` cohomology, and
it factors through the complex span. -/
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

omit [NormedSpace ℂ F] [∀ x, InnerProductSpace ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [VectorBundle ℂ F E] [FiniteDimensional ℂ F] in
/-- Over a compact contractible base, every nonzero mod `2` class of degree `n` of a real projective
bundle is the `n`-th power of the line class. -/
theorem eq_singularCohomologyPow_modTwoLineClass_of_ne_zero [CompactSpace B] [ContractibleSpace B]
    {n : ℕ} {c : (TopCat.of (TotalSpace (ℙ ℝ W) (ProjectiveBundle ℝ F E W))).singularCohomology
      (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) n} (hc : c ≠ 0) :
    c = TopCat.singularCohomologyPow (modTwoLineClass F E W) n (mul_one n) := by
  have hF : finrank ℝ F ≠ 0 := by
    intro h
    have := isEmpty_totalSpace_of_finrank_eq_zero (E := E) (V := W) h
    exact hc ((ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_isEmpty
      (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) _ n)).elim _ _)
  obtain ⟨N, hN⟩ := Nat.exists_eq_add_one_of_ne_zero hF
  have hLH := lerayHirsch_singularCohomologyPow_modTwoLineClass_bijective (E := E) (V := W) hN n
  obtain ⟨ξ, rfl⟩ := hLH.2 c
  have hq (q : ℕ) (hq : q ≠ 0) : Subsingleton ((TopCat.of B).singularCohomology
      (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) q) :=
    ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_contractibleSpace _ _ _ _ hq)
  have hle : n ≤ N := by
    by_contra hlt
    refine hc ((congrArg _ (DFinsupp.ext (g := 0) fun j ↦ ?_)).trans (map_zero _))
    obtain ⟨⟨⟨p, q⟩, h⟩, u, hu⟩ := j
    exact (hq q (by simp only at h hu; omega)).elim _ _
  let j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}, {_u : Unit // pq.val.1 ≤ N} :=
    ⟨⟨(n, 0), rfl⟩, ⟨(), hle⟩⟩
  let x₀ := Classical.arbitrary B
  set s := singularCohomologyZeroEval (X := TopCat.of B) x₀ (ξ j) with hs
  have hξ : ξ = DirectSum.lof (ZMod 2) _ (fun j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n},
      {_u : Unit // pq.val.1 ≤ N} ↦ (TopCat.of B).singularCohomology
        (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) j.1.val.2) j
        (s • (TopCat.of B).singularCohomologyZeroOne) := by
    refine DFinsupp.ext fun i ↦ ?_
    by_cases hi : i = j
    · subst hi
      rw [DirectSum.lof_eq_of]
      have h' := DirectSum.of_eq_same (β := fun j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n},
        {_u : Unit // pq.val.1 ≤ N} ↦ (TopCat.of B).singularCohomology
        (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) j.1.val.2) j
        (s • (TopCat.of B).singularCohomologyZeroOne)
      exact (eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne x₀ (ξ j)).trans h'.symm
    · obtain ⟨⟨⟨p, q⟩, h⟩, u, hu⟩ := i
      refine (hq q ?_).elim _ _
      rintro rfl
      simp only at h
      obtain rfl : p = n := h
      exact hi rfl
  have hj := TopCat.lerayHirsch_lof (projHom ℝ F E W) n
    (fun d (_ : {_u : Unit // d ≤ N}) ↦
        TopCat.singularCohomologyPow (modTwoLineClass F E W) d (mul_one d)) n 0 rfl ⟨(), hle⟩
    (TopCat.of B).singularCohomologyZeroOne
  rw [singularCohomologyMap_singularCohomologyZeroOne,
    TopCat.singularCup_singularCohomologyZeroOne_left] at hj
  have hs1 : s = 1 := by
    have h01 : s = 0 ∨ s = 1 := by generalize s = u; revert u; decide
    refine h01.resolve_left fun h0 ↦ hc ?_
    rw [hξ, h0, zero_smul, map_zero, map_zero]
  rw [hξ, hs1, one_smul]
  exact hj

/-- The case of `TauCeti.ProjectiveBundle.singularCohomologyMap_spanComplex_complexLineClass` of a
bundle of rank at least two over a compact contractible base. -/
private theorem singularCohomologyMap_spanComplex_complexLineClass_of_contractibleSpace
    [CompactSpace B] [ContractibleSpace B] (h : 1 < finrank ℂ F) :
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
  let φ₀ (b : B) : E b →ₗ[ℂ] G :=
    { toFun v := WithLp.toLp 2 (Sum.elim (j b v) 0)
      map_add' v w := by
        ext (i | _)
        · exact congrFun (map_add (j b) v w) i
        · exact (add_zero (0 : ℂ)).symm
      map_smul' c v := by
        ext (i | _)
        · exact congrFun (map_smul (j b) c v) i
        · exact (smul_zero c).symm }
  let φ (b : B) : E b →ₗ[ℂ] Trivial B G b := φ₀ b
  refine ⟨φ, fun b v w h ↦ hinj b (funext fun i ↦ congrFun (congrArg WithLp.ofLp h) (Sum.inl i)),
    (Trivial.isInducing_toProd B G).continuous_iff.2
      ((FiberBundle.continuous_proj F E).prodMk ?_)⟩
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  rcases i with i | _
  · exact (continuous_apply i).comp hj
  · exact continuous_const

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
    (Trivial.isInducing_toProd Unit G).continuous_iff.2
      (continuous_const.prodMk (continuous_snd.comp (Trivial.isInducing_toProd B G).continuous))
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
  have h₀ := singularCohomologyMap_spanComplex_complexLineClass_of_contractibleSpace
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
