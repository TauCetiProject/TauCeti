/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.BaseChange
public import TauCeti.AlgebraicTopology.Cohomology.InjectiveMap
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup.ULift
public import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.ComplexProjective
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
public import TauCeti.Topology.VectorBundle.Projectivization.DirectSum
public import TauCeti.Topology.VectorBundle.Projectivization.ModelChange
import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology.HopfLine
import TauCeti.AlgebraicTopology.Cohomology.BaseChange.Bockstein
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Principal
import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Tautological

/-!
# The line class of a complex projective bundle

Let `E → B` be a complex vector bundle of rank `n` with fibre inner products and `P(E)` its
projectivization `TauCeti.ProjectiveBundle ℂ F E V`, whose points over `b` are the complex lines of
`E b`. The **line class** `a ∈ H²(P(E); ℤ)` is the first Chern class of the tautological line bundle
`H ⊆ π^* E`, the bundle of the lines themselves (not its dual). The first Chern class of a line
bundle, `TauCeti.firstChernClass`, is the Euler class of the underlying oriented real plane bundle,
with coefficients in `ULift ℤ`; the line class is transported to coefficients in the tensor unit
`𝟙_ (ModuleCat ℤ)`, where cohomology is a ring.

On each fibre of `P(E)`, a complex projective space `CPⁿ⁻¹`, the tautological bundle restricts to
the bundle associated with the Hopf bundle, so the line class restricts to a generator of
`H²(CPⁿ⁻¹; ℤ)`
(`TauCeti.ProjectiveBundle.span_singularCohomologyMap_fiberι_complexLineClass_eq_top`). By the
Leray–Hirsch theorem, over a compact base `B` the powers `1, a, …, aⁿ⁻¹` are a basis of
`H*(P(E); ℤ)` over `H*(B; ℤ)`
(`TauCeti.ProjectiveBundle.lerayHirsch_singularCohomologyPow_complexLineClass_bijective`). This is
the input for the definition of the Chern classes of `E` by the projective relation. In particular
the projection `P(E) → B` is injective on integral cohomology when `E` has positive rank
(`TauCeti.ProjectiveBundle.singularCohomologyInjective_projHom_complex`), which is the input for the
splitting principle.

The line class is natural: a map into `P(E)` covered by an isomorphism of a line bundle `L` with
the tautological line bundle pulls it back to `c₁(L)`
(`TauCeti.ProjectiveBundle.singularCohomologyMap_complexLineClass_of_fiberwise`). This applies to
the maps of projectivizations induced by bundle isometries and by injective bundle maps, and to the
change of the model space `V`. The real analogue, with coefficients in `𝔽₂`, is
`TauCeti.ProjectiveBundle.modTwoLineClass`.

## Main definitions

* `TauCeti.ProjectiveBundle.complexLineClass F E V`: the line class of `P(E)`.

## Main results

* `TauCeti.ProjectiveBundle.singularCohomologyMap_complexLineClass_of_fiberwise`: pull-backs of the
  line class are first Chern classes.
* `TauCeti.ProjectiveBundle.span_singularCohomologyMap_fiberι_complexLineClass_eq_top`: the line
  class restricts to a generator on every fibre.
* `TauCeti.ProjectiveBundle.lerayHirsch_singularCohomologyPow_complexLineClass_bijective`: the
  Leray–Hirsch theorem for the powers of the line class.
* `TauCeti.ProjectiveBundle.singularCohomologyRingCoefficientMap_complexLineClass_ne_zero`: the
  reduction mod `2` of the line class is not zero in rank at least two, over a nonempty compact
  base.
* `TauCeti.ProjectiveBundle.singularCohomologyInjective_projHom_complex`: over a compact base, the
  projection `P(E) → B` is injective on integral cohomology in positive rank.
* `TauCeti.ProjectiveBundle.complexLineClass_eq_singularCohomologyMap_projHom`: for a line bundle
  `E`, the line class is `π^* c₁(E)`.
* `TauCeti.ProjectiveBundle.singularCohomologyMap_map_complexLineClass`,
  `TauCeti.ProjectiveBundle.singularCohomologyMap_mapOfInjective_complexLineClass`,
  `TauCeti.ProjectiveBundle.singularCohomologyMap_modelChange_complexLineClass`: naturality for
  bundle isometries, for injective bundle maps and for changes of the model space.
* `TauCeti.ProjectiveBundle.singularCohomologyMap_inl_complexLineClass`,
  `TauCeti.ProjectiveBundle.singularCohomologyMap_inr_complexLineClass`: the inclusions of the
  projectivizations of the summands of a direct sum pull the line class back to the line class.

## References

* A. Hatcher, [*Vector Bundles and K-Theory*](https://pi.math.cornell.edu/~hatcher/VBKT/VB.pdf),
  Section 3.1 (the class of the tautological line bundle and the Leray–Hirsch basis).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Bundle Module
open scoped LinearAlgebra.Projectivization TauCeti.ComplexProjectiveSpace

namespace TauCeti.ProjectiveBundle

-- Cohomology with unit coefficients `ℤ` is taken with the `ℤ`-linear structure
-- `ModuleCat.instLinear` of a category of modules, which the cohomology rings use.
attribute [local instance 1100] ModuleCat.instLinear

section Definition

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {E : B → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E]
  [ContinuousFiberNorm F E] [FiniteDimensional ℂ F]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V] [Fact (finrank ℂ V = finrank ℂ F)]

/-! ### The line class -/

variable (F E V) in
/-- The **line class** `a = c₁(H) ∈ H²(P(E); ℤ)` of the complex projectivization `P(E)`: the first
Chern class of its tautological line bundle `H`, read in unit coefficients. -/
def complexLineClass :
    (TopCat.of (TotalSpace (ℙ ℂ V) (ProjectiveBundle ℂ F E V))).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2 :=
  (TopCat.of _).uliftIntegralCohomologyEquiv 2
    (firstChernClass (Fin 1 → ℂ) (TautologicalBundle ℂ F E V))

/-- The line class is the first Chern class of the tautological line bundle, read in unit
coefficients. -/
theorem complexLineClass_def :
    complexLineClass F E V = (TopCat.of _).uliftIntegralCohomologyEquiv 2
      (firstChernClass (Fin 1 → ℂ) (TautologicalBundle ℂ F E V)) :=
  (rfl)

/-- **Pull-backs of the line class are first Chern classes.** If a map `g : X → P(E)` is covered by
a fibrewise isomorphism `ψ` from a complex line bundle `L` to the tautological line bundle,
continuous on total spaces, then `g^* a = c₁(L)`. -/
theorem singularCohomologyMap_complexLineClass_of_fiberwise {X : Type} [TopologicalSpace X]
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
    {L : X → Type} [TopologicalSpace (TotalSpace F' L)] [∀ x, AddCommGroup (L x)]
    [∀ x, Module ℂ (L x)] [∀ x, TopologicalSpace (L x)] [FiberBundle F' L] [VectorBundle ℂ F' L]
    {g : C(X, TotalSpace (ℙ ℂ V) (ProjectiveBundle ℂ F E V))}
    {ψ : ∀ x, L x ≃L[ℂ] TautologicalBundle ℂ F E V (g x)}
    (hψ : Continuous fun v : TotalSpace F' L ↦
      TotalSpace.mk' (Fin 1 → ℂ) (g v.proj) (ψ v.proj v.snd)) :
    TopCat.singularCohomologyMap (TopCat.ofHom g) 2 (complexLineClass F E V) =
      (TopCat.of X).uliftIntegralCohomologyEquiv 2 (firstChernClass F' L) := by
  rw [complexLineClass_def, firstChernClass_eq_singularCohomologyMap_of_fiberwise hψ,
    TopCat.uliftIntegralCohomologyEquiv_naturality]

/-! ### The fibres of the projectivization -/

variable (F E V) in
/-- For a linear isomorphism `e : ℂᴺ⁺¹ ≃ E x`, the fibre of `P(E)` over `x` is homeomorphic to
`CPᴺ`: the line of `v` goes to the line of `e v`. -/
private def fiberHomeomorphComplexProjectiveSpace {N : ℕ} (x : B)
    (e : (Fin (N + 1) → ℂ) ≃L[ℂ] E x) :
    ComplexProjectiveSpace N ≃ₜ (projHom ℂ F E V).fiber x :=
  ((ComplexProjectiveSpace.homeomorphProjectivization N).trans e.mapProjectivization).trans
    ((fiberHomeomorph (F := F) (V := V) x).symm.trans
      ((FiberBundle.totalSpaceMk_isEmbedding (ℙ ℂ V)
        (ProjectiveBundle ℂ F E V) x).toHomeomorph.trans (.setCongr (TotalSpace.range_mk x))))

variable (F E V) in
/-- The point of `P(E)` over `x` that is the image under `e` of the line `b` of `ℂᴺ⁺¹`. -/
private abbrev fiberPoint {N : ℕ} (x : B) (e : (Fin (N + 1) → ℂ) ≃L[ℂ] E x)
    (b : ComplexProjectiveSpace N) : TotalSpace (ℙ ℂ V) (ProjectiveBundle ℂ F E V) :=
  ⟨x, (fiberHomeomorph x).symm
    (e.mapProjectivization (ComplexProjectiveSpace.homeomorphProjectivization N b))⟩

private theorem continuous_fiberPoint {N : ℕ} (x : B) (e : (Fin (N + 1) → ℂ) ≃L[ℂ] E x) :
    Continuous (fiberPoint F E V x e) :=
  (FiberBundle.continuous_totalSpaceMk _ _ x).comp
    ((fiberHomeomorph x).symm.continuous.comp (e.mapProjectivization.continuous.comp
      (ComplexProjectiveSpace.homeomorphProjectivization N).continuous))

/-- The inclusion of `CPᴺ` in `P(E)` as the fibre over `x` factors through the fibre. -/
private theorem ofHom_fiberPoint {N : ℕ} (x : B) (e : (Fin (N + 1) → ℂ) ≃L[ℂ] E x) :
    TopCat.ofHom ⟨fiberPoint F E V x e, continuous_fiberPoint x e⟩ =
      (TopCat.isoOfHomeo (X := TopCat.of (ComplexProjectiveSpace N))
        (fiberHomeomorphComplexProjectiveSpace F E V x e)).hom ≫ (projHom ℂ F E V).fiberι x :=
  TopCat.ext fun b ↦ (TopCat.Hom.fiberι_apply (projHom ℂ F E V) x
    (fiberHomeomorphComplexProjectiveSpace F E V x e b)).symm

/-- The tautological line of the image of `b` is the image under `e` of the line `b`. -/
private theorem mem_pullbackTautologicalLine_fiberPoint_iff {N : ℕ} (x : B)
    (e : (Fin (N + 1) → ℂ) ≃L[ℂ] E x) (b : ComplexProjectiveSpace N)
    {v : EuclideanSpace ℂ (Fin (N + 1))} :
    e (WithLp.ofLp v) ∈ pullbackTautologicalLine ℂ F E V (fiberPoint F E V x e b) ↔
      v ∈ (ComplexProjectiveSpace.homeomorphFiniteGrassmannian N b).toEuclidean.starProjection.range
        := by
  obtain ⟨p, rfl⟩ := (ComplexProjectiveSpace.homeomorphProjectivization N).symm.surjective b
  rw [Submodule.range_starProjection, finiteGrassmannian.mem_toEuclidean,
    ComplexProjectiveSpace.coe_homeomorphFiniteGrassmannian_homeomorphProjectivization_symm]
  have h : tautologicalLine (fiberPoint F E V x e
      ((ComplexProjectiveSpace.homeomorphProjectivization N).symm p)) =
        p.submodule.map (e.toLinearEquiv : (Fin (N + 1) → ℂ) →ₗ[ℂ] E x) := by
    refine (tautologicalLine_fiberHomeomorph_symm _).trans ?_
    rw [Homeomorph.apply_symm_apply]
    rw [ContinuousLinearEquiv.coe_mapProjectivization]
    exact Projectivization.submodule_map _ _ _
  refine mem_pullbackTautologicalLine_iff.trans ?_
  rw [h]
  exact e.toLinearEquiv.injective.mem_set_image

/-- The isomorphism `v ↦ e v` from the tautological line of `b` in `ℂᴺ⁺¹` onto the tautological
line of its image in `P(E)`. -/
private def fiberTautologicalEquiv {N : ℕ} (x : B) (e : (Fin (N + 1) → ℂ) ≃L[ℂ] E x)
    (b : ComplexProjectiveSpace N) :
    finiteGrassmannian.Tautological ℂ 1 (N + 1)
        (ComplexProjectiveSpace.homeomorphFiniteGrassmannian N b) ≃L[ℂ]
      TautologicalBundle ℂ F E V (fiberPoint F E V x e b) where
  toFun v := ⟨e (WithLp.ofLp v.val),
    (mem_pullbackTautologicalLine_fiberPoint_iff x e b).2 v.property⟩
  invFun w := ⟨WithLp.toLp 2 (e.symm w.val), (mem_pullbackTautologicalLine_fiberPoint_iff
    (F := F) (V := V) x e b).1 ((e.apply_symm_apply _).symm ▸ w.property)⟩
  map_add' _ _ := Subtype.ext (map_add e _ _)
  map_smul' _ _ := Subtype.ext (map_smul e _ _)
  left_inv _ := Subtype.ext (congrArg (WithLp.toLp 2) (e.symm_apply_apply _))
  right_inv _ := Subtype.ext (e.apply_symm_apply _)
  continuous_toFun := (e.continuous.comp
    ((PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal)).subtype_mk _
  continuous_invFun := ((PiLp.continuous_toLp 2 _).comp
    (e.symm.continuous.comp continuous_subtypeVal)).subtype_mk _

/-- The isomorphism from the Hopf line to the tautological line bundle over the inclusion of the
fibre is continuous on total spaces. -/
private theorem continuous_fiberTautologicalEquiv {N : ℕ} (x : B)
    (e : (Fin (N + 1) → ℂ) ≃L[ℂ] E x) :
    Continuous fun z : TotalSpace ℂ (AssociatedBundle Circle
        (MapFiber (ComplexProjectiveSpace.mk N)) ℂ) ↦
      TotalSpace.mk' (Fin 1 → ℂ) (E := TautologicalBundle ℂ F E V) (fiberPoint F E V x e z.proj)
        (((ComplexProjectiveSpace.hopfLineEquivTautological z.proj).trans
          (fiberTautologicalEquiv x e z.proj)) z.snd) := by
  refine (isEmbedding_totalSpace_subbundle F (Fin 1 → ℂ)
    (pullbackTautologicalLine ℂ F E V)).continuous_iff.2 ?_
  refine (inducing_pullbackTotalSpaceEmbedding F E _).continuous_iff.2
    (((continuous_fiberPoint x e).comp (FiberBundle.continuous_proj _ _)).prodMk ?_)
  exact (FiberBundle.continuous_totalSpaceMk F E x).comp (e.continuous.comp
    ((PiLp.continuous_ofLp 2 _).comp (continuous_snd.comp
      ((isEmbedding_totalSpace_range (Fin 1 → ℂ) _).continuous.comp
        (ComplexProjectiveSpace.continuous_hopfLineEquivTautological N)))))

/-- **The line class generates the cohomology of every fibre**: its restriction to the fibre
`π⁻¹(x)` of `P(E)`, which is `CPᴺ` for `E` of rank `N + 1`, spans `H²(π⁻¹(x); ℤ)`. -/
theorem span_singularCohomologyMap_fiberι_complexLineClass_eq_top (x : B) :
    Submodule.span ℤ
      {TopCat.singularCohomologyMap ((projHom ℂ F E V).fiberι x) 2 (complexLineClass F E V)} =
        ⊤ := by
  rcases (finrank ℂ F).eq_zero_or_pos with hF | hF
  · -- For a bundle of rank zero the fibre is empty.
    have := isEmpty_totalSpace_of_finrank_eq_zero (𝕜 := ℂ) (E := E) (V := V) hF
    have : IsEmpty ((projHom ℂ F E V).fiber x) :=
      ⟨fun y ↦ isEmptyElim (α := TotalSpace (ℙ ℂ V) (ProjectiveBundle ℂ F E V)) y.val⟩
    have := ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_isEmpty
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) ((projHom ℂ F E V).fiber x) 2)
    exact Subsingleton.elim _ _
  obtain ⟨N, hN⟩ := Nat.exists_eq_add_one_of_ne_zero hF.ne'
  have e : (Fin (N + 1) → ℂ) ≃L[ℂ] E x :=
    (ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_fin_fun, hN])).trans
      (VectorBundle.continuousLinearEquivAt ℂ F E x).symm
  -- Pulled back along the homeomorphism with `CPᴺ`, the restriction is `c₁` of the Hopf line.
  have h := singularCohomologyMap_complexLineClass_of_fiberwise
    (g := ⟨fiberPoint F E V x e, continuous_fiberPoint x e⟩)
    (ψ := fun b ↦ (ComplexProjectiveSpace.hopfLineEquivTautological b).trans
      (fiberTautologicalEquiv x e b))
    (continuous_fiberTautologicalEquiv (F := F) (V := V) x e)
  rw [ofHom_fiberPoint, TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply,
    firstChernClass_eq_lineFirstChernClass (finrank_self ℂ),
    ← ComplexProjectiveSpace.hopfLineFirstChernClass_def] at h
  rw [← ModuleCat.span_singleton_apply_eq_top_iff (TopCat.singularCohomologyMap
    (TopCat.isoOfHomeo (X := TopCat.of (ComplexProjectiveSpace N))
      (fiberHomeomorphComplexProjectiveSpace F E V x e)).hom 2), h]
  exact ComplexProjectiveSpace.span_uliftIntegralCohomologyEquiv_hopfLineFirstChernClass_eq_top

/-- **The Leray–Hirsch theorem for the complex line class.** Let `E` be a complex vector bundle of
rank `N + 1` with Hermitian fibre metrics over a compact base `B`, and `a` the line class of its
projectivization `P(E)`. Then every class of `P(E)` is uniquely a sum `∑_{i ≤ N} π^* b_i ⌣ aⁱ` with
`b_i ∈ H^{n - 2i}(B; ℤ)`: the Leray–Hirsch map of the classes `1, a, …, aᴺ` is bijective in every
degree `n`. -/
theorem lerayHirsch_singularCohomologyPow_complexLineClass_bijective [CompactSpace B] {N : ℕ}
    (hN : finrank ℂ F = N + 1) (n : ℕ) :
    Function.Bijective (TopCat.lerayHirsch (projHom ℂ F E V) n
      fun d (i : {i : ℕ // i ≤ N ∧ 2 * i = d}) ↦
        TopCat.singularCohomologyPow (complexLineClass F E V) i.val
          ((mul_comm _ _).trans i.property.2)) :=
  lerayHirsch_singularCohomologyPow_bijective_complex hN (complexLineClass F E V)
    span_singularCohomologyMap_fiberι_complexLineClass_eq_top n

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
  obtain ⟨m, hm⟩ : ∃ m : ℤ, singularCohomologyZeroEval (Classical.arbitrary B) (ξ j) = m :=
    ⟨_, rfl⟩
  have h1 := congrArg (singularCohomologyZeroEval (Classical.arbitrary B))
    ((DirectSum.of_eq_same j _).symm.trans (hj'.trans (DirectSum.add_apply ξ ξ j)))
  rw [singularCohomologyZeroEval_singularCohomologyZeroOne, map_add, hm] at h1
  omega

/-- **The projection of a complex projectivization is injective on integral cohomology.** For a
complex vector bundle `E` of positive rank over a compact base `B`, the projection `P(E) → B`
induces injective maps `Hⁿ(B; ℤ) → Hⁿ(P(E); ℤ)` in every degree, by the Leray–Hirsch theorem for
the line class. -/
theorem singularCohomologyInjective_projHom_complex [CompactSpace B] (h : 0 < finrank ℂ F) :
    TopCat.singularCohomologyInjective (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ))
      (projHom ℂ F E V) :=
  (TopCat.singularCohomologyInjective_iff _).2 <|
    injective_singularCohomologyMap_projHom_complex (Nat.succ_pred_eq_of_pos h).symm
      (complexLineClass F E V) span_singularCohomologyMap_fiberι_complexLineClass_eq_top

/-! ### Line bundles -/

/-- **The line class of a line bundle.** For a complex line bundle `E`, the line class of `P(E)` is
`π^* c₁(E)`, the pullback of the first Chern class of `E` along the projection `π : P(E) → B`. -/
theorem complexLineClass_eq_singularCohomologyMap_projHom (h : finrank ℂ F = 1) :
    complexLineClass F E V = TopCat.singularCohomologyMap (projHom ℂ F E V) 2
      ((TopCat.of B).uliftIntegralCohomologyEquiv 2 (firstChernClass F E)) := by
  -- The tautological line of every point of `P(E)` is the whole fibre of `E`.
  rw [complexLineClass_def, ← TopCat.uliftIntegralCohomologyEquiv_naturality]
  exact congrArg _ (firstChernClass_eq_singularCohomologyMap_of_fiberwise
    (g := proj ℂ F E V) (φ := tautologicalBundleEquivOfFinrankEqOne h)
    (continuous_tautologicalBundleEquivOfFinrankEqOne h))

end Definition

/-! ### Naturality -/

section Naturality

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {E : B → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E]
  [ContinuousFiberNorm F E] [FiniteDimensional ℂ F]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V] [Fact (finrank ℂ V = finrank ℂ F)]
  {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']

/-- **Naturality of the line class.** The map of projectivizations induced by fibrewise isometries
`Φ b : E' b ≃ₗᵢ E (g b)`, continuous on total spaces, pulls the line class of `P(E)` back to the
line class of `P(E')`. -/
theorem singularCohomologyMap_map_complexLineClass {B' : Type} [TopologicalSpace B']
    {E' : B' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℂ (E' x)]
    [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℂ F' E']
    [ContinuousFiberNorm F' E'] [Fact (finrank ℂ V = finrank ℂ F')]
    {g : C(B', B)} {Φ : ∀ b, E' b ≃ₗᵢ[ℂ] E (g b)}
    (hΦ : Continuous fun x : TotalSpace F' E' ↦ TotalSpace.mk' F (g x.proj) (Φ x.proj x.snd)) :
    TopCat.singularCohomologyMap (TopCat.ofHom ⟨map F F' V g Φ, continuous_map g Φ hΦ⟩) 2
      (complexLineClass F E V) = complexLineClass F' E' V :=
  singularCohomologyMap_complexLineClass_of_fiberwise (g := ⟨map F F' V g Φ, continuous_map g Φ hΦ⟩)
    (ψ := mapTautologicalEquiv F g Φ) (continuous_mapTautologicalEquiv (V := V) g Φ hΦ)

/-- **Naturality of the line class for injections.** The map of projectivizations induced by
fibrewise injective linear maps `φ b : E b → E' b`, continuous on total spaces, pulls the line class
of `P(E')` back to the line class of `P(E)`. -/
theorem singularCohomologyMap_mapOfInjective_complexLineClass
    {E' : B → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℂ (E' x)]
    [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℂ F' E']
    [ContinuousFiberNorm F' E'] {V' : Type} [NormedAddCommGroup V'] [InnerProductSpace ℂ V']
    [CompleteSpace V'] [FiniteDimensional ℂ V'] [Fact (finrank ℂ V' = finrank ℂ F')]
    {φ : ∀ b, E b →ₗ[ℂ] E' b} {hφ : ∀ b, Function.Injective (φ b)}
    (hc : Continuous fun v : TotalSpace F E ↦ TotalSpace.mk' F' v.proj (φ v.proj v.snd)) :
    TopCat.singularCohomologyMap (TopCat.ofHom ⟨mapOfInjective F' V' φ hφ,
      continuous_mapOfInjective φ hφ hc⟩) 2 (complexLineClass F' E' V') = complexLineClass F E V :=
  singularCohomologyMap_complexLineClass_of_fiberwise
    (g := ⟨mapOfInjective F' V' φ hφ, continuous_mapOfInjective φ hφ hc⟩)
    (ψ := mapOfInjectiveTautologicalEquiv F' V' φ hφ)
    (continuous_totalSpaceMk_mapOfInjectiveTautologicalEquiv φ hφ hc)

section ModelChange

variable {V' : Type} [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [CompleteSpace V']
  [FiniteDimensional ℂ V'] [Fact (finrank ℂ V' = finrank ℂ F)]

/-- **The change of model space preserves the line class.** Changing the model space of `P(E)`
from `V'` to `V` pulls the line class back to the line class. -/
theorem singularCohomologyMap_modelChange_complexLineClass :
    TopCat.singularCohomologyMap (TopCat.ofHom ⟨modelChange (𝕜 := ℂ) (F := F) (E := E) (V := V') V,
      continuous_modelChange V⟩) 2 (complexLineClass F E V) = complexLineClass F E V' :=
  singularCohomologyMap_complexLineClass_of_fiberwise
    (g := ⟨modelChange V, continuous_modelChange V⟩) (ψ := tautologicalModelChangeEquiv)
    continuous_tautologicalModelChangeEquiv

end ModelChange

end Naturality

/-! ### Direct sums -/

section DirectSum

variable {B : Type} [TopologicalSpace B]
  {F₁ : Type} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [FiniteDimensional ℂ F₁]
  {E₁ : B → Type} [∀ x, NormedAddCommGroup (E₁ x)] [∀ x, InnerProductSpace ℂ (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁] [VectorBundle ℂ F₁ E₁]
  [ContinuousFiberNorm F₁ E₁]
  {F₂ : Type} [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [FiniteDimensional ℂ F₂]
  {E₂ : B → Type} [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, InnerProductSpace ℂ (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂] [VectorBundle ℂ F₂ E₂]
  [ContinuousFiberNorm F₂ E₂]
  {V₁ : Type} [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [CompleteSpace V₁]
  [FiniteDimensional ℂ V₁] [Fact (finrank ℂ V₁ = finrank ℂ F₁)]
  {V₂ : Type} [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂] [CompleteSpace V₂]
  [FiniteDimensional ℂ V₂] [Fact (finrank ℂ V₂ = finrank ℂ F₂)]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V] [Fact (finrank ℂ V = finrank ℂ (F₁ × F₂))]

/-- **The line class restricted to `P(E₁)`.** The inclusion `P(E₁) → P(E₁ ⊕ E₂)` pulls the line
class of `P(E₁ ⊕ E₂)` back to the line class of `P(E₁)`. -/
theorem singularCohomologyMap_inl_complexLineClass :
    TopCat.singularCohomologyMap
      (TopCat.ofHom ⟨inl (𝕜 := ℂ) (F₁ := F₁) (E₁ := E₁) (V₁ := V₁) F₂ E₂ V, continuous_inl⟩) 2
      (complexLineClass (F₁ × F₂) (HermitianSum ℂ E₁ E₂) V) = complexLineClass F₁ E₁ V₁ :=
  singularCohomologyMap_mapOfInjective_complexLineClass
    (φ := fun b ↦ (HermitianSum.inl ℂ E₂ b).toLinearMap)
    (hφ := fun b ↦ (HermitianSum.inl ℂ E₂ b).injective)
    (HermitianSum.continuous_totalSpaceMk_inl F₂)

/-- **The line class restricted to `P(E₂)`.** The inclusion `P(E₂) → P(E₁ ⊕ E₂)` pulls the line
class of `P(E₁ ⊕ E₂)` back to the line class of `P(E₂)`. -/
theorem singularCohomologyMap_inr_complexLineClass :
    TopCat.singularCohomologyMap
      (TopCat.ofHom ⟨inr (𝕜 := ℂ) (F₂ := F₂) (E₂ := E₂) (V₂ := V₂) F₁ E₁ V, continuous_inr⟩) 2
      (complexLineClass (F₁ × F₂) (HermitianSum ℂ E₁ E₂) V) = complexLineClass F₂ E₂ V₂ :=
  singularCohomologyMap_mapOfInjective_complexLineClass
    (φ := fun b ↦ (HermitianSum.inr ℂ E₁ b).toLinearMap)
    (hφ := fun b ↦ (HermitianSum.inr ℂ E₁ b).injective)
    (HermitianSum.continuous_totalSpaceMk_inr F₁)

end DirectSum

end TauCeti.ProjectiveBundle
