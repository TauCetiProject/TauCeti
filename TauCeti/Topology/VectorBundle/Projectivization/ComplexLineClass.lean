/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology.HopfLine
public import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.ComplexProjective
public import TauCeti.Topology.VectorBundle.Projectivization.Tautological
import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Tautological

/-!
# The line class of a complex projective bundle

Let `E → B` be a complex vector bundle of rank `N + 1` with Hermitian fibre metrics, `P(E)` its
projectivization, with projection `π : P(E) → B`, and `H → P(E)` its tautological line bundle, whose
fibre over a line of `E_b` is that line (`TauCeti.ProjectiveBundle.TautologicalBundle`). The
**line class** `a ∈ H²(P(E); ℤ)` (`TauCeti.ProjectiveBundle.complexLineClass`) is the first Chern
class `c₁(H)` (`TauCeti.lineFirstChernClass`), the Euler class of the underlying real plane bundle
of `H` with its complex orientation, read in unit coefficients through
`TopCat.uliftIntegralCohomologyEquiv`.

The line class restricts on every fibre `π⁻¹(x) ≅ CPᴺ` to a generator of `H²(CPᴺ; ℤ)`
(`TauCeti.ProjectiveBundle.span_singularCohomologyMap_fiberι_complexLineClass_eq_top`). This is the
hypothesis of the Leray–Hirsch theorem for `P(E)`, so over a compact base the classes
`1, a, …, aᴺ` are a basis of `H*(P(E); ℤ)` over `H*(B; ℤ)`
(`TauCeti.ProjectiveBundle.lerayHirsch_singularCohomologyPow_complexLineClass_bijective`). The
coordinates of `a^(N + 1)` in this basis are, up to sign, the Chern classes of `E` (Hatcher,
*Vector Bundles and K-Theory*, §3.1).

The restriction is computed by comparison with the Hopf line `S²ᴺ⁺¹ ×_{U(1)} ℂ → CPᴺ`, whose first
Chern class generates `H²(CPᴺ; ℤ)`
(`TauCeti.ComplexProjectiveSpace.span_uliftIntegralCohomologyEquiv_hopfLineFirstChernClass_eq_top`).
A complex-linear isomorphism `ψ : ℂᴺ⁺¹ ≃ E_x` identifies `CPᴺ` with the fibre of `P(E)` over `x`,
`[v] ↦ [ψ v]` (`TauCeti.ProjectiveBundle.complexProjectiveSpaceHomeomorphFiber`). Over `[v]`, for a
unit vector `v`, the Hopf line is the line `ℂ v` of `ℂᴺ⁺¹`, by `[v, w] ↦ w v`
(`TauCeti.ComplexProjectiveSpace.hopfLineEquivTautological`), and `ψ` carries `ℂ v` onto the
tautological line `ℂ ψ v`. The composite `[v, w] ↦ w ψ v` is a complex-linear isomorphism from the
Hopf line onto the tautological line, continuous on total spaces. By naturality of `c₁` under
complex-linear bundle maps (`TauCeti.complexEulerClass_eq_singularCohomologyMap_of_fiberwise`) the
line class pulls back along this identification to the first Chern class of the Hopf line itself,
not its negative
(`TauCeti.ProjectiveBundle.singularCohomologyMap_complexLineClass_eq_hopfLineFirstChernClass`).
For a bundle of rank zero the fibres are empty and there is nothing to prove.

For a line bundle `E` the tautological line of every point of `P(E)` is the whole fibre of `E`, so
`H` is isomorphic to `π^* E` (`TauCeti.ProjectiveBundle.tautologicalBundleEquivOfFinrankEqOne`) and
`a = π^* c₁(E)`
(`TauCeti.ProjectiveBundle.complexLineClass_eq_singularCohomologyMap_of_finrank_eq_one`): the
projective relation of a line reads `a - c₁(E) = 0`.

This file is the complex counterpart of the real line class
`TauCeti.ProjectiveBundle.modTwoLineClass` of
`TauCeti.Topology.VectorBundle.Projectivization.LineClass`, the model for the line-class API, for
the Leray–Hirsch specialization and for the rank-zero argument. The comparison with the Hopf line
is built on the identification of the Hopf line with the tautological line `O(-1)` of `Gr₁(ℂᴺ⁺¹)`
in `TauCeti.Topology.ComplexProjectiveSpace.Hopf.Tautological`
(`TauCeti.ComplexProjectiveSpace.hopfLineEquivTautological` and
`TauCeti.ComplexProjectiveSpace.continuous_hopfLineEquivTautological`), and follows the pattern of
that file.

## Main definitions

* `TauCeti.ProjectiveBundle.complexLineClass`: the line class `a = c₁(H) ∈ H²(P(E); ℤ)`.
* `TauCeti.ProjectiveBundle.complexProjectiveSpaceHomeomorphFiber`: the identification
  `[v] ↦ [ψ v]` of `CPᴺ` with the fibre of `P(E)` over `x`, for a frame `ψ : ℂᴺ⁺¹ ≃ E_x`.

## Main results

* `TauCeti.ProjectiveBundle.singularCohomologyMap_complexLineClass_eq_hopfLineFirstChernClass`:
  the line class restricts on every fibre, identified with `CPᴺ`, to the first Chern class of the
  Hopf line.
* `TauCeti.ProjectiveBundle.span_singularCohomologyMap_fiberι_complexLineClass_eq_top`: the line
  class restricts on every fibre to a generator of its second cohomology.
* `TauCeti.ProjectiveBundle.lerayHirsch_singularCohomologyPow_complexLineClass_bijective`: over a
  compact base, `1, a, …, aᴺ` is a basis of `H*(P(E); ℤ)` over `H*(B; ℤ)`.
* `TauCeti.ProjectiveBundle.complexLineClass_eq_singularCohomologyMap_of_finrank_eq_one`: for a
  line bundle, `a = π^* c₁(E)`.

## References

* A. Hatcher, [*Vector Bundles and K-Theory*](https://pi.math.cornell.edu/~hatcher/VBKT/VB.pdf),
  Section 3.1 (the projective bundle, the class of its tautological line and the definition of the
  Chern classes).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §14 (the canonical line bundle over `CPⁿ` and Chern classes).
* A. Grothendieck, *La théorie des classes de Chern*, Bull. Soc. Math. France 86 (1958), 137–154
  (the projective definition of characteristic classes).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Bundle Module
open scoped LinearAlgebra.Projectivization

namespace TauCeti.ProjectiveBundle

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {E : B → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E]
  [ContinuousFiberNorm F E] [FiniteDimensional ℂ F]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V] [Fact (finrank ℂ V = finrank ℂ F)]

/-! ### The fibre of `P(E)` is `CPᴺ` -/

section HopfLine

open ComplexProjectiveSpace

variable {N : ℕ} (x : B) (ψ : (Fin (N + 1) → ℂ) ≃L[ℂ] E x)

variable (F V) in
/-- **The fibre of `P(E)` is `CPᴺ`.** A complex-linear isomorphism `ψ : ℂᴺ⁺¹ ≃ E_x` identifies
`CPᴺ` with the fibre of the projectivization `P(E)` over `x`, by `[v] ↦ [ψ v]`
(`TauCeti.ProjectiveBundle.coe_complexProjectiveSpaceHomeomorphFiber_apply`). -/
def complexProjectiveSpaceHomeomorphFiber :
    ComplexProjectiveSpace N ≃ₜ (projHom ℂ F E V).fiber x :=
  (homeomorphProjectivization N).trans <| ψ.mapProjectivization.trans <|
    (fiberHomeomorph x).symm.trans <|
      (FiberBundle.totalSpaceMk_isEmbedding (ℙ ℂ V) (ProjectiveBundle ℂ F E V) x).toHomeomorph.trans
        (Homeomorph.setCongr (TotalSpace.range_mk x))

/-- The identification of `CPᴺ` with the fibre of `P(E)` over `x` sends a line `b` of `ℂᴺ⁺¹` to
its image under `ψ`, a line of `E x`, read as a point of `P(E)` over `x`. -/
theorem coe_complexProjectiveSpaceHomeomorphFiber_apply (b : ComplexProjectiveSpace N) :
    (complexProjectiveSpaceHomeomorphFiber F V x ψ b).val =
      ⟨x, (fiberHomeomorph x).symm (ψ.mapProjectivization (homeomorphProjectivization N b))⟩ :=
  (rfl)

variable (F V) in
/-- The map `CPᴺ → P(E)`, `[v] ↦ [ψ v]`, onto the fibre over `x`: the identification of `CPᴺ` with
that fibre, followed by its inclusion. -/
private def fiberEmbedding :
    C(ComplexProjectiveSpace N, TotalSpace (ℙ ℂ V) (ProjectiveBundle ℂ F E V)) where
  toFun b := ⟨x, (fiberHomeomorph x).symm
    (ψ.mapProjectivization (homeomorphProjectivization N b))⟩
  continuous_toFun :=
    continuous_subtypeVal.comp (complexProjectiveSpaceHomeomorphFiber F V x ψ).continuous

private theorem isoOfHomeo_complexProjectiveSpaceHomeomorphFiber_comp_fiberι :
    (TopCat.isoOfHomeo (X := TopCat.of (ComplexProjectiveSpace N))
      (complexProjectiveSpaceHomeomorphFiber F V x ψ)).hom ≫
      (projHom ℂ F E V).fiberι x = TopCat.ofHom (fiberEmbedding F V x ψ) :=
  TopCat.ext fun _ ↦ (ConcreteCategory.comp_apply _ _ _).trans (TopCat.Hom.fiberι_apply _ _ _)

/-! ### The Hopf line over a fibre -/

/-- The tautological line over `[ψ v]` is the image under `ψ` of the line `ℂ v`. -/
private theorem map_coe_homeomorphFiniteGrassmannian (b : ComplexProjectiveSpace N) :
    (homeomorphFiniteGrassmannian N b).val.map (ψ : (Fin (N + 1) → ℂ) →ₗ[ℂ] E x) =
      pullbackTautologicalLine ℂ F E V (fiberEmbedding F V x ψ b) := by
  have h := coe_homeomorphFiniteGrassmannian_homeomorphProjectivization_symm N
    (homeomorphProjectivization N b)
  rw [Homeomorph.symm_apply_apply] at h
  refine SetLike.ext fun v ↦ Iff.trans ?_
    (mem_pullbackTautologicalLine_iff (y := fiberEmbedding F V x ψ b)).symm
  change _ ↔ v ∈ tautologicalLine
    (⟨x, (fiberHomeomorph x).symm (ψ.mapProjectivization (homeomorphProjectivization N b))⟩ :
      TotalSpace (ℙ ℂ V) (ProjectiveBundle ℂ F E V))
  rw [h, tautologicalLine_fiberHomeomorph_symm, ContinuousLinearEquiv.coe_mapProjectivization,
    Projectivization.submodule_map]
  rfl

variable (F V) in
/-- The complex-linear isomorphism `[v, w] ↦ w ψ v` from the Hopf line over `b = [v]` onto the
tautological line over `[ψ v]`: the Hopf line over `b` is the line `ℂ v` of `ℂᴺ⁺¹`
(`TauCeti.ComplexProjectiveSpace.hopfLineEquivTautological`), which `ψ` carries onto the
tautological line `ℂ ψ v`. -/
private def hopfLineEquivTautologicalBundle (b : ComplexProjectiveSpace N) :
    AssociatedBundle Circle (MapFiber (mk N)) ℂ b ≃L[ℂ]
      TautologicalBundle ℂ F E V (fiberEmbedding F V x ψ b) :=
  LinearEquiv.toContinuousLinearEquivOfIsModuleTopology <|
    (hopfLineEquivTautological b).toLinearEquiv.trans <|
      (finiteGrassmannian.tautologicalEquiv ℂ 1 (N + 1) _).trans <|
        ψ.toLinearEquiv.ofSubmodules _ _ (map_coe_homeomorphFiniteGrassmannian x ψ b)

private theorem coe_hopfLineEquivTautologicalBundle {b : ComplexProjectiveSpace N}
    (z : AssociatedBundle Circle (MapFiber (mk N)) ℂ b) :
    (hopfLineEquivTautologicalBundle F V x ψ b z).val =
      ψ (WithLp.ofLp (hopfLineEquivTautological b z : EuclideanSpace ℂ (Fin (N + 1)))) := by
  rw [hopfLineEquivTautologicalBundle, LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology,
    LinearEquiv.trans_apply]
  exact congrArg ψ (finiteGrassmannian.tautologicalEquiv_apply ℂ 1 (N + 1) _ _)

/-- The isomorphisms `[v, w] ↦ w ψ v` are continuous on total spaces: the total space of `H` is a
subspace of that of `π^* E`, and read there the map is the continuous identification of the Hopf
line with the tautological line of `Gr₁(ℂᴺ⁺¹)`
(`TauCeti.ComplexProjectiveSpace.continuous_hopfLineEquivTautological`) followed by `ψ`. -/
private theorem continuous_hopfLineEquivTautologicalBundle :
    Continuous fun z : TotalSpace ℂ (AssociatedBundle Circle (MapFiber (mk N)) ℂ) ↦
      TotalSpace.mk' (Fin 1 → ℂ) (E := TautologicalBundle ℂ F E V)
        (fiberEmbedding F V x ψ z.proj) (hopfLineEquivTautologicalBundle F V x ψ z.proj z.snd) := by
  refine (isEmbedding_totalSpace_subbundle F (Fin 1 → ℂ)
    (pullbackTautologicalLine ℂ F E V)).continuous_iff.2 ?_
  refine (inducing_pullbackTotalSpaceEmbedding F E _).continuous_iff.2 ?_
  refine ((fiberEmbedding F V x ψ).continuous.comp
    (FiberBundle.continuous_proj ℂ (AssociatedBundle Circle (MapFiber (mk N)) ℂ))).prodMk ?_
  refine ((FiberBundle.continuous_totalSpaceMk F E x).comp (ψ.continuous.comp
    ((PiLp.continuous_ofLp 2 _).comp (continuous_snd.comp
      ((isEmbedding_totalSpace_range (Fin 1 → ℂ) _).continuous.comp
        (continuous_hopfLineEquivTautological N)))))).congr fun z ↦ ?_
  exact TotalSpace.ext rfl (heq_of_eq (coe_hopfLineEquivTautologicalBundle x ψ z.snd).symm)

/-- The first Chern class of the Hopf line is the pull-back of `c₁(H)` along `[v] ↦ [ψ v]`. -/
private theorem hopfLineFirstChernClass_eq_singularCohomologyMap :
    hopfLineFirstChernClass N =
      TopCat.singularCohomologyMap (TopCat.ofHom (fiberEmbedding F V x ψ)) 2
        (lineFirstChernClass (Fin 1 → ℂ) (TautologicalBundle ℂ F E V) (finrank_fin_fun ℂ)) := by
  rw [hopfLineFirstChernClass_def, lineFirstChernClass_def, lineFirstChernClass_def]
  exact complexEulerClass_eq_singularCohomologyMap_of_fiberwise _ _
    (continuous_hopfLineEquivTautologicalBundle x ψ)

end HopfLine

/-! ### The tautological line of a line bundle -/

/-- For a line bundle `E`, `c₁(H) = π^* c₁(E)`, with values in `ULift ℤ`: the tautological line
bundle is `π^* E` (`TauCeti.ProjectiveBundle.tautologicalBundleEquivOfFinrankEqOne`). -/
private theorem lineFirstChernClass_tautologicalBundle_of_finrank_eq_one (h : finrank ℂ F = 1) :
    lineFirstChernClass (Fin 1 → ℂ) (TautologicalBundle ℂ F E V) (finrank_fin_fun ℂ) =
      TopCat.singularCohomologyMap (projHom ℂ F E V) 2 (lineFirstChernClass F E h) := by
  rw [lineFirstChernClass_def, lineFirstChernClass_def]
  exact complexEulerClass_eq_singularCohomologyMap_of_fiberwise _ _
    (φ := tautologicalBundleEquivOfFinrankEqOne h) <|
    continuous_tautologicalBundle_inclusion.congr fun p ↦
      congrArg (TotalSpace.mk _) (tautologicalBundleEquivOfFinrankEqOne_apply h p.snd).symm

/-! ### The line class -/

-- The line class is read with the `ℤ`-linear structure `ModuleCat.instLinear` of a category of
-- modules, the structure of `TopCat.uliftIntegralCohomologyEquiv` and of the Leray–Hirsch theorem
-- over a coefficient ring `K` at `K = ℤ`; instance search would otherwise find the structure
-- `Linear.preadditiveIntLinear` of a preadditive category, which the classes with values in
-- `ULift ℤ` above carry.
attribute [local instance 1100] ModuleCat.instLinear

variable (F E V) in
/-- The **line class** `a ∈ H²(P(E); ℤ)` of the complex projectivization `P(E)`: the first Chern
class `c₁(H)` of the tautological line bundle `H`, the Euler class of its underlying real plane
bundle with the complex orientation, read in unit coefficients. -/
def complexLineClass :
    (TopCat.of (TotalSpace (ℙ ℂ V) (ProjectiveBundle ℂ F E V))).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2 :=
  (TopCat.of _).uliftIntegralCohomologyEquiv 2
    (lineFirstChernClass (Fin 1 → ℂ) (TautologicalBundle ℂ F E V) (finrank_fin_fun ℂ))

variable (F E V) in
/-- The line class is the first Chern class of the tautological line bundle, read in unit
coefficients. -/
theorem complexLineClass_def :
    complexLineClass F E V = (TopCat.of _).uliftIntegralCohomologyEquiv 2
      (lineFirstChernClass (Fin 1 → ℂ) (TautologicalBundle ℂ F E V) (finrank_fin_fun ℂ)) :=
  (rfl)

/-- **The line class restricts on a fibre to the Hopf class.** Pulled back to `CPᴺ` along the
identification `[v] ↦ [ψ v]` of `CPᴺ` with the fibre of `P(E)` over `x`
(`TauCeti.ProjectiveBundle.complexProjectiveSpaceHomeomorphFiber`), the line class `a = c₁(H)` is
the first Chern class of the Hopf line `S²ᴺ⁺¹ ×_{U(1)} ℂ`, read in unit coefficients, and not its
negative. -/
theorem singularCohomologyMap_complexLineClass_eq_hopfLineFirstChernClass {N : ℕ}
    (x : B) (ψ : (Fin (N + 1) → ℂ) ≃L[ℂ] E x) :
    TopCat.singularCohomologyMap
        ((TopCat.isoOfHomeo (X := TopCat.of (ComplexProjectiveSpace N))
          (complexProjectiveSpaceHomeomorphFiber F V x ψ)).hom ≫ (projHom ℂ F E V).fiberι x) 2
        (complexLineClass F E V) =
      (TopCat.of (ComplexProjectiveSpace N)).uliftIntegralCohomologyEquiv 2
        (ComplexProjectiveSpace.hopfLineFirstChernClass N) := by
  rw [isoOfHomeo_complexProjectiveSpaceHomeomorphFiber_comp_fiberι, complexLineClass_def,
    ← TopCat.uliftIntegralCohomologyEquiv_naturality,
    ← hopfLineFirstChernClass_eq_singularCohomologyMap]

/-- **The line class generates the cohomology of every fibre**: its restriction to the fibre
`π⁻¹(x)` of `P(E)`, which is `CPᴺ` for `E` of rank `N + 1`, spans `H²(π⁻¹(x); ℤ)`. -/
theorem span_singularCohomologyMap_fiberι_complexLineClass_eq_top (x : B) :
    Submodule.span ℤ {(TopCat.singularCohomologyMap ((projHom ℂ F E V).fiberι x) 2
      (complexLineClass F E V))} = ⊤ := by
  rcases (finrank ℂ F).eq_zero_or_pos with hF | hF
  · -- For a bundle of rank zero the fibre is empty.
    have := isEmpty_totalSpace_of_finrank_eq_zero (E := E) (V := V) hF
    have : IsEmpty ((projHom ℂ F E V).fiber x) :=
      ⟨fun y ↦ isEmptyElim (α := TotalSpace (ℙ ℂ V) (ProjectiveBundle ℂ F E V)) y.val⟩
    have := ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_isEmpty
      (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ) (M := 𝟙_ (ModuleCat.{0} ℤ))
      ((projHom ℂ F E V).fiber x) 2)
    exact Subsingleton.elim _ _
  obtain ⟨N, hN⟩ := Nat.exists_eq_add_one_of_ne_zero hF.ne'
  -- Identify the fibre with `CPᴺ` through a complex-linear isomorphism `ψ : ℂᴺ⁺¹ ≃ E x`.
  let ψ : (Fin (N + 1) → ℂ) ≃L[ℂ] E x :=
    (ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_fin_fun, hN])).trans
      (VectorBundle.continuousLinearEquivAt ℂ F E x).symm
  -- Pulled back to `CPᴺ`, the line class is the first Chern class of the Hopf line, a generator.
  have h := ComplexProjectiveSpace.span_uliftIntegralCohomologyEquiv_hopfLineFirstChernClass_eq_top
    (n := N)
  rw [← singularCohomologyMap_complexLineClass_eq_hopfLineFirstChernClass (F := F)
    (V := V) x ψ, TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply] at h
  exact (ModuleCat.span_singleton_apply_eq_top_iff _).1 h

/-- **The Leray–Hirsch theorem for the line class.** Let `E` be a complex vector bundle of rank
`N + 1` with Hermitian fibre metrics over a compact base `B`, and `a` the line class of its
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

/-- **The line class of a line bundle.** For a complex line bundle `E`, the tautological line of
every point of `P(E)` is the whole fibre of `E`, so the line class is the pull-back `a = π^* c₁(E)`
of the first Chern class of `E`, read in unit coefficients. -/
theorem complexLineClass_eq_singularCohomologyMap_of_finrank_eq_one (h : finrank ℂ F = 1) :
    complexLineClass F E V = TopCat.singularCohomologyMap (projHom ℂ F E V) 2
      ((TopCat.of B).uliftIntegralCohomologyEquiv 2 (lineFirstChernClass F E h)) := by
  rw [complexLineClass_def, ← TopCat.uliftIntegralCohomologyEquiv_naturality,
    lineFirstChernClass_tautologicalBundle_of_finrank_eq_one]

end TauCeti.ProjectiveBundle
