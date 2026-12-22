/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology.HopfLine
public import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.ComplexProjective
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FiberwiseEquiv
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
public import TauCeti.Topology.VectorBundle.Projectivization.Tautological
import TauCeti.Topology.VectorBundle.Projectivization.NonzeroVector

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
`[v] ↦ [ψ v]`. Over `[v]`, for a unit vector `v`, the map `[v, w] ↦ w ψ v` is a complex-linear
isomorphism from the Hopf line onto the tautological line `ℂ ψ v`, well defined since
`[u v, w] ↦ w ψ (u v) = (u w) ψ v`, and continuous on total spaces. By naturality of `c₁` under
complex-linear bundle maps (`TauCeti.complexEulerClass_eq_singularCohomologyMap_of_fiberwise`) the
line class pulls back along this identification to the first Chern class of the Hopf line. For a
bundle of rank zero the fibres are empty and there is nothing to prove.

For a line bundle `E` the tautological line of every point of `P(E)` is the whole fibre of `E`, so
`H` is isomorphic to `π^* E` and `a = π^* c₁(E)`
(`TauCeti.ProjectiveBundle.complexLineClass_eq_singularCohomologyMap_of_finrank_eq_one`): the
projective relation of a line reads `a - c₁(E) = 0`.

## Main definitions

* `TauCeti.ProjectiveBundle.complexLineClass`: the line class `a = c₁(H) ∈ H²(P(E); ℤ)`.

## Main results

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

open CategoryTheory MonoidalCategory Bundle Module MulOpposite
open scoped LinearAlgebra.Projectivization

namespace TauCeti.ProjectiveBundle

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {E : B → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E]
  [ContinuousFiberNorm F E] [FiniteDimensional ℂ F]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V] [Fact (finrank ℂ V = finrank ℂ F)]

/-! ### The Hopf line over a fibre -/

section HopfLine

open ComplexProjectiveSpace

variable {N : ℕ} (x : B) (ψ : (Fin (N + 1) → ℂ) ≃L[ℂ] E x)

variable (F V) in
/-- The map `CPᴺ → P(E)`, `[v] ↦ [ψ v]`, onto the fibre over `x`. -/
private def fiberEmbedding :
    C(ComplexProjectiveSpace N, TotalSpace (ℙ ℂ V) (ProjectiveBundle ℂ F E V)) where
  toFun b := ⟨x, (fiberHomeomorph x).symm
    (ψ.mapProjectivization (homeomorphProjectivization N b))⟩
  continuous_toFun :=
    (FiberBundle.continuous_totalSpaceMk (ℙ ℂ V) (ProjectiveBundle ℂ F E V) x).comp
      ((fiberHomeomorph x).symm.continuous.comp
        (ψ.mapProjectivization.continuous.comp (homeomorphProjectivization N).continuous))

private theorem fiberEmbedding_apply (b : ComplexProjectiveSpace N) :
    fiberEmbedding F V x ψ b = ⟨x, (fiberHomeomorph x).symm
      (ψ.mapProjectivization (homeomorphProjectivization N b))⟩ :=
  (rfl)

/-- For a unit vector `v`, the vector `ψ v` lies on the tautological line over `[ψ v]`. -/
private theorem hopfVector_mem {b : ComplexProjectiveSpace N} (p : MapFiber (mk N) b) :
    ψ (WithLp.ofLp (p.val : EuclideanSpace ℂ (Fin (N + 1)))) ∈
      pullbackTautologicalLine ℂ F E V (fiberEmbedding F V x ψ b) := by
  obtain ⟨v, rfl⟩ := p
  refine mem_pullbackTautologicalLine_iff.2 (?_ : _ ∈ tautologicalLine
    (⟨x, (fiberHomeomorph x).symm (ψ.mapProjectivization (homeomorphProjectivization N (mk N v)))⟩ :
      TotalSpace (ℙ ℂ V) (ProjectiveBundle ℂ F E V)))
  rw [tautologicalLine_fiberHomeomorph_symm, homeomorphProjectivization_mk,
    ContinuousLinearEquiv.coe_mapProjectivization, Projectivization.map_mk,
    Projectivization.submodule_mk]
  exact Submodule.mem_span_singleton_self _

variable (F V) in
/-- The vector `ψ v` of a point `v` of the Hopf fibre over `b`, as a vector of the tautological line
over `[ψ v]`. -/
private def hopfVector {b : ComplexProjectiveSpace N} (p : MapFiber (mk N) b) :
    TautologicalBundle ℂ F E V (fiberEmbedding F V x ψ b) :=
  ⟨ψ (WithLp.ofLp (p.val : EuclideanSpace ℂ (Fin (N + 1)))), hopfVector_mem x ψ p⟩

private theorem coe_hopfVector {b : ComplexProjectiveSpace N} (p : MapFiber (mk N) b) :
    ((hopfVector F V x ψ p).val : E x) =
      ψ (WithLp.ofLp (p.val : EuclideanSpace ℂ (Fin (N + 1)))) :=
  (rfl)

/-- Moving a point of the Hopf fibre by `u ∈ U(1)` multiplies its vector by `u`. -/
private theorem hopfVector_op_smul {b : ComplexProjectiveSpace N} (u : Circle)
    (p : MapFiber (mk N) b) :
    hopfVector F V x ψ (op u • p) = (u : ℂ) • hopfVector F V x ψ p := by
  refine Subtype.ext ?_
  rw [SetLike.val_smul, coe_hopfVector, coe_hopfVector, MapFiber.coe_smul,
    hopfRightAction_op_smul, Circle.coe_smul_sphere, WithLp.ofLp_smul, map_smul]
  -- The two sides are the same vector of `E x`, scaled through the module structures of `E x` and
  -- of the fibre `(π^* E) [ψ v] = E x` of the pullback, which agree definitionally.
  rfl

private theorem hopfVector_ne_zero {b : ComplexProjectiveSpace N} (p : MapFiber (mk N) b) :
    hopfVector F V x ψ p ≠ 0 := fun h ↦ by
  have h' : ψ (WithLp.ofLp (p.val : EuclideanSpace ℂ (Fin (N + 1)))) = 0 :=
    congrArg Subtype.val h
  rw [map_eq_zero_iff _ ψ.injective, WithLp.ofLp_eq_zero] at h'
  simpa [h'] using norm_eq_of_mem_sphere p.val

variable (F V) in
/-- The linear map `[v, w] ↦ w ψ v` from the Hopf line over `b` to the tautological line over
`[ψ v]`, descended from the equivariant family `w ↦ w ψ v` indexed by the Hopf fibre. -/
private def hopfLineToTautological (b : ComplexProjectiveSpace N) :
    AssociatedBundle Circle (MapFiber (mk N)) ℂ b →ₗ[ℂ]
      TautologicalBundle ℂ F E V (fiberEmbedding F V x ψ b) :=
  AssociatedBundle.descendLinearMap ℂ Circle (MapFiber (mk N))
    fun p ↦ LinearMap.toSpanSingleton ℂ _ (hopfVector F V x ψ p)

private theorem hopfLineToTautological_mk {b : ComplexProjectiveSpace N} (p : MapFiber (mk N) b)
    (w : ℂ) : hopfLineToTautological F V x ψ b (AssociatedBundle.mk Circle p w) =
      w • hopfVector F V x ψ p :=
  AssociatedBundle.descendLinearMap_mk (fun p u w ↦ by
    rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, hopfVector_op_smul,
      smul_smul, Circle.smul_def, smul_eq_mul, mul_comm]) p w

private theorem injective_hopfLineToTautological (b : ComplexProjectiveSpace N) :
    Function.Injective (hopfLineToTautological F V x ψ b) :=
  AssociatedBundle.descendLinearMap_injective fun p ↦ smul_left_injective ℂ
    (hopfVector_ne_zero (F := F) (V := V) x ψ p)

variable (F V) in
/-- The complex-linear isomorphism `[v, w] ↦ w ψ v` from the Hopf line over `b` onto the
tautological line over `[ψ v]`: an injective linear map between lines. -/
private def hopfLineEquivTautological (b : ComplexProjectiveSpace N) :
    AssociatedBundle Circle (MapFiber (mk N)) ℂ b ≃L[ℂ]
      TautologicalBundle ℂ F E V (fiberEmbedding F V x ψ b) :=
  LinearEquiv.toContinuousLinearEquivOfIsModuleTopology <|
    (hopfLineToTautological F V x ψ b).linearEquivOfInjective
      (injective_hopfLineToTautological (F := F) (V := V) x ψ b) <|
      (AssociatedBundle.finrank_eq ℂ Circle ℂ (MapFiber (mk N)) b).trans <|
        (finrank_self ℂ).trans (finrank_tautologicalBundle _).symm

private theorem coe_hopfLineEquivTautological_mk {b : ComplexProjectiveSpace N}
    (p : MapFiber (mk N) b) (w : ℂ) :
    (hopfLineEquivTautological F V x ψ b (AssociatedBundle.mk Circle p w)).val =
      w • ψ (WithLp.ofLp (p.val : EuclideanSpace ℂ (Fin (N + 1)))) := by
  rw [hopfLineEquivTautological, LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology,
    LinearMap.linearEquivOfInjective_apply, hopfLineToTautological_mk, SetLike.val_smul,
    coe_hopfVector]
  -- As in `hopfVector_op_smul`, the scalar actions on `E x` and on the fibre of the pullback agree
  -- definitionally.
  rfl

/-- The isomorphisms `[v, w] ↦ w ψ v` are continuous on total spaces: the total space of the Hopf
line is an open quotient of `S²ᴺ⁺¹ × ℂ`, the total space of `H` is a subspace of that of `π^* E`,
and read in these the map is `(v, w) ↦ ([ψ v], w ψ v)`. -/
private theorem continuous_hopfLineEquivTautological :
    Continuous fun z : TotalSpace ℂ (AssociatedBundle Circle (MapFiber (mk N)) ℂ) ↦
      TotalSpace.mk' (Fin 1 → ℂ) (E := TautologicalBundle ℂ F E V)
        (fiberEmbedding F V x ψ z.proj) (hopfLineEquivTautological F V x ψ z.proj z.snd) := by
  refine (AssociatedBundle.isOpenQuotientMap_totalSpaceMk_mk Circle (MapFiber (mk N))
    ℂ).continuous_comp_iff.1 ?_
  refine (isEmbedding_totalSpace_subbundle F (Fin 1 → ℂ)
    (pullbackTautologicalLine ℂ F E V)).continuous_iff.2 ?_
  refine (inducing_pullbackTotalSpaceEmbedding F E _).continuous_iff.2 ?_
  have hv : Continuous fun q : TotalSpace Circle (MapFiber (mk N)) ↦
      (q.snd.val : EuclideanSpace ℂ (Fin (N + 1))) :=
    continuous_subtypeVal.comp ((MapFiber.totalSpaceHomeomorph Circle (mk N)).continuous.congr
      MapFiber.totalSpaceHomeomorph_apply)
  refine ((fiberEmbedding F V x ψ).continuous.comp
    ((FiberBundle.continuous_proj Circle (MapFiber (mk N))).comp continuous_fst)).prodMk ?_
  refine ((FiberBundle.continuous_totalSpaceMk F E x).comp (continuous_snd.smul
    (ψ.continuous.comp ((PiLp.continuous_ofLp 2 _).comp (hv.comp continuous_fst))))).congr
      fun q ↦ ?_
  exact TotalSpace.ext rfl (heq_of_eq (coe_hopfLineEquivTautological_mk x ψ q.1.snd q.2).symm)

/-- The first Chern class of the Hopf line is the pull-back of `c₁(H)` along `[v] ↦ [ψ v]`. -/
private theorem hopfLineFirstChernClass_eq_singularCohomologyMap :
    hopfLineFirstChernClass N =
      TopCat.singularCohomologyMap (TopCat.ofHom (fiberEmbedding F V x ψ)) 2
        (lineFirstChernClass (Fin 1 → ℂ) (TautologicalBundle ℂ F E V) (finrank_fin_fun ℂ)) := by
  rw [hopfLineFirstChernClass_def, lineFirstChernClass_def, lineFirstChernClass_def]
  exact complexEulerClass_eq_singularCohomologyMap_of_fiberwise _ _
    (continuous_hopfLineEquivTautological x ψ)

/-! ### The fibre of `P(E)` is `CPᴺ` -/

/-- The map `[v] ↦ [ψ v]`, into the fibre of `P(E)` over `x`. -/
private def toFiber : C(ComplexProjectiveSpace N, (projHom ℂ F E V).fiber x) :=
  ⟨fun b ↦ ⟨fiberEmbedding F V x ψ b, rfl⟩, (fiberEmbedding F V x ψ).continuous.subtype_mk _⟩

private theorem bijective_toFiber : Function.Bijective (toFiber (F := F) (V := V) x ψ) := by
  refine ⟨fun b b' h ↦ ?_, fun y ↦ ?_⟩
  · have h' : fiberEmbedding F V x ψ b = fiberEmbedding F V x ψ b' := congrArg Subtype.val h
    rw [fiberEmbedding_apply, fiberEmbedding_apply, TotalSpace.mk_inj] at h'
    exact (homeomorphProjectivization N).injective
      (ψ.mapProjectivization.injective ((fiberHomeomorph x).symm.injective h'))
  · obtain ⟨⟨b, z⟩, hb⟩ := y
    obtain rfl : b = x := hb
    refine ⟨(homeomorphProjectivization N).symm
      (ψ.mapProjectivization.symm (fiberHomeomorph b z)), Subtype.ext ?_⟩
    simp [toFiber, fiberEmbedding_apply]

/-- The fibre of `P(E)` over `x` is Hausdorff: the chart of `P(E)` at `x` identifies it with
`ℙ ℂ V`. -/
private theorem t2Space_fiber : T2Space ((projHom ℂ F E V).fiber x) :=
  ((trivializationAt (ℙ ℂ V) (ProjectiveBundle ℂ F E V) x).preimageSingletonHomeomorph
    (FiberBundle.mem_baseSet_trivializationAt' x)).isEmbedding.t2Space

/-- The map `[v] ↦ [ψ v]` is a homeomorphism from `CPᴺ` onto the fibre of `P(E)` over `x`: a
continuous bijection from a compact space to a Hausdorff one. -/
private def fiberHomeomorphComplexProjectiveSpace :
    ComplexProjectiveSpace N ≃ₜ (projHom ℂ F E V).fiber x :=
  haveI := t2Space_fiber (F := F) (E := E) (V := V) x
  (toFiber x ψ).continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (bijective_toFiber x ψ))

private theorem fiberHomeomorphComplexProjectiveSpace_comp_fiberι :
    (TopCat.isoOfHomeo (X := TopCat.of (ComplexProjectiveSpace N))
      (fiberHomeomorphComplexProjectiveSpace (F := F) (V := V) x ψ)).hom ≫
      (projHom ℂ F E V).fiberι x = TopCat.ofHom (fiberEmbedding F V x ψ) :=
  TopCat.ext fun _ ↦ (ConcreteCategory.comp_apply _ _ _).trans (TopCat.Hom.fiberι_apply _ _ _)

end HopfLine

/-! ### The tautological line of a line bundle -/

/-- For a line bundle `E`, the tautological line of a point of `P(E)` is the whole fibre of `E`
over its base point: the inclusion of the tautological line is an isomorphism. -/
private def tautologicalBundleEquivOfFinrankEqOne (h : finrank ℂ F = 1)
    (y : TotalSpace (ℙ ℂ V) (ProjectiveBundle ℂ F E V)) :
    TautologicalBundle ℂ F E V y ≃L[ℂ] E (proj ℂ F E V y) :=
  LinearEquiv.toContinuousLinearEquiv <| LinearEquiv.ofBijective
    (pullbackTautologicalLine ℂ F E V y).subtype
    ⟨Subtype.val_injective, fun v ↦ ⟨⟨v, mem_pullbackTautologicalLine_iff.2 <| by
      rw [tautologicalLine_eq_top_of_finrank_eq_one h]
      exact Submodule.mem_top⟩, rfl⟩⟩

/-- For a line bundle `E`, `c₁(H) = π^* c₁(E)`, with values in `ULift ℤ`. -/
private theorem lineFirstChernClass_tautologicalBundle_of_finrank_eq_one (h : finrank ℂ F = 1) :
    lineFirstChernClass (Fin 1 → ℂ) (TautologicalBundle ℂ F E V) (finrank_fin_fun ℂ) =
      TopCat.singularCohomologyMap (projHom ℂ F E V) 2 (lineFirstChernClass F E h) := by
  rw [lineFirstChernClass_def, lineFirstChernClass_def]
  exact complexEulerClass_eq_singularCohomologyMap_of_fiberwise _ _
    (φ := tautologicalBundleEquivOfFinrankEqOne h) continuous_tautologicalBundle_inclusion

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
      ((trivializationAt F E x).continuousLinearEquivAt ℂ x
        (FiberBundle.mem_baseSet_trivializationAt' x)).symm
  -- Pulled back to `CPᴺ`, the line class is the first Chern class of the Hopf line, a generator.
  have h : Submodule.span ℤ {(TopCat.singularCohomologyMap
      (TopCat.ofHom (fiberEmbedding F V x ψ)) 2 (complexLineClass F E V))} = ⊤ := by
    rw [complexLineClass_def, ← TopCat.uliftIntegralCohomologyEquiv_naturality,
      ← hopfLineFirstChernClass_eq_singularCohomologyMap]
    exact ComplexProjectiveSpace.span_uliftIntegralCohomologyEquiv_hopfLineFirstChernClass_eq_top
  rw [← fiberHomeomorphComplexProjectiveSpace_comp_fiberι x ψ, TopCat.singularCohomologyMap_comp,
    ConcreteCategory.comp_apply] at h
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
