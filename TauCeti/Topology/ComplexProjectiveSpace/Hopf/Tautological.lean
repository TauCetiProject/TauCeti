/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ComplexProjectiveSpace.Grassmannian
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Torus.Character
public import TauCeti.Topology.Grassmannian.Tautological

/-!
# The Hopf line is the tautological line `O(-1)`

The Hopf bundle `S²ⁿ⁺¹ → CPⁿ` is a principal `U(1)`-bundle for the right action `v · u = u • v`
(`TauCeti.ComplexProjectiveSpace.hopfPrincipalBundle`), and its line `S²ⁿ⁺¹ ×_{U(1)} ℂ` identifies
`[v · u, w]` with `[v, u w]`. Through the homeomorphism `CPⁿ ≃ₜ Gr₁(ℂⁿ⁺¹)`, `[v] ↦ ℂ ∙ v`
(`TauCeti.ComplexProjectiveSpace.homeomorphFiniteGrassmannian`), the point `[v]` of `CPⁿ` is the
line `ℂ ∙ v`, the fibre over it of the tautological line bundle
`O(-1) = TauCeti.finiteGrassmannian.Tautological ℂ 1 (n + 1)`. This file proves that the Hopf line
is `O(-1)`: the map

`[v, w] ↦ w v`

is well defined, since `[v · u, w] ↦ w (u v) = (u w) v`, and is a fibrewise complex-linear
isomorphism from the Hopf line over `[v]` onto the line `ℂ ∙ v`
(`TauCeti.ComplexProjectiveSpace.hopfLineEquivTautological`), continuous on total spaces
(`TauCeti.ComplexProjectiveSpace.continuous_hopfLineEquivTautological`). Hence the first
Chern class `c = c₁(S²ⁿ⁺¹ ×_{U(1)} ℂ)` of the Hopf line
(`TauCeti.ComplexProjectiveSpace.hopfLineFirstChernClass`) is the first Chern class of the
tautological line, pulled back to `CPⁿ`
(`TauCeti.ComplexProjectiveSpace.hopfLineFirstChernClass_eq_tautological`):

`c = c₁(O(-1))`.

On the finite models `ETₙ = (S²ⁿ⁺¹)^ι → BTₙ = (CPⁿ)^ι` of the universal bundle of the torus
`T = (S¹)^ι` (`TauCeti.ComplexProjectiveSpace.torusModelPrincipalBundle`), the line of the
coordinate character `χᵢ(t) = tᵢ` has class `pᵢ^* c`, for the projection `pᵢ : (CPⁿ)^ι → CPⁿ`
(`TauCeti.ComplexProjectiveSpace.characterFirstChernClass_torusModel_torusCoordinate`). Therefore
it is the class of the pulled back tautological line `pᵢ^* O(-1)`
(`characterFirstChernClass_torusModel_torusCoordinate_eq_tautological`, in the namespace
`TauCeti.ComplexProjectiveSpace`), the dual character `χᵢ⁻¹` has class `-pᵢ^* c₁(O(-1))`, and the
character of weight `a ∈ ℤ^ι` has class `∑ᵢ aᵢ pᵢ^* c₁(O(-1))`. With the hyperplane class
`hᵢ = c₁(pᵢ^* O(1))`, the class of the dual line, this is the sign convention `uᵢ = -hᵢ` for the
classes `uᵢ` of the coordinate characters, which generate the cohomology of `BT`; the comparison of
`c₁(O(1))` with `-c₁(O(-1))` is not made here.

## Main definitions

* `TauCeti.ComplexProjectiveSpace.hopfLineEquivTautological b`: the isomorphism `[v, w] ↦ w v` from
  the fibre over `b` of the Hopf line onto the fibre of `O(-1)` over the line of `b`.

## Main results

* `TauCeti.ComplexProjectiveSpace.coe_hopfLineEquivTautological_mk`: the formula `[v, w] ↦ w v`.
* `TauCeti.ComplexProjectiveSpace.continuous_hopfLineEquivTautological`: the isomorphism is
  continuous on total spaces.
* `TauCeti.ComplexProjectiveSpace.hopfLineFirstChernClass_eq_tautological`: `c₁` of the Hopf line
  is `c₁(O(-1))`.
* `characterFirstChernClass_torusModel_torusCoordinate_eq_tautological`, in the namespace
  `TauCeti.ComplexProjectiveSpace`: the line of the coordinate character `χᵢ` on the finite torus
  model has the class of `pᵢ^* O(-1)`.
* `TauCeti.ComplexProjectiveSpace.characterFirstChernClass_torusModel_prod_zpow_eq_tautological`:
  the line of the character of weight `a` has class `∑ᵢ aᵢ pᵢ^* c₁(O(-1))`.

## References

* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press (1974), §14 (the canonical line bundle over `CPⁿ` and its first Chern
  class).
* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 17, §3 (the canonical line bundle as the line of the Hopf bundle).
* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §2 (the classes of weight lines on `BT`).
-/

public section

noncomputable section

open Bundle Metric Module MulOpposite

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

/-- A unit vector `v` lies on the tautological line over `[v]`: through `CPⁿ ≃ₜ Gr₁(ℂⁿ⁺¹)`, the
point `[v]` is the line `ℂ ∙ v`. -/
private theorem coe_mem_tautological {b : ComplexProjectiveSpace n} (p : MapFiber (mk n) b) :
    (p.val : EuclideanSpace ℂ (Fin (n + 1))) ∈
      (homeomorphFiniteGrassmannian n b).toEuclidean.starProjection.range := by
  obtain ⟨v, rfl⟩ := p
  rw [Submodule.range_starProjection, finiteGrassmannian.mem_toEuclidean,
    coe_homeomorphFiniteGrassmannian_mk]
  exact Submodule.mem_span_singleton_self _

/-- The unit vector `v` of a point of the Hopf fibre over `b`, as a vector of the tautological
line over `b`. -/
private def tautologicalVector {b : ComplexProjectiveSpace n} (p : MapFiber (mk n) b) :
    finiteGrassmannian.Tautological ℂ 1 (n + 1) (homeomorphFiniteGrassmannian n b) :=
  ⟨p.val, coe_mem_tautological p⟩

private theorem coe_tautologicalVector {b : ComplexProjectiveSpace n} (p : MapFiber (mk n) b) :
    (tautologicalVector p : EuclideanSpace ℂ (Fin (n + 1))) = p.val :=
  (rfl)

/-- Moving a point of the Hopf fibre by `u ∈ U(1)` multiplies its vector by `u`. -/
private theorem tautologicalVector_op_smul {b : ComplexProjectiveSpace n} (u : Circle)
    (p : MapFiber (mk n) b) : tautologicalVector (op u • p) = (u : ℂ) • tautologicalVector p :=
  Subtype.ext <| by
    rw [SetLike.val_smul, coe_tautologicalVector, coe_tautologicalVector, MapFiber.coe_smul,
      hopfRightAction_op_smul, Circle.coe_smul_sphere]

/-- The vector of a point of the Hopf fibre is not zero: it is a unit vector. -/
private theorem tautologicalVector_ne_zero {b : ComplexProjectiveSpace n}
    (p : MapFiber (mk n) b) : tautologicalVector p ≠ 0 := fun h ↦ by
  have h' : (p.val : EuclideanSpace ℂ (Fin (n + 1))) = 0 := by
    rw [← coe_tautologicalVector, h, ZeroMemClass.coe_zero]
  simpa [h'] using norm_eq_of_mem_sphere p.val

/-- The linear map `[v, w] ↦ w v` from the Hopf line over `b` to the tautological line over `b`,
descended from the equivariant family `w ↦ w v` indexed by the Hopf fibre. -/
private def hopfLineToTautological (b : ComplexProjectiveSpace n) :
    AssociatedBundle Circle (MapFiber (mk n)) ℂ b →ₗ[ℂ]
      finiteGrassmannian.Tautological ℂ 1 (n + 1) (homeomorphFiniteGrassmannian n b) :=
  AssociatedBundle.descendLinearMap ℂ Circle (MapFiber (mk n))
    fun p ↦ LinearMap.toSpanSingleton ℂ _ (tautologicalVector p)

/-- The family `w ↦ w v` is equivariant: `w (u v) = (u w) v`. -/
private theorem toSpanSingleton_tautologicalVector_op_smul {b : ComplexProjectiveSpace n}
    (p : MapFiber (mk n) b) (u : Circle) (w : ℂ) :
    LinearMap.toSpanSingleton ℂ _ (tautologicalVector (op u • p)) w =
      LinearMap.toSpanSingleton ℂ _ (tautologicalVector p) (u • w) := by
  rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply,
    tautologicalVector_op_smul, smul_smul, Circle.smul_def, smul_eq_mul, mul_comm]

private theorem hopfLineToTautological_mk {b : ComplexProjectiveSpace n} (p : MapFiber (mk n) b)
    (w : ℂ) : hopfLineToTautological b (AssociatedBundle.mk Circle p w) =
      w • tautologicalVector p :=
  AssociatedBundle.descendLinearMap_mk
    (fun p u w ↦ toSpanSingleton_tautologicalVector_op_smul p u w) p w

private theorem injective_hopfLineToTautological (b : ComplexProjectiveSpace n) :
    Function.Injective (hopfLineToTautological b) :=
  AssociatedBundle.descendLinearMap_injective fun p ↦ smul_left_injective ℂ
    (tautologicalVector_ne_zero p)

/-- The fibres of `O(-1)` are finite-dimensional and Hausdorff, so they carry the module topology.
This is the instance with which `hopfLineEquivTautological` is made continuous, so that
`LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology` rewrites it. -/
private instance instIsModuleTopologyTautological
    (x : finiteGrassmannian ℂ 1 (n + 1)) :
    IsModuleTopology ℂ (finiteGrassmannian.Tautological ℂ 1 (n + 1) x) :=
  isModuleTopologyOfFiniteDimensional

/-- **The Hopf line is the tautological line.** Over a point `b` of `CPⁿ`, the map `[v, w] ↦ w v` is
a complex-linear isomorphism from the fibre of the Hopf line `S²ⁿ⁺¹ ×_{U(1)} ℂ` onto the fibre of
the tautological line bundle `O(-1)` over the line of `b` under `CPⁿ ≃ₜ Gr₁(ℂⁿ⁺¹)`
(`TauCeti.ComplexProjectiveSpace.coe_hopfLineEquivTautological_mk`). -/
def hopfLineEquivTautological (b : ComplexProjectiveSpace n) :
    AssociatedBundle Circle (MapFiber (mk n)) ℂ b ≃L[ℂ]
      finiteGrassmannian.Tautological ℂ 1 (n + 1) (homeomorphFiniteGrassmannian n b) :=
  -- The fibres of the Hopf line carry the module topology by
  -- `TauCeti.AssociatedBundle.instIsModuleTopology`, those of `O(-1)` by
  -- `instIsModuleTopologyTautological` above.
  LinearEquiv.toContinuousLinearEquivOfIsModuleTopology <|
    (hopfLineToTautological b).linearEquivOfInjective (injective_hopfLineToTautological b) <|
      (AssociatedBundle.finrank_eq ℂ Circle ℂ (MapFiber (mk n)) b).trans <| (finrank_self ℂ).trans
        ((finiteGrassmannian.tautologicalEquiv ℂ 1 (n + 1) _).finrank_eq.trans
          (homeomorphFiniteGrassmannian n b).property).symm

/-- **The Hopf line is the tautological line, in a frame**: `[v, w] ↦ w v`. -/
@[simp]
theorem coe_hopfLineEquivTautological_mk {b : ComplexProjectiveSpace n} (p : MapFiber (mk n) b)
    (w : ℂ) :
    (hopfLineEquivTautological b (AssociatedBundle.mk Circle p w) :
        EuclideanSpace ℂ (Fin (n + 1))) =
      w • (p.val : EuclideanSpace ℂ (Fin (n + 1))) := by
  rw [hopfLineEquivTautological, LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology,
    LinearMap.linearEquivOfInjective_apply, hopfLineToTautological_mk, SetLike.val_smul,
    coe_tautologicalVector]

variable (n) in
/-- **The Hopf line is identified with the tautological line continuously**: the isomorphisms
`[v, w] ↦ w v`, over the homeomorphism `CPⁿ ≃ₜ Gr₁(ℂⁿ⁺¹)`, are continuous on total spaces. -/
theorem continuous_hopfLineEquivTautological :
    Continuous fun z : TotalSpace ℂ (AssociatedBundle Circle (MapFiber (mk n)) ℂ) ↦
      TotalSpace.mk' (Fin 1 → ℂ) (E := finiteGrassmannian.Tautological ℂ 1 (n + 1))
        (homeomorphFiniteGrassmannian n z.proj) (hopfLineEquivTautological z.proj z.snd) := by
  -- The total space of the Hopf line is an open quotient of `S²ⁿ⁺¹ × ℂ`, and the total space of
  -- the tautological line is embedded in `Gr₁(ℂⁿ⁺¹) × ℂⁿ⁺¹`; read in these, the map is
  -- `(v, w) ↦ (ℂ ∙ v, w v)`.
  refine (AssociatedBundle.isOpenQuotientMap_totalSpaceMk_mk Circle (MapFiber (mk n))
    ℂ).continuous_comp_iff.1 <|
      (isEmbedding_totalSpace_range (Fin 1 → ℂ) _).continuous_iff.2 ?_
  have hv : Continuous fun x : TotalSpace Circle (MapFiber (mk n)) ↦
      (x.snd.val : EuclideanSpace ℂ (Fin (n + 1))) :=
    continuous_subtypeVal.comp ((MapFiber.totalSpaceHomeomorph Circle (mk n)).continuous.congr
      MapFiber.totalSpaceHomeomorph_apply)
  exact (((homeomorphFiniteGrassmannian n).continuous.comp
      (FiberBundle.continuous_proj Circle (MapFiber (mk n)))).comp continuous_fst).prodMk
    ((continuous_snd.smul (hv.comp continuous_fst)).congr fun x ↦
      (coe_hopfLineEquivTautological_mk x.1.snd x.2).symm)

variable (n) in
/-- **The first Chern class of the Hopf line is that of the tautological line**:
`c₁(S²ⁿ⁺¹ ×_{U(1)} ℂ) = c₁(O(-1))`, the first Chern class of the tautological line bundle of
`Gr₁(ℂⁿ⁺¹)` pulled back along `CPⁿ ≃ₜ Gr₁(ℂⁿ⁺¹)`. -/
theorem hopfLineFirstChernClass_eq_tautological :
    hopfLineFirstChernClass n =
      TopCat.singularCohomologyMap (TopCat.ofHom (homeomorphFiniteGrassmannian n).toContinuousMap) 2
        (lineFirstChernClass (Fin 1 → ℂ) (finiteGrassmannian.Tautological ℂ 1 (n + 1))
          (finrank_fin_fun ℂ)) := by
  rw [hopfLineFirstChernClass_def, lineFirstChernClass_def, lineFirstChernClass_def]
  exact complexEulerClass_eq_singularCohomologyMap_of_fiberwise _ _
    (continuous_hopfLineEquivTautological n)

/-- The pullback of the first Chern class of the Hopf line along a map `f` to `CPⁿ` is the
pullback of `c₁(O(-1))` along `f` followed by `CPⁿ ≃ₜ Gr₁(ℂⁿ⁺¹)`. -/
private theorem singularCohomologyMap_hopfLineFirstChernClass {X : Type} [TopologicalSpace X]
    (f : C(X, ComplexProjectiveSpace n)) :
    TopCat.singularCohomologyMap (TopCat.ofHom f) 2 (hopfLineFirstChernClass n) =
      TopCat.singularCohomologyMap
        (TopCat.ofHom ((homeomorphFiniteGrassmannian n).toContinuousMap.comp f)) 2
        (lineFirstChernClass (Fin 1 → ℂ) (finiteGrassmannian.Tautological ℂ 1 (n + 1))
          (finrank_fin_fun ℂ)) := by
  rw [hopfLineFirstChernClass_eq_tautological, ← CategoryTheory.ConcreteCategory.comp_apply,
    ← TopCat.singularCohomologyMap_comp, TopCat.ofHom_comp]

/-! ### The lines of the characters of a torus -/

variable {ι : Type} [Finite ι]

/-- **The line of a coordinate character is a tautological line.** On the finite torus model
`(S²ⁿ⁺¹)^ι → (CPⁿ)^ι`, the line of the coordinate character `t ↦ tᵢ` has the first Chern class of
`pᵢ^* O(-1)`, the tautological line bundle of `Gr₁(ℂⁿ⁺¹)` pulled back along the `i`-th projection
followed by `CPⁿ ≃ₜ Gr₁(ℂⁿ⁺¹)`. -/
theorem characterFirstChernClass_torusModel_torusCoordinate_eq_tautological (i : ι) :
    PrincipalBundle.characterFirstChernClass (MapFiber (torusModelProj ι n)) (torusCoordinate i) =
      TopCat.singularCohomologyMap
        (TopCat.ofHom ((homeomorphFiniteGrassmannian n).toContinuousMap.comp
          (ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i))) 2
        (lineFirstChernClass (Fin 1 → ℂ) (finiteGrassmannian.Tautological ℂ 1 (n + 1))
          (finrank_fin_fun ℂ)) := by
  rw [characterFirstChernClass_torusModel_torusCoordinate,
    singularCohomologyMap_hopfLineFirstChernClass]

/-- **The line of a dual coordinate character.** On the finite torus model `(S²ⁿ⁺¹)^ι → (CPⁿ)^ι`,
the line of the character `t ↦ tᵢ⁻¹` has class `-pᵢ^* c₁(O(-1))`. -/
theorem characterFirstChernClass_torusModel_inv_torusCoordinate_eq_tautological (i : ι) :
    PrincipalBundle.characterFirstChernClass (MapFiber (torusModelProj ι n))
        (torusCoordinate i)⁻¹ =
      -TopCat.singularCohomologyMap
        (TopCat.ofHom ((homeomorphFiniteGrassmannian n).toContinuousMap.comp
          (ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i))) 2
        (lineFirstChernClass (Fin 1 → ℂ) (finiteGrassmannian.Tautological ℂ 1 (n + 1))
          (finrank_fin_fun ℂ)) := by
  rw [PrincipalBundle.characterFirstChernClass_inv,
    characterFirstChernClass_torusModel_torusCoordinate_eq_tautological]

/-- **The line of a weight in tautological classes.** On the finite torus model
`(S²ⁿ⁺¹)^ι → (CPⁿ)^ι`, the line of the character `t ↦ ∏ᵢ tᵢ ^ aᵢ` of weight `a ∈ ℤ^ι` has class
`∑ᵢ aᵢ pᵢ^* c₁(O(-1))`. -/
theorem characterFirstChernClass_torusModel_prod_zpow_eq_tautological [Fintype ι] (a : ι → ℤ) :
    PrincipalBundle.characterFirstChernClass (MapFiber (torusModelProj ι n))
        (∏ i, torusCoordinate i ^ a i) =
      ∑ i, a i • TopCat.singularCohomologyMap
        (TopCat.ofHom ((homeomorphFiniteGrassmannian n).toContinuousMap.comp
          (ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i))) 2
        (lineFirstChernClass (Fin 1 → ℂ) (finiteGrassmannian.Tautological ℂ 1 (n + 1))
          (finrank_fin_fun ℂ)) := by
  simp_rw [characterFirstChernClass_torusModel_prod_zpow,
    singularCohomologyMap_hopfLineFirstChernClass]

end TauCeti.ComplexProjectiveSpace
