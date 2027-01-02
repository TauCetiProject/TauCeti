/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Basic
public import TauCeti.Geometry.Lie.Adjoint.Representation.Complexification
public import TauCeti.Geometry.Lie.Subgroup.ComplexDifferential
public import TauCeti.RepresentationTheory.Compact.HeckeAlgebra.Action
public import TauCeti.RepresentationTheory.GKModule.Compatible
public import TauCeti.RepresentationTheory.GKModule.Hom
public import TauCeti.RepresentationTheory.GKModule.Irreducible.Basic
public import TauCeti.RepresentationTheory.HeckeAlgebra.Archimedean.LocalUnit
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.RingTheory.Idempotented.LeftAction
import TauCeti.RingTheory.IntegralOrder.LeftOrder

/-!
# Nondegenerate modules over the archimedean Hecke algebra are `(𝔤, K)`-modules

Let `K` be a compact subgroup of a real Lie group `G` with Lie algebra `𝔤`. The point masses of `K`
and the enveloping algebra `U(𝔤_ℂ)` act on the Hecke algebra `H(𝔤, K)` by left multiplication. The
algebra has local units, so they also act on every nondegenerate `H(𝔤, K)`-module `M`, by
`k (T m) = (δ_k * T) m` and `X (T m) = (X * T) m`. This makes `M` a `(𝔤, K)`-module. It is
compatible: the action of `K` is smooth on finite-dimensional stable subspaces, and its differential
is the action of the Lie algebra of `K`. The Hecke algebra of `K` acts on it through
`a ↦ a · dk`, and a linear map over `H(𝔤, K)` is a morphism of `(𝔤, K)`-modules.

Compatibility holds because a linear functional on `H(𝔤, K)` agrees with the evaluation at a smooth
function `F` on any given finite-dimensional subspace. Hence a matrix coefficient of `M` is the
restriction to `K` of a function `g ↦ (δ_g * T) F`, which is smooth on `G`.

## Main definitions

* `TauCeti.archimedeanHeckeAlgebra.GKCarrier`: a nondegenerate module, as a carrier for the actions
  of `𝔤_ℂ` and `K`.
* `TauCeti.archimedeanHeckeAlgebra.gkModule`: the `(𝔤, K)`-module of a nondegenerate module.
* `TauCeti.archimedeanHeckeAlgebra.gkSubmodule`: a submodule over `H(𝔤, K)`, as a
  `(𝔤, K)`-submodule.
* `TauCeti.archimedeanHeckeAlgebra.gkModuleMap`: the morphism of `(𝔤, K)`-modules of a linear map
  over `H(𝔤, K)`.

## Main results

* `TauCeti.archimedeanHeckeAlgebra.gkModule_ρ_apply_smul`,
  `TauCeti.archimedeanHeckeAlgebra.representation_smul`: the formulas for the two actions.
* `TauCeti.archimedeanHeckeAlgebra.isCompatible_gkModule`: the `(𝔤, K)`-module is compatible;
  `TauCeti.archimedeanHeckeAlgebra.isCompatible_gkModule_complexLieSubtype` is the case of an
  arbitrary Lie group structure on `K`.
* `TauCeti.archimedeanHeckeAlgebra.heckeAction_gkModule`: the Hecke algebra of `K` acts through
  `H(𝔤, K)`.
* `TauCeti.archimedeanHeckeAlgebra.ofTensor_tmul_smul`: the action of `u * (a · dk)`.
* `TauCeti.archimedeanHeckeAlgebra.isSimpleModule_of_isIrreducible_gkModule`: a nondegenerate module
  is simple if its `(𝔤, K)`-module is irreducible.

## References

* D. Flath, *Decomposition of representations into tensor products*, Proc. Sympos. Pure Math. 33,
  Part 1 (1979), 179–183, §3.
* A. W. Knapp and D. A. Vogan, *Cohomological Induction and Unitary Representations*, Princeton
  University Press (1995), Chapter I.
-/

public section

noncomputable section

open MeasureTheory
open scoped ContDiff Manifold TensorProduct TauCeti.ManifoldWeakWhitney

namespace TauCeti.archimedeanHeckeAlgebra

open CompactlySupportedDistribution

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [SigmaCompactSpace G] {K : Subgroup G} [CompactSpace K]
  {M : Type*} [AddCommGroup M] [Module (Unitization ℂ (archimedeanHeckeAlgebra I K)) M]

/-! ### The two actions -/

variable (I K) in
/-- The point masses of `K`, as left multipliers of the Hecke algebra. -/
private def deltaMultiplier : K →* (archimedeanHeckeAlgebra I K).toSubmodule.leftOrder where
  toFun k := ⟨delta (k : G), Submodule.mem_leftOrder_iff.2 fun _ ↦
    delta_mul_mem_archimedeanHeckeAlgebra k.property⟩
  map_one' := Subtype.ext <| by simp
  map_mul' k l := Subtype.ext <| by simp

private theorem coe_deltaMultiplier (k : K) :
    (deltaMultiplier I K k : CompactlySupportedDistribution I G) = delta (k : G) :=
  rfl

variable (I K) in
/-- The enveloping algebra, as left multipliers of the Hecke algebra. -/
private def envelopingMultiplier : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) →ₐ[ℂ]
    (archimedeanHeckeAlgebra I K).toSubmodule.leftOrder :=
  ofEnvelopingAlgebra.codRestrict _ fun u ↦ Submodule.mem_leftOrder_iff.2 fun _ ↦
    ofEnvelopingAlgebra_mul_mem_archimedeanHeckeAlgebra u

private theorem coe_envelopingMultiplier
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    (envelopingMultiplier I K u : CompactlySupportedDistribution I G) = ofEnvelopingAlgebra u :=
  AlgHom.coe_codRestrict ..

private theorem deltaMultiplier_smul (k : K) (T : archimedeanHeckeAlgebra I K) :
    deltaMultiplier I K k • T = ⟨delta (k : G) * (T : CompactlySupportedDistribution I G),
      delta_mul_mem_archimedeanHeckeAlgebra k.property T.property⟩ :=
  Subtype.ext <| by rw [NonUnitalSubalgebra.coe_leftOrder_smul, coe_deltaMultiplier]

private theorem envelopingMultiplier_smul
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (T : archimedeanHeckeAlgebra I K) :
    envelopingMultiplier I K u • T =
      ⟨ofEnvelopingAlgebra u * (T : CompactlySupportedDistribution I G),
        ofEnvelopingAlgebra_mul_mem_archimedeanHeckeAlgebra u T.property⟩ :=
  Subtype.ext <| by rw [NonUnitalSubalgebra.coe_leftOrder_smul, coe_envelopingMultiplier]

/-- A copy of a nondegenerate module `M` over the Hecke algebra `H(𝔤, K)`, which carries the actions
of `𝔤_ℂ` and `K` determined by that of `H(𝔤, K)`. It is identified with `M` by
`TauCeti.archimedeanHeckeAlgebra.toGKCarrier`. -/
@[ext]
structure GKCarrier (hM : IsNondegenerate ℂ (archimedeanHeckeAlgebra I K) M) where
  private of (hM) ::
  /-- Read a vector of the copy as a vector of `M`. -/
  val : M

variable (hM : IsNondegenerate ℂ (archimedeanHeckeAlgebra I K) M)

/-- The copy has the same underlying type. -/
private def equivGKCarrier : GKCarrier hM ≃ M where
  toFun := GKCarrier.val
  invFun := .of hM
  left_inv _ := rfl
  right_inv _ := rfl

@[no_expose]
instance : AddCommGroup (GKCarrier hM) := (equivGKCarrier hM).addCommGroup

/-- The copy has the same underlying additive group. -/
private def addEquivGKCarrier : GKCarrier hM ≃+ M where
  __ := equivGKCarrier hM
  map_add' _ _ := rfl

@[no_expose]
instance : Module (Unitization ℂ (archimedeanHeckeAlgebra I K)) (GKCarrier hM) :=
  (addEquivGKCarrier hM).module _

/-- The identity map from a nondegenerate module `M` to the carrier of its `(𝔤, K)`-module. -/
def toGKCarrier : M ≃ₗ[Unitization ℂ (archimedeanHeckeAlgebra I K)] GKCarrier hM :=
  ((addEquivGKCarrier hM).linearEquiv _).symm

@[simp]
theorem val_toGKCarrier (m : M) : (toGKCarrier hM m).val = m :=
  (rfl)

@[simp]
theorem toGKCarrier_symm_apply (v : GKCarrier hM) : (toGKCarrier hM).symm v = v.val :=
  (rfl)

@[simp]
theorem toGKCarrier_val (v : GKCarrier hM) : toGKCarrier hM v.val = v :=
  (rfl)

namespace GKCarrier

variable {hM}

@[simp]
theorem val_zero : (0 : GKCarrier hM).val = 0 :=
  (rfl)

@[simp]
theorem val_add (v w : GKCarrier hM) : (v + w).val = v.val + w.val :=
  (rfl)

@[simp]
theorem val_neg (v : GKCarrier hM) : (-v).val = -v.val :=
  (rfl)

@[simp]
theorem val_sub (v w : GKCarrier hM) : (v - w).val = v.val - w.val :=
  (rfl)

@[simp]
theorem val_smul (x : Unitization ℂ (archimedeanHeckeAlgebra I K)) (v : GKCarrier hM) :
    (x • v).val = x • v.val :=
  (rfl)

end GKCarrier

/-- The carrier of the `(𝔤, K)`-module of `M` is a nondegenerate module, like `M`. -/
theorem isNondegenerate_gkCarrier :
    IsNondegenerate ℂ (archimedeanHeckeAlgebra I K) (GKCarrier hM) :=
  hM.of_surjective (toGKCarrier hM).toLinearMap (toGKCarrier hM).surjective

variable [Module ℂ M]

@[no_expose]
instance : Module ℂ (GKCarrier hM) := (addEquivGKCarrier hM).module _

variable {hM} in
@[simp]
theorem GKCarrier.val_complex_smul (c : ℂ) (v : GKCarrier hM) : (c • v).val = c • v.val :=
  (rfl)

variable [IsScalarTower ℂ (Unitization ℂ (archimedeanHeckeAlgebra I K)) M]

instance : IsScalarTower ℂ (Unitization ℂ (archimedeanHeckeAlgebra I K)) (GKCarrier hM) where
  smul_assoc c x v := GKCarrier.ext <| by simp

/-- The left multipliers of the Hecke algebra act on the carrier. -/
private def multiplierAction : (archimedeanHeckeAlgebra I K).toSubmodule.leftOrder →ₐ[ℂ]
    Module.End ℂ (GKCarrier hM) :=
  (isNondegenerate_gkCarrier hM).leftActionAlgHom _

private theorem multiplierAction_smul (u : (archimedeanHeckeAlgebra I K).toSubmodule.leftOrder)
    (T : archimedeanHeckeAlgebra I K) (v : GKCarrier hM) :
    multiplierAction hM u ((T : Unitization ℂ (archimedeanHeckeAlgebra I K)) • v) =
      ((u • T : archimedeanHeckeAlgebra I K) :
        Unitization ℂ (archimedeanHeckeAlgebra I K)) • v :=
  (isNondegenerate_gkCarrier hM).leftActionAlgHom_apply_inr_smul u T v

/-- The action of `𝔤_ℂ` on a nondegenerate module, by `X (T m) = (X * T) m`. -/
@[no_expose]
instance : LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I G) (GKCarrier hM) :=
  LieRingModule.compLieHom _
    (((multiplierAction hM).comp (envelopingMultiplier I K)).toLieHom.comp
      (UniversalEnvelopingAlgebra.ι ℂ))

instance : LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) (GKCarrier hM) :=
  LieModule.compLieHom _
    (((multiplierAction hM).comp (envelopingMultiplier I K)).toLieHom.comp
      (UniversalEnvelopingAlgebra.ι ℂ))

/-- The bracket is by definition the action of the multiplier. -/
private theorem lie_eq (x : ℂ ⊗[ℝ] GroupLieAlgebra I G) (v : GKCarrier hM) :
    ⁅x, v⁆ = multiplierAction hM (envelopingMultiplier I K (UniversalEnvelopingAlgebra.ι ℂ x)) v :=
  rfl

private theorem representation_eq :
    UniversalEnvelopingAlgebra.representation ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) (GKCarrier hM) =
      (multiplierAction hM).comp (envelopingMultiplier I K) := by
  refine _root_.UniversalEnvelopingAlgebra.hom_ext ℂ (LieHom.ext fun x ↦ LinearMap.ext fun v ↦ ?_)
  exact (UniversalEnvelopingAlgebra.representation_ι_apply ℂ _ _ x v).trans (lie_eq hM x v)

/-- **The enveloping algebra acts by convolution**: `u (T v) = (u * T) v`. -/
@[simp]
theorem representation_smul (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (T : archimedeanHeckeAlgebra I K) (v : GKCarrier hM) :
    UniversalEnvelopingAlgebra.representation ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) (GKCarrier hM) u
        ((T : Unitization ℂ (archimedeanHeckeAlgebra I K)) • v) =
      ((⟨ofEnvelopingAlgebra u * T, ofEnvelopingAlgebra_mul_mem_archimedeanHeckeAlgebra u
        T.property⟩ : archimedeanHeckeAlgebra I K) :
          Unitization ℂ (archimedeanHeckeAlgebra I K)) • v := by
  rw [representation_eq, AlgHom.comp_apply, multiplierAction_smul, envelopingMultiplier_smul]

/-- **The Lie algebra acts by convolution**: `X (T v) = (X * T) v` for `X` in `𝔤`. -/
@[simp]
theorem one_tmul_lie_smul (X : GroupLieAlgebra I G) (T : archimedeanHeckeAlgebra I K)
    (v : GKCarrier hM) :
    ⁅(1 : ℂ) ⊗ₜ[ℝ] X, (T : Unitization ℂ (archimedeanHeckeAlgebra I K)) • v⁆ =
      ((⟨ofLieAlgebra X * T, ofLieAlgebra_mul_mem_archimedeanHeckeAlgebra X T.property⟩ :
        archimedeanHeckeAlgebra I K) : Unitization ℂ (archimedeanHeckeAlgebra I K)) • v := by
  rw [← UniversalEnvelopingAlgebra.representation_ι_apply ℂ, representation_smul]
  simp only [ofEnvelopingAlgebra_ι_tmul, one_smul]

/-- The covariance `δ_k * x = Ad(k) x * δ_k` for the multipliers. -/
private theorem deltaMultiplier_mul_envelopingMultiplier (k : K)
    (x : ℂ ⊗[ℝ] GroupLieAlgebra I G) :
    deltaMultiplier I K k * envelopingMultiplier I K (UniversalEnvelopingAlgebra.ι ℂ x) =
      envelopingMultiplier I K (UniversalEnvelopingAlgebra.ι ℂ (Lie.complexAd I G (k : G) x)) *
        deltaMultiplier I K k := by
  induction x with
  | tmul c X =>
    refine Subtype.ext ?_
    simp [coe_deltaMultiplier, coe_envelopingMultiplier, delta_mul_ofLieAlgebra,
      Lie.tangentAd_apply, -Lie.adjointContinuousLinearMap_apply]
  | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]

/-- The action of the Hecke algebra on a vector, `T ↦ T v`. -/
private def orbitMap (v : GKCarrier hM) : archimedeanHeckeAlgebra I K →ₗ[ℂ] GKCarrier hM :=
  ((Algebra.lsmul ℂ ℂ (GKCarrier hM)).toLinearMap ∘ₗ
    Unitization.inrHom ℂ ℂ (archimedeanHeckeAlgebra I K)).flip v

private theorem orbitMap_apply (v : GKCarrier hM) (T : archimedeanHeckeAlgebra I K) :
    orbitMap hM v T = (T : Unitization ℂ (archimedeanHeckeAlgebra I K)) • v := by
  simp [orbitMap]

/-- **The `(𝔤, K)`-module of a nondegenerate `H(𝔤, K)`-module.** The group `K` acts by
`k (T v) = (δ_k * T) v` and the Lie algebra by `X (T v) = (X * T) v`. -/
def gkModule : GKModule ((Lie.complexAd I G).comp K.subtype) (GKCarrier hM) where
  ρ := (multiplierAction hM : _ →* Module.End ℂ (GKCarrier hM)).comp (deltaMultiplier I K)
  map_lie k x v := by
    simpa [lie_eq] using LinearMap.congr_fun
      (congrArg (multiplierAction hM) (deltaMultiplier_mul_envelopingMultiplier k x)) v
  isGFinite v := by
    obtain ⟨e, -, he⟩ := isNondegenerate_iff.1 (isNondegenerate_gkCarrier hM) v
    rw [← he]
    -- `T ↦ T v` is equivariant for the left translations of the Hecke algebra
    let ρ := (leftTranslation I G).comp K.subtype
    let S : Subrepresentation ρ := ⟨(archimedeanHeckeAlgebra I K).toSubmodule, fun k T hT ↦ by
      simpa [ρ] using delta_mul_mem_archimedeanHeckeAlgebra k.property hT⟩
    have hS : S.toRepresentation.IsGFinite e :=
      (S.isGFinite_toRepresentation_iff e).2 (mem_archimedeanHeckeAlgebra_iff.1 e.property).2.1
    have := (S.toRepresentation.isGFinite_iff e).1 hS
    refine .of_apply_eq (orbitMap hM v) (u := fun k ↦ S.toRepresentation k e) fun k ↦ ?_
    rw [MonoidHom.comp_apply, MonoidHom.coe_ofClass, multiplierAction_smul, orbitMap_apply]
    congr 2
    refine Subtype.ext ?_
    rw [deltaMultiplier_smul, S.coe_toRepresentation_apply]
    simp [ρ]

/-- The group `K` acts on the `(𝔤, K)`-module by definition through the multipliers `δ_k`. -/
private theorem gkModule_ρ_apply (k : K) (v : GKCarrier hM) :
    (gkModule hM).ρ k v = multiplierAction hM (deltaMultiplier I K k) v :=
  rfl

/-- **The group `K` acts by convolution with point masses**: `k (T v) = (δ_k * T) v`. -/
@[simp]
theorem gkModule_ρ_apply_smul (k : K) (T : archimedeanHeckeAlgebra I K) (v : GKCarrier hM) :
    (gkModule hM).ρ k ((T : Unitization ℂ (archimedeanHeckeAlgebra I K)) • v) =
      ((⟨delta (k : G) * (T : CompactlySupportedDistribution I G),
        delta_mul_mem_archimedeanHeckeAlgebra k.property T.property⟩ :
        archimedeanHeckeAlgebra I K) : Unitization ℂ (archimedeanHeckeAlgebra I K)) • v := by
  rw [gkModule_ρ_apply, multiplierAction_smul, deltaMultiplier_smul]

/-! ### Compatibility -/

/-- A linear functional on the Hecke algebra agrees with the evaluation at some smooth function on
the translates `δ_k * T` of a given `T` and on one more element. -/
private theorem exists_apply_eq (φ : Module.Dual ℂ (archimedeanHeckeAlgebra I K))
    (T S : archimedeanHeckeAlgebra I K) :
    ∃ F : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯, φ S = (S : CompactlySupportedDistribution I G) F ∧
      ∀ k : K, φ (deltaMultiplier I K k • T) =
        CompactlySupportedDistribution.convolutionOperator
          (T : CompactlySupportedDistribution I G) F k := by
  obtain ⟨φ', hφ'⟩ := LinearMap.exists_extend (p := (archimedeanHeckeAlgebra I K).toSubmodule) φ
  -- the elements of a nonunital subalgebra are by definition those of its underlying submodule
  replace hφ' (R : archimedeanHeckeAlgebra I K) : φ' R = φ R := LinearMap.congr_fun hφ' R
  have hT := (Representation.isGFinite_iff _ _).1
    (mem_archimedeanHeckeAlgebra_iff.1 T.property).2.1
  obtain ⟨g, hg, h⟩ := Module.Dual.exists_mem_span_eqOn φ'
    (S := LinearMap.range (eval (I := I) (G := G)))
    (fun R hR ↦ (exists_eval_ne_zero hR).imp' eval fun F hF ↦ ⟨⟨F, rfl⟩, hF⟩)
    (Submodule.span ℂ (Set.range fun k ↦ ((leftTranslation I G).comp K.subtype) k T) ⊔ ℂ ∙ ↑S)
  rw [Submodule.span_eq] at hg
  obtain ⟨F, rfl⟩ := hg
  refine ⟨F, ?_, fun k ↦ ?_⟩
  · rw [← hφ', ← h (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)), eval_apply]
  · rw [← hφ', CompactlySupportedDistribution.convolutionOperator_apply_apply,
      ← delta_mul_apply, ← eval_apply]
    refine (h (Submodule.mem_sup_left (Submodule.subset_span ⟨k, ?_⟩))).symm
    simp [deltaMultiplier_smul]

/-- Any matrix coefficient of the `(𝔤, K)`-module of a nondegenerate module is the restriction to
`K` of a smooth function on `G`, which is given by a distribution. -/
private theorem exists_dual_gkModule_apply_eq (f : Module.Dual ℂ (GKCarrier hM))
    {T : archimedeanHeckeAlgebra I K} {v : GKCarrier hM}
    (hT : (T : Unitization ℂ (archimedeanHeckeAlgebra I K)) • v = v)
    (S : archimedeanHeckeAlgebra I K) :
    ∃ F : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯,
      f ((S : Unitization ℂ (archimedeanHeckeAlgebra I K)) • v) =
        (S : CompactlySupportedDistribution I G) F ∧
      ∀ k : K, f ((gkModule hM).ρ k v) =
        CompactlySupportedDistribution.convolutionOperator
          (T : CompactlySupportedDistribution I G) F k := by
  obtain ⟨F, hS, hF⟩ := exists_apply_eq (f ∘ₗ orbitMap hM v) T S
  refine ⟨F, by simpa [orbitMap_apply] using hS, fun k ↦ ?_⟩
  rw [← hF, LinearMap.comp_apply, orbitMap_apply, ← multiplierAction_smul, hT, gkModule_ρ_apply]

/-- The action of `K` on the `(𝔤, K)`-module of a nondegenerate module is continuous and locally
finite. -/
theorem isContinuousGFinite_gkModule : (gkModule hM).ρ.IsContinuousGFinite where
  isGFinite := (gkModule hM).isGFinite
  continuous_dual_apply f v := by
    obtain ⟨T, -, hT⟩ := isNondegenerate_iff.1 (isNondegenerate_gkCarrier hM) v
    obtain ⟨F, -, hF⟩ := exists_dual_gkModule_apply_eq hM f hT 0
    exact ((CompactlySupportedDistribution.convolutionOperator _ F).contMDiff.continuous.comp
      continuous_subtypeVal).congr fun k ↦ (hF k).symm

/-- **The `(𝔤, K)`-module of a nondegenerate module is compatible.** Let `K` carry a Lie group
structure for which the inclusion in `G` is smooth. Then `K` acts smoothly on the finite-dimensional
stable subspaces, and the differential of its action is the action of the Lie algebra of `K`. -/
theorem isCompatible_gkModule {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [ChartedSpace H' K]
    (hK : ContMDiff J I ∞ K.subtype) :
    (gkModule hM).IsCompatible ((LieAlgebra.includeRight ℝ (GroupLieAlgebra I G) ℂ).toLinearMap ∘ₗ
      (K.subtype.groupLieAlgebraMap J I).toLinearMap) where
  contMDiff f v := by
    obtain ⟨T, -, hT⟩ := isNondegenerate_iff.1 (isNondegenerate_gkCarrier hM) v
    obtain ⟨F, -, hF⟩ := exists_dual_gkModule_apply_eq hM f hT 0
    exact ((CompactlySupportedDistribution.convolutionOperator _ F).contMDiff.comp hK).congr hF
  mfderiv_apply f v X := by
    obtain ⟨T, -, hT⟩ := isNondegenerate_iff.1 (isNondegenerate_gkCarrier hM) v
    let Y := K.subtype.groupLieAlgebraMap J I X
    obtain ⟨F, hS, hF⟩ := exists_dual_gkModule_apply_eq hM f hT
      ⟨ofLieAlgebra Y * T, ofLieAlgebra_mul_mem_archimedeanHeckeAlgebra Y T.property⟩
    rw [← one_tmul_lie_smul, hT, CompactlySupportedDistribution.mul_apply, ofLieAlgebra_apply] at hS
    rw [show (fun k ↦ f ((gkModule hM).ρ k v)) =
      CompactlySupportedDistribution.convolutionOperator _ F ∘ K.subtype from funext hF]
    have hF' := (CompactlySupportedDistribution.convolutionOperator
      (T : CompactlySupportedDistribution I G) F).contMDiff.mdifferentiable (by simp) 1
    refine (mvfderiv_comp_apply_of_eq 1 hF'
      (hK.mdifferentiable (by simp) 1) (map_one K.subtype) X).trans ?_
    simpa [Y, MonoidHom.groupLieAlgebraMap_apply] using hS.symm

/-- The `(𝔤, K)`-module of a nondegenerate module is compatible with the homomorphism `𝔨 → 𝔤_ℂ`, for
every Lie group structure on `K`. -/
theorem isCompatible_gkModule_complexLieSubtype {E' H' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
    [ChartedSpace H' K] [LieGroup J ∞ K] :
    (gkModule hM).IsCompatible (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _) := by
  rw [coe_complexLieSubtype]
  exact isCompatible_gkModule hM
    (Lie.contMDiff_of_continuous_monoidHom K.subtype continuous_subtypeVal)

/-! ### The action of the Hecke algebra of `K` -/

/-- **The Hecke algebra of `K` acts through `H(𝔤, K)`**: integrating the action of `K` against a
representative function `a` is the action of the distribution `a · dk`. -/
@[simp]
theorem heckeAction_gkModule [IsTopologicalGroup G] [MeasurableSpace K] [BorelSpace K]
    (a : CompactHeckeAlgebra ℂ K) (v : GKCarrier hM) :
    (isContinuousGFinite_gkModule hM).heckeAction a v =
      ((ofCompact I K a : archimedeanHeckeAlgebra I K) :
        Unitization ℂ (archimedeanHeckeAlgebra I K)) • v := by
  refine (isContinuousGFinite_gkModule hM).heckeAction_apply_eq_iff.2 fun f ↦ ?_
  obtain ⟨T, -, hT⟩ := isNondegenerate_iff.1 (isNondegenerate_gkCarrier hM) v
  obtain ⟨F, hS, hF⟩ := exists_dual_gkModule_apply_eq hM f hT (ofCompact I K a * T)
  rw [Unitization.inr_mul, mul_smul, hT, NonUnitalSubalgebra.coe_mul, coe_ofCompact,
    CompactlySupportedDistribution.mul_apply, haarDensity_apply] at hS
  simpa [hF] using hS

variable {hM} in
/-- The element `u * (a · dk)` acts by first integrating the action of `K` against `a` and then
applying `u`. -/
theorem ofTensor_tmul_smul [IsTopologicalGroup G] [MeasurableSpace K] [BorelSpace K]
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (a : representativeSubmodule ℂ K) (v : GKCarrier hM) :
    ((ofTensor I K (u ⊗ₜ a) : archimedeanHeckeAlgebra I K) :
        Unitization ℂ (archimedeanHeckeAlgebra I K)) • v =
      UniversalEnvelopingAlgebra.representation ℂ _ _ u
        ((isContinuousGFinite_gkModule hM).heckeAction (.toConv a) v) := by
  rw [heckeAction_gkModule, representation_smul]
  congr 2
  exact Subtype.ext (by simp)

/-! ### Submodules -/

variable {hM} in
/-- A submodule over `H(𝔤, K)` is stable under the left multipliers of `H(𝔤, K)`: a vector `v` is
`T v` for some `T`, so `u v = (u * T) v`. -/
private theorem multiplierAction_mem
    (N : Submodule (Unitization ℂ (archimedeanHeckeAlgebra I K)) (GKCarrier hM))
    (u : (archimedeanHeckeAlgebra I K).toSubmodule.leftOrder) {v : GKCarrier hM} (hv : v ∈ N) :
    multiplierAction hM u v ∈ N := by
  obtain ⟨T, -, hT⟩ := isNondegenerate_iff.1 (isNondegenerate_gkCarrier hM) v
  rw [← hT, multiplierAction_smul]
  exact N.smul_mem _ hv

variable {hM} in
/-- **A submodule over `H(𝔤, K)` is a `(𝔤, K)`-submodule.** -/
def gkSubmodule (N : Submodule (Unitization ℂ (archimedeanHeckeAlgebra I K)) (GKCarrier hM)) :
    GKSubmodule (gkModule hM) where
  toLieSubmodule :=
    { N.restrictScalars ℂ with
      lie_mem {x v} hv := by
        rw [lie_eq]
        exact multiplierAction_mem N _ hv }
  apply_mem k v hv := by
    rw [gkModule_ρ_apply]
    exact multiplierAction_mem N _ hv

variable {hM} in
@[simp]
theorem mem_gkSubmodule {v : GKCarrier hM}
    {N : Submodule (Unitization ℂ (archimedeanHeckeAlgebra I K)) (GKCarrier hM)} :
    v ∈ gkSubmodule N ↔ v ∈ N :=
  Iff.rfl

variable {hM} in
theorem gkSubmodule_injective : Function.Injective (gkSubmodule (hM := hM)) := fun N N' h ↦
  Submodule.ext fun v ↦ by rw [← mem_gkSubmodule, h, mem_gkSubmodule]

variable {hM} in
@[simp]
theorem gkSubmodule_le_gkSubmodule
    {N N' : Submodule (Unitization ℂ (archimedeanHeckeAlgebra I K)) (GKCarrier hM)} :
    gkSubmodule N ≤ gkSubmodule N' ↔ N ≤ N' := by
  simp only [le_iff_mem_imp_mem, mem_gkSubmodule]

@[simp]
theorem gkSubmodule_bot : gkSubmodule (hM := hM) ⊥ = ⊥ :=
  GKSubmodule.ext fun v ↦ by rw [mem_gkSubmodule, Submodule.mem_bot, GKSubmodule.mem_bot]

@[simp]
theorem gkSubmodule_top : gkSubmodule (hM := hM) ⊤ = ⊤ :=
  GKSubmodule.ext fun v ↦ by simp

/-- **A nondegenerate module is simple if its `(𝔤, K)`-module is irreducible**, since its submodules
are `(𝔤, K)`-submodules. -/
theorem isSimpleModule_of_isIrreducible_gkModule (h : (gkModule hM).IsIrreducible) :
    IsSimpleModule (Unitization ℂ (archimedeanHeckeAlgebra I K)) M := by
  have : Nontrivial (GKCarrier hM) := h.nontrivial
  have : IsSimpleModule (Unitization ℂ (archimedeanHeckeAlgebra I K)) (GKCarrier hM) :=
    { eq_bot_or_eq_top N := (h.eq_bot_or_eq_top (gkSubmodule N)).imp
        (fun h0 ↦ gkSubmodule_injective (h0.trans (gkSubmodule_bot hM).symm))
        fun h1 ↦ gkSubmodule_injective (h1.trans (gkSubmodule_top hM).symm) }
  exact .congr (toGKCarrier hM)

/-! ### Functoriality -/

variable {hM} {N : Type*} [AddCommGroup N] [Module (Unitization ℂ (archimedeanHeckeAlgebra I K)) N]
  [Module ℂ N] [IsScalarTower ℂ (Unitization ℂ (archimedeanHeckeAlgebra I K)) N]
  {hN : IsNondegenerate ℂ (archimedeanHeckeAlgebra I K) N}

private theorem map_multiplierAction
    (f : GKCarrier hM →ₗ[Unitization ℂ (archimedeanHeckeAlgebra I K)] GKCarrier hN)
    (u : (archimedeanHeckeAlgebra I K).toSubmodule.leftOrder) (v : GKCarrier hM) :
    f (multiplierAction hM u v) = multiplierAction hN u (f v) :=
  (isNondegenerate_gkCarrier hM).map_leftActionAlgHom (isNondegenerate_gkCarrier hN) f
    (fun _ v ↦ map_smul f _ v) u v

variable (hM hN) in
/-- **A linear map over `H(𝔤, K)` is a morphism of `(𝔤, K)`-modules.** -/
def gkModuleMap (f : M →ₗ[Unitization ℂ (archimedeanHeckeAlgebra I K)] N) :
    (gkModule hM).Hom (gkModule hN) :=
  let f' := (toGKCarrier hN).toLinearMap ∘ₗ f ∘ₗ (toGKCarrier hM).symm.toLinearMap
  { f'.restrictScalars ℂ with
    map_lie' {x v} := by simpa [lie_eq] using map_multiplierAction f' _ v
    map_ρ k v := by simpa [gkModule_ρ_apply] using map_multiplierAction f' _ v }

@[simp]
theorem gkModuleMap_toGKCarrier (f : M →ₗ[Unitization ℂ (archimedeanHeckeAlgebra I K)] N)
    (m : M) : gkModuleMap hM hN f (toGKCarrier hM m) = toGKCarrier hN (f m) :=
  (rfl)

@[simp]
theorem val_gkModuleMap_apply (f : M →ₗ[Unitization ℂ (archimedeanHeckeAlgebra I K)] N)
    (v : GKCarrier hM) : (gkModuleMap hM hN f v).val = f v.val :=
  (rfl)

@[simp]
theorem gkModuleMap_id : gkModuleMap hM hM LinearMap.id = GKModule.Hom.id (gkModule hM) := by
  ext v
  simp

theorem gkModuleMap_comp {P : Type*} [AddCommGroup P]
    [Module (Unitization ℂ (archimedeanHeckeAlgebra I K)) P] [Module ℂ P]
    [IsScalarTower ℂ (Unitization ℂ (archimedeanHeckeAlgebra I K)) P]
    {hP : IsNondegenerate ℂ (archimedeanHeckeAlgebra I K) P}
    (g : N →ₗ[Unitization ℂ (archimedeanHeckeAlgebra I K)] P)
    (f : M →ₗ[Unitization ℂ (archimedeanHeckeAlgebra I K)] N) :
    gkModuleMap hM hP (g ∘ₗ f) = (gkModuleMap hN hP g).comp (gkModuleMap hM hN f) := by
  ext v
  simp

end TauCeti.archimedeanHeckeAlgebra
