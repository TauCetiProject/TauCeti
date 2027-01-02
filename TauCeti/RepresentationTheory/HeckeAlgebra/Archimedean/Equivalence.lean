/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import TauCeti.RepresentationTheory.GKModule.Category
public import TauCeti.RepresentationTheory.HeckeAlgebra.Archimedean.Action
public import TauCeti.RingTheory.Idempotented.NondegMod

/-!
# Nondegenerate modules over `H(𝔤, K)` are the compatible `(𝔤, K)`-modules

Let `K` be a compact subgroup of a real Lie group `G` with Lie algebra `𝔤`. A nondegenerate module
over the archimedean Hecke algebra `H(𝔤, K)` is a compatible `(𝔤, K)`-module
(`TauCeti.archimedeanHeckeAlgebra.gkModule`), and `H(𝔤, K)` acts on every compatible
`(𝔤, K)`-module (`TauCeti.GKModule.IsCompatible.heckeAlgebraAction`). This file shows that the two
constructions are inverse to each other. They give an equivalence of categories, under which
submodules correspond to `(𝔤, K)`-submodules and simple modules to irreducible `(𝔤, K)`-modules.

This is the archimedean case of the dictionary between representations of a group and modules over
its Hecke algebra. With it, results on modules over idempotented algebras, such as the
factorization of simple modules over a tensor product, apply to `(𝔤, K)`-modules.

## Main definitions

* `TauCeti.GKModule.IsCompatible.heckeModule`: a compatible `(𝔤, K)`-module as a module over the
  unitization of `H(𝔤, K)`.
* `TauCeti.GKModule.IsCompatible.homOfMapSMul`: an `H(𝔤, K)`-equivariant map from a nondegenerate
  module to a compatible `(𝔤, K)`-module, as a morphism of `(𝔤, K)`-modules.
* `TauCeti.GKModule.IsCompatible.ofGKModuleHeckeModule`: the identity map of a compatible
  `(𝔤, K)`-module, as a morphism to it from the `(𝔤, K)`-module of its `H(𝔤, K)`-module.
* `TauCeti.archimedeanHeckeAlgebra.gkModuleMapEquiv`: linear maps over `H(𝔤, K)` are the morphisms
  of `(𝔤, K)`-modules.
* `TauCeti.archimedeanHeckeAlgebra.gkSubmoduleOrderIso`: submodules over `H(𝔤, K)` are the
  `(𝔤, K)`-submodules.
* `TauCeti.archimedeanHeckeAlgebra.moduleEquiv`: the equivalence of categories.

## Main results

* `TauCeti.GKModule.IsCompatible.isNondegenerate_heckeModule`: a compatible `(𝔤, K)`-module is a
  nondegenerate `H(𝔤, K)`-module.
* `TauCeti.GKModule.IsCompatible.ofGKModuleHeckeModule_bijective`: a compatible `(𝔤, K)`-module is
  recovered, up to isomorphism, from its `H(𝔤, K)`-module.
* `TauCeti.archimedeanHeckeAlgebra.heckeModule_gkModule`: a nondegenerate module is recovered from
  its `(𝔤, K)`-module.
* `TauCeti.archimedeanHeckeAlgebra.isIrreducible_gkModule_iff`: a nondegenerate module is simple
  exactly when its `(𝔤, K)`-module is irreducible.

## References

* D. Flath, *Decomposition of representations into tensor products*, Proc. Sympos. Pure Math. 33,
  Part 1 (1979), 179–183, §3.
* A. W. Knapp and D. A. Vogan, *Cohomological Induction and Unitary Representations*, Princeton
  University Press (1995), Chapter I.
-/

public section

noncomputable section

open CategoryTheory Manifold
open scoped ContDiff Manifold TensorProduct TauCeti.ManifoldWeakWhitney

universe v

namespace TauCeti

open CompactlySupportedDistribution archimedeanHeckeAlgebra

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {K : Subgroup G} [ChartedSpace H' K] [LieGroup J ∞ K]
  [SigmaCompactSpace G] [CompactSpace K]

namespace GKModule.IsCompatible

variable [IsTopologicalGroup G] [MeasurableSpace K] [BorelSpace K]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I G) V]
  [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) V]
  [AddCommGroup W] [Module ℂ W] [LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I G) W]
  [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) W]
  {M : GKModule ((Lie.complexAd I G).comp K.subtype) V}
  {N : GKModule ((Lie.complexAd I G).comp K.subtype) W}

/-! ### The module structure -/

/-- **A compatible `(𝔤, K)`-module as a module over the Hecke algebra** `H(𝔤, K)`, that is, over
its unitization. -/
@[implicit_reducible]
def heckeModule (hM : M.IsCompatible (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _)) :
    Module (Unitization ℂ (archimedeanHeckeAlgebra I K)) V :=
  .compHom V (Unitization.lift hM.heckeAlgebraAction :
    Unitization ℂ (archimedeanHeckeAlgebra I K) →ₐ[ℂ] Module.End ℂ V).toRingHom

/-- The scalar action of the unitization, in terms of its two components. -/
theorem heckeModule_smul_def
    (hM : M.IsCompatible (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _))
    (r : Unitization ℂ (archimedeanHeckeAlgebra I K)) (v : V) :
    letI := hM.heckeModule
    r • v = r.fst • v + hM.heckeAlgebraAction r.snd v := by
  let _ := hM.heckeModule
  rw [MulAction.compHom_smul_def]
  simp [Algebra.algebraMap_eq_smul_one]

/-- The elements of the Hecke algebra act through
`TauCeti.GKModule.IsCompatible.heckeAlgebraAction`. -/
theorem heckeModule_inr_smul
    (hM : M.IsCompatible (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _))
    (T : archimedeanHeckeAlgebra I K) (v : V) :
    letI := hM.heckeModule
    (T : Unitization ℂ (archimedeanHeckeAlgebra I K)) • v = hM.heckeAlgebraAction T v := by
  rw [heckeModule_smul_def]
  simp

/-- The action of the unitization extends the action of `ℂ`. -/
theorem isScalarTower_heckeModule
    (hM : M.IsCompatible (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _)) :
    letI := hM.heckeModule
    IsScalarTower ℂ (Unitization ℂ (archimedeanHeckeAlgebra I K)) V := by
  let _ := hM.heckeModule
  exact ⟨fun c r v ↦ by simp [heckeModule_smul_def, mul_smul]⟩

/-- **A compatible `(𝔤, K)`-module is a nondegenerate module over the Hecke algebra.** -/
theorem isNondegenerate_heckeModule
    (hM : M.IsCompatible (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _)) :
    letI := hM.heckeModule
    IsNondegenerate ℂ (archimedeanHeckeAlgebra I K) V := by
  let _ := hM.heckeModule
  refine isNondegenerate_iff_nondegeneratePart_eq_top.2 (eq_top_iff.2 fun v _ ↦ ?_)
  obtain ⟨T, hT⟩ := hM.exists_heckeAlgebraAction_eq_self v
  rw [← hT, ← heckeModule_inr_smul]
  exact inr_smul_mem_nondegeneratePart T v

section OfGKModule

variable {X : Type*} [AddCommGroup X] [Module (Unitization ℂ (archimedeanHeckeAlgebra I K)) X]
  [Module ℂ X] [IsScalarTower ℂ (Unitization ℂ (archimedeanHeckeAlgebra I K)) X]

/-- **An additive map from a nondegenerate module to a compatible `(𝔤, K)`-module which commutes
with `H(𝔤, K)` is a morphism of `(𝔤, K)`-modules.** -/
def homOfMapSMul (hM : M.IsCompatible (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _))
    (hX : IsNondegenerate ℂ (archimedeanHeckeAlgebra I K) X) (f : X →+ V)
    (hf : ∀ (T : archimedeanHeckeAlgebra I K) (x : X),
      f ((T : Unitization ℂ (archimedeanHeckeAlgebra I K)) • x) = hM.heckeAlgebraAction T (f x)) :
    (gkModule hX).Hom M :=
  have hf' (T : archimedeanHeckeAlgebra I K) (v : GKCarrier hX) :
      f ((T : Unitization ℂ (archimedeanHeckeAlgebra I K)) • v).val =
        hM.heckeAlgebraAction T (f v.val) := by
    rw [GKCarrier.val_smul, hf]
  have hX' := isNondegenerate_iff.1 (isNondegenerate_gkCarrier hX)
  let g : GKCarrier hX →ₗ[ℂ] V :=
    { toFun v := f v.val
      map_add' v w := by rw [GKCarrier.val_add, map_add]
      map_smul' c v := by
        obtain ⟨T, -, hT⟩ := hX' v
        rw [← hT, ← smul_assoc]
        simp only [← Unitization.inr_smul, hf', map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  have hg (v : GKCarrier hX) : g v = f v.val := by simp [g]
  { toLinearMap := g
    map_lie' {x v} := by
      obtain ⟨T, -, hT⟩ := hX' v
      rw [← hT]
      simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, hg,
        ← UniversalEnvelopingAlgebra.representation_ι_apply ℂ, representation_smul, hf',
        heckeAlgebraAction_ofEnvelopingAlgebra_mul]
    map_ρ k v := by
      obtain ⟨T, -, hT⟩ := hX' v
      rw [← hT]
      simp only [LieModuleHom.coe_mk, hg, gkModule_ρ_apply_smul, hf',
        heckeAlgebraAction_delta_mul] }

@[simp]
theorem homOfMapSMul_apply
    (hM : M.IsCompatible (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _))
    (hX : IsNondegenerate ℂ (archimedeanHeckeAlgebra I K) X) (f : X →+ V)
    (hf : ∀ (T : archimedeanHeckeAlgebra I K) (x : X),
      f ((T : Unitization ℂ (archimedeanHeckeAlgebra I K)) • x) = hM.heckeAlgebraAction T (f x))
    (v : GKCarrier hX) : hM.homOfMapSMul hX f hf v = f v.val :=
  (rfl)

/-- The morphism of `(𝔤, K)`-modules of a bijective `H(𝔤, K)`-equivariant map is bijective. -/
theorem homOfMapSMul_bijective
    (hM : M.IsCompatible (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _))
    (hX : IsNondegenerate ℂ (archimedeanHeckeAlgebra I K) X) (f : X →+ V)
    (hf : ∀ (T : archimedeanHeckeAlgebra I K) (x : X),
      f ((T : Unitization ℂ (archimedeanHeckeAlgebra I K)) • x) = hM.heckeAlgebraAction T (f x))
    (h : Function.Bijective f) : Function.Bijective (hM.homOfMapSMul hX f hf) := by
  convert h.comp (toGKCarrier hX).symm.bijective using 1
  ext v
  rw [homOfMapSMul_apply, Function.comp_apply, toGKCarrier_symm_apply]

end OfGKModule

/-- The identity map of a compatible `(𝔤, K)`-module, as a morphism of `(𝔤, K)`-modules to it from
the `(𝔤, K)`-module of its `H(𝔤, K)`-module. It is bijective by
`TauCeti.GKModule.IsCompatible.ofGKModuleHeckeModule_bijective`. -/
def ofGKModuleHeckeModule
    (hM : M.IsCompatible (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _)) :
    letI := hM.heckeModule
    haveI := hM.isScalarTower_heckeModule
    (gkModule hM.isNondegenerate_heckeModule).Hom M :=
  letI := hM.heckeModule
  haveI := hM.isScalarTower_heckeModule
  hM.homOfMapSMul hM.isNondegenerate_heckeModule (.id V) hM.heckeModule_inr_smul

@[simp]
theorem ofGKModuleHeckeModule_apply
    (hM : M.IsCompatible (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _)) :
    letI := hM.heckeModule
    haveI := hM.isScalarTower_heckeModule
    ∀ v : GKCarrier hM.isNondegenerate_heckeModule, hM.ofGKModuleHeckeModule v = v.val :=
  fun _ ↦ (rfl)

/-- **A compatible `(𝔤, K)`-module is recovered from its `H(𝔤, K)`-module**: the morphism
`TauCeti.GKModule.IsCompatible.ofGKModuleHeckeModule` is bijective, hence an isomorphism. -/
theorem ofGKModuleHeckeModule_bijective
    (hM : M.IsCompatible (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _)) :
    Function.Bijective hM.ofGKModuleHeckeModule :=
  letI := hM.heckeModule
  haveI := hM.isScalarTower_heckeModule
  hM.homOfMapSMul_bijective _ _ _ Function.bijective_id

/-- **A morphism of compatible `(𝔤, K)`-modules is linear over the Hecke algebra.** -/
def heckeModuleMap (hM : M.IsCompatible (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _))
    (hN : N.IsCompatible (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _)) (φ : M.Hom N) :
    letI := hM.heckeModule
    letI := hN.heckeModule
    V →ₗ[Unitization ℂ (archimedeanHeckeAlgebra I K)] W :=
  letI := hM.heckeModule
  letI := hN.heckeModule
  { toFun := φ
    map_add' := map_add φ
    map_smul' r v := by
      simp [heckeModule_smul_def, map_heckeAlgebraAction hM hN] }

@[simp]
theorem heckeModuleMap_apply
    (hM : M.IsCompatible (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _))
    (hN : N.IsCompatible (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _)) (φ : M.Hom N)
    (v : V) :
    letI := hM.heckeModule
    letI := hN.heckeModule
    heckeModuleMap hM hN φ v = φ v :=
  (rfl)

@[simp]
theorem heckeModuleMap_id
    (hM : M.IsCompatible (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _)) :
    letI := hM.heckeModule
    heckeModuleMap hM hM (.id M) = LinearMap.id :=
  letI := hM.heckeModule
  LinearMap.ext fun v ↦ GKModule.Hom.id_apply v

theorem heckeModuleMap_comp {U : Type*} [AddCommGroup U] [Module ℂ U]
    [LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I G) U] [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) U]
    {P : GKModule ((Lie.complexAd I G).comp K.subtype) U}
    (hM : M.IsCompatible (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _))
    (hN : N.IsCompatible (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _))
    (hP : P.IsCompatible (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _))
    (ψ : N.Hom P) (φ : M.Hom N) :
    letI := hM.heckeModule
    letI := hN.heckeModule
    letI := hP.heckeModule
    heckeModuleMap hM hP (ψ.comp φ) = heckeModuleMap hN hP ψ ∘ₗ heckeModuleMap hM hN φ :=
  letI := hM.heckeModule
  letI := hN.heckeModule
  letI := hP.heckeModule
  LinearMap.ext fun v ↦ GKModule.Hom.comp_apply ψ φ v

end GKModule.IsCompatible

/-! ### The `(𝔤, K)`-module of a nondegenerate module -/

namespace archimedeanHeckeAlgebra

variable {M : Type*} [AddCommGroup M] [Module (Unitization ℂ (archimedeanHeckeAlgebra I K)) M]
  [Module ℂ M] [IsScalarTower ℂ (Unitization ℂ (archimedeanHeckeAlgebra I K)) M]

section Recovery

variable [IsTopologicalGroup G] [MeasurableSpace K] [BorelSpace K]

/-- On the `(𝔤, K)`-module of a nondegenerate `H(𝔤, K)`-module, the Hecke algebra acts as on the
given module. -/
@[simp]
theorem heckeAlgebraAction_gkModule (hM : IsNondegenerate ℂ (archimedeanHeckeAlgebra I K) M)
    (T : archimedeanHeckeAlgebra I K) (v : GKCarrier hM) :
    (isCompatible_gkModule_complexLieSubtype hM J).heckeAlgebraAction T v =
      (T : Unitization ℂ (archimedeanHeckeAlgebra I K)) • v := by
  rw [← ofHeckeTensor_tensorEquiv_symm (J := J) T,
    GKModule.IsCompatible.heckeAlgebraAction_ofHeckeTensor, heckeTensorAction_gkModule]

/-- **A nondegenerate module is recovered from its `(𝔤, K)`-module.** -/
theorem heckeModule_gkModule (hM : IsNondegenerate ℂ (archimedeanHeckeAlgebra I K) M) :
    (isCompatible_gkModule_complexLieSubtype hM J).heckeModule =
      (inferInstance : Module (Unitization ℂ (archimedeanHeckeAlgebra I K)) (GKCarrier hM)) := by
  refine Module.ext' _ _ fun r v ↦ ?_
  rw [GKModule.IsCompatible.heckeModule_smul_def, heckeAlgebraAction_gkModule]
  exact (r.smul_eq_fst_smul_add v).symm

end Recovery

/-! ### Morphisms and submodules -/

section Dictionary

variable {N : Type*} [AddCommGroup N] [Module (Unitization ℂ (archimedeanHeckeAlgebra I K)) N]
  [Module ℂ N] [IsScalarTower ℂ (Unitization ℂ (archimedeanHeckeAlgebra I K)) N]
  {hM : IsNondegenerate ℂ (archimedeanHeckeAlgebra I K) M}
  {hN : IsNondegenerate ℂ (archimedeanHeckeAlgebra I K) N}

/-- To prove a statement about all elements of `H(𝔤, K)`, it is enough to prove it for the products
`u * (a · dk)` and for sums. The measurable structure on `K`, which is needed to write `a · dk`, is
chosen here. -/
private theorem induction_ofTensor {p : archimedeanHeckeAlgebra I K → Prop}
    (add : ∀ S T, p S → p T → p (S + T))
    (tmul : ∀ [IsTopologicalGroup G] [MeasurableSpace K] [BorelSpace K]
      (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
      (a : representativeSubmodule ℂ K), p (ofTensor I K (u ⊗ₜ a)))
    (T : archimedeanHeckeAlgebra I K) : p T := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  let _ : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  obtain ⟨z, rfl⟩ := ofTensor_surjective I K T
  induction z using TensorProduct.inductionOn with
  | add y z hy hz => exact map_add (ofTensor I K) y z ▸ add _ _ hy hz
  | tmul u a => exact tmul u a

/-- **A morphism of `(𝔤, K)`-modules between nondegenerate modules is linear over `H(𝔤, K)`.** -/
theorem map_inr_smul (φ : (gkModule hM).Hom (gkModule hN)) (T : archimedeanHeckeAlgebra I K)
    (v : GKCarrier hM) :
    φ ((T : Unitization ℂ (archimedeanHeckeAlgebra I K)) • v) =
      (T : Unitization ℂ (archimedeanHeckeAlgebra I K)) • φ v := by
  induction T using induction_ofTensor with
  | add S T hS hT => simp only [Unitization.inr_add, add_smul, map_add, hS, hT]
  | tmul u a =>
    have h := (isContinuousGFinite_gkModule hM).map_heckeAction (isContinuousGFinite_gkModule hN)
      φ.toIntertwiningMap (.toConv a) v
    rw [GKModule.Hom.coe_toIntertwiningMap] at h
    rw [ofTensor_tmul_smul, ofTensor_tmul_smul, ← h]
    exact UniversalEnvelopingAlgebra.map_representation _ _ _ _ φ.toLieModuleHom u _

/-- **A `(𝔤, K)`-submodule of a nondegenerate module is stable under `H(𝔤, K)`.** -/
theorem inr_smul_mem_gkSubmodule (P : GKSubmodule (gkModule hM)) (T : archimedeanHeckeAlgebra I K)
    {v : GKCarrier hM} (hv : v ∈ P) :
    (T : Unitization ℂ (archimedeanHeckeAlgebra I K)) • v ∈ P := by
  induction T using induction_ofTensor with
  | add S T hS hT =>
    rw [Unitization.inr_add, add_smul]
    exact P.toLieSubmodule.add_mem hS hT
  | tmul u a =>
    have h : (isContinuousGFinite_gkModule hM).heckeAction (.toConv a) v ∈ P :=
      GKSubmodule.mem_toSubrepresentation.1 <| (isContinuousGFinite_gkModule hM).heckeAction_mem
        P.toSubrepresentation (.toConv a) (GKSubmodule.mem_toSubrepresentation.2 hv)
    rw [ofTensor_tmul_smul]
    have h' := UniversalEnvelopingAlgebra.map_representation _ _ _ _ P.toLieSubmodule.incl u ⟨_, h⟩
    exact h' ▸ SetLike.coe_mem _

variable (hM hN) in
/-- **The linear maps over `H(𝔤, K)` are the morphisms of `(𝔤, K)`-modules**, for nondegenerate
modules. -/
def gkModuleMapEquiv : (M →ₗ[Unitization ℂ (archimedeanHeckeAlgebra I K)] N) ≃ₗ[ℂ]
    (gkModule hM).Hom (gkModule hN) where
  toFun := gkModuleMap hM hN
  map_add' f g := by ext v; simp
  map_smul' c f := by ext v; simp
  invFun φ := (toGKCarrier hN).symm.toLinearMap ∘ₗ
    { toFun := φ
      map_add' := map_add φ
      map_smul' r v := by
        simp only [r.smul_eq_fst_smul_add, map_add, map_smul, map_inr_smul,
          RingHom.id_apply] } ∘ₗ (toGKCarrier hM).toLinearMap
  left_inv f := by ext v; simp
  right_inv φ := by ext v; simp

@[simp]
theorem gkModuleMapEquiv_apply (f : M →ₗ[Unitization ℂ (archimedeanHeckeAlgebra I K)] N) :
    gkModuleMapEquiv hM hN f = gkModuleMap hM hN f :=
  (rfl)

@[simp]
theorem gkModuleMapEquiv_symm_apply (φ : (gkModule hM).Hom (gkModule hN)) (m : M) :
    (gkModuleMapEquiv hM hN).symm φ m = (φ (toGKCarrier hM m)).val :=
  toGKCarrier_symm_apply hN _

variable (hM) in
/-- **The submodules over `H(𝔤, K)` are the `(𝔤, K)`-submodules**, for a nondegenerate module. -/
def gkSubmoduleOrderIso :
    Submodule (Unitization ℂ (archimedeanHeckeAlgebra I K)) (GKCarrier hM) ≃o
      GKSubmodule (gkModule hM) where
  toFun := gkSubmodule
  invFun P :=
    { P.toLieSubmodule.toSubmodule.toAddSubmonoid with
      smul_mem' r v hv := by
        rw [r.smul_eq_fst_smul_add]
        exact P.toLieSubmodule.add_mem (P.toLieSubmodule.smul_mem _ hv)
          (inr_smul_mem_gkSubmodule P r.snd hv) }
  left_inv N := Submodule.ext fun v ↦ mem_gkSubmodule
  right_inv P := GKSubmodule.ext fun v ↦ mem_gkSubmodule
  map_rel_iff' := gkSubmodule_le_gkSubmodule

@[simp]
theorem gkSubmoduleOrderIso_apply
    (P : Submodule (Unitization ℂ (archimedeanHeckeAlgebra I K)) (GKCarrier hM)) :
    gkSubmoduleOrderIso hM P = gkSubmodule P :=
  (rfl)

@[simp]
theorem mem_gkSubmoduleOrderIso_symm {P : GKSubmodule (gkModule hM)} {v : GKCarrier hM} :
    v ∈ (gkSubmoduleOrderIso hM).symm P ↔ v ∈ P := by
  rw [← mem_gkSubmodule, ← gkSubmoduleOrderIso_apply, OrderIso.apply_symm_apply]

variable (hM) in
/-- **A nondegenerate module is simple exactly when its `(𝔤, K)`-module is irreducible.** -/
theorem isIrreducible_gkModule_iff : (gkModule hM).IsIrreducible ↔
    IsSimpleModule (Unitization ℂ (archimedeanHeckeAlgebra I K)) M := by
  refine ⟨isSimpleModule_of_isIrreducible_gkModule hM, fun h ↦ ?_⟩
  have := IsSimpleModule.congr (toGKCarrier hM).symm
  exact (gkSubmoduleOrderIso hM).isSimpleOrder_iff.1 this.toIsSimpleOrder

end Dictionary

/-! ### The equivalence of categories -/

section Equivalence

open scoped ModuleCat.Algebra

-- The bodies of the two functors and of the equivalence are exposed, so that the statements about
-- the unit and the counit can identify the composites of the functors and their carriers.

variable (I J K) in
omit [I.Boundaryless] in
/-- The functor from nondegenerate modules over `H(𝔤, K)` to compatible `(𝔤, K)`-modules. -/
@[expose]
def toCompatibleGKMod : NondegMod.{v} ℂ (archimedeanHeckeAlgebra I K) ⥤
    CompatibleGKMod.{v} ((Lie.complexAd I G).comp K.subtype)
      (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _) where
  obj M := ⟨.of (gkModule M.isNondegenerate),
    (GKModuleCat.compatibleProperty_iff _).2 (isCompatible_gkModule_complexLieSubtype _ J)⟩
  map f := ObjectProperty.homMk (GKModuleCat.ofHom (gkModuleMap _ _ f.hom.hom))
  map_id M := by ext; simp
  map_comp f g := by ext; simp

omit [I.Boundaryless] in
@[simp]
theorem toCompatibleGKMod_map_hom {M N : NondegMod.{v} ℂ (archimedeanHeckeAlgebra I K)}
    (f : M ⟶ N) : ((toCompatibleGKMod I J K).map f).hom.hom =
      gkModuleMap M.isNondegenerate N.isNondegenerate f.hom.hom :=
  (rfl)

omit [I.Boundaryless] in
/-- The functor sends a module to its `(𝔤, K)`-module. -/
@[simp]
theorem toCompatibleGKMod_obj_obj (M : NondegMod.{v} ℂ (archimedeanHeckeAlgebra I K)) :
    ((toCompatibleGKMod I J K).obj M).obj = GKModuleCat.of (gkModule M.isNondegenerate) :=
  (rfl)

variable [IsTopologicalGroup G] [MeasurableSpace K] [BorelSpace K]

variable (I J K) in
/-- The functor from compatible `(𝔤, K)`-modules to nondegenerate modules over `H(𝔤, K)`. It keeps
the underlying vector space. -/
@[expose]
def ofCompatibleGKMod : CompatibleGKMod.{v} ((Lie.complexAd I G).comp K.subtype)
      (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _) ⥤
    NondegMod.{v} ℂ (archimedeanHeckeAlgebra I K) where
  obj N :=
    letI := N.isCompatible.heckeModule
    haveI := N.isCompatible.isScalarTower_heckeModule
    ⟨.of (Unitization ℂ (archimedeanHeckeAlgebra I K)) N.obj,
      (nondegenerateModuleProperty_iff _).2 N.isCompatible.isNondegenerate_heckeModule⟩
  map {N N'} f :=
    letI := N.isCompatible.heckeModule
    letI := N'.isCompatible.heckeModule
    ObjectProperty.homMk
      (ModuleCat.ofHom (N.isCompatible.heckeModuleMap N'.isCompatible f.hom.hom))
  map_id N := ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <|
    GKModule.IsCompatible.heckeModuleMap_id N.isCompatible
  map_comp {N N' N''} f g := ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <|
    N.isCompatible.heckeModuleMap_comp N'.isCompatible N''.isCompatible g.hom.hom f.hom.hom

variable {N N' : CompatibleGKMod.{v} ((Lie.complexAd I G).comp K.subtype)
      (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _)}

@[simp]
theorem ofCompatibleGKMod_map_hom (f : N ⟶ N') :
    ((ofCompatibleGKMod I J K).map f).hom.hom =
      N.isCompatible.heckeModuleMap N'.isCompatible f.hom.hom :=
  (rfl)

variable (N) in
/-- The functor sends a `(𝔤, K)`-module to its underlying vector space with the action of `H(𝔤, K)`
of `TauCeti.GKModule.IsCompatible.heckeModule`. -/
@[simp]
theorem ofCompatibleGKMod_obj_obj :
    letI := N.isCompatible.heckeModule
    ((ofCompatibleGKMod I J K).obj N).obj =
      ModuleCat.of (Unitization ℂ (archimedeanHeckeAlgebra I K)) N.obj :=
  (rfl)

/-- The identity map from a nondegenerate module to the module of its `(𝔤, K)`-module. -/
private def unitLinearEquiv (M : NondegMod.{v} ℂ (archimedeanHeckeAlgebra I K)) :
    M.obj ≃ₗ[Unitization ℂ (archimedeanHeckeAlgebra I K)]
      ((ofCompatibleGKMod I J K).obj ((toCompatibleGKMod I J K).obj M)).obj :=
  -- the target carries by definition the structure `heckeModule`, which `heckeModule_gkModule`
  -- identifies with that of the `GKCarrier`
  { (toGKCarrier M.isNondegenerate).toAddEquiv with
    map_smul' r m := ((toGKCarrier M.isNondegenerate).map_smul r m).trans
      congr(($(heckeModule_gkModule (J := J) M.isNondegenerate)).smul r
        (toGKCarrier M.isNondegenerate m)).symm }

variable (I J K) in
/-- A nondegenerate module is isomorphic to the module of its `(𝔤, K)`-module. -/
def moduleEquivUnitIso : 𝟭 (NondegMod.{v} ℂ (archimedeanHeckeAlgebra I K)) ≅
    toCompatibleGKMod I J K ⋙ ofCompatibleGKMod I J K :=
  NatIso.ofComponents (fun M ↦ ObjectProperty.isoMk _ (unitLinearEquiv M).toModuleIso)
    fun {M N} f ↦ by
      ext m
      -- The carrier of a composite functor is a `GKCarrier` only after unfolding the functors, so
      -- `simp` cannot match the lemmas on `gkModuleMap` and `heckeModuleMap`. They are applied as
      -- terms, here and for the counit below.
      have h : ((ofCompatibleGKMod I J K).map ((toCompatibleGKMod I J K).map f)).hom.hom
          (toGKCarrier M.isNondegenerate m) =
            gkModuleMap M.isNondegenerate N.isNondegenerate f.hom.hom (toGKCarrier _ m) :=
        ((toCompatibleGKMod I J K).obj M).isCompatible.heckeModuleMap_apply
          ((toCompatibleGKMod I J K).obj N).isCompatible _ _
      exact (h.trans (gkModuleMap_toGKCarrier f.hom.hom m)).symm

-- Here and for the counit, `simp` must apply the lemma before it rewrites the composite functor in
-- the type of the component, hence `simp↓`.
/-- The unit is the identity map of the module. -/
@[simp↓]
theorem moduleEquivUnitIso_hom_app_apply (M : NondegMod.{v} ℂ (archimedeanHeckeAlgebra I K))
    (m : M.obj) : ((moduleEquivUnitIso I J K).hom.app M).hom.hom m =
      toGKCarrier M.isNondegenerate m :=
  (rfl)

/-- The inverse of the unit is the identity map of the module. -/
@[simp↓]
theorem moduleEquivUnitIso_inv_app_apply (M : NondegMod.{v} ℂ (archimedeanHeckeAlgebra I K))
    (v : GKCarrier M.isNondegenerate) :
    ((moduleEquivUnitIso I J K).inv.app M).hom.hom v = v.val :=
  toGKCarrier_symm_apply M.isNondegenerate v

variable (N) in
/-- The identity map to a compatible `(𝔤, K)`-module from the `(𝔤, K)`-module of its module. This is
not an instance of `TauCeti.GKModule.IsCompatible.ofGKModuleHeckeModule`: there the scalars `ℂ` act
on the source as on `N`, while on an object of `NondegMod` they act through the unitization. The two
`ℂ`-module structures are equal, but not by definition. -/
private def counitHom :
    ((toCompatibleGKMod I J K).obj ((ofCompatibleGKMod I J K).obj N)).obj.gkModule.Hom
      N.obj.gkModule :=
  N.isCompatible.homOfMapSMul ((ofCompatibleGKMod I J K).obj N).isNondegenerate (.id N.obj)
    N.isCompatible.heckeModule_inr_smul

variable (N) in
/-- The component of the counit at `N`. -/
private def counitObjIso : (ofCompatibleGKMod I J K ⋙ toCompatibleGKMod I J K).obj N ≅ N :=
  ObjectProperty.isoMk _ (GKModuleCat.isoOfBijective (counitHom N)
    (N.isCompatible.homOfMapSMul_bijective _ _ _ Function.bijective_id))

variable (N) in
private theorem counitObjIso_hom_apply
    (v : ((ofCompatibleGKMod I J K ⋙ toCompatibleGKMod I J K).obj N).obj) :
    (counitObjIso N).hom.hom.hom v = GKCarrier.val (M := ((ofCompatibleGKMod I J K).obj N).obj)
      (hM := ((ofCompatibleGKMod I J K).obj N).isNondegenerate) v :=
  (congrArg (fun φ ↦ GKModuleCat.Hom.hom φ v)
    (GKModuleCat.isoOfBijective_hom (counitHom N)
      (N.isCompatible.homOfMapSMul_bijective _ _ _ Function.bijective_id))).trans <|
    N.isCompatible.homOfMapSMul_apply ((ofCompatibleGKMod I J K).obj N).isNondegenerate
      (.id N.obj) N.isCompatible.heckeModule_inr_smul v

variable (I J K) in
/-- The `(𝔤, K)`-module of the module of a compatible `(𝔤, K)`-module is isomorphic to the given
one. -/
def moduleEquivCounitIso : ofCompatibleGKMod I J K ⋙ toCompatibleGKMod I J K ≅
    𝟭 (CompatibleGKMod.{v} ((Lie.complexAd I G).comp K.subtype)
      (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _)) :=
  NatIso.ofComponents counitObjIso fun {N N'} f ↦ by
    ext v
    have h : (((ofCompatibleGKMod I J K ⋙ toCompatibleGKMod I J K).map f).hom.hom v).val =
        N.isCompatible.heckeModuleMap N'.isCompatible f.hom.hom v.val :=
      val_gkModuleMap_apply ((ofCompatibleGKMod I J K).map f).hom.hom v
    rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, counitObjIso_hom_apply,
      counitObjIso_hom_apply, h]
    exact N.isCompatible.heckeModuleMap_apply N'.isCompatible f.hom.hom _

variable (N) in
/-- The counit is the identity map of the `(𝔤, K)`-module. -/
@[simp↓]
theorem moduleEquivCounitIso_hom_app_apply
    (v : ((ofCompatibleGKMod I J K ⋙ toCompatibleGKMod I J K).obj N).obj) :
    ((moduleEquivCounitIso I J K).hom.app N).hom.hom v =
      GKCarrier.val (M := ((ofCompatibleGKMod I J K).obj N).obj)
        (hM := ((ofCompatibleGKMod I J K).obj N).isNondegenerate) v :=
  counitObjIso_hom_apply N v

variable (N) in
/-- The inverse of the counit is the identity map of the `(𝔤, K)`-module. -/
@[simp↓]
theorem moduleEquivCounitIso_inv_app_apply (v : N.obj) :
    ((moduleEquivCounitIso I J K).inv.app N).hom.hom v =
      toGKCarrier (M := ((ofCompatibleGKMod I J K).obj N).obj)
        ((ofCompatibleGKMod I J K).obj N).isNondegenerate v := by
  have h := (ConcreteCategory.comp_apply ((moduleEquivCounitIso I J K).inv.app N).hom
    ((moduleEquivCounitIso I J K).hom.app N).hom v).symm.trans
      (congr(($((moduleEquivCounitIso I J K).inv_hom_id_app N)).hom.hom v).trans
        (ConcreteCategory.id_apply v))
  exact GKCarrier.ext <|
    ((moduleEquivCounitIso_hom_app_apply N _).symm.trans h).trans
      (val_toGKCarrier (M := ((ofCompatibleGKMod I J K).obj N).obj)
        ((ofCompatibleGKMod I J K).obj N).isNondegenerate v).symm

variable (I J K) in
/-- **Nondegenerate modules over the archimedean Hecke algebra are compatible `(𝔤, K)`-modules**:
the equivalence between the category of nondegenerate modules over `H(𝔤, K)` and the category of
compatible `(𝔤, K)`-modules. -/
@[expose]
def moduleEquiv : NondegMod.{v} ℂ (archimedeanHeckeAlgebra I K) ≌
    CompatibleGKMod.{v} ((Lie.complexAd I G).comp K.subtype)
      (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _) where
  functor := toCompatibleGKMod I J K
  inverse := ofCompatibleGKMod I J K
  unitIso := moduleEquivUnitIso I J K
  counitIso := moduleEquivCounitIso I J K
  functor_unitIso_comp M := by
    ext v
    have h :
        (((toCompatibleGKMod I J K).map ((moduleEquivUnitIso I J K).hom.app M)).hom.hom v).val =
          ((moduleEquivUnitIso I J K).hom.app M).hom.hom v.val :=
      val_gkModuleMap_apply ((moduleEquivUnitIso I J K).hom.app M).hom.hom v
    rw [ObjectProperty.FullSubcategory.comp_hom, ConcreteCategory.comp_apply,
      moduleEquivCounitIso_hom_app_apply, h, moduleEquivUnitIso_hom_app_apply]
    exact (toGKCarrier_val M.isNondegenerate v).trans (ConcreteCategory.id_apply v).symm

/-- The functor of the equivalence sends a module to its `(𝔤, K)`-module. -/
@[simp]
theorem moduleEquiv_functor : (moduleEquiv I J K).functor = toCompatibleGKMod.{v} I J K :=
  (rfl)

/-- The inverse of the equivalence sends a `(𝔤, K)`-module to its module. -/
@[simp]
theorem moduleEquiv_inverse : (moduleEquiv I J K).inverse = ofCompatibleGKMod.{v} I J K :=
  (rfl)

/-- The unit of the equivalence is `TauCeti.archimedeanHeckeAlgebra.moduleEquivUnitIso`. -/
@[simp]
theorem moduleEquiv_unitIso : (moduleEquiv I J K).unitIso = moduleEquivUnitIso.{v} I J K :=
  (rfl)

/-- The counit of the equivalence is `TauCeti.archimedeanHeckeAlgebra.moduleEquivCounitIso`. -/
@[simp]
theorem moduleEquiv_counitIso :
    (moduleEquiv I J K).counitIso = moduleEquivCounitIso.{v} I J K :=
  (rfl)

end Equivalence

end archimedeanHeckeAlgebra

end TauCeti
