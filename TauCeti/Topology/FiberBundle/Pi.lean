/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.FiberBundle.Constructions

/-!
# The fibrewise product of finitely many fibre bundles

For a family of fibre bundles `E i → B` with model fibres `F i`, indexed by a type `ι`, the
fibrewise product is the bundle `fun b ↦ ∀ i, E i b` over `B` with model fibre `∀ i, F i`. For
two factors it is Mathlib's `E₁ ×ᵇ E₂` (`FiberBundle.prod`); the construction here follows that
one, with the intersection of finitely many base sets in place of the intersection of two.

* **Topology.** The total space carries the topology induced by the map
  `p ↦ (p.proj, fun i ↦ ⟨p.proj, p.snd i⟩)` into `B × ∀ i, TotalSpace (F i) (E i)`
  (`FiberBundle.Pi.topologicalSpace`). The base point is part of the map so that the projection is
  continuous also when `ι` is empty. A map into the total space is continuous exactly when its base
  point and all its components, read in the total spaces of the factors, are
  (`FiberBundle.Pi.continuous_iff`).
* **Trivializations.** Trivializations `e i` of the factors give a trivialization
  `Bundle.Trivialization.pi e` of the product, over the intersection of their base sets, which is
  open when `ι` is finite.
* **Fibre bundle.** For finite `ι`, the fibrewise product of fibre bundles is a fibre bundle
  (`FiberBundle.pi`), whose atlas consists of the products of trivializations of the atlases of the
  factors.

The fibrewise product of vector bundles is a vector bundle (`VectorBundle.pi`, in
`TauCeti.Topology.VectorBundle.Pi`). Its first use is the direct sum of the restrictions of a
universal line over `X × Y` to the slices `{xⱼ} × Y` through finitely many points `xⱼ`, whose
Euler class is the class of the point constraints on the parameter space `Y`.
-/

public section

noncomputable section

open Bundle Set Topology

variable {B : Type*} {ι : Type*} (F : ι → Type*) (E : ι → B → Type*)

namespace FiberBundle.Pi

variable [TopologicalSpace B] [∀ i, TopologicalSpace (TotalSpace (F i) (E i))]

/-- The topology on the total space of the fibrewise product `fun b ↦ ∀ i, E i b` of a family of
bundles: the topology induced by the map `p ↦ (p.proj, fun i ↦ ⟨p.proj, p.snd i⟩)` into
`B × ∀ i, TotalSpace (F i) (E i)`. -/
instance topologicalSpace : TopologicalSpace (TotalSpace (∀ i, F i) (fun b ↦ ∀ i, E i b)) :=
  TopologicalSpace.induced
    (fun p ↦ (p.proj, fun i ↦ (⟨p.proj, p.snd i⟩ : TotalSpace (F i) (E i)))) inferInstance

/-- The map from the total space of the fibrewise product into `B × ∀ i, TotalSpace (F i) (E i)`,
recording the base point and the components, is inducing. -/
theorem isInducing_diag :
    IsInducing (fun p : TotalSpace (∀ i, F i) (fun b ↦ ∀ i, E i b) ↦
      (p.proj, fun i ↦ (⟨p.proj, p.snd i⟩ : TotalSpace (F i) (E i)))) :=
  ⟨rfl⟩

variable {F E}

/-- **Continuity into a fibrewise product**: a map into the total space of `fun b ↦ ∀ i, E i b` is
continuous exactly when its base point is and each of its components, read in the total space of
`E i`, is. -/
theorem continuous_iff {Z : Type*} [TopologicalSpace Z]
    {f : Z → TotalSpace (∀ i, F i) (fun b ↦ ∀ i, E i b)} :
    Continuous f ↔ Continuous (fun z ↦ (f z).proj) ∧
      ∀ i, Continuous (fun z ↦ (⟨(f z).proj, (f z).snd i⟩ : TotalSpace (F i) (E i))) := by
  rw [(isInducing_diag F E).continuous_iff, continuous_prodMk, continuous_pi_iff]
  rfl

/-- The projection of the total space of a fibrewise product to the base is continuous. -/
@[fun_prop]
theorem continuous_proj : Continuous (π (∀ i, F i) (fun b ↦ ∀ i, E i b)) :=
  (continuous_iff.1 continuous_id).1

/-- Each component map from the total space of a fibrewise product to the total space of a factor
is continuous. -/
@[fun_prop]
theorem continuous_component (i : ι) :
    Continuous (fun p : TotalSpace (∀ i, F i) (fun b ↦ ∀ i, E i b) ↦
      (⟨p.proj, p.snd i⟩ : TotalSpace (F i) (E i))) :=
  (continuous_iff.1 continuous_id).2 i

end FiberBundle.Pi

open FiberBundle

namespace Bundle.Trivialization

variable [TopologicalSpace B] [∀ i, TopologicalSpace (F i)]
  [∀ i, TopologicalSpace (TotalSpace (F i) (E i))] {F E}
  (e : ∀ i, Trivialization (F i) (π (F i) (E i)))

/-- The forward map of the trivialization of a fibrewise product, which reads each component in
the trivialization of its factor, is continuous on its source. -/
theorem Pi.continuousOn_toFun :
    ContinuousOn (fun p : TotalSpace (∀ i, F i) (fun b ↦ ∀ i, E i b) ↦
        (p.proj, fun i ↦ (e i ⟨p.proj, p.snd i⟩).2))
      (π (∀ i, F i) (fun b ↦ ∀ i, E i b) ⁻¹' ⋂ i, (e i).baseSet) := by
  refine Pi.continuous_proj.continuousOn.prodMk (continuousOn_pi.2 fun i ↦ ?_)
  refine continuous_snd.comp_continuousOn ((e i).continuousOn.comp
    (Pi.continuous_component i).continuousOn fun p hp ↦ ?_)
  rw [(e i).source_eq]
  exact mem_iInter.1 hp i

variable [∀ i b, Zero (E i b)]

/-- The inverse map of the trivialization of a fibrewise product is continuous on its target. -/
theorem Pi.continuousOn_invFun :
    ContinuousOn (fun x : B × ∀ i, F i ↦
        (⟨x.1, fun i ↦ (e i).symm x.1 (x.2 i)⟩ : TotalSpace (∀ i, F i) (fun b ↦ ∀ i, E i b)))
      ((⋂ i, (e i).baseSet) ×ˢ univ) := by
  rw [(Pi.isInducing_diag F E).continuousOn_iff]
  refine continuousOn_fst.prodMk (continuousOn_pi.2 fun i ↦ ?_)
  exact (e i).continuousOn_symm.comp (continuous_fst.prodMk
    ((continuous_apply i).comp continuous_snd)).continuousOn
    fun x hx ↦ ⟨mem_iInter.1 hx.1 i, mem_univ _⟩

variable [Finite ι]

/-- **The trivialization of a fibrewise product.** Trivializations `e i` of finitely many bundles
`E i` give a trivialization of `fun b ↦ ∀ i, E i b`, over the intersection of their base sets,
which reads each component in the trivialization of its factor. -/
@[expose, simps!]
def pi : Trivialization (∀ i, F i) (π (∀ i, F i) (fun b ↦ ∀ i, E i b)) where
  toFun p := (p.proj, fun i ↦ (e i ⟨p.proj, p.snd i⟩).2)
  invFun x := ⟨x.1, fun i ↦ (e i).symm x.1 (x.2 i)⟩
  source := π (∀ i, F i) (fun b ↦ ∀ i, E i b) ⁻¹' ⋂ i, (e i).baseSet
  target := (⋂ i, (e i).baseSet) ×ˢ univ
  map_source' _ h := ⟨h, mem_univ _⟩
  map_target' _ h := h.1
  left_inv' := by
    rintro ⟨b, v⟩ hb
    simp only [mem_preimage, mem_iInter] at hb
    simp only [TotalSpace.mk_inj]
    exact funext fun i ↦ (e i).symm_apply_apply_mk (hb i) (v i)
  right_inv' := by
    rintro ⟨b, w⟩ hb
    simp only [mem_prod, mem_iInter] at hb
    simp only [Prod.mk.injEq, true_and]
    exact funext fun i ↦ congrArg Prod.snd ((e i).apply_mk_symm (hb.1 i) (w i))
  open_source := (isOpen_iInter_of_finite fun i ↦ (e i).open_baseSet).preimage Pi.continuous_proj
  open_target := (isOpen_iInter_of_finite fun i ↦ (e i).open_baseSet).prod isOpen_univ
  continuousOn_toFun := Pi.continuousOn_toFun e
  continuousOn_invFun := Pi.continuousOn_invFun e
  baseSet := ⋂ i, (e i).baseSet
  open_baseSet := isOpen_iInter_of_finite fun i ↦ (e i).open_baseSet
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

/-- A point lies in the base set of the trivialization of a fibrewise product exactly when it lies
in the base set of every factor. -/
theorem mem_pi_baseSet {b : B} : b ∈ (pi e).baseSet ↔ ∀ i, b ∈ (e i).baseSet :=
  mem_iInter

/-- The inverse of the trivialization of a fibrewise product reads each component in the inverse
of the trivialization of its factor. -/
theorem pi_symm_apply (b : B) (w : ∀ i, F i) :
    (pi e).toPartialEquiv.symm (b, w) = ⟨b, fun i ↦ (e i).symm b (w i)⟩ :=
  rfl

end Bundle.Trivialization

variable [TopologicalSpace B] [∀ i, TopologicalSpace (F i)]
  [∀ i, TopologicalSpace (TotalSpace (F i) (E i))] [∀ i b, Zero (E i b)]
  [∀ i b, TopologicalSpace (E i b)] [∀ i, FiberBundle (F i) (E i)] [Finite ι]

/-- **The fibrewise product of finitely many fibre bundles is a fibre bundle**, with the products
of trivializations of the atlases of the factors as its atlas. -/
@[simps]
instance FiberBundle.pi : FiberBundle (∀ i, F i) (fun b ↦ ∀ i, E i b) where
  totalSpaceMk_isInducing' b := by
    rw [← (Pi.isInducing_diag F E).of_comp_iff]
    exact (isInducing_prodMkRight b).comp
      (IsInducing.piMap fun i ↦ totalSpaceMk_isInducing (F i) (E i) b)
  trivializationAtlas' := { t | ∃ (e : ∀ i, Trivialization (F i) (π (F i) (E i)))
    (_ : ∀ i, MemTrivializationAtlas (e i)), t = Trivialization.pi e }
  trivializationAt' b := Trivialization.pi fun i ↦ trivializationAt (F i) (E i) b
  mem_baseSet_trivializationAt' b :=
    mem_iInter.2 fun i ↦ mem_baseSet_trivializationAt (F i) (E i) b
  trivialization_mem_atlas' b := ⟨_, fun i ↦ inferInstance, rfl⟩

instance {e : ∀ i, Trivialization (F i) (π (F i) (E i))} [∀ i, MemTrivializationAtlas (e i)] :
    MemTrivializationAtlas (Trivialization.pi e) where
  out := ⟨e, inferInstance, rfl⟩
