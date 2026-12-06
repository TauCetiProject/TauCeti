/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Associated.Map
public import TauCeti.Topology.FiberBundle.Associated.Principal
public import TauCeti.Topology.FiberBundle.Associated.Pullback
public import TauCeti.Topology.FiberBundle.Pullback

/-!
# Maps of associated bundles over a map of bases

Let `P → B` and `Q → B'` be principal `G`-bundles and let `φ` be a map of principal bundles over a
continuous map `f : B → B'`: for each `b`, a map `φ b : P b → Q (f b)` commuting with the right
action of `G`. For every left `G`-space `F` it induces the map

`P ×_G F → Q ×_G F`,  `[p, v] ↦ [φ b p, v]`

of associated bundles over `f` (`TauCeti.AssociatedBundle.totalSpaceBaseMap`). On each fibre it is
a bijection `(P ×_G F)_b ≃ (Q ×_G F)_(f b)` (`TauCeti.AssociatedBundle.baseMapEquiv`), because an
equivariant map between fibres of principal bundles is a bijection of `G`-torsors. It is
continuous when `φ` is continuous on total spaces
(`TauCeti.AssociatedBundle.continuous_totalSpaceBaseMap`), since `[p, v]` depends continuously on
the pair and `(p, v) ↦ [p, v]` is a quotient map.

When `f` is an embedding, or a closed embedding, so is the induced map
(`TauCeti.AssociatedBundle.isEmbedding_totalSpaceBaseMap`,
`TauCeti.AssociatedBundle.isClosedEmbedding_totalSpaceBaseMap`). The proof factors it as the
homeomorphism `P ×_G F ≃ₜ (f^* Q) ×_G F` induced by the equivariant comparison of `P` with the
pullback `f^* Q` (`TauCeti.AssociatedBundle.homeomorphOfEquivariant`), the homeomorphism
`(f^* Q) ×_G F ≃ₜ f^* (Q ×_G F)` (`TauCeti.AssociatedBundle.pullbackHomeomorph`), and the
canonical lift of the pullback bundle `f^* (Q ×_G F)` to `Q ×_G F`, which is a (closed) embedding
along a (closed) embedding `f` (`Bundle.Pullback.isClosedEmbedding_lift`).

The construction is natural: it commutes with the maps `[p, v] ↦ [p, h v]` induced by equivariant
maps `h : F →[G] F'` of model fibres (`TauCeti.AssociatedBundle.totalSpaceBaseMap_totalSpaceMap`),
and it is compatible with composition of maps of principal bundles
(`TauCeti.AssociatedBundle.totalSpaceBaseMap_comp`). A typical use is a sequence of finite
approximations `P₀ → P₁ → ⋯` to a universal principal bundle, which induces closed embeddings
`P₀ ×_G F → P₁ ×_G F → ⋯` of the associated bundles.

## Main definitions

* `TauCeti.AssociatedBundle.baseMapEquiv f φ hφ b`: the fibrewise bijection
  `(P ×_G F)_b ≃ (Q ×_G F)_(f b)`, `[p, v] ↦ [φ b p, v]`.
* `TauCeti.AssociatedBundle.totalSpaceBaseMap f φ hφ`: the induced map of total spaces.

## References

* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 4, §§4–5 (morphisms of principal bundles and the induced maps of associated bundles).
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, §10.7.
-/

public section

noncomputable section

open Bundle MulOpposite Set Topology

namespace TauCeti.AssociatedBundle

variable {G B B' F : Type*} [TopologicalSpace B] [TopologicalSpace B'] [Group G]
  [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {Q : B' → Type*} [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]
  [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
  (f : C(B, B')) (φ : ∀ b, P b → Q (f b))
  (hφ : ∀ b (p : P b) (g : G), φ b (op g • p) = op g • φ b p)

/-! ### The fibrewise bijection -/

/-- The fibrewise map `[p, v] ↦ [φ b p, v]` from the associated bundle of `P` over `b` to the
associated bundle of `Q` over `f b`, induced by a map `φ` of principal bundles over `f`. It is the
bijection of `P ×_G F` with the associated bundle of the pullback `f^* Q` induced by the equivariant
map `φ` (`TauCeti.AssociatedBundle.equivOfEquivariant`), followed by the identification of the
latter with the pullback of `Q ×_G F` (`TauCeti.AssociatedBundle.pullbackEquiv`). -/
def baseMapEquiv (b : B) : AssociatedBundle G P F b ≃ AssociatedBundle G Q F (f b) :=
  haveI := nonempty_fiber_of_nonempty G Q
  (equivOfEquivariant (Q := (f : B → B') *ᵖ Q) (MonoidHom.id G) φ hφ (fun _ _ ↦ rfl) b).trans
    (pullbackEquiv f b)

/-- **The induced map on classes.** The map induced by `φ` sends `[p, v]` to `[φ b p, v]`. -/
@[simp]
theorem baseMapEquiv_mk {b : B} (p : P b) (v : F) :
    baseMapEquiv (F := F) f φ hφ b (mk G p v) = mk G (φ b p) v := by
  have := nonempty_fiber_of_nonempty G Q
  -- The pullback fibre `(f *ᵖ Q) b` is `Q (f b)` by definition, which `rw` does not see through.
  exact (congrArg (pullbackEquiv f b) (equivOfEquivariant_mk (Q := (f : B → B') *ᵖ Q)
    (MonoidHom.id G) φ hφ (fun _ _ ↦ rfl) p v)).trans (pullbackEquiv_mk f b (φ b p) v)

/-- The inverse of the induced fibrewise bijection sends `[φ b p, v]` back to `[p, v]`. -/
@[simp]
theorem baseMapEquiv_symm_mk {b : B} (p : P b) (v : F) :
    (baseMapEquiv (F := F) f φ hφ b).symm (mk G (φ b p) v) = mk G p v :=
  (baseMapEquiv f φ hφ b).symm_apply_eq.2 (baseMapEquiv_mk f φ hφ p v).symm

/-! ### The map of total spaces -/

/-- **The map of associated bundles induced by a map of principal bundles.** A map `φ` of principal
`G`-bundles `P → Q` over a continuous map `f : B → B'` induces the map `[p, v] ↦ [φ b p, v]` from
the total space of `P ×_G F` to the total space of `Q ×_G F`, lying over `f`. -/
def totalSpaceBaseMap (z : TotalSpace F (AssociatedBundle G P F)) :
    TotalSpace F (AssociatedBundle G Q F) :=
  ⟨f z.proj, baseMapEquiv f φ hφ z.proj z.snd⟩

theorem totalSpaceBaseMap_def (z : TotalSpace F (AssociatedBundle G P F)) :
    totalSpaceBaseMap f φ hφ z = ⟨f z.proj, baseMapEquiv f φ hφ z.proj z.snd⟩ :=
  (rfl)

/-- The induced map of total spaces lies over `f`. -/
@[simp]
theorem totalSpaceBaseMap_proj (z : TotalSpace F (AssociatedBundle G P F)) :
    (totalSpaceBaseMap f φ hφ z).proj = f z.proj :=
  (rfl)

/-- The induced map of total spaces sends `[p, v]` over `b` to `[φ b p, v]` over `f b`. -/
@[simp]
theorem totalSpaceBaseMap_mk {b : B} (p : P b) (v : F) :
    totalSpaceBaseMap f φ hφ ⟨b, mk G p v⟩ = ⟨f b, mk G (φ b p) v⟩ :=
  congrArg (TotalSpace.mk (f b)) (baseMapEquiv_mk f φ hφ p v)

/-- Over an injective map of bases, the induced map of total spaces is injective. -/
theorem totalSpaceBaseMap_injective (hf : Function.Injective f) :
    Function.Injective (totalSpaceBaseMap (F := F) f φ hφ) := by
  rintro ⟨b, w⟩ ⟨b', w'⟩ h
  obtain rfl : b = b' := hf (congrArg TotalSpace.proj h)
  exact congrArg (TotalSpace.mk b) ((baseMapEquiv f φ hφ b).injective (TotalSpace.mk_inj.1 h))

/-- The image of the induced map of total spaces is the part of `Q ×_G F` over the image of `f`. -/
theorem range_totalSpaceBaseMap :
    range (totalSpaceBaseMap (F := F) f φ hφ) =
      TotalSpace.proj ⁻¹' range f := by
  refine Subset.antisymm (range_subset_iff.2 fun z ↦ ⟨z.proj, rfl⟩) ?_
  rintro ⟨_, w⟩ ⟨b, rfl⟩
  exact ⟨⟨b, (baseMapEquiv f φ hφ b).symm w⟩, by simp [totalSpaceBaseMap_def]⟩

variable {f φ}

/-- **Continuity of the induced map.** If `φ` is continuous as a map of total spaces of principal
bundles, the induced map of total spaces of associated bundles is continuous. -/
theorem continuous_totalSpaceBaseMap
    (hφc : Continuous fun x : TotalSpace G P ↦ TotalSpace.mk' G (f x.proj) (φ x.proj x.snd)) :
    Continuous (totalSpaceBaseMap (F := F) f φ hφ) := by
  rw [(isOpenQuotientMap_totalSpaceMk_mk G P F).isQuotientMap.continuous_iff]
  refine (Continuous.totalSpaceMk_associatedBundleMk (G := G) (P := Q)
    (f := fun x : TotalSpace G P × F ↦ f x.1.proj) (p := fun x ↦ φ x.1.proj x.1.snd)
    (hφc.comp continuous_fst) continuous_snd).congr fun ⟨⟨b, p⟩, v⟩ ↦
      (totalSpaceBaseMap_mk f φ hφ p v).symm

section Embedding

variable [ContinuousInv G]

/-- The induced map of total spaces is the composite of the homeomorphism
`P ×_G F ≃ₜ (f^* Q) ×_G F` induced by the equivariant comparison of `P` with `f^* Q`, the
homeomorphism `(f^* Q) ×_G F ≃ₜ f^* (Q ×_G F)` and the canonical lift of `f^* (Q ×_G F)`. -/
private theorem totalSpaceBaseMap_eq_lift_comp [∀ b, Nonempty (Q b)]
    (hφc : Continuous fun x : TotalSpace G P ↦ TotalSpace.mk' G (f x.proj) (φ x.proj x.snd)) :
    totalSpaceBaseMap (F := F) f φ hφ =
      Pullback.lift f ∘ pullbackHomeomorph (G := G) (P := Q) (F := F) f ∘
        homeomorphOfEquivariant (Q := (f : B → B') *ᵖ Q) (F := F) (MonoidHom.id G) φ hφ
          (Pullback.continuous_iff.2 ⟨FiberBundle.continuous_proj G P, hφc⟩)
          fun _ _ ↦ rfl := by
  funext z
  obtain ⟨b, w⟩ := z
  obtain ⟨p, v, rfl⟩ := exists_mk w
  rw [Function.comp_apply, Function.comp_apply,
    homeomorphOfEquivariant_mk (Q := (f : B → B') *ᵖ Q) (MonoidHom.id G) φ hφ _ (fun _ _ ↦ rfl) p v,
    pullbackHomeomorph_mk, totalSpaceBaseMap_mk, Pullback.lift_mk]

/-- **The induced map along an embedding.** If `f` is an embedding and `φ` is continuous, the
induced map of total spaces of associated bundles is an embedding. -/
theorem isEmbedding_totalSpaceBaseMap (hf : IsEmbedding f)
    (hφc : Continuous fun x : TotalSpace G P ↦ TotalSpace.mk' G (f x.proj) (φ x.proj x.snd)) :
    IsEmbedding (totalSpaceBaseMap (F := F) f φ hφ) := by
  have := nonempty_fiber_of_nonempty G Q
  rw [totalSpaceBaseMap_eq_lift_comp hφ hφc]
  exact (Pullback.isEmbedding_lift hf).comp
    ((Homeomorph.isEmbedding _).comp (Homeomorph.isEmbedding _))

/-- **The induced map along a closed embedding.** If `f` is a closed embedding and `φ` is
continuous, the induced map of total spaces of associated bundles is a closed embedding. -/
theorem isClosedEmbedding_totalSpaceBaseMap (hf : IsClosedEmbedding f)
    (hφc : Continuous fun x : TotalSpace G P ↦ TotalSpace.mk' G (f x.proj) (φ x.proj x.snd)) :
    IsClosedEmbedding (totalSpaceBaseMap (F := F) f φ hφ) := by
  have := nonempty_fiber_of_nonempty G Q
  rw [totalSpaceBaseMap_eq_lift_comp hφ hφc]
  exact (Pullback.isClosedEmbedding_lift hf).comp
    ((Homeomorph.isClosedEmbedding _).comp (Homeomorph.isClosedEmbedding _))

end Embedding

/-! ### Naturality -/

variable (f φ)

/-- **Naturality in the model fibre.** The map induced by a map of principal bundles commutes with
the maps `[p, v] ↦ [p, h v]` induced by an equivariant map `h` of model fibres. -/
theorem totalSpaceBaseMap_totalSpaceMap {F' : Type*} [TopologicalSpace F'] [MulAction G F']
    [ContinuousSMul G F'] (h : F →[G] F') (z : TotalSpace F (AssociatedBundle G P F)) :
    totalSpaceBaseMap f φ hφ (totalSpaceMap h z) =
      totalSpaceMap h (totalSpaceBaseMap f φ hφ z) := by
  obtain ⟨b, w⟩ := z
  obtain ⟨p, v, rfl⟩ := exists_mk w
  simp only [totalSpaceMap_mk, totalSpaceBaseMap_mk]

/-- The identity map of a principal bundle induces the identity of every associated bundle. -/
@[simp]
theorem totalSpaceBaseMap_id :
    totalSpaceBaseMap (F := F) (ContinuousMap.id B) (fun _ p ↦ p) (fun _ _ _ ↦ rfl) =
      (id : TotalSpace F (AssociatedBundle G P F) → _) := by
  funext z
  obtain ⟨b, w⟩ := z
  obtain ⟨p, v, rfl⟩ := exists_mk w
  rw [id_eq]
  -- The statement only typechecks because `P (ContinuousMap.id B b)` reduces to `P b` (the fibre
  -- map `fun _ p ↦ p` is typed through it), so `totalSpaceBaseMap_mk` closes the goal up to the
  -- same reduction `ContinuousMap.id B b = b`; `rw`/`simp` cannot see through it.
  exact totalSpaceBaseMap_mk (ContinuousMap.id B) (fun _ p ↦ p) (fun _ _ _ ↦ rfl) p v

/-- **Functoriality.** The map induced by a composite of maps of principal bundles is the
composite of the induced maps. -/
theorem totalSpaceBaseMap_comp {B'' : Type*} [TopologicalSpace B''] {R : B'' → Type*}
    [TopologicalSpace (TotalSpace G R)] [∀ b, TopologicalSpace (R b)] [FiberBundle G R]
    [∀ b, MulAction Gᵐᵒᵖ (R b)] [PrincipalBundle G R] (f' : C(B', B'')) (φ' : ∀ b, Q b → R (f' b))
    (hφ' : ∀ b (q : Q b) (g : G), φ' b (op g • q) = op g • φ' b q) :
    totalSpaceBaseMap (F := F) (f'.comp f) (fun b p ↦ φ' (f b) (φ b p))
        (fun b p g ↦ by simp only [hφ, hφ']) =
      totalSpaceBaseMap f' φ' hφ' ∘ totalSpaceBaseMap f φ hφ := by
  funext z
  obtain ⟨b, w⟩ := z
  obtain ⟨p, v, rfl⟩ := exists_mk w
  simp only [totalSpaceBaseMap_mk, Function.comp_apply, ContinuousMap.comp_apply]

end TauCeti.AssociatedBundle
