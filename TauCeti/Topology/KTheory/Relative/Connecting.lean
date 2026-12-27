/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.KTheory.Relative.Homotopy
public import TauCeti.Topology.KTheory.Relative.Triple
public import TauCeti.Topology.Homotopy.RelativeCylinder

import TauCeti.Topology.KTheory.Relative.Excision
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.ClosedExtension

/-!
# The connecting map in relative topological `K`-theory

For closed subspaces `Z ⊆ Y` of a compact Hausdorff space `X`, and real or complex bundles, this
file constructs the connecting map

```text
δ : K(Y × [0, 1], Z × [0, 1] ∪ Y × {0, 1}) ──▶ K(X, Y)
```

(`TauCeti.RelativeTopologicalKZero.connecting`). Its source is `K⁻¹(Y, Z)`, written without a
quotient space. The map is natural, and it continues the exact sequence of the triple
`K(X, Y) → K(X, Z) → K(Y, Z)` two terms to the left:

```text
K(X × [0, 1], Z × [0, 1] ∪ X × {0, 1}) ──▶ K(Y × [0, 1], Z × [0, 1] ∪ Y × {0, 1}) ──δ──▶
  K(X, Y) ──▶ K(X, Z) ──▶ K(Y, Z)
```

The cone boundary `B = Z × [0, 1] ∪ X × {0} ∪ Y × {1}` in `X × [0, 1]` gives the construction.
Restriction `K(X × [0, 1], B) → K(Y × [0, 1], Z × [0, 1] ∪ Y × {0, 1})` is an isomorphism, and `δ`
is its inverse followed by pullback along `x ↦ (x, 1)`. Restriction is injective because
`K(X × [0, 1], X × {0} ∪ Y × [0, 1])` vanishes. It is surjective because every class is represented
by an automorphism of a trivial bundle that is the identity at the parameter `0`, and such an
automorphism extends to `X × [0, 1]` as an endomorphism that is the identity over `X × {0}`.

## Sign convention

The cone parameter runs from `0` to `1`, and the end `1` counts positively. On triples,
`δ [E, F, σ] = [E, F, σ₁] − [E, F, σ₀]`, where `σₜ` is the restriction of `σ` to `Y × {t}`
(`TauCeti.RelativeTopologicalKZero.connecting_of`). Reversing the parameter negates `δ`
(`TauCeti.RelativeTopologicalKZero.connecting_pullback_symm`).

## Main definitions

* `TauCeti.RelativeTopologicalKZero.coneBoundary`: the subspace `Z × [0, 1] ∪ X × {0} ∪ Y × {1}` of
  `X × [0, 1]`. The subspaces that define the groups in degree `-1` are the boundaries
  `TauCeti.relativeCylinderBoundary` of relative cylinders.
* `TauCeti.RelativeTopologicalKZero.connecting`: the connecting map.

## Main results

* `TauCeti.RelativeTopologicalKZero.connecting_of`: the connecting map on triples.
* `TauCeti.RelativeTopologicalKZero.exact_connecting_mapOfSubset`,
  `TauCeti.RelativeTopologicalKZero.exact_pullback_cylinderInclusion_connecting`: exactness at
  `K(X, Y)` and at the source of `δ`.
* `TauCeti.RelativeTopologicalKZero.connecting_naturality`: naturality of the connecting map.
* `TauCeti.RelativeTopologicalKZero.connecting_pullback_symm`: reversing the parameter.

## References

* A. Hatcher, *Vector Bundles and K-Theory*, version 2.2 (2017), Proposition 2.9 and Lemma 2.10.
* M. Karoubi, *K-Theory: An Introduction*, Grundlehren **226**, Springer (1978), Chapter II, §4.
* M. F. Atiyah, *K-Theory*, Benjamin (1967), §2.4.
-/

public section

open CategoryTheory CategoryTheory.Limits Topology

namespace TauCeti.RelativeTopologicalKZero

open FiniteRankAtlas

universe u u' v

section Sets

variable {X : Type u} {Y Z : Set X}

/-- The subset `Z × [0, 1] ∪ X × {0} ∪ Y × {1}` of `X × [0, 1]`. -/
def coneBoundary (Y Z : Set X) : Set (X × unitInterval) :=
  {p | p.2 = 0 ∨ p.1 ∈ Y ∧ p.2 = 1 ∨ p.1 ∈ Z}

@[simp]
theorem mem_coneBoundary {p : X × unitInterval} :
    p ∈ coneBoundary Y Z ↔ p.2 = 0 ∨ p.1 ∈ Y ∧ p.2 = 1 ∨ p.1 ∈ Z := Iff.rfl

theorem coneBoundary_subset_relativeCylinderBoundary :
    coneBoundary Y Z ⊆ relativeCylinderBoundary Z :=
  fun _ h ↦ mem_relativeCylinderBoundary.2 (h.imp_right (Or.imp_left And.right))

variable [TopologicalSpace X]

theorem isClosed_coneBoundary (hY : IsClosed Y) (hZ : IsClosed Z) : IsClosed (coneBoundary Y Z) :=
  (isClosed_singleton.preimage continuous_snd).union (((hY.preimage continuous_fst).inter
    (isClosed_singleton.preimage continuous_snd)).union (hZ.preimage continuous_fst))

/-- The inclusion `Y × [0, 1] → X × [0, 1]` of the cylinder on a subspace `Y` of `X`. -/
def cylinderInclusion (Y : Set X) : C(Y × unitInterval, X × unitInterval) :=
  (ContinuousMap.subtypeVal Y).prodMap (.id _)

@[simp]
theorem cylinderInclusion_apply (p : Y × unitInterval) :
    cylinderInclusion Y p = (p.1.val, p.2) := (rfl)

theorem mapsTo_cylinderInclusion :
    Set.MapsTo (cylinderInclusion Y) (relativeCylinderBoundary (Subtype.val ⁻¹' Z))
      (coneBoundary Y Z) :=
  fun p hp ↦ (mem_relativeCylinderBoundary.1 hp).imp_right
    (Or.imp_left fun h ↦ ⟨p.1.property, h⟩)

variable (X) in
/-- The inclusion `x ↦ (x, t)` of `X` in `X × [0, 1]` at the parameter `t`. -/
def cylinderEnd (t : unitInterval) : C(X, X × unitInterval) :=
  (ContinuousMap.id X).prodMk (.const X t)

@[simp]
theorem cylinderEnd_apply (t : unitInterval) (x : X) : cylinderEnd X t x = (x, t) := (rfl)

theorem mapsTo_cylinderEnd_one : Set.MapsTo (cylinderEnd X 1) Y (coneBoundary Y Z) :=
  fun _ h ↦ .inr (.inl ⟨h, rfl⟩)

end Sets

section Extension

variable {𝕜 : Type v} [RCLike 𝕜] {X : Type u} [TopologicalSpace X]

/-- If `P ⊆ X × [0, 1]` contains `X × {0}`, then every class of `K(X × [0, 1], P)` is represented by
an automorphism, over `P`, of a trivial bundle that is the identity over `X × {0}`. -/
theorem exists_eq_of_trivial_of_prod_zero_mem [CompactSpace X] [R1Space X]
    {P : Set (X × unitInterval)} (h₀ : ∀ x, (x, 0) ∈ P)
    (z : RelativeTopologicalKZero 𝕜 (X × unitInterval) P) :
    ∃ (n : ℕ) (τ : (restrictFunctor 𝕜 _ P).obj (trivial 𝕜 _ (.const _ n)) ≅
      (restrictFunctor 𝕜 _ P).obj (trivial 𝕜 _ (.const _ n))),
      (∀ x, τ.hom.fiberMap ⟨(x, 0), h₀ x⟩ = LinearMap.id) ∧ z = of ⟨_, _, τ⟩ := by
  let S : Set (X × unitInterval) := {p | p.2 = 0}
  have hS : IsClosed S := isClosed_singleton.preimage continuous_snd
  have hSP : Set.MapsTo (ContinuousMap.id (X × unitInterval)) S P := by
    rintro ⟨x, t⟩ (rfl : t = 0)
    exact h₀ x
  have : Subsingleton (RelativeTopologicalKZero 𝕜 (X × unitInterval) S) :=
    subsingleton_of_mul_mem (fun _ ↦ rfl) fun _ s t (ht : t = 0) ↦ by
      rw [ht, mul_zero]; exact rfl
  obtain ⟨A, D, σ, γ, rfl, hγ⟩ := exists_eq_of_fiberMap_eq_of_pullback_eq_zero hS (.id _) hSP
    (Subsingleton.elim (pullback 𝕜 (.id _) hSP z) 0)
  let R := restrictFunctor 𝕜 _ P
  let γ' : A ≅ D := (pullbackIdIso A).symm ≪≫ γ ≪≫ pullbackIdIso D
  let β : R.obj D ≅ R.obj D := (R.mapIso γ').symm ≪≫ σ
  let k : C(X, P) := ⟨fun x ↦ ⟨(x, 0), h₀ x⟩, by fun_prop⟩
  let K := pullbackFunctor 𝕜 k
  have hβ : K.mapIso β = Iso.refl _ := by
    refine Iso.ext (FiniteRankAtlas.hom_ext fun x ↦ ?_)
    let ρ : A.Fiber (x, 0) →ₗ[𝕜] D.Fiber (x, 0) := γ.hom.fiberMap (x, 0)
    have h₁ : γ'.hom.fiberMap (x, 0) = ρ := by
      refine (fiberMap_comp (pullbackIdIso A).inv (γ.hom ≫ (pullbackIdIso D).hom) _).trans ?_
      rw [fiberMap_comp, fiberMap_pullbackIdIso_inv, fiberMap_pullbackIdIso_hom]
      exact (LinearMap.comp_id _).trans (LinearMap.id_comp _)
    have h₂ : σ.hom.fiberMap (k x) = ρ := (hγ ⟨(x, 0), rfl⟩).symm
    refine (fiberMap_pullbackMap k β.hom x).trans <| (fiberMap_comp _ σ.hom (k x)).trans <|
      (congrArg₂ (· ∘ₗ ·) (h₂.trans h₁.symm) (fiberMap_pullbackMap (.subtypeVal P) γ'.inv _)).trans
        (γ'.finiteRankAtlas_fiberMap_inv_hom_id (x, 0))
  obtain ⟨n, C, ⟨e⟩⟩ := D.exists_biprod_iso_trivial
  let B := Functor.mapBiprodIso β (Iso.refl (R.obj C))
  have hB : K.mapIso B = Iso.refl _ := by
    rw [Functor.mapIso_mapBiprodIso, hβ, Functor.mapIso_refl]
    exact Functor.mapBiprodIso_refl
  let τ := (R.mapIso e).symm ≪≫ B ≪≫ R.mapIso e
  have hτ : K.mapIso τ = Iso.refl _ := by
    simp only [τ, Functor.mapIso_trans, hB, Functor.mapIso_symm]
    simp
  refine ⟨n, τ, fun x ↦ ?_, ?_⟩
  · exact (fiberMap_pullbackMap k τ.hom x).symm.trans <|
      (congrArg (fun i ↦ Hom.fiberMap i.hom x) hτ).trans (fiberMap_id _ x)
  · have hB' : of ⟨_, _, B ≪≫ R.mapIso e⟩ = of ⟨D, D, β⟩ :=
      (mk_of _).symm.trans <|
        (congrArg mk (RelativeK0.of_biprod_refl_trans_mapIso β C e)).trans (mk_of _)
    rw [of_trans, of_symm, of_mapIso, neg_zero, zero_add, hB', of_trans, of_symm, of_mapIso,
      neg_zero, zero_add]

end Extension

section Connecting

variable {𝕜 : Type v} [RCLike 𝕜] {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {Y Z : Set X}

/-- Let `A` be a bundle on `X`, and let `τ` be an automorphism, over `Z × [0, 1] ∪ Y × {0, 1}`, of
the pullback of `A` to `Y × [0, 1]`, with `τ` the identity at the parameter `0`. The class of `τ` is
the restriction of a class on `X × [0, 1]` relative to the cone boundary, whose pullback along
`x ↦ (x, 1)` is the class of `τ` at the parameter `1`. -/
private theorem exists_pullback_eq_of (hY : IsClosed Y) (hZ : IsClosed Z) (hZY : Z ⊆ Y)
    {A : FiniteRankAtlas 𝕜 X}
    (τ : (restrictFunctor 𝕜 (Y × unitInterval) (relativeCylinderBoundary (Subtype.val ⁻¹' Z))).obj
        ((A.pullback (.subtypeVal Y)).pullback .fst) ≅
      (restrictFunctor 𝕜 (Y × unitInterval) (relativeCylinderBoundary (Subtype.val ⁻¹' Z))).obj
        ((A.pullback (.subtypeVal Y)).pullback .fst))
    (hτ : ∀ y, τ.hom.fiberMap ⟨(y, 0), prod_zero_mem_relativeCylinderBoundary y⟩ = LinearMap.id) :
    ∃ v : RelativeTopologicalKZero 𝕜 (X × unitInterval) (coneBoundary Y Z),
      pullback 𝕜 (cylinderInclusion Y) mapsTo_cylinderInclusion v = of ⟨_, _, τ⟩ ∧
        pullback 𝕜 (cylinderEnd X 1) mapsTo_cylinderEnd_one v =
          of ⟨A, A, (pullbackFunctor 𝕜 (relativeCylinderEnd _ 1 (.inr rfl))).mapIso τ⟩ := by
  let J : Set (Y × unitInterval) := relativeCylinderBoundary (Subtype.val ⁻¹' Z)
  have hJ : IsClosed J := isClosed_relativeCylinderBoundary (hZ.preimage continuous_subtypeVal)
  let i : C(J, X × unitInterval) := (cylinderInclusion Y).comp (.subtypeVal J)
  have hi : IsClosedEmbedding i :=
    (hY.isClosedEmbedding_subtypeVal.prodMap .id).comp hJ.isClosedEmbedding_subtypeVal
  obtain ⟨h, h₀, h₁⟩ := exists_hom_of_fiberMap_eq_id hi (A := A) τ.hom
    fun w ↦ ⟨⟨(w.val.1, 0), prod_zero_mem_relativeCylinderBoundary _⟩, rfl, hτ _⟩
  have hJb (w : J) : Function.Bijective (h.fiberMap (i w)) :=
    h₁ w ▸ (isIso_iff_bijective τ.hom).1 inferInstance w
  have hb : ∀ p ∈ coneBoundary Y Z, Function.Bijective (h.fiberMap p) := by
    rintro ⟨x, t⟩ (rfl | ⟨hx, rfl⟩ | hx)
    · exact h₀ x ▸ Function.bijective_id
    · exact hJb ⟨(⟨x, hx⟩, 1), prod_one_mem_relativeCylinderBoundary _⟩
    · exact hJb ⟨(⟨x, hZY hx⟩, t), mem_relativeCylinderBoundary.2 (.inr (.inr hx))⟩
  refine ⟨ofHom h hb, ?_, ?_⟩
  · rw [pullback_ofHom, ofHom_def]
    refine congrArg (fun τ ↦ of ⟨_, _, τ⟩) (Iso.ext (FiniteRankAtlas.hom_ext fun w ↦ ?_))
    exact (fiberMap_pullbackIsoOfBijective_hom _ _ _ w).trans <|
      (fiberMap_pullbackMap (cylinderInclusion Y) h w).trans (h₁ w)
  · rw [pullback_ofHom, ofHom_def]
    -- The pullback of `A` along `fst ∘ cylinderEnd X 1` is literally that along the identity.
    refine Eq.trans ?_ <| (pullback_of (.id X) (Set.mapsTo_id Y) _).symm.trans <|
      DFunLike.congr_fun (pullback_id 𝕜 X Y) _
    refine congrArg (fun τ ↦ of ⟨A.pullback (.id X), A.pullback (.id X), τ⟩)
      (Iso.ext (FiniteRankAtlas.hom_ext fun y ↦ ?_))
    exact (fiberMap_pullbackIsoOfBijective_hom _ _ _ y).trans <|
      (fiberMap_pullbackMap (cylinderEnd X 1) h y).trans <|
        (h₁ ⟨(y, 1), prod_one_mem_relativeCylinderBoundary y⟩).trans <|
          (fiberMap_pullbackMap (relativeCylinderEnd _ 1 (.inr rfl)) τ.hom y).symm.trans
            (fiberMap_pullbackMap ⟨(Set.mapsTo_id Y).restrict _ Y Y, continuous_id.restrict _⟩
              _ y).symm

/-- Restriction `K(X × [0, 1], B) → K(Y × [0, 1], Z × [0, 1] ∪ Y × {0, 1})` is injective, for the
cone boundary `B = Z × [0, 1] ∪ X × {0} ∪ Y × {1}`. -/
theorem pullback_cylinderInclusion_injective (hY : IsClosed Y) (hZ : IsClosed Z) (hZY : Z ⊆ Y) :
    Function.Injective (pullback 𝕜 (cylinderInclusion Y) (mapsTo_cylinderInclusion (Z := Z))) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hY.isCompact
  let P : Set (X × unitInterval) := {p | p.2 = 0 ∨ p.1 ∈ Y}
  have hP : IsClosed P :=
    (isClosed_singleton.preimage continuous_snd).union (hY.preimage continuous_fst)
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP.isCompact
  have hBP : coneBoundary Y Z ⊆ P := by
    rintro p (h | h | h)
    exacts [.inl h, .inr h.1, .inr (hZY h)]
  let j : C(Y × unitInterval, P) :=
    ⟨fun p ↦ ⟨(p.1.val, p.2), .inr p.1.property⟩, by fun_prop⟩
  have hj : Set.MapsTo j (relativeCylinderBoundary (Subtype.val ⁻¹' Z))
      (ContinuousMap.subtypeVal P ⁻¹' coneBoundary Y Z) := fun p hp ↦ mapsTo_cylinderInclusion hp
  have hj' : Function.Bijective (pullback 𝕜 j hj) := by
    refine pullback_bijective_of_bijOn j hj
      ((isClosed_coneBoundary hY hZ).preimage continuous_subtypeVal) ⟨fun p hp h ↦ hp ?_, ?_, ?_⟩
    · exact mem_relativeCylinderBoundary.2 (h.imp_right (Or.imp_left And.right))
    · exact fun p _ q _ h ↦
        (hY.isClosedEmbedding_subtypeVal.injective.prodMap Function.injective_id)
          (congrArg Subtype.val h)
    · rintro ⟨p, hp⟩ h
      have hpY : p.1 ∈ Y := hp.resolve_left fun h' ↦ h (.inl h')
      exact ⟨(⟨p.1, hpY⟩, p.2), fun h' ↦ h (hj h'), rfl⟩
  obtain ⟨w, rfl⟩ := (exact_mapOfSubset_pullback_subtypeVal (𝕜 := 𝕜)
    (isClosed_coneBoundary hY hZ) hBP z).1 <| hj'.1 <|
      (pullback_pullback (.subtypeVal P) (Set.mapsTo_preimage _ _) j hj z).trans <|
        hz.trans (map_zero _).symm
  have : Subsingleton (RelativeTopologicalKZero 𝕜 (X × unitInterval) P) :=
    subsingleton_of_mul_mem (fun _ ↦ .inl rfl) fun _ s t h ↦ h.imp_left fun (h : t = 0) ↦ by
      rw [h, mul_zero]
  rw [Subsingleton.elim w 0, map_zero]

/-- Restriction `K(X × [0, 1], B) → K(Y × [0, 1], Z × [0, 1] ∪ Y × {0, 1})` is an isomorphism, for
the cone boundary `B = Z × [0, 1] ∪ X × {0} ∪ Y × {1}`. -/
theorem pullback_cylinderInclusion_bijective (hY : IsClosed Y) (hZ : IsClosed Z) (hZY : Z ⊆ Y) :
    Function.Bijective (pullback 𝕜 (cylinderInclusion Y) (mapsTo_cylinderInclusion (Z := Z))) := by
  refine ⟨pullback_cylinderInclusion_injective hY hZ hZY, fun w ↦ ?_⟩
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hY.isCompact
  obtain ⟨n, τ, hτ, rfl⟩ := exists_eq_of_trivial_of_prod_zero_mem
    (P := relativeCylinderBoundary (Subtype.val ⁻¹' Z)) prod_zero_mem_relativeCylinderBoundary w
  obtain ⟨v, hv, -⟩ := exists_pullback_eq_of hY hZ hZY (A := trivial 𝕜 X (.const X n)) τ hτ
  exact ⟨v, hv⟩

/-- The connecting map `δ : K(Y × [0, 1], Z × [0, 1] ∪ Y × {0, 1}) → K(X, Y)`, for closed subspaces
`Z ⊆ Y` of a compact Hausdorff space `X`. A class in the source is the restriction of a unique class
on `X × [0, 1]` relative to the cone boundary `Z × [0, 1] ∪ X × {0} ∪ Y × {1}`, and `δ` sends it to
the pullback of the latter along `x ↦ (x, 1)`. The formula on triples is
`TauCeti.RelativeTopologicalKZero.connecting_of`. -/
noncomputable def connecting (hY : IsClosed Y) (hZ : IsClosed Z) (hZY : Z ⊆ Y) :
    RelativeTopologicalKZero 𝕜 (Y × unitInterval) (relativeCylinderBoundary (Subtype.val ⁻¹' Z)) →+
      RelativeTopologicalKZero 𝕜 X Y :=
  (pullback 𝕜 (cylinderEnd X 1) mapsTo_cylinderEnd_one).comp
    (AddEquiv.ofBijective _ (pullback_cylinderInclusion_bijective hY hZ hZY)).symm.toAddMonoidHom

/-- The characterization of the connecting map by classes relative to the cone boundary. -/
@[simp]
theorem connecting_pullback (hY : IsClosed Y) (hZ : IsClosed Z) (hZY : Z ⊆ Y)
    (v : RelativeTopologicalKZero 𝕜 (X × unitInterval) (coneBoundary Y Z)) :
    connecting hY hZ hZY (pullback 𝕜 (cylinderInclusion Y) mapsTo_cylinderInclusion v) =
      pullback 𝕜 (cylinderEnd X 1) mapsTo_cylinderEnd_one v :=
  congrArg (pullback 𝕜 (cylinderEnd X 1) mapsTo_cylinderEnd_one)
    ((AddEquiv.ofBijective _ (pullback_cylinderInclusion_bijective hY hZ hZY)).symm_apply_apply v)

/-- The connecting map on triples: `δ [E, F, σ] = [E, F, σ₁] − [E, F, σ₀]`, where `σₜ` is the
restriction to `Y × {t}` of the isomorphism `σ` over `Z × [0, 1] ∪ Y × {0, 1}`. -/
theorem connecting_of (hY : IsClosed Y) (hZ : IsClosed Z) (hZY : Z ⊆ Y) {A D : FiniteRankAtlas 𝕜 X}
    (σ : (restrictFunctor 𝕜 (Y × unitInterval) (relativeCylinderBoundary (Subtype.val ⁻¹' Z))).obj
        ((A.pullback (.subtypeVal Y)).pullback .fst) ≅
      (restrictFunctor 𝕜 (Y × unitInterval) (relativeCylinderBoundary (Subtype.val ⁻¹' Z))).obj
        ((D.pullback (.subtypeVal Y)).pullback .fst)) :
    connecting hY hZ hZY (of ⟨_, _, σ⟩) =
      of ⟨A, D, (pullbackFunctor 𝕜 (relativeCylinderEnd _ 1 (.inr rfl))).mapIso σ⟩ -
        of ⟨A, D, (pullbackFunctor 𝕜 (relativeCylinderEnd _ 0 (.inl rfl))).mapIso σ⟩ := by
  let J : Set (Y × unitInterval) := relativeCylinderBoundary (Subtype.val ⁻¹' Z)
  let e₀ : C(Y, J) := relativeCylinderEnd _ 0 (.inl rfl)
  let e₁ : C(Y, J) := relativeCylinderEnd _ 1 (.inr rfl)
  let σ₀ : (restrictFunctor 𝕜 X Y).obj A ≅ (restrictFunctor 𝕜 X Y).obj D :=
    (pullbackFunctor 𝕜 e₀).mapIso σ
  let σ₁ : (restrictFunctor 𝕜 X Y).obj A ≅ (restrictFunctor 𝕜 X Y).obj D :=
    (pullbackFunctor 𝕜 e₁).mapIso σ
  let R := restrictFunctor 𝕜 (Y × unitInterval) J
  let κ : (A.pullback (.subtypeVal Y)).pullback (.fst : C(Y × unitInterval, Y)) ≅
    (D.pullback (.subtypeVal Y)).pullback .fst := (pullbackFunctor 𝕜 .fst).mapIso σ₀
  let τ : R.obj ((A.pullback (.subtypeVal Y)).pullback .fst) ≅
    R.obj ((A.pullback (.subtypeVal Y)).pullback .fst) := σ ≪≫ (R.mapIso κ).symm
  -- Over `(y, t)` the isomorphism `τ` is `σ₀⁻¹ ∘ σ`.
  let r (y : Y) (t : unitInterval) (ht : (y, t) ∈ J) :
    A.Fiber y →ₗ[𝕜] D.Fiber y := σ.hom.fiberMap ⟨(y, t), ht⟩
  have hτ (y : Y) (t : unitInterval) (ht : (y, t) ∈ J) :
      τ.hom.fiberMap ⟨(y, t), ht⟩ = σ₀.inv.fiberMap y ∘ₗ r y t ht :=
    (fiberMap_comp _ _ _).trans <| congrArg (· ∘ₗ r y t ht) <|
      (fiberMap_pullbackMap (.subtypeVal J) κ.inv _).trans (fiberMap_pullbackMap .fst σ₀.inv _)
  have hσ₀ (y : Y) : σ₀.hom.fiberMap y = r y 0 (prod_zero_mem_relativeCylinderBoundary y) :=
    fiberMap_pullbackMap e₀ σ.hom y
  have hσ₁ (y : Y) : σ₁.hom.fiberMap y = r y 1 (prod_one_mem_relativeCylinderBoundary y) :=
    fiberMap_pullbackMap e₁ σ.hom y
  obtain ⟨v, hv, hv₁⟩ := exists_pullback_eq_of hY hZ hZY τ fun y ↦
    (hτ y 0 _).trans <| (congrArg (σ₀.inv.fiberMap y ∘ₗ ·) (hσ₀ y).symm).trans
      (σ₀.finiteRankAtlas_fiberMap_hom_inv_id y)
  have hσ : of ⟨_, _, σ⟩ = of ⟨_, _, τ⟩ :=
    (eq_add_neg_iff_add_eq.1 <| (of_trans σ (R.mapIso κ).symm).trans <|
      congrArg (_ + ·) (of_symm (R.mapIso κ))).symm.trans <|
        (congrArg (_ + ·) (of_mapIso κ)).trans (add_zero _)
  have h : (pullbackFunctor 𝕜 e₁).mapIso τ = σ₁ ≪≫ σ₀.symm :=
    Iso.ext <| FiniteRankAtlas.hom_ext fun y ↦ (fiberMap_pullbackMap e₁ τ.hom y).trans <|
      (hτ y 1 _).trans <| (congrArg (σ₀.inv.fiberMap y ∘ₗ ·) (hσ₁ y).symm).trans
        (fiberMap_comp σ₁.hom σ₀.inv y).symm
  refine (congrArg (connecting hY hZ hZY) (hσ.trans hv.symm)).trans <|
    (connecting_pullback hY hZ hZY v).trans <| hv₁.trans <|
      (congrArg (fun τ ↦ of ⟨A, A, τ⟩) h).trans <| (of_trans σ₁ σ₀.symm).trans <|
        (congrArg (_ + ·) (of_symm σ₀)).trans (sub_eq_add_neg _ _).symm

/-- Exactness at `K(X, Y)`: a class of `K(X, Y)` maps to `0` in `K(X, Z)` if and only if it is in
the image of the connecting map. -/
theorem exact_connecting_mapOfSubset (hY : IsClosed Y) (hZ : IsClosed Z) (hZY : Z ⊆ Y) :
    Function.Exact (connecting (𝕜 := 𝕜) hY hZ hZY) (mapOfSubset 𝕜 hZY) := by
  let B : Set (X × unitInterval) := coneBoundary Y Z
  have hB : IsClosed B := isClosed_coneBoundary hY hZ
  refine fun a ↦ ⟨fun ha ↦ ?_, ?_⟩
  · -- Pull `a` back to the cylinder, relative to the part `C` of `B` away from `X × {0}`.
    let C : Set (X × unitInterval) := {p | p.1 ∈ Y ∧ p.2 = 1 ∨ p.1 ∈ Z}
    have hC : IsClosed C := ((hY.preimage continuous_fst).inter
      (isClosed_singleton.preimage continuous_snd)).union (hZ.preimage continuous_fst)
    have hCB : C ⊆ B := fun p hp ↦ .inr hp
    have hCY : Set.MapsTo (ContinuousMap.fst : C(X × unitInterval, X)) C Y :=
      fun p hp ↦ hp.elim And.left fun h ↦ hZY h
    have : CompactSpace B := isCompact_iff_compactSpace.1 hB.isCompact
    -- By excision, its restriction to `(B, C)` is determined on `X × {0}`, where it is the image of
    -- `a` in `K(X, Z)`.
    let k : C(X, B) := ⟨fun x ↦ ⟨(x, 0), .inl rfl⟩, by fun_prop⟩
    have hk : Set.MapsTo k Z (ContinuousMap.subtypeVal B ⁻¹' C) := fun _ h ↦ .inr h
    have hk' : Function.Bijective (pullback 𝕜 k hk) := by
      refine pullback_bijective_of_bijOn k hk (hC.preimage continuous_subtypeVal)
        ⟨fun x hx h ↦ hx (h.resolve_left fun h' ↦ zero_ne_one h'.2), fun x _ y _ h ↦
          congrArg (fun p : B ↦ p.val.1) h, ?_⟩
      rintro ⟨⟨x, t⟩, (rfl : t = 0) | hx⟩ h
      exacts [⟨x, fun h' ↦ h (.inr h'), rfl⟩, absurd hx h]
    obtain ⟨v, hv⟩ := (exact_mapOfSubset_pullback_subtypeVal (𝕜 := 𝕜) hC hCB
      (pullback 𝕜 .fst hCY a)).1 <| hk'.1 <|
        (pullback_pullback (.subtypeVal B) (Set.mapsTo_preimage _ _) k hk _).trans <|
          (pullback_pullback .fst hCY _ _ a).trans <|
            (DFunLike.congr_fun (mapOfSubset_def hZY) a).symm.trans <| ha.trans (map_zero _).symm
    have h₁ : Set.MapsTo (cylinderEnd X 1) Y C := fun _ h ↦ .inl ⟨h, rfl⟩
    refine ⟨pullback 𝕜 (cylinderInclusion Y) mapsTo_cylinderInclusion v, ?_⟩
    refine (connecting_pullback hY hZ hZY v).trans <|
      (pullback_mapOfSubset hCB (cylinderEnd X 1) h₁ v).symm.trans ?_
    rw [hv]
    exact (pullback_pullback .fst hCY (cylinderEnd X 1) h₁ a).trans
      (DFunLike.congr_fun (pullback_id 𝕜 X Y) a)
  · rintro ⟨w, rfl⟩
    obtain ⟨v, rfl⟩ := (pullback_cylinderInclusion_bijective hY hZ hZY).2 w
    have h₀ : Set.MapsTo (cylinderEnd X 0) Set.univ B := fun _ _ ↦ .inl rfl
    have h : (cylinderEnd X 1).HomotopicWith (cylinderEnd X 0) fun f ↦ Set.MapsTo f Z B :=
      ⟨⟨⟨⟨fun p ↦ (p.2, unitInterval.symm p.1), by fun_prop⟩, fun x ↦ by simp, fun x ↦ by simp⟩,
        fun _ _ hx ↦ .inr (.inr hx)⟩⟩
    rw [connecting_pullback, mapOfSubset_pullback,
      pullback_eq_of_homotopicWith h _ (h₀.mono_left (Set.subset_univ Z)),
      pullback_eq_zero_of_mapsTo_univ _ _ h₀, zero_apply]

/-- Exactness at the source of the connecting map: the kernel of `δ` is the image of the restriction
map from `K(X × [0, 1], Z × [0, 1] ∪ X × {0, 1})`. -/
theorem exact_pullback_cylinderInclusion_connecting (hY : IsClosed Y) (hZ : IsClosed Z)
    (hZY : Z ⊆ Y) :
    Function.Exact (pullback 𝕜 (cylinderInclusion Y)
        (mapsTo_cylinderInclusion.mono_right coneBoundary_subset_relativeCylinderBoundary))
      (connecting (𝕜 := 𝕜) hY hZ hZY) := by
  let B : Set (X × unitInterval) := coneBoundary Y Z
  let P : Set (X × unitInterval) := relativeCylinderBoundary Z
  have hB : IsClosed B := isClosed_coneBoundary hY hZ
  have hP : IsClosed P := isClosed_relativeCylinderBoundary hZ
  have hBP : B ⊆ P := coneBoundary_subset_relativeCylinderBoundary
  refine fun w ↦ ⟨fun hw ↦ ?_, ?_⟩
  · obtain ⟨v, rfl⟩ := (pullback_cylinderInclusion_bijective hY hZ hZY).2 w
    rw [connecting_pullback] at hw
    have : CompactSpace P := isCompact_iff_compactSpace.1 hP.isCompact
    let k : C(X, P) := relativeCylinderEnd Z 1 (.inr rfl)
    have hk : Set.MapsTo k Y (ContinuousMap.subtypeVal P ⁻¹' B) := mapsTo_cylinderEnd_one
    have hk' : Function.Bijective (pullback 𝕜 k hk) := by
      refine pullback_bijective_of_bijOn k hk (hB.preimage continuous_subtypeVal)
        ⟨fun x hx h ↦ hx ?_, fun x _ y _ h ↦ congrArg (fun p : P ↦ p.val.1) h, ?_⟩
      · rcases h with h | h | h
        exacts [absurd h one_ne_zero, h.1, hZY h]
      · rintro ⟨⟨x, t⟩, hp⟩ h
        obtain hx | (rfl : t = 1) | hx := mem_relativeCylinderBoundary.1 hp
        exacts [absurd (.inl hx) h, ⟨x, fun h' ↦ h (.inr (.inl ⟨h', rfl⟩)), rfl⟩,
          absurd (.inr (.inr hx)) h]
    obtain ⟨u, rfl⟩ := (exact_mapOfSubset_pullback_subtypeVal (𝕜 := 𝕜) hB hBP v).1 <| hk'.1 <|
      (pullback_pullback (.subtypeVal P) (Set.mapsTo_preimage _ _) k hk v).trans <|
        hw.trans (map_zero _).symm
    exact ⟨u, (pullback_mapOfSubset _ _ _ u).symm⟩
  · rintro ⟨u, rfl⟩
    have h₁ : Set.MapsTo (cylinderEnd X 1) Set.univ P :=
      fun x _ ↦ prod_one_mem_relativeCylinderBoundary x
    rw [← pullback_mapOfSubset hBP _ mapsTo_cylinderInclusion, connecting_pullback,
      pullback_mapOfSubset, pullback_eq_zero_of_mapsTo_univ _ _ h₁, zero_apply]

/-- The connecting map is natural for maps of triples `(X, Y, Z) → (X', Y', Z')`. -/
theorem connecting_naturality {X' : Type u'} [TopologicalSpace X'] [CompactSpace X'] [T2Space X']
    {Y' Z' : Set X'} (hY : IsClosed Y) (hZ : IsClosed Z) (hZY : Z ⊆ Y) (hY' : IsClosed Y')
    (hZ' : IsClosed Z') (hZY' : Z' ⊆ Y') (f : C(X, X')) (hfY : Set.MapsTo f Y Y')
    (hfZ : Set.MapsTo f Z Z')
    (w : RelativeTopologicalKZero 𝕜 (Y' × unitInterval)
      (relativeCylinderBoundary (Subtype.val ⁻¹' Z'))) :
    connecting hY hZ hZY (pullback 𝕜 _ (mapsTo_prodMap_relativeCylinderBoundary
        (f := ⟨hfY.restrict f Y Y', f.continuous.restrict hfY⟩) fun _ h ↦ hfZ h) w) =
      pullback 𝕜 f hfY (connecting hY' hZ' hZY' w) := by
  obtain ⟨v, rfl⟩ := (pullback_cylinderInclusion_bijective hY' hZ' hZY').2 w
  let F : C(X × unitInterval, X' × unitInterval) := f.prodMap (.id _)
  have hF : Set.MapsTo F (coneBoundary Y Z) (coneBoundary Y' Z') :=
    fun p ↦ Or.imp_right (Or.imp (And.imp_left fun h ↦ hfY h) fun h ↦ hfZ h)
  rw [connecting_pullback, pullback_pullback]
  -- Both composites `Y × [0, 1] → X' × [0, 1]` are `(y, t) ↦ (f y, t)`.
  refine (congrArg (connecting hY hZ hZY)
    (pullback_pullback F hF (cylinderInclusion Y) mapsTo_cylinderInclusion v)).symm.trans ?_
  rw [connecting_pullback]
  exact (pullback_pullback F hF _ mapsTo_cylinderEnd_one v).trans
    (pullback_pullback (cylinderEnd X' 1) mapsTo_cylinderEnd_one f hfY v).symm

/-- Reversing the cone parameter negates the connecting map. -/
theorem connecting_pullback_symm (hY : IsClosed Y) (hZ : IsClosed Z) (hZY : Z ⊆ Y)
    (w : RelativeTopologicalKZero 𝕜 (Y × unitInterval)
      (relativeCylinderBoundary (Subtype.val ⁻¹' Z))) :
    connecting hY hZ hZY (pullback 𝕜 _ mapsTo_prodMap_symm_relativeCylinderBoundary w) =
      -connecting hY hZ hZY w := by
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hY.isCompact
  obtain ⟨n, τ, -, rfl⟩ := exists_eq_of_trivial_of_prod_zero_mem
    (P := relativeCylinderBoundary (Subtype.val ⁻¹' Z)) prod_zero_mem_relativeCylinderBoundary w
  let A := trivial 𝕜 X (.const X n)
  let J : Set (Y × unitInterval) := relativeCylinderBoundary (Subtype.val ⁻¹' Z)
  have h : Set.MapsTo (ContinuousMap.prodMap (.id Y)
      ⟨unitInterval.symm, unitInterval.continuous_symm⟩) J J :=
    mapsTo_prodMap_symm_relativeCylinderBoundary
  let q : C(J, J) := ⟨h.restrict _ J J, (ContinuousMap.continuous _).restrict h⟩
  -- The reversed isomorphism at an end `s` is `τ` at the other end `t`.
  have key (s t : unitInterval) (hs : s = 0 ∨ s = 1) (ht : t = 0 ∨ t = 1)
      (hst : unitInterval.symm s = t) :
      (pullbackFunctor 𝕜 (relativeCylinderEnd (Subtype.val ⁻¹' Z) s hs)).mapIso
          ((pullbackFunctor 𝕜 q).mapIso τ) =
        (pullbackFunctor 𝕜 (relativeCylinderEnd (Subtype.val ⁻¹' Z) t ht)).mapIso τ := by
    subst hst
    exact Iso.ext <| FiniteRankAtlas.hom_ext fun y ↦
      (fiberMap_pullbackMap _ (pullbackMap q τ.hom) y).trans <|
        (fiberMap_pullbackMap q τ.hom _).trans
          (fiberMap_pullbackMap (relativeCylinderEnd _ _ ht) τ.hom y).symm
  refine (congrArg (connecting hY hZ hZY) (pullback_of _ h τ)).trans <|
    (connecting_of hY hZ hZY (A := A) (D := A) _).trans <| Eq.trans ?_
      (congrArg Neg.neg (connecting_of hY hZ hZY (A := A) (D := A) τ)).symm
  rw [neg_sub]
  exact congrArg₂ (fun σ σ' ↦ of ⟨A, A, σ⟩ - of ⟨A, A, σ'⟩)
    (key 1 0 (.inr rfl) (.inl rfl) unitInterval.symm_one)
    (key 0 1 (.inl rfl) (.inr rfl) unitInterval.symm_zero)

end Connecting

end TauCeti.RelativeTopologicalKZero
