/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.CodRestrict
public import TauCeti.Topology.ContinuousMap.RestrictPreimage
public import TauCeti.Topology.Homotopy.MappingPath.Fiber

/-!
# Functoriality of mapping-path fibres

A commutative square, together with a map of the chosen endpoints, induces a continuous map
of mapping-path fibres. It sends the source point along the top of the square and postcomposes
the path along the bottom. These maps preserve identities and composition and agree with the
maps of mapping-path replacements under the literal endpoint-fibre comparison. The map
`hofib(f ∘ q, k) → hofib(f, k)` induced by a map of sources `q` is the projection of the pullback
identification `TauCeti.MappingPathFiber.compPullbackHomeomorph`
(`TauCeti.MappingPathFiber.map_eq_comp_compPullbackHomeomorph`), and its fibre over `x` is the
fibre of `q` over the source point of `x` (`TauCeti.MappingPathFiber.mapFiberHomeomorph`).
For a subspace `U` containing `k`, the map induced by the inclusions of `f⁻¹(U)` and `U` identifies
the mapping-path fibre of the restriction `f⁻¹(U) → U` with the points of the mapping-path fibre of
`f` whose paths stay in `U` (`TauCeti.MappingPathFiber.restrictPreimageHomeomorph`).

A homotopy of commutative squares fixing the chosen target endpoint induces a homotopy of
these fibre maps, continuous jointly in the homotopy parameter and the entire fibre. Thus the
construction retains homotopies of maps, not just their action on separate paths. No
nonemptiness or separation assumption is needed.

For constant maps from a point, the comparison with native path spaces intertwines these maps
with postcomposition of paths.

## References

* G. W. Whitehead, *Elements of Homotopy Theory*, Chapter I.7.
-/

public section

open unitInterval

universe u v u' v' u'' v''

namespace TauCeti
namespace MappingPathFiber

variable {B : Type u} {K : Type v} [TopologicalSpace B] [TopologicalSpace K]
variable {B' : Type u'} {K' : Type v'} [TopologicalSpace B'] [TopologicalSpace K']
variable {B'' : Type u''} {K'' : Type v''} [TopologicalSpace B''] [TopologicalSpace K'']
variable {f : C(B, K)} {f' : C(B', K')} {f'' : C(B'', K'')}
variable {k : K} {k' : K'} {k'' : K''}

/-- A commutative square carrying `k` to `k'` acts on mapping-path fibres by applying the
source map and postcomposing the path. -/
def map (a : C(B, B')) (b : C(K, K')) (h : b.comp f = f'.comp a) (hk : b k = k') :
    C(MappingPathFiber f k, MappingPathFiber f' k') :=
  ⟨fun p ↦ ⟨(a p.val.1, b.comp p.val.2),
    (congrArg b p.property.1).trans (ContinuousMap.congr_fun h p.val.1),
    (congrArg b p.property.2).trans hk⟩,
    ((a.continuous.comp continuous_subtypeVal.fst).prodMk
      ((ContinuousMap.continuous_postcomp b).comp continuous_subtypeVal.snd)).subtype_mk _⟩

@[simp]
theorem map_val (a : C(B, B')) (b : C(K, K')) (h : b.comp f = f'.comp a)
    (hk : b k = k') (p : MappingPathFiber f k) :
    (map a b h hk p).val = (a p.val.1, b.comp p.val.2) := (rfl)

/-- The source projection is natural in commutative squares. -/
@[simp]
theorem proj_comp_map (a : C(B, B')) (b : C(K, K')) (h : b.comp f = f'.comp a)
    (hk : b k = k') :
    (proj f' k').comp (map a b h hk) = a.comp (proj f k) := by
  apply ContinuousMap.ext
  intro p
  simp

/-- The literal endpoint-fibre comparison commutes with maps of replacements. -/
@[simp]
theorem endpointHomeomorph_map (a : C(B, B')) (b : C(K, K')) (h : b.comp f = f'.comp a)
    (hk : b k = k') (p : MappingPathFiber f k) :
    (endpointHomeomorph f' k' (map a b h hk p)).val =
      MappingPathSpace.map a b h (endpointHomeomorph f k p).val := by
  apply Subtype.ext
  simp

/-- Maps of mapping-path fibres commute with the constant-path inclusion of ordinary fibres. -/
@[simp]
theorem map_ofFiber (a : C(B, B')) (b : C(K, K')) (h : b.comp f = f'.comp a)
    (hk : b k = k') (x : f ⁻¹' {k}) :
    map a b h hk (ofFiber f k x) =
      ofFiber f' k' ⟨a x.val,
        (ContinuousMap.congr_fun h x.val).symm.trans ((congrArg b x.property).trans hk)⟩ := by
  apply Subtype.ext
  rw [map_val, ofFiber_val, ofFiber_val]
  refine Prod.ext rfl ?_
  ext _
  exact hk

/-- Let `φ` be the map of ordinary fibres induced by a commutative square. The inclusions of the
fibres by constant paths intertwine it with the map of mapping-path fibres. -/
theorem map_comp_ofFiber (a : C(B, B')) (b : C(K, K')) (h : b.comp f = f'.comp a)
    (hk : b k = k') {φ : C(f ⁻¹' {k}, f' ⁻¹' {k'})} (hφ : ∀ x, (φ x : B') = a x) :
    (map a b h hk).comp (ofFiber f k) = (ofFiber f' k').comp φ := by
  ext x : 1
  rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, map_ofFiber]
  exact congrArg _ (Subtype.ext (hφ x).symm)

/-- The pullback comparison respects the induced map of fixed-end path spaces. -/
@[simp]
theorem pullbackHomeomorph_map_val (a : C(B, B')) (b : C(K, K'))
    (h : b.comp f = f'.comp a) (hk : b k = k') (p : MappingPathFiber f k) :
    (pullbackHomeomorph f' k' (map a b h hk p)).val =
      (a p.val.1, map b b (by simp) hk (pullbackHomeomorph f k p).val.2) := by
  apply Prod.ext
  · simp
  · apply Subtype.ext
    simp only [pullbackHomeomorph_val_snd_val, map_val]
    exact Prod.ext (ContinuousMap.congr_fun h p.val.1).symm rfl

/-- The identity commutative square induces the identity map on the mapping-path fibre. -/
@[simp]
theorem map_id : map (f := f) (f' := f) (k := k) (k' := k) (.id B) (.id K) (by simp) rfl =
    ContinuousMap.id (MappingPathFiber f k) := by
  apply ContinuousMap.ext
  intro p
  apply Subtype.ext
  exact Prod.ext rfl (ContinuousMap.id_comp _)

/-- Mapping-path fibres preserve composition of endpoint-preserving commutative squares. -/
theorem map_comp (a : C(B, B')) (b : C(K, K')) (h : b.comp f = f'.comp a)
    (hk : b k = k') (a' : C(B', B'')) (b' : C(K', K''))
    (h' : b'.comp f' = f''.comp a') (hk' : b' k' = k'') :
    (map a' b' h' hk').comp (map a b h hk) =
      map (a'.comp a) (b'.comp b) (by
        ext x
        exact (congrArg b' (ContinuousMap.congr_fun h x)).trans
          (ContinuousMap.congr_fun h' (a x))) ((congrArg b' hk).trans hk') := by
  apply ContinuousMap.ext
  intro p
  apply Subtype.ext
  simp

/-! ### Maps induced by a map of sources over a fixed target -/

section Comp

variable {E : Type*} [TopologicalSpace E]

/-- The map `hofib(f ∘ q, k) → hofib(f, k)`, `(e, γ) ↦ (q e, γ)`, induced by `q` is the first
projection of the pullback identification `compPullbackHomeomorph f k q`. -/
theorem map_eq_comp_compPullbackHomeomorph (q : C(E, B)) :
    ⇑(map q (.id K) (ContinuousMap.id_comp (f.comp q)) (ContinuousMap.id_apply k) :
      C(MappingPathFiber (f.comp q) k, MappingPathFiber f k)) =
      (fun x ↦ x.val.1) ∘ compPullbackHomeomorph f k q := by
  funext x
  apply Subtype.ext
  rw [map_val, ContinuousMap.id_comp, Function.comp_apply, compPullbackHomeomorph_val_fst_val]

/-- The homeomorphism `compPullbackHomeomorph f k q` carries the fibre over `x` of the map induced
by `q` to the fibre over `x` of the first projection. -/
private theorem map_eq_iff_compPullbackHomeomorph_mem (q : C(E, B)) (x : MappingPathFiber f k)
    (y : MappingPathFiber (f.comp q) k) :
    map q (.id K) (ContinuousMap.id_comp (f.comp q)) (ContinuousMap.id_apply k) y = x ↔
      compPullbackHomeomorph f k q y ∈
        (Function.Pullback.fst : Function.Pullback (proj f k) q → _) ⁻¹' {x} := by
  rw [map_eq_comp_compPullbackHomeomorph, Function.comp_apply, Set.mem_preimage,
    Set.mem_singleton_iff, Function.Pullback.fst]

/-- The fibre over `x` of the map `hofib(f ∘ q, k) → hofib(f, k)` induced by `q` is the fibre of
`q` over the source point of `x`: a point `(e, γ)` of the fibre is determined by `e`, and `γ` is
the path of `x`. This is `compPullbackHomeomorph f k q` restricted to fibres over `x`, followed
by `Function.Pullback.fstPreimageHomeomorph`. -/
def mapFiberHomeomorph (q : C(E, B)) (x : MappingPathFiber f k) :
    {y : MappingPathFiber (f.comp q) k //
      map q (.id K) (ContinuousMap.id_comp (f.comp q)) (ContinuousMap.id_apply k) y = x} ≃ₜ
      {e : E // q e = proj f k x} :=
  ((compPullbackHomeomorph f k q).subtype (map_eq_iff_compPullbackHomeomorph_mem q x)).trans
    (Function.Pullback.fstPreimageHomeomorph x)

@[simp]
theorem coe_mapFiberHomeomorph (q : C(E, B)) (x : MappingPathFiber f k)
    (y : {y : MappingPathFiber (f.comp q) k //
      map q (.id K) (ContinuousMap.id_comp (f.comp q)) (ContinuousMap.id_apply k) y = x}) :
    (mapFiberHomeomorph q x y : E) = y.val.val.1 :=
  (Function.Pullback.fstPreimageHomeomorph_apply_coe x _).trans
    (compPullbackHomeomorph_val_snd f k q y.val)

@[simp]
theorem mapFiberHomeomorph_symm_val (q : C(E, B)) (x : MappingPathFiber f k)
    (e : {e : E // q e = proj f k x}) :
    ((mapFiberHomeomorph q x).symm e).val.val = (e.val, x.val.2) := by
  -- `rw [mapFiberHomeomorph, Homeomorph.symm_trans_apply]` fails: the codomain
  -- `{e // q e = proj f k x}` agrees with the codomain `q ⁻¹' {proj f k x}` of
  -- `fstPreimageHomeomorph x` only after unfolding `Set.preimage`. The `change` unfolds the inverse
  -- of the `trans` composite to the inverses of its two factors.
  change (((compPullbackHomeomorph f k q).subtype
    (map_eq_iff_compPullbackHomeomorph_mem q x)).symm
      ((Function.Pullback.fstPreimageHomeomorph x).symm e)).val.val = _
  rw [Homeomorph.subtype_symm_apply_coe, compPullbackHomeomorph_symm_val]
  exact Prod.ext (Function.Pullback.snd_fstPreimageHomeomorph_symm_apply x e)
    (congrArg (fun z : MappingPathFiber f k ↦ z.val.2)
      (Function.Pullback.fst_fstPreimageHomeomorph_symm_apply x e))

end Comp

/-! ### Restriction to a subspace of the target -/

section RestrictPreimage

/-- The homotopy fibre over `k` of the restriction `f⁻¹(U) → U` of `f` is the subspace of the
homotopy fibre of `f` over `k` made of the points whose paths stay in `U`. The forward map is
induced by the inclusions of `f⁻¹(U)` and `U`. -/
def restrictPreimageHomeomorph (f : C(B, K)) {U : Set K} (hk : k ∈ U) :
    MappingPathFiber (f.restrictPreimage U) ⟨k, hk⟩ ≃ₜ
      {q : MappingPathFiber f k | ∀ t, q.val.2 t ∈ U} where
  toFun q := ⟨map (.subtypeVal (f ⁻¹' U)) (.subtypeVal U)
    (f.comp_subtypeVal_eq_subtypeVal_comp_restrictPreimage U).symm rfl q,
    fun t ↦ (q.val.2 t).property⟩
  invFun q := ⟨(⟨q.val.val.1, Set.mem_preimage.2 (q.val.property.1 ▸ q.property 0)⟩,
    q.val.val.2.codRestrict U q.property), Subtype.ext (by simpa using q.val.property.1),
    Subtype.ext (by simpa using q.val.property.2)⟩
  left_inv q := Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t ↦
    Subtype.ext (ContinuousMap.coe_codRestrict_apply _ _ _ t)))
  right_inv q := Subtype.ext (Subtype.ext (Prod.ext rfl
    (ContinuousMap.subtypeVal_comp_codRestrict _ _ _)))
  continuous_toFun := (map _ _ _ _).continuous.subtype_mk _
  continuous_invFun := by
    refine (Continuous.prodMk ?_ ?_).subtype_mk _
    · exact (continuous_subtypeVal.fst.comp continuous_subtypeVal).subtype_mk _
    · refine ((ContinuousMap.isEmbedding_postcomp (.subtypeVal U)
        (by exact Topology.IsEmbedding.subtypeVal)).continuous_iff).2 ?_
      exact (continuous_subtypeVal.snd.comp continuous_subtypeVal).congr fun q ↦
        (ContinuousMap.subtypeVal_comp_codRestrict _ _ _).symm

@[simp]
theorem restrictPreimageHomeomorph_apply_val (f : C(B, K)) {U : Set K} (hk : k ∈ U)
    (q : MappingPathFiber (f.restrictPreimage U) ⟨k, hk⟩) :
    (restrictPreimageHomeomorph f hk q).val.val =
      (q.val.1.val, (ContinuousMap.subtypeVal U).comp q.val.2) :=
  (rfl)

@[simp]
theorem coe_restrictPreimageHomeomorph_symm_apply_val_fst (f : C(B, K)) {U : Set K} (hk : k ∈ U)
    (q : {q : MappingPathFiber f k | ∀ t, q.val.2 t ∈ U}) :
    (((restrictPreimageHomeomorph f hk).symm q).val.1 : B) = q.val.val.1 :=
  (rfl)

@[simp]
theorem coe_restrictPreimageHomeomorph_symm_apply_val_snd_apply (f : C(B, K)) {U : Set K}
    (hk : k ∈ U) (q : {q : MappingPathFiber f k | ∀ t, q.val.2 t ∈ U}) (t : I) :
    (((restrictPreimageHomeomorph f hk).symm q).val.2 t : K) = q.val.val.2 t :=
  ContinuousMap.coe_codRestrict_apply _ _ _ t

/-- The homeomorphism `restrictPreimageHomeomorph f hk` carries the constant-path inclusion of
the fibre of `f⁻¹(U) → U` over `k` to that of the fibre of `f` over `k`, read through
`ContinuousMap.preimageSingletonHomeomorphFiber`. -/
@[simp]
theorem restrictPreimageHomeomorph_ofFiber (f : C(B, K)) {U : Set K} (hk : k ∈ U)
    (x : f.restrictPreimage U ⁻¹' {⟨k, hk⟩}) :
    (restrictPreimageHomeomorph f hk (ofFiber (f.restrictPreimage U) ⟨k, hk⟩ x) :
      MappingPathFiber f k) = ofFiber f k ((f.preimageSingletonHomeomorphFiber hk).symm x) :=
  (map_ofFiber _ _ _ _ x).trans (congrArg _ (Subtype.ext (by simp)))

end RestrictPreimage

section Homotopy

variable {a₀ a₁ : C(B, B')} {b₀ b₁ : C(K, K')}
variable (A : a₀.Homotopy a₁) (H : b₀.Homotopy b₁)
variable (hs : ∀ t x, H (t, f x) = f' (A (t, x))) (hk : ∀ t, H (t, k) = k')

/-- A continuous homotopy of commutative squares fixing the endpoint induces a homotopy of
mapping-path fibre maps. The path at time `t` is postcomposed with the time-`t` target map. -/
def mapHomotopy :
    ContinuousMap.Homotopy
      (map (f := f) (f' := f') (k := k) (k' := k') a₀ b₀
        (ContinuousMap.ext fun x ↦ by simpa using hs 0 x)
        (by simpa using hk 0))
      (map (f := f) (f' := f') (k := k) (k' := k') a₁ b₁
        (ContinuousMap.ext fun x ↦ by simpa using hs 1 x)
        (by simpa using hk 1)) where
  toFun q := ⟨(A (q.1, q.2.val.1),
    ⟨fun t ↦ H (q.1, q.2.val.2 t), by fun_prop⟩),
    by simpa only [ContinuousMap.coe_mk, q.2.property.1] using hs q.1 q.2.val.1,
    by simpa only [ContinuousMap.coe_mk, q.2.property.2] using hk q.1⟩
  continuous_toFun := by
    refine ((A.continuous.comp (continuous_fst.prodMk continuous_snd.subtypeVal.fst)).prodMk
      ?_).subtype_mk _
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact H.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      (((continuous_snd.comp continuous_fst).subtypeVal.snd).eval continuous_snd))
  map_zero_left p := by
    apply Subtype.ext
    apply Prod.ext
    · exact A.apply_zero _
    · ext t
      exact H.apply_zero _
  map_one_left p := by
    apply Subtype.ext
    apply Prod.ext
    · exact A.apply_one _
    · ext t
      exact H.apply_one _

@[simp]
theorem mapHomotopy_val (s : I) (p : MappingPathFiber f k) :
    (mapHomotopy A H hs hk (s, p)).val =
      (A (s, p.val.1), ⟨fun t ↦ H (s, p.val.2 t), by fun_prop⟩) := (rfl)

/-- The induced homotopy lies over the supplied homotopy of source maps. -/
theorem proj_mapHomotopy (s : I) (p : MappingPathFiber f k) :
    proj f' k' (mapHomotopy A H hs hk (s, p)) = A (s, proj f k p) := by
  simp

end Homotopy

end MappingPathFiber

variable {K : Type v} {K' : Type v'} [TopologicalSpace K] [TopologicalSpace K']

/-- For constant maps from a point, the path-space comparison intertwines maps of fibres
with the native postcomposition of paths. -/
@[simp]
theorem mappingPathFiberConstHomeomorphPath_map (b : C(K, K')) (x k : K)
    (p : MappingPathFiber (ContinuousMap.const Unit x) k) :
    mappingPathFiberConstHomeomorphPath (b x) (b k)
      (MappingPathFiber.map (.id Unit) b (by ext; rfl) rfl p) =
      (mappingPathFiberConstHomeomorphPath x k p).map b.continuous := by
  ext t
  simp

end TauCeti
