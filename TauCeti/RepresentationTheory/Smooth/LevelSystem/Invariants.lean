/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Invariants.CompactOpen
public import TauCeti.RepresentationTheory.Smooth.LevelSystem.Trace
import TauCeti.RepresentationTheory.Coset
import TauCeti.RepresentationTheory.Invariants

/-!
# The level system of invariants of a representation

A representation `V` of a topological group `G` defines a level system `K ↦ V^K`, for `K` a compact
open subgroup, in which `g` acts as on `V`. For smooth representations this construction is right
adjoint to `F ↦ F_∞`. When `G` is locally profinite it loses no information: the canonical map
`colim_K V^K → V` is then an isomorphism for `V` smooth. The relative norms `V^K → V^L`,
`v ↦ ∑_{γ ∈ L / K} γ v`, are a trace on this level system.

For a fixed level `K`, the canonical maps `F(K) → (F_∞)^K` form a natural transformation of functors
of the level system `F`, compatible with the passage from a level `L` to a smaller level `K`. When
`F` has a trace and the pro-order of `K` is invertible, they are isomorphisms.

## Main definitions

* `TauCeti.LevelSystem.invariantsFunctor A G`: the functor sending `V` to the level system
  `K ↦ V^K`.
* `TauCeti.LevelSystem.invariantsTrace V`: the trace on `K ↦ V^K` given by the relative norms.
* `TauCeti.LevelSystem.colimitInvariantsAdjunction`: the functor `F ↦ F_∞` is left adjoint to
  `V ↦ (K ↦ V^K)`.
* `TauCeti.LevelSystem.toColimitInvariantsNatTrans A K`: the natural maps `F(K) → (F_∞)^K`.

## Main results

* `TauCeti.LevelSystem.isIso_colimitInvariantsAdjunction_counit`: for a locally profinite group, the
  canonical map `colim_K V^K → V` is an isomorphism for every smooth representation `V`.
* `TauCeti.LevelSystem.Trace.isIso_toColimitInvariantsNatTrans_app`: descent for a level system
  with a trace.
* `TauCeti.LevelSystem.toColimitInvariantsNatTrans_comp_invariantsInclusion`: the pullback maps
  of a level system correspond to the inclusions of invariants.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, §IX.3,
  pp. 324–326.
-/

public noncomputable section

open CategoryTheory Opposite Representation
open scoped Pointwise

universe w u v

namespace TauCeti

namespace LevelSystem

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]

/-- The level system `K ↦ V^K` of a representation `V` of `G`. The morphism `x K ↦ x g L` of coset
spaces acts by `v ↦ g v`. -/
def ofRep (V : Rep.{w} A G) : LevelSystem.{w} A G where
  obj K := ModuleCat.of A (invariants (V.ρ.comp K.unop.level.toSubgroup.subtype))
  map {L K} f := ModuleCat.ofHom <| (V.ρ (CosetSpaceCat.out f.unop)).restrict fun v hv ↦
      (mem_invariants _ _).2 fun k ↦ by
    have := congr(V.ρ (CosetSpaceCat.out f.unop)
      $((mem_invariants _ _).1 hv ⟨_, CosetSpaceCat.out_conj_mem f.unop k k.property⟩))
    simpa [← mul_apply_eq_comp, ← map_mul, mul_assoc] using this
  map_id K := by
    ext v
    simpa using V.ρ.apply_eq_apply_of_quotientGroup_mk_eq v.property
      (CosetSpaceCat.mk_out_id K.unop)
  map_comp f f' := by
    ext v
    simpa using V.ρ.apply_eq_apply_of_quotientGroup_mk_eq v.property
      (CosetSpaceCat.mk_out_comp f'.unop f.unop)

/-- The value at the level `K` of the level system of a representation `V` is `V^K`. -/
def ofRepEquiv (V : Rep.{w} A G) (K : CompactOpenSubgroup G) :
    (ofRep V).level K ≃ₗ[A] invariants (V.ρ.comp K.toSubgroup.subtype) :=
  .refl A _

/-- On the level system `K ↦ V^K`, the element `g` acts as on `V`. -/
@[simp]
theorem coe_ofRepEquiv_res (V : Rep.{w} A G) {K L : CompactOpenSubgroup G} (g : G)
    (h : ∀ k ∈ K, g⁻¹ * k * g ∈ L) (v : (ofRep V).level L) :
    (ofRepEquiv V K ((ofRep V).res g h v) : V) = V.ρ g (ofRepEquiv V L v) := by
  rw [← map_homMk_op]
  -- By definition, the morphism given by `g` acts by the representative of the coset `g L`.
  exact V.ρ.apply_eq_apply_of_quotientGroup_mk_eq (ofRepEquiv V L v).property
    (CosetSpaceCat.mk_out_homMk (K := ⟨K⟩) (L := ⟨L⟩) h)

/-- Two elements of the level `K` of `K ↦ V^K` agree if the underlying vectors of `V` do. -/
theorem ofRep_ext {V : Rep.{w} A G} {K : CompactOpenSubgroup G} {v w : (ofRep V).level K}
    (h : (ofRepEquiv V K v : V) = ofRepEquiv V K w) : v = w :=
  (ofRepEquiv V K).injective (Subtype.ext h)

/-- An intertwining map `V → W` maps `V^K` to `W^K`. -/
def ofRepMap {V W : Rep.{w} A G} (φ : V ⟶ W) : ofRep V ⟶ ofRep W :=
  homMk (fun K ↦ (ofRepEquiv W K).symm.toLinearMap ∘ₗ
      (φ.hom.res K.toSubgroup.subtype).invariantsMap ∘ₗ (ofRepEquiv V K).toLinearMap)
    fun K L g h v ↦ ofRep_ext <| by simp [Rep.hom_comm_apply]

@[simp]
theorem coe_ofRepEquiv_ofRepMap {V W : Rep.{w} A G} (φ : V ⟶ W) (K : CompactOpenSubgroup G)
    (v : (ofRep V).level K) :
    (ofRepEquiv W K (((ofRepMap φ).app (op ⟨K⟩)).hom v) : W) = φ.hom (ofRepEquiv V K v) := by
  simp [ofRepMap]

variable (A G) in
/-- The functor sending a representation `V` of `G` to the level system `K ↦ V^K`. -/
@[expose, simps]
def invariantsFunctor : Rep.{w} A G ⥤ LevelSystem.{w} A G where
  obj V := ofRep V
  map φ := ofRepMap φ
  map_id V := hom_ext _ _ fun K v ↦ ofRep_ext <| by simp
  map_comp φ ψ := hom_ext _ _ fun K v ↦ ofRep_ext <| by simp

section Trace

variable [SeparatelyContinuousMul G] (V : Rep.{w} A G)

/-- The relative norm `V^K → V^L`, `v ↦ ∑_{γ ∈ L / K} γ v`. -/
private def invariantsTr {K L : CompactOpenSubgroup G} (h : K ≤ L) :
    (ofRep V).level K →ₗ[A] (ofRep V).level L :=
  letI := Fintype.ofFinite (L.toSubgroup ⧸ K.toSubgroup.subgroupOf L.toSubgroup)
  (ofRepEquiv V L).symm.toLinearMap ∘ₗ
    relNormInvariants (V.ρ.comp L.toSubgroup.subtype) (K.toSubgroup.subgroupOf L.toSubgroup) ∘ₗ
    (ofRepEquiv V K ≪≫ₗ
      .ofEq _ _ (V.ρ.invariants_comp_subtype_subgroupOf h).symm).toLinearMap

private theorem coe_invariantsTr {K L : CompactOpenSubgroup G} (h : K ≤ L)
    [hK : Fintype (L.toSubgroup ⧸ K.toSubgroup.subgroupOf L.toSubgroup)] (v : (ofRep V).level K) :
    (ofRepEquiv V L (invariantsTr V h v) : V) = relNorm (V.ρ.comp L.toSubgroup.subtype)
      (K.toSubgroup.subgroupOf L.toSubgroup) (ofRepEquiv V K v) := by
  rw [Subsingleton.elim hK (Fintype.ofFinite _)]
  simp [invariantsTr]

/-- The **trace on the invariants**: on the level system `K ↦ V^K`, the relative norms
`V^K → V^L`, `v ↦ ∑_{γ ∈ L / K} γ v`, are a trace. -/
def invariantsTrace : (ofRep V).Trace where
  tr h := invariantsTr V h
  tr_tr {K L M} h h' v := by
    have := Fintype.ofFinite (L.toSubgroup ⧸ K.toSubgroup.subgroupOf L.toSubgroup)
    have := Fintype.ofFinite (M.toSubgroup ⧸ K.toSubgroup.subgroupOf M.toSubgroup)
    have := Fintype.ofFinite (M.toSubgroup ⧸ L.toSubgroup.subgroupOf M.toSubgroup)
    refine ofRep_ext ?_
    simp only [coe_invariantsTr]
    exact V.ρ.relNorm_relNorm_apply h h' (ofRepEquiv V K v).property
  tr_res {K L K' L'} _ _ g hK hL v := by
    have := Fintype.ofFinite (L.toSubgroup ⧸ K.toSubgroup.subgroupOf L.toSubgroup)
    have := Fintype.ofFinite (L'.toSubgroup ⧸ K'.toSubgroup.subgroupOf L'.toSubgroup)
    have hconj {N N' : CompactOpenSubgroup G} (hN : ∀ k, k ∈ N' ↔ g⁻¹ * k * g ∈ N) :
        MulAut.conj g • N.toSubgroup = N'.toSubgroup := by
      ext k
      simp [hN]
    refine ofRep_ext ?_
    simp only [coe_invariantsTr, coe_ofRepEquiv_res]
    exact V.ρ.relNorm_apply_conj (hconj hK) (hconj hL) (ofRepEquiv V K v).property
  tr_pull {K L} h v := by
    have := Fintype.ofFinite (L.toSubgroup ⧸ K.toSubgroup.subgroupOf L.toSubgroup)
    refine ofRep_ext ?_
    simpa [coe_invariantsTr, Subgroup.relIndex] using
      relNorm_apply_of_forall_apply_eq _ (ofRepEquiv V L v).property
  pull_tr {K L} h hn _ v := by
    refine ofRep_ext ?_
    have hsum (w : L.toSubgroup ⧸ K.toSubgroup.subgroupOf L.toSubgroup → (ofRep V).level K) :
        (ofRepEquiv V K (∑ q, w q) : V) = ∑ q, (ofRepEquiv V K (w q) : V) := by simp
    simp only [coe_ofRepEquiv_res, coe_invariantsTr, relNorm_apply, hsum, MonoidHom.comp_apply,
      normalizerRep_apply]
    simp

/-- The trace on the level system `K ↦ V^K` is the relative norm. -/
@[simp]
theorem coe_ofRepEquiv_invariantsTrace_tr {K L : CompactOpenSubgroup G} (h : K ≤ L)
    [Fintype (L.toSubgroup ⧸ K.toSubgroup.subgroupOf L.toSubgroup)] (v : (ofRep V).level K) :
    (ofRepEquiv V L ((invariantsTrace V).tr h v) : V) = relNorm (V.ρ.comp L.toSubgroup.subtype)
      (K.toSubgroup.subgroupOf L.toSubgroup) (ofRepEquiv V K v) :=
  coe_invariantsTr V h v

end Trace

section Adjunction

variable [SeparatelyContinuousMul G]

/-- The canonical map `colim_K V^K → V`. -/
def colimitOfRepHom (V : Rep.{max v w} A G) : (ofRep V).colimitRep.IntertwiningMap V.ρ :=
  (ofRep V).colimitRepDesc
    (fun K ↦ (invariants (V.ρ.comp K.toSubgroup.subtype)).subtype ∘ₗ (ofRepEquiv V K).toLinearMap)
    fun K L g h x ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
        Submodule.subtype_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
        coe_ofRepEquiv_res]

@[simp]
theorem colimitOfRepHom_toColimit (V : Rep.{max v w} A G) {K : CompactOpenSubgroup G}
    (x : (ofRep V).level K) :
    colimitOfRepHom.{w} V ((ofRep V).toColimit K x) = ofRepEquiv V K x := by
  simp [colimitOfRepHom]

/-- The canonical map `colim_K V^K → V` is injective. -/
theorem colimitOfRepHom_injective (V : Rep.{max v w} A G) :
    Function.Injective (colimitOfRepHom.{w} V) := by
  rw [← IntertwiningMap.coe_toLinearMap, colimitOfRepHom, colimitRepDesc_toLinearMap]
  exact colimitDesc_injective fun K ↦ Subtype.val_injective.comp (ofRepEquiv V K).injective

/-- For a locally profinite group, the canonical map `colim_K V^K → V` is bijective when `V` is
smooth. -/
theorem colimitOfRepHom_bijective {G : Type v} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G] (V : Rep.{max v w} A G) [V.ρ.IsSmooth] :
    Function.Bijective (colimitOfRepHom.{w} V) := by
  refine ⟨colimitOfRepHom_injective V, fun v ↦ ?_⟩
  obtain ⟨U, hU, hv⟩ := mem_smoothVectors_iff_exists_isCompact_openSubgroup_mem_invariants.1
    (IsSmooth.mem_smoothVectors (ρ := V.ρ) v)
  exact ⟨(ofRep V).toColimit ⟨U, hU⟩ ((ofRepEquiv V ⟨U, hU⟩).symm ⟨v, hv⟩), by simp⟩

/-- The canonical maps `F(K) → (F_∞)^K` as a morphism of level systems. -/
def toOfRepColimit (F : LevelSystem.{max v w} A G) :
    F ⟶ ofRep (Rep.of F.colimitRep) :=
  homMk (fun K ↦ (ofRepEquiv (Rep.of F.colimitRep) K).symm.toLinearMap ∘ₗ F.toColimitInvariants K)
    fun K L g h x ↦ ofRep_ext <| by
      rw [coe_ofRepEquiv_res]
      simp [F.colimitRep_toColimit g h]

@[simp]
theorem coe_ofRepEquiv_toOfRepColimit (F : LevelSystem.{max v w} A G) {K : CompactOpenSubgroup G}
    (x : F.level K) :
    (ofRepEquiv _ K (((toOfRepColimit.{w} F).app (op ⟨K⟩)).hom x) : F.Colimit) =
      F.toColimit K x := by
  simp [toOfRepColimit]

/-- The unit of the adjunction is natural. -/
private theorem comp_toOfRepColimit {F F' : LevelSystem.{max v w} A G} (η : F ⟶ F') :
    η ≫ toOfRepColimit.{w} F' = toOfRepColimit.{w} F ≫ ofRepMap (Rep.ofHom (colimitMap η)) :=
  hom_ext _ _ fun K x ↦ ofRep_ext <| by
    simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [coe_ofRepEquiv_toOfRepColimit, coe_ofRepEquiv_ofRepMap, coe_ofRepEquiv_toOfRepColimit,
      Rep.hom_ofHom, colimitMap_toColimit]

/-- The counit of the adjunction is natural. -/
private theorem colimitMap_ofRepMap_comp_colimitOfRepHom {V W : Rep.{max v w} A G} (φ : V ⟶ W) :
    Rep.ofHom (colimitMap (ofRepMap φ)) ≫ Rep.ofHom (colimitOfRepHom.{w} W) =
      Rep.ofHom (colimitOfRepHom.{w} V) ≫ φ :=
  Rep.hom_ext <| colimitRep_hom_ext fun K x ↦ by simp

/-- The first triangle identity of the adjunction. -/
private theorem colimitMap_toOfRepColimit_comp_colimitOfRepHom (F : LevelSystem.{max v w} A G) :
    Rep.ofHom (colimitMap (toOfRepColimit.{w} F)) ≫
      Rep.ofHom (colimitOfRepHom.{w} (Rep.of F.colimitRep)) = 𝟙 _ :=
  Rep.hom_ext <| colimitRep_hom_ext fun K x ↦ by
    simp only [Rep.hom_comp, Rep.hom_ofHom, IntertwiningMap.comp_apply, Rep.hom_id,
      IntertwiningMap.id_apply]
    rw [colimitMap_toColimit, colimitOfRepHom_toColimit, coe_ofRepEquiv_toOfRepColimit]

/-- The second triangle identity of the adjunction. -/
private theorem toOfRepColimit_comp_ofRepMap (V : Rep.{max v w} A G) :
    toOfRepColimit.{w} (ofRep V) ≫ ofRepMap (Rep.ofHom (colimitOfRepHom.{w} V)) = 𝟙 _ :=
  hom_ext _ _ fun K v ↦ ofRep_ext <| by
    simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply, NatTrans.id_app,
      ModuleCat.hom_id, LinearMap.id_apply]
    rw [coe_ofRepEquiv_ofRepMap, coe_ofRepEquiv_toOfRepColimit, Rep.hom_ofHom,
      colimitOfRepHom_toColimit]

variable (A G) in
/-- **Level systems and smooth representations.** The functor `F ↦ F_∞` is left adjoint to
`V ↦ (K ↦ V^K)`. The unit is the canonical map `F(K) → (F_∞)^K`, and the counit is the canonical map
`colim_K V^K → V`. -/
def colimitInvariantsAdjunction :
    colimitFunctor.{max v w} A G ⊣ SmoothRep.ι.{max v w} A G ⋙ invariantsFunctor A G :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app F := toOfRepColimit.{w} F
          naturality F F' η := by
            dsimp only [colimitFunctor, invariantsFunctor, Functor.comp_obj, Functor.comp_map,
              Functor.id_obj, Functor.id_map]
            simpa using comp_toOfRepColimit η }
      counit :=
        { app V := (ObjectProperty.homMk (Rep.ofHom (colimitOfRepHom.{w} V.obj)) :
            SmoothRep.of (ofRep V.obj).colimitRep ⟶ V)
          naturality V W φ := by
            ext : 1
            dsimp only [colimitFunctor, invariantsFunctor, Functor.comp_obj, Functor.comp_map,
              Functor.id_obj, Functor.id_map]
            simpa using colimitMap_ofRepMap_comp_colimitOfRepHom φ.hom }
      left_triangle := by
        ext F : 3
        dsimp only [colimitFunctor, invariantsFunctor, Functor.comp_obj, Functor.comp_map,
          Functor.id_obj, Functor.id_map]
        simpa using colimitMap_toOfRepColimit_comp_colimitOfRepHom F
      right_triangle := by
        ext V : 2
        dsimp only [colimitFunctor, invariantsFunctor, Functor.comp_obj, Functor.comp_map,
          Functor.id_obj, Functor.id_map]
        simpa using toOfRepColimit_comp_ofRepMap V.obj }

@[simp]
theorem colimitInvariantsAdjunction_unit_app (F : LevelSystem.{max v w} A G) :
    (colimitInvariantsAdjunction.{w} A G).unit.app F = toOfRepColimit.{w} F :=
  (rfl)

@[simp]
theorem colimitInvariantsAdjunction_counit_app (V : SmoothRep.{max v w} A G) :
    (colimitInvariantsAdjunction.{w} A G).counit.app V =
      (ObjectProperty.homMk (Rep.ofHom (colimitOfRepHom.{w} V.obj)) :
        SmoothRep.of (ofRep V.obj).colimitRep ⟶ V) :=
  (rfl)

/-- For a locally profinite group, the canonical map `colim_K V^K → V` is an isomorphism for every
smooth representation `V`. -/
instance isIso_colimitInvariantsAdjunction_counit {G : Type v} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G] :
    IsIso (colimitInvariantsAdjunction.{w} A G).counit := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun V ↦ ?_
  have h : IsIso (Rep.ofHom (colimitOfRepHom.{w} V.obj)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (colimitOfRepHom_bijective.{w} V.obj)
  have : IsIso (ObjectProperty.homMk (Rep.ofHom (colimitOfRepHom.{w} V.obj)) :
      SmoothRep.of (ofRep V.obj).colimitRep ⟶ V) :=
    (isIso_iff_of_reflects_iso _ (SmoothRep.ι A G)).1 <| by simpa using h
  rw [colimitInvariantsAdjunction_counit_app]
  dsimp only [colimitFunctor, invariantsFunctor, Functor.comp_obj, Functor.id_obj]
  infer_instance

end Adjunction

section NatTrans

variable [SeparatelyContinuousMul G]

variable (A) in
/-- The canonical maps `F(K) → (F_∞)^K`, as a natural transformation of functors of the level
system `F`. -/
def toColimitInvariantsNatTrans (K : CompactOpenSubgroup G) :
    (evaluation _ (ModuleCat.{max v w} A)).obj (op ⟨K⟩) ⟶
      colimitFunctor.{max v w} A G ⋙ SmoothRep.invariantsFunctor A K.toSubgroup where
  app F := ModuleCat.ofHom (LevelSystem.toColimitInvariants F K)
  naturality F F' η := by
    refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext ?_
    rw [Functor.comp_map, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
      LinearMap.comp_apply, SmoothRep.coe_invariantsFunctor_map_hom_apply,
      colimitFunctor_map_hom_hom]
    -- A term, because the evaluation of `F` at `K` is `F.level K` only by definition, which blocks
    -- `rw` with `coe_toColimitInvariants`.
    exact (coe_toColimitInvariants F' _).trans <| (colimitMap_toColimit η x).symm.trans <|
      congrArg (colimitMap η) (coe_toColimitInvariants F x).symm

/-- The component of `toColimitInvariantsNatTrans A K` at `F` is the canonical map
`F(K) → (F_∞)^K`. -/
@[simp]
theorem toColimitInvariantsNatTrans_app (F : LevelSystem.{max v w} A G)
    (K : CompactOpenSubgroup G) :
    (toColimitInvariantsNatTrans.{w} A K).app F =
      ModuleCat.ofHom (LevelSystem.toColimitInvariants F K) :=
  (rfl)

/-- The vector underlying the image of `x ∈ F(K)` under `toColimitInvariantsNatTrans A K` is the
image of `x` in `F_∞`. -/
theorem coe_toColimitInvariantsNatTrans_app_hom_apply (F : LevelSystem.{max v w} A G)
    (K : CompactOpenSubgroup G) (x : F.level K) :
    Subtype.val (((toColimitInvariantsNatTrans.{w} A K).app F).hom x) = F.toColimit K x :=
  coe_toColimitInvariants F x

/-- If `F` has a trace and the pro-order of `K` is invertible in `A`, the canonical map
`F(K) → (F_∞)^K` is an isomorphism. -/
theorem Trace.isIso_toColimitInvariantsNatTrans_app {F : LevelSystem.{max v w} A G} (T : F.Trace)
    {K : CompactOpenSubgroup G} (hK : HasUnitProOrder A K.toSubgroup) :
    IsIso ((toColimitInvariantsNatTrans.{w} A K).app F) :=
  (ConcreteCategory.isIso_iff_bijective _).2 (T.toColimitInvariants_bijective hK)

/-- The maps `F(K) → (F_∞)^K` turn the pullback maps of `F` into inclusions of invariants. -/
@[reassoc]
theorem toColimitInvariantsNatTrans_comp_invariantsInclusion {K L : CompactOpenSubgroup G}
    (h : K ≤ L) :
    toColimitInvariantsNatTrans.{w} A L ≫
        Functor.whiskerLeft (colimitFunctor A G)
          (SmoothRep.invariantsInclusion A (U := L.toSubgroup) (U' := K.toSubgroup) h) =
      (evaluation _ _).map (CosetSpaceCat.homMk (K := ⟨K⟩) (L := ⟨L⟩) 1
          fun k hk ↦ by simpa using h hk).op ≫
        toColimitInvariantsNatTrans.{w} A K := by
  ext F : 2
  refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext ?_
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app, ModuleCat.hom_comp,
    ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply, evaluation_map_app,
    map_homMk_op, coe_toColimitInvariantsNatTrans_app_hom_apply, toColimit_res_one]
  exact (SmoothRep.coe_invariantsInclusion_app_apply A h ((colimitFunctor A G).obj F) _).trans
    (coe_toColimitInvariantsNatTrans_app_hom_apply F L x)

end NatTrans

end LevelSystem

end TauCeti
