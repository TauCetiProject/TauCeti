/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Equivariant.Monoidal
public import TauCeti.CategoryTheory.GrothendieckGroup.Monoidal.Basic

/-!
# Restriction of equivariant vector bundles along a homomorphism

Let `φ : H →ₜ* G` be a continuous homomorphism of monoids carrying topologies, both acting on a
topological space `X`, compatibly: `φ h • x = h • x`. A `G`-vector bundle `A` over `X` restricts to
an `H`-vector bundle `A.res hφ` with the same underlying bundle: `h` maps the fibre over `x` to the
fibre over `φ h • x = h • x` by the action of `φ h` on `A`. The main case is a closed subgroup
`H ≤ G` acting on a `G`-space by restriction.

Restriction is an additive monoidal functor
`TauCeti.EquivariantFiniteRankAtlas.resFunctor 𝕜 φ hφ` from `G`-vector bundles to `H`-vector
bundles over `X`, which does not change the underlying bundles
(`TauCeti.EquivariantFiniteRankAtlas.resFunctor_comp_forget`): the tensor products and the
trivial line bundle of restricted bundles are the restricted tensor products and trivial line
bundle, by the identity on every fibre. Hence `TauCeti.SplitK0.mapRingHom` of it is the restriction
homomorphism `K_G(X) →+* K_H(X)` of equivariant `K`-theory. Restriction along the identity is the
identity, and restriction along a composite is the composite of the restrictions.

Over a point, restriction corresponds to the restriction of representations, which makes the ring
isomorphism `K_G(pt) ≃+* R(G)` natural in `G`; this is proved in
`TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Equivariant.Point`.

## Main definitions

* `TauCeti.FiniteRankAtlas.LinearAction.res`: the restriction of an action along a homomorphism.
* `TauCeti.EquivariantFiniteRankAtlas.res`: the restriction of a `G`-vector bundle, and
  `TauCeti.EquivariantFiniteRankAtlas.resMap`, the restriction of an equivariant bundle map.
* `TauCeti.EquivariantFiniteRankAtlas.resFunctor`: the additive restriction functor, with its
  monoidal structure `TauCeti.EquivariantFiniteRankAtlas.instMonoidalResFunctor`.
* `TauCeti.EquivariantFiniteRankAtlas.resFunctorIdIso` and
  `TauCeti.EquivariantFiniteRankAtlas.resFunctorCompIso`: restriction along the identity is
  naturally isomorphic to the identity functor, and restriction along a composite to the composite
  of the restriction functors.

## Main results

* `TauCeti.EquivariantFiniteRankAtlas.resFunctor_comp_forget`: restriction does not change the
  underlying bundles.
* `TauCeti.EquivariantFiniteRankAtlas.mapRingHom_resFunctor_id` and
  `TauCeti.EquivariantFiniteRankAtlas.mapRingHom_resFunctor_comp`: functoriality of restriction on
  equivariant `K`-theory.

## References

* G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §1 and §2, for the restriction
  homomorphisms `K_G(X) → K_H(X)` along `H → G`.
-/

public section

open Bundle CategoryTheory MonoidalCategory

namespace TauCeti

universe u v w w' w''

namespace FiniteRankAtlas.LinearAction

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {X : Type u} [TopologicalSpace X]
  {G : Type w} [Monoid G] [TopologicalSpace G] {H : Type w'} [Monoid H] [TopologicalSpace H]
  [MulAction G X] [MulAction H X] {A : FiniteRankAtlas 𝕜 X} {φ : H →ₜ* G}
  (hφ : ∀ (h : H) (x : X), φ h • x = h • x)

/-- The action of `φ h`, followed by the identification of the fibres over `φ h • x` and `h • x`,
does not move points of the total space. -/
private theorem mk_fiberCast_act (α : A.LinearAction G) (h : H) (x : X) (v : A.Fiber x) :
    (⟨h • x, fiberCast (R := 𝕜) (E := A.Fiber) (hφ h x) (α.act (φ h) x v)⟩ :
      TotalSpace Unit A.Fiber) = ⟨φ h • x, α.act (φ h) x v⟩ :=
  mk_fiberCast _ _

/-- Equal group elements move a point of the total space to the same point. -/
private theorem mk_act_eq (α : A.LinearAction G) {g g' : G} (hg : g = g') (x : X)
    (v : A.Fiber x) :
    (⟨g • x, α.act g x v⟩ : TotalSpace Unit A.Fiber) = ⟨g' • x, α.act g' x v⟩ := by
  subst hg
  rfl

/-- **The restriction of an action along a homomorphism.** An action of `G` on `A` and a continuous
homomorphism `φ : H →ₜ* G` compatible with the actions on `X` give an action of `H` on `A`: the
element `h` maps the fibre over `x` to the fibre over `φ h • x` by the action of `φ h`, identified
with the fibre over `h • x`. -/
noncomputable def res (α : A.LinearAction G) : A.LinearAction H where
  act h x := (fiberCast (R := 𝕜) (E := A.Fiber) (hφ h x)).toLinearMap ∘ₗ α.act (φ h) x
  mk_act_one x v :=
    (mk_fiberCast_act hφ α 1 x v).trans ((mk_act_eq α (map_one φ) x v).trans (α.mk_act_one x v))
  mk_act_mul h h' x v :=
    -- Read in `A`, both sides are the action of `φ (h * h') = φ h * φ h'`, respectively of `φ h`
    -- after `φ h'`.
    (mk_fiberCast_act hφ α (h * h') x v).trans <| (mk_act_eq α (map_mul φ h h') x v).trans <|
      (α.mk_act_mul (φ h) (φ h') x v).trans <|
        (α.mk_act_congr (φ h) (mk_fiberCast_act hφ α h' x v)).symm.trans
          (mk_fiberCast_act hφ α h (h' • x) _).symm
  continuous_act :=
    (α.continuous_act.comp ((φ.continuous.comp continuous_fst).prodMk continuous_snd)).congr
      fun q ↦ (mk_fiberCast_act hφ α q.1 q.2.proj q.2.snd).symm

variable (α : A.LinearAction G)

/-- The restricted action of `h` is the action of `φ h`, followed by the identification of the
fibres over `φ h • x` and `h • x`. -/
@[simp]
theorem res_act (h : H) (x : X) (v : A.Fiber x) :
    (α.res hφ).act h x v = fiberCast (R := 𝕜) (E := A.Fiber) (hφ h x) (α.act (φ h) x v) := (rfl)

/-- On every fibre, the restricted action of `h` is the action of `φ h`, followed by the
identification of the fibres over `φ h • x` and `h • x`. -/
@[simp]
theorem actCLM_res (h : H) (x : X) :
    (α.res hφ).actCLM h x =
      (fiberCast (R := 𝕜) (E := A.Fiber) (hφ h x) : A.Fiber (φ h • x) →L[𝕜] A.Fiber (h • x)).comp
        (α.actCLM (φ h) x) :=
  ContinuousLinearMap.ext fun v ↦ (actCLM_apply _ h x v).trans <|
    congrArg (fiberCast (R := 𝕜) (E := A.Fiber) (hφ h x)) (actCLM_apply α (φ h) x v).symm

end FiniteRankAtlas.LinearAction

namespace EquivariantFiniteRankAtlas

open FiniteRankAtlas.LinearAction

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {X : Type u} [TopologicalSpace X]
  {G : Type w} [Monoid G] [TopologicalSpace G] {H : Type w'} [Monoid H] [TopologicalSpace H]
  [MulAction G X] [MulAction H X] {φ : H →ₜ* G} (hφ : ∀ (h : H) (x : X), φ h • x = h • x)

/-- **The restriction of a `G`-vector bundle along a homomorphism `φ : H →ₜ* G`**, the same bundle
with the restricted action of `H`. -/
-- Expose the underlying bundle so that the fibres of the restriction are the fibres of `A`.
@[expose]
noncomputable def res (A : EquivariantFiniteRankAtlas 𝕜 G X) :
    EquivariantFiniteRankAtlas 𝕜 H X where
  toFiniteRankAtlas := A.toFiniteRankAtlas
  action := A.action.res hφ

variable {A D C : EquivariantFiniteRankAtlas 𝕜 G X}

/-- Restriction does not change the underlying bundle. -/
@[simp]
theorem toFiniteRankAtlas_res : (A.res hφ).toFiniteRankAtlas = A.toFiniteRankAtlas := (rfl)

/-- The action on the restriction of a `G`-vector bundle is the restricted action. -/
-- Not `@[simp]`: after this rewrite the implicit atlas is still `(A.res hφ).toFiniteRankAtlas`,
-- so neither `FiniteRankAtlas.LinearAction.res_act` nor `FiniteRankAtlas.LinearAction.actCLM_res`
-- matches at reducible transparency, and simp would block `act_res` and `actCLM_res`.
theorem res_action : (A.res hφ).action = A.action.res hφ := (rfl)

/-- On every fibre, the action of `h` on the restriction of a `G`-vector bundle is the action of
`φ h`, followed by the identification of the fibres over `φ h • x` and `h • x`. -/
@[simp]
theorem actCLM_res (h : H) (x : X) :
    (A.res hφ).action.actCLM h x =
      (fiberCast (R := 𝕜) (E := A.Fiber) (hφ h x) : A.Fiber (φ h • x) →L[𝕜] A.Fiber (h • x)).comp
        (A.action.actCLM (φ h) x) :=
  FiniteRankAtlas.LinearAction.actCLM_res hφ A.action h x

/-- The action of `h` on the restriction of a `G`-vector bundle applies the action of `φ h`,
followed by the identification of the fibres over `φ h • x` and `h • x`. -/
@[simp]
theorem act_res (h : H) (x : X) (v : (A.res hφ).Fiber x) :
    (A.res hφ).action.act h x v =
      fiberCast (R := 𝕜) (E := A.Fiber) (hφ h x) (A.action.act (φ h) x v) := (rfl)

/-- The restriction of an equivariant bundle map, the same bundle map. -/
noncomputable def resMap (f : A ⟶ D) : A.res hφ ⟶ D.res hφ where
  hom := f.hom
  comm h x v :=
    (apply_fiberCast (R := 𝕜) (E := A.Fiber) (E' := D.Fiber) (fun x ↦ f.hom.fiberMap x)
      (hφ h x) _).trans
        (congrArg (fiberCast (R := 𝕜) (E := D.Fiber) (hφ h x)) (f.comm (φ h) x v))

/-- The restriction of an equivariant bundle map has the same underlying bundle map. -/
@[simp]
theorem resMap_hom (f : A ⟶ D) : (resMap hφ f).hom = f.hom := (rfl)

/-- Restriction preserves identities. -/
@[simp]
theorem resMap_id : resMap hφ (𝟙 A) = 𝟙 (A.res hφ) := hom_ext (rfl)

/-- Restriction preserves composition. -/
@[simp]
theorem resMap_comp (f : A ⟶ D) (g : D ⟶ C) :
    resMap hφ (f ≫ g) = resMap hφ f ≫ resMap hφ g := hom_ext (rfl)

/-- Restriction is additive on equivariant bundle maps. -/
@[simp]
theorem resMap_add (f g : A ⟶ D) : resMap hφ (f + g) = resMap hφ f + resMap hφ g := hom_ext (rfl)

variable (𝕜 φ) in
/-- **Restriction of `G`-vector bundles** and their equivariant bundle maps along a continuous
homomorphism `φ : H →ₜ* G` compatible with the actions on the base. -/
-- Expose the object and morphism assignments so that the restricted objects and maps are those of
-- `res` and `resMap`.
@[expose]
noncomputable def resFunctor :
    EquivariantFiniteRankAtlas 𝕜 G X ⥤ EquivariantFiniteRankAtlas 𝕜 H X where
  obj A := A.res hφ
  map f := resMap hφ f
  map_id _ := resMap_id hφ
  map_comp f g := resMap_comp hφ f g

@[simp]
theorem resFunctor_obj (A : EquivariantFiniteRankAtlas 𝕜 G X) :
    (resFunctor 𝕜 φ hφ).obj A = A.res hφ := (rfl)

@[simp]
theorem resFunctor_map (f : A ⟶ D) : (resFunctor 𝕜 φ hφ).map f = resMap hφ f := (rfl)

/-- The underlying bundle map of a restricted equivariant bundle map is the bundle map itself. -/
-- `resFunctor_map` followed by `resMap_hom`, in one step: inside the coherence laws below `simp`
-- cannot chain the two, because after the first rewrite the morphism is typed with objects written
-- through the functor.
theorem resFunctor_map_hom (f : A ⟶ D) : ((resFunctor 𝕜 φ hφ).map f).hom = f.hom := (rfl)

/-- Restriction of `G`-vector bundles is additive. -/
instance : (resFunctor 𝕜 φ hφ).Additive where
  map_add := resMap_add hφ _ _

/-- Restriction does not change the underlying bundles and bundle maps. -/
theorem resFunctor_comp_forget : resFunctor 𝕜 φ hφ ⋙ forget 𝕜 H X = forget 𝕜 G X := (rfl)

/-! ### Restriction is monoidal -/

section Monoidal

variable [ContinuousSMul G X] [ContinuousSMul H X]

omit [ContinuousSMul H X] in
/-- The Kronecker product of two restricted actions is the restricted diagonal action. -/
private theorem kronecker_actCLM_res (A D : EquivariantFiniteRankAtlas 𝕜 G X) (h : H) (x : X) :
    ((A.action.res hφ).actCLM h x).kronecker ((D.action.res hφ).actCLM h x) =
      ((A ⊗ D).action.res hφ).actCLM h x := by
  rw [FiniteRankAtlas.LinearAction.actCLM_res, FiniteRankAtlas.LinearAction.actCLM_res,
    FiniteRankAtlas.LinearAction.actCLM_res, actCLM_tensorObj]
  exact (FiniteRankAtlas.fiberCast_comp_kronecker _ _ _).symm

variable (A D) in
/-- The restriction of a tensor product of `G`-vector bundles is the tensor product of the
restrictions, by the identity on every fibre. -/
noncomputable def resTensorIso : A.res hφ ⊗ D.res hφ ≅ (A ⊗ D).res hφ :=
  isoMk (A := A.res hφ ⊗ D.res hφ) (D := (A ⊗ D).res hφ)
    (Iso.refl (A.toFiniteRankAtlas ⊗ D.toFiniteRankAtlas)) <|
    fiberMap_act_of_fiberCLM_eq (fun x ↦ FiniteRankAtlas.fiberCLM_id _ x) fun h x ↦
      (ContinuousLinearMap.id_comp _).trans <| ((actCLM_tensorObj _ _ h x).trans
        (kronecker_actCLM_res hφ A D h x)).trans (ContinuousLinearMap.comp_id _).symm

@[simp]
theorem resTensorIso_hom_hom : (resTensorIso hφ A D).hom.hom = 𝟙 _ := isoMk_hom_hom _ _

@[simp]
theorem resTensorIso_inv_hom : (resTensorIso hφ A D).inv.hom = 𝟙 _ := isoMk_inv_hom _ _

variable (𝕜) in
/-- The trivial line bundle with the trivial action of `G` restricts to the trivial line bundle with
the trivial action of `H`, by the identity on every fibre. -/
noncomputable def resTensorUnitIso :
    𝟙_ (EquivariantFiniteRankAtlas 𝕜 H X) ≅ (𝟙_ (EquivariantFiniteRankAtlas 𝕜 G X)).res hφ :=
  isoMk (Iso.refl _) fun h x v ↦ by
    simp only [Iso.refl_hom, FiniteRankAtlas.fiberMap_id]
    -- Both actions are trivial: the identification of the fibres of the trivial line bundle is the
    -- identity.
    exact (Representation.trivial_apply 𝕜 h v).trans <|
      (FiniteRankAtlas.fiberCast_tensorUnit (hφ h x) v).symm.trans <|
        congrArg (fiberCast (R := 𝕜) (E := (𝟙_ (FiniteRankAtlas 𝕜 X)).Fiber) (hφ h x))
          (Representation.trivial_apply 𝕜 (φ h) v).symm

@[simp]
theorem resTensorUnitIso_hom_hom : (resTensorUnitIso 𝕜 hφ).hom.hom = 𝟙 _ := isoMk_hom_hom _ _

@[simp]
theorem resTensorUnitIso_inv_hom : (resTensorUnitIso 𝕜 hφ).inv.hom = 𝟙 _ := isoMk_inv_hom _ _

/-- **Restriction of `G`-vector bundles is a monoidal functor**, with the identity on every fibre
as unit and tensor comparisons. -/
noncomputable instance instMonoidalResFunctor : (resFunctor 𝕜 φ hφ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := resTensorUnitIso 𝕜 hφ
      μIso A D := resTensorIso hφ A D
      -- Every comparison map is the identity of the underlying bundle, so each law is the
      -- corresponding law of the identity functor of bundles, whose comparison maps are identities.
      μIso_hom_natural_left f D := hom_ext <| by
        simp only [comp_hom, whiskerRight_hom, resTensorIso_hom_hom, resFunctor_map_hom]
        exact Functor.LaxMonoidal.μ_natural_left (𝟭 (FiniteRankAtlas 𝕜 X)) f.hom
          D.toFiniteRankAtlas
      μIso_hom_natural_right A f := hom_ext <| by
        simp only [comp_hom, whiskerLeft_hom, resTensorIso_hom_hom, resFunctor_map_hom]
        exact Functor.LaxMonoidal.μ_natural_right (𝟭 (FiniteRankAtlas 𝕜 X)) A.toFiniteRankAtlas
          f.hom
      associativity A D C := hom_ext <| by
        simp only [comp_hom, whiskerRight_hom, whiskerLeft_hom, resTensorIso_hom_hom,
          resFunctor_map_hom, associator_hom_hom]
        exact Functor.LaxMonoidal.associativity (𝟭 (FiniteRankAtlas 𝕜 X)) A.toFiniteRankAtlas
          D.toFiniteRankAtlas C.toFiniteRankAtlas
      left_unitality A := hom_ext <| by
        simp only [comp_hom, whiskerRight_hom, resTensorIso_hom_hom, resTensorUnitIso_hom_hom,
          resFunctor_map_hom, leftUnitor_hom_hom]
        exact Functor.LaxMonoidal.left_unitality (𝟭 (FiniteRankAtlas 𝕜 X)) A.toFiniteRankAtlas
      right_unitality A := hom_ext <| by
        simp only [comp_hom, whiskerLeft_hom, resTensorIso_hom_hom, resTensorUnitIso_hom_hom,
          resFunctor_map_hom, rightUnitor_hom_hom]
        exact Functor.LaxMonoidal.right_unitality (𝟭 (FiniteRankAtlas 𝕜 X)) A.toFiniteRankAtlas }

/-- The unit comparison of the restriction functor is the identity on every fibre. -/
@[simp]
theorem resFunctor_ε : Functor.LaxMonoidal.ε (resFunctor 𝕜 φ hφ) = (resTensorUnitIso 𝕜 hφ).hom :=
  (rfl)

/-- The inverse unit comparison of the restriction functor. -/
@[simp]
theorem resFunctor_η : Functor.OplaxMonoidal.η (resFunctor 𝕜 φ hφ) = (resTensorUnitIso 𝕜 hφ).inv :=
  (rfl)

/-- The tensor comparison of the restriction functor is `resTensorIso`. -/
@[simp]
theorem resFunctor_μ (A D : EquivariantFiniteRankAtlas 𝕜 G X) :
    Functor.LaxMonoidal.μ (resFunctor 𝕜 φ hφ) A D = (resTensorIso hφ A D).hom := (rfl)

/-- The inverse tensor comparison of the restriction functor is the inverse of `resTensorIso`. -/
@[simp]
theorem resFunctor_δ (A D : EquivariantFiniteRankAtlas 𝕜 G X) :
    Functor.OplaxMonoidal.δ (resFunctor 𝕜 φ hφ) A D = (resTensorIso hφ A D).inv := (rfl)

end Monoidal

/-! ### Restriction along the identity and along composites -/

section Functoriality

variable (A) in
/-- Restricting along the identity is the original `G`-vector bundle, by the identity on every
fibre. -/
noncomputable def resIdIso (h : ∀ (g : G) (x : X), ContinuousMonoidHom.id G g • x = g • x) :
    A.res h ≅ A :=
  -- The identification of the fibres along `id g • x = g • x` is a transport along a definitional
  -- equality, so the action is unchanged.
  isoMk (Iso.refl _) fun g x _ ↦ fiberCast_apply (R := 𝕜) (E := A.Fiber) (h g x) _

@[simp]
theorem resIdIso_hom_hom (h : ∀ (g : G) (x : X), ContinuousMonoidHom.id G g • x = g • x) :
    (resIdIso A h).hom.hom = 𝟙 _ :=
  isoMk_hom_hom _ _

@[simp]
theorem resIdIso_inv_hom (h : ∀ (g : G) (x : X), ContinuousMonoidHom.id G g • x = g • x) :
    (resIdIso A h).inv.hom = 𝟙 _ :=
  isoMk_inv_hom _ _

variable (𝕜) in
/-- Restriction of `G`-vector bundles along the identity is naturally isomorphic to the identity
functor. -/
noncomputable def resFunctorIdIso
    (h : ∀ (g : G) (x : X), ContinuousMonoidHom.id G g • x = g • x) :
    resFunctor 𝕜 (ContinuousMonoidHom.id G) h ≅ 𝟭 (EquivariantFiniteRankAtlas 𝕜 G X) :=
  NatIso.ofComponents (fun A ↦ resIdIso A h) fun f ↦ hom_ext <| by
    simp only [comp_hom, resIdIso_hom_hom, resFunctor_map_hom, Functor.id_map]
    -- Both underlying maps are `f.hom`. The identities are at the restricted bundles, whose
    -- underlying atlases are those of the originals only definitionally (`toFiniteRankAtlas_res`),
    -- so the unit laws close the goal up to that unfolding.
    exact (Category.comp_id _).trans (Category.id_comp _).symm

@[simp]
theorem resFunctorIdIso_hom_app
    (h : ∀ (g : G) (x : X), ContinuousMonoidHom.id G g • x = g • x) :
    (resFunctorIdIso 𝕜 h).hom.app A = (resIdIso A h).hom := (rfl)

@[simp]
theorem resFunctorIdIso_inv_app
    (h : ∀ (g : G) (x : X), ContinuousMonoidHom.id G g • x = g • x) :
    (resFunctorIdIso 𝕜 h).inv.app A = (resIdIso A h).inv := (rfl)

variable {K : Type w''} [Monoid K] [TopologicalSpace K] [MulAction K X] {ψ : K →ₜ* H}
  (hψ : ∀ (k : K) (x : X), ψ k • x = k • x)
  (hφψ : ∀ (k : K) (x : X), φ.comp ψ k • x = k • x)

variable (A) in
/-- Restricting along a composite is restricting twice over, by the identity on every fibre. -/
noncomputable def resCompIso : (A.res hφ).res hψ ≅ A.res hφψ :=
  -- Two identifications of fibres compose to the identification along the composite equality.
  isoMk (Iso.refl _) fun k x _ ↦
    DFunLike.congr_fun (fiberCast_trans (R := 𝕜) (E := A.Fiber) (hφ (ψ k) x) (hψ k x)) _

@[simp]
theorem resCompIso_hom_hom : (resCompIso hφ A hψ hφψ).hom.hom = 𝟙 _ := isoMk_hom_hom _ _

@[simp]
theorem resCompIso_inv_hom : (resCompIso hφ A hψ hφψ).inv.hom = 𝟙 _ := isoMk_inv_hom _ _

variable (𝕜) in
/-- Restriction of `G`-vector bundles along a composite is naturally isomorphic to the composite of
the restriction functors. -/
noncomputable def resFunctorCompIso :
    resFunctor 𝕜 φ hφ ⋙ resFunctor 𝕜 ψ hψ ≅ resFunctor 𝕜 (φ.comp ψ) hφψ :=
  NatIso.ofComponents (fun A ↦ resCompIso hφ A hψ hφψ) fun f ↦ hom_ext <| by
    simp only [comp_hom, resCompIso_hom_hom, Functor.comp_map, resFunctor_map_hom]
    -- Both underlying maps are `f.hom`. The identities are at the restricted bundles, whose
    -- underlying atlases are those of the originals only definitionally (`toFiniteRankAtlas_res`),
    -- so the unit laws close the goal up to that unfolding.
    exact (Category.comp_id _).trans (Category.id_comp _).symm

@[simp]
theorem resFunctorCompIso_hom_app :
    (resFunctorCompIso 𝕜 hφ hψ hφψ).hom.app A = (resCompIso hφ A hψ hφψ).hom := (rfl)

@[simp]
theorem resFunctorCompIso_inv_app :
    (resFunctorCompIso 𝕜 hφ hψ hφψ).inv.app A = (resCompIso hφ A hψ hφψ).inv := (rfl)

variable [ContinuousSMul G X] [ContinuousSMul H X] [ContinuousSMul K X]

omit [MulAction H X] [ContinuousSMul H X] [ContinuousSMul K X] in
/-- **Restriction along the identity is the identity** on equivariant `K`-theory. -/
@[simp]
theorem mapRingHom_resFunctor_id (h : ∀ (g : G) (x : X), ContinuousMonoidHom.id G g • x = g • x) :
    SplitK0.mapRingHom.{max u v w, max u v w} (resFunctor 𝕜 (ContinuousMonoidHom.id G) h) =
      RingHom.id _ :=
  (SplitK0.mapRingHom_congr (G := 𝟭 _) fun A ↦ ⟨resIdIso A h⟩).trans SplitK0.mapRingHom_id

/-- **Restriction is contravariantly functorial** on equivariant `K`-theory: restricting along a
composite is restricting twice over. -/
theorem mapRingHom_resFunctor_comp :
    SplitK0.mapRingHom.{max u v w, max u v w''} (resFunctor 𝕜 (φ.comp ψ) hφψ) =
      (SplitK0.mapRingHom.{max u v w', max u v w''} (resFunctor 𝕜 ψ hψ)).comp
        (SplitK0.mapRingHom.{max u v w, max u v w'} (resFunctor 𝕜 φ hφ)) :=
  (SplitK0.mapRingHom_congr (G := resFunctor 𝕜 φ hφ ⋙ resFunctor 𝕜 ψ hψ) fun A ↦
    ⟨(resCompIso hφ A hψ hφψ).symm⟩).trans (SplitK0.mapRingHom_comp _ _)

end Functoriality

end EquivariantFiniteRankAtlas

end TauCeti
