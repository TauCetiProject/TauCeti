/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Convolution.NormalizedIndicator
public import TauCeti.RepresentationTheory.Smooth.Category
public import TauCeti.RepresentationTheory.Smooth.Hecke.Action
public import TauCeti.RingTheory.Idempotented.NondegMod

/-!
# Smooth representations as nondegenerate Hecke modules

Let `G` be a locally profinite group, `A` a commutative ring such that `G` has a cofinal family of
compact open subgroups of pro-order invertible in `A` (`TauCeti.HasCofinalUnitProOrder A G`), and
`μ` an `A`-valued Haar measure giving one compact open subgroup `U₀` a unit volume. For a compact
open subgroup `U` of invertible pro-order the volume `μ(U)` is then a unit
(`TauCeti.HaarMeasureWithValues.isUnit_apply_toCompactOpens_of_hasUnitProOrder`), so the
normalized indicator `e_U = μ(U)⁻¹ 1_U` is an idempotent of the Hecke algebra `H(G, A)`.

Together with the idempotence of `H(G, A)` (`TauCeti.HeckeAlgebra.isIdempotented`), this file
proves the first half of the equivalence between smooth representations and nondegenerate
`H(G, A)`-modules:

* on a smooth representation `V`, `e_U` acts as the identity on `V^U` and its image is `V^U`, so
  `V^U = e_U · V` (`TauCeti.HaarMeasureWithValues.integratedAction_normalizedIndicator_eq_self_iff`,
  `TauCeti.HaarMeasureWithValues.exists_integratedAction_normalizedIndicator_eq_iff`), and for
  every open subgroup `U` some element of `H(G, A)` acts as the identity on `V^U`
  (`TauCeti.HaarMeasureWithValues.exists_forall_integratedAction_eq_self`);
* the integrated action makes `V` a module over the unitization `A ⊕ H(G, A)`
  (`TauCeti.HaarMeasureWithValues.heckeModule`), which is nondegenerate
  (`TauCeti.HaarMeasureWithValues.isNondegenerate_heckeModule`), and intertwining maps commute
  with the integrated action, giving a functor `SmoothRep A G ⥤ NondegMod A H(G, A)`
  (`TauCeti.HaarMeasureWithValues.heckeModuleFunctor`).

## Main definitions

* `TauCeti.HaarMeasureWithValues.integratedActionAlgHom μ ρ`: the integrated action extended to
  a unital `A`-algebra map `A ⊕ H(G, A) → End_A(V)`.
* `TauCeti.HaarMeasureWithValues.heckeModule μ ρ`: `V` as a module over `A ⊕ H(G, A)`.
* `TauCeti.HaarMeasureWithValues.heckeModuleFunctor`: the functor
  `SmoothRep A G ⥤ NondegMod A H(G, A)`.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §2.1, Theorem 2 and Lemma 4, pp. 12–13.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §4.2, Propositions 1–2, pp. 35–37.
-/

public section

open CategoryTheory LocallyConstant Representation

universe w u v

namespace TauCeti

namespace HaarMeasureWithValues

section Action

variable {A G V : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [AddCommMonoid V] [Module A V] (μ : HaarMeasureWithValues A G)
  (ρ : Representation A G V) [ρ.IsSmooth] {U : OpenSubgroup G} {hU : IsCompact (U : Set G)}
  (h : IsUnit (μ (U.toCompactOpens hU)))

/-- The normalized indicator `e_U` acts as the identity on the vectors fixed by `U`. -/
theorem integratedAction_normalizedIndicator_eq_self_of_forall {v : V}
    (hv : ∀ g ∈ U, ρ g v = v) :
    integratedAction μ ρ (HeckeAlgebra.normalizedIndicator μ U hU h).toCompactlySupported v =
      v := by
  rw [HeckeAlgebra.normalizedIndicator_eq_smul, HeckeAlgebra.toCompactlySupported_smul, map_smul,
    LinearMap.smul_apply, integratedAction_compactOpenIndicator μ ρ _ 1
      fun g hg ↦ hv g (OpenSubgroup.mem_toCompactOpens.1 hg)]
  simp [smul_smul]

/-- The vectors `e_U · v` are fixed by `U`. -/
theorem le_stabilizer_integratedAction_normalizedIndicator (v : V) :
    (U : Subgroup G) ≤ ρ.stabilizer
      (integratedAction μ ρ (HeckeAlgebra.normalizedIndicator μ U hU h).toCompactlySupported v) :=
  le_stabilizer_integratedAction μ ρ (fun _ hu ↦
    mem_stabilizer.1 (HeckeAlgebra.le_stabilizer_normalizedIndicator h hu)) v

/-- A vector is fixed by `e_U` exactly when it is fixed by `U`. -/
theorem integratedAction_normalizedIndicator_eq_self_iff {v : V} :
    integratedAction μ ρ (HeckeAlgebra.normalizedIndicator μ U hU h).toCompactlySupported v = v ↔
      ∀ g ∈ U, ρ g v = v := by
  refine ⟨fun hv g hg ↦ ?_, integratedAction_normalizedIndicator_eq_self_of_forall μ ρ h⟩
  rw [← hv]
  exact le_stabilizer_integratedAction_normalizedIndicator μ ρ h v hg

/-- **`V^U = e_U · V`.** The image of the action of `e_U` is the subspace of `U`-fixed
vectors. -/
theorem exists_integratedAction_normalizedIndicator_eq_iff {w : V} :
    (∃ v, integratedAction μ ρ (HeckeAlgebra.normalizedIndicator μ U hU h).toCompactlySupported v =
      w) ↔ ∀ g ∈ U, ρ g w = w := by
  refine ⟨?_, fun hw ↦ ⟨w, integratedAction_normalizedIndicator_eq_self_of_forall μ ρ h hw⟩⟩
  rintro ⟨v, rfl⟩ g hg
  exact le_stabilizer_integratedAction_normalizedIndicator μ ρ h v hg

/-- **Local units act as the identity.** Let `G` have a cofinal family of compact open subgroups of
invertible pro-order in `A`, and let `μ` give a compact open subgroup a unit volume. For an open
subgroup `U`, some element of the Hecke algebra acts as the identity on all vectors fixed by
`U`. -/
theorem exists_forall_integratedAction_eq_self (hG : HasCofinalUnitProOrder A G)
    {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G)) (h₀ : IsUnit (μ (U₀.toCompactOpens hU₀)))
    (U : OpenSubgroup G) : ∃ e : HeckeAlgebra μ, ∀ v, (∀ g ∈ U, ρ g v = v) →
      integratedAction μ ρ e.toCompactlySupported v = v := by
  obtain ⟨K, hKc, hKu, hK⟩ := hG.exists_le U
  exact ⟨_, fun v hv ↦ integratedAction_normalizedIndicator_eq_self_of_forall μ ρ
    (μ.isUnit_apply_toCompactOpens_of_hasUnitProOrder hU₀ h₀ hKc hKu) fun g hg ↦ hv g (hK hg)⟩

/-- The integrated action extended to a unital `A`-algebra map `A ⊕ H(G, A) → End_A(V)` on the
unitization of the Hecke algebra. -/
noncomputable def integratedActionAlgHom :
    Unitization A (HeckeAlgebra μ) →ₐ[A] Module.End A V :=
  Unitization.lift (integratedActionHom μ ρ)

/-- An element `a + f` of the unitization acts by `a • v + f · v`. -/
theorem integratedActionAlgHom_apply (x : Unitization A (HeckeAlgebra μ)) (v : V) :
    integratedActionAlgHom μ ρ x v =
      x.fst • v + integratedAction μ ρ x.snd.toCompactlySupported v := by
  simp [integratedActionAlgHom, Unitization.lift_apply, Module.algebraMap_end_apply]

/-- An element of the Hecke algebra acts on `V` through the integrated action. -/
@[simp]
theorem integratedActionAlgHom_inr (f : HeckeAlgebra μ) (v : V) :
    integratedActionAlgHom μ ρ f v = integratedAction μ ρ f.toCompactlySupported v := by
  simp [integratedActionAlgHom_apply]

/-- Intertwining maps commute with the action of the unitization `A ⊕ H(G, A)`. -/
theorem map_integratedActionAlgHom {W : Type*} [AddCommMonoid W] [Module A W]
    {σ : Representation A G W} [σ.IsSmooth] (φ : ρ.IntertwiningMap σ)
    (x : Unitization A (HeckeAlgebra μ)) (v : V) :
    φ (integratedActionAlgHom μ ρ x v) = integratedActionAlgHom μ σ x (φ v) := by
  rw [integratedActionAlgHom_apply, integratedActionAlgHom_apply, map_add, map_smul,
    map_integratedAction]

end Action

section Module

variable {A : Type u} {G : Type v} [CommRing A] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [T2Space G] (μ : HaarMeasureWithValues A G)
  {V : Type w} [AddCommGroup V] [Module A V] (ρ : Representation A G V) [ρ.IsSmooth]

/-- A smooth representation `V` as a module over the unitization `A ⊕ H(G, A)` of the Hecke
algebra, through the integrated action `f · v = ∫ f(g) ρ(g) v dμ(g)`. -/
@[expose] noncomputable def heckeModule : ModuleCat.{w} (Unitization A (HeckeAlgebra μ)) :=
  letI := Module.compHom V (integratedActionAlgHom μ ρ).toRingHom
  ModuleCat.of _ V

/-- The underlying type of `heckeModule μ ρ` is `V`. -/
theorem heckeModule_carrier : (heckeModule μ ρ : Type w) = V :=
  rfl

/-- The action of `A ⊕ H(G, A)` on `heckeModule μ ρ` is `integratedActionAlgHom μ ρ`. -/
@[simp]
theorem heckeModule_smul (x : Unitization A (HeckeAlgebra μ)) (v : heckeModule μ ρ) :
    x • v = (integratedActionAlgHom μ ρ x (v : V) : heckeModule μ ρ) :=
  rfl

open scoped ModuleCat.Algebra in
/-- Restriction of scalars on the integrated module recovers the original coefficient action. -/
theorem heckeModule_coeff_smul (c : A) (v : heckeModule μ ρ) :
    c • v = (LinearMap.lsmul A V c (v : V) : heckeModule μ ρ) := by
  rw [← IsScalarTower.algebraMap_smul (A := Unitization A (HeckeAlgebra μ)) c v,
    heckeModule_smul]
  rw [(integratedActionAlgHom μ ρ).commutes]
  exact Module.algebraMap_end_apply A A V c (v : V)

/-- **Smooth representations are nondegenerate Hecke modules.** If `G` has a cofinal family of
compact open subgroups of invertible pro-order in `A` and `μ` gives a compact open subgroup a unit
volume, then every vector `v` of a smooth representation is `e_U · v` for a small compact open
subgroup `U`, so `H(G, A) · V = V`. -/
theorem isNondegenerate_heckeModule (hG : HasCofinalUnitProOrder A G) {U₀ : OpenSubgroup G}
    (hU₀ : IsCompact (U₀ : Set G)) (h₀ : IsUnit (μ (U₀.toCompactOpens hU₀))) :
    IsNondegenerate A (HeckeAlgebra μ) (heckeModule μ ρ) := by
  rw [isNondegenerate_iff_nondegeneratePart_eq_top, eq_top_iff]
  -- The carrier of `heckeModule μ ρ` is `V` by definition (`heckeModule_carrier`), so its
  -- elements are introduced as vectors of `V` and viewed back in the module with `show`.
  intro (v : V) _
  obtain ⟨e, he⟩ := exists_forall_integratedAction_eq_self μ ρ hG hU₀ h₀
    ⟨ρ.stabilizer v, IsSmooth.isOpen_stabilizer v⟩
  have hv : (e : Unitization A (HeckeAlgebra μ)) • (show heckeModule μ ρ from v) = v := by
    rw [heckeModule_smul, integratedActionAlgHom_inr]
    exact he v fun g hg ↦ mem_stabilizer.1 hg
  rw [← hv]
  exact inr_smul_mem_nondegeneratePart _ _

/-- An intertwining map of smooth representations as a morphism of modules over
`A ⊕ H(G, A)`. -/
@[expose] noncomputable def heckeModuleMap {W : Type w} [AddCommGroup W] [Module A W]
    {σ : Representation A G W} [σ.IsSmooth] (φ : ρ.IntertwiningMap σ) :
    heckeModule μ ρ ⟶ heckeModule μ σ :=
  ModuleCat.ofHom (X := heckeModule μ ρ) (Y := heckeModule μ σ)
    -- The carriers of `heckeModule μ ρ` and `heckeModule μ σ` are `V` and `W`, and their
    -- `Module.compHom` actions are `integratedActionAlgHom` by definition (`heckeModule_carrier`,
    -- `heckeModule_smul`), so `map_smul'` is `map_integratedActionAlgHom` up to unfolding.
    -- Rewriting with `heckeModule_smul` is not possible here: the goal Lean builds for
    -- `map_smul'` already mixes the two views and is not type-correct at instance transparency.
    { toFun := fun v ↦ (φ (v : V) : W)
      map_add' := fun v₁ v₂ ↦ map_add φ (v₁ : V) v₂
      map_smul' := fun x v ↦ map_integratedActionAlgHom μ ρ φ x v }

/-- `heckeModuleMap μ ρ φ` is `φ` on underlying vectors. -/
@[simp]
theorem heckeModuleMap_apply {W : Type w} [AddCommGroup W] [Module A W]
    {σ : Representation A G W} [σ.IsSmooth] (φ : ρ.IntertwiningMap σ) (v : heckeModule μ ρ) :
    (heckeModuleMap μ ρ φ).hom v = (φ (v : V) : heckeModule μ σ) :=
  rfl

/-- The functor `SmoothRep A G ⥤ NondegMod A H(G, A)` sending a smooth representation to its
underlying module with the integrated action of the Hecke algebra
`f · v = ∫ f(g) ρ(g) v dμ(g)`. -/
@[expose] noncomputable def heckeModuleFunctor (hG : HasCofinalUnitProOrder A G)
    {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G)) (h₀ : IsUnit (μ (U₀.toCompactOpens hU₀))) :
    SmoothRep.{w} A G ⥤ NondegMod.{w} A (HeckeAlgebra μ) where
  obj V := ⟨heckeModule μ V.obj.ρ,
    (nondegenerateModuleProperty_iff _).2 (isNondegenerate_heckeModule μ V.obj.ρ hG hU₀ h₀)⟩
  map f := ObjectProperty.homMk (heckeModuleMap μ _ f.hom.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The module underlying `heckeModuleFunctor` at a smooth representation `V` is
`heckeModule μ V.obj.ρ`. -/
@[simp]
theorem heckeModuleFunctor_obj_obj (hG : HasCofinalUnitProOrder A G) {U₀ : OpenSubgroup G}
    (hU₀ : IsCompact (U₀ : Set G)) (h₀ : IsUnit (μ (U₀.toCompactOpens hU₀)))
    (V : SmoothRep.{w} A G) :
    ((heckeModuleFunctor μ hG hU₀ h₀).obj V).obj = heckeModule μ V.obj.ρ :=
  rfl

/-- The module map underlying `heckeModuleFunctor` at an intertwining map `f` is
`heckeModuleMap μ _ f.hom.hom`. -/
@[simp]
theorem heckeModuleFunctor_map_hom (hG : HasCofinalUnitProOrder A G) {U₀ : OpenSubgroup G}
    (hU₀ : IsCompact (U₀ : Set G)) (h₀ : IsUnit (μ (U₀.toCompactOpens hU₀)))
    {V W : SmoothRep.{w} A G} (f : V ⟶ W) :
    ((heckeModuleFunctor μ hG hU₀ h₀).map f).hom = heckeModuleMap μ _ f.hom.hom :=
  rfl

open scoped ModuleCat.Algebra in
instance linear_heckeModuleFunctor (hG : HasCofinalUnitProOrder A G) {U₀ : OpenSubgroup G}
    (hU₀ : IsCompact (U₀ : Set G)) (h₀ : IsUnit (μ (U₀.toCompactOpens hU₀))) :
    (heckeModuleFunctor μ hG hU₀ h₀ : SmoothRep.{w} A G ⥤ _).Linear A where
  map_smul {X Y} f c := by
    have h : (c • f).hom = c • f.hom := (SmoothRep.ι A G).map_smul c f
    have h' : (c • (heckeModuleFunctor μ hG hU₀ h₀).map f).hom =
        c • ((heckeModuleFunctor μ hG hU₀ h₀).map f).hom :=
      (nondegenerateModuleProperty A (HeckeAlgebra μ)).ι.map_smul c _
    ext v
    simp only [h', heckeModuleFunctor_map_hom, h, Rep.smul_hom]
    let m : heckeModule μ X.obj.ρ := v
    -- The rewritten maps have domain `heckeModule μ X.obj.ρ`, which is definitionally
    -- the object of `heckeModuleFunctor` at `X`. Present the argument on that domain.
    change (heckeModuleMap μ X.obj.ρ (c • f.hom.hom)).hom m =
      (c • heckeModuleMap μ X.obj.ρ f.hom.hom).hom m
    rw [ModuleCat.hom_smul, LinearMap.smul_apply, heckeModuleMap_apply, heckeModuleMap_apply]
    rw [Representation.IntertwiningMap.smul_apply X.obj.ρ Y.obj.ρ c f.hom.hom (m : X.obj)]
    exact (heckeModule_coeff_smul μ Y.obj.ρ c _).symm

end Module

end HaarMeasureWithValues

end TauCeti
