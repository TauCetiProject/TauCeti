/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.LocallyConstant.OfModule
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Sheaves on a locally profinite set as smooth and complete modules

Let `X` be a Hausdorff space whose compact open subsets form a basis (a locally profinite set)
and `R` a commutative ring. The global sections `F(X)` of a sheaf `F` of `R`-modules on `X` form a
complete module over `C(X, R) = LocallyConstant X R`
(`TopCat.Sheaf.globalSectionsToCompleteModules`), and a `C(X, R)`-module `M` gives a sheaf `F_M`
with `F_M(W) = 1_W·M` for compact open `W` (`TauCeti.compactOpensSheaf`). This file proves that
these constructions are inverse to each other.

The key step is that every sheaf is recovered from its global sections: `F ≅ F_{F(X)}`
(`TopCat.Sheaf.isoCompactOpensSheaf`). A section `s` of `F` over an open `U` goes to the family
of global sections indexed by the compact opens `W ⊆ U` whose coordinate at `W` is the extension
by zero of `s|_W` (`TopCat.Sheaf.extendByZero`), the unique global section that restricts to
`s|_W` on `W` and is fixed by `1_W`. Since `F` is a sheaf and the compact opens inside `U` cover
`U`, this is a bijection.

Combined with the identification `F_M(X) ≅ M^c` of the global sections of `F_M` with the complete
part, this gives the equivalence between sheaves of `R`-modules and complete `C(X, R)`-modules
(`TauCeti.sheafCompleteModulesEquivalence`). Composing with the equivalence between smooth and
complete modules gives the equivalence with smooth modules
(`TauCeti.sheafSmoothModulesEquivalence`): a sheaf goes to the smooth part of its global sections,
the global sections fixed by `1_W` for some compact open `W`, which are its compactly supported
sections, and a smooth module `M` goes back to `F_M`. Along the way, `F_M` depends only on the
complete part of `M` (`TauCeti.compactOpensSheafIsoCompletePart`).

## Main definitions

* `TopCat.Sheaf.extendByZero F hU`: extension by zero from a clopen `U`, inverse to restriction
  on the global sections fixed by `1_U`.
* `TopCat.Sheaf.compactOpensSectionsEquiv F U`: the sections of `F` over `U` are the compatible
  families of global sections over the compact opens inside `U`.
* `TopCat.Sheaf.isoCompactOpensSheaf F`: the isomorphism `F ≅ F_{F(X)}`.
* `TauCeti.compactOpensSheafIsoCompletePart`: the isomorphism `F_M ≅ F_{M^c}`.
* `TauCeti.sheafCompleteModulesEquivalence X R`: sheaves of `R`-modules on `X` are equivalent to
  complete `C(X, R)`-modules, through `F ↦ F(X)` and `M ↦ F_M`.
* `TauCeti.sheafSmoothModulesEquivalence X R`: sheaves of `R`-modules on `X` are equivalent to
  smooth `C(X, R)`-modules, through `F ↦ F(X)^s` and `M ↦ F_M`.

## References

* David Hansen, Tasho Kaletha and Jared Weinstein, *On the Kottwitz conjecture for local shtuka
  spaces*, Forum of Mathematics, Pi 10 (2022), Appendix B.2, Lemma B.2.5 (smooth and complete
  `C(S, Λ)`-modules are equivalent to sheaves of modules over the sheaf of locally constant
  functions, with inverse `M ↦ F_M`).
-/

public section

open CategoryTheory Opposite TopologicalSpace

universe u

noncomputable section

namespace TopCat.Sheaf

variable {X : TopCat.{u}} {R : Type u} [CommRing R] (F : X.Sheaf (ModuleCat.{u} R))

/-! ### Extension by zero from a clopen -/

/-- Extension by zero from a clopen `U`: the global section that restricts to `s` on `U` and is
fixed by `1_U` (`TopCat.Sheaf.eq_extendByZero_iff`), so that it vanishes off `U`. -/
def extendByZero {U : Opens X} (hU : IsClosed (U : Set X)) :
    F.sectionsLocallyConstantModule U →ₗ[LocallyConstant X R]
      F.sectionsLocallyConstantModule ⊤ :=
  Submodule.subtype _ ∘ₗ (F.charFnRangeEquivSections hU).symm.toLinearMap

/-- Extension by zero followed by restriction is the identity. -/
@[simp]
theorem restrict_extendByZero {U : Opens X} (hU : IsClosed (U : Set X))
    (s : F.sectionsLocallyConstantModule U) :
    F.restrictLocallyConstantSections (homOfLE le_top) (F.extendByZero hU s) = s :=
  (F.charFnRangeEquivSections_apply hU _).symm.trans
    ((F.charFnRangeEquivSections hU).apply_symm_apply s)

/-- An extension by zero from `U` is fixed by `1_U`. -/
@[simp]
theorem charFn_smul_extendByZero {U : Opens X} (hU : IsClosed (U : Set X))
    (s : F.sectionsLocallyConstantModule U) :
    LocallyConstant.charFn R ⟨hU, U.isOpen⟩ • F.extendByZero hU s = F.extendByZero hU s := by
  obtain ⟨t, ht⟩ := ((F.charFnRangeEquivSections hU).symm s).property
  simp only [extendByZero, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    Submodule.subtype_apply, ← ht, LinearMap.lsmul_apply, smul_smul,
    (LocallyConstant.isIdempotentElem_charFn R ⟨hU, U.isOpen⟩).eq]

/-- The extension by zero of `s` is the global section that is fixed by `1_U` and restricts to
`s` on `U`. -/
theorem eq_extendByZero_iff {U : Opens X} (hU : IsClosed (U : Set X))
    (s : F.sectionsLocallyConstantModule U) (t : F.sectionsLocallyConstantModule ⊤) :
    t = F.extendByZero hU s ↔ LocallyConstant.charFn R ⟨hU, U.isOpen⟩ • t = t ∧
      F.restrictLocallyConstantSections (homOfLE le_top) t = s := by
  refine ⟨?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨F.charFn_smul_extendByZero hU s, F.restrict_extendByZero hU s⟩
  · have ht : (⟨t, t, h₁⟩ : LinearMap.range _) = (F.charFnRangeEquivSections hU).symm s :=
      (F.charFnRangeEquivSections hU).eq_symm_apply.2
        ((F.charFnRangeEquivSections_apply hU _).trans h₂)
    exact congrArg Subtype.val ht

/-- Extension by zero commutes with morphisms of sheaves. -/
theorem hom_app_extendByZero {G : X.Sheaf (ModuleCat.{u} R)} (φ : F ⟶ G) {U : Opens X}
    (hU : IsClosed (U : Set X)) (s : F.sectionsLocallyConstantModule U) :
    φ.hom.app (op ⊤) (F.extendByZero hU s) = G.extendByZero hU (φ.hom.app (op U) s) := by
  refine (G.eq_extendByZero_iff hU _ _).2 ⟨?_, ?_⟩
  · exact (map_smul ((globalSectionsLocallyConstant X R).map φ).hom _ _).symm.trans
      (congrArg _ (F.charFn_smul_extendByZero hU s))
  · rw [restrictLocallyConstantSections_apply, ← ConcreteCategory.comp_apply,
      ← φ.hom.naturality, ConcreteCategory.comp_apply]
    exact congrArg _ ((F.restrictLocallyConstantSections_apply _ _).symm.trans
      (F.restrict_extendByZero hU s))

variable [T2Space X]

/-- Extension by zero from a compact open `W` is fixed by `1_W`. -/
private theorem compactOpens_charFn_smul_extendByZero (W : CompactOpens X)
    (s : F.sectionsLocallyConstantModule W.toOpens) :
    W.charFn R • F.extendByZero W.isClosed_toOpens s = F.extendByZero W.isClosed_toOpens s := by
  rw [CompactOpens.charFn_def]
  exact F.charFn_smul_extendByZero _ s

/-- `TopCat.Sheaf.eq_extendByZero_iff` for a compact open `W`, with `1_W = W.charFn R`. -/
private theorem compactOpens_eq_extendByZero_iff (W : CompactOpens X)
    (s : F.sectionsLocallyConstantModule W.toOpens) (t : F.sectionsLocallyConstantModule ⊤) :
    t = F.extendByZero W.isClosed_toOpens s ↔ W.charFn R • t = t ∧
      F.restrictLocallyConstantSections (homOfLE le_top) t = s := by
  rw [CompactOpens.charFn_def]
  exact F.eq_extendByZero_iff _ s t

/-! ### Sections as compatible families of global sections -/

/-- A section `s` of `F` over `U` as a compatible family of global sections over the compact opens
`W ⊆ U`: the coordinate at `W` is the extension by zero of `s|_W`. This identifies the sections
of `F` over `U` with those of the sheaf `F_{F(X)}` attached to the global sections
(`TopCat.Sheaf.compactOpensSectionsEquiv`). -/
def toCompactOpensSections (U : Opens X) :
    F.sectionsLocallyConstantModule U →ₗ[LocallyConstant X R]
      TauCeti.compactOpensSections X R (F.sectionsLocallyConstantModule ⊤) U :=
  LinearMap.codRestrict _ (LinearMap.pi fun W ↦ F.extendByZero W.val.isClosed_toOpens ∘ₗ
    F.restrictLocallyConstantSections (homOfLE (CompactOpens.toOpens_le_iff.2 W.property)))
    fun s ↦ TauCeti.mem_compactOpensSections_iff.2 fun W V ↦ by
    simp only [LinearMap.pi_apply, LinearMap.comp_apply]
    refine (F.compactOpens_eq_extendByZero_iff (W.val ⊓ V) _ _).2 ⟨?_, ?_⟩
    · rw [smul_smul, CompactOpens.charFn_inf, mul_assoc,
        (CompactOpens.isIdempotentElem_charFn R V).eq, mul_comm (W.val.charFn R), mul_smul,
        compactOpens_charFn_smul_extendByZero]
    · -- Over `W ⊓ V ⊆ V` the factor `1_V` is invisible, and `W ⊓ V ⊆ W`.
      rw [CompactOpens.charFn_def]
      exact (F.restrictLocallyConstantSections_charFn_smul V.toClopens.isClopen
        (CompactOpens.toOpens_mono (inf_le_right (a := W.val))) _).trans
        ((F.restrictLocallyConstantSections_restrictLocallyConstantSections
          (homOfLE (CompactOpens.toOpens_mono inf_le_left)) (homOfLE le_top) _).symm.trans
          ((congrArg _ (F.restrict_extendByZero _ _)).trans
            (F.restrictLocallyConstantSections_restrictLocallyConstantSections _ _ _)))

@[simp]
theorem toCompactOpensSections_apply (U : Opens X) (s : F.sectionsLocallyConstantModule U)
    (W : {W : CompactOpens X // (W : Set X) ⊆ U}) :
    (F.toCompactOpensSections U s).val W = F.extendByZero W.val.isClosed_toOpens
      (F.restrictLocallyConstantSections
        (homOfLE (CompactOpens.toOpens_le_iff.2 W.property)) s) :=
  (rfl)

/-- The families attached to sections are compatible with restriction of sections. -/
theorem toCompactOpensSections_restrict {U V : Opens X} (i : V ⟶ U)
    (s : F.sectionsLocallyConstantModule U) :
    F.toCompactOpensSections V (F.restrictLocallyConstantSections i s) =
      TauCeti.compactOpensSections.restrict i.le (F.toCompactOpensSections U s) :=
  TauCeti.compactOpensSections.ext fun W ↦ by
    rw [toCompactOpensSections_apply, TauCeti.compactOpensSections.restrict_apply,
      toCompactOpensSections_apply]
    exact congrArg _ (F.restrictLocallyConstantSections_restrictLocallyConstantSections _ _ _)

/-- The coordinates of the families attached to sections are natural in the sheaf. -/
private theorem toCompactOpensSections_hom_app_apply {G : X.Sheaf (ModuleCat.{u} R)}
    (φ : F ⟶ G) (U : Opens X) (s : F.sectionsLocallyConstantModule U)
    (W : {W : CompactOpens X // (W : Set X) ⊆ U}) :
    (G.toCompactOpensSections U (φ.hom.app (op U) s)).val W =
      φ.hom.app (op ⊤) ((F.toCompactOpensSections U s).val W) := by
  rw [toCompactOpensSections_apply, toCompactOpensSections_apply, hom_app_extendByZero,
    restrictLocallyConstantSections_apply, restrictLocallyConstantSections_apply,
    ← ConcreteCategory.comp_apply, ← φ.hom.naturality, ConcreteCategory.comp_apply]

/-- The families attached to sections are natural in the sheaf. -/
theorem toCompactOpensSections_hom_app {G : X.Sheaf (ModuleCat.{u} R)} (φ : F ⟶ G)
    (U : Opens X) (s : F.sectionsLocallyConstantModule U) :
    G.toCompactOpensSections U (φ.hom.app (op U) s) =
      TauCeti.compactOpensSections.map U ((globalSectionsLocallyConstant X R).map φ).hom
        (F.toCompactOpensSections U s) :=
  TauCeti.compactOpensSections.ext fun W ↦ (F.toCompactOpensSections_hom_app_apply φ U s W).trans
    (TauCeti.compactOpensSections.map_apply ((globalSectionsLocallyConstant X R).map φ).hom
      (F.toCompactOpensSections U s) W).symm

variable [PrespectralSpace X]

/-- A section is determined by its family of extensions by zero. -/
theorem injective_toCompactOpensSections (U : Opens X) :
    Function.Injective (F.toCompactOpensSections U) := by
  intro s t h
  refine F.eq_of_locally_eq' (fun W : {W : CompactOpens X // (W : Set X) ⊆ U} ↦ W.val.toOpens) U
    (fun W ↦ homOfLE (CompactOpens.toOpens_le_iff.2 W.property)) (CompactOpens.le_iSup_toOpens U)
    s t fun W ↦ ?_
  have hW := congrArg
    (fun x : TauCeti.compactOpensSections X R (F.sectionsLocallyConstantModule ⊤) U ↦
      F.restrictLocallyConstantSections (homOfLE (le_top : W.val.toOpens ≤ ⊤)) (x.val W)) h
  rwa [toCompactOpensSections_apply, toCompactOpensSections_apply, restrict_extendByZero,
    restrict_extendByZero, restrictLocallyConstantSections_apply,
    restrictLocallyConstantSections_apply] at hW

/-- Every compatible family of global sections over the compact opens inside `U` comes from a
section over `U`. -/
theorem surjective_toCompactOpensSections (U : Opens X) :
    Function.Surjective (F.toCompactOpensSections U) := by
  intro x
  let t (W : {W : CompactOpens X // (W : Set X) ⊆ U}) :
      F.sectionsLocallyConstantModule W.val.toOpens :=
    F.restrictLocallyConstantSections (homOfLE le_top) (x.val W)
  -- Over `V ⊆ W`, the restriction of `x W` is that of `1_V • x W = x V`.
  have ht {V W : {W : CompactOpens X // (W : Set X) ⊆ U}} (h : V.val ≤ W.val) :
      F.presheaf.map (homOfLE (CompactOpens.toOpens_mono h)).op (t W) = t V := by
    refine (F.restrictLocallyConstantSections_apply _ _).symm.trans
      ((F.restrictLocallyConstantSections_restrictLocallyConstantSections _ _ _).trans
        ((F.restrictLocallyConstantSections_charFn_smul V.val.toClopens.isClopen subset_rfl
          _).symm.trans (congrArg _ ?_)))
    rw [← CompactOpens.charFn_def]
    exact TauCeti.compactOpensSections.charFn_smul_apply_of_le x h
  obtain ⟨s, hs, -⟩ := F.existsUnique_gluing' (fun W ↦ W.val.toOpens) U
    (fun W ↦ homOfLE (CompactOpens.toOpens_le_iff.2 W.property))
    (CompactOpens.le_iSup_toOpens U) t <| Presheaf.isCompatible_of_forall_exists_map_eq fun V W ↦
      ⟨(V.val ⊔ W.val).toOpens, t ⟨V.val ⊔ W.val, Set.union_subset V.property W.property⟩,
        CompactOpens.toOpens_mono le_sup_left, CompactOpens.toOpens_mono le_sup_right,
        ht (V := V) (W := ⟨_, _⟩) le_sup_left, ht (V := W) (W := ⟨_, _⟩) le_sup_right⟩
  refine ⟨s, TauCeti.compactOpensSections.ext fun W ↦ ?_⟩
  rw [toCompactOpensSections_apply]
  exact ((F.compactOpens_eq_extendByZero_iff W.val _ _).2
    ⟨TauCeti.compactOpensSections.charFn_smul_apply_self x W,
      (hs W).symm.trans (F.restrictLocallyConstantSections_apply _ s).symm⟩).symm

/-- The sections of `F` over `U` are the compatible families of global sections over the compact
opens inside `U`, that is, the sections over `U` of the sheaf `F_{F(X)}` attached to the global
sections. A section goes to the family of extensions by zero of its restrictions. -/
def compactOpensSectionsEquiv (U : Opens X) :
    F.sectionsLocallyConstantModule U ≃ₗ[LocallyConstant X R]
      TauCeti.compactOpensSections X R (F.sectionsLocallyConstantModule ⊤) U :=
  LinearEquiv.ofBijective (F.toCompactOpensSections U)
    ⟨F.injective_toCompactOpensSections U, F.surjective_toCompactOpensSections U⟩

@[simp]
theorem compactOpensSectionsEquiv_apply (U : Opens X) (s : F.sectionsLocallyConstantModule U) :
    F.compactOpensSectionsEquiv U s = F.toCompactOpensSections U s :=
  (rfl)

/-- The identification of sections with compatible families of global sections is `R`-linear, for
the `R`-module structure of the sections of `F_{F(X)}` given by the constant functions. -/
private def sectionsLinearEquiv (U : Opens X) :
    F.presheaf.obj (op U) ≃ₗ[R]
      (TauCeti.compactOpensSheaf X R (F.sectionsLocallyConstantModule ⊤)).presheaf.obj
        (op U) where
  toFun := F.toCompactOpensSections U
  invFun := (F.compactOpensSectionsEquiv U).symm
  map_add' := map_add _
  map_smul' r s := (congrArg _ (F.sectionsLocallyConstantModule_const_smul r s).symm).trans
    (((F.toCompactOpensSections U).map_smul _ s).trans
      (TauCeti.compactOpensSheaf_smul_eq_const_smul X R _ r _).symm)
  left_inv := (F.compactOpensSectionsEquiv U).left_inv
  right_inv := (F.compactOpensSectionsEquiv U).right_inv

/-- Every sheaf of `R`-modules is the sheaf attached to its global sections: `F ≅ F_{F(X)}`.
Over an open `U`, a section goes to the family of extensions by zero of its restrictions to the
compact opens inside `U`. -/
def isoCompactOpensSheaf :
    F ≅ TauCeti.compactOpensSheaf X R (F.sectionsLocallyConstantModule ⊤) :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso <| NatIso.ofComponents
    (fun U ↦ (F.sectionsLinearEquiv U.unop).toModuleIso) fun i ↦ by
      ext s
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom,
        ModuleCat.hom_ofHom]
      exact (congrArg (F.sectionsLinearEquiv _)
        (F.restrictLocallyConstantSections_apply i.unop s).symm).trans
        ((F.toCompactOpensSections_restrict i.unop s).trans
          (TauCeti.compactOpensSheaf_presheaf_map_apply X R _ i _).symm)

@[simp]
theorem isoCompactOpensSheaf_hom_hom_app_apply (U : (Opens X)ᵒᵖ)
    (s : F.sectionsLocallyConstantModule U.unop) :
    F.isoCompactOpensSheaf.hom.hom.app U s = F.toCompactOpensSections U.unop s :=
  (rfl)

@[simp]
theorem isoCompactOpensSheaf_inv_hom_app_apply (U : (Opens X)ᵒᵖ)
    (x : TauCeti.compactOpensSections X R (F.sectionsLocallyConstantModule ⊤) U.unop) :
    F.isoCompactOpensSheaf.inv.hom.app U x = (F.compactOpensSectionsEquiv U.unop).symm x :=
  (rfl)

end TopCat.Sheaf

namespace TauCeti

variable {X : TopCat.{u}} [T2Space X]

/-! ### The sheaf of a module depends only on its complete part -/

section CompletePart

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module (LocallyConstant X R) M]

/-- Applying `M → M^c` coordinatewise identifies compatible families of vectors of `M` with those
of `M^c`: a family of `M^c` is determined by the `W`-th coordinates of its members. -/
theorem bijective_compactOpensSections_map_toCompletePart (U : Opens X) :
    Function.Bijective (compactOpensSections.map U (toCompletePart X R M)) := by
  refine ⟨fun x y h ↦ compactOpensSections.ext fun W ↦ ?_, fun y ↦ ?_⟩
  · have hW := congrArg (fun z ↦ (z.val W : completePart X R M).val W.val) h
    simp only [compactOpensSections.map_apply, toCompletePart_apply_coe,
      compactOpensSections.charFn_smul_apply_self] at hW
    exact hW
  · refine ⟨⟨fun W ↦ (y.val W : completePart X R M).val W.val,
      mem_compactOpensSections_iff.2 fun W V ↦ ?_⟩, compactOpensSections.ext fun W ↦ ?_⟩
    · -- Both sides are the coordinate of `y W` at `W ⊓ V`.
      rw [mem_completePart_iff.1 (y.val W).property W.val V,
        ← mem_compactOpensSections_iff.1 y.property W V, Submodule.coe_smul, Pi.smul_apply,
        mem_completePart_iff.1 (y.val W).property, inf_assoc, inf_idem]
    · rw [compactOpensSections.map_apply]
      exact (eq_toCompletePart_of_charFn_smul_eq
        (compactOpensSections.charFn_smul_apply_self y W)).symm

/-- Applying `M → M^c` coordinatewise is natural in `M`. -/
theorem compactOpensSections_map_toCompletePart_map {N : Type*} [AddCommGroup N]
    [Module (LocallyConstant X R) N] {U : Opens X} (f : M →ₗ[LocallyConstant X R] N)
    (x : compactOpensSections X R M U) :
    compactOpensSections.map U (toCompletePart X R N) (compactOpensSections.map U f x) =
      compactOpensSections.map U (completePartMap X R f)
        (compactOpensSections.map U (toCompletePart X R M) x) := by
  rw [← LinearMap.comp_apply, ← compactOpensSections.map_comp,
    ← completePartMap_comp_toCompletePart, compactOpensSections.map_comp, LinearMap.comp_apply]

end CompletePart

section Sheaf

variable [PrespectralSpace X] {R : Type u} [CommRing R]

/-- The sheaf `F_M` depends only on the complete part of `M`: applying `M → M^c` coordinatewise
gives `F_M ≅ F_{M^c}`. -/
def compactOpensSheafIsoCompletePart (M : Type u) [AddCommGroup M]
    [Module (LocallyConstant X R) M] :
    compactOpensSheaf X R M ≅ compactOpensSheaf X R (completePart X R M) :=
  (sheafCompose (Opens.grothendieckTopology X) (ModuleCat.restrictScalars.{u}
    (LocallyConstant.constRingHom : R →+* LocallyConstant X R))).mapIso <|
    (fullyFaithfulSheafToPresheaf _ _).preimageIso
      (X := ⟨compactOpensPresheaf X R M, isSheaf_compactOpensPresheaf X R M⟩)
      (Y := ⟨compactOpensPresheaf X R (completePart X R M),
        isSheaf_compactOpensPresheaf X R _⟩) <|
    NatIso.ofComponents (fun U ↦ (LinearEquiv.ofBijective _
      (bijective_compactOpensSections_map_toCompletePart (R := R) (M := M) U.unop)).toModuleIso)
      fun i ↦ by
        ext x
        exact (compactOpensSections.restrict_map i.unop.le _ x).symm

@[simp]
theorem compactOpensSheafIsoCompletePart_hom_hom_app_apply (M : Type u) [AddCommGroup M]
    [Module (LocallyConstant X R) M] (U : (Opens X)ᵒᵖ) (x : compactOpensSections X R M U.unop) :
    (compactOpensSheafIsoCompletePart M).hom.hom.app U x =
      compactOpensSections.map U.unop (toCompletePart X R M) x :=
  (rfl)

variable (X R)

/-- The isomorphisms `F_M ≅ F_{M^c}` are natural in `M`. -/
def compactOpensSheafFunctorIsoCompletePart :
    compactOpensSheafFunctor X R ≅
      completePartFunctor.{u, u} X R ⋙ compactOpensSheafFunctor X R :=
  NatIso.ofComponents (fun M ↦ compactOpensSheafIsoCompletePart M) fun {M N} f ↦ by
    ext U x
    exact compactOpensSections_map_toCompletePart_map f.hom x

/-- Every sheaf of `R`-modules is the sheaf attached to its global sections, naturally in the
sheaf: `F_{F(X)} ≅ F`. -/
def globalSectionsCompCompactOpensSheafFunctorIso :
    TopCat.Sheaf.globalSectionsLocallyConstant X R ⋙ compactOpensSheafFunctor X R ≅ 𝟭 _ :=
  (NatIso.ofComponents (fun F ↦ F.isoCompactOpensSheaf) fun {F G} φ ↦ by
    ext U s
    exact F.toCompactOpensSections_hom_app φ U.unop s).symm

/-- For a complete module `M`, the canonical map `M → M^c` is an isomorphism, naturally in `M`. -/
def completeModulesιCompCompletePartFunctorIso :
    (completeModules X R).ι ⋙ completePartFunctor.{u, u} X R ≅ (completeModules X R).ι :=
  (NatIso.ofComponents (fun M ↦ (LinearEquiv.ofBijective _ M.property).toModuleIso) fun f ↦ by
    ext m
    exact (LinearMap.congr_fun (completePartMap_comp_toCompletePart f.hom.hom) m).symm).symm

/-- For a complete module `M`, the global sections of `F_M` are `M`: `F_M(X) ≅ M^c ≅ M`,
naturally in `M`. -/
def compactOpensSheafCompGlobalSectionsIso :
    (completeModules X R).ι ⋙ compactOpensSheafFunctor X R ⋙
        TopCat.Sheaf.globalSectionsToCompleteModules X R ≅ 𝟭 _ :=
  ((completeModules X R).fullyFaithfulι.whiskeringRight _).preimageIso
    (X := (completeModules X R).ι ⋙ compactOpensSheafFunctor X R ⋙
      TopCat.Sheaf.globalSectionsToCompleteModules X R) (Y := 𝟭 _)
    (Functor.isoWhiskerLeft (completeModules X R).ι
        (compactOpensSheafFunctorCompGlobalSectionsIso X R) ≪≫
      completeModulesιCompCompletePartFunctorIso X R)

/-- Sheaves of `R`-modules on a locally profinite set `X` are equivalent to complete
`C(X, R)`-modules: a sheaf goes to its global sections `F(X)`, and a complete module `M` goes to
the sheaf `F_M` with `F_M(W) = 1_W·M` for compact open `W`. The unit is the isomorphism
`F ≅ F_{F(X)}` of `TopCat.Sheaf.isoCompactOpensSheaf`. The definition is exposed so that its
functors and unit can be read off. -/
@[expose] def sheafCompleteModulesEquivalence :
    X.Sheaf (ModuleCat.{u} R) ≌ (completeModules X R).FullSubcategory :=
  (CategoryTheory.Equivalence.mk ((completeModules X R).ι ⋙ compactOpensSheafFunctor X R)
    (TopCat.Sheaf.globalSectionsToCompleteModules X R)
    (compactOpensSheafCompGlobalSectionsIso X R).symm
    (globalSectionsCompCompactOpensSheafFunctorIso X R)).symm

@[simp]
theorem sheafCompleteModulesEquivalence_functor :
    (sheafCompleteModulesEquivalence X R).functor =
      TopCat.Sheaf.globalSectionsToCompleteModules X R :=
  (rfl)

@[simp]
theorem sheafCompleteModulesEquivalence_inverse :
    (sheafCompleteModulesEquivalence X R).inverse =
      (completeModules X R).ι ⋙ compactOpensSheafFunctor X R :=
  (rfl)

/-- The unit of the equivalence is the isomorphism `F ≅ F_{F(X)}`. -/
@[simp]
theorem sheafCompleteModulesEquivalence_unitIso_app (F : X.Sheaf (ModuleCat.{u} R)) :
    (sheafCompleteModulesEquivalence X R).unitIso.app F = F.isoCompactOpensSheaf :=
  (rfl)

/-- Sheaves of `R`-modules on a locally profinite set `X` are equivalent to smooth
`C(X, R)`-modules: a sheaf goes to the smooth part `F(X)^s` of its global sections, the global
sections fixed by `1_W` for some compact open `W`, that is, its compactly supported sections; a
smooth module `M` goes to the sheaf `F_M` with `F_M(W) = 1_W·M` for compact open `W`. This is the
composite of `TauCeti.sheafCompleteModulesEquivalence` with the equivalence between complete and
smooth modules, whose inverse `M ↦ F_{M^c}` is replaced by the isomorphic functor `M ↦ F_M`. The
definition is exposed so that its functors can be read off. -/
@[expose] def sheafSmoothModulesEquivalence :
    X.Sheaf (ModuleCat.{u} R) ≌ (smoothModules (compactOpenIdeal X R) :
      ObjectProperty (ModuleCat.{u} (LocallyConstant X R))).FullSubcategory :=
  ((sheafCompleteModulesEquivalence X R).trans
    (smoothCompleteEquivalence.{u, u} X R).symm).changeInverse
    (Functor.isoWhiskerLeft (smoothModules (compactOpenIdeal X R)).ι
      (compactOpensSheafFunctorIsoCompletePart X R).symm)

@[simp]
theorem sheafSmoothModulesEquivalence_functor :
    (sheafSmoothModulesEquivalence X R).functor =
      TopCat.Sheaf.globalSectionsToCompleteModules X R ⋙ completeToSmooth.{u, u} X R :=
  (rfl)

@[simp]
theorem sheafSmoothModulesEquivalence_inverse :
    (sheafSmoothModulesEquivalence X R).inverse =
      (smoothModules (compactOpenIdeal X R)).ι ⋙ compactOpensSheafFunctor X R :=
  (rfl)

/-- The smooth module attached to a sheaf is the smooth part of its global sections. -/
theorem sheafSmoothModulesEquivalence_functor_obj_obj (F : X.Sheaf (ModuleCat.{u} R)) :
    ((sheafSmoothModulesEquivalence X R).functor.obj F).obj =
      ModuleCat.of _ (smoothPart (compactOpenIdeal X R) (F.sectionsLocallyConstantModule ⊤)) :=
  (rfl)

end Sheaf

end TauCeti
