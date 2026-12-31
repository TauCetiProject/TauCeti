/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.LocallyConstant.OfModule

/-!
# Sheaves on a locally profinite set as smooth and complete modules

Let `X` be a Hausdorff space whose compact open subsets form a basis (a locally profinite set)
and `R` a commutative ring. The global sections `F(X)` of a sheaf `F` of `R`-modules on `X` form a
complete module over `C(X, R) = LocallyConstant X R`
(`TopCat.Sheaf.globalSectionsToCompleteModules`), and a `C(X, R)`-module `M` gives a sheaf `F_M`
with `F_M(W) = 1_W·M` for compact open `W` (`TauCeti.compactOpensSheaf`). This file proves that
these constructions are mutually inverse on complete modules, and that `F ↦ F(X)^s` and
`M ↦ F_M` are mutually inverse on smooth modules.

The key step is that every sheaf is recovered from its global sections: `F ≅ F_{F(X)}`
(`TopCat.Sheaf.isoCompactOpensSheaf`). A section `s` of `F` over an open `U` goes to the family
of global sections indexed by the compact opens `W ⊆ U` whose coordinate at `W` is the extension
by zero of `s|_W` (`TopCat.Sheaf.extendByZero`, defined in
`TauCeti/Topology/Sheaves/LocallyConstant/GlobalSections.lean`): the unique global section that
restricts to `s|_W` on `W` and is fixed by `1_W`. Since `F` is a sheaf and the compact opens
inside `U` cover `U`, this is a bijection.

Combined with the identification `F_M(X) ≅ M^c` of the global sections of `F_M` with the complete
part, this gives the equivalence between sheaves of `R`-modules and complete `C(X, R)`-modules
(`TauCeti.sheafCompleteModulesEquivalence`). Composing with the equivalence between smooth and
complete modules gives the equivalence with smooth modules
(`TauCeti.sheafSmoothModulesEquivalence`): a sheaf goes to the smooth part of its global sections,
the global sections fixed by `1_W` for some compact open `W`, which are its compactly supported
sections, and a smooth module `M` goes back to `F_M`. For this, `F_M` depends only on the
complete part of `M`: `F_M ≅ F_{F_M(X)} ≅ F_{M^c}`
(`TauCeti.compactOpensSheafFunctorIsoCompletePart`), and this isomorphism is induced by the
canonical map `M → M^c`.

## Main definitions

* `TopCat.Sheaf.compactOpensSectionsEquiv F U`: the sections of `F` over `U` are the compatible
  families of global sections over the compact opens inside `U`.
* `TopCat.Sheaf.isoCompactOpensSheaf F`: the isomorphism `F ≅ F_{F(X)}`.
* `TauCeti.compactOpensSheafFunctorIsoCompletePart X R`: the isomorphism `F_M ≅ F_{M^c}`,
  natural in `M`.
* `TauCeti.compactOpensSheafFunctorCompGlobalSectionsToCompleteModulesIso X R`: the isomorphism
  `F_M(X) ≅ M` for complete `M`, natural in `M`.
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

variable [T2Space X]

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
      rw [CompactOpens.charFn_def, F.restrictLocallyConstantSections_charFn_smul
          V.toClopens.isClopen (CompactOpens.toOpens_mono (inf_le_right (a := W.val))),
        F.restrictLocallyConstantSections_extendByZero_of_le _
          (CompactOpens.toOpens_mono inf_le_left),
        restrictLocallyConstantSections_restrictLocallyConstantSections]
      rfl

@[simp]
theorem toCompactOpensSections_apply (U : Opens X) (s : F.sectionsLocallyConstantModule U)
    (W : {W : CompactOpens X // (W : Set X) ⊆ U}) :
    (F.toCompactOpensSections U s).val W = F.extendByZero W.val.isClosed_toOpens
      (F.restrictLocallyConstantSections
        (homOfLE (CompactOpens.toOpens_le_iff.2 W.property)) s) :=
  (rfl)

/-- The families attached to sections are compatible with restriction of sections. -/
theorem toCompactOpensSections_restrictLocallyConstantSections {U V : Opens X} (i : V ⟶ U)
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
  rwa [toCompactOpensSections_apply, toCompactOpensSections_apply,
    restrictLocallyConstantSections_extendByZero, restrictLocallyConstantSections_extendByZero,
    restrictLocallyConstantSections_apply, restrictLocallyConstantSections_apply] at hW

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
      F.restrictLocallyConstantSections (homOfLE (X := Opens X) h) (t W) = t V := by
    refine (F.restrictLocallyConstantSections_restrictLocallyConstantSections _ _ _).trans
      ((F.restrictLocallyConstantSections_charFn_smul (U := V.val.toOpens)
        V.val.toClopens.isClopen Set.Subset.rfl _).symm.trans (congrArg _ ?_))
    rw [← CompactOpens.charFn_def]
    exact TauCeti.compactOpensSections.charFn_smul_apply_of_le x h
  obtain ⟨s, hs, -⟩ := F.existsUnique_gluing_compactOpens (CompactOpens.le_iSup_toOpens U) t ht
  refine ⟨s, TauCeti.compactOpensSections.ext fun W ↦ ?_⟩
  rw [toCompactOpensSections_apply]
  exact ((F.compactOpens_eq_extendByZero_iff W.val _ _).2
    ⟨TauCeti.compactOpensSections.charFn_smul_apply_self x W, (hs W).symm⟩).symm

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

/-- The section glued from a compatible family restricts on each compact open `W ⊆ U` to the
restriction of the `W`-th member of the family. -/
theorem restrictLocallyConstantSections_compactOpensSectionsEquiv_symm (U : Opens X)
    (x : TauCeti.compactOpensSections X R (F.sectionsLocallyConstantModule ⊤) U)
    (W : {W : CompactOpens X // (W : Set X) ⊆ U}) :
    F.restrictLocallyConstantSections (homOfLE (CompactOpens.toOpens_le_iff.2 W.property))
        ((F.compactOpensSectionsEquiv U).symm x) =
      F.restrictLocallyConstantSections (homOfLE le_top) (x.val W) := by
  conv_rhs => rw [← (F.compactOpensSectionsEquiv U).apply_symm_apply x]
  rw [compactOpensSectionsEquiv_apply, toCompactOpensSections_apply,
    restrictLocallyConstantSections_extendByZero]

/-- The identification of sections with compatible families of global sections is `R`-linear, for
the `R`-module structure of the sections of `F_{F(X)}` given by the constant functions. -/
private def sectionsLinearEquiv (U : Opens X) :
    F.presheaf.obj (op U) ≃ₗ[R]
      (TauCeti.compactOpensSheaf X R (F.sectionsLocallyConstantModule ⊤)).presheaf.obj
        (op U) where
  toFun := F.toCompactOpensSections U
  invFun := (F.compactOpensSectionsEquiv U).symm
  map_add' := map_add _
  -- Intended defeq: `F.sectionsLocallyConstantModule U` and the sections of `F_{F(X)}` have the
  -- same carriers as `F.presheaf.obj (op U)` and the families, and `r` acts on both through the
  -- constant function `r` (`TopCat.Sheaf.const_smul`, `compactOpensSheaf_smul_eq_const_smul`),
  -- so linearity over `C(X, R)` gives `R`-linearity.
  map_smul' r s := (congrArg _ (F.const_smul r s).symm).trans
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
      -- Intended defeq: `sectionsLinearEquiv` acts by `toCompactOpensSections`, and the sheaf
      -- restriction of `F` is `restrictLocallyConstantSections`; the two carriers differ only by
      -- the module structure, so the simp lemmas for either side cannot rewrite the other.
      exact (congrArg (F.sectionsLinearEquiv _)
        (F.restrictLocallyConstantSections_apply i.unop s).symm).trans
        ((F.toCompactOpensSections_restrictLocallyConstantSections i.unop s).trans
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

variable (X : TopCat.{u}) [T2Space X] [PrespectralSpace X] (R : Type u) [CommRing R]

/-- Every sheaf of `R`-modules is the sheaf attached to its global sections, naturally in the
sheaf: `F_{F(X)} ≅ F`. -/
def globalSectionsCompCompactOpensSheafFunctorIso :
    TopCat.Sheaf.globalSectionsLocallyConstant X R ⋙ compactOpensSheafFunctor X R ≅ 𝟭 _ :=
  (NatIso.ofComponents (fun F ↦ F.isoCompactOpensSheaf) fun {F G} φ ↦ by
    ext U s
    -- Intended defeq: both components act by `toCompactOpensSections`, and
    -- `compactOpensSheafFunctor` acts on families by `compactOpensSections.map`, so the square is
    -- `toCompactOpensSections_hom_app` on the native sections of `F`.
    exact F.toCompactOpensSections_hom_app φ U.unop s).symm

@[simp]
theorem globalSectionsCompCompactOpensSheafFunctorIso_hom_app (F : X.Sheaf (ModuleCat.{u} R)) :
    (globalSectionsCompCompactOpensSheafFunctorIso X R).hom.app F = F.isoCompactOpensSheaf.inv :=
  (rfl)

@[simp]
theorem globalSectionsCompCompactOpensSheafFunctorIso_inv_app (F : X.Sheaf (ModuleCat.{u} R)) :
    (globalSectionsCompCompactOpensSheafFunctorIso X R).inv.app F = F.isoCompactOpensSheaf.hom :=
  (rfl)

/-- For any `C(X, R)`-module `M`, a section `x` of `F_M` over `U` and a compact open `W ⊆ U`, the
extension by zero of `x|_W` is the global section of `F_M` with coordinate `1_V • x W` at each
compact open `V`, that is, the image of `x W` under `M → M^c ≅ F_M(X)`. -/
theorem extendByZero_compactOpensSheaf_restrictLocallyConstantSections_apply {M : Type u}
    [AddCommGroup M] [Module (LocallyConstant X R) M] {U : Opens X}
    (x : compactOpensSections X R M U) (W : {W : CompactOpens X // (W : Set X) ⊆ U})
    (V : {V : CompactOpens X // (V : Set X) ⊆ (⊤ : Opens X)}) :
    ((compactOpensSheaf X R M).extendByZero W.val.isClosed_toOpens
        ((compactOpensSheaf X R M).restrictLocallyConstantSections
          (homOfLE (CompactOpens.toOpens_le_iff.2 W.property)) x) :
        compactOpensSections X R M ⊤).val V = V.val.charFn R • x.val W := by
  set g := (globalSectionsCompactOpensSheafIso X R M).inv.hom ∘ₗ toCompletePart X R M
  have hg (m : M) (V : {V : CompactOpens X // (V : Set X) ⊆ (⊤ : Opens X)}) :
      (g m : compactOpensSections X R M ⊤).val V = V.val.charFn R • m :=
    (globalSectionsCompactOpensSheafIso_inv_apply_coe X R M _ V).trans
      (toCompletePart_apply_coe m _)
  suffices h : (compactOpensSheaf X R M).extendByZero W.val.isClosed_toOpens
      ((compactOpensSheaf X R M).restrictLocallyConstantSections
        (homOfLE (CompactOpens.toOpens_le_iff.2 W.property)) x) = g (x.val W) by
    rw [h]
    exact hg _ V
  -- Intended defeq, here and below: the codomain of `g` is `F_M(X)` read through the functor
  -- `globalSectionsLocallyConstant`, whose carrier is `compactOpensSections X R M ⊤` only after
  -- unfolding it, so `rw` cannot see through it.
  refine ((TopCat.Sheaf.compactOpens_eq_extendByZero_iff _ W.val _ _).2 ⟨?_, ?_⟩).symm
  · exact (map_smul g _ _).symm.trans
      (congrArg g (compactOpensSections.charFn_smul_apply_self x W))
  -- Restriction of sections of `F_M` restricts families, so both sides are coordinates at `V`.
  refine (TopCat.Sheaf.restrictLocallyConstantSections_apply (compactOpensSheaf X R M) _
    _).trans (Eq.trans ?_
      (TopCat.Sheaf.restrictLocallyConstantSections_apply (compactOpensSheaf X R M) _ x).symm)
  refine (compactOpensSheaf_presheaf_map_apply X R M _ _).trans
    (Eq.trans ?_ (compactOpensSheaf_presheaf_map_apply X R M _ x).symm)
  refine compactOpensSections.ext fun V ↦ (compactOpensSections.restrict_apply _ _ V).trans
    (Eq.trans ?_ (compactOpensSections.restrict_apply _ x V).symm)
  exact (hg (x.val W) ⟨V.val, Set.subset_univ _⟩).trans
    (compactOpensSections.charFn_smul_apply_of_le x (W := W)
      (V := ⟨V.val, V.property.trans W.property⟩) V.property)

/-- The sheaf `F_M` depends only on the complete part of `M`, naturally in `M`:
`F_M ≅ F_{F_M(X)} ≅ F_{M^c}`, by `TopCat.Sheaf.isoCompactOpensSheaf` and the identification
`F_M(X) ≅ M^c` of `TauCeti.compactOpensSheafFunctorCompGlobalSectionsIso`. It is the map induced
by `M → M^c` (`TauCeti.compactOpensSheafFunctorIsoCompletePart_hom_app`). -/
def compactOpensSheafFunctorIsoCompletePart :
    compactOpensSheafFunctor X R ≅
      completePartFunctor.{u, u} X R ⋙ compactOpensSheafFunctor X R :=
  (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft (compactOpensSheafFunctor X R)
      (globalSectionsCompCompactOpensSheafFunctorIso X R).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
      (compactOpensSheafFunctorCompGlobalSectionsIso X R) (compactOpensSheafFunctor X R)

/-- The isomorphism `F_M ≅ F_{M^c}` as its defining composite `F_M ≅ F_{F_M(X)} ≅ F_{M^c}`;
`TauCeti.compactOpensSheafFunctorIsoCompletePart_hom_app` describes it directly. -/
private theorem compactOpensSheafFunctorIsoCompletePart_hom_app_eq_comp
    (M : ModuleCat.{u} (LocallyConstant X R)) :
    (compactOpensSheafFunctorIsoCompletePart X R).hom.app M =
      ((compactOpensSheafFunctor X R).obj M).isoCompactOpensSheaf.hom ≫
        (compactOpensSheafFunctor X R).map ((globalSectionsCompactOpensSheafIso X R M).hom) := by
  simp only [compactOpensSheafFunctorIsoCompletePart, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Functor.rightUnitor_inv_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, globalSectionsCompCompactOpensSheafFunctorIso_inv_app,
    Functor.associator_inv_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    compactOpensSheafFunctorCompGlobalSectionsIso_hom_app, Category.id_comp]
  -- Intended defeq: the two sides now differ only in the implicit objects of the second map,
  -- written `(compactOpensSheafFunctor X R ⋙ globalSectionsLocallyConstant X R).obj M` and
  -- `(completePartFunctor X R).obj M` on the left but as the global sections of `F_M` and as
  -- `M^c` on the right.
  rfl

/-- The isomorphism `F_M ≅ F_{M^c}` is induced by the canonical map `M → M^c`: it sends a family
`x` to the family `W ↦ (1_V • x W)_V`. -/
@[simp]
theorem compactOpensSheafFunctorIsoCompletePart_hom_app (M : ModuleCat.{u} (LocallyConstant X R)) :
    (compactOpensSheafFunctorIsoCompletePart X R).hom.app M =
      (compactOpensSheafFunctor X R).map (ModuleCat.ofHom (toCompletePart X R M)) := by
  rw [compactOpensSheafFunctorIsoCompletePart_hom_app_eq_comp]
  ext U x
  -- Intended defeq: both sides act on the family `x` coordinatewise, the left by extension by zero
  -- followed by `F_M(X) ≅ M^c`, so the coordinates are those of
  -- `extendByZero_compactOpensSheaf_restrictLocallyConstantSections_apply`.
  refine (compactOpensSheafFunctor_map_hom_app_apply X R _ U
      (((compactOpensSheafFunctor X R).obj M).isoCompactOpensSheaf.hom.hom.app U x)).trans
    (Eq.trans ?_ (compactOpensSheafFunctor_map_hom_app_apply X R _ U x).symm)
  refine compactOpensSections.ext fun W ↦ (compactOpensSections.map_apply _ _ W).trans
    (Eq.trans (completePart.ext fun V ↦ ?_) (compactOpensSections.map_apply _ x W).symm)
  refine (globalSectionsCompactOpensSheafIso_hom_apply_coe X R M _ V).trans
    (Eq.trans ?_ (toCompletePart_apply_coe (x.val W) V).symm)
  exact (congrArg (fun y : compactOpensSections X R
      ((compactOpensSheaf X R M).sectionsLocallyConstantModule ⊤) U.unop ↦
      ((y.val W : (compactOpensSheaf X R M).sectionsLocallyConstantModule ⊤) :
        compactOpensSections X R M ⊤).val ⟨V, Set.subset_univ _⟩)
    (TopCat.Sheaf.isoCompactOpensSheaf_hom_hom_app_apply _ U x)).trans
    ((congrArg (fun z : (compactOpensSheaf X R M).sectionsLocallyConstantModule ⊤ ↦
      (z : compactOpensSections X R M ⊤).val ⟨V, Set.subset_univ _⟩)
      (TopCat.Sheaf.toCompactOpensSections_apply _ U.unop x W)).trans
    (extendByZero_compactOpensSheaf_restrictLocallyConstantSections_apply X R x W
      ⟨V, Set.subset_univ _⟩))

@[simp]
theorem compactOpensSheafFunctorIsoCompletePart_inv_app (M : ModuleCat.{u} (LocallyConstant X R)) :
    (compactOpensSheafFunctorIsoCompletePart X R).inv.app M =
      (compactOpensSheafFunctor X R).map ((globalSectionsCompactOpensSheafIso X R M).inv) ≫
        ((compactOpensSheafFunctor X R).obj M).isoCompactOpensSheaf.inv := by
  simp only [compactOpensSheafFunctorIsoCompletePart, Iso.trans_inv, Iso.symm_inv,
    NatTrans.comp_app, Functor.rightUnitor_hom_app, Functor.isoWhiskerLeft_inv,
    Functor.whiskerLeft_app, globalSectionsCompCompactOpensSheafFunctorIso_hom_app,
    Functor.associator_hom_app, Functor.isoWhiskerRight_inv, Functor.whiskerRight_app,
    compactOpensSheafFunctorCompGlobalSectionsIso_inv_app, Category.comp_id]
  -- Intended defeq: as for `compactOpensSheafFunctorIsoCompletePart_hom_app`.
  rfl

/-- For a complete module `M`, the global sections of `F_M` are `M`: `F_M(X) ≅ M^c ≅ M`,
naturally in `M`. -/
def compactOpensSheafFunctorCompGlobalSectionsToCompleteModulesIso :
    (completeModules X R).ι ⋙ compactOpensSheafFunctor X R ⋙
        TopCat.Sheaf.globalSectionsToCompleteModules X R ≅ 𝟭 _ :=
  ((completeModules X R).fullyFaithfulι.whiskeringRight _).preimageIso
    (X := (completeModules X R).ι ⋙ compactOpensSheafFunctor X R ⋙
      TopCat.Sheaf.globalSectionsToCompleteModules X R) (Y := 𝟭 _)
    (Functor.isoWhiskerLeft (completeModules X R).ι
        (compactOpensSheafFunctorCompGlobalSectionsIso X R) ≪≫
      completeModulesιCompCompletePartFunctorIso.{u, u} X R)

/-- The isomorphism `F_M(X) ≅ M` is `F_M(X) ≅ M^c ≅ M`. -/
theorem compactOpensSheafFunctorCompGlobalSectionsToCompleteModulesIso_hom_app_hom
    (M : (completeModules X R).FullSubcategory) :
    ((compactOpensSheafFunctorCompGlobalSectionsToCompleteModulesIso X R).hom.app M).hom =
      (compactOpensSheafFunctorCompGlobalSectionsIso X R).hom.app M.obj ≫
        (completeModulesιCompCompletePartFunctorIso.{u, u} X R).hom.app M :=
  (rfl)

/-- The isomorphism `M ≅ F_M(X)` is `M ≅ M^c ≅ F_M(X)`. -/
theorem compactOpensSheafFunctorCompGlobalSectionsToCompleteModulesIso_inv_app_hom
    (M : (completeModules X R).FullSubcategory) :
    ((compactOpensSheafFunctorCompGlobalSectionsToCompleteModulesIso X R).inv.app M).hom =
      (completeModulesιCompCompletePartFunctorIso.{u, u} X R).inv.app M ≫
        (compactOpensSheafFunctorCompGlobalSectionsIso X R).inv.app M.obj :=
  (rfl)

/-- The isomorphism `F_M(X) ≅ M` sends a global section of `F_M` to the vector whose image in
`M^c` is the section, read as a point of `M^c` by `TauCeti.globalSectionsCompactOpensSheafIso`. -/
theorem toCompletePart_compactOpensSheafFunctorCompGlobalSectionsToCompleteModulesIso_hom
    (M : (completeModules X R).FullSubcategory) (x : compactOpensSections X R M.obj ⊤) :
    toCompletePart X R M.obj
        (((compactOpensSheafFunctorCompGlobalSectionsToCompleteModulesIso X R).hom.app M).hom x) =
      (globalSectionsCompactOpensSheafIso X R M.obj).hom x := by
  rw [compactOpensSheafFunctorCompGlobalSectionsToCompleteModulesIso_hom_app_hom,
    compactOpensSheafFunctorCompGlobalSectionsIso_hom_app]
  exact toCompletePart_completeModulesιCompCompletePartFunctorIso_hom_app X R M
    ((globalSectionsCompactOpensSheafIso X R M.obj).hom x)

/-- The isomorphism `M ≅ F_M(X)` sends `m` to the global section of `F_M` with coordinate
`1_W • m` at each compact open `W`. -/
theorem compactOpensSheafFunctorCompGlobalSectionsToCompleteModulesIso_inv_app_hom_apply
    (M : (completeModules X R).FullSubcategory) (m : M.obj)
    (W : {W : CompactOpens X // (W : Set X) ⊆ (⊤ : Opens X)}) :
    (((compactOpensSheafFunctorCompGlobalSectionsToCompleteModulesIso X R).inv.app M).hom m :
        compactOpensSections X R M.obj ⊤).val W = W.val.charFn R • m := by
  simp only [compactOpensSheafFunctorCompGlobalSectionsToCompleteModulesIso_inv_app_hom,
    compactOpensSheafFunctorCompGlobalSectionsIso_inv_app,
    completeModulesιCompCompletePartFunctorIso_inv_app]
  exact (globalSectionsCompactOpensSheafIso_inv_apply_coe X R M.obj _ W).trans
    (toCompletePart_apply_coe m W.val)

/-- The triangle identity for `F ↦ F(X)` and `M ↦ F_M` on complete modules: on `F_M`, the
isomorphism `F_M ≅ F_{F_M(X)}` of `TopCat.Sheaf.isoCompactOpensSheaf` is induced by the inverse
`M ≅ F_M(X)` of the counit. -/
theorem isoCompactOpensSheaf_compactOpensSheaf_hom (M : (completeModules X R).FullSubcategory) :
    (compactOpensSheaf X R M.obj).isoCompactOpensSheaf.hom =
      (compactOpensSheafFunctor X R).map
        ((compactOpensSheafFunctorCompGlobalSectionsToCompleteModulesIso X R).inv.app M).hom := by
  -- `M ≅ F_M(X)` is `M → M^c ≅ F_M(X)`, and `F_M → F_{M^c}` induced by `M → M^c` is
  -- `F_M ≅ F_{F_M(X)} ≅ F_{M^c}`.
  rw [compactOpensSheafFunctorCompGlobalSectionsToCompleteModulesIso_inv_app_hom,
    completeModulesιCompCompletePartFunctorIso_inv_app,
    compactOpensSheafFunctorCompGlobalSectionsIso_inv_app]
  refine Eq.trans ?_ ((congrArg
    (· ≫ (compactOpensSheafFunctor X R).map (globalSectionsCompactOpensSheafIso X R M.obj).inv)
    (compactOpensSheafFunctorIsoCompletePart_hom_app X R M.obj)).trans
    ((compactOpensSheafFunctor X R).map_comp _ _).symm)
  rw [compactOpensSheafFunctorIsoCompletePart_hom_app_eq_comp]
  exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((compactOpensSheafFunctor X R).mapIso
    (globalSectionsCompactOpensSheafIso X R M.obj)).hom_inv_id).trans (Category.comp_id _))).symm

/-- Sheaves of `R`-modules on a locally profinite set `X` are equivalent to complete
`C(X, R)`-modules: a sheaf goes to its global sections `F(X)`, and a complete module `M` goes to
the sheaf `F_M` with `F_M(W) = 1_W·M` for compact open `W`. The unit is the isomorphism
`F ≅ F_{F(X)}` of `TopCat.Sheaf.isoCompactOpensSheaf`, and the counit is the isomorphism
`F_M(X) ≅ M^c ≅ M` of
`TauCeti.compactOpensSheafFunctorCompGlobalSectionsToCompleteModulesIso`. The definition is
exposed so that its functors, unit and counit can be read off. -/
@[expose] def sheafCompleteModulesEquivalence :
    X.Sheaf (ModuleCat.{u} R) ≌ (completeModules X R).FullSubcategory :=
  (CategoryTheory.Equivalence.mk' ((completeModules X R).ι ⋙ compactOpensSheafFunctor X R)
    (TopCat.Sheaf.globalSectionsToCompleteModules X R)
    (compactOpensSheafFunctorCompGlobalSectionsToCompleteModulesIso X R).symm
    (globalSectionsCompCompactOpensSheafFunctorIso X R) fun M ↦ by
      rw [Iso.symm_hom, globalSectionsCompCompactOpensSheafFunctorIso_hom_app]
      exact (Iso.comp_inv_eq_id _).2 (isoCompactOpensSheaf_compactOpensSheaf_hom X R M).symm).symm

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
theorem sheafCompleteModulesEquivalence_unitIso_hom_app (F : X.Sheaf (ModuleCat.{u} R)) :
    (sheafCompleteModulesEquivalence X R).unitIso.hom.app F = F.isoCompactOpensSheaf.hom :=
  (rfl)

@[simp]
theorem sheafCompleteModulesEquivalence_unitIso_inv_app (F : X.Sheaf (ModuleCat.{u} R)) :
    (sheafCompleteModulesEquivalence X R).unitIso.inv.app F = F.isoCompactOpensSheaf.inv :=
  (rfl)

/-- The counit of the equivalence is the isomorphism `F_M(X) ≅ M^c ≅ M`. -/
@[simp]
theorem sheafCompleteModulesEquivalence_counitIso :
    (sheafCompleteModulesEquivalence X R).counitIso =
      compactOpensSheafFunctorCompGlobalSectionsToCompleteModulesIso X R :=
  (rfl)

/-- Sheaves of `R`-modules on a locally profinite set `X` are equivalent to smooth
`C(X, R)`-modules: a sheaf goes to the smooth part `F(X)^s` of its global sections, the global
sections fixed by `1_W` for some compact open `W`, that is, its compactly supported sections; a
smooth module `M` goes to the sheaf `F_M` with `F_M(W) = 1_W·M` for compact open `W`. This is the
composite of `TauCeti.sheafCompleteModulesEquivalence` with the equivalence between complete and
smooth modules, whose inverse `M ↦ F_{M^c}` is replaced by the isomorphic functor `M ↦ F_M`. The
definition is exposed so that its functors can be read off. The unit sends a section to the
family of extensions by zero of its restrictions
(`TauCeti.sheafSmoothModulesEquivalence_unitIso_hom_app_hom_app_apply_coe_coe`), and the counit
`F_M(X)^s → M` is described through `M → M^c`
(`TauCeti.toCompletePart_sheafSmoothModulesEquivalence_counitIso_hom_app`). -/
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

/-- The counit `F_M(X)^s → M` of the equivalence sends a compactly supported global section `x` of
`F_M` to the vector whose image in `M^c` is `x`, read as a point of `M^c` by
`TauCeti.globalSectionsCompactOpensSheafIso`. -/
theorem toCompletePart_sheafSmoothModulesEquivalence_counitIso_hom_app
    (M : (smoothModules (compactOpenIdeal X R) :
      ObjectProperty (ModuleCat.{u} (LocallyConstant X R))).FullSubcategory)
    (x : smoothPart (compactOpenIdeal X R)
      ((compactOpensSheaf X R M.obj).sectionsLocallyConstantModule ⊤)) :
    toCompletePart X R M.obj (((sheafSmoothModulesEquivalence X R).counitIso.hom.app M).hom x) =
      (globalSectionsCompactOpensSheafIso X R M.obj).hom x.val := by
  -- Intended defeq: the counit of `sheafSmoothModulesEquivalence` is, by its construction, the
  -- composite of `F_M(X)^s → F_{M^c}(X)^s`, of the counit `F_{M^c}(X) → M^c` of
  -- `sheafCompleteModulesEquivalence` on smooth parts and of the inverse `(M^c)^s → M` of the unit
  -- of `smoothCompleteEquivalence`; morphisms of full subcategories are linear maps on the nose.
  have key : toCompletePart X R M.obj
      (((sheafSmoothModulesEquivalence X R).counitIso.hom.app M).hom x) =
      ((sheafCompleteModulesEquivalence X R).counitIso.hom.app
        ((smoothToComplete X R).obj M)).hom
        (((TopCat.Sheaf.globalSectionsToCompleteModules X R).map
          ((compactOpensSheafFunctorIsoCompletePart X R).hom.app M.obj)).hom x.val) :=
    (smoothPartCompletePartEquiv_apply_coe M.property _).symm.trans <|
    congrArg Subtype.val ((smoothPartCompletePartEquiv M.property).apply_symm_apply
      (((completeToSmooth X R).map ((sheafCompleteModulesEquivalence X R).counitIso.hom.app
          ((smoothToComplete X R).obj M))).hom
        (((completeToSmooth X R).map ((TopCat.Sheaf.globalSectionsToCompleteModules X R).map
          ((compactOpensSheafFunctorIsoCompletePart X R).hom.app M.obj))).hom x)))
  refine key.trans ((bijective_toCompletePart_completePart (T := X) (Λ := R) (M := M.obj)).1 ?_)
  refine (toCompletePart_compactOpensSheafFunctorCompGlobalSectionsToCompleteModulesIso_hom X R
    ((smoothToComplete X R).obj M) _).trans (completePart.ext fun V ↦ ?_)
  rw [toCompletePart_apply_coe, charFn_smul_eq_toCompletePart]
  -- Both sides are the image of `x V` in `M^c`: `F_M → F_{M^c}` applies `M → M^c` coordinatewise.
  refine (globalSectionsCompactOpensSheafIso_hom_apply_coe X R (completePart X R M.obj) _
    V).trans ?_
  refine (congrArg (fun φ : compactOpensSheaf X R M.obj ⟶
      compactOpensSheaf X R (completePart X R M.obj) ↦
      ((φ.hom.app (op ⊤) x.val : compactOpensSections X R (completePart X R M.obj) ⊤).val
        ⟨V, Set.subset_univ _⟩ : completePart X R M.obj))
    (compactOpensSheafFunctorIsoCompletePart_hom_app X R M.obj)).trans ?_
  refine (congrArg (fun y : compactOpensSections X R (completePart X R M.obj) ⊤ ↦
      (y.val ⟨V, Set.subset_univ _⟩ : completePart X R M.obj))
    (compactOpensSheafFunctor_map_hom_app_apply X R _ (op ⊤) x.val)).trans ?_
  exact (compactOpensSections.map_apply _ _ _).trans
    (congrArg (toCompletePart X R M.obj)
      (globalSectionsCompactOpensSheafIso_hom_apply_coe X R M.obj x.val V).symm)

/-- The unit `F → F_{F(X)^s}` of the equivalence sends a section `s` of `F` over `U` to the family
whose coordinate at each compact open `W ⊆ U` is the extension by zero of `s|_W`, a compactly
supported global section of `F`. -/
theorem sheafSmoothModulesEquivalence_unitIso_hom_app_hom_app_apply_coe_coe
    (F : X.Sheaf (ModuleCat.{u} R)) (U : (Opens X)ᵒᵖ) (s : F.sectionsLocallyConstantModule U.unop)
    (W : {W : CompactOpens X // (W : Set X) ⊆ U.unop}) :
    ((((sheafSmoothModulesEquivalence X R).unitIso.hom.app F).hom.app U s :
        compactOpensSections X R (smoothPart (compactOpenIdeal X R)
          (F.sectionsLocallyConstantModule ⊤)) U.unop).val W).val =
      F.extendByZero W.val.isClosed_toOpens (F.restrictLocallyConstantSections
        (homOfLE (CompactOpens.toOpens_le_iff.2 W.property)) s) := by
  set P := smoothPart (compactOpenIdeal X R) (F.sectionsLocallyConstantModule ⊤)
  set y : compactOpensSections X R P U.unop :=
    ((sheafSmoothModulesEquivalence X R).unitIso.hom.app F).hom.app U s
  set g := (smoothCompleteEquivalence X R).counitIso.inv.app
    ((TopCat.Sheaf.globalSectionsToCompleteModules X R).obj F)
  set v : compactOpensSections X R (completePart X R P) U.unop :=
    ((compactOpensSheafFunctor X R).map g.hom).hom.app U (F.isoCompactOpensSheaf.hom.hom.app U s)
  -- Intended defeq: by construction, the unit is `F ≅ F_{F(X)}`, followed by the map induced by
  -- the inverse `F(X) → (F(X)^s)^c` of the counit of `smoothCompleteEquivalence` and by
  -- `F_{(F(X)^s)^c} ≅ F_{F(X)^s}`; so `F_{F(X)^s} ≅ F_{(F(X)^s)^c}` takes `y` back to `v`.
  have hy :
      ((compactOpensSheafFunctorIsoCompletePart X R).hom.app (ModuleCat.of _ P)).hom.app U y = v :=
    congrArg (fun φ ↦ φ.hom.app U v)
      ((compactOpensSheafFunctorIsoCompletePart X R).inv_hom_id_app (ModuleCat.of _ P))
  have hB : toCompletePart X R P (y.val W) = g.hom.hom (F.extendByZero W.val.isClosed_toOpens
      (F.restrictLocallyConstantSections (homOfLE (CompactOpens.toOpens_le_iff.2 W.property)) s)) :=
    -- `y W ↦ 1_V • y W` is the coordinate at `W` of the image of `y` in `F_{(F(X)^s)^c}`, which
    -- is `v`, whose coordinate at `W` is the image of the extension by zero of `s|_W`.
    (compactOpensSections.map_apply _ y W).symm.trans <|
    (congrArg (fun z : compactOpensSections X R (completePart X R P) U.unop ↦ z.val W)
      (compactOpensSheafFunctor_map_hom_app_apply X R
        (ModuleCat.ofHom (toCompletePart X R P)) U y).symm).trans <|
    (congrArg (fun φ : compactOpensSheaf X R P ⟶ compactOpensSheaf X R (completePart X R P) ↦
      (φ.hom.app U y : compactOpensSections X R (completePart X R P) U.unop).val W)
      (compactOpensSheafFunctorIsoCompletePart_hom_app X R (ModuleCat.of _ P)).symm).trans <|
    (congrArg (fun z : compactOpensSections X R (completePart X R P) U.unop ↦ z.val W)
      hy).trans <|
    (congrArg (fun z : compactOpensSections X R (completePart X R P) U.unop ↦ z.val W)
      (compactOpensSheafFunctor_map_hom_app_apply X R g.hom U _)).trans <|
    (compactOpensSections.map_apply g.hom.hom (F.isoCompactOpensSheaf.hom.hom.app U s) W).trans
      (congrArg g.hom.hom
      ((congrArg (fun z : compactOpensSections X R (F.sectionsLocallyConstantModule ⊤) U.unop ↦
        z.val W) (F.isoCompactOpensSheaf_hom_hom_app_apply U s)).trans
        (F.toCompactOpensSections_apply U.unop s W)))
  -- `F(X)` is complete, and `(F(X)^s)^c ≅ F(X)^c` takes `y W` and the image of the extension by
  -- zero under the inverse of the counit to their images in `F(X)^c`.
  refine (F.completeModules_globalSections).1 ((completePart.ext fun V ↦ ?_ :
    toCompletePart X R _ (y.val W).val =
      completePartSmoothPartEquiv X R _ (toCompletePart X R P (y.val W))).trans
    ((congrArg (completePartSmoothPartEquiv X R _) hB).trans
      (completePartSmoothPartEquiv_smoothCompleteEquivalence_counitIso_inv_app X R
        ((TopCat.Sheaf.globalSectionsToCompleteModules X R).obj F) _)))
  exact (toCompletePart_apply_coe _ V).trans
    ((congrArg Subtype.val (toCompletePart_apply_coe (y.val W) V)).symm.trans
      (completePartSmoothPartEquiv_apply_coe _ V).symm)

end TauCeti
