/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.FunctorCocycle
public import TauCeti.Algebra.Homology.Ext.YonedaPower
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Total.Comparison
public import TauCeti.RingTheory.Perfectoid.PadicTest.HodgeTatePair.ContractionPow
public import TauCeti.RingTheory.Perfectoid.PadicTest.Twist

/-!
# Twisting Hodge–Tate pairs and invariance of contraction Yoneda powers

Given a ring endomorphism `g : R →+* R` (such as a Galois automorphism `g ∈ G_p` acting on `O_C`),
twisting the underlying `p`-adic test `(S, T^r) ↦ (gS, T^r)` defines an endofunctor
`TauCeti.PadicTest.HodgeTatePair.twistFunctor g` of `HodgeTatePair p R`. Since twisting leaves the
generic ring `T = S[1/p]`, the free module `T^r`, and the generic-ring homomorphisms unchanged,
the exterior algebra functor `exteriorAlg p R` is naturally isomorphic to its twist via
`twistExteriorAlgIso g`, and `(contractionCocycle p R).whiskerLeft (twistFunctor g)` is intertwined
with `contractionCocycle p R` by `(twistExteriorAlgIso g).inv`. Consequently, every projected
Yoneda power `(contractionCocycle p R).totalExtClass ^ h ∘ mk₀ π₀` is invariant under twisting. In
particular the class `κ_h = contractionPow p R h` is.

## Main definitions and results

* `TauCeti.PadicTest.HodgeTatePair.twist`, `twistHom`, `twistFunctor`: twisting a Hodge–Tate pair
  and its morphisms along `g : R →+* R`, with `twist_test`, `twist_rank`, `twist_genericRing`,
  `twist_freeModule`, `twist_id`, `twist_twist`, `twistHom_testHom`, `twistHom_modHom_apply`,
  `twistFunctor_obj`, `twistFunctor_map`, `twistFunctor_id`, and `twistFunctor_comp`.
* `TauCeti.PadicTest.HodgeTatePair.twistForgetTestIso` (`twistForgetTestIso_hom_app`,
  `twistForgetTestIso_inv_app`):
  `twistFunctor g ⋙ forgetTest p R ≅ forgetTest p R ⋙ PadicTest.twistFunctor g`.
* `TauCeti.PadicTest.HodgeTatePair.semilinearMap_twistHom`,
  `TauCeti.PadicTest.HodgeTatePair.semilinearContraction_twistHom`, and
  `TauCeti.PadicTest.HodgeTatePair.twistExteriorAlgIso` (`twistExteriorAlgIso_hom_app_apply`,
  `twistExteriorAlgIso_inv_app_apply`):
  `twistFunctor g ⋙ exteriorAlg p R ≅ exteriorAlg p R`.
* `TauCeti.PadicTest.HodgeTatePair.twistExteriorAlgIso_inv_app_comp_whiskerLeft_component`:
  `(contractionCocycle p R).whiskerLeft (twistFunctor g)` is intertwined with
  `contractionCocycle p R` by `(twistExteriorAlgIso g).inv`.
* `TauCeti.PadicTest.HodgeTatePair.contractionCocycle_totalExtClass_pow_comp_mk₀_twistFunctor`:
  for any `h : ℕ` and any compatible target `π₀ : exteriorAlg p R ⟶ H`,
  `eH : twistFunctor g ⋙ H ⟶ H`, restricting `(contractionCocycle p R).totalExtClass ^ h ∘ mk₀ π₀`
  along `twistFunctor g` and composing with `(twistExteriorAlgIso g).inv` and `eH` recovers
  `(contractionCocycle p R).totalExtClass ^ h ∘ mk₀ π₀`.
* `TauCeti.PadicTest.HodgeTatePair.twistGenericAddCommGrpIso`: the coefficients `T` do not change
  under twisting.
* `TauCeti.PadicTest.HodgeTatePair.totalExtComparison_twistFunctor_contractionPow`: `κ_h`,
  restricted along `twistFunctor g`, is `κ_h` again.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/HodgeTate/GaloisWeight.lean` (`New.Variety.HodgeTatePair.galTwist`,
`New.Variety.HodgeTatePair.contractionPow_galTwist`).
-/

public section

universe u w

open CategoryTheory CategoryTheory.Abelian

namespace TauCeti.PadicTest.HodgeTatePair

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]

/-- Twist a Hodge–Tate pair `P = (S, T^r)` by a ring endomorphism `g : R →+* R`, twisting its
underlying `p`-adic test while keeping the rank unchanged. -/
@[expose]
def twist (g : R →+* R) (P : HodgeTatePair p R) : HodgeTatePair p R :=
  ⟨P.test.twist g, P.rank⟩

@[simp]
theorem twist_test (g : R →+* R) (P : HodgeTatePair p R) : (P.twist g).test = P.test.twist g :=
  rfl

@[simp]
theorem twist_rank (g : R →+* R) (P : HodgeTatePair p R) : (P.twist g).rank = P.rank :=
  rfl

/-- Twisting leaves the generic ring `P.GenericRing` definitionally unchanged. -/
theorem twist_genericRing (g : R →+* R) (P : HodgeTatePair p R) :
    (P.twist g).GenericRing = P.GenericRing :=
  rfl

/-- Twisting leaves the free module `P.FreeModule` definitionally unchanged. -/
theorem twist_freeModule (g : R →+* R) (P : HodgeTatePair p R) :
    (P.twist g).FreeModule = P.FreeModule :=
  rfl

@[simp]
theorem twist_id (P : HodgeTatePair p R) : P.twist (RingHom.id R) = P :=
  rfl

@[simp]
theorem twist_twist (g h : R →+* R) (P : HodgeTatePair p R) :
    (P.twist g).twist h = P.twist (g.comp h) :=
  rfl

/-- Twist a morphism of Hodge–Tate pairs `f : P ⟶ Q` along `g : R →+* R`. -/
noncomputable def twistHom (g : R →+* R) {P Q : HodgeTatePair p R} (f : P ⟶ Q) :
    P.twist g ⟶ Q.twist g where
  testHom := PadicTest.twistHom g f.testHom
  modHom :=
    { toFun := f.modHom
      map_add' := f.modHom.map_add
      map_smul' r m := by
        simp only [twist_test, AlgHom.toRingHom_eq_coe, PadicTest.genericRingMap_twistHom]
        exact f.modHom.map_smulₛₗ r m }

@[simp]
theorem twistHom_testHom (g : R →+* R) {P Q : HodgeTatePair p R} (f : P ⟶ Q) :
    (twistHom g f).testHom = PadicTest.twistHom g f.testHom :=
  (rfl)

@[simp]
theorem twistHom_modHom_apply (g : R →+* R) {P Q : HodgeTatePair p R} (f : P ⟶ Q)
    (m : (P.twist g).FreeModule) : (twistHom g f).modHom m = f.modHom m :=
  (rfl)

/-- The endofunctor `(S, T^r) ↦ (gS, T^r)` on `HodgeTatePair p R` induced by `g : R →+* R`. -/
@[expose]
noncomputable def twistFunctor (g : R →+* R) : HodgeTatePair p R ⥤ HodgeTatePair p R where
  obj := twist g
  map := twistHom g
  map_id P := hom_ext
    (by
      simp only [twist_test, twistHom_testHom, id_testHom, id_def]
      exact (PadicTest.twistFunctor g).map_id P.test)
    fun m ↦ by
      rw [twistHom_modHom_apply, id_modHom_apply]
      exact id_modHom_apply P m
  map_comp {P Q W} f₁ f₂ := hom_ext
    (by
      rw [twistHom_testHom, comp_testHom, comp_testHom, twistHom_testHom, twistHom_testHom]
      exact (PadicTest.twistFunctor g).map_comp f₁.testHom f₂.testHom)
    fun m ↦ by
      have h₁ : (twistHom g (f₁ ≫ f₂)).modHom m = (f₁ ≫ f₂).modHom m :=
        twistHom_modHom_apply g (f₁ ≫ f₂) m
      have h₂ : (twistHom g f₁).modHom m = f₁.modHom m := twistHom_modHom_apply g f₁ m
      have hgm : ((Q.twist g).test.genericRingMap (twistHom g f₂).testHom) (f₁.modHom m).fst =
          (Q.test.genericRingMap f₂.testHom) (f₁.modHom m).fst :=
        RingHom.congr_fun (PadicTest.genericRingMap_twistHom g f₂.testHom) (f₁.modHom m).fst
      rw [comp_modHom_apply, h₁, h₂, twistHom_modHom_apply, hgm]
      exact comp_modHom_apply f₁ f₂ m

@[simp]
theorem twistFunctor_obj (g : R →+* R) (P : HodgeTatePair p R) :
    (twistFunctor g).obj P = P.twist g :=
  rfl

@[simp]
theorem twistFunctor_map (g : R →+* R) {P Q : HodgeTatePair p R} (f : P ⟶ Q) :
    (twistFunctor g).map f = twistHom g f :=
  rfl

theorem twistFunctor_id (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] :
    twistFunctor (p := p) (RingHom.id R) = 𝟭 (HodgeTatePair p R) :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ f ↦ heq_of_eq <|
    hom_ext (AlgHom.ext fun x ↦ PadicTest.twistHom_apply (RingHom.id R) f.testHom x) fun _ ↦ rfl

theorem twistFunctor_comp (g h : R →+* R) :
    twistFunctor (p := p) (g.comp h) = twistFunctor (p := p) g ⋙ twistFunctor (p := p) h :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ f ↦ heq_of_eq <|
    hom_ext (AlgHom.ext fun x ↦ by
      have h₁ := PadicTest.twistHom_apply (g.comp h) f.testHom x
      have h₂ := PadicTest.twistHom_apply g f.testHom x
      have h₃ := PadicTest.twistHom_apply h (PadicTest.twistHom g f.testHom) x
      rw [← h₂] at h₁
      exact h₁.trans h₃.symm)
      fun _ ↦ rfl

/-- Twisting commutes strictly with the forgetful functor to `p`-adic tests. -/
noncomputable def twistForgetTestIso (g : R →+* R) :
    twistFunctor (p := p) g ⋙ forgetTest p R ≅ forgetTest p R ⋙ PadicTest.twistFunctor g :=
  Iso.refl _

@[simp]
theorem twistForgetTestIso_hom_app (g : R →+* R) (P : HodgeTatePair p R) :
    (twistForgetTestIso (p := p) g).hom.app P = 𝟙 (P.test.twist g) :=
  (rfl)

@[simp]
theorem twistForgetTestIso_inv_app (g : R →+* R) (P : HodgeTatePair p R) :
    (twistForgetTestIso (p := p) g).inv.app P = 𝟙 (P.test.twist g) :=
  (rfl)

/-- Twisting a Hodge–Tate morphism leaves the induced semilinear exterior-algebra map
unchanged. -/
theorem semilinearMap_twistHom (g : R →+* R) {P Q : HodgeTatePair p R} (f : P ⟶ Q)
    (x : ExteriorAlgebra P.GenericRing P.FreeModule) :
    ExteriorAlgebra.semilinearMap
        (LinearMap.snd (Q.twist g).GenericRing (Q.twist g).GenericRing (Q.twist g).FreeModule
          ∘ₛₗ (twistHom g f).modHom) x =
      ExteriorAlgebra.semilinearMap
        (LinearMap.snd Q.GenericRing Q.GenericRing Q.FreeModule ∘ₛₗ f.modHom) x := by
  let φ₁ := LinearMap.snd (Q.twist g).GenericRing (Q.twist g).GenericRing (Q.twist g).FreeModule
    ∘ₛₗ (twistHom g f).modHom
  let φ₂ := LinearMap.snd Q.GenericRing Q.GenericRing Q.FreeModule ∘ₛₗ f.modHom
  refine RingHom.congr_fun
    (ExteriorAlgebra.ringHom_ext (R := P.GenericRing) (M := P.FreeModule)
      (f := ExteriorAlgebra.semilinearMap φ₁) (g := ExteriorAlgebra.semilinearMap φ₂)
      (fun r ↦ ?_) (fun m ↦ ?_)) x
  · have h₁ := ExteriorAlgebra.semilinearMap_algebraMap φ₁ r
    have h₂ := ExteriorAlgebra.semilinearMap_algebraMap φ₂ r
    have hr : ((P.twist g).test.genericRingMap (twistHom g f).testHom).toRingHom r =
        (P.test.genericRingMap f.testHom).toRingHom r :=
      RingHom.congr_fun (PadicTest.genericRingMap_twistHom g f.testHom) r
    rw [hr] at h₁
    exact h₁.trans h₂.symm
  · have h₁ := ExteriorAlgebra.semilinearMap_ι φ₁ m
    have h₂ := ExteriorAlgebra.semilinearMap_ι φ₂ m
    exact h₁.trans h₂.symm

/-- Twisting a Hodge–Tate morphism leaves the induced semilinear exterior-algebra contraction
unchanged. -/
theorem semilinearContraction_twistHom (g : R →+* R) {P Q : HodgeTatePair p R} (f : P ⟶ Q)
    (x : ExteriorAlgebra P.GenericRing P.FreeModule) :
    ExteriorAlgebra.semilinearContraction (twistHom g f).modHom x =
      ExteriorAlgebra.semilinearContraction f.modHom x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [ExteriorAlgebra.semilinearContraction_algebraMap]
    exact ExteriorAlgebra.semilinearContraction_algebraMap (twistHom g f).modHom r
  | ι m =>
    have h₁ := ExteriorAlgebra.semilinearContraction_ι (twistHom g f).modHom m
    have h₂ := ExteriorAlgebra.semilinearContraction_ι f.modHom m
    have hm : (twistHom g f).modHom m = f.modHom m := twistHom_modHom_apply g f m
    rw [hm] at h₁
    exact h₁.trans h₂.symm
  | add a b ha hb =>
    rw [map_add, ← ha, ← hb]
    exact map_add (ExteriorAlgebra.semilinearContraction (twistHom g f).modHom) a b
  | mul a b ha hb =>
    rw [ExteriorAlgebra.semilinearContraction_mul, ← ha, ← hb,
      ← semilinearMap_twistHom g f a, ← semilinearMap_twistHom g f b]
    exact ExteriorAlgebra.semilinearContraction_mul (twistHom g f).modHom a b

/-- Twisting leaves the exterior algebra functor `exteriorAlg p R` naturally isomorphic to
itself (via `Iso.refl _`, using the definitional equalities `twist_genericRing` and
`twist_freeModule`). -/
noncomputable def twistExteriorAlgIso (g : R →+* R) :
    twistFunctor (p := p) g ⋙ exteriorAlg p R ≅ exteriorAlg p R :=
  -- `twist_genericRing` and `twist_freeModule` are definitional (`rfl`), so `Iso.refl _` gives
  -- the component isomorphisms.
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {P Q} f ↦ by
    ext x
    exact (exteriorAlg_map_apply p R (twistHom g f) x).trans
      ((semilinearMap_twistHom g f x).trans (exteriorAlg_map_apply p R f x).symm)

@[simp]
theorem twistExteriorAlgIso_hom_app_apply (g : R →+* R) (P : HodgeTatePair p R)
    (x : ExteriorAlgebra (P.twist g).GenericRing (P.twist g).FreeModule) :
    ConcreteCategory.hom (X := (exteriorAlg p R).obj (P.twist g))
        ((twistExteriorAlgIso (p := p) g).hom.app P) x = x := by
  rfl

@[simp]
theorem twistExteriorAlgIso_inv_app_apply (g : R →+* R) (P : HodgeTatePair p R)
    (x : ExteriorAlgebra P.GenericRing P.FreeModule) :
    ConcreteCategory.hom (Y := (exteriorAlg p R).obj (P.twist g))
        ((twistExteriorAlgIso (p := p) g).inv.app P) x = x := by
  rfl

/-- Restricting the contraction 1-cocycle along `twistFunctor g` is intertwined with
`contractionCocycle p R` by `(twistExteriorAlgIso g).inv`. -/
theorem twistExteriorAlgIso_inv_app_comp_whiskerLeft_component (g : R →+* R)
    {P Q : HodgeTatePair p R} (f : P ⟶ Q) :
    (twistExteriorAlgIso (p := p) g).inv.app P ≫
        ((contractionCocycle p R).whiskerLeft (twistFunctor g)).component f =
      (contractionCocycle p R).component f ≫ (twistExteriorAlgIso (p := p) g).inv.app Q := by
  rw [FunctorCocycle.whiskerLeft_component]
  ext x
  exact (contractionCocycle_component_apply p R (twistHom g f) x).trans
    ((semilinearContraction_twistHom g f x).trans
      (contractionCocycle_component_apply p R f x).symm)

/-- **Twist invariance of contraction Yoneda powers.** For any `h : ℕ` and any target functor `H`
with `π₀ : exteriorAlg p R ⟶ H` and `eH : twistFunctor g ⋙ H ⟶ H` compatible with
`twistExteriorAlgIso g`, restricting `(contractionCocycle p R).totalExtClass ^ h ∘ mk₀ π₀` along
`twistFunctor g` and composing with `(twistExteriorAlgIso g).inv` and `eH` recovers the same
class in `TotalExt`. -/
theorem contractionCocycle_totalExtClass_pow_comp_mk₀_twistFunctor
    [HasExt.{w} (HodgeTatePair p R ⥤ AddCommGrpCat.{u})]
    (g : R →+* R) {H : HodgeTatePair p R ⥤ AddCommGrpCat.{u}}
    (π₀ : exteriorAlg p R ⟶ H) (eH : twistFunctor (p := p) g ⋙ H ⟶ H)
    (hπ₀ : (twistExteriorAlgIso (p := p) g).inv ≫
        Functor.whiskerLeft (twistFunctor g) π₀ ≫ eH = π₀)
    (h : ℕ) :
    TotalExt.comp (TotalExt.mk₀ (twistExteriorAlgIso (p := p) g).inv)
        (TotalExt.comp
          (TotalExt.map ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj (twistFunctor g))
            (TotalExt.comp ((contractionCocycle p R).totalExtClass ^ h) (TotalExt.mk₀ π₀)))
          (TotalExt.mk₀ eH)) =
      TotalExt.comp ((contractionCocycle p R).totalExtClass ^ h) (TotalExt.mk₀ π₀) := by
  let W := (Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj (twistFunctor (p := p) g)
  have hα : TotalExt.comp (contractionCocycle p R).totalExtClass
        (TotalExt.mk₀ (twistExteriorAlgIso (p := p) g).inv) =
      TotalExt.comp (TotalExt.mk₀ (twistExteriorAlgIso (p := p) g).inv)
        (TotalExt.map W (contractionCocycle p R).totalExtClass) := by
    rw [FunctorCocycle.map_totalExtClass_whiskeringLeft]
    exact (contractionCocycle p R).totalExtClass_naturality
      ((contractionCocycle p R).whiskerLeft (twistFunctor g))
      (twistExteriorAlgIso g).inv (twistExteriorAlgIso g).inv
      (fun f ↦ twistExteriorAlgIso_inv_app_comp_whiskerLeft_component g f)
  have hπ : TotalExt.comp (TotalExt.mk₀ (twistExteriorAlgIso (p := p) g).inv)
        (TotalExt.comp (TotalExt.map W (TotalExt.mk₀ π₀)) (TotalExt.mk₀ eH)) =
      TotalExt.mk₀ π₀ := by
    rw [TotalExt.map_mk₀, TotalExt.mk₀_comp_mk₀, TotalExt.mk₀_comp_mk₀]
    exact congrArg TotalExt.mk₀ hπ₀
  exact TotalExt.comp_map_comp_pow_eq W hα hπ h

/-- Twisting leaves the coefficient functor `genericAddCommGrp p R` naturally isomorphic to
itself: the abelian group `T = S[1/p]` does not change. -/
noncomputable def twistGenericAddCommGrpIso (g : R →+* R) :
    twistFunctor (p := p) g ⋙ genericAddCommGrp p R ≅ genericAddCommGrp p R :=
  Functor.isoWhiskerRight (twistForgetTestIso g) (PadicTest.genericAddCommGrp p R) ≪≫
    Functor.isoWhiskerLeft (forgetTest p R) (PadicTest.twistGenericAddCommGrpIso g)

/-- On components, `twistGenericAddCommGrpIso` is the isomorphism of the underlying test. -/
theorem twistGenericAddCommGrpIso_hom_app (g : R →+* R) (P : HodgeTatePair p R) :
    (twistGenericAddCommGrpIso (p := p) g).hom.app P =
      (PadicTest.twistGenericAddCommGrpIso g).hom.app P.test :=
  -- the first factor is by definition the image of the identity of `P.test.twist g`
  (congrArg (· ≫ (PadicTest.twistGenericAddCommGrpIso g).hom.app P.test)
    ((PadicTest.genericAddCommGrp p R).map_id (P.test.twist g))).trans (Category.id_comp _)

/-- On components, the inverse of `twistGenericAddCommGrpIso` is that of the isomorphism of the
underlying test. -/
theorem twistGenericAddCommGrpIso_inv_app (g : R →+* R) (P : HodgeTatePair p R) :
    (twistGenericAddCommGrpIso (p := p) g).inv.app P =
      (PadicTest.twistGenericAddCommGrpIso g).inv.app P.test :=
  -- the second factor is by definition the image of the identity of `P.test.twist g`
  (congrArg ((PadicTest.twistGenericAddCommGrpIso g).inv.app P.test ≫ ·)
    ((PadicTest.genericAddCommGrp p R).map_id (P.test.twist g))).trans (Category.comp_id _)

@[simp]
theorem twistGenericAddCommGrpIso_hom_app_apply (g : R →+* R) (P : HodgeTatePair p R)
    (x : P.GenericRing) :
    ConcreteCategory.hom (X := (genericAddCommGrp p R).obj (P.twist g))
        ((twistGenericAddCommGrpIso (p := p) g).hom.app P) x = x :=
  (ConcreteCategory.congr_hom (twistGenericAddCommGrpIso_hom_app g P) x).trans
    (PadicTest.twistGenericAddCommGrpIso_hom_app_apply g P.test x)

@[simp]
theorem twistGenericAddCommGrpIso_inv_app_apply (g : R →+* R) (P : HodgeTatePair p R)
    (x : P.GenericRing) :
    ConcreteCategory.hom (Y := (genericAddCommGrp p R).obj (P.twist g))
        ((twistGenericAddCommGrpIso (p := p) g).inv.app P) x = x :=
  (ConcreteCategory.congr_hom (twistGenericAddCommGrpIso_inv_app g P) x).trans
    (PadicTest.twistGenericAddCommGrpIso_inv_app_apply g P.test x)

/-- The degree-zero projection `⋀_T M → T` does not change under twisting. -/
theorem twistExteriorAlgIso_inv_comp_whiskerLeft_exteriorProj (g : R →+* R) :
    (twistExteriorAlgIso (p := p) g).inv ≫
        Functor.whiskerLeft (twistFunctor g) (exteriorProj p R) ≫
          (twistGenericAddCommGrpIso g).hom =
      exteriorProj p R := by
  refine NatTrans.ext <| funext fun P ↦ AddCommGrpCat.ext fun x ↦ ?_
  rw [NatTrans.comp_app, NatTrans.comp_app, AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply]
  refine (congrArg _ (congrArg _ (twistExteriorAlgIso_inv_app_apply g P x))).trans ?_
  refine (twistGenericAddCommGrpIso_hom_app_apply g P _).trans ?_
  exact (exteriorProj_app_apply p R (P.twist g) x).trans (exteriorProj_app_apply p R P x).symm

/-- **Twist invariance of `κ_h`.** The class `contractionPow p R h`, restricted along
`twistFunctor g` and composed with the identifications of `⋀_T M` and of the coefficients `T` with
their twists, is `contractionPow p R h` again. -/
theorem totalExtComparison_twistFunctor_contractionPow
    [HasExt.{w} (HodgeTatePair p R ⥤ AddCommGrpCat.{u})] (g : R →+* R) (h : ℕ) :
    Functor.totalExtComparison (twistFunctor g) (twistGenericAddCommGrpIso g).hom
        (twistExteriorAlgIso g).inv (contractionPow.{w} p R h) =
      contractionPow p R h := by
  rw [Functor.totalExtComparison_apply, contractionPow_def]
  exact contractionCocycle_totalExtClass_pow_comp_mk₀_twistFunctor g (exteriorProj p R)
    (twistGenericAddCommGrpIso g).hom
    (twistExteriorAlgIso_inv_comp_whiskerLeft_exteriorProj g) h

end TauCeti.PadicTest.HodgeTatePair
