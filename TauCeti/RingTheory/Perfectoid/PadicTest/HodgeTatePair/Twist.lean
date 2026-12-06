/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.FunctorCocycle
public import TauCeti.Algebra.Homology.Ext.YonedaPower
public import TauCeti.RingTheory.Perfectoid.PadicTest.HodgeTatePair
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
Yoneda power `(contractionCocycle p R).totalExtClass ^ h ∘ mk₀ π₀` is invariant under twisting.

## Main definitions and results

* `TauCeti.PadicTest.HodgeTatePair.twist`, `twistHom`, `twistFunctor`: twisting a Hodge–Tate pair
  and its morphisms along `g : R →+* R`, with `twist_test`, `twist_rank`, `twist_genericRing`,
  `twist_freeModule`, `twist_id`, `twist_twist`, `twistHom_testHom`, `twistHom_modHom_apply`,
  `genericRingMap_twistHom_testHom_apply`, `twistFunctor_obj`, `twistFunctor_map`,
  `twistFunctor_id`, and `twistFunctor_comp`.
* `TauCeti.PadicTest.HodgeTatePair.twistForgetTestIso` (`twistForgetTestIso_hom_app`,
  `twistForgetTestIso_inv_app`):
  `twistFunctor g ⋙ forgetTest p R ≅ forgetTest p R ⋙ PadicTest.twistFunctor g`.
* `TauCeti.PadicTest.HodgeTatePair.semilinearMap_twistHom` and
  `TauCeti.PadicTest.HodgeTatePair.twistExteriorAlgIso`:
  `twistFunctor g ⋙ exteriorAlg p R ≅ exteriorAlg p R`, with generator evaluation lemmas
  `twistExteriorAlgIso_hom_app_algebraMap`, `twistExteriorAlgIso_hom_app_ι`,
  `twistExteriorAlgIso_inv_app_algebraMap`, and `twistExteriorAlgIso_inv_app_ι`.
* `TauCeti.PadicTest.HodgeTatePair.twistExteriorAlgIso_inv_app_comp_whiskerLeft_component`:
  `(contractionCocycle p R).whiskerLeft (twistFunctor g)` is intertwined with
  `contractionCocycle p R` by `(twistExteriorAlgIso g).inv`.
* `TauCeti.PadicTest.HodgeTatePair.contractionCocycle_totalExtClass_pow_comp_mk₀_twistFunctor`:
  for any `h : ℕ` and any compatible target `π₀ : exteriorAlg p R ⟶ H`,
  `eH : twistFunctor g ⋙ H ⟶ H`, restricting `(contractionCocycle p R).totalExtClass ^ h ∘ mk₀ π₀`
  along `twistFunctor g` and composing with `(twistExteriorAlgIso g).inv` and `eH` recovers
  `(contractionCocycle p R).totalExtClass ^ h ∘ mk₀ π₀`.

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
      map_smul' r m :=
        (f.modHom.map_smulₛₗ r m).trans
          (congrArg (· • f.modHom m)
            (RingHom.congr_fun (PadicTest.genericRingMap_twistHom g f.testHom) r).symm) }

@[simp]
theorem twistHom_testHom (g : R →+* R) {P Q : HodgeTatePair p R} (f : P ⟶ Q) :
    (twistHom g f).testHom = PadicTest.twistHom g f.testHom := by
  simp [twistHom]

@[simp]
theorem twistHom_modHom_apply (g : R →+* R) {P Q : HodgeTatePair p R} (f : P ⟶ Q)
    (m : P.FreeModule) : (twistHom g f).modHom m = f.modHom m :=
  (rfl)

/-- The generic-ring map of a twisted Hodge–Tate morphism agrees pointwise with that of the
untwisted morphism. -/
theorem genericRingMap_twistHom_testHom_apply (g : R →+* R) {P Q : HodgeTatePair p R}
    (f : P ⟶ Q) (r : P.GenericRing) :
    genericRingMap (c := (P.twist g).test) (twistHom g f).testHom r =
      genericRingMap (c := P.test) f.testHom r :=
  (congrArg (fun φ ↦ genericRingMap (c := (P.twist g).test) φ r)
    (twistHom_testHom g f)).trans
    (RingHom.congr_fun (PadicTest.genericRingMap_twistHom g f.testHom) r)

/-- The endofunctor `(S, T^r) ↦ (gS, T^r)` on `HodgeTatePair p R` induced by `g : R →+* R`. -/
@[expose]
noncomputable def twistFunctor (g : R →+* R) : HodgeTatePair p R ⥤ HodgeTatePair p R where
  obj := twist g
  map := twistHom g
  map_id P := hom_ext
    (AlgHom.ext fun x ↦ by
      simp only [twistHom_testHom, id_testHom]
      exact PadicTest.twistHom_apply g (AlgHom.id R P.test.ProdRing) x)
    fun m ↦ (twistHom_modHom_apply g (𝟙 P) m).trans
      ((id_modHom_apply P m).trans (id_modHom_apply (P.twist g) m).symm)
  map_comp {P Q W} f₁ f₂ := hom_ext
    (by
      rw [twistHom_testHom, comp_testHom, comp_testHom, twistHom_testHom, twistHom_testHom]
      exact (PadicTest.twistFunctor g).map_comp f₁.testHom f₂.testHom)
    fun m ↦ by
      have h₂ : (twistHom g f₁).modHom m = f₁.modHom m := twistHom_modHom_apply g f₁ m
      have hcomp := comp_modHom_apply (twistHom g f₁) (twistHom g f₂) m
      rw [h₂, twistHom_modHom_apply, genericRingMap_twistHom_testHom_apply] at hcomp
      exact (twistHom_modHom_apply g (f₁ ≫ f₂) m).trans
        ((comp_modHom_apply f₁ f₂ m).trans hcomp.symm)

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
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq <|
    hom_ext (AlgHom.ext fun x ↦ by
      simp only [twistFunctor_map, twistHom_testHom, Functor.id_map]
      exact PadicTest.twistHom_apply _ _ x) fun m ↦ twistHom_modHom_apply _ _ m

theorem twistFunctor_comp (g h : R →+* R) :
    twistFunctor (p := p) (g.comp h) = twistFunctor (p := p) g ⋙ twistFunctor (p := p) h :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ f ↦ heq_of_eq <|
    hom_ext (AlgHom.ext fun x ↦ by
      simp only [Functor.comp_map, twistFunctor_map, twistHom_testHom]
      exact (PadicTest.twistHom_apply (g.comp h) f.testHom x).trans
        ((PadicTest.twistHom_apply g f.testHom x).symm.trans
          (PadicTest.twistHom_apply h (PadicTest.twistHom g f.testHom) x).symm))
      fun m ↦ (twistHom_modHom_apply (g.comp h) f m).trans
        ((twistHom_modHom_apply g f m).symm.trans
          (twistHom_modHom_apply h (twistHom g f) m).symm)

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
  induction x using ExteriorAlgebra.induction with
  | algebraMap r =>
    exact (ExteriorAlgebra.semilinearMap_algebraMap φ₁ r).trans
      ((congrArg (algebraMap Q.GenericRing (ExteriorAlgebra Q.GenericRing Q.FreeModule))
        (genericRingMap_twistHom_testHom_apply g f r)).trans
        (ExteriorAlgebra.semilinearMap_algebraMap φ₂ r).symm)
  | ι m =>
    exact (ExteriorAlgebra.semilinearMap_ι φ₁ m).trans
      ((congrArg (fun v : Q.GenericRing × Q.FreeModule ↦ ExteriorAlgebra.ι Q.GenericRing v.snd)
        (twistHom_modHom_apply g f m)).trans
        (ExteriorAlgebra.semilinearMap_ι φ₂ m).symm)
  | add a b ha hb =>
    rw [map_add, ← ha, ← hb]
    exact map_add (ExteriorAlgebra.semilinearMap φ₁) a b
  | mul a b ha hb =>
    rw [map_mul, ← ha, ← hb]
    exact map_mul (ExteriorAlgebra.semilinearMap φ₁) a b

/-- Twisting leaves the exterior algebra functor `exteriorAlg p R` naturally isomorphic to
itself (via the identity on each component, using the definitional equalities
`twist_genericRing` and `twist_freeModule`). -/
noncomputable def twistExteriorAlgIso (g : R →+* R) :
    twistFunctor (p := p) g ⋙ exteriorAlg p R ≅ exteriorAlg p R :=
  -- `twist_genericRing` and `twist_freeModule` are definitional (`rfl`), so `fun x ↦ x` is an
  -- additive isomorphism between the twisted and untwisted exterior algebras.
  NatIso.ofComponents
    (fun P ↦
      { hom := AddCommGrpCat.ofHom
          ({ toFun := fun x ↦ x
             map_zero' := rfl
             map_add' := fun _ _ ↦ rfl } :
            ExteriorAlgebra (P.twist g).GenericRing (P.twist g).FreeModule →+
              ExteriorAlgebra P.GenericRing P.FreeModule)
        inv := AddCommGrpCat.ofHom
          ({ toFun := fun x ↦ x
             map_zero' := rfl
             map_add' := fun _ _ ↦ rfl } :
            ExteriorAlgebra P.GenericRing P.FreeModule →+
              ExteriorAlgebra (P.twist g).GenericRing (P.twist g).FreeModule)
        hom_inv_id := rfl
        inv_hom_id := rfl })
    fun {P Q} f ↦ by
      ext x
      exact (exteriorAlg_map_apply p R (twistHom g f) x).trans
        ((semilinearMap_twistHom g f x).trans (exteriorAlg_map_apply p R f x).symm)

@[simp]
theorem twistExteriorAlgIso_hom_app_algebraMap (g : R →+* R) (P : HodgeTatePair p R)
    (r : (P.twist g).GenericRing) :
    ConcreteCategory.hom (X := (exteriorAlg p R).obj (P.twist g))
        ((twistExteriorAlgIso (p := p) g).hom.app P)
        (algebraMap (P.twist g).GenericRing
          (ExteriorAlgebra (P.twist g).GenericRing (P.twist g).FreeModule) r) =
      algebraMap P.GenericRing (ExteriorAlgebra P.GenericRing P.FreeModule) r := by
  rfl

@[simp]
theorem twistExteriorAlgIso_hom_app_ι (g : R →+* R) (P : HodgeTatePair p R)
    (m : (P.twist g).FreeModule) :
    ConcreteCategory.hom (X := (exteriorAlg p R).obj (P.twist g))
        ((twistExteriorAlgIso (p := p) g).hom.app P)
        (ExteriorAlgebra.ι (R := (P.twist g).GenericRing) (M := (P.twist g).FreeModule) m) =
      ExteriorAlgebra.ι (R := P.GenericRing) (M := P.FreeModule) m := by
  rfl

@[simp]
theorem twistExteriorAlgIso_inv_app_algebraMap (g : R →+* R) (P : HodgeTatePair p R)
    (r : P.GenericRing) :
    ConcreteCategory.hom (Y := (exteriorAlg p R).obj (P.twist g))
        ((twistExteriorAlgIso (p := p) g).inv.app P)
        (algebraMap P.GenericRing (ExteriorAlgebra P.GenericRing P.FreeModule) r) =
      algebraMap (P.twist g).GenericRing
        (ExteriorAlgebra (P.twist g).GenericRing (P.twist g).FreeModule) r := by
  rfl

@[simp]
theorem twistExteriorAlgIso_inv_app_ι (g : R →+* R) (P : HodgeTatePair p R) (m : P.FreeModule) :
    ConcreteCategory.hom (Y := (exteriorAlg p R).obj (P.twist g))
        ((twistExteriorAlgIso (p := p) g).inv.app P)
        (ExteriorAlgebra.ι (R := P.GenericRing) (M := P.FreeModule) m) =
      ExteriorAlgebra.ι (R := (P.twist g).GenericRing) (M := (P.twist g).FreeModule) m := by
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
  have h : ∀ x : ExteriorAlgebra P.GenericRing P.FreeModule,
      ExteriorAlgebra.semilinearContraction (twistHom g f).modHom x =
        ExteriorAlgebra.semilinearContraction f.modHom x := by
    intro x
    induction x using ExteriorAlgebra.induction with
    | algebraMap r =>
      exact (ExteriorAlgebra.semilinearContraction_algebraMap (twistHom g f).modHom r).trans
        (ExteriorAlgebra.semilinearContraction_algebraMap f.modHom r).symm
    | ι m =>
      exact (ExteriorAlgebra.semilinearContraction_ι (twistHom g f).modHom m).trans
        ((congrArg (fun v : Q.GenericRing × Q.FreeModule ↦
            algebraMap Q.GenericRing (ExteriorAlgebra Q.GenericRing Q.FreeModule) v.fst)
          (twistHom_modHom_apply g f m)).trans
          (ExteriorAlgebra.semilinearContraction_ι f.modHom m).symm)
    | add a b ha hb =>
      rw [map_add, ← ha, ← hb]
      exact map_add (ExteriorAlgebra.semilinearContraction (twistHom g f).modHom) a b
    | mul a b ha hb =>
      rw [ExteriorAlgebra.semilinearContraction_mul, ← ha, ← hb,
        ← semilinearMap_twistHom g f a, ← semilinearMap_twistHom g f b]
      exact ExteriorAlgebra.semilinearContraction_mul (twistHom g f).modHom a b
  exact (contractionCocycle_component_apply p R (twistHom g f) x).trans
    ((h x).trans (contractionCocycle_component_apply p R f x).symm)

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
    rw [FunctorCocycle.totalExtClass_def, TotalExt.map_of, TotalExt.mk₀]
    dsimp only [W, Functor.whiskeringLeft_obj_obj]
    rw [TotalExt.comp_of_of (h := add_zero 1), TotalExt.comp_of_of (h := zero_add 1)]
    have hext : (contractionCocycle p R).extClass.comp
          (Ext.mk₀ (twistExteriorAlgIso (p := p) g).inv) (add_zero 1) =
        (Ext.mk₀ (twistExteriorAlgIso (p := p) g).inv).comp
          ((contractionCocycle p R).extClass.mapExactFunctor W) (zero_add 1) := by
      rw [FunctorCocycle.mapExactFunctor_extClass_whiskeringLeft]
      exact (contractionCocycle p R).extClass_naturality
        ((contractionCocycle p R).whiskerLeft (twistFunctor g))
        (twistExteriorAlgIso g).inv (twistExteriorAlgIso g).inv
        (fun f ↦ twistExteriorAlgIso_inv_app_comp_whiskerLeft_component g f)
    exact congrArg (DirectSum.of _ 1) hext
  have hπ : TotalExt.comp (TotalExt.mk₀ (twistExteriorAlgIso (p := p) g).inv)
        (TotalExt.comp (TotalExt.map W (TotalExt.mk₀ π₀)) (TotalExt.mk₀ eH)) =
      TotalExt.mk₀ π₀ := by
    rw [TotalExt.map_mk₀, TotalExt.mk₀_comp_mk₀, TotalExt.mk₀_comp_mk₀]
    exact congrArg TotalExt.mk₀ hπ₀
  exact TotalExt.comp_map_comp_pow_eq W hα hπ h

end TauCeti.PadicTest.HodgeTatePair
