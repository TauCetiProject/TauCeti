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
the exterior algebra functor `exteriorAlg p R` and the contraction 1-cocycle
`contractionCocycle p R` are invariant under restriction along `twistFunctor g`. Consequently,
every projected Yoneda power `κ ^ h ∘ π₀` of the contraction class is invariant under twisting.

## Main definitions and results

* `TauCeti.PadicTest.HodgeTatePair.twist`, `twistHom`, `twistFunctor`: twisting a Hodge–Tate pair
  and its morphisms along `g : R →+* R`, with `twist_test`, `twist_rank`, `twist_id`,
  `twist_twist`, `genericRingMap_twistHom`, `twistHom_testHom`, `twistHom_modHom_apply`,
  `twistFunctor_obj`, `twistFunctor_map`, `twistFunctor_id`, and `twistFunctor_comp`.
* `TauCeti.PadicTest.HodgeTatePair.twistForgetTestIso`:
  `twistFunctor g ⋙ forgetTest p R ≅ forgetTest p R ⋙ PadicTest.twistFunctor g`.
* `TauCeti.PadicTest.HodgeTatePair.twistExteriorAlgIso`:
  `twistFunctor g ⋙ exteriorAlg p R ≅ exteriorAlg p R`, with generator evaluation lemmas
  `twistExteriorAlgIso_hom_app_algebraMap`, `twistExteriorAlgIso_hom_app_ι`,
  `twistExteriorAlgIso_inv_app_algebraMap`, and `twistExteriorAlgIso_inv_app_ι`.
* `TauCeti.PadicTest.HodgeTatePair.contractionCocycle_whiskerLeft_twistFunctor`:
  `(contractionCocycle p R).whiskerLeft (twistFunctor g)` has the same components as
  `contractionCocycle p R`.
* `TauCeti.PadicTest.HodgeTatePair.contractionPow_twistFunctor`: for any `h : ℕ` and any
  compatible target `π₀ : exteriorAlg p R ⟶ H`, `eH : twistFunctor g ⋙ H ⟶ H`, restricting
  `(contractionCocycle p R).totalExtClass ^ h ∘ mk₀ π₀` along `twistFunctor g` and composing with
  `twistExteriorAlgIso` and `eH` recovers `(contractionCocycle p R).totalExtClass ^ h ∘ mk₀ π₀`.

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

@[simp]
theorem twist_id (P : HodgeTatePair p R) : P.twist (RingHom.id R) = P :=
  rfl

theorem twist_twist (g h : R →+* R) (P : HodgeTatePair p R) :
    (P.twist g).twist h = P.twist (g.comp h) :=
  rfl

/-- Twisting a morphism of Hodge–Tate pairs leaves the underlying generic-ring homomorphism
unchanged. -/
theorem genericRingMap_twistHom (g : R →+* R) {c d : PadicTest p R} (f : c ⟶ d) :
    (genericRingMap (c := c.twist g) (PadicTest.twistHom g f)).toRingHom =
      (genericRingMap (c := c) f).toRingHom := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (p : c.ProdRing)) (S := c.GenericRing) ?_
  ext x
  exact (genericRingMap_algebraMap (c := c.twist g) (PadicTest.twistHom g f) x).trans
    (by rw [PadicTest.twistHom_apply]; exact (genericRingMap_algebraMap (c := c) f x).symm)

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
            (RingHom.congr_fun (genericRingMap_twistHom g f.testHom) r).symm) }

@[simp]
theorem twistHom_testHom (g : R →+* R) {P Q : HodgeTatePair p R} (f : P ⟶ Q) :
    (twistHom g f).testHom = PadicTest.twistHom g f.testHom := by
  simp [twistHom]

@[simp]
theorem twistHom_modHom_apply (g : R →+* R) {P Q : HodgeTatePair p R} (f : P ⟶ Q)
    (m : P.FreeModule) : (twistHom g f).modHom m = f.modHom m := by
  simp [twistHom]
  rfl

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
      have h₁ : (twistHom g (f₁ ≫ f₂)).modHom m = (f₁ ≫ f₂).modHom m :=
        twistHom_modHom_apply g (f₁ ≫ f₂) m
      have h₂ : (twistHom g f₁).modHom m = f₁.modHom m := twistHom_modHom_apply g f₁ m
      have h₃ : (twistHom g f₂).modHom (f₁.modHom m).snd = f₂.modHom (f₁.modHom m).snd :=
        twistHom_modHom_apply g f₂ (f₁.modHom m).snd
      have hgm : ((twist g Q).test.genericRingMap (twistHom g f₂).testHom) (f₁.modHom m).fst =
          (genericRingMap (c := Q.test) f₂.testHom) (f₁.modHom m).fst :=
        (congrArg (fun φ ↦ ((twist g Q).test.genericRingMap φ) (f₁.modHom m).fst)
          (twistHom_testHom g f₂)).trans
          (RingHom.congr_fun (genericRingMap_twistHom g f₂.testHom) (f₁.modHom m).fst)
      have hcomp := comp_modHom_apply (twistHom g f₁) (twistHom g f₂) m
      rw [h₂, h₃] at hcomp
      exact h₁.trans ((comp_modHom_apply f₁ f₂ m).trans <|
        (congrArg (fun x ↦ (x + (f₂.modHom (f₁.modHom m).snd).fst,
            (f₂.modHom (f₁.modHom m).snd).snd))
          hgm.symm).trans hcomp.symm)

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

/-- Twisting leaves the exterior algebra functor `exteriorAlg p R` naturally isomorphic to
itself (via the identity on each component). -/
noncomputable def twistExteriorAlgIso (g : R →+* R) :
    twistFunctor (p := p) g ⋙ exteriorAlg p R ≅ exteriorAlg p R :=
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
    fun {P Q} f ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦ by
      let φ₁ := LinearMap.snd ((twistFunctor g).obj Q).GenericRing
        ((twistFunctor g).obj Q).GenericRing ((twistFunctor g).obj Q).FreeModule
        ∘ₛₗ ((twistFunctor g).map f).modHom
      let φ₂ := LinearMap.snd Q.GenericRing Q.GenericRing Q.FreeModule ∘ₛₗ f.modHom
      have h : ∀ x : ExteriorAlgebra P.GenericRing P.FreeModule,
          ExteriorAlgebra.semilinearMap φ₁ x = ExteriorAlgebra.semilinearMap φ₂ x := by
        intro x
        induction x using ExteriorAlgebra.induction with
        | algebraMap r =>
          exact (ExteriorAlgebra.semilinearMap_algebraMap φ₁ r).trans
            ((congrArg (algebraMap Q.GenericRing (ExteriorAlgebra Q.GenericRing Q.FreeModule))
              ((congrArg (fun ψ ↦ (genericRingMap (c := P.test.twist g) ψ) r)
                (twistHom_testHom g f)).trans
                (RingHom.congr_fun (genericRingMap_twistHom g f.testHom) r))).trans
              (ExteriorAlgebra.semilinearMap_algebraMap φ₂ r).symm)
        | ι m =>
          exact (ExteriorAlgebra.semilinearMap_ι φ₁ m).trans
            ((congrArg (fun v : Q.GenericRing × Q.FreeModule ↦
                ExteriorAlgebra.ι Q.GenericRing v.snd) (twistHom_modHom_apply g f m)).trans
              (ExteriorAlgebra.semilinearMap_ι φ₂ m).symm)
        | add a b ha hb =>
          exact ((ExteriorAlgebra.semilinearMap φ₁).map_add a b).trans
            ((congrArg₂ (· + ·) ha hb).trans ((ExteriorAlgebra.semilinearMap φ₂).map_add a b).symm)
        | mul a b ha hb =>
          exact ((ExteriorAlgebra.semilinearMap φ₁).map_mul a b).trans
            ((congrArg₂ (· * ·) ha hb).trans ((ExteriorAlgebra.semilinearMap φ₂).map_mul a b).symm)
      exact h x

theorem twistExteriorAlgIso_hom_app_algebraMap (g : R →+* R) (P : HodgeTatePair p R)
    (r : (P.twist g).GenericRing) :
    ((twistExteriorAlgIso (p := p) g).hom.app P)
        (algebraMap (P.twist g).GenericRing
          (ExteriorAlgebra (P.twist g).GenericRing (P.twist g).FreeModule) r) =
      algebraMap P.GenericRing (ExteriorAlgebra P.GenericRing P.FreeModule) r := by
  rfl

theorem twistExteriorAlgIso_hom_app_ι (g : R →+* R) (P : HodgeTatePair p R)
    (m : (P.twist g).FreeModule) :
    ((twistExteriorAlgIso (p := p) g).hom.app P)
        (ExteriorAlgebra.ι (R := (P.twist g).GenericRing) (M := (P.twist g).FreeModule) m) =
      ExteriorAlgebra.ι (R := P.GenericRing) (M := P.FreeModule) m := by
  rfl

theorem twistExteriorAlgIso_inv_app_algebraMap (g : R →+* R) (P : HodgeTatePair p R)
    (r : P.GenericRing) :
    ((twistExteriorAlgIso (p := p) g).inv.app P)
        (algebraMap P.GenericRing (ExteriorAlgebra P.GenericRing P.FreeModule) r) =
      algebraMap (P.twist g).GenericRing
        (ExteriorAlgebra (P.twist g).GenericRing (P.twist g).FreeModule) r := by
  rfl

theorem twistExteriorAlgIso_inv_app_ι (g : R →+* R) (P : HodgeTatePair p R) (m : P.FreeModule) :
    ((twistExteriorAlgIso (p := p) g).inv.app P)
        (ExteriorAlgebra.ι (R := P.GenericRing) (M := P.FreeModule) m) =
      ExteriorAlgebra.ι (R := (P.twist g).GenericRing) (M := (P.twist g).FreeModule) m := by
  rfl

/-- Restricting the contraction 1-cocycle along `twistFunctor g` is intertwined with
`contractionCocycle p R` by `(twistExteriorAlgIso g).inv`. -/
theorem contractionCocycle_whiskerLeft_twistFunctor (g : R →+* R) {P Q : HodgeTatePair p R}
    (f : P ⟶ Q) :
    (twistExteriorAlgIso (p := p) g).inv.app P ≫
        ((contractionCocycle p R).whiskerLeft (twistFunctor g)).component f =
      (contractionCocycle p R).component f ≫ (twistExteriorAlgIso (p := p) g).inv.app Q := by
  rw [FunctorCocycle.whiskerLeft_component]
  have hmap (z : ExteriorAlgebra P.GenericRing P.FreeModule) :
      ExteriorAlgebra.semilinearMap
          (LinearMap.snd ((twistFunctor g).obj Q).GenericRing
            ((twistFunctor g).obj Q).GenericRing ((twistFunctor g).obj Q).FreeModule
            ∘ₛₗ ((twistFunctor g).map f).modHom) z =
        ExteriorAlgebra.semilinearMap
          (LinearMap.snd Q.GenericRing Q.GenericRing Q.FreeModule ∘ₛₗ f.modHom) z :=
    ConcreteCategory.congr_hom ((twistExteriorAlgIso (p := p) g).hom.naturality f) z
  ext x
  have h : ∀ x : ExteriorAlgebra P.GenericRing P.FreeModule,
      ExteriorAlgebra.semilinearContraction ((twistFunctor g).map f).modHom x =
        ExteriorAlgebra.semilinearContraction f.modHom x := by
    intro x
    induction x using ExteriorAlgebra.induction with
    | algebraMap r =>
      exact (ExteriorAlgebra.semilinearContraction_algebraMap
          ((twistFunctor g).map f).modHom r).trans
        (ExteriorAlgebra.semilinearContraction_algebraMap f.modHom r).symm
    | ι m =>
      exact (ExteriorAlgebra.semilinearContraction_ι ((twistFunctor g).map f).modHom m).trans
        ((congrArg (fun v : Q.GenericRing × Q.FreeModule ↦
            algebraMap Q.GenericRing (ExteriorAlgebra Q.GenericRing Q.FreeModule) v.fst)
          (twistHom_modHom_apply g f m)).trans
          (ExteriorAlgebra.semilinearContraction_ι f.modHom m).symm)
    | add a b ha hb =>
      exact ((ExteriorAlgebra.semilinearContraction ((twistFunctor g).map f).modHom).map_add
          a b).trans
        ((congrArg₂ (· + ·) ha hb).trans
          ((ExteriorAlgebra.semilinearContraction f.modHom).map_add a b).symm)
    | mul a b ha hb =>
      exact (ExteriorAlgebra.semilinearContraction_mul ((twistFunctor g).map f).modHom a b).trans
        ((congrArg₂ (· + ·)
            (congrArg₂ (· * ·) (congrArg CliffordAlgebra.involute (hmap a)) hb)
            (congrArg₂ (· * ·) ha (hmap b))).trans
          (ExteriorAlgebra.semilinearContraction_mul f.modHom a b).symm)
  exact (contractionCocycle_component_apply p R ((twistFunctor g).map f) x).trans
    ((h x).trans (contractionCocycle_component_apply p R f x).symm)

/-- **Twist invariance of contraction Yoneda powers.** For any `h : ℕ` and any target functor `H`
with `π₀ : exteriorAlg p R ⟶ H` and `eH : twistFunctor g ⋙ H ⟶ H` compatible with
`twistExteriorAlgIso g`, restricting `(contractionCocycle p R).totalExtClass ^ h ∘ mk₀ π₀` along
`twistFunctor g` and composing with `(twistExteriorAlgIso g).inv` and `eH` recovers the same
class in `TotalExt`. -/
theorem contractionPow_twistFunctor [HasExt.{w} (HodgeTatePair p R ⥤ AddCommGrpCat.{u})]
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
        (fun f ↦ contractionCocycle_whiskerLeft_twistFunctor g f)
    exact congrArg (DirectSum.of _ 1) hext
  have hπ : TotalExt.comp (TotalExt.mk₀ (twistExteriorAlgIso (p := p) g).inv)
        (TotalExt.comp (TotalExt.map W (TotalExt.mk₀ π₀)) (TotalExt.mk₀ eH)) =
      TotalExt.mk₀ π₀ := by
    rw [TotalExt.map_mk₀, TotalExt.mk₀_comp_mk₀, TotalExt.mk₀_comp_mk₀]
    exact congrArg TotalExt.mk₀ hπ₀
  exact TotalExt.comp_map_comp_pow_eq W hα hπ h

end TauCeti.PadicTest.HodgeTatePair
