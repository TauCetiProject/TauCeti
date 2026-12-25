/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.RingTheory.Prismatic.FCrystal.EtaleRealization.Basic
public import TauCeti.RingTheory.WittVector.Action

/-!
# The Galois action on the étale realisation of an F-crystal

Let `M` be an F-crystal over `(A, φ)` with coefficients in `L`, let `g : L →+* W(k)` be compatible
with the Frobenii on `A`, and let `G` be a monoid acting on `k` by ring endomorphisms, hence on
`W(k)`, and fixing the image of `L`. The action `γ (w ⊗ m) = γ w ⊗ m` of `G` on `W(k) ⊗_A M`
(`TauCeti.Prismatic.FCrystal.OverPrism.galoisMap`) is semilinear and commutes with the Frobenius, so
`G` acts on the étale realisation `T(M) = (W(k) ⊗_A M)^{φ = 1}`. The action is `ℤ_[p]`-linear,
because the endomorphisms of `W(k)` fix the `p`-adic constants
(`TauCeti.Prismatic.FCrystal.OverPrism.etaleRealizationRep`).

For the Breuil–Kisin prism of a `p`-adic field `K` with uniformizer `π`, `k = C♭` and
`g : u ↦ [π♭]`, the elements of the Galois group of `K` that fix the image of `L` include those
fixing all the chosen `p`-power roots of `π`, that is, the absolute Galois group of
`K_∞ = K(π^{1/p^∞})`. This gives the `ℤ_[p][G_{K_∞}]`-module of a Breuil–Kisin module.

The comparison `W(k) ⊗_{ℤ_[p]} T(M) → W(k) ⊗_A M` is equivariant for the diagonal action on the
source, and the maps `T(α)` are equivariant.

## Main definitions

* `TauCeti.Prismatic.FCrystal.OverPrism.galoisMap`: the semilinear action on `W(k) ⊗_A M`.
* `TauCeti.Prismatic.FCrystal.OverPrism.etaleRealizationRep`: the representation of `G` on `T(M)`.

## Main results

* `TauCeti.Prismatic.FCrystal.OverPrism.galoisMap_frobenius`: the action commutes with the
  Frobenius of the étale `φ`-module.
* `TauCeti.Prismatic.FCrystal.OverPrism.isIntertwiningMap_etaleRealization_map`: the maps `T(α)`
  are equivariant.
* `TauCeti.Prismatic.FCrystal.OverPrism.etaleRealizationComparison_hom_smul_tmul`: the comparison
  isomorphism is equivariant.

## References

* B. Bhatt and P. Scholze, *Prismatic F-crystals and crystalline Galois representations*,
  Camb. J. Math. 11 (2023), §7.
* M. Kisin, *Crystalline representations and F-crystals*, in *Algebraic geometry and number
  theory*, Progr. Math. 253 (2006), §2.1.
-/

public section

noncomputable section

open CategoryTheory
open scoped ChangeOfRings
open TauCeti.WittVector (padicConstants frobenius_padicConstants)

universe u

namespace TauCeti.Prismatic.FCrystal.OverPrism

variable {p : ℕ} [Fact p.Prime] {A L : Type u} [CommRing A] [CommRing L] [Algebra A L]
  {φ : A →+* A} {k : Type u} [CommRing k] (g : L →+* WittVector p k)
  {G : Type*} [Monoid G] [MulSemiringAction G k]

section GaloisMap

variable (hG : ∀ (γ : G) (s : L), γ • g s = g s) (γ : G)

/-- The action of `γ` on `W(k) ⊗_A M`, `w ⊗ m ↦ γ w ⊗ m`, for `γ` fixing the image of `L` in
`W(k)`. It is semilinear along the action of `γ` on `W(k)`. -/
def galoisMap (M : ModuleCat.{u} A) :
    (ModuleCat.extendScalars (g.comp (algebraMap A L))).obj M
      →ₛₗ[MulSemiringAction.toRingHom G (WittVector p k) γ]
      (ModuleCat.extendScalars (g.comp (algebraMap A L))).obj M :=
  ModuleCat.ExtendScalars.mapSemilinear (σ := RingHom.id A) _
    (RingHom.ext fun a ↦ hG γ (algebraMap A L a)) LinearMap.id

@[simp]
theorem galoisMap_tmul (M : ModuleCat.{u} A) (w : WittVector p k) (m : M) :
    galoisMap g hG γ M (w ⊗ₜ[A,g.comp (algebraMap A L)] m) =
      (γ • w) ⊗ₜ[A,g.comp (algebraMap A L)] m :=
  ModuleCat.ExtendScalars.mapSemilinear_tmul _ _ w m

/-- The action of `G` on `W(k) ⊗_A M` fixes the image of `L ⊗_A M`. -/
@[simp]
theorem galoisMap_coeffMap (M : ModuleCat.{u} A)
    (y : (ModuleCat.extendScalars (algebraMap A L)).obj M) :
    galoisMap g hG γ M (coeffMap g M y) = coeffMap g M y := by
  have : RingHomCompTriple g (MulSemiringAction.toRingHom G (WittVector p k) γ) g :=
    ⟨RingHom.ext (hG γ)⟩
  have h : (galoisMap g hG γ M).comp (coeffMap g M) = coeffMap g M :=
    LinearMap.ext_on_range (ModuleCat.ExtendScalars.span_range_oneTmul (algebraMap A L) M)
      fun m ↦ by
        rw [LinearMap.comp_apply, coeffMap_oneTmul]
        exact ModuleCat.ExtendScalars.mapSemilinear_oneTmul _ _ m
  exact LinearMap.congr_fun h y

theorem galoisMap_one_apply (M : ModuleCat.{u} A)
    (x : (ModuleCat.extendScalars (g.comp (algebraMap A L))).obj M) :
    galoisMap g hG 1 M x = x := by
  have key (w : WittVector p k) (m : M) : galoisMap g hG 1 M (w ⊗ₜ[A,g.comp (algebraMap A L)] m) =
      w ⊗ₜ[A,g.comp (algebraMap A L)] m := by
    refine (galoisMap_tmul g hG 1 M w m).trans ?_
    rw [one_smul]
  induction x using TensorProduct.inductionOn with
  | tmul w m => exact key w m
  | add x y hx hy => exact (map_add (galoisMap g hG 1 M) x y).trans (congrArg₂ (· + ·) hx hy)

theorem galoisMap_mul_apply (γ' : G) (M : ModuleCat.{u} A)
    (x : (ModuleCat.extendScalars (g.comp (algebraMap A L))).obj M) :
    galoisMap g hG (γ * γ') M x = galoisMap g hG γ M (galoisMap g hG γ' M x) := by
  have key (w : WittVector p k) (m : M) :
      galoisMap g hG (γ * γ') M (w ⊗ₜ[A,g.comp (algebraMap A L)] m) =
        galoisMap g hG γ M (galoisMap g hG γ' M (w ⊗ₜ[A,g.comp (algebraMap A L)] m)) := by
    refine (galoisMap_tmul g hG _ M w m).trans ?_
    rw [mul_smul]
    exact ((congrArg _ (galoisMap_tmul g hG γ' M w m)).trans (galoisMap_tmul g hG γ M _ m)).symm
  induction x using TensorProduct.inductionOn with
  | tmul w m => exact key w m
  | add x y hx hy =>
    refine (map_add (galoisMap g hG (γ * γ') M) x y).trans ((congrArg₂ (· + ·) hx hy).trans ?_)
    exact ((congrArg _ (map_add (galoisMap g hG γ' M) x y)).trans
      (map_add (galoisMap g hG γ M) _ _)).symm

/-- The action of `G` is natural in the module. -/
theorem galoisMap_map {M N : ModuleCat.{u} A} (α : M ⟶ N)
    (x : (ModuleCat.extendScalars (g.comp (algebraMap A L))).obj M) :
    galoisMap g hG γ N ((ModuleCat.extendScalars _).map α x) =
      (ModuleCat.extendScalars _).map α (galoisMap g hG γ M x) := by
  let F := (ModuleCat.extendScalars (g.comp (algebraMap A L))).map α
  have key (w : WittVector p k) (m : M) :
      galoisMap g hG γ N (F (w ⊗ₜ[A,g.comp (algebraMap A L)] m)) =
        F (galoisMap g hG γ M (w ⊗ₜ[A,g.comp (algebraMap A L)] m)) := by
    refine (congrArg _ (ModuleCat.ExtendScalars.map_tmul _ α w m)).trans ?_
    refine (galoisMap_tmul g hG γ N w (α m)).trans ?_
    exact ((congrArg F (galoisMap_tmul g hG γ M w m)).trans
      (ModuleCat.ExtendScalars.map_tmul _ α (γ • w) m)).symm
  induction x using TensorProduct.inductionOn with
  | tmul w m => exact key w m
  | add x y hx hy =>
    refine (congrArg _ (map_add F.hom x y)).trans ((map_add (galoisMap g hG γ N) _ _).trans ?_)
    refine (congrArg₂ (· + ·) hx hy).trans ?_
    exact ((congrArg F (map_add (galoisMap g hG γ M) x y)).trans (map_add F.hom _ _)).symm

variable
  (hg : (g.comp (algebraMap A L)).comp φ = WittVector.frobenius.comp (g.comp (algebraMap A L)))

/-- The action of `G` commutes with the Frobenius of the étale `φ`-module of an F-crystal. -/
theorem galoisMap_frobenius (M : OverPrism φ L)
    (x : (ModuleCat.extendScalars (g.comp (algebraMap A L))).obj M.carrier) :
    galoisMap g hG γ M.carrier (((etaleModule g hg).obj M).frobenius x) =
      ((etaleModule g hg).obj M).frobenius (galoisMap g hG γ M.carrier x) := by
  let F := ((etaleModule g hg).obj M).frobenius
  have key (w : WittVector p k) (m : M.carrier) :
      galoisMap g hG γ M.carrier (F (w ⊗ₜ[A,g.comp (algebraMap A L)] m)) =
        F (galoisMap g hG γ M.carrier (w ⊗ₜ[A,g.comp (algebraMap A L)] m)) := by
    refine (congrArg _ (etaleModule_frobenius_tmul g hg M w m)).trans ?_
    refine ((galoisMap g hG γ M.carrier).map_smulₛₗ _ _).trans ?_
    rw [galoisMap_coeffMap, galoisMap_tmul, MulSemiringAction.toRingHom_apply,
      ← WittVector.frobenius_smul]
    exact (etaleModule_frobenius_tmul g hg M (γ • w) m).symm
  induction x using TensorProduct.inductionOn with
  | tmul w m => exact key w m
  | add x y hx hy =>
    refine (congrArg _ (map_add F x y)).trans ((map_add (galoisMap g hG γ M.carrier) _ _).trans ?_)
    refine (congrArg₂ (· + ·) hx hy).trans ?_
    exact ((congrArg F (map_add (galoisMap g hG γ M.carrier) x y)).trans (map_add F _ _)).symm

end GaloisMap

section Representation

variable [CharP k p]
  (hg : (g.comp (algebraMap A L)).comp φ = WittVector.frobenius.comp (g.comp (algebraMap A L)))
  (hG : ∀ (γ : G) (s : L), γ • g s = g s)

/-- The endomorphisms of `W(k)` induced by `G` fix the `p`-adic constants. -/
private theorem smul_padicConstants (γ : G) (z : ℤ_[p]) :
    γ • padicConstants p k z = padicConstants p k z := by
  rw [WittVector.smul_def, TauCeti.WittVector.map_padicConstants]

/-- The action of `γ` on the vectors of `T(M)`, as a map to `W(k) ⊗_A M`. -/
private def galoisMapι (γ : G) (M : OverPrism φ L) :
    (etaleRealization g hg).obj M →ₛₗ[padicConstants p k]
      (ModuleCat.extendScalars (g.comp (algebraMap A L))).obj M.carrier :=
  haveI : RingHomCompTriple (padicConstants p k) (MulSemiringAction.toRingHom G (WittVector p k) γ)
    (padicConstants p k) := ⟨RingHom.ext (smul_padicConstants γ)⟩
  (galoisMap g hG γ M.carrier).comp (etaleRealizationι g hg M)

/-- **The Galois action on the étale realisation.** A monoid `G` acting on `k` and fixing the image
of `L` in `W(k)` acts `ℤ_[p]`-linearly on `T(M) = (W(k) ⊗_A M)^{φ = 1}`, by the restriction of
`w ⊗ m ↦ γ w ⊗ m`. -/
def etaleRealizationRep (M : OverPrism φ L) :
    Representation ℤ_[p] G ((etaleRealization g hg).obj M) where
  toFun γ := etaleRealizationLift g hg (galoisMapι g hg hG γ M) fun x ↦
    (galoisMap_frobenius g hG γ hg M _).symm.trans
      (congrArg _ (frobenius_etaleRealizationι g hg M x))
  map_one' := LinearMap.ext fun x ↦ etaleRealizationι_injective g hg M <|
    (etaleRealizationι_etaleRealizationLift ..).trans (galoisMap_one_apply g hG M.carrier _)
  map_mul' γ γ' := LinearMap.ext fun x ↦ etaleRealizationι_injective g hg M <| by
    refine (etaleRealizationι_etaleRealizationLift ..).trans ?_
    refine (galoisMap_mul_apply g hG γ γ' M.carrier _).trans ?_
    refine Eq.trans ?_ (etaleRealizationι_etaleRealizationLift ..).symm
    exact congrArg (galoisMap g hG γ M.carrier)
      (etaleRealizationι_etaleRealizationLift g hg (galoisMapι g hg hG γ' M) _ x).symm

/-- The action of `G` on `T(M)` is the restriction of its action on `W(k) ⊗_A M`. -/
@[simp]
theorem etaleRealizationι_etaleRealizationRep (M : OverPrism φ L) (γ : G)
    (x : (etaleRealization g hg).obj M) :
    etaleRealizationι g hg M (etaleRealizationRep g hg hG M γ x) =
      galoisMap g hG γ M.carrier (etaleRealizationι g hg M x) :=
  etaleRealizationι_etaleRealizationLift g hg (galoisMapι g hg hG γ M) _ x

/-- The map `T(α)` induced by a morphism of F-crystals is `G`-equivariant. -/
theorem isIntertwiningMap_etaleRealization_map {M N : OverPrism φ L} (α : M ⟶ N) :
    (etaleRealizationRep g hg hG M).IsIntertwiningMap (etaleRealizationRep g hg hG N)
      ((etaleRealization g hg).map α).hom where
  isIntertwining γ x := etaleRealizationι_injective g hg N <| by
    refine (etaleRealizationι_map g hg α _).trans ?_
    rw [etaleRealizationι_etaleRealizationRep, etaleRealizationι_etaleRealizationRep]
    exact (galoisMap_map g hG γ α.hom.hom _).symm.trans
      (congrArg _ (etaleRealizationι_map g hg α x).symm)

end Representation

/-- **The comparison isomorphism is Galois-equivariant**, for the diagonal action
`w ⊗ x ↦ γ w ⊗ γ x` on `W(k) ⊗_{ℤ_[p]} T(M)` and the action `w ⊗ m ↦ γ w ⊗ m` on `W(k) ⊗_A M`. -/
theorem etaleRealizationComparison_hom_smul_tmul {k : Type u} [Field k] [CharP k p] [IsAlgClosed k]
    [MulSemiringAction G k] (g : L →+* WittVector p k)
    (hg : (g.comp (algebraMap A L)).comp φ = WittVector.frobenius.comp (g.comp (algebraMap A L)))
    (hG : ∀ (γ : G) (s : L), γ • g s = g s) (M : OverPrism φ L) (γ : G) (w : WittVector p k)
    (x : (etaleRealization g hg).obj M) :
    (etaleRealizationComparison g hg M).hom
        ((γ • w) ⊗ₜ[ℤ_[p],padicConstants p k] etaleRealizationRep g hg hG M γ x) =
      galoisMap g hG γ M.carrier
        ((etaleRealizationComparison g hg M).hom (w ⊗ₜ[ℤ_[p],padicConstants p k] x)) := by
  rw [etaleRealizationComparison_hom_tmul, etaleRealizationComparison_hom_tmul,
    etaleRealizationι_etaleRealizationRep, map_smulₛₗ, MulSemiringAction.toRingHom_apply]

end TauCeti.Prismatic.FCrystal.OverPrism
