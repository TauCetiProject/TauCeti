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
(`ModuleCat.ExtendScalars.smulLeft`) is semilinear and commutes with the Frobenius, so `G` acts on
the étale realisation `T(M) = (W(k) ⊗_A M)^{φ = 1}`. The action is `ℤ_[p]`-linear, because the
endomorphisms of `W(k)` fix the `p`-adic constants
(`TauCeti.Prismatic.FCrystal.OverPrism.etaleRealizationRep`).

For the Breuil–Kisin prism of a `p`-adic field `K` with uniformizer `π`, `k = C♭` and
`g : u ↦ [π♭]`, the elements of the Galois group of `K` that fix the image of `L` include those
fixing all the chosen `p`-power roots of `π`, that is, the absolute Galois group of
`K_∞ = K(π^{1/p^∞})`. This gives the `ℤ_[p][G_{K_∞}]`-module of a Breuil–Kisin module.

The comparison `W(k) ⊗_{ℤ_[p]} T(M) → W(k) ⊗_A M` is equivariant for the diagonal action on the
source, and the maps `T(α)` are equivariant.

## Main definitions

* `TauCeti.Prismatic.FCrystal.OverPrism.etaleRealizationRep`: the representation of `G` on `T(M)`.

## Main results

* `TauCeti.Prismatic.FCrystal.OverPrism.smulLeft_etaleModule_frobenius`: the action commutes with
  the Frobenius of the étale `φ`-module.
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
open ModuleCat.ExtendScalars (coeffMap oneTmul smulLeft smulLeft_coeffMap smulLeft_map
  smulLeft_mul_apply smulLeft_one_apply smulLeft_oneTmul span_range_oneTmul)
open TauCeti.WittVector (padicConstants)

universe u

namespace TauCeti.Prismatic.FCrystal.OverPrism

variable {A L : Type u} [CommRing A] [CommRing L] [Algebra A L] {φ : A →+* A} {G : Type*} [Monoid G]

/-- Let `G` act on `B` by ring endomorphisms which commute with `ψ` and fix the image of `L`. Then
the action `b ⊗ m ↦ γ b ⊗ m` of `G` on `B ⊗_A M` commutes with the Frobenius of the étale Frobenius
module of an F-crystal `M`. -/
theorem smulLeft_etaleModule_frobenius {B : Type u} [CommRing B] [MulSemiringAction G B]
    {ψ : B →+* B} (hψ : ∀ (γ : G) (b : B), ψ (γ • b) = γ • ψ b) (g : L →+* B)
    (hg : (g.comp (algebraMap A L)).comp φ = ψ.comp (g.comp (algebraMap A L)))
    (hG : ∀ (γ : G) (s : L), γ • g s = g s) (γ : G) (M : OverPrism φ L)
    (x : (ModuleCat.extendScalars (g.comp (algebraMap A L))).obj M.carrier) :
    smulLeft (fun γ a ↦ hG γ (algebraMap A L a)) γ M.carrier
        (((etaleModule g hg).obj M).frobenius x) =
      ((etaleModule g hg).obj M).frobenius
        (smulLeft (fun γ a ↦ hG γ (algebraMap A L a)) γ M.carrier x) := by
  let F : (ModuleCat.extendScalars (g.comp (algebraMap A L))).obj M.carrier →ₛₗ[ψ]
      (ModuleCat.extendScalars (g.comp (algebraMap A L))).obj M.carrier :=
    ((etaleModule g hg).obj M).frobenius
  let S := smulLeft (f := g.comp (algebraMap A L)) (fun γ a ↦ hG γ (algebraMap A L a)) γ M.carrier
  -- both composites are semilinear along `b ↦ ψ (γ • b) = γ • ψ b`
  have : RingHomCompTriple (MulSemiringAction.toRingHom G B γ) ψ
      (ψ.comp (MulSemiringAction.toRingHom G B γ)) := ⟨rfl⟩
  have : RingHomCompTriple ψ (MulSemiringAction.toRingHom G B γ)
      (ψ.comp (MulSemiringAction.toRingHom G B γ)) := ⟨RingHom.ext fun b ↦ (hψ γ b).symm⟩
  have h : S.comp F = F.comp S :=
    LinearMap.ext_on_range (span_range_oneTmul (g.comp (algebraMap A L)) M.carrier) fun m ↦ by
      have hF : F (oneTmul (g.comp (algebraMap A L)) M.carrier m) =
          coeffMap (algebraMap A L) g M.carrier (M.frobenius m) :=
        etaleModule_frobenius_oneTmul g hg M m
      rw [LinearMap.comp_apply, LinearMap.comp_apply, smulLeft_oneTmul, hF, smulLeft_coeffMap]
  exact LinearMap.congr_fun h x

section Representation

variable {p : ℕ} [Fact p.Prime] {k : Type u} [CommRing k] [CharP k p] [MulSemiringAction G k]
  (g : L →+* WittVector p k)
  (hg : (g.comp (algebraMap A L)).comp φ = WittVector.frobenius.comp (g.comp (algebraMap A L)))
  (hG : ∀ (γ : G) (s : L), γ • g s = g s)

/-- The action of `γ` on the vectors of `T(M)`, as a map to `W(k) ⊗_A M`. -/
private def smulLeftι (γ : G) (M : OverPrism φ L) :
    (etaleRealization g hg).obj M →ₛₗ[padicConstants p k]
      (ModuleCat.extendScalars (g.comp (algebraMap A L))).obj M.carrier :=
  haveI : RingHomCompTriple (padicConstants p k) (MulSemiringAction.toRingHom G (WittVector p k) γ)
    (padicConstants p k) := ⟨RingHom.ext (WittVector.smul_padicConstants γ)⟩
  (smulLeft (fun γ a ↦ hG γ (algebraMap A L a)) γ M.carrier).comp (etaleRealizationι g hg M)

/-- **The Galois action on the étale realisation.** A monoid `G` acting on `k` and fixing the image
of `L` in `W(k)` acts `ℤ_[p]`-linearly on `T(M) = (W(k) ⊗_A M)^{φ = 1}`, by the restriction of
`w ⊗ m ↦ γ w ⊗ m`. -/
def etaleRealizationRep (M : OverPrism φ L) :
    Representation ℤ_[p] G ((etaleRealization g hg).obj M) where
  -- `W(k) ⊗_A M` is the carrier of the étale `φ`-module only by unfolding `etaleModule`, so the
  -- identities below are chained with `Eq.trans` rather than rewritten.
  toFun γ := etaleRealizationLift g hg (smulLeftι g hg hG γ M) fun x ↦
    (smulLeft_etaleModule_frobenius WittVector.frobenius_smul g hg hG γ M _).symm.trans
      (congrArg _ (frobenius_etaleRealizationι g hg M x))
  map_one' := LinearMap.ext fun x ↦ etaleRealizationι_injective g hg M <|
    (etaleRealizationι_etaleRealizationLift ..).trans
      (smulLeft_one_apply (fun γ a ↦ hG γ (algebraMap A L a)) M.carrier _)
  map_mul' γ γ' := LinearMap.ext fun x ↦ etaleRealizationι_injective g hg M <| by
    refine (etaleRealizationι_etaleRealizationLift ..).trans ?_
    refine (smulLeft_mul_apply (fun γ a ↦ hG γ (algebraMap A L a)) γ M.carrier γ' _).trans ?_
    refine Eq.trans ?_ (etaleRealizationι_etaleRealizationLift ..).symm
    exact congrArg (smulLeft (fun γ a ↦ hG γ (algebraMap A L a)) γ M.carrier)
      (etaleRealizationι_etaleRealizationLift g hg (smulLeftι g hg hG γ' M) _ x).symm

/-- The action of `G` on `T(M)` is the restriction of its action on `W(k) ⊗_A M`. -/
@[simp]
theorem etaleRealizationι_etaleRealizationRep (M : OverPrism φ L) (γ : G)
    (x : (etaleRealization g hg).obj M) :
    etaleRealizationι g hg M (etaleRealizationRep g hg hG M γ x) =
      smulLeft (fun γ a ↦ hG γ (algebraMap A L a)) γ M.carrier (etaleRealizationι g hg M x) :=
  etaleRealizationι_etaleRealizationLift g hg (smulLeftι g hg hG γ M) _ x

/-- The map `T(α)` induced by a morphism of F-crystals is `G`-equivariant. -/
theorem isIntertwiningMap_etaleRealization_map {M N : OverPrism φ L} (α : M ⟶ N) :
    (etaleRealizationRep g hg hG M).IsIntertwiningMap (etaleRealizationRep g hg hG N)
      ((etaleRealization g hg).map α).hom where
  isIntertwining γ x := etaleRealizationι_injective g hg N <| by
    refine (etaleRealizationι_map g hg α _).trans ?_
    rw [etaleRealizationι_etaleRealizationRep, etaleRealizationι_etaleRealizationRep]
    exact (smulLeft_map (fun γ a ↦ hG γ (algebraMap A L a)) γ α.hom.hom _).symm.trans
      (congrArg _ (etaleRealizationι_map g hg α x).symm)

end Representation

/-- **The comparison isomorphism is Galois-equivariant**, for the diagonal action
`w ⊗ x ↦ γ w ⊗ γ x` on `W(k) ⊗_{ℤ_[p]} T(M)` and the action `w ⊗ m ↦ γ w ⊗ m` on `W(k) ⊗_A M`. -/
theorem etaleRealizationComparison_hom_smul_tmul {p : ℕ} [Fact p.Prime]
    {k : Type u} [Field k] [CharP k p] [IsAlgClosed k] [MulSemiringAction G k]
    (g : L →+* WittVector p k)
    (hg : (g.comp (algebraMap A L)).comp φ = WittVector.frobenius.comp (g.comp (algebraMap A L)))
    (hG : ∀ (γ : G) (s : L), γ • g s = g s) (M : OverPrism φ L) (γ : G) (w : WittVector p k)
    (x : (etaleRealization g hg).obj M) :
    (etaleRealizationComparison g hg M).hom
        ((γ • w) ⊗ₜ[ℤ_[p],padicConstants p k] etaleRealizationRep g hg hG M γ x) =
      smulLeft (fun γ a ↦ hG γ (algebraMap A L a)) γ M.carrier
        ((etaleRealizationComparison g hg M).hom (w ⊗ₜ[ℤ_[p],padicConstants p k] x)) := by
  rw [etaleRealizationComparison_hom_tmul, etaleRealizationComparison_hom_tmul,
    etaleRealizationι_etaleRealizationRep, map_smulₛₗ, MulSemiringAction.toRingHom_apply]

end TauCeti.Prismatic.FCrystal.OverPrism
