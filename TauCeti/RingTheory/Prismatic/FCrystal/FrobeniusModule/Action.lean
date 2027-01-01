/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.MulSemiringAction
public import TauCeti.RingTheory.Prismatic.FCrystal.FrobeniusModule

/-!
# Actions on the étale Frobenius module of an F-crystal

Let `M` be an F-crystal over `(A, φ)` with coefficients in `L`, and let `g : L →+* B` intertwine `φ`
with an endomorphism `ψ` of `B` on the image of `A`. A monoid `G` acting on `B` by ring
endomorphisms and fixing the image of `L` acts on the étale Frobenius module `B ⊗_A M` by
`γ (b ⊗ m) = γ b ⊗ m` (`ModuleCat.ExtendScalars.smulLeft`). If the action on `B` commutes with `ψ`,
the action on `B ⊗_A M` commutes with the Frobenius.

## Main results

* `TauCeti.Prismatic.FCrystal.OverPrism.smulLeft_etaleModule_frobenius`: the action commutes with
  the Frobenius of the étale Frobenius module.

## References

* B. Bhatt and P. Scholze, *Prismatic F-crystals and crystalline Galois representations*,
  Camb. J. Math. 11 (2023), §7.
-/

public section

open CategoryTheory
open scoped ChangeOfRings
open ModuleCat.ExtendScalars (mapRingHom oneTmul smulLeft smulLeft_mapRingHom smulLeft_oneTmul
  span_range_oneTmul)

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
  -- The carrier of `(etaleModule g hg).obj M` is `B ⊗_A M` only by unfolding `etaleModule`. Here
  -- `F` restates the Frobenius as a map of `B ⊗_A M`, so that it composes with `S` and the rewrites
  -- below apply; `hF` and the last step use the same unfolding.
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
          mapRingHom (f := algebraMap A L) M.carrier g rfl (M.frobenius m) :=
        etaleModule_frobenius_oneTmul g hg M m
      rw [LinearMap.comp_apply, LinearMap.comp_apply, smulLeft_oneTmul, hF, smulLeft_mapRingHom]
  exact LinearMap.congr_fun h x

end TauCeti.Prismatic.FCrystal.OverPrism
