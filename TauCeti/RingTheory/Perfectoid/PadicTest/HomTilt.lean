/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PadicTest.Basic
public import TauCeti.RingTheory.Perfectoid.PreTilt.Lift
public import TauCeti.RingTheory.Perfectoid.Integral.Pi
public import Mathlib.CategoryTheory.Yoneda

/-!
# Maps into the tilts of `p`-adic tests are corepresentable

Let `R` be a `p`-adically complete ring in which `p` is not a unit, regarded as an algebra over
`W(R♭)` through Fontaine's map `θ_R`, and let `k` be a perfect `R♭`-algebra. For a `p`-adic test
`S` over `R`, maps of `R♭`-algebras `k → S♭` correspond to maps of `R`-algebras
`R ⊗_{W(R♭)} W(k) → S`, by `f ↦ (r ⊗ w ↦ r • θ_S (W(f) w))`
(`TauCeti.PreTilt.wittVectorAlgHomEquiv`). This correspondence is natural in `S`, so the functor
`S ↦ Hom_{R♭}(k, S♭)` (`TauCeti.PadicTest.homTilt k`) is corepresented on `p`-adic tests by the
`R`-algebra `R ⊗_{W(R♭)} W(k)`.

## Main definitions and results

* `TauCeti.PadicTest.homTiltEquiv`: the bijection
  `Hom_{R♭}(k, S♭) ≃ Hom_R(R ⊗_{W(R♭)} W(k), S)` at a test.
* `TauCeti.PadicTest.homTiltEquiv_apply_tmul`: it sends `f` to `r ⊗ w ↦ r • θ_S (W(f) w)`.
* `TauCeti.PadicTest.homTiltIso`: the natural isomorphism
  `homTilt k ≅ algFunctor ⋙ coyoneda.obj (op (R ⊗_{W(R♭)} W(k)))`.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral p-adic Hodge theory*, Lemma 3.10.
* Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/PadicComparison/Descent/TestCovers.lean` (`New.Variety.homTiltIso`), where the base is
  the ring of integers `O_C` of `ℂ_p` and `k` is a perfect `O_C♭`-algebra.
-/

public section

open CategoryTheory Opposite
open scoped TensorProduct

universe u

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (Ideal.span {(p : R)}) R] [Algebra (WittVector p (PreTilt R p)) R]
  (hR : algebraMap (WittVector p (PreTilt R p)) R = WittVector.fontaineTheta R p)
  (k : Type u) [CommRing k] [PerfectRing k p] [Algebra (PreTilt R p) k]
  [Algebra (WittVector p (PreTilt R p)) (WittVector p k)]
  (hk : algebraMap (WittVector p (PreTilt R p)) (WittVector p k) =
    WittVector.map (algebraMap (PreTilt R p) k))

variable (p R) in
/-- The `R`-algebra `R ⊗_{W(R♭)} W(k)` corepresenting maps from `k` into tilts of tests. -/
noncomputable abbrev homTiltRepr : CommAlgCat.{u} R :=
  CommAlgCat.of R (R ⊗[WittVector p (PreTilt R p)] WittVector p k)

/-- The `W(R♭)`-algebra structure on the ring of a test through `R`. -/
private noncomputable abbrev wittAlgebra (c : PadicTest p R) :
    Algebra (WittVector p (PreTilt R p)) c.ProdRing :=
  ((algebraMap R c.ProdRing).comp (algebraMap (WittVector p (PreTilt R p)) R)).toAlgebra

omit [IsAdicComplete (Ideal.span {(p : R)}) R] in
/-- The `W(R♭)`-algebra structure on the ring of a test is the one through `R`. -/
private theorem isScalarTower_wittAlgebra (c : PadicTest p R) :
    letI := wittAlgebra c
    IsScalarTower (WittVector p (PreTilt R p)) R c.ProdRing :=
  letI := wittAlgebra c
  IsScalarTower.of_algebraMap_eq' rfl

/-- Maps of `R♭`-algebras from `k` to a tilt are ring maps compatible with the structure maps. -/
private def algHomEquivSubtype (c : PadicTest p R) :
    (k →ₐ[PreTilt R p] c.TiltRing) ≃
      {f : k →+* PreTilt c.ProdRing p //
        f.comp (algebraMap (PreTilt R p) k) = PreTilt.map p (algebraMap R c.ProdRing)} where
  toFun g := ⟨g.toRingHom, RingHom.ext g.commutes⟩
  invFun f := { f.val with commutes' := RingHom.congr_fun f.property }
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Maps into the tilt of a test.** For a test `S`, maps of `R♭`-algebras `k → S♭` correspond to
maps of `R`-algebras `R ⊗_{W(R♭)} W(k) → S`. -/
noncomputable def homTiltEquiv (c : PadicTest p R) :
    (homTilt k).obj c ≃ (homTiltRepr p R k ⟶ algFunctor.obj c) :=
  letI := wittAlgebra c
  letI := isScalarTower_wittAlgebra c
  (algHomEquivSubtype k c).trans <|
    (PreTilt.wittVectorAlgHomEquiv p k c.ProdRing R hR hk).trans
      { toFun := CommAlgCat.ofHom
        invFun := CommAlgCat.Hom.hom
        left_inv _ := rfl
        right_inv _ := rfl }

/-- `homTiltEquiv` sends `f : k → S♭` to the map `r ⊗ w ↦ r • θ_S (W(f) w)`. -/
theorem homTiltEquiv_apply_tmul (c : PadicTest p R) (f : (homTilt k).obj c) (r : R)
    (w : WittVector p k) :
    (homTiltEquiv hR k hk c f).hom (r ⊗ₜ w) =
      r • WittVector.fontaineTheta c.ProdRing p
        (WittVector.map (f : k →ₐ[PreTilt R p] c.TiltRing).toRingHom w) := by
  let := wittAlgebra c
  have := isScalarTower_wittAlgebra c
  exact PreTilt.wittVectorAlgHomEquiv_apply_tmul (p := p) (k := k) (A := c.ProdRing) (R := R) hR hk
    (algHomEquivSubtype k c f) r w

/-- **Maps into tilts of tests are corepresentable.** The functor `S ↦ Hom_{R♭}(k, S♭)` on
`p`-adic tests is isomorphic to `S ↦ Hom_R(R ⊗_{W(R♭)} W(k), S)`. -/
noncomputable def homTiltIso :
    homTilt (p := p) (R := R) k ≅ algFunctor ⋙ coyoneda.obj (op (homTiltRepr p R k)) :=
  NatIso.ofComponents (fun c ↦ (homTiltEquiv hR k hk c).toIso) fun {c d} π ↦ by
    ext f
    refine CommAlgCat.hom_ext (AlgHom.ext fun x ↦ ?_)
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r w =>
    let π' : c.ProdRing →ₐ[R] d.ProdRing := π
    let f' : k →ₐ[PreTilt R p] c.TiltRing := f
    change (homTiltEquiv hR k hk d ((tiltAlgHom (c := c) π').comp f')).hom (r ⊗ₜ w) =
      π' ((homTiltEquiv hR k hk c f').hom (r ⊗ₜ w))
    refine (homTiltEquiv_apply_tmul hR k hk d _ r w).trans ?_
    refine .trans ?_ (congrArg π' (homTiltEquiv_apply_tmul hR k hk c f' r w)).symm
    rw [map_smul]
    congr 1
    have h : ((tiltAlgHom (c := c) π').comp f').toRingHom =
        (PreTilt.map p π'.toRingHom).comp f'.toRingHom :=
      RingHom.ext fun x ↦ tiltAlgHom_apply c π' (f' x)
    rw [h, WittVector.map_comp, RingHom.comp_apply]
    exact WittVector.theta_natural π'.toRingHom _

/-- The components of `homTiltIso` are `homTiltEquiv`. -/
theorem homTiltIso_hom_app (c : PadicTest p R) (f : (homTilt k).obj c) :
    (homTiltIso hR k hk).hom.app c f = homTiltEquiv hR k hk c f :=
  (rfl)

end TauCeti.PadicTest
