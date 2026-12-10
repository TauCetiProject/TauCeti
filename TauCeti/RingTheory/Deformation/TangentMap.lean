/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Deformation.PredeformationFunctor

/-!
# The differential of a morphism of predeformation functors

A morphism `η : F ⟶ G` of predeformation functors has a *differential* `dη : T_F → T_G`, its
component at the dual numbers `k[ε]`. When `F` and `G` satisfy Schlessinger's condition (H2), so
that their tangent spaces are `k`-vector spaces, the differential is `k`-linear (Stacks,
Definition 90.12.3 (06II) and Lemma 90.12.4 (06IJ)): the sum and the scalar multiples on a tangent
space are images under maps out of `k[ε] ×_k k[ε]` and `k[ε]`, and `η` commutes with these maps by
naturality. The differential is functorial in `η`.

The tangent space is what Schlessinger's theory of hulls measures: a hull of `F` is a versal
formal element whose differential is bijective, and the finiteness condition (H3) asks `T_F` to be
finite-dimensional.

The basic morphisms are those between the functors `h_R` of morphisms out of a `Λ`-algebra `R`
over `k`: a morphism `f : R ⟶ S` gives `h_S ⟶ h_R` by precomposition. Under the identification of
the tangent space of `h_R` with the derivations `Der_Λ(R, k)`, its differential is precomposition
of derivations with `f`, so it runs `Der_Λ(S, k) → Der_Λ(R, k)`, opposite to `f`.

## Main definitions

* `TauCeti.Deformation.PredeformationFunctor.tangentMap η`: the differential `T_F →ₗ[k] T_G` of a
  morphism `η : F ⟶ G` of predeformation functors satisfying (H2).
* `TauCeti.Deformation.prorepMap f`: the morphism `h_S ⟶ h_R` given by precomposition with
  `f : R ⟶ S`.

## Main results

* `TauCeti.Deformation.PredeformationFunctor.prodEquiv_app`: under (H2), a morphism commutes with
  the identifications `F(A' ×_k k[ε]) ≃ F(A') × T_F`.
* `TauCeti.Deformation.PredeformationFunctor.tangentMap_id` and `tangentMap_comp`: functoriality of
  the differential.
* `TauCeti.Deformation.prorepTangentSpaceEquiv_tangentMap_prorepMap`: the differential of
  `h_S ⟶ h_R` is precomposition of derivations with `f`.

## References

* [Stacks Project, Section 90.12 (06IF)](https://stacks.math.columbia.edu/tag/06IF)
* M. Schlessinger, *Functors of Artin rings*, Trans. Amer. Math. Soc. 130 (1968), 208–222.
-/

public section

open CategoryTheory Limits Opposite

universe w u v

namespace TauCeti.Deformation

open ArtinLocalAlg

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]

namespace PredeformationFunctor

variable {F G H : PredeformationFunctor.{w} Λ k}

/-- A morphism of predeformation functors commutes with scalar multiplication on tangent spaces.
This needs no hypothesis on `F` or `G`: the scalings of `k[ε]` act on every predeformation
functor. -/
private theorem app_smul (η : F ⟶ G) (c : k) (v : F.TangentSpace) :
    η.hom.app (dualNumbers Λ k) (c • v) = c • (η.hom.app (dualNumbers Λ k) v : G.TangentSpace) := by
  rw [smul_def, smul_def, η.hom.naturality_apply]

variable [F.SatisfiesH2] [G.SatisfiesH2] [H.SatisfiesH2]

/-- Under (H2), a morphism of predeformation functors commutes with the identification
`F(A' ×_k k[ε]) ≃ F(A') × T_F`. -/
theorem prodEquiv_app (η : F ⟶ G) (A' : ArtinLocalAlg Λ k)
    (x : F.obj.obj (pullback (toResidue A') (toResidue (dualNumbers Λ k))
      (toResidue_surjective _))) :
    G.prodEquiv A' (η.hom.app _ x) = Prod.map (η.hom.app A') (η.hom.app (dualNumbers Λ k))
      (F.prodEquiv A' x) := by
  rw [prodEquiv_apply, prodEquiv_apply, ← η.hom.naturality_apply, ← η.hom.naturality_apply,
    Prod.map_apply]

/-- A morphism of predeformation functors satisfying (H2) commutes with addition on tangent
spaces. Stacks, Lemma 90.12.4 (06IJ). -/
private theorem app_add (η : F ⟶ G) (v w : F.TangentSpace) :
    η.hom.app (dualNumbers Λ k) (v + w) =
      (η.hom.app (dualNumbers Λ k) v : G.TangentSpace) + η.hom.app (dualNumbers Λ k) w := by
  have hx := prodEquiv_app η (dualNumbers Λ k) ((F.prodEquiv (dualNumbers Λ k)).symm (v, w))
  rw [Equiv.apply_symm_apply, Prod.map_apply, ← Equiv.eq_symm_apply] at hx
  rw [add_def, add_def, η.hom.naturality_apply, hx]

/-- The *differential* `dη : T_F → T_G` of a morphism `η : F ⟶ G` of predeformation functors
satisfying (H2): the component of `η` at the dual numbers `k[ε]`, which is `k`-linear. Stacks,
Definition 90.12.3 (06II) and Lemma 90.12.4 (06IJ). -/
def tangentMap (η : F ⟶ G) : F.TangentSpace →ₗ[k] G.TangentSpace where
  toFun := η.hom.app (dualNumbers Λ k)
  map_add' := app_add η
  map_smul' := app_smul η

/-- The differential of `η` is the component of `η` at the dual numbers. -/
@[simp]
theorem tangentMap_apply (η : F ⟶ G) (v : F.TangentSpace) :
    tangentMap η v = η.hom.app (dualNumbers Λ k) v :=
  (rfl)

/-- As a function, the differential of `η` is the component of `η` at the dual numbers. -/
theorem coe_tangentMap (η : F ⟶ G) : ⇑(tangentMap η) = η.hom.app (dualNumbers Λ k) :=
  (rfl)

/-- The differential of the identity is the identity. -/
@[simp]
theorem tangentMap_id : tangentMap (𝟙 F) = LinearMap.id :=
  (rfl)

/-- The differential of a composite is the composite of the differentials. -/
@[simp]
theorem tangentMap_comp (η : F ⟶ G) (θ : G ⟶ H) :
    tangentMap (η ≫ θ) = tangentMap θ ∘ₗ tangentMap η :=
  (rfl)

end PredeformationFunctor

open PredeformationFunctor

section Prorep

variable {R S T : Over (CommAlgCat.of Λ k)}

/-- The morphism `h_S ⟶ h_R` of predeformation functors given by precomposition with a morphism
`f : R ⟶ S` of `Λ`-algebras over `k`. -/
def prorepMap (f : R ⟶ S) : prorep S ⟶ prorep R :=
  ObjectProperty.homMk (Functor.whiskerLeft _ (coyoneda.map f.op))

/-- The morphism `h_S ⟶ h_R` takes a point `x : S ⟶ A` to `f ≫ x`. -/
@[simp]
theorem prorepMap_hom_app_apply (f : R ⟶ S) {A : ArtinLocalAlg Λ k}
    (x : (prorep S).obj.obj A) : (prorepMap f).hom.app A x = f ≫ x :=
  (rfl)

/-- The algebra map of the image of a point `x` of `h_S` under `h_S ⟶ h_R` is the composite of the
algebra maps of `f` and `x`. Not a `simp` lemma, as `prorepMap_hom_app_apply` rewrites its left
side; it is used before that rewrite, because `Over.comp_left` does not apply to `f ≫ x`, in which
`x` is an `Over` morphism only after unfolding `prorep`. -/
theorem prorepMap_hom_app_left_hom_apply (f : R ⟶ S) {A : ArtinLocalAlg Λ k}
    (x : (prorep S).obj.obj A) (r : R.left) :
    ((prorepMap f).hom.app A x).left.hom r = x.left.hom (f.left.hom r) :=
  (rfl)

/-- Precomposition with the identity is the identity. -/
@[simp]
theorem prorepMap_id : prorepMap (𝟙 R) = 𝟙 (prorep R) := by
  ext A x
  exact Category.id_comp x

/-- Precomposition with a composite `f ≫ g` is precomposition with `g`, then with `f`. -/
@[simp]
theorem prorepMap_comp (f : R ⟶ S) (g : S ⟶ T) :
    prorepMap (f ≫ g) = prorepMap g ≫ prorepMap f := by
  ext A x
  exact Category.assoc f g x

end Prorep

section Tangent

variable {R S : Type v} [CommRing R] [Algebra Λ R] [Algebra R k] [IsScalarTower Λ R k]
  [CommRing S] [Algebra Λ S] [Algebra S k] [IsScalarTower Λ S k]

/-- **The differential of `h_S ⟶ h_R` is precomposition of derivations.** For a `Λ`-algebra map
`f : R → S` compatible with the points `R → k` and `S → k`, the differential of the precomposition
`h_S ⟶ h_R` takes the tangent vector of a derivation `D : S → k` to that of `D ∘ f`, under the
identification `prorepTangentSpaceEquiv` of tangent spaces with derivations. In particular it
runs opposite to `f`. -/
theorem prorepTangentSpaceEquiv_tangentMap_prorepMap (f : R →ₐ[Λ] S)
    (hf : (IsScalarTower.toAlgHom Λ S k).comp f = IsScalarTower.toAlgHom Λ R k)
    (v : (prorep (Over.mk (CommAlgCat.ofHom (IsScalarTower.toAlgHom Λ S k)))).TangentSpace)
    (r : R) :
    prorepTangentSpaceEquiv R (tangentMap (prorepMap (Over.homMk (CommAlgCat.ofHom f)
      (CommAlgCat.hom_ext hf) : Over.mk (CommAlgCat.ofHom (IsScalarTower.toAlgHom Λ R k)) ⟶
        Over.mk (CommAlgCat.ofHom (IsScalarTower.toAlgHom Λ S k)))) v) r =
      prorepTangentSpaceEquiv S v (f r) := by
  rw [prorepTangentSpaceEquiv_apply, prorepTangentSpaceEquiv_apply, tangentMap_apply,
    prorepMap_hom_app_left_hom_apply]
  simp only [Over.homMk_left, CommAlgCat.hom_ofHom]

end Tangent

end TauCeti.Deformation
