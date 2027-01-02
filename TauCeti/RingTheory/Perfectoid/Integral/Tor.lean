/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.KFlat.Tor
public import TauCeti.RingTheory.Perfectoid.Integral.TensorProduct
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.RingTheory.Regular.Tor
import TauCeti.RingTheory.WittVector.Defs
import TauCeti.RingTheory.WittVector.HomEquiv
import TauCeti.RingTheory.WittVector.Primitive.Torsion

/-!
# Tor independence of the Fontaine square

For an algebra map `R → S` of integral perfectoid rings, write `A_inf(R) = W(R♭)`. The canonical
map `R ⊗^L_{A_inf(R)} A_inf(S) → S` is an isomorphism in the derived category of `R`-modules.
No completion or flatness hypothesis on the map is needed. This gives the base change square
for the relative cotangent complex.

A generator of the kernel of Fontaine's map stays regular under any map `A_inf(R) → W(k)`
for a perfect ring `k` of characteristic `p`. Thus the higher Tor groups of `W(k)` and `R` over
`A_inf(R)` vanish (`TauCeti.PreTilt.isZero_Tor_succ_fontaineTheta`). For `k = S♭`, the derived
comparison lifts `TauCeti.PreTilt.tensorWittVectorEquiv`, whose formula on
pure tensors is `r ⊗ w ↦ r • θ_S(w)`. The resulting isomorphism is
`TauCeti.PreTilt.derivedTensorWittVectorIso`.

Mathlib's ring instance on `PreTilt` requires `p` to be a nonunit. For a zero target we use
the zero ring itself as its tilt, since the inverse system is constant at zero. This also
covers zero sources, since a unital algebra over the zero ring is zero.

## References

* B. Bhatt, M. Morrow and P. Scholze, *Integral p-adic Hodge theory*, Lemma 3.13
  (the case of Fontaine's map) and Lemma 3.14.
-/

public section

noncomputable section

open CategoryTheory Limits DerivedCategory
open WittVector TauCeti.Perfectoid

universe w w' u

namespace TauCeti.PreTilt

/-- **Fontaine base change for a zero target.** The tilt of the zero ring `S` is again `S`.
The unique comparison to `S` is invertible for any base map `θ : A → R`, in particular
for the Fontaine map of a nonzero source or the unique map for a zero source. -/
theorem isIso_derivedTensorWittVector_of_subsingleton {A R S : Type u}
    [CommRing A] [CommRing R] [CommRing S] [Subsingleton S] [Algebra R S]
    (p : ℕ) [Fact p.Prime] [Algebra A (WittVector p S)]
    [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} R)]
    (θ : A →+* R) :
    IsIso (0 : (derivedExtendScalars.{u, w, w'} θ).obj
        ((singleFunctor _ 0).obj (ModuleCat.of A (WittVector p S))) ⟶
      (singleFunctor _ 0).obj (ModuleCat.of R S)) := by
  rw [isIsoZero_iff_source_target_isZero]
  exact ⟨(derivedExtendScalars θ).map_isZero ((singleFunctor _ 0).map_isZero
    (ModuleCat.isZero_of_subsingleton _)),
    (singleFunctor _ 0).map_isZero (ModuleCat.isZero_of_subsingleton _)⟩

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
  [IsIntegralPerfectoid p R] [Fact ¬IsUnit (p : R)]
  [Algebra (WittVector p (PreTilt R p)) R]

local notation "Aᵣ" => _root_.WittVector p (_root_.PreTilt R p)

variable (hR : algebraMap (WittVector p (PreTilt R p)) R = fontaineTheta R p)
  {k : Type u} [CommRing k] [CharP k p] [PerfectRing k p]
  [Algebra (WittVector p (PreTilt R p)) (WittVector p k)]

include hR in
/-- **Tor independence of the Fontaine square.** For integral perfectoid `R` and a perfect ring
`k` of characteristic `p`, the higher Tor groups of `W(k)` and `R` over `A_inf(R)` vanish for any
ring map `A_inf(R) → W(k)`. -/
theorem isZero_Tor_succ_fontaineTheta (n : ℕ) :
    IsZero (((Tor (ModuleCat.{u} Aᵣ) (n + 1)).obj (ModuleCat.of Aᵣ (WittVector p k))).obj
      (ModuleCat.of Aᵣ R)) := by
  obtain ⟨ξ, hd, hξ⟩ :=
    IsIntegralPerfectoid.exists_isDistinguished_ker_fontaineTheta_eq_span (p := p) (A := R)
  have hreg := isRegular_iff_mem_nonZeroDivisors.mpr hd.mem_nonZeroDivisors
  have hmap : IsRegular (algebraMap Aᵣ (WittVector p k) ξ) := by
    obtain ⟨g, hg⟩ := (TauCeti.WittVector.mapHomEquiv p (PreTilt R p) k).surjective
      (algebraMap Aᵣ (WittVector p k))
    rw [← hg, TauCeti.WittVector.mapHomEquiv_apply]
    exact isRegular_iff_mem_nonZeroDivisors.mpr (hd.map g).mem_nonZeroDivisors
  exact ModuleCat.isZero_Tor_succ_of_ker_eq_span_singleton
    (by rw [hR]; exact IsIntegralPerfectoid.surjective_fontaineTheta)
    (by rw [hR]; exact hξ) hreg.left.isSMulRegular
    ((isSMulRegular_algebraMap_iff (WittVector p k)).mp hmap.left.isSMulRegular) n

variable [HasDerivedCategory.{w} (ModuleCat.{u} (WittVector p (PreTilt R p)))]
  [HasDerivedCategory.{w'} (ModuleCat.{u} R)]

include hR in
/-- For a perfect ring `k` of characteristic `p`, the canonical comparison from derived to
ordinary extension of scalars along `θ_R` is an isomorphism on `W(k)`. -/
theorem isIso_derivedExtendScalarsSingleHom_app_fontaineTheta :
    IsIso (((algebraMap Aᵣ R).derivedExtendScalarsSingleHom.{u, w, w'} 0).app
      (ModuleCat.of Aᵣ (WittVector p k))) := by
  rw [RingHom.isIso_derivedExtendScalarsSingleHom_app_iff]
  intro n
  exact (isZero_Tor_succ_fontaineTheta (k := k) hR n).of_iso
    (((Tor _ (n + 1)).obj (ModuleCat.of Aᵣ (WittVector p k))).mapIso
      (ModuleCat.restrictScalarsAlgebraMapIso (R := Aᵣ) (S := R) R))

variable {S : Type u} [CommRing S] [Fact ¬IsUnit (p : S)] [Algebra R S] [IsIntegralPerfectoid p S]
  [Algebra (WittVector p (PreTilt R p)) (WittVector p (PreTilt S p))]
  (hS : algebraMap (WittVector p (PreTilt R p)) (WittVector p (PreTilt S p)) =
    WittVector.map (PreTilt.map p (algebraMap R S)))
  [Algebra (WittVector p (PreTilt R p)) S] [IsScalarTower (WittVector p (PreTilt R p)) R S]

local notation "Aₛ" => _root_.WittVector p (_root_.PreTilt S p)

/-- **Derived Fontaine base change.** Extension of scalars along `θ_R` carries `A_inf(S)`
in degree zero to `S` in degree zero. -/
def derivedTensorWittVectorIso :
    (derivedExtendScalars.{u, w, w'} (algebraMap Aᵣ R)).obj
        ((singleFunctor _ 0).obj (ModuleCat.of Aᵣ Aₛ)) ≅
      (singleFunctor _ 0).obj (ModuleCat.of R S) :=
  have := isIso_derivedExtendScalarsSingleHom_app_fontaineTheta.{w, w'} (k := PreTilt S p) hR
  asIso (((algebraMap Aᵣ R).derivedExtendScalarsSingleHom 0).app (ModuleCat.of Aᵣ Aₛ)) ≪≫
    (singleFunctor _ 0).mapIso (ModuleCat.extendScalarsAlgebraMapIso (ModuleCat.of Aᵣ Aₛ) ≪≫
      (tensorWittVectorEquiv p R S hR hS).toLinearEquiv.toModuleIso)

/-- The derived isomorphism is the canonical comparison followed by the ordinary Fontaine
isomorphism `r ⊗ w ↦ r • θ_S(w)` in degree zero. -/
@[simp]
theorem derivedTensorWittVectorIso_hom :
    (derivedTensorWittVectorIso.{w, w'} hR hS).hom =
      ((algebraMap Aᵣ R).derivedExtendScalarsSingleHom 0).app (ModuleCat.of Aᵣ Aₛ) ≫
        (singleFunctor _ 0).map ((ModuleCat.extendScalarsAlgebraMapIso (ModuleCat.of Aᵣ Aₛ)).hom ≫
          (tensorWittVectorEquiv p R S hR hS).toLinearEquiv.toModuleIso.hom) := (rfl)

end TauCeti.PreTilt
