/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.FixedVectors.Basic
public import TauCeti.RingTheory.Prismatic.FCrystal.FrobeniusModule
public import TauCeti.RingTheory.WittVector.PadicConstants
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Algebra.Category.FrobeniusModuleCat.FixedVectors.LocalRing
import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.ResidueField

/-!
# The étale realisation of F-crystals over a prism

Let `(A, I)` be a prism with Frobenius `φ`, let `L = A[1/I]`, and let `k` be a ring of
characteristic `p`. A ring homomorphism `g : L →+* W(k)` compatible with the Frobenii on `A` turns
an F-crystal `M` over `(A, I)` into an étale `φ`-module `W(k) ⊗_A M`
(`TauCeti.Prismatic.FCrystal.OverPrism.etaleModule`). Its **étale realisation** is the
`ℤ_[p]`-module of Frobenius-fixed vectors

`T(M) = (W(k) ⊗_A M)^{φ = 1}`

(`TauCeti.Prismatic.FCrystal.OverPrism.etaleRealization`). The main case is the Breuil–Kisin prism
`(𝔖, (E))` of a complete discretely valued field `K` of mixed characteristic, with `k = C♭` the
tilt of the completion of an algebraic closure of `K`: then `T(M)` is the lattice attached to a
Breuil–Kisin module `M`, with poles allowed in the Frobenius. As in Bhatt and Scholze, the
realisation is covariant.

Suppose that `k` is an algebraically closed field. Then `W(k)` is a complete local ring, its
Frobenius lifts the Frobenius of `k`, and the Frobenius-fixed Witt vectors are the `p`-adic
constants `ℤ_[p] ⊆ W(k)`. By Lang's theorem the étale `φ`-module `W(k) ⊗_A M` has a basis of fixed
vectors, so `T(M)` is a finite free `ℤ_[p]`-module, of the rank of `M` over `A` when `M` is free,
and the comparison `W(k) ⊗_{ℤ_[p]} T(M) → W(k) ⊗_A M` is an isomorphism. The functor `T` carries
short exact sequences to short exact sequences, and it is faithful when `A → W(k)` is injective.

## Main definitions

* `TauCeti.Prismatic.FCrystal.OverPrism.etaleRealization g hg`: the functor `T` from F-crystals to
  `ℤ_[p]`-modules.
* `TauCeti.Prismatic.FCrystal.OverPrism.etaleRealizationι`,
  `TauCeti.Prismatic.FCrystal.OverPrism.etaleRealizationLift`: the inclusion `T(M) → W(k) ⊗_A M`
  and its universal property.
* `TauCeti.Prismatic.FCrystal.OverPrism.etaleRealizationIsoFixedVectors`: `T` is the functor of
  fixed vectors of the étale Frobenius module `W(k) ⊗_A M`.
* `TauCeti.Prismatic.FCrystal.OverPrism.etaleRealizationComparison`: the isomorphism
  `W(k) ⊗_{ℤ_[p]} T(M) ≅ W(k) ⊗_A M`.

## Main results

* `TauCeti.Prismatic.FCrystal.OverPrism.free_etaleRealization`,
  `TauCeti.Prismatic.FCrystal.OverPrism.finite_etaleRealization`,
  `TauCeti.Prismatic.FCrystal.OverPrism.finrank_etaleRealization`: `T(M)` is finite free over
  `ℤ_[p]`, of the rank of `M` over `A` when `M` is free over `A`.
* `TauCeti.Prismatic.FCrystal.OverPrism.etaleRealization_map_injective`,
  `TauCeti.Prismatic.FCrystal.OverPrism.exact_etaleRealization_map`,
  `TauCeti.Prismatic.FCrystal.OverPrism.etaleRealization_map_surjective`: exactness of `T`.
* `TauCeti.Prismatic.FCrystal.OverPrism.faithful_etaleRealization`: `T` is faithful when
  `A → W(k)` is injective.

## References

* B. Bhatt and P. Scholze, *Prismatic F-crystals and crystalline Galois representations*,
  Camb. J. Math. 11 (2023), §§3 and 7.
* J.-M. Fontaine, *Représentations p-adiques des corps locaux I*, in *The Grothendieck
  Festschrift II*, Progr. Math. 87, Birkhäuser, 1990, §A.1.2.
* M. Kisin, *Crystalline representations and F-crystals*, in *Algebraic geometry and number
  theory*, Progr. Math. 253 (2006), §2.1.
-/

public section

noncomputable section

open CategoryTheory Function IsLocalRing Module
open scoped ChangeOfRings
open TauCeti.WittVector (padicConstants padicConstants_injective frobenius_padicConstants
  frobenius_eq_self_iff)

universe u

namespace TauCeti.Prismatic.FCrystal.OverPrism

variable {p : ℕ} [Fact p.Prime] {A L : Type u} [CommRing A] [CommRing L] [Algebra A L]
  {φ : A →+* A}

section CommRing

variable {k : Type u} [CommRing k] [CharP k p] (g : L →+* WittVector p k)
  (hg : (g.comp (algebraMap A L)).comp φ = WittVector.frobenius.comp (g.comp (algebraMap A L)))

/-- The **étale realisation** `T(M) = (W(k) ⊗_A M)^{φ = 1}` of an F-crystal `M` over `(A, φ)` with
coefficients in `L`, for a ring homomorphism `g : L →+* W(k)` compatible with the Frobenii on `A`:
the `ℤ_[p]`-module of Frobenius-fixed vectors of the étale `φ`-module `W(k) ⊗_A M`. -/
def etaleRealization : OverPrism φ L ⥤ ModuleCat.{u} ℤ_[p] :=
  etaleModule g hg ⋙
    FrobeniusModuleCat.fixedVectors (padicConstants p k) frobenius_padicConstants

/-- The inclusion `T(M) → W(k) ⊗_A M`. -/
def etaleRealizationι (M : OverPrism φ L) :
    (etaleRealization g hg).obj M →ₛₗ[padicConstants p k]
      (ModuleCat.extendScalars (g.comp (algebraMap A L))).obj M.carrier :=
  -- The body has codomain `((etaleModule g hg).obj M).carrier`. This is `W(k) ⊗_A M` by unfolding
  -- the exposed definitions `etaleModule`, `baseChange` and `toFrobeniusModuleCat`; the equality of
  -- types is `etaleModule_obj_carrier`. The declarations below are stated for `W(k) ⊗_A M` and
  -- proved by results on the Frobenius module `(etaleModule g hg).obj M`, through the same
  -- unfolding.
  ((etaleModule g hg).obj M).fixedVectorsι (padicConstants p k) frobenius_padicConstants

/-- The étale realisation is the functor of Frobenius-fixed vectors of the étale Frobenius module
`W(k) ⊗_A M`. -/
def etaleRealizationIsoFixedVectors :
    etaleRealization g hg ≅ etaleModule g hg ⋙
      FrobeniusModuleCat.fixedVectors (padicConstants p k) frobenius_padicConstants :=
  Iso.refl _

/-- Under `etaleRealizationIsoFixedVectors`, the inclusion of the fixed vectors of the étale
Frobenius module is the inclusion `T(M) → W(k) ⊗_A M`. -/
theorem fixedVectorsι_etaleRealizationIsoFixedVectors_hom_app (M : OverPrism φ L)
    (x : (etaleRealization g hg).obj M) :
    ((etaleModule g hg).obj M).fixedVectorsι (padicConstants p k) frobenius_padicConstants
        ((etaleRealizationIsoFixedVectors g hg).hom.app M x) =
      etaleRealizationι g hg M x :=
  (rfl)

/-- Under `etaleRealizationIsoFixedVectors`, the inclusion `T(M) → W(k) ⊗_A M` is the inclusion of
the fixed vectors of the étale Frobenius module. -/
theorem etaleRealizationι_etaleRealizationIsoFixedVectors_inv_app (M : OverPrism φ L)
    (x : (FrobeniusModuleCat.fixedVectors (padicConstants p k) frobenius_padicConstants).obj
      ((etaleModule g hg).obj M)) :
    etaleRealizationι g hg M ((etaleRealizationIsoFixedVectors g hg).inv.app M x) =
      ((etaleModule g hg).obj M).fixedVectorsι (padicConstants p k) frobenius_padicConstants x :=
  (rfl)

theorem etaleRealizationι_injective (M : OverPrism φ L) :
    Injective (etaleRealizationι g hg M) :=
  FrobeniusModuleCat.fixedVectorsι_injective _ _ _

/-- The image of `T(M)` in `W(k) ⊗_A M` consists of the vectors fixed by the Frobenius. -/
theorem mem_range_etaleRealizationι_iff (M : OverPrism φ L)
    {x : (ModuleCat.extendScalars (g.comp (algebraMap A L))).obj M.carrier} :
    x ∈ Set.range (etaleRealizationι g hg M) ↔ ((etaleModule g hg).obj M).frobenius x = x :=
  FrobeniusModuleCat.mem_range_fixedVectorsι_iff _ _ ((etaleModule g hg).obj M)

/-- The elements of `T(M)` are fixed by the Frobenius of `W(k) ⊗_A M`. -/
@[simp]
theorem frobenius_etaleRealizationι (M : OverPrism φ L) (x : (etaleRealization g hg).obj M) :
    ((etaleModule g hg).obj M).frobenius (etaleRealizationι g hg M x) =
      etaleRealizationι g hg M x :=
  FrobeniusModuleCat.frobenius_fixedVectorsι _ _ ((etaleModule g hg).obj M) x

section Lift

variable {M : OverPrism φ L} {P : Type*} [AddCommGroup P] [Module ℤ_[p] P]
  (h : P →ₛₗ[padicConstants p k]
    (ModuleCat.extendScalars (g.comp (algebraMap A L))).obj M.carrier)
  (hF : ∀ x, ((etaleModule g hg).obj M).frobenius (h x) = h x)

/-- **Universal property of the étale realisation.** A map `h : P → W(k) ⊗_A M` from a
`ℤ_[p]`-module, semilinear along `ℤ_[p] → W(k)` and with values in the vectors fixed by the
Frobenius, factors through a `ℤ_[p]`-linear map `P → T(M)`. -/
def etaleRealizationLift : P →ₗ[ℤ_[p]] (etaleRealization g hg).obj M :=
  FrobeniusModuleCat.fixedVectorsLift (M := (etaleModule g hg).obj M) frobenius_padicConstants h hF

@[simp]
theorem etaleRealizationι_etaleRealizationLift (x : P) :
    etaleRealizationι g hg M (etaleRealizationLift g hg h hF x) = h x :=
  FrobeniusModuleCat.fixedVectorsι_fixedVectorsLift (M := (etaleModule g hg).obj M) _ h hF x

end Lift

/-- The map `T(α)` induced by a morphism `α : M ⟶ N` is the restriction of
`W(k) ⊗_A M → W(k) ⊗_A N`. -/
@[simp]
theorem etaleRealizationι_map {M N : OverPrism φ L} (α : M ⟶ N)
    (x : (etaleRealization g hg).obj M) :
    etaleRealizationι g hg N ((etaleRealization g hg).map α x) =
      (ModuleCat.extendScalars (g.comp (algebraMap A L))).map α.hom.hom
        (etaleRealizationι g hg M x) :=
  (FrobeniusModuleCat.fixedVectorsι_map _ _ ((etaleModule g hg).map α) x).trans
    (congrArg (fun f ↦ f.hom (etaleRealizationι g hg M x)) (etaleModule_map_hom_f g hg α))

variable {M N P : OverPrism φ L}

/-- `T` carries short exact sequences of F-crystals to short exact sequences: injectivity on the
left. -/
theorem etaleRealization_map_injective {α : M ⟶ N} {β : N ⟶ P} (hα : Injective α.hom.hom)
    (h : Exact α.hom.hom β.hom.hom) (hβ : Surjective β.hom.hom) :
    Injective ((etaleRealization g hg).map α) :=
  FrobeniusModuleCat.fixedVectors_map_injective _ _ (etaleModule_map_injective g hg hα h hβ)

/-- `T` carries short exact sequences of F-crystals to short exact sequences: exactness in the
middle. -/
theorem exact_etaleRealization_map {α : M ⟶ N} {β : N ⟶ P} (hα : Injective α.hom.hom)
    (h : Exact α.hom.hom β.hom.hom) (hβ : Surjective β.hom.hom) :
    Exact ((etaleRealization g hg).map α) ((etaleRealization g hg).map β) :=
  FrobeniusModuleCat.exact_fixedVectors_map _ _ (etaleModule_map_injective g hg hα h hβ)
    (exact_etaleModule_map g hg h hβ)

end CommRing

section IsAlgClosed

variable {k : Type u} [Field k] [CharP k p] [IsAlgClosed k] (g : L →+* WittVector p k)
  (hg : (g.comp (algebraMap A L)).comp φ = WittVector.frobenius.comp (g.comp (algebraMap A L)))

/-- The Frobenius of `W(k)` lifts the first power of the Frobenius of the residue field. -/
private theorem residue_frobenius_pow_one (x : WittVector p k) :
    residue _ (WittVector.frobenius x) = residue _ x ^ p ^ 1 := by
  rw [pow_one, WittVector.residue_frobenius]

omit [IsAlgClosed k] in
private theorem mem_range_of_frobenius_eq (x : WittVector p k)
    (hx : WittVector.frobenius x = x) : x ∈ (padicConstants p k).range :=
  frobenius_eq_self_iff.mp hx

variable (M : OverPrism φ L)

/-- The étale realisation of an F-crystal is a free `ℤ_[p]`-module. -/
instance free_etaleRealization : Module.Free ℤ_[p] ((etaleRealization g hg).obj M) :=
  FrobeniusModuleCat.free_fixedVectors (maximalIdeal _).fg_of_isNoetherianRing one_ne_zero
    residue_frobenius_pow_one ((etaleModule g hg).obj M) _ padicConstants_injective
    mem_range_of_frobenius_eq

/-- The étale realisation of an F-crystal is a finite `ℤ_[p]`-module. -/
instance finite_etaleRealization : Module.Finite ℤ_[p] ((etaleRealization g hg).obj M) :=
  FrobeniusModuleCat.finite_fixedVectors (maximalIdeal _).fg_of_isNoetherianRing one_ne_zero
    residue_frobenius_pow_one ((etaleModule g hg).obj M) _ padicConstants_injective
    mem_range_of_frobenius_eq

/-- **The rank of the étale realisation.** The `ℤ_[p]`-rank of `T(M)` is the rank of `M` over `A`,
for `M` free over `A`. -/
theorem finrank_etaleRealization [Module.Free A M.carrier] :
    finrank ℤ_[p] ((etaleRealization g hg).obj M) = finrank A M.carrier := by
  have := g.comp (algebraMap A L) |>.domain_nontrivial
  let := (g.comp (algebraMap A L)).toAlgebra
  refine (FrobeniusModuleCat.finrank_fixedVectors (maximalIdeal _).fg_of_isNoetherianRing
    one_ne_zero residue_frobenius_pow_one ((etaleModule g hg).obj M) _ padicConstants_injective
    mem_range_of_frobenius_eq).trans ?_
  -- The carrier of `(etaleModule g hg).obj M` is `W(k) ⊗_A M` by the unfolding explained at
  -- `etaleRealizationι`, and this is the tensor product for the algebra structure above, by
  -- definition of `ModuleCat.extendScalars`.
  exact Module.finrank_baseChange (R := WittVector p k) (S := A) (M' := M.carrier)

/-- **The comparison isomorphism** `W(k) ⊗_{ℤ_[p]} T(M) ≅ W(k) ⊗_A M`, `w ⊗ x ↦ w • x`. -/
def etaleRealizationComparison :
    (ModuleCat.extendScalars.{0, u, u} (padicConstants p k)).obj ((etaleRealization g hg).obj M) ≅
      (ModuleCat.extendScalars (g.comp (algebraMap A L))).obj M.carrier :=
  -- The target of `fixedVectorsComparison` is the carrier of `(etaleModule g hg).obj M`, which is
  -- `W(k) ⊗_A M` by the unfolding explained at `etaleRealizationι`.
  @asIso _ _ _ _ (((etaleModule g hg).obj M).fixedVectorsComparison (padicConstants p k)
      frobenius_padicConstants)
    (FrobeniusModuleCat.isIso_fixedVectorsComparison_of_residue_eq_pow
      (maximalIdeal _).fg_of_isNoetherianRing one_ne_zero residue_frobenius_pow_one
      ((etaleModule g hg).obj M) frobenius_padicConstants padicConstants_injective
      mem_range_of_frobenius_eq)

@[simp]
theorem etaleRealizationComparison_hom_tmul (w : WittVector p k)
    (x : (etaleRealization g hg).obj M) :
    (etaleRealizationComparison g hg M).hom (w ⊗ₜ[ℤ_[p],padicConstants p k] x) =
      w • etaleRealizationι g hg M x :=
  FrobeniusModuleCat.fixedVectorsComparison_tmul _ _ ((etaleModule g hg).obj M) w x

variable {M} {N P : OverPrism φ L}

/-- The comparison isomorphism is natural in the F-crystal. -/
@[reassoc]
theorem etaleRealizationComparison_hom_naturality (α : M ⟶ N) :
    (ModuleCat.extendScalars.{0, u, u} (padicConstants p k)).map ((etaleRealization g hg).map α) ≫
        (etaleRealizationComparison g hg N).hom =
      (etaleRealizationComparison g hg M).hom ≫
        (ModuleCat.extendScalars (g.comp (algebraMap A L))).map α.hom.hom :=
  (FrobeniusModuleCat.fixedVectorsComparison_naturality (padicConstants p k)
    frobenius_padicConstants ((etaleModule g hg).map α)).trans
      (congrArg _ (etaleModule_map_hom_f g hg α))

/-- `T` carries a surjective morphism of F-crystals to a surjective map. -/
theorem etaleRealization_map_surjective {β : N ⟶ P} (hβ : Surjective β.hom.hom) :
    Surjective ((etaleRealization g hg).map β) :=
  FrobeniusModuleCat.fixedVectors_map_surjective (maximalIdeal _).fg_of_isNoetherianRing
    one_ne_zero residue_frobenius_pow_one _ (etaleModule_map_surjective g hg hβ)

/-- The étale realisation is faithful when `A → W(k)` is injective. -/
theorem faithful_etaleRealization (hinj : Injective (g.comp (algebraMap A L))) :
    (etaleRealization g hg).Faithful where
  map_injective {M N} α β h := by
    have h' := (FrobeniusModuleCat.fixedVectors_map_bijective_of_residue_eq_pow
      (maximalIdeal _).fg_of_isNoetherianRing one_ne_zero residue_frobenius_pow_one
      ((etaleModule g hg).obj M) frobenius_padicConstants padicConstants_injective
      mem_range_of_frobenius_eq ((etaleModule g hg).obj N)).injective h
    have h'' := (etaleModule_map_hom_f g hg α).symm.trans
      ((congrArg (fun f ↦ f.hom.f) h').trans (etaleModule_map_hom_f g hg β))
    let := (g.comp (algebraMap A L)).toAlgebra
    have : FaithfulSMul A (WittVector p k) := (faithfulSMul_iff_algebraMap_injective A _).2 hinj
    -- `ModuleCat.extendScalars` maps `f` to `f.hom.baseChange W(k)`, by definition.
    exact RingHom.BaseChangeIdentifiedFiniteProjectiveModules.hom_ext <| ModuleCat.hom_ext <|
      (LinearMap.baseChange_inj (S := WittVector p k) (f := α.hom.hom.hom)
        (g := β.hom.hom.hom)).mp <| congrArg ModuleCat.Hom.hom h''

end IsAlgClosed

end TauCeti.Prismatic.FCrystal.OverPrism
