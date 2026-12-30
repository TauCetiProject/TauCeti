/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.ObjectProperty.Equivalence
public import TauCeti.RingTheory.Localization.FractionRing
public import TauCeti.RingTheory.MatlisDuality.PrincipalIdealRing
public import TauCeti.RingTheory.WittVector.Dieudonne.Module
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import TauCeti.Algebra.Module.Injective.PrincipalIdealRing
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# The dual of a Dieudonné module

Let `k` be a perfect ring of characteristic `p`, let `W = W(k)` and let `σ` be the Frobenius
automorphism of `W`. Let `E` be a `W`-module with a `σ`-semilinear automorphism `φ`. The dual of a
Dieudonné module `M` with values in `E` is the `W`-module `Hom_W(M, E)` with

`F ℓ = φ ∘ ℓ ∘ V` and `V ℓ = φ⁻¹ ∘ ℓ ∘ F`,

which is again a Dieudonné module. Two choices of `E` occur in Dieudonné theory:

* `E = K/W`, for the total ring of fractions `K` of `W` (its fraction field when `k` is a field):
  the *torsion dual* `M* = Hom_W(M, K/W)`. Over a perfect field it has the length of `M`, and it
  is an anti-equivalence of the category of Dieudonné modules of finite length with itself. The
  Dieudonné module of the Cartier dual of a finite commutative `p`-group scheme `G` is the torsion
  dual of that of `G`.
* `E = W`: the *linear dual* `Mᵗ = Hom_W(M, W)`, an anti-equivalence of the category of Dieudonné
  modules that are finite projective over `W` with itself. It corresponds in the same way to the
  Cartier duality of `p`-divisible groups.

Duality exchanges the roles of `F` and `V`: over a perfect field, `F` is bijective, respectively
nilpotent, on `M*` exactly when `V` is on `M`, and conversely. So the torsion dual exchanges the
Dieudonné modules of étale and of multiplicative groups, and preserves those of local–local groups.

## Main definitions

* `TauCeti.DieudonneModule.dual`: the dual with values in `(E, φ)`, whose underlying `W`-module is
  `Hom_W(M, E)` by `TauCeti.DieudonneModule.dualEquiv`; as a functor it is
  `TauCeti.DieudonneModule.dualFunctor`.
* `TauCeti.DieudonneModule.dualEval`: evaluation `M ⟶ (M.dual φ).dual φ`, an isomorphism
  `TauCeti.DieudonneModule.dualEvalIso` when it is bijective.
* `TauCeti.DieudonneModule.dualEquivalence`: the dual as an anti-equivalence between two classes of
  Dieudonné modules that it exchanges and on which evaluation is bijective.
* `TauCeti.DieudonneModule.torsionDual` and `TauCeti.DieudonneModule.linearDual`: the duals with
  values in `K/W` and in `W`.
* `TauCeti.DieudonneModule.torsionDualEquivalence` and
  `TauCeti.DieudonneModule.linearDualEquivalence`: the resulting anti-equivalences on the
  Dieudonné modules of finite length, over a perfect field, and on those which are finite
  projective over `W`.

## Main results

* `TauCeti.DieudonneModule.length_torsionDual`: over a perfect field, the torsion dual preserves
  lengths.
* `TauCeti.DieudonneModule.bijective_dual_F_iff` and
  `TauCeti.DieudonneModule.bijective_dual_V_iff`: when `E` is an injective cogenerator, `F` is
  bijective on the dual exactly when `V` is on `M`, and `V` exactly when `F` is. The same holds when
  evaluation `M → Hom_W(Hom_W(M, E), E)` is bijective, in particular for the linear dual of a
  Dieudonné module reflexive over `W` (`TauCeti.DieudonneModule.bijective_linearDual_F_iff`,
  `TauCeti.DieudonneModule.bijective_linearDual_V_iff`).
* `TauCeti.DieudonneModule.bijective_torsionDual_F_iff` and
  `TauCeti.DieudonneModule.bijective_torsionDual_V_iff`: over a perfect field, `F` is bijective on
  `M*` exactly when `V` is on `M`, and `V` on `M*` exactly when `F` is on `M`. The corresponding
  statements for nilpotence are
  `TauCeti.DieudonneModule.F_pow_smul_torsionDual_eq_zero_iff` and
  `TauCeti.DieudonneModule.V_pow_smul_torsionDual_eq_zero_iff`.

## References

* R. Pink, *Finite group schemes*, lecture course WS 2004/05, ETH Zürich lecture notes, §26,
  Propositions 26.1 and 26.2, and §28, Theorem 28.3, for the Cartier dual,
  <https://people.math.ethz.ch/~pink/ftp/FGS/CompleteNotes.pdf>.
* C.-F. Yu, *Introduction to Dieudonné modules and supersingular abelian varieties revisited*,
  arXiv:2603.11506, §2.1, for the dual with values in `W`.
-/

public section

noncomputable section

universe u v w

open CategoryTheory WittVector

namespace TauCeti

namespace DieudonneModule

variable (p : ℕ) [Fact p.Prime] (k : Type u)

local notation "𝕎" => WittVector p

variable {p k}

section Dual

variable [CommRing k] [CharP k p] [PerfectRing k p] {E : Type w} [AddCommGroup E]
  [Module (WittVector p k) E]
  (φ : E ≃ₛₗ[(frobeniusEquiv p k : WittVector p k →+* WittVector p k)] E)

/-! ### The dual with values in a module with a bijective Frobenius -/

/-- The **dual of a Dieudonné module** `M` with values in a `𝕎 k`-module `E` with a `σ`-semilinear
automorphism `φ`: the `𝕎 k`-linear maps `M → E`, with `F ℓ = φ ∘ ℓ ∘ V` and `V ℓ = φ⁻¹ ∘ ℓ ∘ F`.
Its elements are identified with linear maps by `TauCeti.DieudonneModule.dualEquiv`. -/
def dual (M : DieudonneModule.{v} p k) : DieudonneModule.{max v w} p k where
  carrier := M →ₗ[𝕎 k] E
  F := M.V.lcompₛₗ (𝕎 k) E _ ∘ₛₗ LinearMap.llcomp (𝕎 k) M E E φ.toLinearMap
  V := M.F.lcompₛₗ (𝕎 k) E _ ∘ₛₗ LinearMap.llcomp (𝕎 k) M E E φ.symm.toLinearMap
  F_V _ := by ext; simp
  V_F _ := by ext; simp

section Apply

variable (M : DieudonneModule.{v} p k)

/-- The underlying `𝕎 k`-module of the dual of `M` with values in `E` is `Hom(M, E)`. -/
def dualEquiv : M.dual φ ≃ₗ[𝕎 k] (M →ₗ[𝕎 k] E) :=
  .refl _ _

variable {φ M} in
@[ext]
theorem dual_ext {ℓ ℓ' : M.dual φ} (h : ∀ x, dualEquiv φ M ℓ x = dualEquiv φ M ℓ' x) : ℓ = ℓ' :=
  (dualEquiv φ M).injective (LinearMap.ext h)

/-- The Frobenius of the dual is `F ℓ = φ ∘ ℓ ∘ V`. -/
@[simp]
theorem dualEquiv_F_apply (ℓ : M.dual φ) (x : M) :
    dualEquiv φ M ((M.dual φ).F ℓ) x = φ (dualEquiv φ M ℓ (M.V x)) :=
  (rfl)

/-- The Verschiebung of the dual is `V ℓ = φ⁻¹ ∘ ℓ ∘ F`. -/
@[simp]
theorem dualEquiv_V_apply (ℓ : M.dual φ) (x : M) :
    dualEquiv φ M ((M.dual φ).V ℓ) x = φ.symm (dualEquiv φ M ℓ (M.F x)) :=
  (rfl)

/-- The powers of the Frobenius of the dual are `Fⁿ ℓ = φⁿ ∘ ℓ ∘ Vⁿ`. -/
@[simp]
theorem dualEquiv_F_pow_smul_apply (n : ℕ) (ℓ : M.dual φ) (x : M) :
    dualEquiv φ M (DieudonneRing.F p k ^ n • ℓ) x =
      φ^[n] (dualEquiv φ M ℓ (DieudonneRing.V p k ^ n • x)) := by
  induction n generalizing ℓ with
  | zero => simp
  | succ n ih =>
    simp [pow_succ (DieudonneRing.F p k), pow_succ' (DieudonneRing.V p k), mul_smul, ih]

/-- The powers of the Verschiebung of the dual are `Vⁿ ℓ = φ⁻ⁿ ∘ ℓ ∘ Fⁿ`. -/
@[simp]
theorem dualEquiv_V_pow_smul_apply (n : ℕ) (ℓ : M.dual φ) (x : M) :
    dualEquiv φ M (DieudonneRing.V p k ^ n • ℓ) x =
      φ.symm^[n] (dualEquiv φ M ℓ (DieudonneRing.F p k ^ n • x)) := by
  induction n generalizing ℓ with
  | zero => simp
  | succ n ih =>
    simp [pow_succ (DieudonneRing.V p k), pow_succ' (DieudonneRing.F p k), mul_smul, ih]

end Apply

/-! ### Functoriality -/

section Functor

variable {M N P : DieudonneModule.{v} p k}

/-- The dual of a morphism of Dieudonné modules, by precomposition. -/
def dualMap (f : M ⟶ N) : N.dual φ ⟶ M.dual φ where
  hom := (dualEquiv φ M).symm.toLinearMap ∘ₗ f.hom.lcomp (𝕎 k) E ∘ₗ (dualEquiv φ N).toLinearMap
  map_F' _ := by ext; simp
  map_V' _ := by ext; simp

@[simp]
theorem dualEquiv_dualMap_hom_apply (f : M ⟶ N) (ℓ : N.dual φ) (x : M) :
    dualEquiv φ M ((dualMap φ f).hom ℓ) x = dualEquiv φ N ℓ (f.hom x) :=
  (rfl)

@[simp]
theorem dualMap_id (M : DieudonneModule.{v} p k) : dualMap φ (𝟙 M) = 𝟙 (M.dual φ) := by
  ext
  simp

@[simp]
theorem dualMap_comp (f : M ⟶ N) (g : N ⟶ P) :
    dualMap φ (f ≫ g) = dualMap φ g ≫ dualMap φ f := by
  ext
  simp

/-- The dual with values in `(E, φ)`, as a contravariant functor. -/
-- Exposed and implicitly reducible: `dualFunctor_map` compares morphisms between values of the
-- functor with morphisms between duals, and `simp` can use it only if those objects unify.
@[expose, implicit_reducible, simps]
def dualFunctor : (DieudonneModule.{v} p k)ᵒᵖ ⥤ DieudonneModule.{max v w} p k where
  obj M := M.unop.dual φ
  map f := dualMap φ f.unop

end Functor

/-! ### Biduality -/

section Biduality

variable (M : DieudonneModule.{max v w} p k) {N : DieudonneModule.{max v w} p k}

/-- Evaluation `x ↦ (ℓ ↦ ℓ x)`, as a morphism of Dieudonné modules from `M` to its double dual. -/
def dualEval : M ⟶ (M.dual φ).dual φ where
  hom := (dualEquiv φ (M.dual φ)).symm.toLinearMap ∘ₗ
    (dualEquiv φ M).toLinearMap.lcomp (𝕎 k) E ∘ₗ LinearMap.applyₗ
  map_F' _ := by ext; simp
  map_V' _ := by ext; simp

@[simp]
theorem dualEquiv_dualEval_hom_apply (x : M) (ℓ : M.dual φ) :
    dualEquiv φ (M.dual φ) ((dualEval φ M).hom x) ℓ = dualEquiv φ M ℓ x :=
  (rfl)

/-- Evaluation into the double dual of a Dieudonné module is bijective exactly when it is for the
underlying module. -/
theorem bijective_dualEval_hom_iff :
    Function.Bijective (dualEval φ M).hom ↔
      Function.Bijective (LinearMap.applyₗ : M →ₗ[𝕎 k] (M →ₗ[𝕎 k] E) →ₗ[𝕎 k] E) := by
  have h : ⇑(dualEval φ M).hom = (dualEquiv φ (M.dual φ)).symm ∘
      ((dualEquiv φ M).arrowCongr (.refl (𝕎 k) E)).symm ∘ LinearMap.applyₗ := by
    ext
    simp
  rw [h, EquivLike.comp_bijective, EquivLike.comp_bijective]

variable {M} in
/-- Evaluation into the double dual is natural. -/
@[reassoc]
theorem dualEval_naturality (f : M ⟶ N) :
    f ≫ dualEval φ N = dualEval φ M ≫ dualMap φ (dualMap φ f) := by
  ext
  simp

/-- The dual of evaluation is a retraction of evaluation for the dual. -/
@[reassoc (attr := simp)]
theorem dualEval_comp_dualMap_dualEval :
    dualEval φ (M.dual φ) ≫ dualMap φ (dualEval φ M) = 𝟙 (M.dual φ) := by
  ext
  simp

variable {φ M}

/-- **Biduality**: when evaluation is bijective, a Dieudonné module is isomorphic to its double
dual. -/
def dualEvalIso (h : Function.Bijective (dualEval φ M).hom) : M ≅ (M.dual φ).dual φ :=
  isoMk (.ofBijective _ h) (dualEval φ M).map_F (dualEval φ M).map_V

@[simp]
theorem dualEvalIso_hom (h : Function.Bijective (dualEval φ M).hom) :
    (dualEvalIso h).hom = dualEval φ M :=
  (rfl)

@[reassoc (attr := simp)]
theorem dualEval_comp_dualEvalIso_inv (h : Function.Bijective (dualEval φ M).hom) :
    dualEval φ M ≫ (dualEvalIso h).inv = 𝟙 M := by
  rw [← dualEvalIso_hom h, Iso.hom_inv_id]

@[reassoc (attr := simp)]
theorem dualEvalIso_inv_comp_dualEval (h : Function.Bijective (dualEval φ M).hom) :
    (dualEvalIso h).inv ≫ dualEval φ M = 𝟙 _ := by
  rw [← dualEvalIso_hom h, Iso.inv_hom_id]

/-- The inverse of evaluation sends `ξ` in the double dual to the element of `M` at which every `ℓ`
takes the value `ξ ℓ`. -/
@[simp]
theorem dualEquiv_dualEvalIso_inv_hom_apply (h : Function.Bijective (dualEval φ M).hom)
    (ξ : (M.dual φ).dual φ) (ℓ : M.dual φ) :
    dualEquiv φ M ℓ ((dualEvalIso h).inv.hom ξ) = dualEquiv φ (M.dual φ) ξ ℓ := by
  rw [← dualEquiv_dualEval_hom_apply, ← LinearMap.comp_apply, ← comp_hom]
  simp

/-- When evaluation is bijective for `M`, evaluation for the dual of `M` is the dual of its
inverse. -/
theorem dualEval_dual (h : Function.Bijective (dualEval φ M).hom) :
    dualEval φ (M.dual φ) = dualMap φ (dualEvalIso h).inv := by
  calc dualEval φ (M.dual φ)
      = dualEval φ (M.dual φ) ≫ dualMap φ ((dualEvalIso h).inv ≫ dualEval φ M) := by
        rw [dualEvalIso_inv_comp_dualEval, dualMap_id, Category.comp_id]
    _ = dualMap φ (dualEvalIso h).inv := by
        rw [dualMap_comp, dualEval_comp_dualMap_dualEval_assoc]

end Biduality

section AntiEquivalence

variable {φ} (P Q : ObjectProperty (DieudonneModule.{max v w} p k))
  (hPQ : ∀ M, P M → Q (M.dual φ)) (hQP : ∀ M, Q M → P (M.dual φ))
  (hP : ∀ M, P M → Function.Bijective (dualEval φ M).hom)
  (hQ : ∀ M, Q M → Function.Bijective (dualEval φ M).hom)

/-- **Duality on classes of Dieudonné modules it exchanges.** If the dual with values in `(E, φ)`
sends the class `P` into `Q` and `Q` into `P`, and evaluation into the double dual is bijective on
both classes, then the dual is an anti-equivalence between them, with evaluation as the inverse of
the unit and of the counit. -/
-- Exposed and implicitly reducible, so that the types of the projection lemmas below, which compare
-- morphisms between values of the functors with morphisms between duals, are correct for `simp`.
@[expose, implicit_reducible]
def dualEquivalence : P.FullSubcategoryᵒᵖ ≌ Q.FullSubcategory :=
  ObjectProperty.antiEquivalence P Q (dualFunctor φ) (dualFunctor φ) hPQ hQP
    (fun M hM ↦ dualEvalIso (hP M hM))
    (fun _ _ f ↦ by rw [dualEvalIso_hom, dualEvalIso_hom]; exact dualEval_naturality φ f)
    (fun M hM ↦ dualEvalIso (hQ M hM))
    (fun _ _ f ↦ by rw [dualEvalIso_hom, dualEvalIso_hom]; exact dualEval_naturality φ f)
    (fun M hM ↦ by rw [dualEvalIso_hom]; exact dualEval_dual (hP M hM))

@[simp]
theorem dualEquivalence_functor_obj_obj (M : P.FullSubcategoryᵒᵖ) :
    ((dualEquivalence P Q hPQ hQP hP hQ).functor.obj M).obj = M.unop.obj.dual φ :=
  ObjectProperty.antiEquivalence_functor_obj_obj M

@[simp]
theorem dualEquivalence_functor_map_hom {M N : P.FullSubcategoryᵒᵖ} (f : M ⟶ N) :
    ((dualEquivalence P Q hPQ hQP hP hQ).functor.map f).hom = dualMap φ f.unop.hom :=
  ObjectProperty.antiEquivalence_functor_map_hom f

@[simp]
theorem dualEquivalence_inverse_obj_unop_obj (N : Q.FullSubcategory) :
    ((dualEquivalence P Q hPQ hQP hP hQ).inverse.obj N).unop.obj = N.obj.dual φ :=
  ObjectProperty.antiEquivalence_inverse_obj_unop_obj N

@[simp]
theorem dualEquivalence_inverse_map_unop_hom {M N : Q.FullSubcategory} (f : M ⟶ N) :
    ((dualEquivalence P Q hPQ hQP hP hQ).inverse.map f).unop.hom = dualMap φ f.hom :=
  ObjectProperty.antiEquivalence_inverse_map_unop_hom f

/-- The inverse of the unit of the duality is evaluation into the double dual. -/
@[simp]
theorem dualEquivalence_unitIso_inv_app_unop_hom (M : P.FullSubcategoryᵒᵖ) :
    ((dualEquivalence P Q hPQ hQP hP hQ).unitIso.inv.app M).unop.hom = dualEval φ M.unop.obj :=
  (ObjectProperty.antiEquivalence_unitIso_inv_app_unop_hom M).trans
    (dualEvalIso_hom (hP _ M.unop.property))

/-- The unit of the duality is the inverse of evaluation into the double dual. -/
@[simp]
theorem dualEquivalence_unitIso_hom_app_unop_hom (M : P.FullSubcategoryᵒᵖ) :
    ((dualEquivalence P Q hPQ hQP hP hQ).unitIso.hom.app M).unop.hom =
      (dualEvalIso (hP _ M.unop.property)).inv :=
  ObjectProperty.antiEquivalence_unitIso_hom_app_unop_hom M

/-- The inverse of the counit of the duality is evaluation into the double dual. -/
@[simp]
theorem dualEquivalence_counitIso_inv_app_hom (N : Q.FullSubcategory) :
    ((dualEquivalence P Q hPQ hQP hP hQ).counitIso.inv.app N).hom = dualEval φ N.obj :=
  (ObjectProperty.antiEquivalence_counitIso_inv_app_hom N).trans
    (dualEvalIso_hom (hQ _ N.property))

/-- The counit of the duality is the inverse of evaluation into the double dual. -/
@[simp]
theorem dualEquivalence_counitIso_hom_app_hom (N : Q.FullSubcategory) :
    ((dualEquivalence P Q hPQ hQP hP hQ).counitIso.hom.app N).hom =
      (dualEvalIso (hQ _ N.property)).inv :=
  ObjectProperty.antiEquivalence_counitIso_hom_app_hom N

end AntiEquivalence

/-! ### Duality exchanges `F` and `V` -/

section Exchange

variable {φ} {M : DieudonneModule.{v} p k}

/-- If `V` is bijective on `M`, then `F` is bijective on every dual of `M`. -/
theorem bijective_dual_F (h : Function.Bijective M.V) : Function.Bijective (M.dual φ).F := by
  convert (((dualEquiv φ M).toEquiv.trans
    ((LinearEquiv.ofBijective M.V h).symm.arrowCongr φ).toEquiv).trans
    (dualEquiv φ M).symm.toEquiv).bijective using 1
  ext ℓ x
  simp

/-- If `F` is bijective on `M`, then `V` is bijective on every dual of `M`. -/
theorem bijective_dual_V (h : Function.Bijective M.F) : Function.Bijective (M.dual φ).V := by
  convert (((dualEquiv φ M).toEquiv.trans
    ((LinearEquiv.ofBijective M.F h).symm.arrowCongr φ.symm).toEquiv).trans
    (dualEquiv φ M).symm.toEquiv).bijective using 1
  ext ℓ x
  simp

section Cogenerator

variable [Module.Injective (WittVector p k) E] [Small.{w} (WittVector p k)]
  (hE : ∀ 𝔪 : Ideal (WittVector p k), 𝔪.IsMaximal →
    Nontrivial (WittVector p k ⧸ 𝔪 →ₗ[WittVector p k] E))
include hE

/-- If `E` is an injective cogenerator, `F` is bijective on the dual of `M` exactly when `V` is
bijective on `M`. -/
theorem bijective_dual_F_iff : Function.Bijective (M.dual φ).F ↔ Function.Bijective M.V := by
  refine ⟨fun h ↦ ?_, bijective_dual_F⟩
  have h' : Function.Bijective fun ℓ : M →ₗ[𝕎 k] E ↦
      ((φ.toLinearMap ∘ₛₗ ℓ) ∘ₛₗ M.V : M →ₗ[𝕎 k] E) := by
    convert (dualEquiv φ M).bijective.comp (h.comp (dualEquiv φ M).symm.bijective) using 1
    ext ℓ x
    simp
  exact bijective_of_bijective_comp_comp hE h'

/-- If `E` is an injective cogenerator, `V` is bijective on the dual of `M` exactly when `F` is
bijective on `M`. -/
theorem bijective_dual_V_iff : Function.Bijective (M.dual φ).V ↔ Function.Bijective M.F := by
  refine ⟨fun h ↦ ?_, bijective_dual_V⟩
  have h' : Function.Bijective fun ℓ : M →ₗ[𝕎 k] E ↦
      ((φ.symm.toLinearMap ∘ₛₗ ℓ) ∘ₛₗ M.F : M →ₗ[𝕎 k] E) := by
    convert (dualEquiv φ M).bijective.comp (h.comp (dualEquiv φ M).symm.bijective) using 1
    ext ℓ x
    simp
  exact bijective_of_bijective_comp_comp hE h'

end Cogenerator

/-- If evaluation into the double `E`-dual of the underlying module of `M` is bijective, `F` is
bijective on the dual of `M` exactly when `V` is bijective on `M`. -/
theorem bijective_dual_F_iff_of_bijective_applyₗ
    (h : Function.Bijective (LinearMap.applyₗ : M →ₗ[𝕎 k] (M →ₗ[𝕎 k] E) →ₗ[𝕎 k] E)) :
    Function.Bijective (M.dual φ).F ↔ Function.Bijective M.V := by
  refine ⟨fun hF ↦ ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun y ↦ ?_⟩, bijective_dual_F⟩
  · refine h.1 (LinearMap.ext fun ψ ↦ ?_)
    obtain ⟨ℓ, hℓ⟩ := hF.2 ((dualEquiv φ M).symm ψ)
    simpa [hx] using congr(dualEquiv φ M $hℓ x).symm
  · -- `x` is the preimage of the linear form `F ℓ ↦ φ (ℓ y)` on `Hom(M, E)`
    obtain ⟨x, hx⟩ := h.2 ((φ.toLinearMap ∘ₛₗ (LinearMap.applyₗ y ∘ₗ
      (dualEquiv φ M).toLinearMap)) ∘ₛₗ ((LinearEquiv.ofBijective _ hF).symm.toLinearMap ∘ₛₗ
        (dualEquiv φ M).symm.toLinearMap))
    refine ⟨x, h.1 (LinearMap.ext fun ψ ↦ φ.injective ?_)⟩
    simpa using congr($hx (dualEquiv φ M ((M.dual φ).F ((dualEquiv φ M).symm ψ))))

/-- If evaluation into the double `E`-dual of the underlying module of `M` is bijective, `V` is
bijective on the dual of `M` exactly when `F` is bijective on `M`. -/
theorem bijective_dual_V_iff_of_bijective_applyₗ
    (h : Function.Bijective (LinearMap.applyₗ : M →ₗ[𝕎 k] (M →ₗ[𝕎 k] E) →ₗ[𝕎 k] E)) :
    Function.Bijective (M.dual φ).V ↔ Function.Bijective M.F := by
  refine ⟨fun hV ↦ ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun y ↦ ?_⟩, bijective_dual_V⟩
  · refine h.1 (LinearMap.ext fun ψ ↦ ?_)
    obtain ⟨ℓ, hℓ⟩ := hV.2 ((dualEquiv φ M).symm ψ)
    simpa [hx] using congr(dualEquiv φ M $hℓ x).symm
  · -- `x` is the preimage of the linear form `V ℓ ↦ φ⁻¹ (ℓ y)` on `Hom(M, E)`
    obtain ⟨x, hx⟩ := h.2 ((φ.symm.toLinearMap ∘ₛₗ (LinearMap.applyₗ y ∘ₗ
      (dualEquiv φ M).toLinearMap)) ∘ₛₗ ((LinearEquiv.ofBijective _ hV).symm.toLinearMap ∘ₛₗ
        (dualEquiv φ M).symm.toLinearMap))
    refine ⟨x, h.1 (LinearMap.ext fun ψ ↦ φ.symm.injective ?_)⟩
    simpa using congr($hx (dualEquiv φ M ((M.dual φ).V ((dualEquiv φ M).symm ψ))))

/-- `Fⁿ = 0` on the dual of `M` exactly when `Vⁿ = 0` on `M`, if the linear maps `M → E` separate
the points of `M`. -/
theorem F_pow_smul_dual_eq_zero_iff
    (h : Function.Injective (LinearMap.applyₗ : M →ₗ[𝕎 k] (M →ₗ[𝕎 k] E) →ₗ[𝕎 k] E)) {n : ℕ} :
    (∀ ℓ : M.dual φ, DieudonneRing.F p k ^ n • ℓ = 0) ↔
      ∀ x : M, DieudonneRing.V p k ^ n • x = 0 := by
  refine ⟨fun hF x ↦ h (LinearMap.ext fun ψ ↦ (φ.injective.iterate n) ?_), fun hV ℓ ↦ ?_⟩
  · simpa using
      congr(dualEquiv φ M $(hF ((dualEquiv φ M).symm ψ)) x)
  · ext x
    simp [hV]

/-- `Vⁿ = 0` on the dual of `M` exactly when `Fⁿ = 0` on `M`, if the linear maps `M → E` separate
the points of `M`. -/
theorem V_pow_smul_dual_eq_zero_iff
    (h : Function.Injective (LinearMap.applyₗ : M →ₗ[𝕎 k] (M →ₗ[𝕎 k] E) →ₗ[𝕎 k] E)) {n : ℕ} :
    (∀ ℓ : M.dual φ, DieudonneRing.V p k ^ n • ℓ = 0) ↔
      ∀ x : M, DieudonneRing.F p k ^ n • x = 0 := by
  refine ⟨fun hV x ↦ h (LinearMap.ext fun ψ ↦ (φ.symm.injective.iterate n) ?_), fun hF ℓ ↦ ?_⟩
  · simpa using
      congr(dualEquiv φ M $(hV ((dualEquiv φ M).symm ψ)) x)
  · ext x
    simp [hF]

end Exchange

/-! ### The dual with values in `W(k)` -/

section LinearDual

variable (M : DieudonneModule.{v} p k)

/-- The **linear dual** `Mᵗ = Hom(M, 𝕎 k)` of a Dieudonné module, with
`(F ℓ) x = σ (ℓ (V x))` and `(V ℓ) x = σ⁻¹ (ℓ (F x))`. -/
abbrev linearDual : DieudonneModule.{max v u} p k :=
  M.dual (frobeniusEquiv p k).toSemilinearEquiv

/-- For a Dieudonné module which is reflexive over `𝕎 k`, `F` is bijective on the linear dual
exactly when `V` is bijective on the module. -/
theorem bijective_linearDual_F_iff [Module.IsReflexive (𝕎 k) M] :
    Function.Bijective M.linearDual.F ↔ Function.Bijective M.V :=
  bijective_dual_F_iff_of_bijective_applyₗ <| by
    rw [← Module.Dual.eval_eq_applyₗ]
    exact Module.bijective_dual_eval (𝕎 k) M

/-- For a Dieudonné module which is reflexive over `𝕎 k`, `V` is bijective on the linear dual
exactly when `F` is bijective on the module. -/
theorem bijective_linearDual_V_iff [Module.IsReflexive (𝕎 k) M] :
    Function.Bijective M.linearDual.V ↔ Function.Bijective M.F :=
  bijective_dual_V_iff_of_bijective_applyₗ <| by
    rw [← Module.Dual.eval_eq_applyₗ]
    exact Module.bijective_dual_eval (𝕎 k) M

end LinearDual

section LinearDualBiduality

variable (M : DieudonneModule.{max v u} p k)

/-- Evaluation into the double linear dual is bijective for a Dieudonné module which is reflexive
over `𝕎 k`, for instance finite projective. -/
theorem bijective_dualEval_of_isReflexive [Module.IsReflexive (𝕎 k) M] :
    Function.Bijective (dualEval (frobeniusEquiv p k).toSemilinearEquiv M).hom := by
  rw [bijective_dualEval_hom_iff, ← Module.Dual.eval_eq_applyₗ]
  exact Module.bijective_dual_eval (𝕎 k) M

end LinearDualBiduality

/-- The linear dual of a Dieudonné module finite projective over `𝕎 k` is finite projective. -/
theorem isFiniteProjective_linearDual {M : DieudonneModule.{v} p k}
    (h : isFiniteProjective p k M) : isFiniteProjective p k M.linearDual := by
  obtain ⟨_, _⟩ := (isFiniteProjective_iff M).1 h
  exact (isFiniteProjective_iff _).2
    ⟨.equiv (dualEquiv _ M).symm, .of_equiv (dualEquiv _ M).symm⟩

variable (p k) in
/-- **The linear dual is an anti-equivalence** of the category of Dieudonné modules finite
projective over `𝕎 k` with itself. An abbreviation, so that the projection lemmas of
`TauCeti.DieudonneModule.dualEquivalence` apply to it. -/
abbrev linearDualEquivalence :
    (isFiniteProjective.{max v u, u} p k).FullSubcategoryᵒᵖ ≌
      (isFiniteProjective.{max v u, u} p k).FullSubcategory :=
  have h (M : DieudonneModule.{max v u} p k) (hM : isFiniteProjective p k M) :
      Function.Bijective (dualEval (frobeniusEquiv p k).toSemilinearEquiv M).hom := by
    obtain ⟨_, _⟩ := (isFiniteProjective_iff M).1 hM
    exact bijective_dualEval_of_isReflexive M
  dualEquivalence (φ := (frobeniusEquiv p k).toSemilinearEquiv)
    (isFiniteProjective p k) (isFiniteProjective p k)
    (fun _ ↦ isFiniteProjective_linearDual) (fun _ ↦ isFiniteProjective_linearDual) h h

end Dual

/-! ### The dual with values in `K / W(k)` -/

section TorsionDual

section Def

variable [CommRing k] [CharP k p] [PerfectRing k p] (K : Type w) [CommRing K]
  [Algebra (WittVector p k) K] [IsFractionRing (WittVector p k) K]

/-- The **torsion dual** `M* = Hom(M, K / 𝕎 k)` of a Dieudonné module, for the total ring of
fractions `K` of `𝕎 k` (its fraction field when `k` is a field), with `(F ℓ) x = σ (ℓ (V x))` and
`(V ℓ) x = σ⁻¹ (ℓ (F x))`. -/
abbrev torsionDual (M : DieudonneModule.{v} p k) : DieudonneModule.{max v w} p k :=
  M.dual (IsFractionRing.quotientEquivOfRingEquiv K K (frobeniusEquiv p k))

end Def

variable [Field k] [CharP k p] [PerfectRing k p] (K : Type w) [Field K]
  [Algebra (WittVector p k) K] [IsFractionRing (WittVector p k) K]

/-- **The torsion dual preserves lengths**, over a perfect field. -/
@[simp]
theorem length_torsionDual (M : DieudonneModule.{v} p k) :
    Module.length (𝕎 k) (M.torsionDual K) = Module.length (𝕎 k) M :=
  (dualEquiv _ M).length_eq.trans
    (length_linearMap_fractionRing_quotient (IsDiscreteValuationRing.not_isField _) M)

variable {K} in
/-- Over a perfect field, the torsion dual of `M` has finite length exactly when `M` has. -/
@[simp]
theorem isFiniteLength_torsionDual_iff {M : DieudonneModule.{v} p k} :
    IsFiniteLength (𝕎 k) (M.torsionDual K) ↔ IsFiniteLength (𝕎 k) M := by
  rw [← Module.length_ne_top_iff, ← Module.length_ne_top_iff, length_torsionDual]

/-- **Biduality for the torsion dual**: over a perfect field, evaluation into the double torsion
dual is bijective for a Dieudonné module of finite length. -/
theorem bijective_dualEval_of_isFiniteLength {M : DieudonneModule.{max v w} p k}
    (hM : IsFiniteLength (𝕎 k) M) :
    Function.Bijective
      (dualEval (IsFractionRing.quotientEquivOfRingEquiv K K (frobeniusEquiv p k)) M).hom :=
  (bijective_dualEval_hom_iff _ M).2
    (bijective_applyₗ_fractionRing_quotient (IsDiscreteValuationRing.not_isField _) hM)

section Exchange

variable {K} {M : DieudonneModule.{v} p k}

/-- **The torsion dual exchanges bijectivity of `V` and `F`**, over a perfect field: `F` is
bijective on `M*` exactly when `V` is bijective on `M`. -/
@[simp]
theorem bijective_torsionDual_F_iff :
    Function.Bijective (M.torsionDual K).F ↔ Function.Bijective M.V :=
  have := small_of_injective (IsFractionRing.injective (𝕎 k) K)
  bijective_dual_F_iff
    (nontrivial_linearMap_fractionRing_quotient (IsDiscreteValuationRing.not_isField _))

/-- **The torsion dual exchanges bijectivity of `F` and `V`**, over a perfect field: `V` is
bijective on `M*` exactly when `F` is bijective on `M`. -/
@[simp]
theorem bijective_torsionDual_V_iff :
    Function.Bijective (M.torsionDual K).V ↔ Function.Bijective M.F :=
  have := small_of_injective (IsFractionRing.injective (𝕎 k) K)
  bijective_dual_V_iff
    (nontrivial_linearMap_fractionRing_quotient (IsDiscreteValuationRing.not_isField _))

/-- **The torsion dual exchanges nilpotence of `V` and `F`**, over a perfect field: `Fⁿ = 0` on
`M*` exactly when `Vⁿ = 0` on `M`. -/
@[simp]
theorem F_pow_smul_torsionDual_eq_zero_iff {n : ℕ} :
    (∀ ℓ : M.torsionDual K, DieudonneRing.F p k ^ n • ℓ = 0) ↔
      ∀ x : M, DieudonneRing.V p k ^ n • x = 0 :=
  F_pow_smul_dual_eq_zero_iff
    (injective_applyₗ_fractionRing_quotient (IsDiscreteValuationRing.not_isField _))

/-- **The torsion dual exchanges nilpotence of `F` and `V`**, over a perfect field: `Vⁿ = 0` on
`M*` exactly when `Fⁿ = 0` on `M`. -/
@[simp]
theorem V_pow_smul_torsionDual_eq_zero_iff {n : ℕ} :
    (∀ ℓ : M.torsionDual K, DieudonneRing.V p k ^ n • ℓ = 0) ↔
      ∀ x : M, DieudonneRing.F p k ^ n • x = 0 :=
  V_pow_smul_dual_eq_zero_iff
    (injective_applyₗ_fractionRing_quotient (IsDiscreteValuationRing.not_isField _))

end Exchange

variable (p k) in
/-- **The torsion dual is an anti-equivalence** of the category of Dieudonné modules of finite
length over a perfect field with itself. An abbreviation, so that the projection lemmas of
`TauCeti.DieudonneModule.dualEquivalence` apply to it. -/
abbrev torsionDualEquivalence :
    (isFiniteLength.{max v w, u} p k).FullSubcategoryᵒᵖ ≌
      (isFiniteLength.{max v w, u} p k).FullSubcategory :=
  dualEquivalence (φ := IsFractionRing.quotientEquivOfRingEquiv K K (frobeniusEquiv p k))
    (isFiniteLength p k) (isFiniteLength p k)
    (fun _ h ↦ by simpa using h) (fun _ h ↦ by simpa using h)
    (fun M h ↦ bijective_dualEval_of_isFiniteLength K ((isFiniteLength_iff M).1 h))
    (fun M h ↦ bijective_dualEval_of_isFiniteLength K ((isFiniteLength_iff M).1 h))

end TorsionDual

end DieudonneModule

end TauCeti
