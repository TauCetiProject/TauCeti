/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.CartanMap
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Induction
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.KZeroRestrictScalars
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Extension
public import Mathlib.RepresentationTheory.Induced

/-!
# The Cartan map commutes with induction and restriction for group algebras

For a subgroup `S` of a finite group `G` and a field `k`, induction of finitely generated
projective `k[S]`-modules along the inclusion `k[S] →+* k[G]` is extension of scalars
(`RingHom.finiteProjectiveModulesK0Extend`), and it commutes with the Cartan map: the key
module identification is that extending a `k[S]`-module `M` along the inclusion gives the
induced representation of `M`, viewed as a balanced extension
(`TauCeti.balancedExtensionEquivIndAsModule`). Restriction of projective modules, defined
here through the split Grothendieck group, likewise commutes with the Cartan map.

## Main results

* `TauCeti.projIndK0`: induction on `K₀` of finitely generated projective modules.
* `TauCeti.balancedExtensionEquivIndAsModule`: the balanced extension of a `k[S]`-module
  along `k[S] →+* k[G]` is the module of the induced representation.
* `TauCeti.cartanMap_projIndK0`: the Cartan map commutes with `projIndK0`.
* `TauCeti.resProjK0`: restriction on `K₀` of finitely generated projective modules.
* `TauCeti.resK0_cartanMap`: the Cartan map commutes with restriction.
-/

public section

open CategoryTheory TensorProduct
open scoped MonoidAlgebra

namespace TauCeti

universe u

variable {k G : Type u} [Field k] [Group G] [Finite G]

attribute [local instance low] BalancedExtension.moduleBase

/-- **Induction on `K₀` of finitely generated projective modules.** For a subgroup `S` of
`G`, induction of finitely generated projective `k[S]`-modules to `k[G]`-modules, on
Grothendieck groups: extension of scalars along the inclusion `k[S] →+* k[G]`. -/
noncomputable def projIndK0 (S : Subgroup G) :
    ExactK0.{u} (finiteProjectiveModulesExactStructure k[S]) →+
      ExactK0.{u} (finiteProjectiveModulesExactStructure k[G]) :=
  (MonoidAlgebra.mapDomainRingHom k S.subtype).finiteProjectiveModulesK0Extend

section BalancedExtensionInd

variable (S : Subgroup G) {M : Type u} [AddCommGroup M] [Module k[S] M] [Module k M]
  [IsScalarTower k k[S] M]

/-- The inclusion of a `k[S]`-module `M` into the module of the induced representation, as
a semilinear map along the inclusion `k[S] →+* k[G]`: it sends `m` to the class of
`1 ⊗ₜ m`. -/
private noncomputable def indInclude :
    M →ₛₗ[MonoidAlgebra.mapDomainRingHom k S.subtype]
      (Representation.ind S.subtype (Representation.ofModule' (k := k) (G := S) M)).asModule where
  toFun m := Representation.IndV.mk S.subtype (Representation.ofModule' (k := k) (G := S) M) 1 m
  map_add' m₁ m₂ := map_add _ _ _
  map_smul' := by
    intro r
    induction r using MonoidAlgebra.induction_linear with
    | zero =>
      intro m
      have hz : ∀ x : (Representation.ind S.subtype
          (Representation.ofModule' (k := k) (G := S) M)).asModule,
          (0 : k[G]) • x = 0 := fun x => zero_smul _ _
      rw [zero_smul, map_zero, map_zero]
      exact (hz _).symm
    | add r₁ r₂ hr₁ hr₂ =>
      intro m; rw [add_smul, map_add, hr₁, hr₂, map_add]; exact (add_smul _ _ _).symm
    | single s c =>
      intro m
      have hsm : (MonoidAlgebra.single s c : k[S]) • m =
          c • ((Representation.ofModule' (k := k) (G := S) M) s m) := by
        rw [← Representation.asAlgebraHom_ofModule'_apply M (MonoidAlgebra.single s c) m,
          Representation.asAlgebraHom_single, LinearMap.smul_apply]
      have hmk : Representation.IndV.mk S.subtype (Representation.ofModule' (k := k) (G := S) M) 1
          ((Representation.ofModule' (k := k) (G := S) M) s m) =
          Representation.IndV.mk S.subtype (Representation.ofModule' (k := k) (G := S) M)
            ((S.subtype s)⁻¹) m := by
        have h3 := Representation.Coinvariants.mk_inv_tmul
          (ρ := (Representation.leftRegular k G).comp S.subtype)
          (τ := Representation.ofModule' (k := k) (G := S) M)
          ((MonoidAlgebra.single 1 1 : k[G])) m s
        have h4 : ((Representation.leftRegular k G).comp S.subtype) s⁻¹
            (MonoidAlgebra.single 1 1 : k[G]) =
            MonoidAlgebra.single ((S.subtype s)⁻¹) 1 := by
          rw [MonoidHom.comp_apply, map_inv]
          simp [Representation.leftRegular]
        rw [h4] at h3
        exact h3.symm
      rw [hsm, map_smul, MonoidAlgebra.mapDomainRingHom_apply,
        MonoidAlgebra.mapDomain_single]
      change c • Representation.IndV.mk S.subtype
          (Representation.ofModule' (k := k) (G := S) M) 1
          ((Representation.ofModule' (k := k) (G := S) M) s m) =
        (Representation.ind S.subtype (Representation.ofModule' (k := k) (G := S) M)).asAlgebraHom
          (MonoidAlgebra.single (S.subtype s) c)
          (Representation.IndV.mk S.subtype (Representation.ofModule' (k := k) (G := S) M) 1 m)
      rw [Representation.asAlgebraHom_single, LinearMap.smul_apply, Representation.ind_mk,
        one_mul, hmk]

/-- The forward map of the identification of the balanced extension with the induced
representation: extension of scalars of the inclusion `M → Ind(M)`. -/
private noncomputable def indFwd :
    BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) M →ₗ[k[G]]
      (Representation.ind S.subtype (Representation.ofModule' (k := k) (G := S) M)).asModule :=
  BalancedExtension.lift (indInclude S)

omit [Finite G] in
private theorem indFwd_tmul (s : k[G]) (m : M) :
    indFwd S (BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k S.subtype) s m) =
      (Representation.ind S.subtype (Representation.ofModule' (k := k) (G := S) M)).asAlgebraHom s
        (Representation.IndV.mk S.subtype (Representation.ofModule' (k := k) (G := S) M) 1 m) :=
  BalancedExtension.lift_tmul _ _ _

/-- The bilinear map underlying the inverse of the identification of the balanced extension
with the induced representation: it sends `s ∈ k[G]` and `m ∈ M` to the balanced tensor of
the inverse monomial of `s` with `m`, summed over the monomials of `s`. -/
private noncomputable def indInvBilinear :
    k[G] →ₗ[k] M →ₗ[k] BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) M :=
  LinearMap.mk₂ k
    (fun s m => Finsupp.sum s.coeff fun h c =>
      BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k S.subtype)
        (MonoidAlgebra.single h⁻¹ c) m)
    (fun s₁ s₂ m => by
      classical
      rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index]
      · intro h _; simp
      · intro h _ c₁ c₂; rw [MonoidAlgebra.single_add, BalancedExtension.add_tmul])
    (fun c s m => by
      rw [MonoidAlgebra.coeff_smul, Finsupp.sum_smul_index (fun i => by simp),
        Finsupp.smul_sum]
      refine Finsupp.sum_congr (fun h _ => ?_)
      rw [BalancedExtension.smul_tmul', MonoidAlgebra.smul_single, smul_eq_mul])
    (fun s m₁ m₂ => by
      simp only [BalancedExtension.tmul_add, ← Finset.sum_add_distrib, Finsupp.sum])
    (fun c s m => by
      rw [Finsupp.smul_sum]
      refine Finsupp.sum_congr (fun h _ => ?_)
      have h1 : (algebraMap k k[S] c) = (MonoidAlgebra.single (1 : S) c : k[S]) := by simp
      have hsm : ∀ m : M, c • m = (algebraMap k k[S] c) • m :=
        fun m => (IsScalarTower.algebraMap_smul (A := k[S]) c m).symm
      rw [hsm, BalancedExtension.tmul_smul, h1, MonoidAlgebra.mapDomainRingHom_apply,
        MonoidAlgebra.mapDomain_single, map_one, BalancedExtension.smul_tmul',
        MonoidAlgebra.smul_single, smul_eq_mul, MonoidAlgebra.single_mul_single, mul_one,
        mul_comm])

/-- The inverse of the identification of the balanced extension with the induced
representation, at the level of tensor products. -/
private noncomputable def indInvTensor :
    k[G] ⊗[k] M →ₗ[k] BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) M :=
  TensorProduct.lift (indInvBilinear S)

omit [Finite G] in
private theorem indInvTensor_single_tmul (h : G) (c : k) (m : M) :
    indInvTensor S ((MonoidAlgebra.single h c : k[G]) ⊗ₜ[k] m) =
      BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k S.subtype)
        (MonoidAlgebra.single h⁻¹ c) m := by
  simp only [indInvTensor, TensorProduct.lift.tmul, indInvBilinear, LinearMap.mk₂_apply,
    MonoidAlgebra.coeff_single]
  rw [Finsupp.sum_single_index (by simp)]

omit [Finite G] in
private theorem indInvTensor_tprod_single (s : S) (h : G) (c : k) (m : M) :
    indInvTensor S ((Representation.tprod ((Representation.leftRegular k G).comp S.subtype)
        (Representation.ofModule' (k := k) (G := S) M)) s
        ((MonoidAlgebra.single h c : k[G]) ⊗ₜ[k] m)) =
      indInvTensor S ((MonoidAlgebra.single h c : k[G]) ⊗ₜ[k] m) := by
  have hA : (Representation.leftRegular k G) (S.subtype s)
      (MonoidAlgebra.single h c : k[G]) = MonoidAlgebra.single (S.subtype s * h) c := by
    simp [Representation.leftRegular]
  rw [Representation.tprod_apply, TensorProduct.map_tmul, MonoidHom.comp_apply, hA,
    indInvTensor_single_tmul, Representation.ofModule'_apply, BalancedExtension.tmul_smul,
    MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
    MonoidAlgebra.single_mul_single, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one,
    mul_one, indInvTensor_single_tmul]

omit [Finite G] in
private theorem indInvTensor_invariant (s : S) :
    indInvTensor S ∘ₗ (Representation.tprod ((Representation.leftRegular k G).comp S.subtype)
      (Representation.ofModule' (k := k) (G := S) M)) s = indInvTensor S := by
  apply TensorProduct.ext'
  intro a m
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
  | single h c => exact indInvTensor_tprod_single S s h c m

/-- The inverse of the identification of the balanced extension with the induced
representation, descended to coinvariants. -/
private noncomputable def indInv :
    (Representation.ind S.subtype (Representation.ofModule' (k := k) (G := S) M)).asModule →ₗ[k]
      BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) M :=
  Representation.Coinvariants.lift
    (Representation.tprod ((Representation.leftRegular k G).comp S.subtype)
      (Representation.ofModule' (k := k) (G := S) M))
    (indInvTensor S) (indInvTensor_invariant S)

omit [Finite G] in
private theorem indInv_mk_tensor (x : k[G] ⊗[k] M) :
    indInv S (Representation.Coinvariants.mk
      (Representation.tprod ((Representation.leftRegular k G).comp S.subtype)
        (Representation.ofModule' (k := k) (G := S) M)) x) =
      indInvTensor S x :=
  Representation.Coinvariants.lift_mk _ _ _ _

omit [Finite G] in
private theorem indInv_mk (h : G) (m : M) :
    indInv S (Representation.IndV.mk S.subtype (Representation.ofModule' (k := k) (G := S) M) h
        m) =
      BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k S.subtype)
        (MonoidAlgebra.single h⁻¹ (1 : k)) m := by
  have step : indInv S (Representation.Coinvariants.mk
        (Representation.tprod ((Representation.leftRegular k G).comp S.subtype)
          (Representation.ofModule' (k := k) (G := S) M))
        ((MonoidAlgebra.single h (1 : k) : k[G]) ⊗ₜ[k] m)) =
      BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k S.subtype)
        (MonoidAlgebra.single h⁻¹ (1 : k)) m := by
    rw [indInv_mk_tensor, indInvTensor_single_tmul]
  exact step

omit [Finite G] in
private theorem indInv_mk_single (h : G) (c : k) (m : M) :
    indInv S (Representation.IndV.mk S.subtype (Representation.ofModule' (k := k) (G := S) M) h
        (c • m)) =
      BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k S.subtype)
        (MonoidAlgebra.single h⁻¹ c) m := by
  have e2 : (MonoidAlgebra.single h (1 : k) : k[G]) ⊗ₜ[k] (c • m) =
      (MonoidAlgebra.single h c : k[G]) ⊗ₜ[k] m := by
    rw [show (MonoidAlgebra.single h c : k[G]) =
        c • (MonoidAlgebra.single h (1 : k) : k[G]) by
      rw [MonoidAlgebra.smul_single', mul_one], TensorProduct.smul_tmul,
      TensorProduct.tmul_smul]
  have step : indInv S (Representation.Coinvariants.mk
        (Representation.tprod ((Representation.leftRegular k G).comp S.subtype)
          (Representation.ofModule' (k := k) (G := S) M))
        ((MonoidAlgebra.single h (1 : k) : k[G]) ⊗ₜ[k] (c • m))) =
      BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k S.subtype)
        (MonoidAlgebra.single h⁻¹ c) m := by
    rw [indInv_mk_tensor, e2, indInvTensor_single_tmul]
  exact step

/-- The inverse identification, upgraded to a `k[G]`-linear map. -/
private noncomputable def indInvK0 :
    (Representation.ind S.subtype (Representation.ofModule' (k := k) (G := S) M)).asModule
      →ₗ[k[G]] BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) M where
  toFun := indInv S
  map_add' := map_add _
  map_smul' := by
    intro a
    induction a using MonoidAlgebra.induction_linear with
    | zero => intro x; simp
    | add a b ha hb => intro x; simp only [add_smul, map_add, ha, hb]
    | single g c =>
      have key : ∀ (h : G) (m : M),
          indInv S ((Representation.ind S.subtype
              (Representation.ofModule' (k := k) (G := S) M)).asAlgebraHom
              (MonoidAlgebra.single g c)
              (Representation.IndV.mk S.subtype
                (Representation.ofModule' (k := k) (G := S) M) h m)) =
            (MonoidAlgebra.single g c : k[G]) • indInv S
              (Representation.IndV.mk S.subtype
                (Representation.ofModule' (k := k) (G := S) M) h m) := by
        intro h m
        calc indInv S ((Representation.ind S.subtype
                (Representation.ofModule' (k := k) (G := S) M)).asAlgebraHom
                (MonoidAlgebra.single g c)
                (Representation.IndV.mk S.subtype
                  (Representation.ofModule' (k := k) (G := S) M) h m))
            = indInv S (c • (Representation.IndV.mk S.subtype
                  (Representation.ofModule' (k := k) (G := S) M) (h * g⁻¹)) m) := by
              rw [Representation.asAlgebraHom_single, LinearMap.smul_apply,
                Representation.ind_mk]
          _ = c • indInv S (Representation.IndV.mk S.subtype
                  (Representation.ofModule' (k := k) (G := S) M) (h * g⁻¹) m) :=
              map_smul (indInv S) c _
          _ = c • BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k S.subtype)
                  (MonoidAlgebra.single (h * g⁻¹)⁻¹ (1 : k)) m := by
              rw [indInv_mk]
          _ = BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k S.subtype)
                  (MonoidAlgebra.single (g * h⁻¹) c) m := by
              rw [BalancedExtension.smul_tmul', MonoidAlgebra.smul_single, smul_eq_mul,
                mul_one, mul_inv_rev, inv_inv]
          _ = (MonoidAlgebra.single g c : k[G]) • BalancedExtension.tmul
                  (MonoidAlgebra.mapDomainRingHom k S.subtype)
                  (MonoidAlgebra.single h⁻¹ (1 : k)) m := by
              rw [BalancedExtension.smul_tmul, MonoidAlgebra.single_mul_single, mul_one]
          _ = (MonoidAlgebra.single g c : k[G]) • indInv S
                  (Representation.IndV.mk S.subtype
                    (Representation.ofModule' (k := k) (G := S) M) h m) := by
              rw [indInv_mk]
      suffices hmaps : (indInv S ∘ₗ (Representation.ind S.subtype
            (Representation.ofModule' (k := k) (G := S) M)).asAlgebraHom
            (MonoidAlgebra.single g c)) =
          ({ toFun := fun x => (MonoidAlgebra.single g c : k[G]) • indInv S x,
             map_add' := fun x y => by
               rw [map_add, smul_add],
             map_smul' := fun c' x => by
               change (MonoidAlgebra.single g c : k[G]) • indInv S (c' • x) =
                 c' • ((MonoidAlgebra.single g c : k[G]) • indInv S x)
               rw [map_smul, smul_comm] } :
            (Representation.ind S.subtype
              (Representation.ofModule' (k := k) (G := S) M)).asModule →ₗ[k]
              BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) M) by
        intro x
        exact LinearMap.congr_fun hmaps x
      apply Representation.IndV.hom_ext
      intro h
      apply LinearMap.ext
      intro m
      exact key h m

omit [Finite G] in
private theorem indInvK0_apply (x : (Representation.ind S.subtype
    (Representation.ofModule' (k := k) (G := S) M)).asModule) :
    indInvK0 S x = indInv S x := rfl

/-- **The balanced extension of a module is the induced representation.** For a subgroup
`S` of `G` and a `k[S]`-module `M`, the balanced extension of `M` along the inclusion
`k[S] →+* k[G]` is isomorphic, as a `k[G]`-module, to the module of the representation of
`G` induced from the representation of `S` on `M`. -/
noncomputable def balancedExtensionEquivIndAsModule :
    (Representation.ind S.subtype (Representation.ofModule' (k := k) (G := S) M)).asModule
      ≃ₗ[k[G]] BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) M :=
  LinearEquiv.ofLinearMap (indInvK0 S) (indFwd S)
    (by
      apply BalancedExtension.hom_ext
      intro p
      have h1p : indFwd S (BalancedExtension.tmul
          (MonoidAlgebra.mapDomainRingHom k S.subtype) (1 : k[G]) p) =
          Representation.IndV.mk S.subtype (Representation.ofModule' (k := k) (G := S) M) 1 p := by
        simp only [indFwd, BalancedExtension.lift_tmul, one_smul]
        rfl
      have hsingle11 : (MonoidAlgebra.single (1 : G) (1 : k) : k[G]) = 1 := by
        have h := congrFun (MonoidAlgebra.coe_algebraMap (R := k) (A := k) (M := G)) (1 : k)
        simp only [Function.comp_apply, map_one] at h
        exact h.symm
      change indInv S (indFwd S (BalancedExtension.tmul
          (MonoidAlgebra.mapDomainRingHom k S.subtype) (1 : k[G]) p)) =
        BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k S.subtype) (1 : k[G]) p
      rw [h1p, indInv_mk, inv_one, hsingle11])
    (by
      have key : ∀ (h : G) (d : k) (m : M),
          (indFwd S ∘ₗ indInvK0 S)
            (Representation.IndV.mk S.subtype (Representation.ofModule' (k := k) (G := S) M) h
              (d • m)) =
            Representation.IndV.mk S.subtype (Representation.ofModule' (k := k) (G := S) M) h
              (d • m) := by
        intro h d m
        change indFwd S (indInv S (Representation.IndV.mk S.subtype
            (Representation.ofModule' (k := k) (G := S) M) h (d • m))) =
          Representation.IndV.mk S.subtype (Representation.ofModule' (k := k) (G := S) M) h
            (d • m)
        rw [indInv_mk_single, indFwd_tmul, Representation.asAlgebraHom_single,
          LinearMap.smul_apply, Representation.ind_mk, one_mul, inv_inv, ← map_smul]
      have key' : (indFwd S ∘ₗ indInvK0 S).restrictScalars k =
          (LinearMap.id : (Representation.ind S.subtype
              (Representation.ofModule' (k := k) (G := S) M)).asModule →ₗ[k[G]]
              (Representation.ind S.subtype
              (Representation.ofModule' (k := k) (G := S) M)).asModule).restrictScalars k := by
        apply Representation.IndV.hom_ext
        intro h
        apply LinearMap.ext
        intro m
        change (indFwd S ∘ₗ indInvK0 S) (Representation.IndV.mk S.subtype
            (Representation.ofModule' (k := k) (G := S) M) h m) =
          Representation.IndV.mk S.subtype (Representation.ofModule' (k := k) (G := S) M) h m
        have hkm := key h 1 m
        rwa [one_smul] at hkm
      apply LinearMap.ext
      intro x
      exact LinearMap.congr_fun key' x)

end BalancedExtensionInd

section CartanInduction

variable (S : Subgroup G)

/-- **Restriction on `K₀` of finitely generated projective modules.** For a subgroup `S`
of `G`, restriction of finitely generated projective `k[G]`-modules to `k[S]`-modules, on
Grothendieck groups: defined through the split Grothendieck group, using that the exact
structure on finitely generated projective modules is the split one. -/
noncomputable def resProjK0 :
    ExactK0.{u} (finiteProjectiveModulesExactStructure k[G]) →+
      ExactK0.{u} (finiteProjectiveModulesExactStructure k[S]) := by
  have hfin : (letI := (MonoidAlgebra.mapDomainRingHom k S.subtype).toModule;
      Module.Finite k[↥S] k[G]) :=
    MonoidAlgebra.mapDomainRingHom_moduleFinite_of_finite S.subtype
  have hproj : (letI := (MonoidAlgebra.mapDomainRingHom k S.subtype).toModule;
      Module.Projective k[↥S] k[G]) := by
    let := (MonoidAlgebra.mapDomainRingHom k S.subtype).toModule
    exact Module.Projective.of_basis (MonoidAlgebra.basisCosets k S.subtype S.subtype_injective)
  exact (ExactK0.fromSplitEquiv.{u} (E := finiteProjectiveModulesExactStructure k[↥S])
      (fun hT ↦ by simpa only [finiteProjectiveModulesExactStructure_eq_split,
        ExactStructure.split_conflation] using hT)).toAddMonoidHom.comp
    (((MonoidAlgebra.mapDomainRingHom k S.subtype).finiteProjectiveModulesK0Restrict
      hfin hproj).comp
      (ExactK0.fromSplitEquiv.{u} (E := finiteProjectiveModulesExactStructure k[G])
        (fun hT ↦ by simpa only [finiteProjectiveModulesExactStructure_eq_split,
          ExactStructure.split_conflation] using hT)).symm.toAddMonoidHom)

/-- The Cartan map of a group algebra commutes with restriction of projective modules:
restricting a projective `k[G]`-module and then applying the Cartan map of `k[S]` agrees
with applying the Cartan map of `k[G]` and then restricting finite modules. -/
theorem resK0_cartanMap (x : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :
    resK0 k S.subtype (cartanMap k[G] x) = cartanMap k[↥S] (resProjK0 S x) := by
  obtain ⟨y, rfl⟩ := (ExactK0.fromSplitEquiv.{u}
    (E := finiteProjectiveModulesExactStructure k[G])
    (fun hT ↦ by simpa only [finiteProjectiveModulesExactStructure_eq_split,
      ExactStructure.split_conflation] using hT)).surjective x
  induction y using SplitK0.induction_on with
  | zero => simp
  | of P =>
    rw [ExactK0.fromSplitEquiv_apply, ExactK0.fromSplit_of, cartanMap_of, resK0_of]
    simp only [resProjK0, AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom,
      Function.comp_apply]
    rw [ExactK0.fromSplitEquiv_symm_of (fun hT ↦ by
        simpa only [finiteProjectiveModulesExactStructure_eq_split,
          ExactStructure.split_conflation] using hT),
      RingHom.finiteProjectiveModulesK0Restrict_of, ExactK0.fromSplitEquiv_apply,
      ExactK0.fromSplit_of, cartanMap_of]
    · refine ExactK0.of_congr (ObjectProperty.isoMk _ ?_)
      exact (RingHom.finiteModulesRestrictScalarsCompιIso
          (MonoidAlgebra.mapDomainRingHom k S.subtype)
          (MonoidAlgebra.mapDomainRingHom_moduleFinite_of_finite S.subtype)).app
          ⟨P.obj, (ModuleCat.isFG_iff P.obj).mpr
            (finiteProjectiveModules_iff.mp P.property).1⟩ ≪≫
        ((RingHom.finiteProjectiveModulesRestrictScalarsCompιIso
          (MonoidAlgebra.mapDomainRingHom k S.subtype)
          (MonoidAlgebra.mapDomainRingHom_moduleFinite_of_finite S.subtype)
          (by
            let := (MonoidAlgebra.mapDomainRingHom k S.subtype).toModule
            exact Module.Projective.of_basis
              (MonoidAlgebra.basisCosets k S.subtype S.subtype_injective))).app P).symm
    · exact fun {S₁} hS₁ ↦ by
        simpa only [finiteProjectiveModulesExactStructure_eq_split,
          ExactStructure.split_conflation] using hS₁
  | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | neg y h => simp only [map_neg, h]

/-- The Cartan map of a group algebra commutes with induction of projective modules:
inducing a projective `k[S]`-module and then applying the Cartan map of `k[G]` agrees with
applying the Cartan map of `k[S]` and then inducing finite modules. The module-level input
is `TauCeti.balancedExtensionEquivIndAsModule`. -/
theorem cartanMap_projIndK0 :
    (cartanMap k[G]).comp (projIndK0 S) = (indK0 k S).comp (cartanMap k[S]) := by
  apply ExactK0.hom_ext
  intro P
  let hModuleK : Module k P.obj := Module.compHom P.obj (algebraMap k k[↥S])
  have hsmK : ∀ (r : k) (x : P.obj), r • x = (algebraMap k k[↥S] r) • x := by
    intro r x
    with_unfolding_all rfl
  have hTower : IsScalarTower k k[↥S] P.obj :=
    IsScalarTower.of_algebraMap_smul (fun r x => (hsmK r x).symm)
  have hPfin : Module.Finite k[↥S] P.obj := (finiteProjectiveModules_iff.mp P.property).1
  have hfinK : Module.Finite k P.obj := Module.Finite.trans k[↥S] P.obj
  have hfinBE : Module.Finite k[G]
      (BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) P.obj) := inferInstance
  have _hfinBEk : Module.Finite k
      (BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) P.obj) :=
    Module.Finite.trans k[G] _
  have eG : (Representation.ofModule' (k := k) (G := G)
      (BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) P.obj)).asModule
      ≃ₗ[k[G]] BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) P.obj :=
    { toFun := id,
      map_add' := fun _ _ => rfl,
      map_smul' := fun r x => Representation.asAlgebraHom_ofModule'_apply
        (BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) P.obj) r x,
      invFun := id,
      left_inv := fun _ => rfl,
      right_inv := fun _ => rfl }
  have eS : (Representation.ofModule' (k := k) (G := S) P.obj).asModule ≃ₗ[k[↥S]] P.obj :=
    { toFun := id,
      map_add' := fun _ _ => rfl,
      map_smul' := fun r x => Representation.asAlgebraHom_ofModule'_apply P.obj r x,
      invFun := id,
      left_inv := fun _ => rfl,
      right_inv := fun _ => rfl }
  have hfinAs : Module.Finite k[G] (Representation.ofModule' (k := k) (G := G)
      (BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) P.obj)).asModule :=
    Module.Finite.equiv eG.symm
  have hfinAsS : Module.Finite k[↥S]
      (Representation.ofModule' (k := k) (G := S) P.obj).asModule :=
    Module.Finite.equiv eS.symm
  let eL : (Representation.ind S.subtype
      (Representation.ofModule' (k := k) (G := S) P.obj)).asModule
      ≃ₗ[k] BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) P.obj :=
    { toFun := (balancedExtensionEquivIndAsModule S (M := P.obj)).toFun,
      map_add' := (balancedExtensionEquivIndAsModule S (M := P.obj)).map_add,
      map_smul' := fun c x => by
        have hsc : c • x = (algebraMap k k[G] c) • x := by
          change c • x = (Representation.ind S.subtype
              (Representation.ofModule' (k := k) (G := S) P.obj)).asAlgebraHom
              (algebraMap k k[G] c) x
          rw [show algebraMap k k[G] c = MonoidAlgebra.single (1 : G) c from by simp,
            Representation.asAlgebraHom_single, map_one]
          rfl
        have hBE : ∀ y : BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) P.obj,
            c • y = (algebraMap k k[G] c) • y := fun y => rfl
        change (balancedExtensionEquivIndAsModule S (M := P.obj)) (c • x) =
          c • (balancedExtensionEquivIndAsModule S (M := P.obj)) x
        rw [hsc, (balancedExtensionEquivIndAsModule S (M := P.obj)).map_smul, ← hBE],
      invFun := (balancedExtensionEquivIndAsModule S (M := P.obj)).invFun,
      left_inv := (balancedExtensionEquivIndAsModule S (M := P.obj)).left_inv,
      right_inv := (balancedExtensionEquivIndAsModule S (M := P.obj)).right_inv }
  have he : ∀ g : G, ∀ x : (Representation.ind S.subtype
        (Representation.ofModule' (k := k) (G := S) P.obj)).asModule,
      eL ((Representation.ind S.subtype
          (Representation.ofModule' (k := k) (G := S) P.obj)) g x) =
        (Representation.ofModule' (k := k) (G := G)
          (BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) P.obj)) g
          (eL x) := by
    intro g x
    have h1 : (Representation.ind S.subtype
        (Representation.ofModule' (k := k) (G := S) P.obj)) g x =
        (MonoidAlgebra.single g (1 : k) : k[G]) • x := by
      change (Representation.ind S.subtype
          (Representation.ofModule' (k := k) (G := S) P.obj)) g x =
        (Representation.ind S.subtype
          (Representation.ofModule' (k := k) (G := S) P.obj)).asAlgebraHom
          (MonoidAlgebra.single g (1 : k)) x
      rw [Representation.asAlgebraHom_single, one_smul]
    have h2 : (Representation.ofModule' (k := k) (G := G)
        (BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) P.obj)) g (eL x) =
        (MonoidAlgebra.single g (1 : k) : k[G]) •
          (balancedExtensionEquivIndAsModule S (M := P.obj)) x :=
      Representation.ofModule'_apply _ _ _
    rw [h1, h2]
    exact (balancedExtensionEquivIndAsModule S (M := P.obj)).map_smul _ _
  have e : (Representation.ofModule' (k := k) (G := S) P.obj).ind S.subtype |>.Equiv
      (Representation.ofModule' (k := k) (G := G)
        (BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) P.obj)) :=
    Representation.Equiv.mk eL (fun g => LinearMap.ext fun x => he g x)
  simp only [AddMonoidHom.comp_apply]
  trans ExactK0.of (FGModuleCat.of k[G]
    (Representation.ofModule' (k := k) (G := G)
      (BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) P.obj)).asModule)
  · rw [projIndK0, RingHom.finiteProjectiveModulesK0Extend_of, cartanMap_of]
    exact ExactK0.of_congr (ObjectProperty.isoMk _
      (eqToIso (RingHom.finiteProjectiveModulesExtendScalars_obj_obj
        (MonoidAlgebra.mapDomainRingHom k S.subtype) P) ≪≫ eG.symm.toModuleIso))
  · rw [cartanMap_of]
    have hconv : (ExactK0.of (⟨P.obj, (ModuleCat.isFG_iff P.obj).mpr
            (finiteProjectiveModules_iff.mp P.property).1⟩ :
            FGModuleCat.{u} k[↥S]) :
          ExactK0.{u} (finiteModulesExactStructure k[↥S])) =
        ExactK0.of (FGModuleCat.of k[↥S]
          (Representation.ofModule' (k := k) (G := S) P.obj).asModule) :=
      ExactK0.of_congr (ObjectProperty.isoMk _ eS.symm.toModuleIso)
    rw [hconv, ← indK0_of_asModule_of_equiv k S _ _ e]

end CartanInduction


section ProjK0Of

variable (D : Subgroup G)

/-- Restriction of projective modules on `K₀`, evaluated on a generator: it is the class
of any finitely generated projective `k[D]`-module isomorphic to the restricted module. -/
theorem resProjK0_of_linearEquiv (Ph : (finiteProjectiveModules k[G]).FullSubcategory)
    (Q : (finiteProjectiveModules k[↥D]).FullSubcategory)
    (e : (ModuleCat.restrictScalars (MonoidAlgebra.mapDomainRingHom k D.subtype)).obj
        Ph.obj ≃ₗ[k[↥D]] Q.obj) :
    resProjK0 D (ExactK0.of Ph) =
      (ExactK0.of Q : ExactK0.{u} (finiteProjectiveModulesExactStructure k[↥D])) := by
  simp only [resProjK0, AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom,
    Function.comp_apply]
  rw [ExactK0.fromSplitEquiv_symm_of (fun hT ↦ by
      simpa only [finiteProjectiveModulesExactStructure_eq_split,
        ExactStructure.split_conflation] using hT),
    RingHom.finiteProjectiveModulesK0Restrict_of_linearEquiv _ _ _ _ _ e,
    ExactK0.fromSplitEquiv_apply, ExactK0.fromSplit_of]
  · exact fun {S₁} hS₁ ↦ by
      simpa only [finiteProjectiveModulesExactStructure_eq_split,
        ExactStructure.split_conflation] using hS₁

omit [Finite G] in
/-- Induction of projective modules on `K₀`, evaluated on a generator: it is the class of
any finitely generated projective `k[G]`-module isomorphic to the extension of scalars
of the generator. -/
theorem projIndK0_of_linearEquiv (Q : (finiteProjectiveModules k[↥D]).FullSubcategory)
    (Q' : (finiteProjectiveModules k[G]).FullSubcategory)
    (θ : BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) Q.obj
      ≃ₗ[k[G]] Q'.obj) :
    projIndK0 D (ExactK0.of Q) =
      (ExactK0.of Q' : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) := by
  rw [projIndK0]
  exact RingHom.finiteProjectiveModulesK0Extend_of_linearEquiv _ _ _ θ

end ProjK0Of

end TauCeti
