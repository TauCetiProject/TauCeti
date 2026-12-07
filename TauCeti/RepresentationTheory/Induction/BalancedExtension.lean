/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Extension
public import TauCeti.RepresentationTheory.OfModule
public import Mathlib.RepresentationTheory.Induced

/-!
# Induction of a module is its balanced extension along the subgroup inclusion

For a subgroup `S` of a group `G` and a commutative ring `k`, extension of scalars of a
`k[S]`-module `M` along the inclusion `k[S] →+* k[G]` is the balanced extension
`BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) M`, and the representation
of `G` induced from the representation of `S` on `M` has this balanced extension as its
module. This file constructs the identification: the forward map is extension of scalars
of the inclusion `M → Ind(M)`, and the inverse sends a monomial tensor to the balanced
tensor of the inverse monomial.

## Main results

* `TauCeti.indAsModuleEquivBalancedExtension`: the balanced extension of a `k[S]`-module
  along the inclusion `k[S] →+* k[G]` is the module of the induced representation.
-/

public section

open CategoryTheory TensorProduct
open scoped MonoidAlgebra

namespace TauCeti

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

attribute [local instance low] BalancedExtension.moduleBase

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
      -- The change unfolds the `k[G]`-action on the induced module's `asModule`
      -- into the `asAlgebraHom` application.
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
        (MonoidAlgebra.single h⁻¹ (1 : k)) m :=
  (indInv_mk_tensor S ((MonoidAlgebra.single h (1 : k) : k[G]) ⊗ₜ[k] m)).trans
    (indInvTensor_single_tmul S h 1 m)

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
  exact (indInv_mk_tensor S ((MonoidAlgebra.single h (1 : k) : k[G]) ⊗ₜ[k] (c • m))).trans
    (by rw [e2]; exact indInvTensor_single_tmul S h c m)

omit [Finite G] in
/-- The inverse identification commutes with the action of a monomial on a generator
of the induced representation: this is the monomial case of the `map_smul'` computation
for `indInvK0`. -/
private theorem indInv_smul_mk (g : G) (c : k) (h : G) (m : M) :
    indInv S ((Representation.ind S.subtype
        (Representation.ofModule' (k := k) (G := S) M)).asAlgebraHom
        (MonoidAlgebra.single g c)
        (Representation.IndV.mk S.subtype
          (Representation.ofModule' (k := k) (G := S) M) h m)) =
      (MonoidAlgebra.single g c : k[G]) • indInv S
        (Representation.IndV.mk S.subtype
          (Representation.ofModule' (k := k) (G := S) M) h m) := by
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
      suffices hmaps : (indInv S ∘ₗ (Representation.ind S.subtype
            (Representation.ofModule' (k := k) (G := S) M)).asAlgebraHom
            (MonoidAlgebra.single g c)) =
          ({ toFun := fun x => (MonoidAlgebra.single g c : k[G]) • indInv S x,
             map_add' := fun x y => by
               rw [map_add, smul_add],
             map_smul' := fun c' x => by
               -- The change unfolds the `k[G]`-action on the balanced extension.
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
      exact indInv_smul_mk S g c h m

omit [Finite G] in
private theorem indInvK0_apply (x : (Representation.ind S.subtype
    (Representation.ofModule' (k := k) (G := S) M)).asModule) :
    indInvK0 S x = indInv S x := rfl

/-- **The balanced extension of a module is the induced representation.** For a subgroup
`S` of `G` and a `k[S]`-module `M`, the balanced extension of `M` along the inclusion
`k[S] →+* k[G]` is isomorphic, as a `k[G]`-module, to the module of the representation of
`G` induced from the representation of `S` on `M`. -/
noncomputable def indAsModuleEquivBalancedExtension :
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
      -- The change unfolds the equivalence applied after its own inverse into
      -- `indInv S ∘ indFwd S`, through `indInvK0_apply`.
      change indInv S (indFwd S (BalancedExtension.tmul
          (MonoidAlgebra.mapDomainRingHom k S.subtype) (1 : k[G]) p)) =
        BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k S.subtype) (1 : k[G]) p
      rw [h1p, indInv_mk, inv_one, MonoidAlgebra.one_def.symm])
    (by
      have key : ∀ (h : G) (d : k) (m : M),
          (indFwd S ∘ₗ indInvK0 S)
            (Representation.IndV.mk S.subtype (Representation.ofModule' (k := k) (G := S) M) h
              (d • m)) =
            Representation.IndV.mk S.subtype (Representation.ofModule' (k := k) (G := S) M) h
              (d • m) := by
        intro h d m
        -- The change unfolds the composite `indFwd S ∘ₗ indInvK0 S` at a generator
        -- into `indFwd S (indInv S ·)`, through `indInvK0_apply`.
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
        -- The change unfolds the `k`-restricted composite at a generator into its
        -- pointwise form.
        change (indFwd S ∘ₗ indInvK0 S) (Representation.IndV.mk S.subtype
            (Representation.ofModule' (k := k) (G := S) M) h m) =
          Representation.IndV.mk S.subtype (Representation.ofModule' (k := k) (G := S) M) h m
        have hkm := key h 1 m
        rwa [one_smul] at hkm
      apply LinearMap.ext
      intro x
      exact LinearMap.congr_fun key' x)

omit [Finite G] in
/-- The identification of the balanced extension with the induced representation, on a
generator of the induced representation: `IndV.mk S.subtype _ h m` maps to the balanced
tensor of the inverse monomial `single h⁻¹ 1` with `m`. -/
@[simp]
theorem indAsModuleEquivBalancedExtension_mk (h : G) (m : M) :
    indAsModuleEquivBalancedExtension S
        (Representation.IndV.mk S.subtype (Representation.ofModule' (k := k) (G := S) M) h m) =
      BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k S.subtype)
        (MonoidAlgebra.single h⁻¹ 1) m :=
  indInv_mk S h m

omit [Finite G] in
/-- The inverse of the identification of the balanced extension with the induced
representation, on a pure balanced tensor: `s ⊗ m` maps to the action of `s` on the
generator `IndV.mk S.subtype _ 1 m` of the induced representation. -/
@[simp]
theorem indAsModuleEquivBalancedExtension_symm_tmul (s : k[G]) (m : M) :
    (indAsModuleEquivBalancedExtension S).symm
        (BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k S.subtype) s m) =
      (Representation.ind S.subtype (Representation.ofModule' (k := k) (G := S) M)).asAlgebraHom
        s (Representation.IndV.mk S.subtype (Representation.ofModule' (k := k) (G := S) M)
          1 m) :=
  indFwd_tmul S s m

end BalancedExtensionInd

end TauCeti
