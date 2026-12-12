/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Extension
public import TauCeti.RepresentationTheory.AsModule
public import TauCeti.RepresentationTheory.OfModule
public import Mathlib.RepresentationTheory.Induced

/-!
# Induction of a module is its balanced extension along a group homomorphism

For a homomorphism `φ : H →* G` of groups and a commutative ring `k`, extension of scalars
of a `k[H]`-module `M` along `MonoidAlgebra.mapDomainRingHom k φ : k[H] →+* k[G]` is the
balanced extension `BalancedExtension (MonoidAlgebra.mapDomainRingHom k φ) M`, and the
representation of `G` induced from the representation of `H` on `M` along `φ` has this
balanced extension as its module. No finiteness or injectivity hypothesis on `φ` is needed.
This file constructs the identification: the forward map is extension of scalars of the
canonical map `M → Ind(M)`, and the inverse sends a monomial tensor to the balanced tensor of
the inverse monomial.

## Main results

* `MonoidHom.indAsModuleEquivBalancedExtension`: the balanced extension of a `k[H]`-module
  along `MonoidAlgebra.mapDomainRingHom k φ` is the module of the induced representation.
-/

public section

open CategoryTheory TensorProduct
open scoped MonoidAlgebra

namespace TauCeti

universe u

variable {k G H : Type*} [CommRing k] [Group G] [Group H]

attribute [local instance low] BalancedExtension.moduleBase

section BalancedExtensionInd

variable (φ : H →* G) {M : Type*} [AddCommGroup M] [Module k[H] M] [Module k M]
  [IsScalarTower k k[H] M]

/-- The action of a monomial of `k[G]` on a generator of the induced representation,
computed through the `asAlgebraHom` of the induced representation: it is the scalar action
on the generator at the translated index. The proofs below rewrite with this named
computation instead of unfolding the `asModule` action at each site. -/
private theorem ind_asAlgebraHom_single_mk (g : G) (c : k) (h : G) (m : M) :
    (Representation.ind φ (Representation.ofModule' (k := k) (G := H) M)).asAlgebraHom
        (MonoidAlgebra.single g c)
        (Representation.IndV.mk φ (Representation.ofModule' (k := k) (G := H) M) h m) =
      c • Representation.IndV.mk φ (Representation.ofModule' (k := k) (G := H) M)
        (h * g⁻¹) m := by
  rw [Representation.asAlgebraHom_single, LinearMap.smul_apply, Representation.ind_mk]

/-- The canonical map of a `k[H]`-module `M` into the module of the induced representation, as
a semilinear map along `MonoidAlgebra.mapDomainRingHom k φ : k[H] →+* k[G]`: it sends
`m` to the class of
`1 ⊗ₜ m`. -/
private noncomputable def indInclude :
    M →ₛₗ[MonoidAlgebra.mapDomainRingHom k φ]
      (Representation.ind φ (Representation.ofModule' (k := k) (G := H) M)).asModule where
  toFun m := Representation.IndV.mk φ (Representation.ofModule' (k := k) (G := H) M) 1 m
  map_add' m₁ m₂ := map_add _ _ _
  map_smul' := by
    intro r
    induction r using MonoidAlgebra.induction_linear with
    | zero =>
      intro m
      -- The `asModule` action does not match `zero_smul`'s pattern, so it is
      -- restated as `hz` (direct `simp`/`rw` closes fail on this goal).
      have hz : ∀ x : (Representation.ind φ
          (Representation.ofModule' (k := k) (G := H) M)).asModule,
          (0 : k[G]) • x = 0 := fun x => zero_smul _ _
      rw [zero_smul, map_zero, map_zero]
      exact (hz _).symm
    | add r₁ r₂ hr₁ hr₂ =>
      intro m; rw [add_smul, map_add, hr₁, hr₂, map_add]; exact (add_smul _ _ _).symm
    | single s c =>
      intro m
      have hsm : (MonoidAlgebra.single s c : k[H]) • m =
          c • ((Representation.ofModule' (k := k) (G := H) M) s m) := by
        rw [← Representation.asAlgebraHom_ofModule'_apply M (MonoidAlgebra.single s c) m,
          Representation.asAlgebraHom_single, LinearMap.smul_apply]
      have hmk : Representation.IndV.mk φ (Representation.ofModule' (k := k) (G := H) M) 1
          ((Representation.ofModule' (k := k) (G := H) M) s m) =
          Representation.IndV.mk φ (Representation.ofModule' (k := k) (G := H) M)
            ((φ s)⁻¹) m := by
        have h3 := Representation.Coinvariants.mk_inv_tmul
          (ρ := (Representation.leftRegular k G).comp φ)
          (τ := Representation.ofModule' (k := k) (G := H) M)
          ((MonoidAlgebra.single 1 1 : k[G])) m s
        have h4 : ((Representation.leftRegular k G).comp φ) s⁻¹
            (MonoidAlgebra.single 1 1 : k[G]) =
            MonoidAlgebra.single ((φ s)⁻¹) 1 := by
          rw [MonoidHom.comp_apply, map_inv]
          simp [Representation.leftRegular]
        rw [h4] at h3
        exact h3.symm
      rw [hsm, map_smul, MonoidAlgebra.mapDomainRingHom_apply,
        MonoidAlgebra.mapDomain_single]
      -- The change unfolds the `k[G]`-action on the induced module's `asModule`
      -- into the `asAlgebraHom` application.
      change c • Representation.IndV.mk φ
          (Representation.ofModule' (k := k) (G := H) M) 1
          ((Representation.ofModule' (k := k) (G := H) M) s m) =
        (Representation.ind φ (Representation.ofModule' (k := k) (G := H) M)).asAlgebraHom
          (MonoidAlgebra.single (φ s) c)
          (Representation.IndV.mk φ (Representation.ofModule' (k := k) (G := H) M) 1 m)
      rw [ind_asAlgebraHom_single_mk, one_mul, hmk]

/-- The forward map of the identification of the balanced extension with the induced
representation: extension of scalars of the canonical map `M → Ind(M)`. -/
private noncomputable def indFwd :
    BalancedExtension (MonoidAlgebra.mapDomainRingHom k φ) M →ₗ[k[G]]
      (Representation.ind φ (Representation.ofModule' (k := k) (G := H) M)).asModule :=
  BalancedExtension.lift (indInclude φ)

private theorem indFwd_tmul (s : k[G]) (m : M) :
    indFwd φ (BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k φ) s m) =
      (Representation.ind φ (Representation.ofModule' (k := k) (G := H) M)).asAlgebraHom s
        (Representation.IndV.mk φ (Representation.ofModule' (k := k) (G := H) M) 1 m) :=
  BalancedExtension.lift_tmul _ _ _

/-- The canonical map of a `k[H]`-module `M` into its balanced extension, as a `k`-linear
map: it sends `m` to the balanced tensor `1 ⊗ m`. -/
private noncomputable def indTmulOne :
    M →ₗ[k] BalancedExtension (MonoidAlgebra.mapDomainRingHom k φ) M where
  toFun m := BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k φ) 1 m
  map_add' x y := BalancedExtension.tmul_add _ _ _
  map_smul' := by
    intro c m
    have hsm : c • m = (algebraMap k k[H] c) • m :=
      (IsScalarTower.algebraMap_smul (A := k[H]) c m).symm
    rw [hsm, BalancedExtension.one_tmul_smul]
    congr 1
    simp [MonoidAlgebra.mapDomainRingHom_apply]

/-- The bilinear map underlying the inverse of the identification of the balanced extension
with the induced representation: it sends `s ∈ k[G]` and `m ∈ M` to the balanced tensor of
the inverse monomial of `s` with `m`, summed over the monomials of `s`. It is the composite
of the coefficient equivalence `MonoidAlgebra.coeffLinearEquiv` with the `Finsupp.lift` of
the family sending `h : G` to the action of `h⁻¹` on the balanced extension, precomposed
with the canonical map `indTmulOne`. -/
private noncomputable def indInvBilinear :
    k[G] →ₗ[k] M →ₗ[k] BalancedExtension (MonoidAlgebra.mapDomainRingHom k φ) M :=
  (Finsupp.lift (M →ₗ[k] BalancedExtension (MonoidAlgebra.mapDomainRingHom k φ) M) k G
      (fun h ↦ (Representation.ofModule' (k := k) (G := G)
        (BalancedExtension (MonoidAlgebra.mapDomainRingHom k φ) M)) h⁻¹ ∘ₗ
          indTmulOne φ)) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

/-- The inverse of the identification of the balanced extension with the induced
representation, at the level of tensor products. -/
private noncomputable def indInvTensor :
    k[G] ⊗[k] M →ₗ[k] BalancedExtension (MonoidAlgebra.mapDomainRingHom k φ) M :=
  TensorProduct.lift (indInvBilinear φ)

private theorem indInvBilinear_single (h : G) (c : k) (m : M) :
    indInvBilinear φ (MonoidAlgebra.single h c : k[G]) m =
      BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k φ)
        (MonoidAlgebra.single h⁻¹ c) m := by
  have hcoeff : ⇑(MonoidAlgebra.coeffLinearEquiv k) ((MonoidAlgebra.single h c : k[G])) =
      Finsupp.single h c := by
    simp [MonoidAlgebra.coeffLinearEquiv_apply]
  simp only [indInvBilinear, LinearMap.comp_apply]
  erw [hcoeff]
  rw [Finsupp.lift_apply, Finsupp.sum_single_index (by simp)]
  simp [indTmulOne, BalancedExtension.smul_tmul, Representation.ofModule'_apply,
    MonoidAlgebra.smul_single, smul_eq_mul]

private theorem indInvTensor_single_tmul (h : G) (c : k) (m : M) :
    indInvTensor φ ((MonoidAlgebra.single h c : k[G]) ⊗ₜ[k] m) =
      BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k φ)
        (MonoidAlgebra.single h⁻¹ c) m := by
  rw [indInvTensor, TensorProduct.lift.tmul]
  exact indInvBilinear_single φ h c m

private theorem indInvTensor_tprod_single (s : H) (h : G) (c : k) (m : M) :
    indInvTensor φ ((Representation.tprod ((Representation.leftRegular k G).comp φ)
        (Representation.ofModule' (k := k) (G := H) M)) s
        ((MonoidAlgebra.single h c : k[G]) ⊗ₜ[k] m)) =
      indInvTensor φ ((MonoidAlgebra.single h c : k[G]) ⊗ₜ[k] m) := by
  have hA : (Representation.leftRegular k G) (φ s)
      (MonoidAlgebra.single h c : k[G]) = MonoidAlgebra.single (φ s * h) c := by
    simp [Representation.leftRegular]
  rw [Representation.tprod_apply, TensorProduct.map_tmul, MonoidHom.comp_apply, hA,
    indInvTensor_single_tmul, Representation.ofModule'_apply, BalancedExtension.tmul_smul]
  -- The remaining step is monomial normalization: the translated monomial is the
  -- inverse monomial of `h`.
  simp [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
    MonoidAlgebra.single_mul_single, indInvTensor_single_tmul]

private theorem indInvTensor_invariant (s : H) :
    indInvTensor φ ∘ₗ (Representation.tprod ((Representation.leftRegular k G).comp φ)
      (Representation.ofModule' (k := k) (G := H) M)) s = indInvTensor φ := by
  apply TensorProduct.ext'
  intro a m
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
  | single h c => exact indInvTensor_tprod_single φ s h c m

/-- The inverse of the identification of the balanced extension with the induced
representation, descended to coinvariants. -/
private noncomputable def indInv :
    (Representation.ind φ (Representation.ofModule' (k := k) (G := H) M)).asModule →ₗ[k]
      BalancedExtension (MonoidAlgebra.mapDomainRingHom k φ) M :=
  Representation.Coinvariants.lift
    (Representation.tprod ((Representation.leftRegular k G).comp φ)
      (Representation.ofModule' (k := k) (G := H) M))
    (indInvTensor φ) (indInvTensor_invariant φ)

private theorem indInv_mk_tensor (x : k[G] ⊗[k] M) :
    indInv φ (Representation.Coinvariants.mk
      (Representation.tprod ((Representation.leftRegular k G).comp φ)
        (Representation.ofModule' (k := k) (G := H) M)) x) =
      indInvTensor φ x :=
  Representation.Coinvariants.lift_mk _ _ _ _

private theorem indInv_mk (h : G) (m : M) :
    indInv φ (Representation.IndV.mk φ (Representation.ofModule' (k := k) (G := H) M) h m) =
      BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k φ)
        (MonoidAlgebra.single h⁻¹ (1 : k)) m := by
  -- `IndV.mk` is, by definition, the coinvariant class of the pure tensor
  -- `single h 1 ⊗ₜ m`; make that unfolding explicit before applying the tensor-level
  -- computation.
  have hmk : Representation.IndV.mk φ (Representation.ofModule' (k := k) (G := H) M) h m =
      Representation.Coinvariants.mk
        (Representation.tprod ((Representation.leftRegular k G).comp φ)
          (Representation.ofModule' (k := k) (G := H) M))
        ((MonoidAlgebra.single h (1 : k) : k[G]) ⊗ₜ[k] m) := rfl
  rw [hmk]
  exact (indInv_mk_tensor φ _).trans (indInvTensor_single_tmul φ h 1 m)

private theorem indInv_smul_mk (g : G) (c : k) (h : G) (m : M) :
    indInv φ ((Representation.ind φ
        (Representation.ofModule' (k := k) (G := H) M)).asAlgebraHom
        (MonoidAlgebra.single g c)
        (Representation.IndV.mk φ
          (Representation.ofModule' (k := k) (G := H) M) h m)) =
      (MonoidAlgebra.single g c : k[G]) • indInv φ
        (Representation.IndV.mk φ
          (Representation.ofModule' (k := k) (G := H) M) h m) := by
  calc indInv φ ((Representation.ind φ
          (Representation.ofModule' (k := k) (G := H) M)).asAlgebraHom
          (MonoidAlgebra.single g c)
          (Representation.IndV.mk φ
            (Representation.ofModule' (k := k) (G := H) M) h m))
      = indInv φ (c • (Representation.IndV.mk φ
            (Representation.ofModule' (k := k) (G := H) M) (h * g⁻¹)) m) := by
        rw [ind_asAlgebraHom_single_mk]
    _ = c • indInv φ (Representation.IndV.mk φ
            (Representation.ofModule' (k := k) (G := H) M) (h * g⁻¹) m) :=
        map_smul (indInv φ) c _
    _ = c • BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k φ)
            (MonoidAlgebra.single (h * g⁻¹)⁻¹ (1 : k)) m := by
        rw [indInv_mk]
    _ = BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k φ)
            (MonoidAlgebra.single (g * h⁻¹) c) m := by
        rw [BalancedExtension.smul_tmul', MonoidAlgebra.smul_single, smul_eq_mul,
          mul_one, mul_inv_rev, inv_inv]
    _ = (MonoidAlgebra.single g c : k[G]) • BalancedExtension.tmul
            (MonoidAlgebra.mapDomainRingHom k φ)
            (MonoidAlgebra.single h⁻¹ (1 : k)) m := by
        rw [BalancedExtension.smul_tmul, MonoidAlgebra.single_mul_single, mul_one]
    _ = (MonoidAlgebra.single g c : k[G]) • indInv φ
            (Representation.IndV.mk φ
              (Representation.ofModule' (k := k) (G := H) M) h m) := by
        rw [indInv_mk]

/-- The inverse identification, upgraded to a `k[G]`-linear map. -/
private noncomputable def indInvK0 :
    (Representation.ind φ (Representation.ofModule' (k := k) (G := H) M)).asModule
      →ₗ[k[G]] BalancedExtension (MonoidAlgebra.mapDomainRingHom k φ) M where
  toFun := indInv φ
  map_add' := map_add _
  map_smul' := by
    intro a
    induction a using MonoidAlgebra.induction_linear with
    | zero => intro x; simp
    | add a b ha hb => intro x; simp only [add_smul, map_add, ha, hb]
    | single g c =>
      suffices hmaps : (indInv φ ∘ₗ (Representation.ind φ
            (Representation.ofModule' (k := k) (G := H) M)).asAlgebraHom
            (MonoidAlgebra.single g c)) =
          ((Algebra.lsmul k k (BalancedExtension (MonoidAlgebra.mapDomainRingHom k φ) M)
            (MonoidAlgebra.single g c)) ∘ₗ indInv φ) by
        intro x
        exact LinearMap.congr_fun hmaps x
      apply Representation.IndV.hom_ext
      intro h
      apply LinearMap.ext
      intro m
      simp only [LinearMap.comp_apply]
      exact indInv_smul_mk φ g c h m

private theorem indInvK0_apply (x : (Representation.ind φ
    (Representation.ofModule' (k := k) (G := H) M)).asModule) :
    indInvK0 φ x = indInv φ x := rfl

/-- **The balanced extension of a module is the induced representation.** For a group
homomorphism `φ : H →* G` and a `k[H]`-module `M`, the balanced extension of `M` along
`MonoidAlgebra.mapDomainRingHom k φ : k[H] →+* k[G]` is isomorphic, as a `k[G]`-module,
to the module of the representation of `G` induced from the representation of `H` on `M`
along `φ`. -/
noncomputable def _root_.MonoidHom.indAsModuleEquivBalancedExtension :
    (Representation.ind φ (Representation.ofModule' (k := k) (G := H) M)).asModule
      ≃ₗ[k[G]] BalancedExtension (MonoidAlgebra.mapDomainRingHom k φ) M :=
  LinearEquiv.ofLinearMap (indInvK0 φ) (indFwd φ)
    (by
      apply BalancedExtension.hom_ext
      intro p
      have h1p : indFwd φ (BalancedExtension.tmul
          (MonoidAlgebra.mapDomainRingHom k φ) (1 : k[G]) p) =
          Representation.IndV.mk φ (Representation.ofModule' (k := k) (G := H) M) 1 p := by
        rw [indFwd_tmul, map_one, one_apply_eq_self]
      -- The change unfolds the equivalence applied after its own inverse into
      -- `indInv φ ∘ indFwd φ`, through `indInvK0_apply`.
      change indInv φ (indFwd φ (BalancedExtension.tmul
          (MonoidAlgebra.mapDomainRingHom k φ) (1 : k[G]) p)) =
        BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k φ) (1 : k[G]) p
      rw [h1p, indInv_mk, inv_one, MonoidAlgebra.one_def.symm])
    (by
      have key : ∀ (h : G) (m : M),
          (indFwd φ ∘ₗ indInvK0 φ)
            (Representation.IndV.mk φ (Representation.ofModule' (k := k) (G := H) M) h m) =
            Representation.IndV.mk φ (Representation.ofModule' (k := k) (G := H) M) h m := by
        intro h m
        -- The change unfolds the composite `indFwd φ ∘ₗ indInvK0 φ` at a generator
        -- into `indFwd φ (indInv φ ·)`, through `indInvK0_apply`.
        change indFwd φ (indInv φ (Representation.IndV.mk φ
            (Representation.ofModule' (k := k) (G := H) M) h m)) =
          Representation.IndV.mk φ (Representation.ofModule' (k := k) (G := H) M) h m
        rw [indInv_mk, indFwd_tmul, ind_asAlgebraHom_single_mk, one_mul, inv_inv,
          one_smul]
      have key' : (indFwd φ ∘ₗ indInvK0 φ).restrictScalars k =
          (LinearMap.id : (Representation.ind φ
              (Representation.ofModule' (k := k) (G := H) M)).asModule →ₗ[k[G]]
              (Representation.ind φ
              (Representation.ofModule' (k := k) (G := H) M)).asModule).restrictScalars k := by
        apply Representation.IndV.hom_ext
        intro h
        apply LinearMap.ext
        intro m
        -- The change unfolds the `k`-restricted composite at a generator into its
        -- pointwise form.
        change (indFwd φ ∘ₗ indInvK0 φ) (Representation.IndV.mk φ
            (Representation.ofModule' (k := k) (G := H) M) h m) =
          Representation.IndV.mk φ (Representation.ofModule' (k := k) (G := H) M) h m
        exact key h m
      apply LinearMap.ext
      intro x
      exact LinearMap.congr_fun key' x)

/-- The identification of the balanced extension with the induced representation, on a
generator of the induced representation: the generator `IndV.mk φ _ h m`, which is by
definition the coinvariant class of the pure tensor `single h 1 ⊗ₜ[k] m`, maps to the
balanced tensor of the inverse monomial `single h⁻¹ 1` with `m`. The statement is in the
simp normal form the `simpNF` linter requires: the left-hand side is the coinvariant-class
form of the generator, not the `IndV.mk` abbreviation. -/
@[simp]
theorem _root_.MonoidHom.indAsModuleEquivBalancedExtension_mk (h : G) (m : M) :
    MonoidHom.indAsModuleEquivBalancedExtension φ
        (Representation.Coinvariants.mk
          (Representation.tprod ((Representation.leftRegular k G).comp φ)
            (Representation.ofModule' (k := k) (G := H) M))
          ((MonoidAlgebra.single h (1 : k) : k[G]) ⊗ₜ[k] m)) =
      BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k φ)
        (MonoidAlgebra.single h⁻¹ 1) m :=
  indInv_mk φ h m

/-- The inverse of the identification of the balanced extension with the induced
representation, on a pure balanced tensor: `s ⊗ m` maps to the action of `s` on the
generator `IndV.mk φ _ 1 m` of the induced representation. -/
@[simp]
theorem _root_.MonoidHom.indAsModuleEquivBalancedExtension_symm_tmul (s : k[G]) (m : M) :
    (MonoidHom.indAsModuleEquivBalancedExtension φ).symm
        (BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k φ) s m) =
      (Representation.ind φ (Representation.ofModule' (k := k) (G := H) M)).asAlgebraHom
        s (Representation.IndV.mk φ (Representation.ofModule' (k := k) (G := H) M)
          1 m) :=
  indFwd_tmul φ s m

/-- **The induced representation is the representation on the balanced extension.**
For a `k[H]`-module `M` with a compatible `k`-module structure, the representation of `G`
induced along `φ` from the representation of `H` on `M` is equivalent to the representation
of `G` on the balanced extension of `M` along `MonoidAlgebra.mapDomainRingHom k φ`: the
underlying `k`-linear equivalence is `MonoidHom.indAsModuleEquivBalancedExtension`,
and the content is that it intertwines the two `G`-actions. This is the representation-level
companion of `MonoidHom.indAsModuleEquivBalancedExtension`, obtained from it by the standard
module-to-representation conversion `Representation.equivOfAsModuleLinearEquiv`. -/
noncomputable def _root_.MonoidHom.indEquivBalancedExtension :
    ((Representation.ofModule' (k := k) (G := H) M).ind φ).Equiv
      (Representation.ofModule' (k := k) (G := G)
        (BalancedExtension (MonoidAlgebra.mapDomainRingHom k φ) M)) :=
  Representation.equivOfAsModuleLinearEquiv
    ((MonoidHom.indAsModuleEquivBalancedExtension φ).trans
      (Representation.ofModule'AsModuleEquiv
        (BalancedExtension (MonoidAlgebra.mapDomainRingHom k φ) M)).symm)

/-- The representation equivalence of the balanced extension with the induced
representation, on a generator of the induced representation: the generator
`IndV.mk φ _ h m`, which is by definition the coinvariant class of the pure tensor
`single h 1 ⊗ₜ[k] m`, maps to the balanced tensor of the inverse monomial
`single h⁻¹ 1` with `m`. The statement is in the simp normal form the `simpNF`
linter requires: the left-hand side is the coinvariant-class form of the generator,
not the `IndV.mk` abbreviation. -/
@[simp]
theorem _root_.MonoidHom.indEquivBalancedExtension_mk (h : G) (m : M) :
    MonoidHom.indEquivBalancedExtension φ
        (Representation.Coinvariants.mk
          (Representation.tprod ((Representation.leftRegular k G).comp φ)
            (Representation.ofModule' (k := k) (G := H) M))
          ((MonoidAlgebra.single h (1 : k) : k[G]) ⊗ₜ[k] m)) =
      BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k φ)
        (MonoidAlgebra.single h⁻¹ 1) m := by
  have hsymm : ∀ x : BalancedExtension (MonoidAlgebra.mapDomainRingHom k φ) M,
      (Representation.ofModule'AsModuleEquiv
        (BalancedExtension (MonoidAlgebra.mapDomainRingHom k φ) M)).symm x =
        (Representation.ofModule' (k := k) (G := G)
          (BalancedExtension (MonoidAlgebra.mapDomainRingHom k φ) M)).asModuleEquiv.symm x := by
    intro x
    rw [LinearEquiv.symm_apply_eq, Representation.ofModule'AsModuleEquiv_apply,
      Representation.asModuleEquiv_symm_apply]
  rw [MonoidHom.indEquivBalancedExtension, Representation.equivOfAsModuleLinearEquiv_apply,
    LinearEquiv.trans_apply, hsymm, LinearEquiv.apply_symm_apply,
    Representation.asModuleEquiv_symm_apply]
  erw [MonoidHom.indAsModuleEquivBalancedExtension_mk]

/-- The inverse of the representation equivalence of the balanced extension with the
induced representation, on a pure balanced tensor: `s ⊗ m` maps to the action of `s` on
the generator `IndV.mk φ _ 1 m` of the induced representation. -/
@[simp]
theorem _root_.MonoidHom.indEquivBalancedExtension_symm_tmul (s : k[G]) (m : M) :
    (MonoidHom.indEquivBalancedExtension φ).symm
        (BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k φ) s m) =
      (Representation.ind φ (Representation.ofModule' (k := k) (G := H) M)).asAlgebraHom
        s (Representation.IndV.mk φ (Representation.ofModule' (k := k) (G := H) M) 1 m) := by
  rw [MonoidHom.indEquivBalancedExtension,
    Representation.equivOfAsModuleLinearEquiv_symm_apply,
    Representation.asModuleEquiv_symm_apply, LinearEquiv.trans_symm, LinearEquiv.symm_symm]
  erw [LinearEquiv.trans_apply]
  erw [Representation.ofModule'AsModuleEquiv_apply, Representation.asModuleEquiv_apply]
  exact MonoidHom.indAsModuleEquivBalancedExtension_symm_tmul φ s m

end BalancedExtensionInd

end TauCeti
