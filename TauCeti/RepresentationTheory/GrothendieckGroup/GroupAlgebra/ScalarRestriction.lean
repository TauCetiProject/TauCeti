/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.BaseChange
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.RestrictScalars

/-!
# Restriction of scalars on `G₀` along a field extension

Let `K / k` be a finite field extension and `G` a finite monoid. Extension of scalars
(`TauCeti.groupAlgebraBaseChangeK0`) is a ring homomorphism `G₀(k[G]) → G₀(K[G])`, and
restriction of scalars along the coefficient-extension map `k[G] →+* K[G]` is an additive map
`G₀(K[G]) →+ G₀(k[G])` (`TauCeti.scalarResK0`). The composite is multiplication by the degree
`[K : k]`: as a `k[G]`-module, `K ⊗[k] V` is a direct sum of `[K : k]` copies of `V`, one for
each element of a `k`-basis of `K`, with `G` acting through `V` on every summand.

## Main results

* `TauCeti.scalarResK0`: restriction of scalars on `G₀` along a field extension.
* `TauCeti.scalarResK0_groupAlgebraBaseChangeK0`: restriction of scalars after extension of
  scalars is multiplication by `Module.finrank k K` on `G₀(k[G])`.
-/

public section

open CategoryTheory
open scoped MonoidAlgebra TensorProduct

namespace TauCeti

universe u

variable {k : Type u} (K : Type u) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K]
variable {G : Type u} [Monoid G] [Finite G]

/-- The coefficient-extension map `k[G] →+* K[G]` makes `K[G]` a finitely generated
`k[G]`-module: it is already finitely generated over `k`, and the two scalar actions are
compatible. -/
theorem moduleFinite_mapRingHom_monoidAlgebra :
    letI := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
    Module.Finite k[G] K[G] :=
  letI := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
  have hcomp : (MonoidAlgebra.mapRingHom G (algebraMap k K)).comp (algebraMap k k[G])
      = algebraMap k K[G] := by
    ext r s
    simp [MonoidAlgebra.coe_algebraMap, MonoidAlgebra.coeff_single]
  have htor : IsScalarTower k k[G] K[G] := ⟨fun c a b ↦ by
    simp only [RingHom.toModule_smul, Algebra.smul_def, RingHom.comp_apply, map_mul,
      ← DFunLike.congr_fun hcomp c, mul_assoc]⟩
  Module.Finite.of_restrictScalars_finite k k[G] K[G]

/-- **Restriction of scalars on `G₀` along a field extension.** Restricting scalars along the
coefficient-extension map `k[G] →+* K[G]` sends a finitely generated `K[G]`-module to the same
module viewed over `k[G]`, and so induces `G₀(K[G]) →+ G₀(k[G])`. -/
noncomputable def scalarResK0 :
    ExactK0 (finiteModulesExactStructure K[G]) →+
      ExactK0 (finiteModulesExactStructure k[G]) :=
  (MonoidAlgebra.mapRingHom G (algebraMap k K)).finiteModulesK0Restrict
    (moduleFinite_mapRingHom_monoidAlgebra K)

/-- Restriction of scalars sends the class of a module to the class of its restriction of
scalars along the coefficient-extension map. -/
@[simp]
theorem scalarResK0_of (M : FGModuleCat.{u} K[G]) :
    scalarResK0 K (ExactK0.of M) =
      ExactK0.of (((MonoidAlgebra.mapRingHom G (algebraMap k K)).finiteModulesRestrictScalars
        (moduleFinite_mapRingHom_monoidAlgebra K)).obj M) :=
  RingHom.finiteModulesK0Restrict_of _ _ _

section Equiv

variable {ι : Type*} [Fintype ι] {V : Type u} [AddCommGroup V] [Module k V]

/-- The `k`-linear isomorphism `K ⊗[k] V ≃ₗ[k] (ι → V)` attached to a basis of `K` over `k`:
it sends `t ⊗ₜ v` to the function `i ↦ (coordinate of `t` at `i`) • v`. -/
noncomputable def basisTensorPiEquiv (b : Module.Basis ι k K) :
    K ⊗[k] V ≃ₗ[k] (ι → V) :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift (LinearMap.mk₂ k (fun t v i ↦ b.coord i t • v)
      (fun _ _ _ ↦ by funext i; simp [add_smul])
      (fun _ _ _ ↦ by funext i; simp [smul_smul])
      (fun _ _ _ ↦ by funext i; simp [smul_add])
      (fun _ _ _ ↦ by funext i; simp [smul_smul, mul_comm])))
    (∑ i, (TensorProduct.mk k K V (b i)).comp (LinearMap.proj i))
    (by
      classical
      apply LinearMap.ext
      intro f
      funext i
      simp only [LinearMap.comp_apply, map_sum, LinearMap.sum_apply,
        LinearMap.proj_apply, TensorProduct.mk_apply, TensorProduct.lift.tmul,
        LinearMap.mk₂_apply, Finset.sum_apply]
      have hcoord : ∀ j, b.coord i (b j) • f j = if j = i then f i else 0 := by
        intro j
        by_cases hji : j = i
        · subst hji
          simp [Module.Basis.coord_apply, Module.Basis.repr_self]
        · simp [hji, Module.Basis.coord_apply, Module.Basis.repr_self]
      rw [Finset.sum_congr rfl (fun j _ ↦ hcoord j)]
      simp)
    (by
      apply LinearMap.ext
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul t v =>
        simp only [LinearMap.comp_apply, TensorProduct.mk_apply, TensorProduct.lift.tmul,
          LinearMap.mk₂_apply, LinearMap.sum_apply, LinearMap.proj_apply,
          LinearMap.id_apply, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        rw [← TensorProduct.sum_tmul]
        congr 1
        simp_rw [Module.Basis.coord_apply]
        exact b.sum_repr t
      | add x y hx hy => rw [map_add, hx, hy, ← map_add])

omit [FiniteDimensional k K] in
/-- The basis isomorphism sends a pure tensor to its coordinate function. -/
@[simp]
theorem basisTensorPiEquiv_tmul (b : Module.Basis ι k K) (t : K) (v : V) :
    basisTensorPiEquiv K b (t ⊗ₜ[k] v) = fun i ↦ b.coord i t • v := by
  simp [basisTensorPiEquiv]

omit [FiniteDimensional k K] in
/-- The inverse of the basis isomorphism assembles a function into a sum of pure tensors. -/
@[simp]
theorem basisTensorPiEquiv_symm_apply (b : Module.Basis ι k K) (f : ι → V) :
    (basisTensorPiEquiv K b).symm f = ∑ i, (b i) ⊗ₜ[k] f i := by
  simp [basisTensorPiEquiv]

variable [Module k[G] V]

omit [FiniteDimensional k K] [Finite G] in
/-- The basis isomorphism `K ⊗[k] V ≃ₗ[k] (ι → V)` intertwines the two group-algebra actions:
the action of `k[G]` on `K ⊗[k] V` through the scalar extension of a representation, and the
diagonal action on `ι → V`. -/
theorem basisTensorPiEquiv_smul (b : Module.Basis ι k K) (ρ : Representation k G V)
    (hact : ∀ (a : k[G]) (w : V), a • w = ρ.asAlgebraHom a w)
    (a : k[G]) (x : K ⊗[k] V) :
    basisTensorPiEquiv K b ((Representation.baseChange K ρ).asAlgebraHom
        (MonoidAlgebra.mapRingHom G (algebraMap k K) a) x) =
      a • (basisTensorPiEquiv K b) x := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a₁ a₂ h₁ h₂ =>
    rw [map_add (MonoidAlgebra.mapRingHom G (algebraMap k K)) a₁ a₂,
      map_add (Representation.baseChange K ρ).asAlgebraHom _ _,
      LinearMap.add_apply, map_add (basisTensorPiEquiv K b) _ _, h₁, h₂, add_smul]
  | single g r =>
    induction x using TensorProduct.inductionOn with
    | tmul t v =>
      have hmap : MonoidAlgebra.mapRingHom G (algebraMap k K) (MonoidAlgebra.single g r)
          = MonoidAlgebra.single g (algebraMap k K r) := by
        ext s
        by_cases hs : s = g <;> simp [hs, MonoidAlgebra.coeff_single]
      have hbc : (Representation.baseChange K ρ).asAlgebraHom
            (MonoidAlgebra.single g (algebraMap k K r)) (t ⊗ₜ[k] v)
          = r • (t ⊗ₜ[k] (ρ g v)) := by
        rw [Representation.asAlgebraHom_single]
        simp [Representation.baseChange_apply]
      have hpi : ∀ i, (MonoidAlgebra.single g r) • (b.coord i t • v)
          = r • (b.coord i t • (ρ g v)) := by
        intro i
        rw [hact, Representation.asAlgebraHom_single, LinearMap.smul_apply]
        congr 1
        exact map_smul _ _ _
      rw [hmap, hbc, map_smul]
      funext i
      simp only [basisTensorPiEquiv, LinearEquiv.coe_ofLinearMap, TensorProduct.lift.tmul,
        LinearMap.mk₂_apply, Pi.smul_apply]
      rw [hpi i]
    | add x y hx hy =>
      rw [map_add, map_add, hx, hy, map_add (basisTensorPiEquiv K b) x y, ← smul_add]

end Equiv

/-- The class of the scalar extension of a representation, restricted back to `k[G]`, is
`[K : k]` times the original class. -/
theorem scalarResK0_groupAlgebraBaseChangeK0_of (V : FDRep k G) :
    scalarResK0 K (groupAlgebraBaseChangeK0 K (fdRepK0RingEquiv k G (ExactK0.of V))) =
      Module.finrank k K • (fdRepK0RingEquiv k G (ExactK0.of V)) := by
  classical
  have : Module.Finite k[G] (Representation.asModule V.ρ) :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  set n := Module.finrank k K
  let b : Module.Basis (Fin n) k K := Module.finBasis k K
  rw [groupAlgebraBaseChangeK0_fdRepK0RingEquiv, baseChangeK0_of, fdRepK0RingEquiv_of,
    scalarResK0_of, fdRepK0RingEquiv_of]
  have hsum : (∑ _ : Fin n, (ExactK0.of (FGModuleCat.of k[G] (Representation.asModule V.ρ)) :
        ExactK0 (finiteModulesExactStructure k[G])))
      = n • ExactK0.of (FGModuleCat.of k[G] (Representation.asModule V.ρ)) := by simp
  rw [← hsum, ← ExactK0.of_biproduct]
  have h1 : ((RingHom.finiteModulesRestrictScalars
        (MonoidAlgebra.mapRingHom G (algebraMap k K))
        (moduleFinite_mapRingHom_monoidAlgebra K)).obj
      (FGModuleCat.of K[G] (Representation.asModule
        (FDRep.of (Representation.baseChange K V.ρ)).ρ))) ≅
      FGModuleCat.of k[G] (Fin n → Representation.asModule V.ρ) :=
    ObjectProperty.isoMk _
      (((RingHom.finiteModulesRestrictScalarsCompιIso
            (MonoidAlgebra.mapRingHom G (algebraMap k K))
            (moduleFinite_mapRingHom_monoidAlgebra K)).app
          (FGModuleCat.of K[G] (Representation.asModule
            (FDRep.of (Representation.baseChange K V.ρ)).ρ))) ≪≫
        LinearEquiv.toModuleIso
          (AddEquiv.toLinearEquiv
            (M := (ModuleCat.restrictScalars (MonoidAlgebra.mapRingHom G (algebraMap k K))).obj
              (ModuleCat.of K[G] (Representation.asModule
                (FDRep.of (Representation.baseChange K V.ρ)).ρ)))
            (M₂ := (Fin n → Representation.asModule V.ρ))
            (basisTensorPiEquiv (V := Representation.asModule V.ρ) K b).toAddEquiv
            (fun a x ↦ basisTensorPiEquiv_smul (V := Representation.asModule V.ρ) K b
              (V.ρ : Representation k G (Representation.asModule V.ρ)) (fun a w ↦ rfl) a x)))
  have h2 : FGModuleCat.of k[G] (Fin n → Representation.asModule V.ρ) ≅
      ⨁ fun _ : Fin n ↦ FGModuleCat.of k[G] (Representation.asModule V.ρ) :=
    ObjectProperty.isoMk _
      ((ModuleCat.biproductIsoPi (fun _ : Fin n ↦
          ModuleCat.of k[G] (Representation.asModule V.ρ))).symm ≪≫
        ((ModuleCat.isFG k[G]).ι.mapBiproduct
          (fun _ : Fin n ↦ FGModuleCat.of k[G] (Representation.asModule V.ρ))).symm)
  exact ExactK0.of_congr (h1 ≪≫ h2)

/-- **Restriction after extension of scalars on `G₀` is multiplication by the degree.** For a
finite monoid `G` and a finite field extension `K / k`, restricting scalars along
`k[G] →+* K[G]` after extending scalars from `k` to `K` is multiplication by
`Module.finrank k K` on `G₀(k[G])`. -/
theorem scalarResK0_comp_groupAlgebraBaseChangeK0 :
    (scalarResK0 K).comp (groupAlgebraBaseChangeK0 (k := k) K (G := G)).toAddMonoidHom =
      (Module.finrank k K) • (AddMonoidHom.id
        (ExactK0 (finiteModulesExactStructure k[G]))) := by
  apply (AddMonoidHom.cancel_right (f := (fdRepK0RingEquiv k G).toAddMonoidHom)
    (fdRepK0RingEquiv k G).surjective).mp
  apply ExactK0.hom_ext
  intro V
  simp only [AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_ofClass, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  -- The `ℕ`-action on additive homomorphisms is the pointwise one, so applying
  -- `Module.finrank k K • AddMonoidHom.id` is the scalar action on the value.
  have hsmul (y : ExactK0 (finiteModulesExactStructure k[G])) :
      ((Module.finrank k K • AddMonoidHom.id
        (ExactK0 (finiteModulesExactStructure k[G]))) : _ →+ _) y
        = Module.finrank k K • y := rfl
  rw [hsmul]
  exact scalarResK0_groupAlgebraBaseChangeK0_of K V

/-- **Restriction after extension of scalars on `G₀` is multiplication by the degree**:
pointwise form of `TauCeti.scalarResK0_comp_groupAlgebraBaseChangeK0`. -/
@[simp]
theorem scalarResK0_groupAlgebraBaseChangeK0
    (x : ExactK0 (finiteModulesExactStructure k[G])) :
    scalarResK0 K (groupAlgebraBaseChangeK0 K x) = Module.finrank k K • x := by
  have h := DFunLike.congr_fun (scalarResK0_comp_groupAlgebraBaseChangeK0 (k := k) K (G := G)) x
  simpa using h

end TauCeti
