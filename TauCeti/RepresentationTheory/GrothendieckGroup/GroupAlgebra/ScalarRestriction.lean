/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.BaseChange
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.RestrictScalars
public import TauCeti.Algebra.MonoidAlgebra.Finite

/-!
# Restriction of scalars on `G₀` along a field extension

Let `K / k` be a finite field extension and `G` a finite monoid. Extension of scalars
(`TauCeti.groupAlgebraBaseChangeK0`) is a ring homomorphism `G₀(k[G]) → G₀(K[G])`, and
restriction of scalars along the coefficient-extension map `k[G] →+* K[G]` is an additive map
`G₀(K[G]) →+ G₀(k[G])` (`TauCeti.groupAlgebraRestrictScalarsK0`). The composite is
multiplication by the degree `[K : k]`: as a `k[G]`-module, `K ⊗[k] V` is a direct sum of
`[K : k]` copies of `V`, one for each element of a `k`-basis of `K`, with `G` acting through
`V` on every summand.

## Main results

* `TauCeti.groupAlgebraRestrictScalarsK0`: restriction of scalars on `G₀` along a field
  extension.
* `TauCeti.groupAlgebraRestrictScalarsK0_groupAlgebraBaseChangeK0`: restriction of scalars
  after extension of scalars is multiplication by `Module.finrank k K` on `G₀(k[G])`.
-/

public section

open CategoryTheory
open scoped MonoidAlgebra TensorProduct

namespace TauCeti

universe u

variable {k : Type u} (K : Type u) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K]
variable {G : Type u} [Monoid G] [Finite G]

omit [Finite G] in
/-- The coefficient-extension map `k[G] →+* K[G]` makes `K[G]` a finitely generated
`k[G]`-module, the finiteness input for restriction of scalars on `G₀`. -/
private theorem moduleFinite_mapRingHom_groupAlgebra :
    letI := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
    Module.Finite k[G] K[G] :=
  MonoidAlgebra.moduleFinite_mapRingHom_monoidAlgebra (algebraMap k K)
    (RingHom.finite_algebraMap.mpr inferInstance)

/-- **Restriction of scalars on `G₀` along a field extension.** Restricting scalars along the
coefficient-extension map `k[G] →+* K[G]` sends a finitely generated `K[G]`-module to the same
module viewed over `k[G]`, and so induces `G₀(K[G]) →+ G₀(k[G])`. -/
noncomputable def groupAlgebraRestrictScalarsK0 :
    ExactK0 (finiteModulesExactStructure K[G]) →+
      ExactK0 (finiteModulesExactStructure k[G]) :=
  (MonoidAlgebra.mapRingHom G (algebraMap k K)).finiteModulesK0Restrict
    (moduleFinite_mapRingHom_groupAlgebra (K := K) :
      letI := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
      Module.Finite k[G] K[G])

/-- Restriction of scalars sends the class of a module to the class of its restriction of
scalars along the coefficient-extension map. -/
@[simp]
theorem groupAlgebraRestrictScalarsK0_of (M : FGModuleCat.{u} K[G]) :
    groupAlgebraRestrictScalarsK0 K (ExactK0.of M) =
      ExactK0.of (((MonoidAlgebra.mapRingHom G (algebraMap k K)).finiteModulesRestrictScalars
        (MonoidAlgebra.moduleFinite_mapRingHom_monoidAlgebra (algebraMap k K)
          (RingHom.finite_algebraMap.mpr inferInstance) :
      letI := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
      Module.Finite k[G] K[G])).obj M) :=
  RingHom.finiteModulesK0Restrict_of _ _ _

section Equiv

variable {ι : Type*} [DecidableEq ι] {V : Type u} [AddCommGroup V] [Module k V]

variable [Module k[G] V]

omit [FiniteDimensional k K] [Finite G] in
/-- The basis isomorphism `K ⊗[k] V ≃ₗ[k] (ι →₀ V)` attached to a basis of `K` over `k` —
Mathlib's `TensorProduct.equivFinsuppOfBasisLeft` — intertwines the two group-algebra
actions: the action of `k[G]` on `K ⊗[k] V` through the scalar extension of a
representation, and the pointwise action on `ι →₀ V`. This is an implementation lemma for
the class computation below; its only use is in this file. -/
private theorem equivFinsuppOfBasisLeft_asAlgebraHom_baseChange_mapRingHom
    (b : Module.Basis ι k K) (ρ : Representation k G V)
    (hact : ∀ (a : k[G]) (w : V), a • w = ρ.asAlgebraHom a w)
    (a : k[G]) (x : K ⊗[k] V) :
    (TensorProduct.equivFinsuppOfBasisLeft b)
      ((Representation.baseChange K ρ).asAlgebraHom
        (MonoidAlgebra.mapRingHom G (algebraMap k K) a) x) =
      a • ((TensorProduct.equivFinsuppOfBasisLeft b) x) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a₁ a₂ h₁ h₂ =>
    rw [map_add (MonoidAlgebra.mapRingHom G (algebraMap k K)) a₁ a₂,
      map_add (Representation.baseChange K ρ).asAlgebraHom _ _,
      LinearMap.add_apply,
      map_add (TensorProduct.equivFinsuppOfBasisLeft b) _ _, h₁, h₂, add_smul]
  | single g r =>
    induction x using TensorProduct.inductionOn with
    | tmul t v =>
      have hbc : (Representation.baseChange K ρ).asAlgebraHom
            (MonoidAlgebra.single g (algebraMap k K r)) (t ⊗ₜ[k] v)
          = r • (t ⊗ₜ[k] (ρ g v)) := by
        rw [Representation.asAlgebraHom_single]
        simp [Representation.baseChange_apply]
      have hpi : ∀ i, (MonoidAlgebra.single g r) • (b.repr t i • v)
          = r • (b.repr t i • (ρ g v)) := by
        intro i
        rw [hact, Representation.asAlgebraHom_single, LinearMap.smul_apply]
        congr 1
        exact map_smul _ _ _
      rw [MonoidAlgebra.mapRingHom_single, hbc, map_smul]
      ext i
      simp only [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
        Finsupp.smul_apply]
      rw [hpi i]
    | add x y hx hy =>
      rw [map_add, map_add, hx, hy,
        map_add (TensorProduct.equivFinsuppOfBasisLeft b) x y, ← smul_add]

end Equiv

omit [FiniteDimensional k K] [Finite G] in
/-- The composite basis isomorphism `K ⊗[k] V ≃ₗ[k] (Fin n → V)` — Mathlib's
`TensorProduct.equivFinsuppOfBasisLeft` followed by `Finsupp.linearEquivFunOnFinite` —
intertwines the scalar-extension action with the diagonal action, for a
finite-dimensional representation `V`. This packages
`equivFinsuppOfBasisLeft_asAlgebraHom_baseChange_mapRingHom` for the single use in
the class computation below. -/
private theorem equivFinsuppOfBasisLeft_comp_linearEquivFunOnFinite_smul_fdRep
    {n : ℕ} (b : Module.Basis (Fin n) k K) (V : FDRep k G) (a : k[G])
    (x : K ⊗[k] Representation.asModule V.ρ) :
    (TensorProduct.equivFinsuppOfBasisLeft b ≪≫ₗ
      Finsupp.linearEquivFunOnFinite k (Representation.asModule V.ρ) (Fin n))
      ((Representation.baseChange K
        (V.ρ : Representation k G (Representation.asModule V.ρ))).asAlgebraHom
        (MonoidAlgebra.mapRingHom G (algebraMap k K) a) x) =
      a • ((TensorProduct.equivFinsuppOfBasisLeft b ≪≫ₗ
        Finsupp.linearEquivFunOnFinite k (Representation.asModule V.ρ) (Fin n)) x) := by
  have h := equivFinsuppOfBasisLeft_asAlgebraHom_baseChange_mapRingHom
      (V := Representation.asModule V.ρ) K b
      (V.ρ : Representation k G (Representation.asModule V.ρ)) (fun a w ↦ rfl) a x
  have h2 := congrArg
    (⇑(Finsupp.linearEquivFunOnFinite k (Representation.asModule V.ρ) (Fin n))) h
  refine (LinearEquiv.trans_apply _).trans (h2.trans ?_)
  rw [LinearEquiv.trans_apply]
  funext i
  rfl

/-- The class of the scalar extension of a representation, restricted back to `k[G]`, is
`[K : k]` times the original class. -/
private theorem groupAlgebraRestrictScalarsK0_groupAlgebraBaseChangeK0_fdRepK0RingEquiv_of
    (V : FDRep k G) :
    groupAlgebraRestrictScalarsK0 K (groupAlgebraBaseChangeK0 K
      (fdRepK0RingEquiv k G (ExactK0.of V))) =
      Module.finrank k K • (fdRepK0RingEquiv k G (ExactK0.of V)) := by
  classical
  have : Module.Finite k[G] (Representation.asModule V.ρ) :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  set n := Module.finrank k K
  let b : Module.Basis (Fin n) k K := Module.finBasis k K
  rw [groupAlgebraBaseChangeK0_fdRepK0RingEquiv, baseChangeK0_of, fdRepK0RingEquiv_of,
    groupAlgebraRestrictScalarsK0_of, fdRepK0RingEquiv_of]
  have hsum : (∑ _ : Fin n, (ExactK0.of (FGModuleCat.of k[G] (Representation.asModule V.ρ)) :
        ExactK0 (finiteModulesExactStructure k[G])))
      = n • ExactK0.of (FGModuleCat.of k[G] (Representation.asModule V.ρ)) := by simp
  rw [← hsum, ← ExactK0.of_biproduct]
  -- The `k[G]`-action on `Representation.asModule V.ρ` is definitionally
  -- `V.ρ.asAlgebraHom`, so the compatibility hypothesis `hact` of the intertwining lemma
  -- holds by `rfl` at its single use below.
  have h1 : ((RingHom.finiteModulesRestrictScalars
        (MonoidAlgebra.mapRingHom G (algebraMap k K))
        (moduleFinite_mapRingHom_groupAlgebra (K := K) :
      letI := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
      Module.Finite k[G] K[G])).obj
      (FGModuleCat.of K[G] (Representation.asModule
        (FDRep.of (Representation.baseChange K V.ρ)).ρ))) ≅
      FGModuleCat.of k[G] (Fin n → Representation.asModule V.ρ) :=
    ObjectProperty.isoMk _
      (((RingHom.finiteModulesRestrictScalarsCompιIso
            (MonoidAlgebra.mapRingHom G (algebraMap k K))
            (moduleFinite_mapRingHom_groupAlgebra (K := K) :
      letI := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
      Module.Finite k[G] K[G])).app
          (FGModuleCat.of K[G] (Representation.asModule
            (FDRep.of (Representation.baseChange K V.ρ)).ρ))) ≪≫
        (MonoidAlgebra.mapRingHom G (algebraMap k K)).restrictScalarsIsoOfAddEquiv
          ((TensorProduct.equivFinsuppOfBasisLeft b ≪≫ₗ
            Finsupp.linearEquivFunOnFinite k (Representation.asModule V.ρ) (Fin n))).toAddEquiv
          (fun a x ↦ equivFinsuppOfBasisLeft_comp_linearEquivFunOnFinite_smul_fdRep K b V a x))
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
theorem groupAlgebraRestrictScalarsK0_comp_groupAlgebraBaseChangeK0 :
    (groupAlgebraRestrictScalarsK0 K).comp
        (groupAlgebraBaseChangeK0 (k := k) K (G := G)).toAddMonoidHom =
      (Module.finrank k K) • (AddMonoidHom.id
        (ExactK0 (finiteModulesExactStructure k[G]))) := by
  apply (AddMonoidHom.cancel_right (f := (fdRepK0RingEquiv k G).toAddMonoidHom)
    (fdRepK0RingEquiv k G).surjective).mp
  apply ExactK0.hom_ext
  intro V
  -- The `ℕ`-action on additive homomorphisms is the pointwise one
  -- (`AddMonoidHom.nsmul_apply`), so `Module.finrank k K • AddMonoidHom.id` applied to a
  -- class is the scalar action on the value.
  simp only [AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_ofClass, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    AddMonoidHom.nsmul_apply, AddMonoidHom.id_apply]
  exact groupAlgebraRestrictScalarsK0_groupAlgebraBaseChangeK0_fdRepK0RingEquiv_of K V

/-- **Restriction after extension of scalars on `G₀` is multiplication by the degree**:
pointwise form of `TauCeti.groupAlgebraRestrictScalarsK0_comp_groupAlgebraBaseChangeK0`. -/
@[simp]
theorem groupAlgebraRestrictScalarsK0_groupAlgebraBaseChangeK0
    (x : ExactK0 (finiteModulesExactStructure k[G])) :
    groupAlgebraRestrictScalarsK0 K (groupAlgebraBaseChangeK0 K x) =
      Module.finrank k K • x := by
  have h := DFunLike.congr_fun
    (groupAlgebraRestrictScalarsK0_comp_groupAlgebraBaseChangeK0 (k := k) K (G := G)) x
  simpa using h

end TauCeti
