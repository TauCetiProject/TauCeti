/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Commutator.Basic
public import TauCeti.GroupTheory.QuotientGroup.KerEquiv
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Algebra.Group.Subgroup.Restrict
import TauCeti.GroupTheory.Abelianization.Basic

/-!
# Descent of continuous group homomorphisms

A continuous group homomorphism descends through a quotient map precisely when its kernel contains
the kernel of the quotient homomorphism. The construction uses
`ContinuousMonoidHom.quotientLift` on the kernel quotient and Mathlib's
`QuotientGroup.quotientKerEquivOfSurjective` to identify that quotient with the target. The
quotient-map hypothesis ensures that the descended homomorphism is continuous.

If a homomorphism `φ` of topological groups induces the topology of its source, for instance if `φ`
is an embedding, it restricts to a quotient map from the preimage of a subgroup `U` contained in its
range onto `U`. Every continuous homomorphism from this preimage to a `T₀` monoid descends to `U`.

## Main results

* `ContinuousMonoidHom.liftOfIsQuotientMap` descends a continuous homomorphism through a quotient
  homomorphism.
* `ContinuousMonoidHom.homEquivOfIsQuotientMap` identifies continuous homomorphisms out of the
  quotient with continuous homomorphisms upstairs that kill the quotient kernel.
* `ContinuousMonoidHom.homEquivOfKerLeCommutator` identifies them with all continuous homomorphisms
  upstairs when the target is commutative and the quotient kernel lies in the commutator subgroup.
  `ContinuousMonoidHom.homMulEquivOfKerLeCommutator` is the multiplicative equivalence for a
  commutative topological monoid as target.
* `ContinuousMonoidHom.homMulEquivOfKerLeTopologicalClosureCommutator` is the multiplicative
  equivalence for a commutative `T1` topological monoid as target, when the quotient kernel lies in
  the closure of the commutator subgroup.
* `MonoidHom.topologicalClosure_commutator_le_ker_of_isClosed`: the closure of the commutator
  subgroup lies in the kernel of every homomorphism to a commutative monoid with closed kernel. For
  continuous homomorphisms to a commutative `T1` monoid this is
  `ContinuousMonoidHom.topologicalClosure_commutator_le_ker`.
* `ContinuousMonoidHom.subgroupComap_surjective_iff`: `φ` restricts to a surjection from the
  preimage of a subgroup `U` onto `U` exactly when its range contains `U`.
* `ContinuousMonoidHom.exists_eq_comp_subgroupComap`: continuous homomorphisms to a `T₀`
  monoid on the preimage of `U`, under a topology-inducing `φ` whose range contains `U`, descend
  to `U`.
-/

public section

open Topology

namespace ContinuousMonoidHom

variable {G Q H : Type*} [Group G] [Group Q] [Monoid H]
  [TopologicalSpace G] [TopologicalSpace Q] [TopologicalSpace H]

private noncomputable def liftMonoidHomOfIsQuotientMap (p : G →ₜ* Q) (hp : IsQuotientMap p)
    (f : G →ₜ* H) (hf : (p : G →* Q).ker ≤ (f : G →* H).ker) : Q →* H :=
  let e := QuotientGroup.quotientKerEquivOfSurjective (p : G →* Q) hp.surjective
  let lift := quotientLift f (p : G →* Q).ker hf
  lift.toMonoidHom.comp e.symm.toMonoidHom

private theorem liftMonoidHomOfIsQuotientMap_comp_apply (p : G →ₜ* Q) (hp : IsQuotientMap p)
    (f : G →ₜ* H) (hf : (p : G →* Q).ker ≤ (f : G →* H).ker) (x : G) :
    liftMonoidHomOfIsQuotientMap p hp f hf (p x) = f x := by
  have hx :
      (QuotientGroup.quotientKerEquivOfSurjective (p : G →* Q)
        hp.surjective).symm.toMonoidHom (p x) = (x : G ⧸ (p : G →* Q).ker) :=
    TauCeti.QuotientGroup.quotientKerEquivOfSurjective_symm_apply
      (p : G →* Q) hp.surjective x
  rw [liftMonoidHomOfIsQuotientMap, MonoidHom.comp_apply, hx]
  exact quotientLift_mk f (p : G →* Q).ker hf x

/-- Descend a continuous group homomorphism through a quotient homomorphism whose kernel it
kills. -/
noncomputable def liftOfIsQuotientMap (p : G →ₜ* Q) (hp : IsQuotientMap p)
    (f : G →ₜ* H) (hf : (p : G →* Q).ker ≤ (f : G →* H).ker) : Q →ₜ* H where
  toMonoidHom := liftMonoidHomOfIsQuotientMap p hp f hf
  continuous_toFun := hp.continuous_iff.mpr <| f.continuous.congr fun x ↦
    (liftMonoidHomOfIsQuotientMap_comp_apply p hp f hf x).symm

/-- The descended continuous homomorphism agrees with the original homomorphism on every
representative. -/
@[simp]
theorem liftOfIsQuotientMap_comp_apply (p : G →ₜ* Q) (hp : IsQuotientMap p)
    (f : G →ₜ* H) (hf : (p : G →* Q).ker ≤ (f : G →* H).ker) (x : G) :
    liftOfIsQuotientMap p hp f hf (p x) = f x := by
  exact liftMonoidHomOfIsQuotientMap_comp_apply p hp f hf x

/-- Composing the descended homomorphism with the quotient homomorphism recovers the original
homomorphism. -/
@[simp]
theorem liftOfIsQuotientMap_comp (p : G →ₜ* Q) (hp : IsQuotientMap p)
    (f : G →ₜ* H) (hf : (p : G →* Q).ker ≤ (f : G →* H).ker) :
    (liftOfIsQuotientMap p hp f hf).comp p = f := by
  ext x
  exact liftOfIsQuotientMap_comp_apply p hp f hf x

/-- A continuous homomorphism descended through a quotient homomorphism is uniquely determined by
its composition with that quotient homomorphism. -/
theorem liftOfIsQuotientMap_unique (p : G →ₜ* Q) (hp : IsQuotientMap p)
    (f : G →ₜ* H) (hf : (p : G →* Q).ker ≤ (f : G →* H).ker)
    (g : Q →ₜ* H) (hg : g.comp p = f) : g = liftOfIsQuotientMap p hp f hf := by
  ext y
  obtain ⟨x, rfl⟩ := hp.surjective y
  rw [liftOfIsQuotientMap_comp_apply]
  exact DFunLike.congr_fun hg x

/-- Precomposition with a quotient homomorphism identifies continuous homomorphisms on the
quotient with continuous homomorphisms whose kernels contain the quotient kernel. -/
noncomputable def homEquivOfIsQuotientMap (p : G →ₜ* Q) (hp : IsQuotientMap p) :
    (Q →ₜ* H) ≃ {f : G →ₜ* H // (p : G →* Q).ker ≤ (f : G →* H).ker} :=
  let forward : (Q →ₜ* H) →
      {f : G →ₜ* H // (p : G →* Q).ker ≤ (f : G →* H).ker} := fun f ↦
    ⟨f.comp p, by
      intro x hx
      rw [MonoidHom.mem_ker] at hx ⊢
      exact (congrArg f hx).trans (map_one f)⟩
  {
  toFun := forward
  invFun f := liftOfIsQuotientMap p hp f.val f.property
  left_inv f :=
    (liftOfIsQuotientMap_unique p hp (forward f).val (forward f).property f rfl).symm
  right_inv f := by
    apply Subtype.ext
    exact liftOfIsQuotientMap_comp p hp f.val f.property
  }

/-- Evaluation of the forward quotient-homomorphism equivalence. -/
@[simp]
theorem homEquivOfIsQuotientMap_apply_coe (p : G →ₜ* Q) (hp : IsQuotientMap p)
    (f : Q →ₜ* H) :
    ((homEquivOfIsQuotientMap p hp f :
      {g : G →ₜ* H // (p : G →* Q).ker ≤ (g : G →* H).ker}) : G →ₜ* H) =
      f.comp p := by
  rw [homEquivOfIsQuotientMap]
  rfl

/-- Evaluation of the inverse quotient-homomorphism equivalence. -/
@[simp]
theorem homEquivOfIsQuotientMap_symm_apply (p : G →ₜ* Q) (hp : IsQuotientMap p)
    (f : {g : G →ₜ* H // (p : G →* Q).ker ≤ (g : G →* H).ker}) :
    (homEquivOfIsQuotientMap p hp).symm f = liftOfIsQuotientMap p hp f.val f.property := by
  apply (homEquivOfIsQuotientMap p hp).injective
  rw [(homEquivOfIsQuotientMap p hp).apply_symm_apply]
  apply Subtype.ext
  rw [homEquivOfIsQuotientMap_apply_coe, liftOfIsQuotientMap_comp]

/-- A continuous homomorphism restricts to a surjection from the preimage of a subgroup `U` onto `U`
exactly when its range contains `U`. -/
theorem subgroupComap_surjective_iff {φ : G →ₜ* Q} {U : Subgroup Q} :
    Function.Surjective (φ.subgroupComap U) ↔ U ≤ (φ : G →* Q).range := by
  rw [← MonoidHom.subgroupComap_surjective_iff, ← coe_subgroupComap, MonoidHom.coe_ofClass]

/-- If `φ` induces the topology of its source and its range contains the subgroup `U`, every
continuous homomorphism from `φ⁻¹(U)` to a `T₀` monoid comes from one on `U`. -/
theorem exists_eq_comp_subgroupComap [T0Space H] {φ : G →ₜ* Q} (hφ : IsInducing φ) {U : Subgroup Q}
    (hU : U ≤ (φ : G →* Q).range) (f : U.comap (φ : G →* Q) →ₜ* H) :
    ∃ χ : U →ₜ* H, f = χ.comp (φ.subgroupComap U) := by
  have hval : IsInducing (Subtype.val : U.comap (φ : G →* Q) → G) := .subtypeVal
  have hind : IsInducing (φ.subgroupComap U) := IsInducing.subtypeVal.of_comp_iff.1 <| by
    simpa only [Function.comp_def, subgroupComap_apply_coe] using hφ.comp hval
  -- an element of the kernel is inseparable from `1`, and so is its image under `f`
  have hker : (φ.subgroupComap U : U.comap (φ : G →* Q) →* U).ker ≤ (f : _ →* H).ker := by
    intro x hx
    rw [MonoidHom.mem_ker, MonoidHom.coe_ofClass] at hx ⊢
    rw [← map_one f]
    exact ((hind.inseparable_iff.1 (by rw [hx, map_one])).map f.continuous_toFun).eq
  exact ⟨_, (liftOfIsQuotientMap_comp _ (hind.isQuotientMap_of_surjective
    (subgroupComap_surjective_iff.2 hU)) f hker).symm⟩

section Commutator

variable {M : Type*} [CommMonoid M]

/-- The closure of the commutator subgroup lies in the kernel of every homomorphism to a commutative
monoid whose kernel is closed. -/
theorem _root_.MonoidHom.topologicalClosure_commutator_le_ker_of_isClosed [IsTopologicalGroup G]
    (f : G →* M) (hf : IsClosed (f.ker : Set G)) : (commutator G).topologicalClosure ≤ f.ker :=
  Subgroup.topologicalClosure_minimal _ f.commutator_le_ker hf

variable [TopologicalSpace M]

/-- The closure of the commutator subgroup lies in the kernel of every continuous homomorphism to a
commutative `T1` monoid. -/
theorem topologicalClosure_commutator_le_ker [IsTopologicalGroup G] [T1Space M] (f : G →ₜ* M) :
    (commutator G).topologicalClosure ≤ (f : G →* M).ker :=
  (f : G →* M).topologicalClosure_commutator_le_ker_of_isClosed f.isClosed_ker

/-- Precomposition with a quotient homomorphism `p : G →ₜ* Q` whose kernel lies in the commutator
subgroup identifies continuous homomorphisms from `Q` and from `G` to a commutative monoid. -/
noncomputable def homEquivOfKerLeCommutator (p : G →ₜ* Q) (hp : IsQuotientMap p)
    (hker : (p : G →* Q).ker ≤ commutator G) : (Q →ₜ* M) ≃ (G →ₜ* M) :=
  (homEquivOfIsQuotientMap p hp).trans <| Equiv.subtypeUnivEquiv fun f ↦
    hker.trans (f : G →* M).commutator_le_ker

/-- The equivalence `homEquivOfKerLeCommutator p` is precomposition with `p`. -/
@[simp]
theorem homEquivOfKerLeCommutator_apply (p : G →ₜ* Q) (hp : IsQuotientMap p)
    (hker : (p : G →* Q).ker ≤ commutator G) (f : Q →ₜ* M) :
    homEquivOfKerLeCommutator p hp hker f = f.comp p := by
  simp [homEquivOfKerLeCommutator]

/-- The inverse of `homEquivOfKerLeCommutator p` sends `f` to the homomorphism with value `f x` at
`p x`. -/
@[simp]
theorem homEquivOfKerLeCommutator_symm_apply (p : G →ₜ* Q) (hp : IsQuotientMap p)
    (hker : (p : G →* Q).ker ≤ commutator G) (f : G →ₜ* M) (x : G) :
    (homEquivOfKerLeCommutator p hp hker).symm f (p x) = f x := by
  simp [homEquivOfKerLeCommutator]

variable [ContinuousMul M]

/-- Precomposition with a quotient homomorphism `p : G →ₜ* Q` whose kernel lies in the commutator
subgroup is a multiplicative equivalence between the continuous homomorphisms from `Q` and from `G`
to a commutative topological monoid. -/
noncomputable def homMulEquivOfKerLeCommutator (p : G →ₜ* Q) (hp : IsQuotientMap p)
    (hker : (p : G →* Q).ker ≤ commutator G) : (Q →ₜ* M) ≃* (G →ₜ* M) where
  __ := homEquivOfKerLeCommutator p hp hker
  map_mul' _ _ := ContinuousMonoidHom.ext fun _ ↦ by simp

/-- The isomorphism `homMulEquivOfKerLeCommutator p` is precomposition with `p`. -/
@[simp]
theorem homMulEquivOfKerLeCommutator_apply (p : G →ₜ* Q) (hp : IsQuotientMap p)
    (hker : (p : G →* Q).ker ≤ commutator G) (f : Q →ₜ* M) :
    homMulEquivOfKerLeCommutator p hp hker f = f.comp p :=
  homEquivOfKerLeCommutator_apply p hp hker f

/-- The inverse of `homMulEquivOfKerLeCommutator p` sends `f` to the homomorphism with value `f x`
at `p x`. -/
@[simp]
theorem homMulEquivOfKerLeCommutator_symm_apply (p : G →ₜ* Q) (hp : IsQuotientMap p)
    (hker : (p : G →* Q).ker ≤ commutator G) (f : G →ₜ* M) (x : G) :
    (homMulEquivOfKerLeCommutator p hp hker).symm f (p x) = f x :=
  homEquivOfKerLeCommutator_symm_apply p hp hker f x

/-- Precomposition with a quotient homomorphism `p : G →ₜ* Q` whose kernel lies in the closure of
the commutator subgroup is a multiplicative equivalence between the continuous homomorphisms from
`Q` and from `G` to a commutative `T1` topological monoid. -/
noncomputable def homMulEquivOfKerLeTopologicalClosureCommutator [IsTopologicalGroup G] [T1Space M]
    (p : G →ₜ* Q) (hp : IsQuotientMap p)
    (hker : (p : G →* Q).ker ≤ (commutator G).topologicalClosure) :
    (Q →ₜ* M) ≃* (G →ₜ* M) where
  __ := (homEquivOfIsQuotientMap p hp).trans <| Equiv.subtypeUnivEquiv fun f ↦
    hker.trans f.topologicalClosure_commutator_le_ker
  map_mul' _ _ := ContinuousMonoidHom.ext fun _ ↦ by simp

/-- The isomorphism `homMulEquivOfKerLeTopologicalClosureCommutator p` is precomposition with
`p`. -/
@[simp]
theorem homMulEquivOfKerLeTopologicalClosureCommutator_apply [IsTopologicalGroup G] [T1Space M]
    (p : G →ₜ* Q) (hp : IsQuotientMap p)
    (hker : (p : G →* Q).ker ≤ (commutator G).topologicalClosure) (f : Q →ₜ* M) :
    homMulEquivOfKerLeTopologicalClosureCommutator p hp hker f = f.comp p := by
  simp [homMulEquivOfKerLeTopologicalClosureCommutator]

/-- The inverse of `homMulEquivOfKerLeTopologicalClosureCommutator p` sends `f` to the homomorphism
with value `f x` at `p x`. -/
@[simp]
theorem homMulEquivOfKerLeTopologicalClosureCommutator_symm_apply [IsTopologicalGroup G] [T1Space M]
    (p : G →ₜ* Q) (hp : IsQuotientMap p)
    (hker : (p : G →* Q).ker ≤ (commutator G).topologicalClosure) (f : G →ₜ* M) (x : G) :
    (homMulEquivOfKerLeTopologicalClosureCommutator p hp hker).symm f (p x) = f x := by
  simp [homMulEquivOfKerLeTopologicalClosureCommutator]

end Commutator

end ContinuousMonoidHom
