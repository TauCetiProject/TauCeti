/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Principal.Extension
public import TauCeti.Topology.FiberBundle.Principal.Prod
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Inverse and tensor product of principal bundles with commutative structure group

For a commutative topological group `G`, inversion `g ↦ g⁻¹` and multiplication
`(g, h) ↦ g h` are continuous homomorphisms (Mathlib's `ContinuousMonoidHom.inv` and
`ContinuousMonoidHom.mul`). Extending structure group along them
(`TauCeti.PrincipalBundle.Extend`) gives

* the **inverse** `P⁻¹ = P ×_{g ↦ g⁻¹} G` of a principal `G`-bundle `P`
  (`TauCeti.PrincipalBundle.Inverse`);
* the **tensor product** `P ⊗ Q = (P ×_B Q) ×_{(g, h) ↦ g h} G` of two principal `G`-bundles
  (`TauCeti.PrincipalBundle.Tensor`), the extension of their fibre product
  (`TauCeti.PrincipalBundle.FiberProd`).

For `G = U(1)` these are the inverse and the tensor product of the associated complex lines. Both
are abbreviations, so the `Extend` API (`Extend.inl`, `Extend.mk`, `Extend.smul_inl`, the
principal bundle instance) applies to them directly. The point `[(p, q), 1]` of `P ⊗ Q` given by
`p` and `q` is `TauCeti.PrincipalBundle.Tensor.mk`, with `[(p • g, q • h), 1] = [(p, q), 1] • (g h)`
(`TauCeti.PrincipalBundle.Tensor.mk_smul`).

## Main definitions

* `TauCeti.PrincipalBundle.Inverse`: the inverse of a principal `G`-bundle.
* `TauCeti.PrincipalBundle.Tensor`: the tensor product of two principal `G`-bundles.
* `TauCeti.PrincipalBundle.Tensor.mk`: the point `[(p, q), 1]` of `P ⊗ Q`.
* `TauCeti.PrincipalBundle.Extend.mulPrincipalEquivTensor`: for continuous homomorphisms
  `χ, ψ : G' → G` from a topological group `G'` and a principal `G'`-bundle `P`, the equivalence
  `P ×_{χ ψ} G ≃ (P ×_χ G) ⊗ (P ×_ψ G)`.

## Main results

* `TauCeti.PrincipalBundle.Tensor.mk_smul`: `[(p • g, q • h), 1] = [(p, q), 1] • (g h)`.
* `Continuous.totalSpaceMk_tensorMk`: `Tensor.mk` is continuous on total spaces.
* `TauCeti.PrincipalBundle.Inverse.baseSet_trivializationAt`,
  `TauCeti.PrincipalBundle.Tensor.baseSet_trivializationAt`: the base sets of the preferred
  trivializations of `P⁻¹` and `P ⊗ Q`.
* `TauCeti.PrincipalBundle.Extend.mulPrincipalEquivTensor_toEquiv_inl`: the equivalence
  `P ×_{χ ψ} G ≃ (P ×_χ G) ⊗ (P ×_ψ G)` sends `[p, 1]` to `[p, 1] ⊗ [p, 1]`.

## References

* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 6, §§2–3.
-/

public section

open Bundle MulOpposite

namespace TauCeti.PrincipalBundle

variable {B : Type*} [TopologicalSpace B] (G : Type*) [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G]

/-- The **inverse** `P⁻¹ = P ×_{g ↦ g⁻¹} G` of a principal `G`-bundle `P` for a commutative
topological group `G`: the extension of `P` along inversion. A point `p` of `P` gives the point
`[p, 1]` (`TauCeti.PrincipalBundle.Extend.inl`), and `[p • g, 1] = [p, 1] • g⁻¹`
(`TauCeti.PrincipalBundle.Extend.inl_smul`). -/
abbrev Inverse (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] : B → Type _ :=
  Extend P (ContinuousMonoidHom.inv G : G →* G) (map_continuous (ContinuousMonoidHom.inv G))

/-- The **tensor product** `P ⊗ Q = (P ×_B Q) ×_{(g, h) ↦ g h} G` of two principal `G`-bundles
`P` and `Q` for a commutative topological group `G`: the extension of the fibre product
`TauCeti.PrincipalBundle.FiberProd P Q` along multiplication `G × G → G`. A pair `(p, q)` gives
the point `[(p, q), 1]`, and `[(p • g, q • h), 1] = [(p, q), 1] • (g h)`
(`TauCeti.PrincipalBundle.Extend.inl_smul`). -/
abbrev Tensor (P Q : B → Type*) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
    [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)] [FiberBundle G Q]
    [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q] : B → Type _ :=
  Extend (FiberProd P Q) (ContinuousMonoidHom.mul G : G × G →* G)
    (map_continuous (ContinuousMonoidHom.mul G))

section TensorMk

variable {P Q : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)] [FiberBundle G Q]
  [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]

/-- The base set of the preferred trivialization of `P⁻¹` at `b` is that of `P`. Not `@[simp]`:
`TauCeti.PrincipalBundle.Extend.baseSet_trivializationAt` already rewrites the left side. -/
theorem Inverse.baseSet_trivializationAt (b : B) :
    (trivializationAt G (Inverse G P) b).baseSet = (trivializationAt G P b).baseSet :=
  Extend.baseSet_trivializationAt _ _ b

/-- The base set of the preferred trivialization of `P ⊗ Q` at `b` is the intersection of the
base sets of the preferred trivializations of `P` and `Q` at `b`. Not `@[simp]`: `simp` proves it
by `TauCeti.PrincipalBundle.Extend.baseSet_trivializationAt` and
`TauCeti.PrincipalBundle.FiberProd.baseSet_trivializationAt`. -/
theorem Tensor.baseSet_trivializationAt (b : B) :
    (trivializationAt G (Tensor G P Q) b).baseSet =
      (trivializationAt G P b).baseSet ∩ (trivializationAt G Q b).baseSet :=
  Extend.baseSet_trivializationAt _ _ b

/-- The point `[(p, q), 1]` of the tensor product `P ⊗ Q` given by points `p` of `P` and `q` of `Q`
over the same base point: the image of `(p, q)` under `TauCeti.PrincipalBundle.Extend.inl`. -/
noncomputable def Tensor.mk {b : B} (p : P b) (q : Q b) : Tensor G P Q b :=
  Extend.inl (ContinuousMonoidHom.mul G : G × G →* G) (map_continuous (ContinuousMonoidHom.mul G))
    (FiberProd.mk p q)

/-- Unfolding `Tensor.mk G p q` as the class `[(p, q), 1]`. -/
theorem Tensor.mk_def {b : B} (p : P b) (q : Q b) :
    Tensor.mk G p q = Extend.inl (ContinuousMonoidHom.mul G : G × G →* G)
      (map_continuous (ContinuousMonoidHom.mul G)) (FiberProd.mk p q) :=
  (rfl)

/-- `[(p • g, q • h), 1] = [(p, q), 1] • (g h)` in the tensor product. -/
@[simp]
theorem Tensor.mk_smul {b : B} (p : P b) (q : Q b) (g h : G) :
    Tensor.mk G (op g • p) (op h • q) = op (g * h) • Tensor.mk G p q := by
  rw [Tensor.mk_def, Tensor.mk_def, ← FiberProd.op_smul_mk, Extend.inl_smul, MonoidHom.coe_ofClass,
    ContinuousMonoidHom.mul_toFun]

variable {G} in
/-- A pair of continuous families of points of `P` and `Q` over the same varying base point gives
a continuous family `Tensor.mk` of points of `P ⊗ Q`. -/
theorem _root_.Continuous.totalSpaceMk_tensorMk {Z : Type*} [TopologicalSpace Z] {f : Z → B}
    {p : ∀ z, P (f z)} {q : ∀ z, Q (f z)} (hp : Continuous fun z ↦ TotalSpace.mk' G (f z) (p z))
    (hq : Continuous fun z ↦ TotalSpace.mk' G (f z) (q z)) :
    Continuous fun z ↦ TotalSpace.mk' G (E := Tensor G P Q) (f z) (Tensor.mk G (p z) (q z)) :=
  (Extend.continuous_inl (FiberProd P Q) (ContinuousMonoidHom.mul G : G × G →* G)
    (map_continuous (ContinuousMonoidHom.mul G))).comp (hp.totalSpaceMk_fiberProdMk hq)

end TensorMk

section MulEquivTensor

variable {G} {G' : Type*} [Group G'] [TopologicalSpace G'] (P : B → Type*)
  [TopologicalSpace (TotalSpace G' P)] [∀ b, TopologicalSpace (P b)] [FiberBundle G' P]
  [∀ b, MulAction G'ᵐᵒᵖ (P b)] [PrincipalBundle G' P] (χ ψ : G' →ₜ* G)

/-- **Extension along a product of homomorphisms is the tensor product of the extensions**: for
continuous homomorphisms `χ, ψ : G' → G` into a commutative topological group, the map
`p ↦ [p, 1] ⊗ [p, 1]` is `χ ψ`-equivariant from `P` to `(P ×_χ G) ⊗ (P ×_ψ G)`, so it induces an
equivalence of principal `G`-bundles `P ×_{χ ψ} G ≃ (P ×_χ G) ⊗ (P ×_ψ G)`,
`[p, g] ↦ ([p, 1] ⊗ [p, 1]) • g`. For `G = U(1)` and characters `χ`, `ψ`, it says that the line of
the product character is the tensor product of the lines of `χ` and `ψ`. -/
noncomputable def Extend.mulPrincipalEquivTensor :
    Equiv G (Extend P ((χ * ψ : G' →ₜ* G) : G' →* G) (map_continuous (χ * ψ)))
      (Tensor G (Extend P (χ : G' →* G) (map_continuous χ))
        (Extend P (ψ : G' →* G) (map_continuous ψ))) :=
  Extend.principalEquivOfEquivariant (P := P) ((χ * ψ : G' →ₜ* G) : G' →* G)
    (map_continuous (χ * ψ))
    (fun _ p ↦ Tensor.mk G (Extend.inl (χ : G' →* G) (map_continuous χ) p)
      (Extend.inl (ψ : G' →* G) (map_continuous ψ) p))
    (fun _ p g ↦ by
      rw [Extend.inl_smul, Extend.inl_smul, Tensor.mk_smul]
      simp only [MonoidHom.coe_ofClass, mul_apply])
    ((Extend.continuous_inl P _ _).totalSpaceMk_tensorMk (Extend.continuous_inl P _ _))

/-- The equivalence `P ×_{χ ψ} G ≃ (P ×_χ G) ⊗ (P ×_ψ G)` sends `[p, 1]` to `[p, 1] ⊗ [p, 1]`. -/
@[simp]
theorem Extend.mulPrincipalEquivTensor_toEquiv_inl {b : B} (p : P b) :
    (Extend.mulPrincipalEquivTensor P χ ψ).toEquiv b
        (Extend.inl ((χ * ψ : G' →ₜ* G) : G' →* G) (map_continuous (χ * ψ)) p) =
      Tensor.mk G (Extend.inl (χ : G' →* G) (map_continuous χ) p)
        (Extend.inl (ψ : G' →* G) (map_continuous ψ) p) := by
  rw [Extend.mulPrincipalEquivTensor, Extend.principalEquivOfEquivariant_toEquiv,
    Extend.equivOfEquivariant_inl]

end MulEquivTensor

end TauCeti.PrincipalBundle
