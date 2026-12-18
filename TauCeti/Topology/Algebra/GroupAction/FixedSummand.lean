/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.MulAction

/-!
# Splitting a summand of fixed vectors off an orbit space

Let a group `K` act on a finite-dimensional vector space `V` over a complete nontrivially normed
field by additive homeomorphisms, and let `V = A ⊕ W` be a direct sum decomposition in which every
vector of `A` is fixed by `K`. Let `S ⊆ V` be a `K`-invariant set which is invariant under the
translations by `A`, that is `a + v ∈ S` for `a ∈ A` and `v ∈ S`, and let `T = S ∩ W`, which we
assume `K`-invariant as well. Every point of `S` is `a + w` for unique `a ∈ A` and `w ∈ T`, and
`k • (a + w) = a + k • w`. So the orbit space of `S` is the product of `A` and the orbit space of
`T`:

`S / K ≃ₜ A × T / K`,  `[a + w] ↦ (a, [w])`

(`TauCeti.MulAction.orbitRelQuotientHomeomorphProdOfIsCompl`). No compactness of `K`, freeness, or
separation of the orbit spaces is needed: the inverse is continuous because the product of the
identity of `A` and the open orbit projection of `T` is a quotient map. Translating by a fixed
vector also leaves stabilizers unchanged (`MulAction.stabilizer_add_eq_right_of_mem_fixedPoints`),
so the homeomorphism preserves orbit types: the stabilizer of `a + w` is that of `w`.

The main example is the local model of singular symplectic reduction: a compact group `K` acting
linearly on a symplectic vector space `V` with quadratic moment map `μ`, the fixed vectors
`A = V^K`, their symplectic complement `W`, and the zero level `S = μ⁻¹(0)`, which is invariant
under translation by fixed vectors. This is how the reduced space `μ⁻¹(0) / K` splits as `V^K`
times the reduced space of the representation on `W`, in
`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Splitting`.

## Main definitions

* `TauCeti.MulAction.orbitRelQuotientHomeomorphProdOfIsCompl`: the homeomorphism
  `S / K ≃ₜ A × T / K`.

## Main results

* `TauCeti.MulAction.orbitRelQuotientHomeomorphProdOfIsCompl_symm_mk`,
  `TauCeti.MulAction.orbitRelQuotientHomeomorphProdOfIsCompl_mk_add`: the homeomorphism and its
  inverse on orbits, `[a + w] ↔ (a, [w])`.

## References

* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J.
  Math. 181 (1997), 201–229, Theorem 15 and the proof of Corollary 14 (the reduced space of the
  symplectic slice is the product of the fixed vectors and the reduced space of their symplectic
  complement).
-/

public section

noncomputable section

open Submodule

namespace TauCeti

namespace MulAction

open _root_.MulAction

variable {K V : Type*} [AddCommGroup V] [Group K] [DistribMulAction K V] {S T : SubMulAction K V}

/-! ### The decomposition of the points of `S` -/

section Decomposition

variable {𝕜 : Type*} [Ring 𝕜] [Module 𝕜 V] {A W : Submodule 𝕜 V} (hAW : IsCompl A W)
include hAW

/-- The components of `a + w` are `a` and `w`. -/
private theorem projection_add_left {a w : V} (ha : a ∈ A) (hw : w ∈ W) :
    A.projection W hAW (a + w) = a := by
  rw [map_add, projection_apply_of_mem_left hAW ha, (projection_apply_eq_zero_iff hAW).2 hw,
    add_zero]

private theorem projection_add_right {a w : V} (ha : a ∈ A) (hw : w ∈ W) :
    W.projection A hAW.symm (a + w) = w := by
  rw [map_add, (projection_apply_eq_zero_iff hAW.symm).2 ha,
    projection_apply_of_mem_left hAW.symm hw, zero_add]

variable (hS : ∀ a ∈ A, ∀ v ∈ S, a + v ∈ S) (hT : ∀ v, v ∈ T ↔ v ∈ S ∧ v ∈ W)
include hS hT

/-- The `W`-component of a point of `S` lies in `T`. -/
private theorem projection_mem_of_mem {v : V} (hv : v ∈ S) : W.projection A hAW.symm v ∈ T := by
  refine (hT _).2 ⟨?_, projection_apply_mem hAW.symm v⟩
  rw [eq_neg_add_iff_add_eq.2 (projection_add_projection_eq_self hAW v)]
  exact hS _ (A.neg_mem (projection_apply_mem hAW v)) v hv

omit hAW in
/-- A point of `A` plus a point of `T` lies in `S`. -/
private theorem add_mem_of_mem_of_mem {a w : V} (ha : a ∈ A) (hw : w ∈ T) : a + w ∈ S :=
  hS a ha w ((hT w).1 hw).1

variable (hA : (A : Set V) ⊆ fixedPoints K V)
include hA

/-- The group acts on a point `a + w` of `S` through its `W`-component: `k • (a + w) = a + k • w`,
and `k • w` lies in `W`. -/
private theorem projection_smul {v : V} (hv : v ∈ S) (k : K) :
    A.projection W hAW (k • v) = A.projection W hAW v ∧
      W.projection A hAW.symm (k • v) = k • W.projection A hAW.symm v := by
  have hw := ((hT _).1 (T.smul_mem k (projection_mem_of_mem hAW hS hT hv))).2
  have hkv : k • v = A.projection W hAW v + k • W.projection A hAW.symm v := by
    conv_lhs => rw [← projection_add_projection_eq_self hAW v]
    rw [smul_add, mem_fixedPoints.1 (hA (projection_apply_mem hAW v)) k]
  rw [hkv]
  exact ⟨projection_add_left hAW (projection_apply_mem hAW v) hw,
    projection_add_right hAW (projection_apply_mem hAW v) hw⟩

end Decomposition

/-! ### The orbit space -/

section Homeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Module 𝕜 V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] [T2Space V]
  [FiniteDimensional 𝕜 V] [ContinuousConstSMul K V] {A W : Submodule 𝕜 V}
  (hAW : IsCompl A W) (hA : (A : Set V) ⊆ fixedPoints K V)
  (hS : ∀ a ∈ A, ∀ v ∈ S, a + v ∈ S) (hT : ∀ v, v ∈ T ↔ v ∈ S ∧ v ∈ W)
include hAW hA hS hT

/-- **Splitting the fixed summand off an orbit space.** Let `V = A ⊕ W` with `A` fixed by `K`, let
`S ⊆ V` be invariant under `K` and under translation by `A`, and let `T = S ∩ W` be `K`-invariant.
Then the orbit space of `S` is homeomorphic to `A` times the orbit space of `T`, by
`[a + w] ↦ (a, [w])` (`TauCeti.MulAction.orbitRelQuotientHomeomorphProdOfIsCompl_mk_add`). -/
def orbitRelQuotientHomeomorphProdOfIsCompl :
    orbitRel.Quotient K S ≃ₜ A × orbitRel.Quotient K T where
  toFun := Quotient.lift (fun v : S ↦ (A.projectionOnto W hAW v,
      (Quotient.mk _ ⟨_, projection_mem_of_mem hAW hS hT v.property⟩ : orbitRel.Quotient K T)))
    fun _ v ⟨k, hk⟩ ↦ by
      subst hk
      obtain ⟨h₁, h₂⟩ := projection_smul hAW hS hT hA v.property k
      refine Prod.ext (Subtype.ext ?_) (Quotient.sound ⟨k, Subtype.ext ?_⟩)
      · simpa using h₁
      · exact h₂.symm
  invFun p := Quotient.lift (s := orbitRel K T) (fun w : T ↦
      (Quotient.mk _ ⟨_, add_mem_of_mem_of_mem hS hT p.1.property w.property⟩ :
        orbitRel.Quotient K S))
    (fun _ w h ↦ by
      obtain ⟨k, rfl⟩ := h
      refine Quotient.sound ⟨k, Subtype.ext ?_⟩
      simp [smul_add, mem_fixedPoints.1 (hA p.1.property) k]) p.2
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h v => exact congrArg (Quotient.mk _) (Subtype.ext (projection_add_projection_eq_self hAW v))
  right_inv := by
    rintro ⟨a, q⟩
    induction q using Quotient.inductionOn with
    | h w =>
      have hw := ((hT w).1 w.property).2
      exact Prod.ext (Subtype.ext (projection_add_left hAW a.property hw))
        (congrArg (Quotient.mk _) (Subtype.ext (projection_add_right hAW a.property hw)))
  continuous_toFun := by
    refine continuous_quot_lift _ (Continuous.prodMk ?_ (continuous_quot_mk.comp ?_))
    · exact (LinearMap.continuous_of_finiteDimensional _).comp continuous_subtypeVal
    · exact ((LinearMap.continuous_of_finiteDimensional _).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := by
    rw [(IsOpenQuotientMap.id.prodMap
      (_root_.MulAction.isOpenQuotientMap_quotientMk (Γ := K)
        (T := T))).isQuotientMap.continuous_iff]
    exact continuous_quot_mk.comp (((continuous_subtypeVal.comp continuous_fst).add
      (continuous_subtypeVal.comp continuous_snd)).subtype_mk _)

/-- The inverse homeomorphism sends `(a, [w])` to `[a + w]`. -/
@[simp]
theorem orbitRelQuotientHomeomorphProdOfIsCompl_symm_mk (a : A) (w : T) (h : (a : V) + w ∈ S) :
    (orbitRelQuotientHomeomorphProdOfIsCompl hAW hA hS hT).symm (a, Quotient.mk _ w) =
      Quotient.mk _ ⟨_, h⟩ :=
  (rfl)

/-- The homeomorphism sends `[a + w]` to `(a, [w])`. -/
@[simp]
theorem orbitRelQuotientHomeomorphProdOfIsCompl_mk_add (a : A) (w : T) (h : (a : V) + w ∈ S) :
    orbitRelQuotientHomeomorphProdOfIsCompl hAW hA hS hT (Quotient.mk _ ⟨_, h⟩) =
      (a, Quotient.mk _ w) := by
  rw [← orbitRelQuotientHomeomorphProdOfIsCompl_symm_mk hAW hA hS hT a w h,
    Homeomorph.apply_symm_apply]

/-- The `A`-component of the orbit of `v` is the `A`-component of `v`. -/
@[simp]
theorem fst_orbitRelQuotientHomeomorphProdOfIsCompl_mk (v : S) :
    (orbitRelQuotientHomeomorphProdOfIsCompl hAW hA hS hT (Quotient.mk _ v)).1 =
      A.projectionOnto W hAW v :=
  (rfl)

/-- The second component of the orbit of `v` is the orbit of the `W`-component of `v`. -/
theorem snd_orbitRelQuotientHomeomorphProdOfIsCompl_mk (v : S)
    (h : W.projection A hAW.symm v ∈ T) :
    (orbitRelQuotientHomeomorphProdOfIsCompl hAW hA hS hT (Quotient.mk _ v)).2 =
      Quotient.mk _ ⟨_, h⟩ :=
  (rfl)

end Homeomorph

end MulAction

end TauCeti
