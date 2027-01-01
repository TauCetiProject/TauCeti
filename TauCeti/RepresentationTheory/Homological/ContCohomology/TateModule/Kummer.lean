/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.TateModule
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Basic
import TauCeti.Algebra.Group.Action.Pow

/-!
# The Kummer map with values in the cohomology of a Tate module

Let `G` be a topological group acting continuously on a discrete abelian group `A` on which
multiplication by `p` is surjective. A `G`-invariant element `a` of `A` has a compatible system of
`p`-power divisions `α₀ = a`, `p α₍ₙ₊₁₎ = αₙ`, and `g ↦ (g αₙ - αₙ)ₙ` is a continuous `1`-cocycle of
`G` with values in the Tate module `T_p A = lim A[pⁿ]`. Its class does not depend on the system
`α`, and this gives the **Kummer map**

`κ : H⁰(G, A) → H¹(G, T_p A)`,

the connecting homomorphism of `0 → T_p A → lim (A ← A ← ⋯) → A → 0`, with all transition maps
multiplication by `p`. Working with the inverse limit, rather than with the classes in
`H¹(G, A[pⁿ])` one at a time, records one cocycle that is compatible in `n`. For `G` an absolute
Galois group and `A` the multiplicative group of a separable closure this is the `ℓ`-adic Kummer
map `Kˣ → H¹(K, ℤ_ℓ(1))`.

## Main definitions

* `TauCeti.ContCohomology.tateKummerCocycle`: the cocycle of a system of `p`-power divisions.
* `TauCeti.ContCohomology.tateKummerMap`: the Kummer map `H⁰(G, A) → H¹(G, T_p A)`.

## Main results

* `TauCeti.ContCohomology.tateKummerMap_eq_mk`: every system of divisions computes the Kummer map.
* `TauCeti.ContCohomology.exists_mk_eq_tateKummerMap`: on the `pʳ`-torsion the Kummer map is the
  connecting map of the reduction `T_p A → A[pʳ]`.
* `TauCeti.ContCohomology.explicitMap1_tateKummerMap`: naturality in the group and the module, with
  naturality in the group alone, `TauCeti.ContCohomology.explicitMap1_id_tateKummerMap`, and
  restriction to a subgroup, `TauCeti.ContCohomology.explicitRes1_tateKummerMap`, as special cases.
* `TauCeti.ContCohomology.explicitCor1_tateKummerMap`: the Kummer map commutes with corestriction
  from an open subgroup of finite index.

## References

* J. Tate, *Relations between `K₂` and Galois cohomology*, Invent. Math. 36 (1976), 257–274, §2.
-/

public section

noncomputable section

namespace TauCeti.ContCohomology

open scoped TateModule

universe u v w

variable {p : ℕ} {G : Type u} [Group G] {A : Type v} [AddCommGroup A] [DistribMulAction G A]

variable [TopologicalSpace G] [TopologicalSpace A] [DiscreteTopology A] [ContinuousSMul G A]

section Cocycle

variable {α : ℕ → A} (hα : ∀ n, p • α (n + 1) = α n) (h0 : α 0 ∈ H0 G A)

/-- **The Kummer cocycle** `g ↦ (g αₙ - αₙ)ₙ` with values in the Tate module, for a system `α` of
`p`-power divisions of a `G`-invariant element. -/
def tateKummerCocycle : Z1 G (TateModule p A) where
  val g := .mk (fun n ↦ ⟨g • α n - α n, AddSubgroup.torsionBy.nsmul_iff.2 <| by
      rw [smul_sub, smul_comm, pow_smul_eq_of_forall_smul_succ_eq hα,
        (FixedPoints.mem_addSubgroup G A _).1 h0 g, sub_self]⟩)
    fun n ↦ Subtype.ext <| by
      rw [tateModuleTransition_apply, smul_sub, smul_comm, hα]
  property := by
    refine mem_Z1_iff.2 ⟨TateModule.continuous_iff.2 fun n ↦ ?_, fun g h ↦ ?_⟩
    · have : IsLocallyConstant fun g : G ↦ g • α n - α n :=
        (IsLocallyConstant.iff_continuous _).2
          ((continuous_id.smul continuous_const).sub continuous_const)
      exact IsLocallyConstant.desc _ Subtype.val (by simpa [Function.comp_def] using this)
        Subtype.val_injective
    · refine TateModule.ext fun n ↦ Subtype.ext ?_
      simp only [TateModule.proj_mk, map_add, AddSubgroup.coe_add, TateModule.coe_proj_smul,
        mul_smul, smul_sub]
      abel

/-- The components of the Kummer cocycle are the coboundaries `g αₙ - αₙ` in `A`. -/
@[simp]
theorem coe_proj_tateKummerCocycle (g : G) (n : ℕ) :
    (TateModule.proj n ((tateKummerCocycle hα h0 : G → TateModule p A) g) : A) =
      g • α n - α n := by
  simp only [tateKummerCocycle, TateModule.proj_mk]

end Cocycle

/-- Kummer cocycles of two systems of divisions of the same element are cohomologous. -/
private theorem mk_tateKummerCocycle_congr {α β : ℕ → A} (hα : ∀ n, p • α (n + 1) = α n)
    (hα0 : α 0 ∈ H0 G A) (hβ : ∀ n, p • β (n + 1) = β n) (hβ0 : β 0 ∈ H0 G A) (h : α 0 = β 0) :
    (tateKummerCocycle hα hα0 : H1 G (TateModule p A)) = tateKummerCocycle hβ hβ0 := by
  obtain ⟨x, hx⟩ := TateModule.exists_coe_proj_eq (p := p) (α := α - β)
    (fun n ↦ by simp [smul_sub, hα, hβ]) (by simp [h])
  rw [H1pi_eq_iff]
  convert d0_mem_B1 x
  refine funext fun g ↦ TateModule.ext fun n ↦ Subtype.ext ?_
  simp only [Pi.sub_apply, map_sub, AddSubgroup.coe_sub, coe_proj_tateKummerCocycle, d0_apply,
    TateModule.coe_proj_smul, hx, smul_sub]
  abel

section Map

variable (hp : Function.Surjective fun a : A ↦ p • a)

/-- The class of the Kummer cocycle of one chosen system of divisions. -/
private def tateKummerClass (a : H0 G A) : H1 G (TateModule p A) :=
  tateKummerCocycle (exists_forall_smul_succ_eq hp (a : A)).choose_spec.2
    ((exists_forall_smul_succ_eq hp (a : A)).choose_spec.1 ▸ a.property)

private theorem tateKummerClass_eq_mk {α : ℕ → A} (hα : ∀ n, p • α (n + 1) = α n) (a : H0 G A)
    (h0 : α 0 = a) :
    tateKummerClass hp a = (tateKummerCocycle hα (h0 ▸ a.property) : H1 G (TateModule p A)) :=
  mk_tateKummerCocycle_congr _ _ _ _
    ((exists_forall_smul_succ_eq hp (a : A)).choose_spec.1.trans h0.symm)

variable (G) in
/-- **The Kummer map** `H⁰(G, A) → H¹(G, T_p A)` of a discrete `G`-module on which `p` acts
surjectively. It sends `a` to the class of `g ↦ (g αₙ - αₙ)ₙ` for any system of `p`-power divisions
`α` of `a`; see `TauCeti.ContCohomology.tateKummerMap_eq_mk`. -/
def tateKummerMap : H0 G A →+ H1 G (TateModule p A) :=
  AddMonoidHom.mk' (tateKummerClass hp) fun a b ↦ by
    obtain ⟨α, hα0, hα⟩ := exists_forall_smul_succ_eq hp (a : A)
    obtain ⟨β, hβ0, hβ⟩ := exists_forall_smul_succ_eq hp (b : A)
    rw [tateKummerClass_eq_mk hp hα a hα0, tateKummerClass_eq_mk hp hβ b hβ0,
      tateKummerClass_eq_mk hp (α := α + β) (fun n ↦ by simp [hα, hβ]) (a + b) (by simp [hα0, hβ0]),
      ← QuotientAddGroup.mk_add]
    refine congrArg _ <| Subtype.ext <| funext fun g ↦ TateModule.ext fun n ↦ Subtype.ext ?_
    simp only [AddSubgroup.coe_add, Pi.add_apply, map_add, coe_proj_tateKummerCocycle, smul_add]
    abel

/-- **The Kummer map is computed by any system of divisions**: if `α₀ = a` and `p α₍ₙ₊₁₎ = αₙ`,
then `κ(a)` is the class of `g ↦ (g αₙ - αₙ)ₙ`. -/
theorem tateKummerMap_eq_mk {α : ℕ → A} (hα : ∀ n, p • α (n + 1) = α n) (a : H0 G A)
    (h0 : α 0 = a) :
    tateKummerMap G hp a = (tateKummerCocycle hα (h0 ▸ a.property) : H1 G (TateModule p A)) :=
  -- by definition the underlying function of `tateKummerMap` is `tateKummerClass`
  tateKummerClass_eq_mk hp hα a h0

/-- **The Kummer map on the `pʳ`-torsion is the connecting map of `T_p A` modulo `pʳ`**: if the
component `xᵣ` of a point `x` of the Tate module is `G`-invariant, then `κ(xᵣ)` is represented by
the cocycle `c` with `pʳ c(g) = g x - x`. -/
theorem exists_mk_eq_tateKummerMap (x : TateModule p A) (r : ℕ)
    (hx : (TateModule.proj r x : A) ∈ H0 G A) :
    ∃ c : Z1 G (TateModule p A), (c : H1 G (TateModule p A)) = tateKummerMap G hp ⟨_, hx⟩ ∧
      ∀ g, p ^ r • (c : G → TateModule p A) g = g • x - x := by
  -- the components `xᵣ, xᵣ₊₁, …` are a system of `p`-power divisions of `xᵣ`
  have hα (n : ℕ) : p • (TateModule.proj (r + (n + 1)) x : A) = TateModule.proj (r + n) x := by
    rw [← add_assoc, TateModule.coe_proj_eq_pow_nsmul x (r + n) 1, pow_one]
  refine ⟨_, (tateKummerMap_eq_mk hp (α := fun n ↦ TateModule.proj (r + n) x) hα ⟨_, hx⟩ rfl).symm,
    fun g ↦ TateModule.ext fun n ↦ Subtype.ext ?_⟩
  have hx' : p ^ r • (TateModule.proj (r + n) x : A) = TateModule.proj n x := by
    rw [add_comm, ← TateModule.coe_proj_eq_pow_nsmul]
  simp only [map_nsmul, map_sub, AddSubgroup.coe_nsmul, AddSubgroup.coe_sub,
    coe_proj_tateKummerCocycle, TateModule.coe_proj_smul, smul_sub, smul_comm (p ^ r) g, hx']

/-- **Naturality of the Kummer map** along a compatible pair: a continuous homomorphism
`φ : H → G` and an additive map `f : A → B` with `f (φ h • a) = h • f a`. -/
theorem explicitMap1_tateKummerMap {H : Type*} [Group H] [TopologicalSpace H] {B : Type*}
    [AddCommGroup B] [DistribMulAction H B] [TopologicalSpace B] [DiscreteTopology B]
    [ContinuousSMul H B] (hpB : Function.Surjective fun b : B ↦ p • b) (φ : H →ₜ* G) (f : A →+ B)
    (hequiv : ∀ (h : H) (a : A), f (φ h • a) = h • f a) (a : H0 G A) :
    explicitMap1 G (TateModule p A) H (TateModule p B) φ (TateModule.map f)
        (TateModule.continuous_of_addMonoidHom _)
        (fun h x ↦ TateModule.map_smul_of_equivariant (hequiv h) x) (tateKummerMap G hp a) =
      tateKummerMap H hpB (explicitMap0 G A (φ : H →* G) f hequiv a) := by
  obtain ⟨α, hα0, hα⟩ := exists_forall_smul_succ_eq hp (a : A)
  rw [tateKummerMap_eq_mk hp hα a hα0, explicitMap1_mk,
    tateKummerMap_eq_mk hpB (α := fun n ↦ f (α n)) (fun n ↦ by rw [← map_nsmul, hα]) _
      (by simp [hα0])]
  refine congrArg _ <| Subtype.ext <| funext fun h ↦ TateModule.ext fun n ↦ Subtype.ext ?_
  simp [cocyclesMap1_apply, hequiv]

/-- **Naturality of the Kummer map in the group**, with fixed coefficients: pullback along a
continuous homomorphism `φ : H → G` compatible with the actions on `A`. -/
theorem explicitMap1_id_tateKummerMap {H : Type*} [Group H] [TopologicalSpace H]
    [DistribMulAction H A] [ContinuousSMul H A] (φ : H →ₜ* G)
    (hφ : ∀ (h : H) (a : A), φ h • a = h • a) (a : H0 G A) :
    explicitMap1 G (TateModule p A) H (TateModule p A) φ (.id _) continuous_id
        (fun h x ↦ by simpa using TateModule.map_smul_of_equivariant (f := .id A) (hφ h) x)
        (tateKummerMap G hp a) =
      tateKummerMap H hp (explicitMap0 G A (φ : H →* G) (.id A) hφ a) :=
  (DFunLike.congr_fun
    (explicitMap1_congr_of_eq _ _ _ _ _ _ _ _ rfl TateModule.map_id.symm) _).trans
    (explicitMap1_tateKummerMap hp hp φ (.id A) hφ a)

/-- **The Kummer map commutes with restriction** to a subgroup. -/
theorem explicitRes1_tateKummerMap (S : Subgroup G) (a : H0 G A) :
    explicitRes1 G (TateModule p A) S (tateKummerMap G hp a) =
      tateKummerMap S hp (explicitRes0 G A S a) := by
  rw [explicitRes1_eq_explicitMap1, explicitRes0_eq_explicitMap0]
  exact explicitMap1_id_tateKummerMap hp (ContinuousMonoidHom.subgroupSubtype S) (fun _ _ ↦ rfl) a

/-- **The Kummer map commutes with corestriction** from an open subgroup `U` of finite index:
`cor κ_U(a) = κ_G(N a)`, where `N a` is the norm of the `U`-invariant element `a`. -/
theorem explicitCor1_tateKummerMap [IsTopologicalGroup G] (U : Subgroup G) [U.FiniteIndex]
    (hU : IsOpen (U : Set G)) (a : H0 U A) :
    explicitCor1 G (TateModule p A) U hU (tateKummerMap U hp a) =
      tateKummerMap G hp (explicitCor0 G A U a) := by
  let := U.fintypeQuotientOfFiniteIndex
  obtain ⟨α, hα0, hα⟩ := exists_forall_smul_succ_eq hp (a : A)
  rw [tateKummerMap_eq_mk hp hα a hα0, explicitCor1_mk,
    tateKummerMap_eq_mk hp (α := fun n ↦ ∑ u : G ⧸ U, u.out • α n)
      (fun n ↦ by simp_rw [Finset.smul_sum, smul_comm p, hα]) _
      (by rw [coe_explicitCor0]; simp_rw [hα0])]
  refine congrArg _ <| Subtype.ext <| funext fun g ↦ TateModule.ext fun n ↦ Subtype.ext ?_
  -- The `n`-th component of the corestriction of the Kummer cocycle is the corestriction of the
  -- coboundary of `αₙ`, which is the coboundary of the norm of `αₙ`.
  let π : TateModule p A →+ A :=
    (AddSubgroup.torsionBy A ((p ^ n : ℕ) : ℤ)).subtype.comp (TateModule.proj n)
  have hπ : (fun u : U ↦ π ((tateKummerCocycle hα (hα0 ▸ a.property) : U → TateModule p A) u)) =
      d0 U A (α n) := funext fun u ↦
        (coe_proj_tateKummerCocycle _ _ u n).trans (d0_apply _ _).symm
  have key := map_cochainsCor1 G (TateModule p A) U Quotient.out Quotient.out_eq π
    (fun g x ↦ TateModule.coe_proj_smul g x n) (tateKummerCocycle hα (hα0 ▸ a.property) :
      U → TateModule p A) g
  rw [hπ, cochainsCor1_d0] at key
  rw [coe_proj_tateKummerCocycle, coe_cocyclesCor1]
  exact key.trans (d0_apply _ _)

end Map

end TauCeti.ContCohomology

end
