/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Opposite
public import TauCeti.RepresentationTheory.OfMulAction.Coset.Lift
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.RepresentationTheory.OfMulAction.Hecke.Basic
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.Invariants

/-!
# The Hecke algebra of a level and its right action on invariants

For a subgroup `U` of a group `G` (in practice a compact open subgroup of a locally profinite
group) and a commutative ring `A`, the **Hecke algebra of level `U`** is
`H(G, U; A) := Fun_G(G/U × G/U, A)`, the permutation Hecke algebra
(`TauCeti.permutationHeckeModule`) of the coset space `G ⧸ U`. Since `G` permutes `G ⧸ U`
transitively, there is a single orbit (`TauCeti.MulAction.subsingleton_orbitRelQuotient`), so it is
a unital `A`-algebra as soon as the stabilizer orbits are finite
(`TauCeti.FiniteStabilizerOrbits`), for instance for `U` compact open
(`TauCeti.FiniteStabilizerOrbits.of_isCompact_of_isOpen`), and it is isomorphic to
`End_G(A[G/U])` (`TauCeti.PermutationHecke.toIntertwiningMapAlgEquiv`). No measure is used, so it
is defined over every coefficient ring.

For a representation `ρ` of `G` on `V`, the `U`-invariants are the intertwining maps
`A[G/U] → V` (`Representation.ofMulActionQuotientMapEquiv`), and precomposition with the action of
`H(G, U; A)` on `A[G/U]` makes `V^U` a right `H(G, U; A)`-module: an algebra homomorphism
`H(G, U; A)ᵐᵒᵖ →ₐ[A] End_A(V^U)` (`TauCeti.HeckeAlgebraLevel.rightAction`, described as
precomposition by `TauCeti.HeckeAlgebraLevel.ofMulActionQuotientMapEquiv_symm_rightAction_apply`).
Explicitly, `v * h` is `∑_t h(t, U) ρ(g_t) v` over the cosets `t = g_t U`
(`TauCeti.HeckeAlgebraLevel.coe_rightAction_apply`). This makes `V^U` a module over
`H(G, U; A)ᵐᵒᵖ`, and intertwining maps induce `H(G, U; A)`-linear maps on `U`-invariants
(`TauCeti.HeckeAlgebraLevel.invariantsMap`). For `V = A[G ⧸ U]` itself, `h ↦ h • [U]` identifies
`H(G, U; A)`, as a right module over itself, with these invariants
(`TauCeti.HeckeAlgebraLevel.equivInvariantsOfMulAction`).

## Main definitions

* `TauCeti.HeckeAlgebraLevel G U A`: the Hecke algebra `H(G, U; A)`.
* `TauCeti.HeckeAlgebraLevel.rightAction ρ`: the right action of `H(G, U; A)` on `V^U`.
* `TauCeti.HeckeAlgebraLevel.invariantsMap U f`: the `H(G, U; A)`-linear map `V^U → W^U` induced
  by an intertwining map `f : V → W`.
* `TauCeti.HeckeAlgebraLevel.equivInvariantsOfMulAction G U A`: the isomorphism of right
  `H(G, U; A)`-modules `H(G, U; A) ≃ A[G ⧸ U]^U`, `h ↦ h • [U]`.

## References

* D. Treumann and A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*,
  Ann. of Math. 183 (2016), §2.10, (2.10.1)–(2.10.3), pp. 187–188 (arXiv:1407.2346v1 §2.10).
-/

public section
noncomputable section

open MulAction Representation

namespace TauCeti

variable (G : Type*) [Group G] (U : Subgroup G) (A : Type*) [CommRing A]

/-- The **Hecke algebra of level `U`**, `H(G, U; A) = Fun_G(G/U × G/U, A)`: the permutation Hecke
algebra of the coset space `G ⧸ U`. -/
abbrev HeckeAlgebraLevel : Type _ :=
  permutationHeckeModule G (G ⧸ U) A

namespace HeckeAlgebraLevel

variable {G U A} in
/-- Two elements of `H(G, U; A)` are equal if they agree at every pair of cosets `(x U, y U)`. -/
theorem ext_mk {h h' : HeckeAlgebraLevel G U A}
    (H : ∀ x y : G, (h : (G ⧸ U) × (G ⧸ U) → A) ((x : G ⧸ U), (y : G ⧸ U)) =
      (h' : (G ⧸ U) × (G ⧸ U) → A) ((x : G ⧸ U), (y : G ⧸ U))) :
    h = h' := by
  refine Subtype.ext (funext fun ⟨x, y⟩ ↦ ?_)
  induction x using QuotientGroup.induction_on with | H x => ?_
  induction y using QuotientGroup.induction_on with | H y => ?_
  exact H x y

variable {G U A} in
/-- By `G`-invariance, an element of `H(G, U; A)` is determined by its row at the coset `U`:
`h (U, x⁻¹ y U) = h (x U, y U)`. -/
theorem apply_one_mk_inv_mul (h : HeckeAlgebraLevel G U A) (x y : G) :
    (h : (G ⧸ U) × (G ⧸ U) → A) (((1 : G) : G ⧸ U), ((x⁻¹ * y : G) : G ⧸ U)) =
      (h : (G ⧸ U) × (G ⧸ U) → A) ((x : G ⧸ U), (y : G ⧸ U)) := by
  rw [← PermutationHecke.apply_smul h x]
  simp [MulAction.Quotient.smul_mk]

variable {G U A} [FiniteStabilizerOrbits G (G ⧸ U)]
  {V : Type*} [AddCommGroup V] [Module A V] (ρ : Representation A G V)

/-- Precomposition with the action of `h` on `A[G ⧸ U]`, on intertwining maps `A[G ⧸ U] → V`. -/
private def precomp :
    HeckeAlgebraLevel G U A →ₗ[A] Module.End A (IntertwiningMap (ofMulAction A G (G ⧸ U)) ρ) :=
  (IntertwiningMap.llcomp (ofMulAction A G (G ⧸ U)) (ofMulAction A G (G ⧸ U)) ρ).flip ∘ₗ
    PermutationHecke.toIntertwiningMap G (G ⧸ U) A

private theorem precomp_apply (h : HeckeAlgebraLevel G U A)
    (φ : IntertwiningMap (ofMulAction A G (G ⧸ U)) ρ) :
    precomp ρ h φ = φ.comp (PermutationHecke.toIntertwiningMap G (G ⧸ U) A h) :=
  (IntertwiningMap.comp_def ..).symm

private theorem precomp_one : precomp ρ (1 : HeckeAlgebraLevel G U A) = 1 :=
  LinearMap.ext fun φ ↦ IntertwiningMap.ext (LinearMap.ext fun x ↦ by
    simp [precomp_apply])

private theorem precomp_mul (h₁ h₂ : HeckeAlgebraLevel G U A) :
    precomp ρ (h₁ * h₂) = precomp ρ h₂ * precomp ρ h₁ :=
  LinearMap.ext fun φ ↦ IntertwiningMap.ext (LinearMap.ext fun x ↦ by
    simp [precomp_apply])

/-- **`V^U` is a right `H(G, U; A)`-module.** Identifying `V^U` with the intertwining maps
`A[G ⧸ U] → V`, `h` acts by precomposition with its action on `A[G ⧸ U]`. -/
def rightAction : (HeckeAlgebraLevel G U A)ᵐᵒᵖ →ₐ[A] Module.End A (invariants (ρ.comp U.subtype)) :=
  AlgHom.ofLinearMap
    ((ρ.ofMulActionQuotientMapEquiv U).conj.toLinearMap ∘ₗ precomp ρ ∘ₗ
      (MulOpposite.opLinearEquiv A).symm.toLinearMap)
    (LinearMap.ext fun v ↦ by simp [LinearEquiv.conj_apply_apply, precomp_one])
    fun h₁ h₂ ↦ LinearMap.ext fun v ↦ by
      simp [LinearEquiv.conj_apply_apply, precomp_mul]

/-- **The right action is precomposition**: the intertwining map `A[G ⧸ U] → V` attached to
`v * h` is the one attached to `v`, precomposed with the action of `h` on `A[G ⧸ U]`. -/
@[simp]
theorem ofMulActionQuotientMapEquiv_symm_rightAction_apply (h : HeckeAlgebraLevel G U A)
    (v : invariants (ρ.comp U.subtype)) :
    (ρ.ofMulActionQuotientMapEquiv U).symm (rightAction ρ (MulOpposite.op h) v) =
      ((ρ.ofMulActionQuotientMapEquiv U).symm v).comp
        (PermutationHecke.toIntertwiningMap G (G ⧸ U) A h) := by
  simp [rightAction, LinearEquiv.conj_apply_apply, precomp_apply]

/-- `v * h` is `φ_v (h * [U])`, where `φ_v : A[G ⧸ U] → V` is the intertwining map sending the
coset `g U` to `ρ g v`. -/
theorem coe_rightAction_apply_eq (h : HeckeAlgebraLevel G U A)
    (v : invariants (ρ.comp U.subtype)) :
    (rightAction ρ (MulOpposite.op h) v : V) = (ρ.ofMulActionQuotientMapEquiv U).symm v
      (PermutationHecke.toIntertwiningMap G (G ⧸ U) A h
        (MonoidAlgebra.single ((1 : G) : G ⧸ U) 1)) := by
  simp [rightAction, LinearEquiv.conj_apply_apply, precomp_apply, IntertwiningMap.comp_apply]

/-- **The right action explicitly**: `v * h = ∑_t h(t, U) ρ(g_t) v`, the sum over the cosets
`t = g_t U` in the support of the column of `h` at the coset `U`. -/
theorem coe_rightAction_apply (h : HeckeAlgebraLevel G U A) (v : invariants (ρ.comp U.subtype)) :
    (rightAction ρ (MulOpposite.op h) v : V) =
      (PermutationHecke.column h ((1 : G) : G ⧸ U)).sum fun t c ↦ c • ρ t.out v := by
  rw [coe_rightAction_apply_eq, PermutationHecke.toIntertwiningMap_single, map_finsuppSum]
  refine Finsupp.sum_congr fun t _ ↦ ?_
  rw [one_mul]
  have := ofMulActionQuotientMapEquiv_symm_apply_single ρ U v t.out
    (PermutationHecke.column h ((1 : G) : G ⧸ U) t)
  rwa [QuotientGroup.out_eq'] at this

/-- `V^U` as a right `H(G, U; A)`-module, that is a left `H(G, U; A)ᵐᵒᵖ`-module, through
`rightAction`. -/
instance : Module (HeckeAlgebraLevel G U A)ᵐᵒᵖ (invariants (ρ.comp U.subtype)) :=
  Module.compHom _ (rightAction ρ).toRingHom

/-- `h` acts on `V^U` by `rightAction`. -/
theorem smul_def (h : (HeckeAlgebraLevel G U A)ᵐᵒᵖ) (v : invariants (ρ.comp U.subtype)) :
    h • v = rightAction ρ h v :=
  (rfl)

instance : IsScalarTower A (HeckeAlgebraLevel G U A)ᵐᵒᵖ (invariants (ρ.comp U.subtype)) :=
  ⟨fun c h v ↦ by simp [smul_def]⟩

variable {ρ} (U) in
/-- The `H(G, U; A)`-linear map `V^U → W^U` induced by an intertwining map `f : V → W`. -/
def invariantsMap {W : Type*} [AddCommGroup W] [Module A W] {σ : Representation A G W}
    (f : ρ.IntertwiningMap σ) :
    invariants (ρ.comp U.subtype) →ₗ[(HeckeAlgebraLevel G U A)ᵐᵒᵖ] invariants (σ.comp U.subtype)
    where
  toFun := (f.res U.subtype).invariantsMap
  map_add' := map_add _
  map_smul' h v := by
    -- The right action is natural: `f` commutes with it on `U`-invariants.
    induction h using MulOpposite.rec' with | h h => ?_
    refine Subtype.ext ?_
    simp only [RingHom.id_apply, smul_def, IntertwiningMap.coe_invariantsMap_apply,
      coe_rightAction_apply]
    simp [map_finsuppSum, f.isIntertwining]

variable {ρ} in
/-- `invariantsMap U f` is `f` on underlying vectors. -/
@[simp]
theorem coe_invariantsMap_apply {W : Type*} [AddCommGroup W] [Module A W]
    {σ : Representation A G W} (f : ρ.IntertwiningMap σ) (v : invariants (ρ.comp U.subtype)) :
    (invariantsMap U f v : W) = f v := by
  simp [invariantsMap, IntertwiningMap.coe_res]

section Regular

variable (G U A)

/-- **The invariants of the permutation module are the regular right module.** The map
`h ↦ h • [U]`, where `[U]` is the basis vector of the coset `U`, identifies `H(G, U; A)`, as a right
module over itself, with the `U`-invariants of `A[G ⧸ U]` and their right action. It is the
composite of `H(G, U; A) ≃ End_G(A[G ⧸ U])` and `End_G(A[G ⧸ U]) ≃ A[G ⧸ U]^U`. -/
def equivInvariantsOfMulAction :
    HeckeAlgebraLevel G U A ≃ₗ[(HeckeAlgebraLevel G U A)ᵐᵒᵖ]
      invariants ((ofMulAction A G (G ⧸ U)).comp U.subtype) where
  toFun h := (ofMulAction A G (G ⧸ U)).ofMulActionQuotientMapEquiv U
    (PermutationHecke.toIntertwiningMapAlgEquiv G (G ⧸ U) A h)
  invFun x := (PermutationHecke.toIntertwiningMapAlgEquiv G (G ⧸ U) A).symm
    (((ofMulAction A G (G ⧸ U)).ofMulActionQuotientMapEquiv U).symm x)
  map_add' h₁ h₂ := by simp
  map_smul' h h' := by
    induction h using MulOpposite.rec' with | h h => ?_
    refine ((ofMulAction A G (G ⧸ U)).ofMulActionQuotientMapEquiv U).symm.injective ?_
    simp only [smul_def, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, map_mul,
      LinearEquiv.symm_apply_apply, ofMulActionQuotientMapEquiv_symm_rightAction_apply,
      PermutationHecke.toIntertwiningMapAlgEquiv_apply, RingHom.id_apply]
    exact IntertwiningMap.ext (LinearMap.ext fun _ ↦ by simp)
  left_inv h := by simp only [LinearEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]
  right_inv x := by simp only [AlgEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

variable {G U A}

/-- `equivInvariantsOfMulAction G U A` sends `h` to `h • [U]`. -/
@[simp]
theorem coe_equivInvariantsOfMulAction_apply (h : HeckeAlgebraLevel G U A) :
    (equivInvariantsOfMulAction G U A h : MonoidAlgebra A (G ⧸ U)) =
      h • MonoidAlgebra.single ((1 : G) : G ⧸ U) 1 := by
  simp [equivInvariantsOfMulAction, PermutationHecke.smul_def]

/-- The inverse of `equivInvariantsOfMulAction G U A` recovers `x` from `x = h • [U]`. -/
@[simp]
theorem equivInvariantsOfMulAction_symm_smul
    (x : invariants ((ofMulAction A G (G ⧸ U)).comp U.subtype)) :
    (equivInvariantsOfMulAction G U A).symm x • MonoidAlgebra.single ((1 : G) : G ⧸ U) 1 =
      (x : MonoidAlgebra A (G ⧸ U)) := by
  rw [← coe_equivInvariantsOfMulAction_apply, LinearEquiv.apply_symm_apply]

end Regular

end HeckeAlgebraLevel

end TauCeti
