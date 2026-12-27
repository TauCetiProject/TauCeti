/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.LinearMap.Semilinear.Conj
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Central.Obstruction

import Mathlib.FieldTheory.Fixed
import TauCeti.Algebra.CrossedProduct.Noncommutative.Module.Classification
import TauCeti.LinearAlgebra.GeneralLinearGroup.Center

/-!
# Injectivity of the connecting map `H¹(G, PGL(V)) → H²(G, Lˣ)`

Let a finite group `G` act faithfully on a field `L`, and semilinearly on a finite-dimensional
`L`-vector space `V`. Then `G` acts on `V ≃ₗ[L] V` by conjugation. For a central extension
`1 → M → (V ≃ₗ[L] V) → C → 1` of `G`-groups, the connecting map `H¹(G, C) → H²(G, M)`
(`TauCeti.NonabelianH1.IsGroupExtension.obstruction`) is injective. For `M = Lˣ`, embedded as the
scalars, the group `C` is the projective linear group of `V`, and this is the classical injectivity
of `H¹(Gal(L/k), PGLₙ(L)) → H²(Gal(L/k), Lˣ)`.

Two classes with the same image have lifts `b`, `b' : G → (V ≃ₗ[L] V)` with the same defect, which
consists of scalars. After division by `b 1`, the operators `v ↦ b g (g • v)` and `v ↦ b' g (g • v)`
are two semilinear actions with the same factors on `V`. They are modules of the same dimension over
one crossed product, which is a simple ring. Hence they are isomorphic, and an isomorphism relates
the two cocycles. The argument does not use twisting, and `L` can be a finite field.

## Main results

* `TauCeti.GaloisDescent.exists_eq_inv_mul_mul_smul_of_defect_eq`: two functions
  `G → (V ≃ₗ[L] V)` with the same central defect are related as cohomologous cocycles are.
* `TauCeti.GaloisDescent.obstruction_injective_linearEquiv`: the connecting map is injective
  for a central extension with middle group `V ≃ₗ[L] V`.

## References

* J.-P. Serre, *Local Fields*, Chapter X, §5, Proposition 9.
* P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology*, §4.4.
-/

public section

open scoped LinearEquiv

namespace TauCeti.GaloisDescent

open NonabelianH1

variable {G L V : Type*} [Group G] [Field L] [MulSemiringAction G L]
  [AddCommGroup V] [Module L V] [DistribMulAction G V] [SMulDistribClass G L V]

section Operators

variable {b b' : G → V ≃ₗ[L] V} {f : G × G → Lˣ}

/-- The operator `v ↦ z⁻¹ • b g (g • v)`, linear over the fixed field. -/
private def twistedOperator (z : Lˣ) (b : G → V ≃ₗ[L] V) (g : G) :
    Module.End (FixedPoints.subfield G L) V where
  toFun v := z⁻¹ • b g (g • v)
  map_add' v w := by simp
  map_smul' r v := by
    have hr : g • (r : L) = r := r.property g
    simp only [Subfield.smul_def, smul_distrib_smul, hr, map_smul, RingHom.id_apply]
    exact smul_comm _ _ _

/-- The value of the normalized operator on a vector. -/
private theorem twistedOperator_apply (z : Lˣ) (g : G) (v : V) :
    twistedOperator z b g v = z⁻¹ • b g (g • v) := rfl

/-- The normalized operator acts semilinearly over the original field. -/
private theorem twistedOperator_smul (z : Lˣ) (g : G) (x : L) (v : V) :
    twistedOperator z b g (x • v) = (g • x) • twistedOperator z b g v := by
  simp only [twistedOperator_apply, smul_distrib_smul, map_smul]
  exact smul_comm _ _ _

/-- The factors of the operators `twistedOperator z b`, if `f` is the defect of `b`. -/
private def twistedFactor (z : Lˣ) (f : G × G → Lˣ) (g h : G) : Lˣ :=
  Units.map (MulSemiringAction.toRingHom G L g : L →* L) z⁻¹ * f (g, h)

/-- The product of two normalized operators has the twisted factor of the defect. -/
private theorem twistedOperator_mul (hf : ∀ x v, defect b x v = f x • v) (z : Lˣ) (g h : G)
    (v : V) : twistedOperator z b g (twistedOperator z b h v) =
      (twistedFactor z f g h : L) • twistedOperator z b (g * h) v := by
  have hd : b g (g • b h (h • v)) = (f (g, h) : L) • b (g * h) ((g * h) • v) := by
    have := LinearEquiv.congr_fun (defect_mul_apply_mul b g h) ((g * h) • v)
    rw [mul_apply_eq_comp, hf, mul_apply_eq_comp, LinearEquiv.conj_smul_apply, mul_smul,
      inv_smul_smul] at this
    rw [mul_smul]
    exact this.symm
  rw [twistedOperator_apply z h, Units.smul_def, twistedOperator_smul, twistedOperator_apply,
    twistedOperator_apply, hd, twistedFactor]
  simp only [Units.smul_def, smul_smul, Units.val_mul]
  congr 1
  simp only [Units.coe_map, MonoidHom.coe_ofClass, MulSemiringAction.toRingHom_apply]
  ring

/-- The normalization makes the operator of the identity act as the identity. -/
private theorem twistedOperator_one (hf : ∀ x v, defect b x v = f x • v) :
    twistedOperator (f (1, 1)) b 1 = 1 := LinearMap.ext fun v ↦ by
  rw [twistedOperator_apply, ← defect_one_one b, hf, one_smul, inv_smul_smul, one_apply_eq_self]

/-- The crossed system on `L` with the factors `twistedFactor (f (1, 1)) f`. -/
private def twistedSystem [Nontrivial V] (hf : ∀ x v, defect b x v = f x • v) :
    CrossedSystem (FixedPoints.subfield G L) L G where
  action g := MulSemiringAction.toAlgEquiv (FixedPoints.subfield G L) L g
  factor := twistedFactor (f (1, 1)) f
  factor_one_left g := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hd : defect b (1, g) v = defect b (1, 1) v := by simp
    rw [hf, hf] at hd
    have h : f (1, g) = f (1, 1) := Units.ext (smul_left_injective L hv hd)
    ext
    simp [twistedFactor, h]
  action_mul g h d := by simp [mul_smul, mul_comm]
  factor_assoc g h j := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hne : twistedOperator (f (1, 1)) b (g * h * j) v ≠ 0 := by
      rwa [twistedOperator_apply, Ne, smul_eq_zero_iff_eq, LinearEquiv.map_eq_zero_iff,
        smul_eq_zero_iff_eq]
    refine smul_left_injective L hne ?_
    -- Compute the product of the operators of `g`, `h` and `j` in the two ways.
    have hassoc := congrArg (twistedOperator (f (1, 1)) b g)
      (twistedOperator_mul hf (f (1, 1)) h j v)
    rw [twistedOperator_smul, twistedOperator_mul hf _ g (h * j), twistedOperator_mul hf _ g h,
      twistedOperator_mul hf _ (g * h) j, smul_smul, smul_smul, ← mul_assoc g h j] at hassoc
    simpa only [MulSemiringAction.toAlgEquiv_apply] using hassoc

/-- The coefficient action is the original action of the group on the field. -/
private theorem twistedSystem_action_apply [Nontrivial V] (hf : ∀ x v, defect b x v = f x • v)
    (g : G) (x : L) : (twistedSystem hf).action g x = g • x :=
  by simp only [twistedSystem, MulSemiringAction.toAlgEquiv_apply]

/-- The factors of the crossed system are the normalized defects. -/
private theorem twistedSystem_factor [Nontrivial V] (hf : ∀ x v, defect b x v = f x • v)
    (g h : G) : (twistedSystem hf).factor g h = twistedFactor (f (1, 1)) f g h := rfl

/-- The operators of `b'` as an action of the crossed system of `b`, if `b` and `b'` have the same
defect. -/
private def twistedAction [Nontrivial V] (hf : ∀ x v, defect b x v = f x • v)
    (hf' : ∀ x v, defect b' x v = f x • v) : (twistedSystem hf).SemilinearAction V where
  operator := twistedOperator (f (1, 1)) b'
  operator_one := twistedOperator_one hf'
  operator_smul g x v := by
    rw [twistedSystem_action_apply, twistedOperator_smul]
  operator_mul g h v := by
    rw [twistedSystem_factor, twistedOperator_mul hf']

/-- The action uses the normalized operator of the second function. -/
private theorem twistedAction_operator [Nontrivial V] (hf : ∀ x v, defect b x v = f x • v)
    (hf' : ∀ x v, defect b' x v = f x • v) (g : G) :
    (twistedAction hf hf').operator g = twistedOperator (f (1, 1)) b' g := rfl

end Operators

variable [Finite G] [FaithfulSMul G L] [FiniteDimensional L V]

/-- **Hilbert's Theorem 90 for functions with the same central defect.** Let a finite group `G` act
faithfully on the field `L` and semilinearly on a finite-dimensional `L`-vector space `V`. If two
functions `b`, `b' : G → (V ≃ₗ[L] V)` have the same defect, and it takes central values, then
`b' g = a⁻¹ * b g * g • a` for some `a`. For the defect `1` the functions are cocycles, and the
statement is Hilbert's Theorem 90 for the general linear group of `V`. -/
theorem exists_eq_inv_mul_mul_smul_of_defect_eq {b b' : G → V ≃ₗ[L] V}
    (hb : ∀ x, defect b x ∈ Subgroup.center (V ≃ₗ[L] V)) (h : defect b' = defect b) :
    ∃ a : V ≃ₗ[L] V, ∀ g, b' g = a⁻¹ * b g * g • a := by
  rcases subsingleton_or_nontrivial V with _ | _
  · exact ⟨1, fun g ↦ LinearEquiv.ext fun v ↦ Subsingleton.elim _ _⟩
  choose f hf using fun x ↦ LinearEquiv.mem_center_iff_exists_units_smul.1 (hb x)
  have : FiniteDimensional (FixedPoints.subfield G L) V := .trans _ L V
  obtain ⟨a, ha⟩ := (twistedAction hf (h ▸ hf)).exists_linearEquiv_of_finrank_eq
    (MulSemiringAction.toAlgEquiv_injective _ L) (twistedAction hf hf) rfl
  refine ⟨a, fun g ↦ LinearEquiv.ext fun v ↦ ?_⟩
  have hv := ha g (g⁻¹ • v)
  rw [twistedAction_operator, twistedAction_operator, twistedOperator_apply, twistedOperator_apply,
    Units.smul_def, map_smul, ← Units.smul_def, smul_inv_smul] at hv
  rw [mul_apply_eq_comp, mul_apply_eq_comp, LinearEquiv.conj_smul_apply, LinearEquiv.coe_inv,
    LinearEquiv.eq_symm_apply]
  exact MulAction.injective _ hv

variable [TopologicalSpace G] [ContinuousMul G] [TopologicalSpace (V ≃ₗ[L] V)]
  [IsTopologicalGroup (V ≃ₗ[L] V)] [ContinuousSMul G (V ≃ₗ[L] V)]
  {C M : Type*} [Group C] [TopologicalSpace C] [MulDistribMulAction G C]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [DistribMulAction G M]
  [ContinuousSMul G M] {i : Multiplicative M →ₜ* (V ≃ₗ[L] V)} {p : (V ≃ₗ[L] V) →ₜ* C}

/-- **Injectivity of the connecting map for projective linear groups.** Let a finite group `G` act
faithfully on the field `L` and semilinearly on a finite-dimensional `L`-vector space `V`. For a
central extension `1 → M → (V ≃ₗ[L] V) → C → 1` of `G`-groups, the connecting map
`H¹(G, C) → H²(G, M)` is injective. If `M` is the group of all scalars `Lˣ`, then `C` is the
projective linear group of `V`; the quotients by smaller groups of scalars are included. -/
theorem obstruction_injective_linearEquiv (hE : IsGroupExtension G i p)
    (hcent : i.toMonoidHom.range ≤ Subgroup.center (V ≃ₗ[L] V))
    (hlift : ∀ c : Cocycle G C, ∃ b : G → V ≃ₗ[L] V, Continuous b ∧ ∀ g, p (b g) = c g) :
    Function.Injective (hE.obstruction hcent hlift) := by
  intro x y hxy
  induction x using induction_on with | mk c =>
  induction y using induction_on with | mk c' =>
  obtain ⟨b, hb, hbc⟩ := hlift c
  obtain ⟨b', -, hbc', hd⟩ := (hE.obstruction_mk_eq_obstruction_mk_iff hcent hlift hb hbc).1 hxy
  obtain ⟨f, hf⟩ := hE.exists_Z2_eq_defect hcent hb hbc
  obtain ⟨a, ha⟩ := exists_eq_inv_mul_mul_smul_of_defect_eq
    (fun x ↦ hf x ▸ hcent ⟨_, rfl⟩) hd
  exact mk_eq_mk_iff.2 ⟨p a, fun g ↦ by rw [← hbc', ha]; simp [hbc, hE.map_smul_right]⟩

end TauCeti.GaloisDescent
