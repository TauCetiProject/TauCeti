/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Basic
public import TauCeti.GroupTheory.Automorphism.Outer.Basic
public import TauCeti.Topology.Algebra.Group.Basic
public import TauCeti.Topology.Algebra.Group.Conjugacy
import TauCeti.GroupTheory.GroupAction.ConjAct

/-!
# Continuous automorphisms and continuous outer automorphisms

For a topological magma `G`, the continuous multiplicative self-isomorphisms `G ≃ₜ* G` form a
group under composition, `ContinuousAut G`. Its multiplication is `(φ * ψ) x = φ (ψ x)`, matching
Mathlib's `MulAut`, and forgetting continuity is an injective homomorphism
`ContinuousAut.toMulAut : ContinuousAut G →* MulAut G`.

The group `ContinuousAut G` acts faithfully on `G` by evaluation. This is a
`MulDistribMulAction`, and each individual automorphism acts continuously.

When `G` is a group whose multiplication is separately continuous, every inner automorphism
`x ↦ g * x * g⁻¹` is continuous, which gives the homomorphism
`ContinuousAut.conj : G →* ContinuousAut G`, lifting `MulAut.conj`. Its kernel is the centre of `G`
and its range is normal, so the quotient `ContinuousOut G` is the group of continuous outer
automorphisms. An automorphism that is inner as an abstract automorphism is the continuous inner
automorphism by the same element, so its class in `ContinuousOut G` is trivial.

More generally, conjugation by `g` restricts to a continuous automorphism of every normal subgroup
`N`, which gives `ContinuousAut.conjNormal : G →* ContinuousAut N`, lifting `MulAut.conjNormal`,
with kernel the centralizer of `N`. For an arbitrary subgroup `H` the elements of the normalizer of
`H` act in the same way, which gives `Subgroup.normalizerConjHom H`, a homomorphism from the
normalizer of `H` to `ContinuousAut H`.

For a profinite group an abstract automorphism need not be continuous, so `ContinuousAut G` can be
a proper subgroup of `MulAut G`. It is the group on which the congruence topology of a
profinite group is placed, and `ContinuousOut G` is the target of outer actions such as the
outer Galois action on a profinite fundamental group.

## Main definitions

* `TauCeti.ContinuousAut G`: the group `G ≃ₜ* G` of continuous automorphisms.
* `TauCeti.ContinuousAut.toMulAut`: the forgetful homomorphism `ContinuousAut G →* MulAut G`.
* `TauCeti.ContinuousAut.smul_def`: the action of a continuous automorphism is evaluation.
* `TauCeti.ContinuousAut.conj`: the inner automorphisms, `conj g x = g * x * g⁻¹`.
* `TauCeti.ContinuousAut.conjNormal`: conjugation on a normal subgroup,
  `conjNormal g n = g * n * g⁻¹`.
* `Subgroup.normalizerConjHom`: conjugation on a subgroup by the elements of its normalizer.
* `TauCeti.ContinuousOut G`: the quotient of `ContinuousAut G` by the inner automorphisms, with
  quotient map `TauCeti.ContinuousOut.mk`.
* `TauCeti.ContinuousOut.mulEquivOfIsMulCommutative`: for commutative `G`, the outer automorphism
  group is the automorphism group.

## Main results

* `TauCeti.ContinuousAut.toMulAut_injective`: a continuous automorphism is determined by its
  underlying abstract automorphism.
* `TauCeti.ContinuousAut.ker_conj`: the kernel of `conj` is the centre of `G`, so `conj` is
  injective exactly when the centre is trivial (`conj_injective_iff`) and trivial exactly when `G`
  is commutative (`range_conj_eq_bot_iff`).
* `TauCeti.ContinuousAut.ker_conjNormal`: the kernel of conjugation on a normal subgroup `N` is
  the centralizer of `N`.
* `TauCeti.ContinuousAut.continuous_mulAut_conjNormal`: the abstract automorphism
  `MulAut.conjNormal g` of a normal subgroup is continuous.
* `TauCeti.ContinuousAut.conjNormal_coe`: conjugation by an element of `N` is the inner
  automorphism of `N` by that element.
* `Subgroup.normalizerConj_eq_conj`: an element of the normalizer of `H` that lies in `H` acts on `H`
  by the inner automorphism of `H` by that element.
* `TauCeti.ContinuousAut.mul_conj_mul_inv`: `φ * conj g * φ⁻¹ = conj (φ g)`, so the range of
  `conj` is normal.
* `TauCeti.ContinuousAut.eq_conj_of_toMulAut_eq_conj`: an automorphism that is inner as an abstract
  automorphism is the continuous inner automorphism.
* `TauCeti.ContinuousOut.mk_eq_one_iff`: the class of `φ` in `ContinuousOut G` is trivial exactly
  when the underlying abstract automorphism is inner.

## References

* L. Ribes, P. Zalesskii, *Profinite Groups*, 2nd ed., §4.4.
-/

public section

namespace TauCeti

/-- The group of continuous automorphisms of a topological magma `G`: the continuous
multiplicative isomorphisms `G ≃ₜ* G`, under composition. -/
abbrev ContinuousAut (G : Type*) [Mul G] [TopologicalSpace G] :=
  G ≃ₜ* G

namespace ContinuousAut

section Mul

variable (G : Type*) [Mul G] [TopologicalSpace G]

/-- Continuous automorphisms form a group under composition: `φ * ψ = ψ.trans φ`, so that
`(φ * ψ) x = φ (ψ x)` as for `MulAut`. -/
instance : Group (ContinuousAut G) where
  mul φ ψ := ψ.trans φ
  one := ContinuousMulEquiv.refl G
  inv := ContinuousMulEquiv.symm
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel := ContinuousMulEquiv.self_trans_symm

variable {G}

@[simp]
theorem coe_mul (φ ψ : ContinuousAut G) : ⇑(φ * ψ) = φ ∘ ψ :=
  (rfl)

@[simp]
theorem coe_one : ⇑(1 : ContinuousAut G) = id :=
  (rfl)

@[simp]
theorem coe_inv (φ : ContinuousAut G) : ⇑φ⁻¹ = φ.symm :=
  (rfl)

theorem mul_def (φ ψ : ContinuousAut G) : φ * ψ = ψ.trans φ :=
  (rfl)

theorem one_def : (1 : ContinuousAut G) = ContinuousMulEquiv.refl G :=
  (rfl)

theorem inv_def (φ : ContinuousAut G) : φ⁻¹ = φ.symm :=
  (rfl)

@[simp]
theorem mul_apply (φ ψ : ContinuousAut G) (x : G) : (φ * ψ) x = φ (ψ x) :=
  (rfl)

@[simp]
theorem one_apply (x : G) : (1 : ContinuousAut G) x = x :=
  (rfl)

@[simp]
theorem inv_apply (φ : ContinuousAut G) (x : G) : φ⁻¹ x = φ.symm x :=
  (rfl)

/-- The forgetful homomorphism from continuous automorphisms to abstract automorphisms. -/
def toMulAut : ContinuousAut G →* MulAut G where
  toFun φ := φ.toMulEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem coe_toMulAut (φ : ContinuousAut G) : ⇑(toMulAut φ) = φ :=
  (rfl)

/-- A continuous automorphism is determined by its underlying abstract automorphism. -/
theorem toMulAut_injective : Function.Injective (toMulAut : ContinuousAut G →* MulAut G) :=
  fun _ _ h ↦ ContinuousMulEquiv.ext fun x ↦ by simpa using DFunLike.congr_fun h x

end Mul

section Monoid

variable (G : Type*) [Monoid G] [TopologicalSpace G]

/-- Continuous automorphisms act on their underlying monoid by evaluation. -/
instance : MulDistribMulAction (ContinuousAut G) G :=
  MulDistribMulAction.compHom G toMulAut

/-- The action of a continuous automorphism is its evaluation. -/
@[simp]
theorem smul_def (φ : ContinuousAut G) (x : G) : φ • x = φ x :=
  (rfl)

/-- The evaluation action of continuous automorphisms is faithful. -/
instance : FaithfulSMul (ContinuousAut G) G where
  eq_of_smul_eq_smul h := ContinuousMulEquiv.ext h

/-- Each continuous automorphism acts continuously on its underlying monoid. -/
instance : ContinuousConstSMul (ContinuousAut G) G where
  continuous_const_smul φ := φ.continuous

end Monoid

section Group

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- The inner automorphisms of a group with separately continuous multiplication:
`conj g x = g * x * g⁻¹`. This lifts `MulAut.conj` along `toMulAut` (`toMulAut_conj`). -/
def conj : G →* ContinuousAut G where
  toFun g :=
    { MulAut.conj g with
      continuous_toFun := IsTopologicalGroup.continuous_conj g
      continuous_invFun := (IsTopologicalGroup.continuous_conj g⁻¹).congr fun x ↦ by simp }
  map_one' := toMulAut_injective (map_one MulAut.conj)
  map_mul' a b := toMulAut_injective (map_mul MulAut.conj a b)

@[simp]
theorem conj_apply (g x : G) : conj g x = g * x * g⁻¹ :=
  (rfl)

/-- Iterating conjugation is conjugation by the corresponding power. -/
@[simp] theorem iterate_conj (s g : G) (n : ℕ) : (conj s)^[n] g = s ^ n * g * (s ^ n)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, conj_apply, pow_succ', mul_inv_rev]
    simp only [mul_assoc]

@[simp]
theorem conj_symm_apply (g x : G) : (conj g).symm x = g⁻¹ * x * g :=
  (rfl)

theorem conj_inv_apply (g x : G) : (conj g)⁻¹ x = g⁻¹ * x * g :=
  (rfl)

@[simp]
theorem toMulAut_conj (g : G) : toMulAut (conj g) = MulAut.conj g :=
  (rfl)

/-- Forgetting continuity of an inner automorphism gives abstract conjugation. This form
applies to the underlying equivalence without unfolding `toMulAut`. -/
@[simp]
theorem toMulEquiv_conj (g : G) : (conj g : G ≃* G) = MulAut.conj g :=
  toMulAut_conj g

/-- The kernel of the inner-automorphism homomorphism is the centre. -/
theorem ker_conj : (conj : G →* ContinuousAut G).ker = Subgroup.center G := by
  rw [← MulAut.ker_conj, ← MonoidHom.ker_comp_of_injective _ _ toMulAut_injective]
  exact congrArg MonoidHom.ker (MonoidHom.ext toMulAut_conj)

/-- Conjugation is injective exactly when the centre is trivial. -/
theorem conj_injective_iff :
    Function.Injective (conj : G →* ContinuousAut G) ↔ Subgroup.center G = ⊥ := by
  rw [← MonoidHom.ker_eq_bot_iff, ker_conj]

/-- Every inner automorphism is trivial exactly when `G` is commutative. -/
theorem range_conj_eq_bot_iff :
    (conj : G →* ContinuousAut G).range = ⊥ ↔ IsMulCommutative G := by
  rw [MonoidHom.range_eq_bot_iff, ← MonoidHom.ker_eq_top_iff, ker_conj,
    Subgroup.center_eq_top_iff]

/-- Conjugating an inner automorphism by a continuous automorphism `φ` gives the inner
automorphism by the image under `φ`. -/
theorem mul_conj_mul_inv (φ : ContinuousAut G) (g : G) : φ * conj g * φ⁻¹ = conj (φ g) := by
  ext x
  simp

/-- The inner automorphisms form a normal subgroup of the continuous automorphisms. -/
instance normal_range_conj : (conj : G →* ContinuousAut G).range.Normal where
  conj_mem := by
    rintro _ ⟨g, rfl⟩ φ
    exact ⟨φ g, (mul_conj_mul_inv φ g).symm⟩

/-- A continuous automorphism that is inner as an abstract automorphism is the continuous inner
automorphism by the same element. -/
theorem eq_conj_of_toMulAut_eq_conj {φ : ContinuousAut G} {g : G}
    (h : toMulAut φ = MulAut.conj g) : φ = conj g :=
  toMulAut_injective (h.trans (toMulAut_conj g).symm)

/-- A continuous automorphism is inner exactly when its underlying abstract automorphism is. -/
theorem toMulAut_mem_range_conj_iff {φ : ContinuousAut G} :
    toMulAut φ ∈ (MulAut.conj : G →* MulAut G).range ↔ φ ∈ (conj : G →* ContinuousAut G).range :=
  ⟨fun ⟨g, hg⟩ ↦ ⟨g, (eq_conj_of_toMulAut_eq_conj hg.symm).symm⟩,
    fun ⟨g, hg⟩ ↦ ⟨g, hg ▸ (toMulAut_conj g).symm⟩⟩

section Normal

variable {N : Subgroup G} [N.Normal]

/-- Conjugation of `G` on a normal subgroup `N`, as continuous automorphisms of `N` with the
subspace topology: `conjNormal g n = g * n * g⁻¹`. This lifts `MulAut.conjNormal` along `toMulAut`
(`toMulAut_conjNormal`). -/
def conjNormal : G →* ContinuousAut N where
  toFun g :=
    { MulAut.conjNormal g with
      continuous_toFun := continuous_induced_rng.mpr <|
        ((continuous_subtypeVal.const_mul g).mul_const g⁻¹).congr
          fun n ↦ (MulAut.conjNormal_apply g n).symm
      continuous_invFun := continuous_induced_rng.mpr <|
        ((continuous_subtypeVal.const_mul g⁻¹).mul_const g).congr
          fun n ↦ (MulAut.conjNormal_symm_apply g n).symm }
  map_one' := toMulAut_injective (map_one MulAut.conjNormal)
  map_mul' a b := toMulAut_injective (map_mul MulAut.conjNormal a b)

@[simp]
theorem conjNormal_apply (g : G) (n : N) : (conjNormal g n : G) = g * n * g⁻¹ :=
  MulAut.conjNormal_apply g n

@[simp]
theorem conjNormal_symm_apply (g : G) (n : N) : ((conjNormal g).symm n : G) = g⁻¹ * n * g :=
  MulAut.conjNormal_symm_apply g n

theorem conjNormal_inv_apply (g : G) (n : N) : ((conjNormal g)⁻¹ n : G) = g⁻¹ * n * g :=
  MulAut.conjNormal_symm_apply g n

@[simp]
theorem toMulAut_conjNormal (g : G) :
    toMulAut (conjNormal g : ContinuousAut N) = MulAut.conjNormal g :=
  (rfl)

/-- Conjugation by `g` on a normal subgroup is continuous, as the abstract automorphism
`MulAut.conjNormal g`. -/
theorem continuous_mulAut_conjNormal (g : G) : Continuous (MulAut.conjNormal g : MulAut N) := by
  rw [← toMulAut_conjNormal, coe_toMulAut]
  exact map_continuous _

/-- Conjugation by an element of `N` is the inner automorphism of `N` by that element. -/
@[simp]
theorem conjNormal_coe (n : N) : conjNormal (n : G) = conj n :=
  ContinuousMulEquiv.ext fun m ↦ Subtype.ext (by simp)

/-- The kernel of conjugation on a normal subgroup `N` is the centralizer of `N`. -/
theorem ker_conjNormal :
    (conjNormal : G →* ContinuousAut N).ker = Subgroup.centralizer (N : Set G) := by
  rw [← MonoidHom.ker_comp_of_injective _ _ toMulAut_injective,
    (MonoidHom.ext toMulAut_conjNormal : toMulAut.comp conjNormal = MulAut.conjNormal),
    MulAut.ker_conjNormal]

end Normal

section Normalizer

variable (H : Subgroup G)

/-- Conjugation on a subgroup `H` by the elements of its normalizer, as a homomorphism to the
continuous automorphisms of `H`. It sends `g` to `H.normalizerConj g`, and lifts
`Subgroup.normalizerMonoidHom` along `ContinuousAut.toMulAut`
(`Subgroup.toMulAut_normalizerConjHom`). -/
def _root_.Subgroup.normalizerConjHom : Subgroup.normalizer (H : Set G) →* ContinuousAut H where
  toFun := H.normalizerConj
  map_one' := by rw [Subgroup.normalizerConj_one, one_def]
  map_mul' a b := by rw [Subgroup.normalizerConj_mul, mul_def]

@[simp]
theorem _root_.Subgroup.normalizerConjHom_apply (g : Subgroup.normalizer (H : Set G)) :
    H.normalizerConjHom g = H.normalizerConj g :=
  (rfl)

theorem _root_.Subgroup.toMulAut_normalizerConjHom (g : Subgroup.normalizer (H : Set G)) :
    toMulAut (H.normalizerConjHom g) = H.normalizerMonoidHom g :=
  H.toMulEquiv_normalizerConj g

/-- Conjugation on `H` by an element of its normalizer that lies in `H` is the inner automorphism of
`H` by that element. -/
theorem _root_.Subgroup.normalizerConj_eq_conj {g : Subgroup.normalizer (H : Set G)}
    (hg : (g : G) ∈ H) : H.normalizerConj g = conj ⟨g, hg⟩ :=
  ContinuousMulEquiv.ext fun x ↦ Subtype.ext (by simp)

/-- Under the inclusion of a subgroup, iterates of conjugation by a normalizer element
agree with the iterates in the ambient group. -/
@[simp] theorem _root_.Subgroup.coe_iterate_normalizerConj_apply {H : Subgroup G}
    (s : Subgroup.normalizer (H : Set G))
    (n : ℕ) (v : H) : ((H.normalizerConj s)^[n] v : G) =
      (conj (s : G))^[n] v := by
  have h : Function.Semiconj (Subtype.val : H → G) (H.normalizerConj s)
      (conj (s : G)) := fun x ↦ by
    rw [Subgroup.coe_normalizerConj_apply, conj_apply, Subgroup.coe_inv]
  exact h.iterate_right n v

end Normalizer

end Group

end ContinuousAut

/-- The group of continuous outer automorphisms of `G`: continuous automorphisms modulo the inner
ones. -/
abbrev ContinuousOut (G : Type*) [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] :=
  ContinuousAut G ⧸ (ContinuousAut.conj : G →* ContinuousAut G).range

namespace ContinuousOut

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- The quotient map from continuous automorphisms to continuous outer automorphisms. -/
abbrev mk : ContinuousAut G →* ContinuousOut G :=
  QuotientGroup.mk' _

/-- Inner automorphisms have trivial outer class. -/
@[simp]
theorem mk_conj (g : G) : ((ContinuousAut.conj g : ContinuousAut G) : ContinuousOut G) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr ⟨g, rfl⟩

/-- The class of a continuous automorphism in `ContinuousOut G` is trivial exactly when its
underlying abstract automorphism is inner. -/
theorem mk_eq_one_iff {φ : ContinuousAut G} :
    mk φ = 1 ↔ ContinuousAut.toMulAut φ ∈ (MulAut.conj : G →* MulAut G).range := by
  rw [ContinuousAut.toMulAut_mem_range_conj_iff]
  exact QuotientGroup.eq_one_iff φ

/-- For commutative `G` every inner automorphism is trivial, so the continuous outer automorphism
group is the continuous automorphism group. -/
def mulEquivOfIsMulCommutative [IsMulCommutative G] : ContinuousOut G ≃* ContinuousAut G :=
  (QuotientGroup.quotientMulEquivOfEq
    (ContinuousAut.range_conj_eq_bot_iff.mpr inferInstance)).trans QuotientGroup.quotientBot

@[simp]
theorem mulEquivOfIsMulCommutative_mk [IsMulCommutative G] (φ : ContinuousAut G) :
    mulEquivOfIsMulCommutative (φ : ContinuousOut G) = φ := by
  rw [mulEquivOfIsMulCommutative, MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk,
    ← MulEquiv.eq_symm_apply, QuotientGroup.quotientBot_symm_apply]

@[simp]
theorem mulEquivOfIsMulCommutative_symm_apply [IsMulCommutative G] (φ : ContinuousAut G) :
    mulEquivOfIsMulCommutative.symm φ = (φ : ContinuousOut G) := by
  apply mulEquivOfIsMulCommutative.injective
  rw [MulEquiv.apply_symm_apply, mulEquivOfIsMulCommutative_mk]

end ContinuousOut

end TauCeti
