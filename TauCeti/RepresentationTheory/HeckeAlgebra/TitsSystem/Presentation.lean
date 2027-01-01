/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Hecke.StandardBasis
public import TauCeti.RepresentationTheory.HeckeAlgebra.TitsSystem.Basic
import TauCeti.GroupTheory.Coxeter.Hecke.GroupAlgebra
import TauCeti.GroupTheory.Coxeter.Matsumoto
import TauCeti.GroupTheory.Coxeter.StrongExchange

/-!
# The Iwahori–Matsumoto presentation of the Hecke algebra of a Tits system

Let `(B, N)` be a Tits system in a group `G` that commensurates `B`, with simple reflections `S` and
Weyl group `W`, and let `T_w` be the indicator function of the Bruhat cell of `w ∈ W`. This file
proves that, over every commutative semiring `A`, the Hecke algebra of `(G, B)` is presented by the
generators `T_s`, for `s ∈ S`, subject to

* the quadratic relations `T_s * T_s = (q_s - 1) T_s + q_s`, where `q_s = [B s B : B]`, and
* the braid relations of the Coxeter group `W`.

The presentation is stated as a universal property, `TauCeti.TitsSystem.heckeLift` together with
`TauCeti.TitsSystem.heckeHom_ext`. In this form the numbers `q_s` may be different, and they need
neither be invertible nor have square roots in `A`.

Now let `A` be a commutative ring. If all the `q_s` are equal in `A` to the square of a unit `v`,
then the algebra is the Iwahori–Hecke algebra `CoxeterMatrix.HeckeAlgebra` of `W` at the parameter
`v - v⁻¹`. If all of them are `1` in `A`, it is the group algebra of `W`.

For the universal property, a family `f_s` satisfying the relations defines a linear map that sends
`T_w` to the product of the `f_s` along a reduced expression of `w`, which is well defined by
Matsumoto's theorem. The multiplication rules for `T_s * T_w` show that this map is multiplicative.

## Main definitions

* `TauCeti.TitsSystem.heckeLift`: the homomorphism defined by a family satisfying the relations.
* `TauCeti.TitsSystem.heckeAlgebraEquiv`: the isomorphism with the Iwahori–Hecke algebra of the
  Weyl group, if the numbers `q_s` are equal to `v ^ 2` in `A`.
* `TauCeti.TitsSystem.heckeGroupAlgebraEquiv`: the isomorphism with the group algebra of the Weyl
  group, if the numbers `q_s` are equal to `1` in `A`.

## Main results

* `TauCeti.TitsSystem.heckeHom_ext`: a homomorphism is determined by the images of the `T_s`.
* `TauCeti.TitsSystem.heckeAlgebraEquiv_standardBasis` and
  `TauCeti.TitsSystem.heckeGroupAlgebraEquiv_heckeT`: both isomorphisms match the bases indexed by
  the Weyl group.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings of
  p-adic Chevalley groups*, Publ. Math. IHÉS 25 (1965), §3.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Chapter IV, §2, Exercises 22--24.
* The values along reduced words follow the construction of `CoxeterMatrix.HeckeAlgebra.Tw` in
  `TauCeti.GroupTheory.Coxeter.Hecke.Basic`, and the comparison of bases in
  `TauCeti.TitsSystem.heckeAlgebraEquiv` follows `CoxeterSystem.groupAlgebraEquiv` in
  `TauCeti.GroupTheory.Coxeter.Hecke.GroupAlgebra`.
-/

public section

noncomputable section

open CoxeterSystem

namespace TauCeti.TitsSystem

variable {G : Type*} [Group G] (T : TitsSystem G)
  [IsHeckeTriple (⊤ : Submonoid G) T.subgroupB T.subgroupB]

local prefix:100 "ℓ " => T.simpleGenerators.wordLength

section Lift

variable {T} {A : Type*} [CommSemiring A] {C : Type*} [Semiring C] [Algebra A C] {f : T.simple → C}
  (hself : ∀ s : T.simple,
    f s * f s = ((T.cellIndex s - 1 : ℕ) : A) • f s + algebraMap A C (T.cellIndex s : A))
  (hbraid : ∀ s t, ((braidWord T.coxeterMatrix s t).map f).prod =
    ((braidWord T.coxeterMatrix t s).map f).prod)

/-- The value of a family satisfying the braid relations along the reduced expressions of `w`. -/
private def reducedValue (w : T.WeylGroup) : C :=
  (existsUnique_reducedWordLift T.coxeterSystem f hbraid).exists.choose w

omit [IsHeckeTriple (⊤ : Submonoid G) T.subgroupB T.subgroupB] in
private theorem reducedValue_wordProd {ω : List T.simple} (hω : T.coxeterSystem.IsReduced ω) :
    reducedValue hbraid (T.coxeterSystem.wordProd ω) = (ω.map f).prod :=
  (existsUnique_reducedWordLift T.coxeterSystem f hbraid).exists.choose_spec ω hω

omit [IsHeckeTriple (⊤ : Submonoid G) T.subgroupB T.subgroupB] in
private theorem reducedValue_one : reducedValue hbraid (1 : T.WeylGroup) = 1 := by
  simpa using reducedValue_wordProd hbraid (ω := []) (by simp [CoxeterSystem.IsReduced])

omit [IsHeckeTriple (⊤ : Submonoid G) T.subgroupB T.subgroupB] in
private theorem reducedValue_simple (s : T.simple) :
    reducedValue hbraid (s : T.WeylGroup) = f s := by
  simpa using reducedValue_wordProd hbraid (ω := [s])
    (by simp [CoxeterSystem.IsReduced, s.property])

omit [IsHeckeTriple (⊤ : Submonoid G) T.subgroupB T.subgroupB] in
private theorem mul_reducedValue_of_lt {s : T.simple} {w : T.WeylGroup} (h : ℓ w < ℓ (s * w)) :
    f s * reducedValue hbraid w = reducedValue hbraid (s * w) := by
  obtain ⟨ω, hω, rfl⟩ := T.coxeterSystem.exists_isReduced w
  have hs : T.coxeterSystem.wordProd (s :: ω) = s * T.coxeterSystem.wordProd ω := by
    rw [CoxeterSystem.wordProd_cons, coxeterSystem_simple]
  have hred : T.coxeterSystem.IsReduced (s :: ω) :=
    T.coxeterSystem.isReduced_cons_of_not_isLeftDescent
      (by simpa only [CoxeterSystem.IsLeftDescent, coxeterSystem_simple, coxeterSystem_length,
        not_lt] using h.le) hω rfl
  rw [← hs, reducedValue_wordProd hbraid hred, reducedValue_wordProd hbraid hω, List.map_cons,
    List.prod_cons]

/-- The linear map with `T_w ↦ f_(s₁) * ⋯ * f_(sₖ)` for a reduced expression `w = s₁ ⋯ sₖ`. -/
private def liftLinear : T.subgroupB.HeckeFunctionAlgebra A →ₗ[A] C :=
  (T.heckeBasis A).constr A (reducedValue hbraid)

private theorem liftLinear_heckeT (w : T.WeylGroup) :
    liftLinear (A := A) hbraid (T.heckeT A w) = reducedValue hbraid w := by
  rw [← heckeBasis_apply, liftLinear, Module.Basis.constr_basis]

include hself in
private theorem liftLinear_simple_mul (s : T.simple) (x : T.subgroupB.HeckeFunctionAlgebra A) :
    liftLinear hbraid (T.heckeT A s * x) = f s * liftLinear hbraid x := by
  suffices h : liftLinear hbraid ∘ₗ LinearMap.mulLeft A (T.heckeT A s) =
      LinearMap.mulLeft A (f s) ∘ₗ liftLinear hbraid from LinearMap.congr_fun h x
  refine (T.heckeBasis A).ext fun w ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, heckeBasis_apply]
  rcases (T.wordLength_simple_mul_ne s.property w).lt_or_gt with h | h
  · have hw : f s * reducedValue hbraid (s * w) = reducedValue hbraid w := by
      rw [mul_reducedValue_of_lt hbraid (by rwa [T.simple_mul_simple_cancel_left s.property]),
        T.simple_mul_simple_cancel_left s.property]
    rw [heckeT_simple_mul_of_gt A s.property h]
    simp only [map_add, map_smul, liftLinear_heckeT]
    rw [← hw, ← mul_assoc, hself, add_mul, smul_mul_assoc, hw, ← Algebra.smul_def]
  · rw [heckeT_simple_mul_of_lt A s.property h, liftLinear_heckeT, liftLinear_heckeT,
      mul_reducedValue_of_lt hbraid h]

include hself in
private theorem liftLinear_mul (x y : T.subgroupB.HeckeFunctionAlgebra A) :
    liftLinear hbraid (x * y) = liftLinear hbraid x * liftLinear hbraid y := by
  have key (ω : List T.simple) :
      liftLinear hbraid ((ω.map fun s : T.simple ↦ T.heckeT A s).prod * y) =
        (ω.map f).prod * liftLinear hbraid y := by
    induction ω with
    | nil => simp
    | cons s ω ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, mul_assoc, mul_assoc,
        liftLinear_simple_mul hself hbraid, ih]
  suffices h : liftLinear hbraid ∘ₗ LinearMap.mulRight A y =
      LinearMap.mulRight A (liftLinear hbraid y) ∘ₗ liftLinear hbraid from LinearMap.congr_fun h x
  refine (T.heckeBasis A).ext fun w ↦ ?_
  obtain ⟨ω, hω, rfl⟩ := T.coxeterSystem.exists_isReduced w
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, heckeBasis_apply, liftLinear_heckeT]
  rw [T.heckeT_wordProd A hω, key, reducedValue_wordProd hbraid hω]

/-- **The universal property of the Hecke algebra of a Tits system.** A family `f`, indexed by the
simple reflections, in an algebra over a commutative semiring `A` that satisfies the quadratic
relations with the parameters `q_s = [B s B : B]` and the braid relations of the Weyl group defines
a homomorphism of algebras with `T_s ↦ f s`. The coefficient `q_s - 1` in the quadratic relation is
a natural number. Over a ring it is the difference of `q_s` and `1`, by `Nat.cast_pred`. -/
def heckeLift : T.subgroupB.HeckeFunctionAlgebra A →ₐ[A] C :=
  .ofLinearMap (liftLinear hbraid)
    (by rw [← T.heckeT_one A, liftLinear_heckeT, reducedValue_one])
    (liftLinear_mul hself hbraid)

/-- The homomorphism `TauCeti.TitsSystem.heckeLift` sends `T_s` to the prescribed value. -/
@[simp]
theorem heckeLift_simple (s : T.simple) : heckeLift hself hbraid (T.heckeT A s) = f s :=
  (liftLinear_heckeT hbraid _).trans (reducedValue_simple hbraid s)

end Lift

variable {T} in
/-- Two algebra homomorphisms agreeing on the `T_s` for the simple reflections `s` are equal. -/
@[ext high]
theorem heckeHom_ext {A : Type*} [CommSemiring A] {C : Type*} [Semiring C] [Algebra A C]
    {φ ψ : T.subgroupB.HeckeFunctionAlgebra A →ₐ[A] C}
    (h : ∀ s : T.simple, φ (T.heckeT A s) = ψ (T.heckeT A s)) : φ = ψ := by
  refine AlgHom.toLinearMap_injective ((T.heckeBasis A).ext fun w ↦ ?_)
  obtain ⟨ω, hω, rfl⟩ := T.coxeterSystem.exists_isReduced w
  simp only [AlgHom.toLinearMap_apply, heckeBasis_apply, T.heckeT_wordProd A hω, map_list_prod,
    List.map_map]
  exact congrArg List.prod (List.map_congr_left fun s _ ↦ h s)

/-! ### Comparison with the generic Hecke algebra and the group algebra -/

variable {A : Type*} [CommRing A]

section Generic

variable (v : Aˣ) (hv : ∀ s ∈ T.simple, (T.cellIndex s : A) = (v : A) ^ 2)

/-- The homomorphism sending the standard generators of the Iwahori–Hecke algebra to the `T_s`. -/
private def ofCoxeterHecke : T.coxeterMatrix.HeckeAlgebra ((v : A) - ↑v⁻¹) →ₐ[A]
    T.subgroupB.HeckeFunctionAlgebra A :=
  CoxeterMatrix.HeckeAlgebra.liftStandard v (fun s ↦ T.heckeT A s)
    (fun s ↦ hv s s.property ▸ T.heckeT_simple_sub_mul_add_one A s.property) (T.heckeT_braid A)

private theorem ofCoxeterHecke_standardBasis (w : T.WeylGroup) :
    T.ofCoxeterHecke v hv (CoxeterMatrix.HeckeAlgebra.standardBasis v T.coxeterSystem w) =
      T.heckeT A w := by
  obtain ⟨ω, hω, rfl⟩ := T.coxeterSystem.exists_isReduced w
  rw [CoxeterMatrix.HeckeAlgebra.standardBasis_wordProd v _ hω, map_list_prod, List.map_map,
    T.heckeT_wordProd A hω]
  exact congrArg List.prod (List.map_congr_left fun s _ ↦
    CoxeterMatrix.HeckeAlgebra.liftStandard_simple v _ _ _ _ s)

/-- **The Hecke algebra of a Tits system is the Iwahori–Hecke algebra of its Weyl group.** If the
numbers `q_s = [B s B : B]` are all equal in `A` to the square of a unit `v`, then the Hecke algebra
of `(G, B)` over `A` is isomorphic to the algebra `CoxeterMatrix.HeckeAlgebra` with the parameter
`v - v⁻¹`. The standard basis at `q = v ^ 2` corresponds to the indicator functions `T_w`. -/
def heckeAlgebraEquiv : T.coxeterMatrix.HeckeAlgebra ((v : A) - ↑v⁻¹) ≃ₐ[A]
    T.subgroupB.HeckeFunctionAlgebra A :=
  .ofBijective (T.ofCoxeterHecke v hv) <| by
    let b := CoxeterMatrix.HeckeAlgebra.standardBasis v T.coxeterSystem
    have h : (T.ofCoxeterHecke v hv).toLinearMap =
        (b.equiv (T.heckeBasis A) (Equiv.refl _)).toLinearMap :=
      b.ext fun w ↦ by simp [b, ofCoxeterHecke_standardBasis]
    have h' : ⇑(T.ofCoxeterHecke v hv) = b.equiv (T.heckeBasis A) (Equiv.refl _) :=
      congrArg DFunLike.coe h
    rw [h']
    exact LinearEquiv.bijective _

/-- The standard basis vector at `w` corresponds to the indicator function `T_w`. -/
@[simp]
theorem heckeAlgebraEquiv_standardBasis (w : T.WeylGroup) :
    T.heckeAlgebraEquiv v hv (CoxeterMatrix.HeckeAlgebra.standardBasis v T.coxeterSystem w) =
      T.heckeT A w :=
  T.ofCoxeterHecke_standardBasis v hv w

/-- The indicator function `T_w` corresponds to the standard basis vector at `w`. -/
@[simp]
theorem heckeAlgebraEquiv_symm_heckeT (w : T.WeylGroup) :
    (T.heckeAlgebraEquiv v hv).symm (T.heckeT A w) =
      CoxeterMatrix.HeckeAlgebra.standardBasis v T.coxeterSystem w := by
  rw [AlgEquiv.symm_apply_eq, heckeAlgebraEquiv_standardBasis]

end Generic

section GroupAlgebra

variable (hq : ∀ s ∈ T.simple, (T.cellIndex s : A) = 1)

/-- **Specialization at `q = 1`.** If the numbers `q_s = [B s B : B]` are all equal to `1` in `A`,
then the Hecke algebra of `(G, B)` over `A` is the group algebra of the Weyl group. -/
def heckeGroupAlgebraEquiv :
    T.subgroupB.HeckeFunctionAlgebra A ≃ₐ[A] MonoidAlgebra A T.WeylGroup :=
  (T.heckeAlgebraEquiv (1 : Aˣ) (by simpa using hq)).symm.trans
    (T.coxeterSystem.groupAlgebraEquiv (by simp))

/-- At `q = 1` the indicator function `T_w` corresponds to the group element `w`. -/
@[simp]
theorem heckeGroupAlgebraEquiv_heckeT (w : T.WeylGroup) :
    T.heckeGroupAlgebraEquiv hq (T.heckeT A w) = MonoidAlgebra.single w 1 := by
  rw [heckeGroupAlgebraEquiv, AlgEquiv.trans_apply, heckeAlgebraEquiv_symm_heckeT,
    CoxeterMatrix.HeckeAlgebra.standardBasis_apply, one_pow, one_smul,
    CoxeterSystem.groupAlgebraEquiv_Tw]

/-- At `q = 1` the group element `w` corresponds to the indicator function `T_w`. -/
@[simp]
theorem heckeGroupAlgebraEquiv_symm_single (w : T.WeylGroup) :
    (T.heckeGroupAlgebraEquiv hq).symm (MonoidAlgebra.single w 1) = T.heckeT A w := by
  rw [AlgEquiv.symm_apply_eq, heckeGroupAlgebraEquiv_heckeT]

end GroupAlgebra

end TauCeti.TitsSystem
