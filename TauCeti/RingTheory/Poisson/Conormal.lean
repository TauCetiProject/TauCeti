/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Cotangent
public import TauCeti.RingTheory.Poisson.Cotangent
import TauCeti.Algebra.LieRinehartAlgebra.Hom
import TauCeti.Algebra.Module.Torsion.QuotientLinearMap
import TauCeti.LinearAlgebra.Quotient.Lift
import TauCeti.RingTheory.Derivation.Ideal

/-!
# The conormal Lie–Rinehart algebra of a coisotropic ideal

Let `π` be a Poisson bracket on a commutative `R`-algebra `A`, and let `I` be an ideal with
`{I, I} ⊆ I`. Such an ideal is called coisotropic; it is the ideal of a coisotropic subspace. The
bracket of `A` need not descend to `A ⧸ I`, but it induces a Lie bracket on the conormal module
`I ⧸ I ^ 2`,

`⁅[a], [b]⁆ = [{a, b}]`,

and an action of `I ⧸ I ^ 2` on `A ⧸ I` by the derivations `[c] ↦ [{a, c}]`. With these,
`I ⧸ I ^ 2` is a Lie–Rinehart algebra over `(R, A ⧸ I)`. It is the algebraic version of the conormal
Lie algebroid of a coisotropic submanifold of a Poisson manifold.

The differentials of `A ⧸ I` are a quotient of `Ω[A⁄R]`, on which `I` acts through the Koszul
bracket with `da`, `a ∈ I`. This induces the action of the conormal Lie–Rinehart algebra on
`Ω[A ⧸ I⁄R]` by Lie derivatives.

## Main definitions

* `TauCeti.PoissonBracket.Conormal`: the module `I ⧸ I ^ 2` with the instances `LieRing`,
  `LieAlgebra`, `LieRingModule`, `LieRinehartRing` and `LieRinehartAlgebra` given by `π`. The class
  of an element of `I` is `TauCeti.PoissonBracket.toConormal`.
* `TauCeti.PoissonBracket.conormalEquivCotangent`: the identification of the underlying module with
  `Ideal.Cotangent`.
* `TauCeti.PoissonBracket.IsPoissonHom.conormalMap`: the morphism of Lie–Rinehart algebras induced
  by a Poisson homomorphism.

## Main results

* `TauCeti.PoissonBracket.toConormal_lie_toConormal`, `TauCeti.PoissonBracket.toConormal_lie_mk`:
  the bracket and the action on classes.
* `TauCeti.PoissonBracket.mapSemilinear_koszulBracket_D_left`: the projection `Ω[A⁄R] → Ω[A ⧸ I⁄R]`
  carries the bracket with `da` to the Lie derivative along the anchor of `[a]`.
* `TauCeti.PoissonBracket.IsPoissonHom.conormalMap_id_apply`,
  `TauCeti.PoissonBracket.IsPoissonHom.conormalMap_comp_apply`: the induced morphisms are compatible
  with identities and composition.

## References

* A. Weinstein, *Coisotropic calculus and Poisson groupoids*, J. Math. Soc. Japan 40 (1988),
  705–727, for coisotropic submanifolds and their conormal bundles.
* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §4.4, for the conormal algebroid of a coisotropic subscheme.
-/

public section

open KaehlerDifferential

/-! ### The conormal Lie–Rinehart algebra -/

namespace TauCeti.PoissonBracket

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

section Conormal

variable (π : PoissonBracket R A) {I : Ideal A} (hI : ∀ a ∈ I, ∀ b ∈ I, π a b ∈ I)

/-- The **conormal Lie–Rinehart algebra** of an ideal `I` with `{I, I} ⊆ I`: the module `I ⧸ I ^ 2`
over `A ⧸ I`, with the bracket `⁅[a], [b]⁆ = [{a, b}]` and the action `⁅[a], [c]⁆ = [{a, c}]` on
`A ⧸ I`. It is a type synonym, since the bracket depends on `π`. -/
def Conormal (_π : PoissonBracket R A) {I : Ideal A} (_hI : ∀ a ∈ I, ∀ b ∈ I, _π a b ∈ I) :
    Type _ := I.Cotangent

noncomputable instance : AddCommGroup (π.Conormal hI) := inferInstanceAs (AddCommGroup I.Cotangent)

noncomputable instance {S : Type*} [CommSemiring S] [Algebra S A] : Module S (π.Conormal hI) :=
  inferInstanceAs (Module S I.Cotangent)

noncomputable instance : Module (A ⧸ I) (π.Conormal hI) :=
  inferInstanceAs (Module (A ⧸ I) I.Cotangent)

instance {S S' : Type*} [CommSemiring S] [CommSemiring S'] [Algebra S A] [Algebra S' A]
    [Algebra S S'] [IsScalarTower S S' A] : IsScalarTower S S' (π.Conormal hI) :=
  inferInstanceAs (IsScalarTower S S' I.Cotangent)

instance : IsScalarTower A (A ⧸ I) (π.Conormal hI) :=
  inferInstanceAs (IsScalarTower A (A ⧸ I) I.Cotangent)

instance : IsScalarTower R (A ⧸ I) (π.Conormal hI) := .of_algebraMap_smul fun r x ↦ by
  rw [IsScalarTower.algebraMap_apply R A (A ⧸ I), algebraMap_smul, algebraMap_smul]

/-- The class in the conormal Lie–Rinehart algebra of an element of the ideal. -/
noncomputable def toConormal : I →ₗ[A] π.Conormal hI := I.toCotangent

theorem toConormal_surjective : Function.Surjective (π.toConormal hI) := I.toCotangent_surjective

/-- Two elements of the ideal have the same class exactly when they differ by an element of
`I ^ 2`. -/
theorem toConormal_eq_iff {a b : I} :
    π.toConormal hI a = π.toConormal hI b ↔ (a - b : A) ∈ I ^ 2 := I.toCotangent_eq

/-- The class of an element of the ideal is zero exactly when it lies in `I ^ 2`. -/
theorem toConormal_eq_zero_iff {a : I} : π.toConormal hI a = 0 ↔ (a : A) ∈ I ^ 2 :=
  I.toCotangent_eq_zero a

/-- The module underlying the conormal Lie–Rinehart algebra is the cotangent module `I ⧸ I ^ 2` of
the ideal. -/
noncomputable def conormalEquivCotangent : π.Conormal hI ≃ₗ[A ⧸ I] I.Cotangent :=
  .refl _ _

/-- The identification with the cotangent module preserves classes. -/
@[simp]
theorem conormalEquivCotangent_toConormal (a : I) :
    π.conormalEquivCotangent hI (π.toConormal hI a) = I.toCotangent a := (rfl)

/-- The inverse of the identification with the cotangent module preserves classes. -/
@[simp]
theorem conormalEquivCotangent_symm_toCotangent (a : I) :
    (π.conormalEquivCotangent hI).symm (I.toCotangent a) = π.toConormal hI a := (rfl)

/-- The bracket of `I`, on classes modulo `I ^ 2`, as a bilinear map. -/
private noncomputable def conormalBracket :
    π.Conormal hI →ₗ[R] π.Conormal hI →ₗ[R] π.Conormal hI :=
  .liftOfSurjective₂ ((π.toConormal hI).restrictScalars R) (π.toConormal_surjective hI)
    ((π.toConormal hI).restrictScalars R) (π.toConormal_surjective hI)
    ((LinearMap.mk₂ R (fun a b : I ↦ (⟨π a b, hI a a.property b b.property⟩ : I))
      (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))
      (fun _ _ _ ↦ Subtype.ext (by simp)) fun _ _ _ ↦ Subtype.ext (by simp)).compr₂
        ((π.toConormal hI).restrictScalars R))
    (fun a ha ↦ LinearMap.ext fun b ↦ (π.toConormal_eq_zero_iff hI).2 <| by
      simpa [← π.apply_skew (a : A) b] using (π b).apply_mem_pow_of_forall_mem (hI b b.property)
        ((π.toConormal_eq_zero_iff hI).1 ha))
    fun b hb ↦ LinearMap.ext fun a ↦ (π.toConormal_eq_zero_iff hI).2 <|
      (π a).apply_mem_pow_of_forall_mem (hI a a.property) ((π.toConormal_eq_zero_iff hI).1 hb)

/-- The Hamiltonian derivations of the elements of `I`, on classes modulo `I`, as a bilinear map. -/
private noncomputable def conormalAction : π.Conormal hI →ₗ[R] A ⧸ I →ₗ[R] A ⧸ I :=
  .liftOfSurjective₂ ((π.toConormal hI).restrictScalars R) (π.toConormal_surjective hI)
    (Ideal.Quotient.mkₐ R I).toLinearMap Ideal.Quotient.mk_surjective
    (.mk₂ R (fun a c ↦ Ideal.Quotient.mkₐ R I (π a c)) (by simp) (by simp) (by simp) (by simp))
    (fun a ha ↦ LinearMap.ext fun c ↦ Ideal.Quotient.eq_zero_iff_mem.2 <| by
      rw [← π.apply_skew, neg_mem_iff]
      exact (π c).apply_mem_of_mem_sq ((π.toConormal_eq_zero_iff hI).1 ha))
    fun c hc ↦ LinearMap.ext fun a ↦ Ideal.Quotient.eq_zero_iff_mem.2 <|
      hI a a.property c (Ideal.Quotient.eq_zero_iff_mem.1 hc)

@[no_expose]
noncomputable instance : Bracket (π.Conormal hI) (π.Conormal hI) :=
  ⟨fun x y ↦ conormalBracket π hI x y⟩

private theorem lie_eq_conormalBracket (x y : π.Conormal hI) :
    ⁅x, y⁆ = conormalBracket π hI x y := (rfl)

/-- The bracket of two classes is the class of the bracket. -/
@[simp]
theorem toConormal_lie_toConormal (a b : I) :
    ⁅π.toConormal hI a, π.toConormal hI b⁆ =
      π.toConormal hI ⟨π a b, hI a a.property b b.property⟩ :=
  LinearMap.liftOfSurjective₂_apply _ _ _ _ _ _ _ a b

noncomputable instance : LieRing (π.Conormal hI) where
  add_lie x y z := by simp only [lie_eq_conormalBracket, map_add, LinearMap.add_apply]
  lie_add x y z := by simp only [lie_eq_conormalBracket, map_add]
  lie_self := (π.toConormal_surjective hI).forall.2 fun a ↦ by
    simp [toConormal_eq_zero_iff]
  leibniz_lie := (π.toConormal_surjective hI).forall₃.2 fun a b c ↦ by
    simp only [← map_add, toConormal_lie_toConormal]
    exact congrArg _ (Subtype.ext (by simp [π.map_apply, Derivation.commutator_apply]))

/-- The conormal Lie–Rinehart algebra acts on `A ⧸ I` through the Hamiltonian derivations. -/
@[no_expose]
noncomputable instance : Bracket (π.Conormal hI) (A ⧸ I) := ⟨fun x c ↦ conormalAction π hI x c⟩

private theorem lie_eq_conormalAction (x : π.Conormal hI) (c : A ⧸ I) :
    ⁅x, c⁆ = conormalAction π hI x c := (rfl)

/-- The class of `a` acts on `A ⧸ I` by the Hamiltonian derivation `{a, ·}`. -/
@[simp]
theorem toConormal_lie_mk (a : I) (c : A) :
    ⁅π.toConormal hI a, Ideal.Quotient.mk I c⁆ = Ideal.Quotient.mk I (π a c) :=
  LinearMap.liftOfSurjective₂_apply _ _ _ _ _ _ _ a c

noncomputable instance : LieRingModule (π.Conormal hI) (A ⧸ I) where
  add_lie x y c := by simp only [lie_eq_conormalAction, map_add, LinearMap.add_apply]
  lie_add x c d := by simp only [lie_eq_conormalAction, map_add]
  leibniz_lie := (π.toConormal_surjective hI).forall₂.2 fun a b ↦
    Ideal.Quotient.mk_surjective.forall.2 fun c ↦ by
      simp [π.map_apply, Derivation.commutator_apply]

instance : LieRinehartRing (A ⧸ I) (π.Conormal hI) where
  lie_smul_eq_mul' := Ideal.Quotient.mk_surjective.forall₂.2 fun c d ↦
    (π.toConormal_surjective hI).forall.2 fun a ↦ by
      rw [quotient_mk_smul_of_isScalarTower, ← map_smul, toConormal_lie_mk, toConormal_lie_mk,
        ← map_mul, Ideal.Quotient.eq, SetLike.val_smul, smul_eq_mul, mul_apply, add_sub_cancel_left]
      exact I.mul_mem_right _ a.property
  leibniz_mul_right' := (π.toConormal_surjective hI).forall.2 fun a ↦
    Ideal.Quotient.mk_surjective.forall₂.2 fun c d ↦ by
      simp only [← map_mul, toConormal_lie_mk, smul_eq_mul, Derivation.leibniz, map_add,
        mul_comm d]
  leibniz_smul_right' := (π.toConormal_surjective hI).forall₂.2 fun a b ↦
    Ideal.Quotient.mk_surjective.forall.2 fun c ↦ by
      simp only [quotient_mk_smul_of_isScalarTower, ← map_smul, toConormal_lie_toConormal,
        toConormal_lie_mk, ← map_add]
      exact congrArg _ (Subtype.ext (by simp [mul_comm]))

noncomputable instance : LieAlgebra R (π.Conormal hI) where
  lie_smul r x y := by simp only [lie_eq_conormalBracket, map_smul]

instance : LieRinehartAlgebra R (A ⧸ I) (π.Conormal hI) where
  smul_lie r x c := by simp only [lie_eq_conormalAction, map_smul, LinearMap.smul_apply]
  lie_smul r x c := by simp only [lie_eq_conormalAction, map_smul]

/-- **The action on differentials is induced by the Koszul bracket**: the projection
`Ω[A⁄R] → Ω[A ⧸ I⁄R]` carries `ω ↦ [da, ω]`, for `a ∈ I`, to the action of the class of `a`. -/
theorem mapSemilinear_koszulBracket_D_left (a : I) (ω : Ω[A⁄R]) :
    mapSemilinear (Ideal.Quotient.mkₐ R I) (π.koszulBracket (D R A a) ω) =
      LieRinehartAlgebra.kaehlerLieDeriv R (A ⧸ I) (π.Conormal hI) (π.toConormal hI a)
        (mapSemilinear (Ideal.Quotient.mkₐ R I) ω) := by
  rw [koszulBracket_D_left, LieRinehartAlgebra.kaehlerLieDeriv_apply]
  exact Derivation.mapSemilinear_kaehlerLieDeriv _ _ _ (fun c ↦ by simp) ω

variable {π hI} in
/-- Two morphisms from the conormal Lie–Rinehart algebra over the same homomorphism of algebras
agree when they agree on the classes of the elements of the ideal. -/
@[ext high]
theorem Conormal.hom_ext {σ : A ⧸ I →ₐ[R] B} {L : Type*} [LieRing L] [LieAlgebra R L] [Module B L]
    [LieRingModule L B] {f g : LieRinehartAlgebra.Hom σ (π.Conormal hI) L}
    (h : ∀ a, f (π.toConormal hI a) = g (π.toConormal hI a)) : f = g :=
  LieRinehartAlgebra.Hom.ext <| (π.toConormal_surjective hI).forall.2 h

end Conormal

/-! ### Functoriality -/

namespace IsPoissonHom

variable {π : PoissonBracket R A} {ρ : PoissonBracket R B} {f : A →ₐ[R] B} {I : Ideal A}
  {J : Ideal B} (hI : ∀ a ∈ I, ∀ b ∈ I, π a b ∈ I) (hJ : ∀ a ∈ J, ∀ b ∈ J, ρ a b ∈ J)

/-- The linear map underlying `conormalMap`. -/
private noncomputable def conormalLinearMap (hIJ : I ≤ J.comap f) :
    π.Conormal hI →ₗ[R] ρ.Conormal hJ := I.mapCotangent J f hIJ

private theorem conormalLinearMap_toConormal (hIJ : I ≤ J.comap f) (a : I) :
    conormalLinearMap hI hJ hIJ (π.toConormal hI a) =
      ρ.toConormal hJ ⟨f a, hIJ a.property⟩ :=
  I.mapCotangent_toCotangent J f hIJ a

/-- **Functoriality of the conormal Lie–Rinehart algebra**: a Poisson homomorphism `f` with
`f(I) ⊆ J` induces the morphism `[a] ↦ [f a]` of Lie–Rinehart algebras over `A ⧸ I → B ⧸ J`. -/
noncomputable def conormalMap (hf : IsPoissonHom π ρ f) (hIJ : I ≤ J.comap f) :
    LieRinehartAlgebra.Hom (Ideal.quotientMapₐ J f hIJ) (π.Conormal hI) (ρ.Conormal hJ) where
  toFun := conormalLinearMap hI hJ hIJ
  map_add' := map_add _
  map_smul' := map_smul _
  map_lie' {x y} := by
    obtain ⟨a, rfl⟩ := π.toConormal_surjective hI x
    obtain ⟨b, rfl⟩ := π.toConormal_surjective hI y
    simp [conormalLinearMap_toConormal, hf.map_apply]
  map_smul_apply' := Ideal.Quotient.mk_surjective.forall.2 fun c ↦
    (π.toConormal_surjective hI).forall.2 fun a ↦ by
      simp only [quotient_mk_smul_of_isScalarTower, ← map_smul, LieHom.coe_mk,
        conormalLinearMap_toConormal, Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk]
      exact congrArg _ (Subtype.ext (by simp))
  apply_lie' := Ideal.Quotient.mk_surjective.forall.2 fun c ↦
    (π.toConormal_surjective hI).forall.2 fun a ↦ by
      simp [LieHom.coe_mk, conormalLinearMap_toConormal, hf.map_apply]

/-- The induced morphism sends the class of `a` to the class of `f a`. -/
@[simp]
theorem conormalMap_toConormal (hf : IsPoissonHom π ρ f) (hIJ : I ≤ J.comap f) (a : I) :
    hf.conormalMap hI hJ hIJ (π.toConormal hI a) = ρ.toConormal hJ ⟨f a, hIJ a.property⟩ :=
  conormalLinearMap_toConormal hI hJ hIJ a

/-- The identity induces the identity. -/
@[simp]
theorem conormalMap_id_apply (hII : I ≤ I.comap (AlgHom.id R A)) (x : π.Conormal hI) :
    (IsPoissonHom.id π).conormalMap hI hI hII x = x := by
  obtain ⟨a, rfl⟩ := π.toConormal_surjective hI x
  simp

/-- The morphism induced by a composite is the composite of the induced morphisms. -/
theorem conormalMap_comp_apply {C : Type*} [CommRing C] [Algebra R C] {σ : PoissonBracket R C}
    {g : B →ₐ[R] C} {K : Ideal C} (hK : ∀ a ∈ K, ∀ b ∈ K, σ a b ∈ K) (hg : IsPoissonHom ρ σ g)
    (hf : IsPoissonHom π ρ f) (hJK : J ≤ K.comap g) (hIJ : I ≤ J.comap f)
    (hIK : I ≤ K.comap (g.comp f)) (x : π.Conormal hI) :
    (hg.comp hf).conormalMap hI hK hIK x =
      hg.conormalMap hJ hK hJK (hf.conormalMap hI hJ hIJ x) := by
  obtain ⟨a, rfl⟩ := π.toConormal_surjective hI x
  simp

end IsPoissonHom

end TauCeti.PoissonBracket
