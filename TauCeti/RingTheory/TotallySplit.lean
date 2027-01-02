/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.TensorProduct.Pi
public import Mathlib.RingTheory.TotallySplit
public import TauCeti.Algebra.GroupAction.AlgHom
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import TauCeti.Algebra.Algebra.Pi
import TauCeti.Algebra.Algebra.Tower
import TauCeti.RingTheory.Idempotents.Connected.Pi
import TauCeti.RingTheory.NormTrace.Pi
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Finite algebras over a field with many characters are totally split

A finite-dimensional commutative algebra `A` over a field `K` has at most `finrank K A` characters
`A →ₐ[K] K` (Mathlib's `card_algHom_le_finrank`). When it has that many, evaluation at the
characters identifies `A` with the algebra of `K`-valued functions on them
(`TauCeti.AlgHom.pi_id_bijective_of_finrank_le_card`), so `A` is totally split
(`Algebra.IsFiniteSplit`), and in particular étale over `K`. Conversely, a totally split algebra
has exactly `finrank K A` characters (`Algebra.IsFiniteSplit.card_algHom_eq_finrank`) and is the
algebra of functions on them (`Algebra.IsFiniteSplit.pi_id_bijective`); this holds over every
commutative ring `K` with preconnected prime spectrum.

More generally, let `K` be a commutative semiring and let `Ω` be a commutative `K`-algebra such that
the prime spectrum of `Ω` is preconnected, for instance a field, a domain or a local ring. If `Ω`
splits a commutative `K`-algebra `A`, meaning that `Ω ⊗[K] A` is totally split, evaluation
identifies this tensor product with the algebra of `Ω`-valued functions on the points `A →ₐ[K] Ω`
(`tensorProductEquivPi`). After extending scalars to any `Ω`-algebra `T`, evaluation sends `t ⊗ a`
to the function `φ ↦ t * algebraMap Ω T (φ a)` (`tensorProductEquivPiBaseChange`). The corresponding
decomposition of algebra maps into `A ⊗[K] T` is `algHomTensorProductEquivPi`, with its evaluation
and scalar-action laws. These constructions supply the splittings used in Galois descent for finite
étale algebras and in the splitting of Weil restrictions.

After base change to a field `Ω` splitting its minimal polynomials, a finite separable extension
`E/F` becomes the product of copies of `Ω` indexed by the `F`-algebra embeddings of `E` into `Ω`.

Geometrically: a finite scheme over a field with as many rational points as its degree is a
disjoint union of copies of the base. This is the criterion used to show that the `n`-torsion of an
elliptic curve over a separably closed field in which `n` is invertible is étale.

## Main results

* `Algebra.IsFiniteSplit.of_finrank_le_card_algHom`: a finite-dimensional commutative algebra over
  a field with at least `finrank K A` characters is totally split.
* `Algebra.IsFiniteSplit.of_injective`: over a field, a subalgebra of a totally split algebra is
  totally split.
* `Algebra.IsFiniteSplit.card_algHom_eq_finrank`: a totally split algebra over a ring with
  preconnected spectrum has exactly `finrank K A` characters.
* `Algebra.IsFiniteSplit.pi_id_bijective`: evaluation at all characters identifies a totally split
  algebra over a ring with preconnected spectrum with the algebra of functions on its characters.
* `AlgHom.exists_eq_ofId_comp_of_isFiniteSplit`: every `R`-algebra map from a totally split
  `R`-algebra into a domain, for instance a field, factors through one of its `R`-points.
* `Algebra.IsFiniteSplit.surjective_algebraMap_of_isDomain`: the structure map onto a totally
  split algebra that is a domain is surjective.
* `TauCeti.Algebra.IsFiniteSplit.finite_algHom`: the original algebra has finitely many
  `Ω`-points, and `TauCeti.Algebra.IsFiniteSplit.natCard_algHom_eq_finrank`: if it is free, their
  number is its rank.
* `TauCeti.Algebra.IsFiniteSplit.tensorProductEquivPi`: the splitting over a ring `Ω` with
  preconnected spectrum, indexed by the `Ω`-points of the original algebra.
* `TauCeti.Algebra.IsFiniteSplit.exists_linearEquiv_pi_algHom`: over `Ω`, a finite free module over
  the original algebra becomes a product over the `Ω`-points, on which the algebra acts through
  these points.
* `TauCeti.Algebra.IsFiniteSplit.isFiniteSplit_tensorProduct_of_splits`: the base change of a
  finite separable extension to a field splitting its minimal polynomials is totally split.
* `TauCeti.Algebra.IsFiniteSplit.isFiniteSplit_tensorProduct_of_isSepClosed`: the same over a
  separably closed field, as an instance.
* `TauCeti.Algebra.IsFiniteSplit.norm_eq_prod_algHom`: after extending scalars, the norm is the
  product of the evaluations at the `Ω`-points.
* `TauCeti.Algebra.IsFiniteSplit.tensorProductEquivPiOfSplits`: the resulting product decomposition
  of `E ⊗[F] Ω` indexed by the embeddings of `E` into `Ω`.
* `TauCeti.Algebra.IsFiniteSplit.tensorProductEquivPiBaseChange`: the same splitting after
  extending scalars to an `Ω`-algebra.
* `TauCeti.Algebra.IsFiniteSplit.tensorProductEquivPiBaseChange_self`: extending from `Ω` to itself
  recovers the original splitting.
* `TauCeti.Algebra.IsFiniteSplit.map_tensorProductEquivPiBaseChange_symm_single_one`: transport
  of coordinate idempotents under scalar maps and automorphisms of the original algebra.
* `TauCeti.Algebra.IsFiniteSplit.tensorProductEquivPi_map`: the scalar action on the splitting.
* `TauCeti.Algebra.IsFiniteSplit.algHomTensorProductEquivPi_lTensor`: equivariance of the map
  decomposition.
* `TauCeti.Algebra.IsFiniteSplit.algHomTensorProductEquivPi`: the corresponding decomposition
  of maps into the base-changed algebra.
-/

public section

/-- **A finite algebra over a field with as many characters as its dimension is totally split.**
If a finite-dimensional commutative algebra `A` over a field `K` has at least `finrank K A`
characters `A →ₐ[K] K`, then `A` is isomorphic to a finite product of copies of `K`; in
particular it is étale over `K`. -/
theorem Algebra.IsFiniteSplit.of_finrank_le_card_algHom {K A : Type*} [Field K] [CommRing A]
    [Algebra K A] [Module.Finite K A] (h : Module.finrank K A ≤ Nat.card (A →ₐ[K] K)) :
    Algebra.IsFiniteSplit K A := by
  have := Finite.algHom K A K
  exact .of_algEquiv
    (AlgEquiv.ofBijective _ (TauCeti.AlgHom.pi_id_bijective_of_finrank_le_card h)).symm

/-- **A subalgebra of a totally split algebra over a field is totally split.** If `B` is isomorphic
to a finite product of copies of the field `K` and `g : A →ₐ[K] B` is injective, then `A` is
isomorphic to a finite product of copies of `K`: the characters of `B` separate the points
of `A`. -/
theorem Algebra.IsFiniteSplit.of_injective {K A B : Type*} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra.IsFiniteSplit K B] (g : A →ₐ[K] B)
    (hg : Function.Injective g) : Algebra.IsFiniteSplit K A := by
  obtain ⟨n, ⟨e⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun K B
  have : Module.Finite K A := .of_injective g.toLinearMap hg
  have := Fintype.ofFinite (A →ₐ[K] K)
  refine .of_finrank_le_card_algHom ?_
  rw [Nat.card_eq_fintype_card, ← Module.finrank_fintype_fun_eq_card K]
  refine LinearMap.finrank_le_finrank_of_injective
    (f := LinearMap.pi fun χ : A →ₐ[K] K ↦ χ.toLinearMap) fun x y hxy ↦ hg (e.injective ?_)
  ext i
  exact congr_fun hxy (((Pi.evalAlgHom K (fun _ ↦ K) i).comp e.toAlgHom).comp g)

/-- Over a nontrivial ring with preconnected spectrum, the characters of a totally split algebra are
its coordinates: they are indexed by the factors of a splitting `e`. -/
private theorem Algebra.IsFiniteSplit.exists_equiv_algHom (K A : Type*) [CommRing K]
    [Nontrivial K] [PreconnectedSpace (PrimeSpectrum K)] [CommRing A] [Algebra K A]
    [Algebra.IsFiniteSplit K A] :
    ∃ (n : ℕ) (e : A ≃ₐ[K] (Fin n → K)) (i : Fin n ≃ (A →ₐ[K] K)), ∀ j a, i j a = e a j := by
  have : ConnectedSpace (PrimeSpectrum K) := { toNonempty := inferInstance }
  obtain ⟨n, ⟨e⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun K A
  exact ⟨n, e, (Pi.evalAlgHomEquivOfConnected K (Fin n)).trans
    (e.symm.arrowCongr AlgEquiv.refl), fun j a ↦ by simp⟩

/-- **A totally split algebra has as many characters as its rank.** If the prime spectrum of `K` is
preconnected, for instance if `K` is a field or a domain, and `A` is isomorphic to a finite product
of copies of `K`, then `A` has exactly `finrank K A` characters `A →ₐ[K] K`. -/
theorem Algebra.IsFiniteSplit.card_algHom_eq_finrank {K A : Type*} [CommRing K]
    [PreconnectedSpace (PrimeSpectrum K)] [CommRing A] [Algebra K A] [Algebra.IsFiniteSplit K A] :
    Nat.card (A →ₐ[K] K) = Module.finrank K A := by
  rcases subsingleton_or_nontrivial K with hK | hK
  · have : Nonempty (A →ₐ[K] K) := (Algebra.IsFiniteSplit.nonempty_algEquiv_fun K A).elim
      fun _ ⟨e⟩ ↦ ⟨(default : (Fin _ → K) →ₐ[K] K).comp e.toAlgHom⟩
    have : Subsingleton (A →ₐ[K] K) := DFunLike.coe_injective.subsingleton
    rw [Nat.card_unique, Module.finrank_subsingleton]
  obtain ⟨n, e, i, -⟩ := Algebra.IsFiniteSplit.exists_equiv_algHom K A
  rw [← Nat.card_congr i, e.toLinearEquiv.finrank_eq]
  simp

/-- **A totally split algebra is the algebra of functions on its characters.** If the prime spectrum
of `K` is preconnected, for instance if `K` is a field or a domain, and `A` is isomorphic to a
finite product of copies of `K`, then evaluation at all characters `A →ₐ[K] K` is an isomorphism
from `A` onto the algebra of `K`-valued functions on them. -/
theorem Algebra.IsFiniteSplit.pi_id_bijective {K A : Type*} [CommRing K]
    [PreconnectedSpace (PrimeSpectrum K)] [CommRing A] [Algebra K A] [Algebra.IsFiniteSplit K A] :
    Function.Bijective (AlgHom.pi fun χ : A →ₐ[K] K ↦ χ) := by
  rcases subsingleton_or_nontrivial K with hK | hK
  · have := Module.subsingleton K A
    exact ⟨Function.injective_of_subsingleton _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  obtain ⟨n, e, i, hi⟩ := Algebra.IsFiniteSplit.exists_equiv_algHom K A
  -- The characters of `A` are the coordinates of `e`, so evaluation is `e` reindexed.
  refine (Function.Bijective.of_comp_iff' (i.arrowCongr (Equiv.refl K)).symm.bijective _).1 ?_
  convert e.bijective using 1
  ext a j
  simp [hi]

/-- **A map from a totally split algebra into a domain comes from a rational point.** If `S` is
isomorphic to a finite product of copies of `R`, every `R`-algebra map `φ` from `S` into a
nontrivial `R`-algebra `B` without zero divisors (for instance a field) is the composite of a
point `x : S →ₐ[R] R` with the structure map `R → B`. -/
theorem AlgHom.exists_eq_ofId_comp_of_isFiniteSplit {R S B : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsFiniteSplit R S] [Semiring B] [NoZeroDivisors B] [Nontrivial B]
    [Algebra R B] (φ : S →ₐ[R] B) : ∃ x : S →ₐ[R] R, φ = (Algebra.ofId R B).comp x := by
  obtain ⟨n, ⟨e⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun R S
  obtain ⟨i, ψ, hψ⟩ := AlgHom.exists_eq_comp_piEvalAlgHom (φ.comp e.symm.toAlgHom)
  refine ⟨(Pi.evalAlgHom R (fun _ ↦ R) i).comp e.toAlgHom, AlgHom.ext fun s ↦ ?_⟩
  simpa [Subsingleton.elim ψ (Algebra.ofId R B)] using AlgHom.congr_fun hψ (e s)

/-- **A totally split domain is the base.** If `S` is isomorphic to a finite product of copies of
`R` and is a domain, then the structure map `R → S` is surjective. -/
theorem Algebra.IsFiniteSplit.surjective_algebraMap_of_isDomain {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] [Algebra.IsFiniteSplit R S] [IsDomain S] :
    Function.Surjective (algebraMap R S) := by
  obtain ⟨x, hx⟩ := (AlgHom.id R S).exists_eq_ofId_comp_of_isFiniteSplit
  exact fun s ↦ ⟨x s, (AlgHom.congr_fun hx s).symm⟩

open scoped TensorProduct
open Algebra.TensorProduct

namespace TauCeti.Algebra.IsFiniteSplit

variable (K Ω A : Type*) [CommSemiring K] [CommRing Ω] [PreconnectedSpace (PrimeSpectrum Ω)]
  [Algebra K Ω] [CommSemiring A] [Algebra K A]

/-- If the prime spectrum of `Ω` is preconnected, for instance if `Ω` is a domain, an algebra that
becomes a finite split algebra over `Ω` has finitely many `Ω`-points. -/
theorem finite_algHom [_root_.Algebra.IsFiniteSplit Ω (Ω ⊗[K] A)] : Finite (A →ₐ[K] Ω) := by
  rcases subsingleton_or_nontrivial Ω with hΩ | hΩ
  · exact Finite.of_injective _ (DFunLike.coe_injective (F := A →ₐ[K] Ω))
  obtain ⟨_, _, i, _⟩ := _root_.Algebra.IsFiniteSplit.exists_equiv_algHom Ω (Ω ⊗[K] A)
  exact Finite.of_equiv _ (i.trans (liftEquivRight K Ω A Ω).symm)

/-- **An algebra split by `Ω` has as many `Ω`-points as its rank.** If `A` is a free `K`-module, the
prime spectrum of the nontrivial ring `Ω` is preconnected, for instance if `Ω` is a field or a
domain, and `Ω ⊗[K] A` is totally split over `Ω`, there are `finrank K A` homomorphisms
`A →ₐ[K] Ω`. For `Ω = K` this is `Algebra.IsFiniteSplit.card_algHom_eq_finrank`. -/
theorem natCard_algHom_eq_finrank [Nontrivial Ω] [Module.Free K A]
    [_root_.Algebra.IsFiniteSplit Ω (Ω ⊗[K] A)] :
    Nat.card (A →ₐ[K] Ω) = Module.finrank K A := by
  have : Nontrivial K := (algebraMap K Ω).domain_nontrivial
  rw [Nat.card_congr (liftEquivRight K Ω A Ω),
    _root_.Algebra.IsFiniteSplit.card_algHom_eq_finrank, Module.finrank_baseChange]

/-- If the prime spectrum of `Ω` is preconnected and `Ω ⊗[K] A` is totally split, evaluation
identifies `Ω ⊗[K] A` with the algebra of functions on the `Ω`-valued points of `A`. It sends
`ω ⊗ a` to `φ ↦ ω * φ a`. In particular, this applies to an étale `K`-algebra over a separably
closed extension `Ω`. -/
noncomputable def tensorProductEquivPi [_root_.Algebra.IsFiniteSplit Ω (Ω ⊗[K] A)] :
    Ω ⊗[K] A ≃ₐ[Ω] ((A →ₐ[K] Ω) → Ω) :=
  AlgEquiv.ofBijective (AlgHom.pi fun φ ↦ Algebra.TensorProduct.liftEquivRight K Ω A Ω φ) <| by
    -- Points of `A` with values in `Ω` are the characters of the totally split `Ω`-algebra
    -- `Ω ⊗[K] A`, and evaluation at those characters is bijective.
    have h : (AlgHom.pi fun φ ↦ Algebra.TensorProduct.liftEquivRight K Ω A Ω φ : Ω ⊗[K] A → _) =
        (Algebra.TensorProduct.liftEquivRight K Ω A Ω).symm.arrowCongr (Equiv.refl Ω) ∘
          (AlgHom.pi fun χ : Ω ⊗[K] A →ₐ[Ω] Ω ↦ χ) := by
      ext t φ
      simp
    rw [h]
    exact (Equiv.bijective _).comp _root_.Algebra.IsFiniteSplit.pi_id_bijective

variable {K Ω A} in
/-- The splitting sends `ω ⊗ a` to the function `φ ↦ ω * φ a`. -/
@[simp]
theorem tensorProductEquivPi_tmul [_root_.Algebra.IsFiniteSplit Ω (Ω ⊗[K] A)] (ω : Ω) (a : A)
    (φ : A →ₐ[K] Ω) : tensorProductEquivPi K Ω A (ω ⊗ₜ a) φ = ω * φ a := by
  simp [tensorProductEquivPi]

/-- **Extending scalars in a free module over a split algebra.** If the prime spectrum of `Ω` is
preconnected, for instance if `Ω` is a field, and `Ω` splits the `K`-algebra `A`, the scalar
extension `Ω ⊗[K] V` of a finite free `A`-module `V` is the product, over the points
`φ : A →ₐ[K] Ω`, of copies of `Ω ^ rank V` on which `A` acts through `φ`. -/
theorem exists_linearEquiv_pi_algHom [_root_.Algebra.IsFiniteSplit Ω (Ω ⊗[K] A)] (V : Type*)
    [AddCommGroup V] [Module A V] [Module K V] [IsScalarTower K A V] [Module.Finite A V]
    [Module.Free A V] :
    ∃ u : Ω ⊗[K] V ≃ₗ[Ω] ((A →ₐ[K] Ω) → Fin (Module.finrank A V) → Ω), ∀ (a : A) x φ,
      u ((Algebra.lsmul K K V a).baseChange Ω x) φ = φ a • u x φ := by
  rcases subsingleton_or_nontrivial Ω with hΩ | hΩ
  · -- Over the zero ring, both sides are zero.
    have := Module.subsingleton Ω (Ω ⊗[K] V)
    exact ⟨0, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  rcases subsingleton_or_nontrivial A with hA | hA
  · -- Over the zero algebra, `V` is zero and there are no points.
    have := Module.subsingleton A V
    have : IsEmpty (A →ₐ[K] Ω) := ⟨fun φ ↦ not_nontrivial A φ.toRingHom.domain_nontrivial⟩
    exact ⟨0, fun _ _ φ ↦ isEmptyElim φ⟩
  let b := Module.finBasis A V
  let u : Ω ⊗[K] V ≃ₗ[Ω] ((A →ₐ[K] Ω) → Fin (Module.finrank A V) → Ω) :=
    (b.equivFun.restrictScalars K).baseChange K Ω _ _ ≪≫ₗ
      _root_.TensorProduct.piRight K Ω Ω (fun _ : Fin (Module.finrank A V) ↦ A) ≪≫ₗ
      (LinearEquiv.piCongrRight fun _ ↦ (tensorProductEquivPi K Ω A).toLinearEquiv) ≪≫ₗ
      { Equiv.piComm fun _ _ ↦ Ω with
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
  have hu (x : Ω) (v : V) (φ : A →ₐ[K] Ω) (j) : u (x ⊗ₜ v) φ j = x * φ (b.repr v j) := by
    simp [u, Function.swap]
  refine ⟨u, fun a x φ ↦ ?_⟩
  induction x using _root_.TensorProduct.inductionOn with
  | tmul x v => ext j; simp [hu, mul_left_comm]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy, smul_add]

variable (C : Type*) [CommRing C] [Algebra A C]
variable (T : Type*) [CommRing T] [Algebra K T] [Algebra Ω T]
  [IsScalarTower K Ω T] [_root_.Algebra.IsFiniteSplit Ω (Ω ⊗[K] A)]

/-- If the prime spectrum of `Ω` is preconnected and `Ω` splits `A`, extending scalars to any
`Ω`-algebra `T` gives the algebra of `T`-valued functions on the `Ω`-points of `A`. -/
noncomputable def tensorProductEquivPiBaseChange :
    T ⊗[K] A ≃ₐ[T] ((A →ₐ[K] Ω) → T) := by
  classical
  letI := finite_algHom K Ω A
  letI := Fintype.ofFinite (A →ₐ[K] Ω)
  exact (Algebra.TensorProduct.cancelBaseChange K Ω T T A).symm.trans <|
    (Algebra.TensorProduct.congr AlgEquiv.refl (tensorProductEquivPi K Ω A)).trans <|
    Algebra.TensorProduct.piScalarRight Ω T T (A →ₐ[K] Ω)

/-- The coordinate at `φ` of a pure tensor `t ⊗ a` is the product of `t`
with the image of `φ a` in `T`. -/
@[simp]
theorem tensorProductEquivPiBaseChange_tmul (t : T) (a : A) (φ : A →ₐ[K] Ω) :
    tensorProductEquivPiBaseChange K Ω A T (t ⊗ₜ[K] a) φ = t * algebraMap Ω T (φ a) := by
  simp [tensorProductEquivPiBaseChange, Algebra.smul_def, mul_comm]

/-- Extending scalars from `Ω` to itself recovers the original splitting. -/
@[simp]
theorem tensorProductEquivPiBaseChange_self :
    tensorProductEquivPiBaseChange K Ω A Ω = tensorProductEquivPi K Ω A := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply Algebra.TensorProduct.ext'
  intro ω a
  ext φ
  simp only [AlgEquiv.coe_toAlgHom, tensorProductEquivPiBaseChange_tmul,
    tensorProductEquivPi_tmul, _root_.Algebra.algebraMap_self, RingHom.id_apply]

variable {K Ω A T}

/-- Evaluation at a geometric point of the scalar-extended splitting is the augmentation
induced by that point followed by the scalar map to `T`. -/
theorem evalAlgHom_comp_tensorProductEquivPiBaseChange (φ : A →ₐ[K] Ω) :
    (Pi.evalAlgHom T (fun _ : A →ₐ[K] Ω ↦ T) φ).comp
      (tensorProductEquivPiBaseChange K Ω A T).toAlgHom =
      liftEquivRight K T A T ((IsScalarTower.toAlgHom K Ω T).comp φ) := by
  apply Algebra.TensorProduct.ext'
  intro t a
  simp [liftEquivRight_apply]

/-- The `φ`-coordinate of the splitting is the evaluation at `φ`. -/
theorem _root_.TensorProduct.tensorProductEquivPi_apply (t : Ω ⊗[K] A) (φ : A →ₐ[K] Ω) :
    tensorProductEquivPi K Ω A t φ = liftEquivRight K Ω A Ω φ t := by
  simpa using
    AlgHom.congr_fun (evalAlgHom_comp_tensorProductEquivPiBaseChange (T := Ω) φ) t

section Transport

variable {U : Type*} [CommRing U] [Algebra K U] [Algebra Ω U] [IsScalarTower K Ω U]

-- Run before simplifying the splitting over Ω to tensorProductEquivPi.
/-- The `φ`-coordinate after mapping the tensor factors is obtained by applying the scalar
map to the original `φ ∘ σ`-coordinate. -/
@[simp↓]
theorem tensorProductEquivPiBaseChange_map_apply (f : T →ₐ[Ω] U) (σ : A ≃ₐ[K] A)
    (x : T ⊗[K] A) (φ : A →ₐ[K] Ω) :
    tensorProductEquivPiBaseChange K Ω A U
      (Algebra.TensorProduct.map (f.restrictScalars K) σ.toAlgHom x) φ =
      f (tensorProductEquivPiBaseChange K Ω A T x (φ.comp σ.toAlgHom)) := by
  induction x using TensorProduct.inductionOn with
  | tmul t a =>
    simp only [map_tmul, AlgHom.restrictScalars_apply, AlgEquiv.toAlgHom_apply,
      tensorProductEquivPiBaseChange_tmul, AlgHom.comp_apply, map_mul, AlgHom.commutes]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

-- Run before simplifying the source splitting when its scalar algebra is Ω.
/-- The tensor algebra map induced by a scalar map and `σ` sends the coordinate idempotent
at `φ` to the coordinate idempotent at `φ ∘ σ⁻¹`. Taking `σ = 1` gives compatibility
with further scalar extension. -/
@[simp↓]
theorem map_tensorProductEquivPiBaseChange_symm_single_one [DecidableEq (A →ₐ[K] Ω)]
    (f : T →ₐ[Ω] U) (σ : A ≃ₐ[K] A) (φ : A →ₐ[K] Ω) :
    Algebra.TensorProduct.map (f.restrictScalars K) σ.toAlgHom
      ((tensorProductEquivPiBaseChange K Ω A T).symm (Pi.single φ 1)) =
      (tensorProductEquivPiBaseChange K Ω A U).symm (Pi.single (φ.comp σ.symm.toAlgHom) 1) := by
  apply (tensorProductEquivPiBaseChange K Ω A U).injective
  rw [AlgEquiv.apply_symm_apply]
  funext ψ
  rw [tensorProductEquivPiBaseChange_map_apply, AlgEquiv.apply_symm_apply]
  have h : φ = ψ.comp σ.toAlgHom ↔ φ.comp σ.symm.toAlgHom = ψ := by
    constructor
    · rintro rfl
      ext a
      simp
    · intro h
      rw [← h]
      ext a
      simp
  by_cases hφ : φ = ψ.comp σ.toAlgHom
  · rw [← hφ, Pi.single_eq_same, ← h.mp hφ, Pi.single_eq_same, map_one]
  · rw [Pi.single_eq_of_ne (Ne.symm hφ), Pi.single_eq_of_ne (Ne.symm (mt h.mpr hφ)), map_zero]

end Transport

/-- On `A ⊗[K] T`, the `φ`-coordinate of the splitting is the tensor product map
induced by `A → Ω → T` and the identity of `T`. -/
theorem evalAlgHom_comp_tensorProductEquivPiBaseChange_comp_comm (φ : A →ₐ[K] Ω) :
    (Pi.evalAlgHom K _ φ).comp
      (((tensorProductEquivPiBaseChange K Ω A T).restrictScalars K).toAlgHom.comp
        (Algebra.TensorProduct.comm K A T).toAlgHom) =
      productMap ((IsScalarTower.toAlgHom K Ω T).comp φ) (AlgHom.id K T) := by
  apply ext'
  intro a t
  simp [mul_comm]

/-- After swapping the tensor factors, the `φ`-coordinate is evaluation along `A → Ω → T`
and the identity of `T`. -/
@[simp]
theorem tensorProductEquivPiBaseChange_comm_apply (t : A ⊗[K] T) (φ : A →ₐ[K] Ω) :
    tensorProductEquivPiBaseChange K Ω A T (Algebra.TensorProduct.comm K A T t) φ =
      productMap ((IsScalarTower.toAlgHom K Ω T).comp φ) (AlgHom.id K T) t :=
  AlgHom.congr_fun (evalAlgHom_comp_tensorProductEquivPiBaseChange_comp_comm φ) t

/-- After swapping the tensor factors, the `φ`-coordinate of the original splitting
is evaluation along `φ` and the identity of `Ω`. -/
@[simp]
theorem tensorProductEquivPi_comm_apply (t : A ⊗[K] Ω) (φ : A →ₐ[K] Ω) :
    tensorProductEquivPi K Ω A (Algebra.TensorProduct.comm K A Ω t) φ =
      productMap φ (AlgHom.id K Ω) t := by
  simpa using tensorProductEquivPiBaseChange_comm_apply t φ

/-- **The norm over a splitting ring.** If the prime spectrum of `Ω` is preconnected, for instance
if `Ω` is a field, `Ω` splits `A` and `T` is an `Ω`-algebra, the norm of `T ⊗[K] A` over `T` is the
product of the evaluations at the maps `φ : A →ₐ[K] Ω`. -/
theorem norm_eq_prod_algHom [Fintype (A →ₐ[K] Ω)] (t : T ⊗[K] A) :
    _root_.Algebra.norm T t =
      ∏ φ : A →ₐ[K] Ω, tensorProductEquivPiBaseChange K Ω A T t φ := by
  classical
  rw [← _root_.Algebra.norm_eq_of_algEquiv (tensorProductEquivPiBaseChange K Ω A T),
    TauCeti.Algebra.norm_pi]
  simp

section Extension

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable (F E Ω : Type*) [Field F] [Field E] [Field Ω] [Algebra F E] [Algebra F Ω]
  [FiniteDimensional F E] [Algebra.IsSeparable F E]

/-- Base change of a finite separable extension `E/F` to a field `Ω` splitting its minimal
polynomials is totally split. -/
theorem isFiniteSplit_tensorProduct_of_splits
    (hΩ : ∀ x : E, ((minpoly F x).map (algebraMap F Ω)).Splits) :
    _root_.Algebra.IsFiniteSplit Ω (Ω ⊗[F] E) := by
  have hcard : Nat.card (Ω ⊗[F] E →ₐ[Ω] Ω) = Module.finrank F E :=
    (Nat.card_congr (AlgHom.liftEquiv F Ω E Ω).symm).trans
      (AlgHom.natCard_of_splits F E Ω hΩ)
  exact _root_.Algebra.IsFiniteSplit.of_finrank_le_card_algHom
    (by rw [Module.finrank_baseChange, hcard])

/-- A separably closed field `Ω` over `F` splits every finite separable extension of `F`. -/
instance isFiniteSplit_tensorProduct_of_isSepClosed [IsSepClosed Ω] :
    _root_.Algebra.IsFiniteSplit Ω (Ω ⊗[F] E) :=
  isFiniteSplit_tensorProduct_of_splits F E Ω fun x ↦
    IsSepClosed.splits_codomain _ (Algebra.IsSeparable.isSeparable F x)

/-- For a finite separable extension `E/F` and a field `Ω` splitting its minimal polynomials,
`tensorProductEquivPiOfSplits` identifies `E ⊗[F] Ω` with functions on the
`F`-algebra embeddings of `E` into `Ω`. -/
noncomputable def tensorProductEquivPiOfSplits
    (hΩ : ∀ x : E, ((minpoly F x).map (algebraMap F Ω)).Splits) :
    E ⊗[F] Ω ≃ₐ[Ω] ((E →ₐ[F] Ω) → Ω) :=
  haveI := isFiniteSplit_tensorProduct_of_splits F E Ω hΩ
  (commRight F Ω E).symm.trans
    (tensorProductEquivPi F Ω E)

variable {F E Ω} in
/-- The `τ`-coordinate of the splitting is the tensor product of `τ` and the identity on `Ω`,
followed by multiplication in `Ω`. -/
@[simp]
theorem tensorProductEquivPiOfSplits_apply
    (hΩ : ∀ x : E, ((minpoly F x).map (algebraMap F Ω)).Splits)
    (t : E ⊗[F] Ω) (τ : E →ₐ[F] Ω) :
    tensorProductEquivPiOfSplits F E Ω hΩ t τ =
      productMap τ (AlgHom.id F Ω) t := by
  let _ := isFiniteSplit_tensorProduct_of_splits F E Ω hΩ
  have hcomm : (commRight F Ω E).symm t = Algebra.TensorProduct.comm F E Ω t := by
    induction t using _root_.TensorProduct.inductionOn with
    | tmul e ω => rw [commRight_symm_tmul, Algebra.TensorProduct.comm_tmul]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [tensorProductEquivPiOfSplits, AlgEquiv.trans_apply, hcomm,
    tensorProductEquivPi_comm_apply]

/-- The inverse splitting sends the function `τ ↦ τ e * ω` back to the pure tensor `e ⊗ ω`. -/
@[simp]
theorem tensorProductEquivPiOfSplits_symm_apply_mul
    (hΩ : ∀ x : E, ((minpoly F x).map (algebraMap F Ω)).Splits) (e : E) (ω : Ω) :
    (tensorProductEquivPiOfSplits F E Ω hΩ).symm (fun τ ↦ τ e * ω) = e ⊗ₜ[F] ω := by
  apply (AlgEquiv.symm_apply_eq _).mpr
  funext τ
  simp only [tensorProductEquivPiOfSplits_apply,
    productMap_apply_tmul, AlgHom.coe_id, id_eq]

end Extension

/-- Under the splitting `tensorProductEquivPi`, the action of `σ ∈ Gal(Ω/K)` on the scalar factor
of `Ω ⊗[K] A` becomes conjugation by `σ` on functions of the points of `A`. -/
theorem tensorProductEquivPi_map (σ : Ω ≃ₐ[K] Ω)
    (t : Ω ⊗[K] A) (φ : A →ₐ[K] Ω) :
    tensorProductEquivPi K Ω A (_root_.TensorProduct.map σ.toLinearMap LinearMap.id t) φ =
      σ (tensorProductEquivPi K Ω A t (σ⁻¹ • φ)) := by
  have hmap : _root_.TensorProduct.map σ.toLinearMap LinearMap.id t =
      Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id K A) t := by
    simpa only [LinearMap.rTensor_def, AlgEquiv.toAlgHom_toLinearMap] using
      AlgHom.rTensor_toLinearMap_apply A σ.toAlgHom t
  obtain ⟨x, rfl⟩ := (Algebra.TensorProduct.comm K A Ω).surjective t
  rw [hmap, ← Algebra.TensorProduct.comm_comp_map_apply, tensorProductEquivPi_comm_apply,
    tensorProductEquivPi_comm_apply]
  exact AlgHom.congr_fun (φ.productMap_comp_lTensor_algEquiv σ) x

variable (K Ω A T)

/-- If the prime spectrum of `Ω` is preconnected and `Ω` splits `A`, an `A`-algebra map
`C → A ⊗[K] T` amounts to a family of ring maps `C → T` indexed by the `Ω`-points `φ` of `A`, each
extending `A → Ω → T`. -/
noncomputable def algHomTensorProductEquivPi :
    (C →ₐ[A] A ⊗[K] T) ≃
      ((φ : A →ₐ[K] Ω) → {f : C →+* T // f.comp (algebraMap A C) = (algebraMap Ω T).comp φ}) :=
  let e : A ⊗[K] T ≃ₐ[K] ((A →ₐ[K] Ω) → T) :=
    (Algebra.TensorProduct.comm K A T).trans
      ((tensorProductEquivPiBaseChange K Ω A T).restrictScalars K)
  { toFun g φ :=
      ⟨(productMap ((IsScalarTower.toAlgHom K Ω T).comp φ) (AlgHom.id K T)).toRingHom.comp
        g.toRingHom, RingHom.ext fun a ↦ by simp⟩
    invFun f :=
      { toRingHom := e.symm.toRingHom.comp (RingHom.pi fun φ ↦ (f φ).val)
        commutes' a := e.symm_apply_eq.2 <| funext fun φ ↦ by
          rw [AlgEquiv.trans_apply, AlgEquiv.coe_restrictScalars,
            tensorProductEquivPiBaseChange_comm_apply]
          simpa using RingHom.congr_fun (f φ).property a }
    left_inv g := AlgHom.ext fun c ↦ e.symm_apply_eq.2 <| funext fun φ ↦
      (tensorProductEquivPiBaseChange_comm_apply _ φ).symm
    right_inv f := funext fun φ ↦ Subtype.ext <| RingHom.ext fun c ↦
      (tensorProductEquivPiBaseChange_comm_apply _ φ).symm.trans
        (congrFun (e.apply_symm_apply fun φ ↦ (f φ).val c) φ) }

variable {K Ω A C T}

/-- The `φ`-component of the splitting evaluates the image of `c` along `a ⊗ t ↦ φ(a)t`,
where `φ(a)` is mapped from `Ω` into `T`. -/
@[simp]
theorem algHomTensorProductEquivPi_apply
    (g : C →ₐ[A] A ⊗[K] T) (φ : A →ₐ[K] Ω) (c : C) :
    (algHomTensorProductEquivPi K Ω A C T g φ : C →+* T) c =
      productMap ((IsScalarTower.toAlgHom K Ω T).comp φ) (AlgHom.id K T) (g c) :=
  (rfl)

/-- Evaluating the map assembled from a family `f` along `φ` recovers the component `f φ`. -/
@[simp]
theorem productMap_algHomTensorProductEquivPi_symm_apply
    (f : (φ : A →ₐ[K] Ω) → {f : C →+* T // f.comp (algebraMap A C) = (algebraMap Ω T).comp φ})
    (φ : A →ₐ[K] Ω) (c : C) :
    productMap ((IsScalarTower.toAlgHom K Ω T).comp φ) (AlgHom.id K T)
      ((algHomTensorProductEquivPi K Ω A C T).symm f c) = (f φ : C →+* T) c := by
  rw [← algHomTensorProductEquivPi_apply, Equiv.apply_symm_apply]

/-- **Galois equivariance of the splitting.** Apply `σ ∈ Aut(Ω/K)` to the scalar factor of
`A ⊗[K] Ω`. The `φ`-component of the image of an `A`-algebra map `g : C → A ⊗[K] Ω` is `σ`
composed with the `σ⁻¹ • φ`-component of `g`. -/
theorem algHomTensorProductEquivPi_lTensor
    (σ : Ω ≃ₐ[K] Ω) (g : C →ₐ[A] A ⊗[K] Ω) (φ : A →ₐ[K] Ω) :
    (algHomTensorProductEquivPi K Ω A C Ω
        ((Algebra.TensorProduct.lTensor A (σ : Ω →ₐ[K] Ω)).comp g) φ : C →+* Ω) =
      (σ : Ω →+* Ω).comp (algHomTensorProductEquivPi K Ω A C Ω g (σ⁻¹ • φ)) := by
  ext c
  simp only [algHomTensorProductEquivPi_apply, AlgHom.comp_apply, RingHom.coe_comp,
    Function.comp_apply, RingHom.coe_coe]
  exact AlgHom.congr_fun (φ.productMap_comp_lTensor_algEquiv σ) (g c)

end TauCeti.Algebra.IsFiniteSplit
