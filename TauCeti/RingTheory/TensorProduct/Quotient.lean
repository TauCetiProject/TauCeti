/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Pi
public import Mathlib.RingTheory.TensorProduct.Quotient
public import TauCeti.RingTheory.TensorProduct.MvPolynomial

/-!
# Tensor products of quotient algebras

This file complements `Mathlib.RingTheory.TensorProduct.Quotient` with algebra equivalences for
tensor products involving quotient algebras:

* `TauCeti.quotient_map_isPushout`: quotienting an algebra by an extended ideal is base change.
* **Double-quotient comparison** (`Algebra.TensorProduct.quotientTensorQuotientEquiv`): quotienting
  both factors of a tensor product is the same as quotienting the tensor product by the sum of the
  two extended ideals. This is the algebra analogue of Mathlib's linear
  `TensorProduct.quotientTensorQuotientEquiv`, constructed from `Algebra.TensorProduct.map_ker` and
  `Ideal.quotientKerAlgEquivOfSurjective`.
* **Ideals killed under base change** (`Algebra.TensorProduct.tensorQuotientEquivOfLeKer`,
  `Algebra.TensorProduct.tensorQuotientEquivOfLeMap`,
  `Algebra.TensorProduct.ker_includeRight_of_surjective`): when an ideal `J` of an `R`-algebra `T`
  lies in the kernel of `Algebra.TensorProduct.includeRight : T →ₐ[R] A ⊗[R] T` (in particular,
  when `A = R ⧸ I` and `J ≤ I.map (algebraMap R T)`), its extended ideal in `A ⊗[R] T` is `⊥`, so
  `Algebra.TensorProduct.tensorQuotientEquiv` collapses to an equivalence `A ⊗[R] (T ⧸ J) ≃ₐ[S]
  A ⊗[R] T`; conversely, whenever `algebraMap R S` is surjective, the kernel of `includeRight` into
  `S ⊗[R] T` is `(RingHom.ker (algebraMap R S)).map (algebraMap R T)`.
* **Quotients of multivariate polynomials** (`MvPolynomial.quotientTensorQuotientEquivSum`):
  transporting the double-quotient comparison along `MvPolynomial.tensorEquivSum`, the tensor
  product of quotients of `R[X_σ]` and `R[X_ι]` is the quotient of `R[X_(σ ⊕ ι)]` by the images of
  the two ideals under `rename Sum.inl` and `rename Sum.inr`.
* **Base change of finite products of quotients**
  (`TauCeti.Algebra.TensorProduct.tensorPiQuotEquiv`): base change of a finite product of quotient
  rings is the product of the quotients by the extended ideals. This comparison is used for base
  change and descent of totally split algebras.
* **Normal forms and annihilation in `M ⊗[R] (R ⧸ I)`** (`Ideal.exists_tmul_one_eq`,
  `TensorProduct.smul_eq_zero_of_mem_of_quotient`): every element of `M ⊗[R] (R ⧸ I)` has the form
  `x ⊗ 1`, and every element of `I` annihilates `M ⊗[R] (R ⧸ I)`.
-/

public section

open TensorProduct

/-- A tensor with the unit of the base quotient vanishes exactly when its
left factor belongs to the extended ideal. -/
@[simp]
theorem Ideal.tmul_one_eq_zero_iff_mem_map {R B : Type*} [CommRing R] [CommRing B]
    [Algebra R B] (I : Ideal R) (x : B) :
    x ⊗ₜ[R] (1 : R ⧸ I) = 0 ↔ x ∈ I.map (algebraMap R B) := by
  let e := Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I
  rw [← Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk B I, map_eq_zero_iff e e.injective,
    Ideal.Quotient.eq_zero_iff_mem]

/-- The quotient of `B` by the extension of `I` is the base change of `B` along `A → A ⧸ I`. -/
theorem TauCeti.quotient_map_isPushout {A : Type*} (B : Type*)
    [CommRing A] [CommRing B] [Algebra A B] (I : Ideal A) :
    Algebra.IsPushout A B (A ⧸ I) (B ⧸ I.map (algebraMap A B)) := by
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I
  have h : Algebra.IsPushout A (A ⧸ I) B (B ⧸ I.map (algebraMap A B)) :=
    ⟨IsBaseChange.of_equiv e.symm.toLinearEquiv fun b ↦ e.symm_apply_eq.mpr
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk B I b).symm⟩
  exact h.symm

namespace Algebra.TensorProduct

section DoubleQuotient

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra A C]

/-- The tensor product of two quotient algebras is the quotient by the sum of the extended
ideals. The equivalence sends the tensor of two residue classes to the class of their tensor. -/
noncomputable def quotientTensorQuotientEquiv (I : Ideal B) (J : Ideal C) :
    (B ⧸ I) ⊗[A] (C ⧸ J) ≃ₐ[A]
      (B ⊗[A] C) ⧸ (I.map ((includeLeft : B →ₐ[A] B ⊗[A] C) : B →+* B ⊗[A] C) ⊔
        J.map ((includeRight : C →ₐ[A] B ⊗[A] C) : C →+* B ⊗[A] C)) := by
  exact ((Ideal.quotientEquivAlgOfEq A (by
    rw [map_ker _ _ Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective,
      Ideal.Quotient.mkₐ_ker, Ideal.Quotient.mkₐ_ker]
    rfl)).trans
    (Ideal.quotientKerAlgEquivOfSurjective
      (map_surjective (Ideal.Quotient.mkₐ A I) (Ideal.Quotient.mkₐ A J)
        Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective))).symm

/-- The inverse double-quotient comparison on classes of tensors. -/
@[simp]
theorem quotientTensorQuotientEquiv_symm_tmul (I : Ideal B) (J : Ideal C) (b : B) (c : C) :
    (quotientTensorQuotientEquiv (A := A) I J).symm
      (Ideal.Quotient.mk _ (b ⊗ₜ[A] c)) =
        Ideal.Quotient.mk I b ⊗ₜ[A] Ideal.Quotient.mk J c := by
  simp [quotientTensorQuotientEquiv]

/-- The double-quotient comparison on tensors of residue classes. -/
@[simp]
theorem quotientTensorQuotientEquiv_tmul (I : Ideal B) (J : Ideal C) (b : B) (c : C) :
    quotientTensorQuotientEquiv (A := A) I J
      (Ideal.Quotient.mk I b ⊗ₜ[A] Ideal.Quotient.mk J c) =
        Ideal.Quotient.mk _ (b ⊗ₜ[A] c) := by
  apply (quotientTensorQuotientEquiv (A := A) I J).symm.injective
  simp

/-- The double-quotient comparison on the left factor inclusion. -/
@[simp]
theorem quotientTensorQuotientEquiv_tmul_one (I : Ideal B) (J : Ideal C) (b : B) :
    quotientTensorQuotientEquiv (A := A) I J (Ideal.Quotient.mk I b ⊗ₜ[A] 1) =
      Ideal.Quotient.mk _ (b ⊗ₜ[A] 1) := by
  simpa only [map_one] using quotientTensorQuotientEquiv_tmul (A := A) I J b 1

/-- The double-quotient comparison on the right factor inclusion. -/
@[simp]
theorem quotientTensorQuotientEquiv_one_tmul (I : Ideal B) (J : Ideal C) (c : C) :
    quotientTensorQuotientEquiv (A := A) I J (1 ⊗ₜ[A] Ideal.Quotient.mk J c) =
      Ideal.Quotient.mk _ (1 ⊗ₜ[A] c) := by
  simpa only [map_one] using quotientTensorQuotientEquiv_tmul (A := A) I J 1 c

end DoubleQuotient

section Ker

variable {R : Type*} (S : Type*) {T A : Type*}
  [CommRing R] [CommRing S] [Algebra R S] [CommRing T] [Algebra R T]
  [CommRing A] [Algebra R A] [Algebra S A] [IsScalarTower R S A]

/-- Quotienting `T` by an ideal killed by `includeRight : T →ₐ[R] A ⊗[R] T` leaves `A ⊗[R] T`
unchanged as an `S`-algebra. -/
noncomputable def tensorQuotientEquivOfLeKer {J : Ideal T}
    (hJ : J ≤ RingHom.ker (includeRight (R := R) (A := A) (B := T) : T →+* A ⊗[R] T)) :
    A ⊗[R] (T ⧸ J) ≃ₐ[S] A ⊗[R] T :=
  (tensorQuotientEquiv (R := R) S T A J).trans <|
    (Ideal.quotientEquivAlgOfEq S
      ((Ideal.map_eq_bot_iff_le_ker includeRightRingHom).mpr hJ)).trans <|
      AlgEquiv.quotientBot S (A ⊗[R] T)

/-- `tensorQuotientEquivOfLeKer` acts on pure tensors by dropping the quotient map in the right
factor. -/
@[simp]
theorem tensorQuotientEquivOfLeKer_tmul {J : Ideal T}
    (hJ : J ≤ RingHom.ker (includeRight (R := R) (A := A) (B := T) : T →+* A ⊗[R] T))
    (a : A) (t : T) :
    tensorQuotientEquivOfLeKer S hJ (a ⊗ₜ[R] Ideal.Quotient.mk J t) = a ⊗ₜ[R] t := by
  rw [tensorQuotientEquivOfLeKer, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    tensorQuotientEquiv_apply_tmul (R := R), Ideal.quotientEquivAlgOfEq_mk,
    AlgEquiv.quotientBot_mk]

/-- The inverse of `tensorQuotientEquivOfLeKer` reduces the right factor modulo `J`. -/
@[simp]
theorem tensorQuotientEquivOfLeKer_symm_tmul {J : Ideal T}
    (hJ : J ≤ RingHom.ker (includeRight (R := R) (A := A) (B := T) : T →+* A ⊗[R] T))
    (a : A) (t : T) :
    (tensorQuotientEquivOfLeKer S hJ).symm (a ⊗ₜ[R] t) = a ⊗ₜ[R] Ideal.Quotient.mk J t := by
  rw [tensorQuotientEquivOfLeKer, AlgEquiv.symm_trans_apply, AlgEquiv.symm_trans_apply,
    AlgEquiv.quotientBot_symm_mk, Ideal.quotientEquivAlgOfEq_symm,
    Ideal.quotientEquivAlgOfEq_mk, tensorQuotientEquiv_symm_apply_tmul (R := R)]

end Ker

section Map

variable {R T : Type*} [CommRing R] [CommRing T] [Algebra R T]

/-- Quotienting `T` by an ideal contained in `IT` leaves `(R ⧸ I) ⊗[R] T` unchanged as an
`(R ⧸ I)`-algebra. -/
noncomputable def tensorQuotientEquivOfLeMap (I : Ideal R) {J : Ideal T}
    (hJ : J ≤ I.map (algebraMap R T)) :
    (R ⧸ I) ⊗[R] (T ⧸ J) ≃ₐ[R ⧸ I] (R ⧸ I) ⊗[R] T :=
  tensorQuotientEquivOfLeKer (R ⧸ I) fun x hx ↦ by
    rw [RingHom.mem_ker, RingHom.coe_coe, includeRight_apply,
      ← quotIdealMapEquivQuotTensor_mk T I x,
      Ideal.Quotient.eq_zero_iff_mem.mpr (hJ hx), map_zero]

/-- `tensorQuotientEquivOfLeMap` acts on pure tensors by dropping the quotient map in the right
factor. -/
@[simp]
theorem tensorQuotientEquivOfLeMap_tmul (I : Ideal R) {J : Ideal T}
    (hJ : J ≤ I.map (algebraMap R T)) (x : R ⧸ I) (t : T) :
    tensorQuotientEquivOfLeMap I hJ (x ⊗ₜ[R] Ideal.Quotient.mk J t) = x ⊗ₜ[R] t :=
  tensorQuotientEquivOfLeKer_tmul (R ⧸ I) _ x t

/-- The inverse of `tensorQuotientEquivOfLeMap` reduces the right factor modulo `J`. -/
@[simp]
theorem tensorQuotientEquivOfLeMap_symm_tmul (I : Ideal R) {J : Ideal T}
    (hJ : J ≤ I.map (algebraMap R T)) (x : R ⧸ I) (t : T) :
    (tensorQuotientEquivOfLeMap I hJ).symm (x ⊗ₜ[R] t) = x ⊗ₜ[R] Ideal.Quotient.mk J t :=
  tensorQuotientEquivOfLeKer_symm_tmul (R ⧸ I) _ x t

/-- If `algebraMap R S` is surjective, then the kernel of `includeRight : T →ₐ[R] S ⊗[R] T` is
the extension of `ker (algebraMap R S)` to `T`. -/
theorem ker_includeRight_of_surjective {S : Type*} [CommRing S] [Algebra R S]
    (hS : Function.Surjective (algebraMap R S)) :
    RingHom.ker (includeRight (R := R) (A := S) (B := T)).toRingHom =
      (RingHom.ker (algebraMap R S)).map (algebraMap R T) := by
  let I := RingHom.ker (algebraMap R S)
  let eS : (R ⧸ I) ≃ₐ[R] S :=
    Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R S) hS
  let e : (T ⧸ I.map (algebraMap R T)) ≃ₐ[R] S ⊗[R] T :=
    ((quotIdealMapEquivQuotTensor T I).restrictScalars R).trans (congr eS AlgEquiv.refl)
  ext t
  have he : e (Ideal.Quotient.mk _ t) = includeRight (R := R) (A := S) (B := T) t := by
    simp [e]
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← he,
    map_eq_zero_iff e e.injective, Ideal.Quotient.eq_zero_iff_mem]

end Map

end Algebra.TensorProduct

namespace MvPolynomial

section QuotientSum

variable {R σ ι : Type*} [CommRing R]

/-- The tensor product of quotients of `R[X_σ]` and `R[X_ι]` is the quotient of `R[X_(σ ⊕ ι)]` by
the images of the two ideals under `rename Sum.inl` and `rename Sum.inr`. The equivalence sends
`[p] ⊗ [q]` to the class of `rename Sum.inl p * rename Sum.inr q`. -/
noncomputable def quotientTensorQuotientEquivSum (I : Ideal (MvPolynomial σ R))
    (J : Ideal (MvPolynomial ι R)) :
    (MvPolynomial σ R ⧸ I) ⊗[R] (MvPolynomial ι R ⧸ J) ≃ₐ[R]
      MvPolynomial (σ ⊕ ι) R ⧸
        (I.map (rename (R := R) (Sum.inl : σ → σ ⊕ ι) :
            MvPolynomial σ R →+* MvPolynomial (σ ⊕ ι) R) ⊔
          J.map (rename (R := R) (Sum.inr : ι → σ ⊕ ι) :
            MvPolynomial ι R →+* MvPolynomial (σ ⊕ ι) R)) :=
  (Algebra.TensorProduct.quotientTensorQuotientEquiv I J).trans
    (Ideal.quotientEquivAlg _ _ (tensorEquivSum R σ ι R) (by
      rw [Ideal.map_sup, ← AlgEquiv.toAlgHom_toRingHom, Ideal.map_mapₐ, Ideal.map_mapₐ]
      congr 2 <;> ext p <;> simp))

/-- `quotientTensorQuotientEquivSum` sends `[p] ⊗ [q]` to the class of
`rename Sum.inl p * rename Sum.inr q`. -/
@[simp]
theorem quotientTensorQuotientEquivSum_tmul (I : Ideal (MvPolynomial σ R))
    (J : Ideal (MvPolynomial ι R)) (p : MvPolynomial σ R) (q : MvPolynomial ι R) :
    quotientTensorQuotientEquivSum I J (Ideal.Quotient.mk I p ⊗ₜ Ideal.Quotient.mk J q) =
      Ideal.Quotient.mk _ (rename Sum.inl p * rename Sum.inr q) := by
  rw [quotientTensorQuotientEquivSum, AlgEquiv.trans_apply,
    Algebra.TensorProduct.quotientTensorQuotientEquiv_tmul, Ideal.quotientEquivAlg_mk,
    ← mul_one p, ← one_mul q, ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, mul_one, one_mul,
    tensorEquivSum_tmul_one, tensorEquivSum_one_tmul, Algebra.algebraMap_self, map_id]

/-- `quotientTensorQuotientEquivSum` sends `[p] ⊗ 1` to the class of `rename Sum.inl p`. -/
@[simp]
theorem quotientTensorQuotientEquivSum_tmul_one (I : Ideal (MvPolynomial σ R))
    (J : Ideal (MvPolynomial ι R)) (p : MvPolynomial σ R) :
    quotientTensorQuotientEquivSum I J (Ideal.Quotient.mk I p ⊗ₜ 1) =
      Ideal.Quotient.mk _ (rename Sum.inl p) := by
  simpa only [map_one, mul_one] using quotientTensorQuotientEquivSum_tmul I J p 1

/-- `quotientTensorQuotientEquivSum` sends `1 ⊗ [q]` to the class of `rename Sum.inr q`. -/
@[simp]
theorem quotientTensorQuotientEquivSum_one_tmul (I : Ideal (MvPolynomial σ R))
    (J : Ideal (MvPolynomial ι R)) (q : MvPolynomial ι R) :
    quotientTensorQuotientEquivSum I J (1 ⊗ₜ Ideal.Quotient.mk J q) =
      Ideal.Quotient.mk _ (rename Sum.inr q) := by
  simpa only [map_one, one_mul] using quotientTensorQuotientEquivSum_tmul I J 1 q

/-- The inverse of `quotientTensorQuotientEquivSum` sends the class of `rename Sum.inl p` to
`[p] ⊗ 1`. -/
@[simp]
theorem quotientTensorQuotientEquivSum_symm_mk_rename_inl (I : Ideal (MvPolynomial σ R))
    (J : Ideal (MvPolynomial ι R)) (p : MvPolynomial σ R) :
    (quotientTensorQuotientEquivSum I J).symm (Ideal.Quotient.mk _ (rename Sum.inl p)) =
      Ideal.Quotient.mk I p ⊗ₜ 1 := by
  rw [AlgEquiv.symm_apply_eq, quotientTensorQuotientEquivSum_tmul_one]

/-- The inverse of `quotientTensorQuotientEquivSum` sends the class of `rename Sum.inr q` to
`1 ⊗ [q]`. -/
@[simp]
theorem quotientTensorQuotientEquivSum_symm_mk_rename_inr (I : Ideal (MvPolynomial σ R))
    (J : Ideal (MvPolynomial ι R)) (q : MvPolynomial ι R) :
    (quotientTensorQuotientEquivSum I J).symm (Ideal.Quotient.mk _ (rename Sum.inr q)) =
      1 ⊗ₜ Ideal.Quotient.mk J q := by
  rw [AlgEquiv.symm_apply_eq, quotientTensorQuotientEquivSum_one_tmul]

end QuotientSum

end MvPolynomial

namespace TauCeti.Algebra.TensorProduct

/-- Base change of a finite product of quotient rings is the product of the quotients by the
extended ideals. -/
noncomputable def tensorPiQuotEquiv {R : Type*} [CommRing R]
    (S : Type*) [CommRing S] [Algebra R S] {ι : Type*} [Fintype ι] (I : ι → Ideal R) :
    S ⊗[R] ((k : ι) → R ⧸ I k) ≃ₐ[S] ((k : ι) → S ⧸ (I k).map (algebraMap R S)) := by
  classical
  exact (_root_.Algebra.TensorProduct.piRight R S S _).trans <| AlgEquiv.piCongrRight fun k ↦
    (_root_.Algebra.TensorProduct.quotIdealMapEquivTensorQuot S (I k)).symm

/-- The quotient-product comparison sends a tensor of residue classes to the classes of the
coordinatewise products. -/
@[simp]
theorem tensorPiQuotEquiv_tmul {R : Type*} [CommRing R]
    (S : Type*) [CommRing S] [Algebra R S] {ι : Type*} [Fintype ι] (I : ι → Ideal R)
    (s : S) (r : ι → R) :
    tensorPiQuotEquiv S I (s ⊗ₜ[R] fun k ↦ Ideal.Quotient.mk (I k) (r k)) =
      fun k ↦ Ideal.Quotient.mk _ (s * algebraMap R S (r k)) := by
  classical
  ext k
  simp [tensorPiQuotEquiv, Algebra.smul_def, mul_comm]

/-- The inverse quotient-product comparison sends a family of residue classes to the sum of
tensors supported at the individual coordinates. -/
@[simp]
theorem tensorPiQuotEquiv_symm_mk {R : Type*} [CommRing R]
    (S : Type*) [CommRing S] [Algebra R S] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : ι → Ideal R) (s : ι → S) :
    (tensorPiQuotEquiv S I).symm (fun k ↦ Ideal.Quotient.mk _ (s k)) =
      ∑ k, s k ⊗ₜ[R] (Pi.single k 1 : (j : ι) → R ⧸ I j) := by
  apply (tensorPiQuotEquiv S I).injective
  ext k
  simp only [AlgEquiv.apply_symm_apply, tensorPiQuotEquiv, map_sum, Finset.sum_apply,
    AlgEquiv.trans_apply, AlgEquiv.piCongrRight_apply,
    _root_.Algebra.TensorProduct.piRight_tmul]
  rw [Finset.sum_eq_single k]
  · rw [Pi.single_eq_same,
      ← _root_.Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk S (I k) (s k)]
    exact ((_root_.Algebra.TensorProduct.quotIdealMapEquivTensorQuot S (I k)).symm_apply_apply
      _).symm
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj.symm]
  · simp

end TauCeti.Algebra.TensorProduct

section ModuleQuotient

/-- Every element of `M ⊗[R] (R ⧸ I)` has the form `x ⊗ 1`. -/
theorem Ideal.exists_tmul_one_eq {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    (I : Ideal R) (d : M ⊗[R] (R ⧸ I)) :
    ∃ x : M, x ⊗ₜ[R] (1 : R ⧸ I) = d := by
  induction d using TensorProduct.inductionOn with
  | tmul x q =>
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨r • x, by simp [TensorProduct.smul_tmul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq]⟩
  | add _ _ hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x + y, TensorProduct.add_tmul _ _ _⟩

/-- Every element `r ∈ I` annihilates `M ⊗[R] (R ⧸ I)`. -/
theorem TensorProduct.smul_eq_zero_of_mem_of_quotient
    {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    {I : Ideal R} (d : M ⊗[R] (R ⧸ I)) {r : R} (hr : r ∈ I) :
    r • d = 0 := by
  obtain ⟨x, rfl⟩ := I.exists_tmul_one_eq d
  have h : r • (1 : R ⧸ I) = 0 := by
    simp [_root_.Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.mpr hr]
  rw [← TensorProduct.tmul_smul, h, TensorProduct.tmul_zero]

end ModuleQuotient
