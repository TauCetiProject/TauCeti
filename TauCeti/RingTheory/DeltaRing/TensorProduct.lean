/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.RingTheory.DeltaRing.WittSection

/-!
# Tensor products of `δ`-rings

Pushouts of `δ`-rings are computed on the underlying rings (Bhatt and Scholze, *Prisms and
prismatic cohomology*, Remark 2.7): for `δ`-maps `R → A` and `R → B`, the tensor product
`A ⊗[R] B` carries a unique `δ`-structure for which `a ↦ a ⊗ 1` and `b ↦ 1 ⊗ b` are `δ`-maps
(`TauCeti.DeltaRing.tensorProduct`, `TauCeti.DeltaRing.eq_tensorProduct`), and it is the pushout
among `δ`-rings: a pair of `δ`-maps out of `A` and `B` agreeing on `R` induces a `δ`-map out of
`A ⊗[R] B` (`TauCeti.DeltaRing.isDeltaMap_productMap`). Products of `δ`-rings are in
`TauCeti.RingTheory.DeltaRing.Prod`.

No hypothesis on `p`-torsion is needed. The `δ`-structure on the tensor product is built from the
length-two Witt-vector sections of `TauCeti.DeltaRing.wittSection`: the sections of `A` and `B`,
pushed into `W₂(A ⊗[R] B)`, agree on `R` and so induce a ring section of the zeroth coordinate of
`W₂(A ⊗[R] B)`, which is a `δ`-structure (`TauCeti.DeltaRing.ofWittSection`). Its value on a pure
tensor is `δ(a ⊗ b) = a ^ p ⊗ δ b + δ a ⊗ b ^ p + p (δ a ⊗ δ b)`
(`TauCeti.DeltaRing.delta_tmul_tensorProduct`).

## Main definitions

* `TauCeti.DeltaRing.tensorProduct`: the `δ`-structure on `A ⊗[R] B`.

## Main results

* `TauCeti.DeltaRing.isDeltaMap_includeLeft_tensorProduct`,
  `TauCeti.DeltaRing.isDeltaMap_includeRight_tensorProduct`: the inclusions are `δ`-maps.
* `TauCeti.DeltaRing.frobenius_tmul_tensorProduct`: `φ (a ⊗ b) = φ a ⊗ φ b`.
* `TauCeti.DeltaRing.isDeltaMap_productMap`: the universal property of the pushout.
* `TauCeti.DeltaRing.eq_tensorProduct`: uniqueness of the `δ`-structure on `A ⊗[R] B`.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Remark 2.4 and Remark 2.7.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.DeltaRing

variable {p : ℕ} [Fact p.Prime] {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [DeltaRing p R] [DeltaRing p A] [DeltaRing p B]

/-- The Witt section of a `δ`-ring `A` over `R`, pushed into `W₂(T)` along a ring map
`i : A → T` compatible with the `R`-algebra structures, sends `algebraMap R A r` to the
pushforward of the Witt section of `r` along `algebraMap R T`. -/
private theorem map_wittSection_algebraMap {T : Type*} [CommRing T] [Algebra R T]
    (hA : IsDeltaMap p (algebraMap R A)) {i : A →+* T}
    (hi : i.comp (algebraMap R A) = algebraMap R T) (r : R) :
    TruncatedWittVector.map 2 i (wittSection p A (algebraMap R A r)) =
      TruncatedWittVector.map 2 (algebraMap R T) (wittSection p R r) := by
  rw [← hi, TruncatedWittVector.map_comp]
  simpa using congr_arg (TruncatedWittVector.map 2 i)
    (DFunLike.congr_fun ((isDeltaMap_iff_wittSection_comp _).1 hA) r)

/-- The ring section of the zeroth coordinate of `W₂(A ⊗[R] B)` induced by the Witt sections of
`A` and `B`. -/
private def tensorWittSection (hA : IsDeltaMap p (algebraMap R A))
    (hB : IsDeltaMap p (algebraMap R B)) :
    A ⊗[R] B →+* TruncatedWittVector p 2 (A ⊗[R] B) :=
  letI : Algebra R (TruncatedWittVector p 2 (A ⊗[R] B)) :=
    ((TruncatedWittVector.map 2 (algebraMap R (A ⊗[R] B))).comp (wittSection p R)).toAlgebra
  (Algebra.TensorProduct.productMap
    { toRingHom := (TruncatedWittVector.map 2 Algebra.TensorProduct.includeLeftRingHom).comp
        (wittSection p A)
      commutes' r := by
        have hi : (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := A) (B := B)).comp
            (algebraMap R A) = algebraMap R (A ⊗[R] B) := by
          rw [Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap, AlgHom.toRingHom_eq_coe,
            AlgHom.comp_algebraMap]
        simp [map_wittSection_algebraMap hA hi, RingHom.algebraMap_toAlgebra] }
    { toRingHom := (TruncatedWittVector.map 2
          (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B) : B →+* A ⊗[R] B)).comp
        (wittSection p B)
      commutes' r := by
        simp [map_wittSection_algebraMap hB (AlgHom.comp_algebraMap _),
          RingHom.algebraMap_toAlgebra] }).toRingHom

private theorem tensorWittSection_tmul (hA : IsDeltaMap p (algebraMap R A))
    (hB : IsDeltaMap p (algebraMap R B)) (a : A) (b : B) :
    tensorWittSection hA hB (a ⊗ₜ b) =
      TruncatedWittVector.map 2 Algebra.TensorProduct.includeLeftRingHom (wittSection p A a) *
        TruncatedWittVector.map 2
          (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B) : B →+* A ⊗[R] B)
          (wittSection p B b) := by
  simp [tensorWittSection, Algebra.TensorProduct.productMap_apply_tmul]

private theorem constantCoeff_comp_tensorWittSection (hA : IsDeltaMap p (algebraMap R A))
    (hB : IsDeltaMap p (algebraMap R B)) :
    (TruncatedWittVector.constantCoeff (p := p)).comp (tensorWittSection hA hB) =
      RingHom.id (A ⊗[R] B) := by
  refine RingHom.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    simp [tensorWittSection_tmul, TruncatedWittVector.constantCoeff_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

variable (p) in
/-- **The `δ`-structure on a tensor product** `A ⊗[R] B` of `δ`-rings over `δ`-maps `R → A` and
`R → B`: the unique one for which `a ↦ a ⊗ 1` and `b ↦ 1 ⊗ b` are `δ`-maps. -/
@[instance_reducible]
def tensorProduct (hA : IsDeltaMap p (algebraMap R A)) (hB : IsDeltaMap p (algebraMap R B)) :
    DeltaRing p (A ⊗[R] B) :=
  ofWittSection (tensorWittSection hA hB) (constantCoeff_comp_tensorWittSection hA hB)

variable (hA : IsDeltaMap p (algebraMap R A)) (hB : IsDeltaMap p (algebraMap R B))

/-- For `TauCeti.DeltaRing.tensorProduct`, `a ↦ a ⊗ 1` is a `δ`-map. -/
theorem isDeltaMap_includeLeft_tensorProduct :
    letI := tensorProduct p hA hB
    IsDeltaMap p (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := A) (B := B)) := by
  let := tensorProduct p hA hB
  rw [isDeltaMap_iff_wittSection_comp, tensorProduct, wittSection_ofWittSection]
  ext a : 1
  simp [tensorWittSection_tmul]

/-- For `TauCeti.DeltaRing.tensorProduct`, `b ↦ 1 ⊗ b` is a `δ`-map. -/
theorem isDeltaMap_includeRight_tensorProduct :
    letI := tensorProduct p hA hB
    IsDeltaMap p
      (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B) : B →+* A ⊗[R] B) := by
  let := tensorProduct p hA hB
  rw [isDeltaMap_iff_wittSection_comp, tensorProduct, wittSection_ofWittSection]
  ext b : 1
  simp [tensorWittSection_tmul]

omit [Fact p.Prime] [DeltaRing p R] in
/-- In a `δ`-structure on `A ⊗[R] B` for which both inclusions are `δ`-maps,
`δ (a ⊗ b) = a ^ p ⊗ δ b + δ a ⊗ b ^ p + p (δ a ⊗ δ b)`. -/
theorem delta_tmul_of_isDeltaMap [d : DeltaRing p (A ⊗[R] B)]
    (hl : IsDeltaMap p (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := A) (B := B)))
    (hr : IsDeltaMap p
      (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B) : B →+* A ⊗[R] B))
    (a : A) (b : B) :
    delta p (a ⊗ₜ[R] b) =
      (a ^ p) ⊗ₜ delta p b + delta p a ⊗ₜ (b ^ p) + (p : A ⊗[R] B) * (delta p a ⊗ₜ delta p b) := by
  have hab : a ⊗ₜ[R] b = (a ⊗ₜ[R] (1 : B)) * ((1 : A) ⊗ₜ[R] b) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hl' : delta p a ⊗ₜ[R] (1 : B) = delta p (a ⊗ₜ[R] (1 : B)) := hl.map_delta a
  have hr' : (1 : A) ⊗ₜ[R] delta p b = delta p ((1 : A) ⊗ₜ[R] b) := hr.map_delta b
  rw [hab, delta_mul, ← hl', ← hr']
  simp [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]

/-- For `TauCeti.DeltaRing.tensorProduct`,
`δ (a ⊗ b) = a ^ p ⊗ δ b + δ a ⊗ b ^ p + p (δ a ⊗ δ b)`. -/
theorem delta_tmul_tensorProduct (a : A) (b : B) :
    letI := tensorProduct p hA hB
    delta p (a ⊗ₜ[R] b) =
      (a ^ p) ⊗ₜ delta p b + delta p a ⊗ₜ (b ^ p) + (p : A ⊗[R] B) * (delta p a ⊗ₜ delta p b) :=
  delta_tmul_of_isDeltaMap (d := tensorProduct p hA hB)
    (isDeltaMap_includeLeft_tensorProduct hA hB) (isDeltaMap_includeRight_tensorProduct hA hB) a b

/-- For `TauCeti.DeltaRing.tensorProduct`, the Frobenius lift is `φ (a ⊗ b) = φ a ⊗ φ b`. -/
theorem frobenius_tmul_tensorProduct (a : A) (b : B) :
    letI := tensorProduct p hA hB
    frobenius p (A ⊗[R] B) (a ⊗ₜ[R] b) = frobenius p A a ⊗ₜ frobenius p B b := by
  let := tensorProduct p hA hB
  have hab : a ⊗ₜ[R] b = (a ⊗ₜ[R] (1 : B)) * ((1 : A) ⊗ₜ[R] b) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hl := (isDeltaMap_includeLeft_tensorProduct hA hB).map_frobenius a
  have hr := (isDeltaMap_includeRight_tensorProduct hA hB).map_frobenius b
  simp only [Algebra.TensorProduct.includeLeftRingHom_apply, AlgHom.coe_toRingHom,
    Algebra.TensorProduct.includeRight_apply] at hl hr
  rw [hab, map_mul, ← hl, ← hr, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- **Uniqueness of the `δ`-structure on a tensor product.** A `δ`-structure on `A ⊗[R] B` for
which `a ↦ a ⊗ 1` and `b ↦ 1 ⊗ b` are `δ`-maps is `TauCeti.DeltaRing.tensorProduct`. -/
theorem eq_tensorProduct (d : DeltaRing p (A ⊗[R] B))
    (hl : IsDeltaMap p (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := A) (B := B)))
    (hr : IsDeltaMap p
      (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B) : B →+* A ⊗[R] B)) :
    d = tensorProduct p hA hB := by
  ext x
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    rw [delta_tmul_of_isDeltaMap (d := d) hl hr,
      delta_tmul_of_isDeltaMap (d := tensorProduct p hA hB)
        (isDeltaMap_includeLeft_tensorProduct hA hB)
        (isDeltaMap_includeRight_tensorProduct hA hB)]
  | add x y hx hy => rw [@delta_add, @delta_add, hx, hy]

/-- **The tensor product is the pushout of `δ`-rings.** For `δ`-maps `f : A →ₐ[R] D` and
`g : B →ₐ[R] D` into a `δ`-ring `D`, the induced map `a ⊗ b ↦ f a * g b` is a `δ`-map for
`TauCeti.DeltaRing.tensorProduct`. -/
theorem isDeltaMap_productMap {D : Type*} [CommRing D] [Algebra R D] [DeltaRing p D]
    {f : A →ₐ[R] D} {g : B →ₐ[R] D} (hf : IsDeltaMap p (f : A →+* D))
    (hg : IsDeltaMap p (g : B →+* D)) :
    letI := tensorProduct p hA hB
    IsDeltaMap p (Algebra.TensorProduct.productMap f g : A ⊗[R] B →+* D) := by
  let := tensorProduct p hA hB
  refine ⟨fun x ↦ ?_⟩
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    have hf' := hf.map_delta a
    have hg' := hg.map_delta b
    simp only [AlgHom.coe_toRingHom] at hf' hg' ⊢
    rw [delta_tmul_tensorProduct, Algebra.TensorProduct.productMap_apply_tmul, delta_mul]
    simp only [map_add, map_mul, map_natCast, Algebra.TensorProduct.productMap_apply_tmul,
      map_pow, hf', hg']
    ring
  | add x y hx hy =>
    simp only [AlgHom.coe_toRingHom] at hx hy ⊢
    simp [delta_add, map_addCorrection, hx, hy]

end TauCeti.DeltaRing
