/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.RingTheory.DeltaRing.WittSection

/-!
# Products and tensor products of `δ`-rings

Products and pushouts of `δ`-rings are computed on the underlying rings (Bhatt and Scholze,
*Prisms and prismatic cohomology*, Remark 2.7).

* The product `A × B` of `δ`-rings carries the coordinatewise `δ`-structure
  (`TauCeti.DeltaRing.instDeltaRingProd`); the projections are `δ`-maps, and a pair of `δ`-maps
  into `A` and `B` is a `δ`-map into `A × B`.
* For `δ`-maps `R → A` and `R → B`, the tensor product `A ⊗[R] B` carries a unique `δ`-structure
  for which `a ↦ a ⊗ 1` and `b ↦ 1 ⊗ b` are `δ`-maps (`TauCeti.DeltaRing.tensorProduct`,
  `TauCeti.DeltaRing.eq_tensorProduct`), and it is the pushout among `δ`-rings: a pair of
  `δ`-maps out of `A` and `B` agreeing on `R` induces a `δ`-map out of `A ⊗[R] B`
  (`TauCeti.DeltaRing.isDeltaMap_productMap`).

No hypothesis on `p`-torsion is needed. The `δ`-structure on the tensor product is built from the
length-two Witt-vector sections of `TauCeti.DeltaRing.wittSection`: the sections of `A` and `B`,
pushed into `W₂(A ⊗[R] B)`, agree on `R` and so induce a ring section of the zeroth coordinate of
`W₂(A ⊗[R] B)`, which is a `δ`-structure (`TauCeti.DeltaRing.ofWittSection`). Its value on a pure
tensor is `δ(a ⊗ b) = a ^ p ⊗ δ b + δ a ⊗ b ^ p + p (δ a ⊗ δ b)`
(`TauCeti.DeltaRing.delta_tmul_tensorProduct`).

## Main definitions

* `TauCeti.DeltaRing.instDeltaRingProd`: the coordinatewise `δ`-structure on `A × B`.
* `TauCeti.DeltaRing.tensorProduct`: the `δ`-structure on `A ⊗[R] B`.

## Main results

* `TauCeti.DeltaRing.isDeltaMap_fst`, `TauCeti.DeltaRing.isDeltaMap_snd`,
  `TauCeti.DeltaRing.IsDeltaMap.prod`: the universal property of the product.
* `TauCeti.DeltaRing.isDeltaMap_includeLeft_tensorProduct`,
  `TauCeti.DeltaRing.isDeltaMap_includeRight_tensorProduct`: the inclusions are `δ`-maps.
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

variable {p : ℕ}

/-! ### Products -/

section Prod

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [DeltaRing p A] [DeltaRing p B]

/-- The coordinatewise `δ`-structure on the product of two `δ`-rings. -/
instance instDeltaRingProd : DeltaRing p (A × B) where
  delta x := (delta p x.1, delta p x.2)
  delta_zero := by simp
  delta_one := by simp
  delta_add x y := by
    ext
    · change delta p (x.1 + y.1) = delta p x.1 + delta p y.1 + RingHom.fst A B (addCorrection p x y)
      rw [delta_add, map_addCorrection]
      rfl
    · change delta p (x.2 + y.2) = delta p x.2 + delta p y.2 + RingHom.snd A B (addCorrection p x y)
      rw [delta_add, map_addCorrection]
      rfl
  delta_mul x y := by
    ext
    · simp [delta_mul]
    · simp [delta_mul]

/-- `δ` on `A × B` is computed coordinatewise. -/
@[simp]
theorem delta_prod (x : A × B) : delta p x = (delta p x.1, delta p x.2) :=
  (rfl)

/-- The first projection `A × B → A` is a `δ`-map. -/
theorem isDeltaMap_fst : IsDeltaMap p (RingHom.fst A B) :=
  ⟨fun _ ↦ rfl⟩

/-- The second projection `A × B → B` is a `δ`-map. -/
theorem isDeltaMap_snd : IsDeltaMap p (RingHom.snd A B) :=
  ⟨fun _ ↦ rfl⟩

/-- A pair of `δ`-maps `C → A` and `C → B` is a `δ`-map `C → A × B`. -/
theorem IsDeltaMap.prod [DeltaRing p C] {f : C →+* A} {g : C →+* B} (hf : IsDeltaMap p f)
    (hg : IsDeltaMap p g) : IsDeltaMap p (f.prod g) :=
  ⟨fun x ↦ by simp [hf.map_delta, hg.map_delta]⟩

end Prod

/-! ### Tensor products -/

section TensorProduct

variable [Fact p.Prime] {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [DeltaRing p R] [DeltaRing p A] [DeltaRing p B]

omit [Fact p.Prime] [DeltaRing p A] [DeltaRing p B] [DeltaRing p R] in
private theorem includeLeftRingHom_comp_algebraMap :
    (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := A) (B := B)).comp
      (algebraMap R A) = algebraMap R (A ⊗[R] B) := by
  ext r
  simp [Algebra.TensorProduct.algebraMap_apply]

omit [Fact p.Prime] [DeltaRing p A] [DeltaRing p B] [DeltaRing p R] in
private theorem includeRight_comp_algebraMap :
    (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)).toRingHom.comp
      (algebraMap R B) = algebraMap R (A ⊗[R] B) := by
  ext r
  simp [Algebra.algebraMap_eq_smul_one]

/-- The Witt section of a `δ`-ring `A` over `R`, pushed into `W₂(T)` along a ring map
`i : A → T`, sends `algebraMap R A r` to the pushforward of the Witt section of `r`. -/
private theorem map_wittSection_algebraMap {T : Type*} [CommRing T]
    (hA : IsDeltaMap p (algebraMap R A)) (i : A →+* T) (r : R) :
    TruncatedWittVector.map 2 i (wittSection p A (algebraMap R A r)) =
      TruncatedWittVector.map 2 (i.comp (algebraMap R A)) (wittSection p R r) := by
  rw [← RingHom.comp_apply (wittSection p A), (isDeltaMap_iff_wittSection_comp _).1 hA,
    RingHom.comp_apply, ← RingHom.comp_apply (TruncatedWittVector.map 2 i),
    ← TruncatedWittVector.map_comp]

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
        rw [RingHom.toFun_eq_coe, RingHom.comp_apply, map_wittSection_algebraMap hA,
          includeLeftRingHom_comp_algebraMap]
        rfl }
    { toRingHom := (TruncatedWittVector.map 2
          (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)).toRingHom).comp
        (wittSection p B)
      commutes' r := by
        rw [RingHom.toFun_eq_coe, RingHom.comp_apply, map_wittSection_algebraMap hB,
          includeRight_comp_algebraMap]
        rfl }).toRingHom

private theorem tensorWittSection_tmul (hA : IsDeltaMap p (algebraMap R A))
    (hB : IsDeltaMap p (algebraMap R B)) (a : A) (b : B) :
    tensorWittSection hA hB (a ⊗ₜ b) =
      TruncatedWittVector.map 2 Algebra.TensorProduct.includeLeftRingHom (wittSection p A a) *
        TruncatedWittVector.map 2
          (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)).toRingHom
          (wittSection p B b) :=
  (rfl)

private theorem constantCoeff_comp_tensorWittSection (hA : IsDeltaMap p (algebraMap R A))
    (hB : IsDeltaMap p (algebraMap R B)) :
    (TruncatedWittVector.constantCoeff (p := p)).comp (tensorWittSection hA hB) =
      RingHom.id (A ⊗[R] B) := by
  refine RingHom.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    rw [RingHom.comp_apply, tensorWittSection_tmul, map_mul,
      TruncatedWittVector.constantCoeff_map, TruncatedWittVector.constantCoeff_map,
      ← RingHom.comp_apply TruncatedWittVector.constantCoeff (wittSection p A),
      ← RingHom.comp_apply TruncatedWittVector.constantCoeff (wittSection p B),
      constantCoeff_comp_wittSection, constantCoeff_comp_wittSection]
    simp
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
  rw [RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply, tensorWittSection_tmul,
    map_one, map_one, mul_one, RingHom.comp_apply]

/-- For `TauCeti.DeltaRing.tensorProduct`, `b ↦ 1 ⊗ b` is a `δ`-map. -/
theorem isDeltaMap_includeRight_tensorProduct :
    letI := tensorProduct p hA hB
    IsDeltaMap p (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)).toRingHom := by
  let := tensorProduct p hA hB
  rw [isDeltaMap_iff_wittSection_comp, tensorProduct, wittSection_ofWittSection]
  ext b : 1
  rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    Algebra.TensorProduct.includeRight_apply, tensorWittSection_tmul, map_one, map_one, one_mul,
    RingHom.comp_apply]
  rfl

omit [Fact p.Prime] [DeltaRing p R] in
/-- In a `δ`-structure on `A ⊗[R] B` for which both inclusions are `δ`-maps,
`δ (a ⊗ b) = a ^ p ⊗ δ b + δ a ⊗ b ^ p + p (δ a ⊗ δ b)`. -/
theorem delta_tmul_of_isDeltaMap [d : DeltaRing p (A ⊗[R] B)]
    (hl : IsDeltaMap p (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := A) (B := B)))
    (hr : IsDeltaMap p (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)).toRingHom)
    (a : A) (b : B) :
    delta p (a ⊗ₜ[R] b) =
      (a ^ p) ⊗ₜ delta p b + delta p a ⊗ₜ (b ^ p) + (p : A ⊗[R] B) * (delta p a ⊗ₜ delta p b) := by
  have hab : a ⊗ₜ[R] b = (a ⊗ₜ[R] (1 : B)) * ((1 : A) ⊗ₜ[R] b) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hl' : delta p a ⊗ₜ[R] (1 : B) = delta p (a ⊗ₜ[R] (1 : B)) := hl.map_delta a
  have hr' : (1 : A) ⊗ₜ[R] delta p b = delta p ((1 : A) ⊗ₜ[R] b) := hr.map_delta b
  rw [hab, delta_mul, ← hl', ← hr', Algebra.TensorProduct.tmul_pow,
    Algebra.TensorProduct.tmul_pow, one_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul]
  simp only [mul_one, one_mul]

/-- For `TauCeti.DeltaRing.tensorProduct`,
`δ (a ⊗ b) = a ^ p ⊗ δ b + δ a ⊗ b ^ p + p (δ a ⊗ δ b)`. -/
theorem delta_tmul_tensorProduct (a : A) (b : B) :
    letI := tensorProduct p hA hB
    delta p (a ⊗ₜ[R] b) =
      (a ^ p) ⊗ₜ delta p b + delta p a ⊗ₜ (b ^ p) + (p : A ⊗[R] B) * (delta p a ⊗ₜ delta p b) :=
  delta_tmul_of_isDeltaMap (d := tensorProduct p hA hB)
    (isDeltaMap_includeLeft_tensorProduct hA hB) (isDeltaMap_includeRight_tensorProduct hA hB) a b

/-- **Uniqueness of the `δ`-structure on a tensor product.** A `δ`-structure on `A ⊗[R] B` for
which `a ↦ a ⊗ 1` and `b ↦ 1 ⊗ b` are `δ`-maps is `TauCeti.DeltaRing.tensorProduct`. -/
theorem eq_tensorProduct (d : DeltaRing p (A ⊗[R] B))
    (hl : IsDeltaMap p (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := A) (B := B)))
    (hr : IsDeltaMap p (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)).toRingHom) :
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
    {f : A →ₐ[R] D} {g : B →ₐ[R] D} (hf : IsDeltaMap p f.toRingHom)
    (hg : IsDeltaMap p g.toRingHom) :
    letI := tensorProduct p hA hB
    IsDeltaMap p (Algebra.TensorProduct.productMap f g).toRingHom := by
  let := tensorProduct p hA hB
  refine ⟨fun x ↦ ?_⟩
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    have hf' := hf.map_delta a
    have hg' := hg.map_delta b
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at hf' hg' ⊢
    rw [delta_tmul_tensorProduct, Algebra.TensorProduct.productMap_apply_tmul, delta_mul]
    simp only [map_add, map_mul, map_natCast, Algebra.TensorProduct.productMap_apply_tmul,
      map_pow, hf', hg']
    ring
  | add x y hx hy =>
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at hx hy ⊢
    rw [delta_add, map_add, map_add, map_add, hx, hy, delta_add, map_addCorrection]

end TensorProduct

end TauCeti.DeltaRing
