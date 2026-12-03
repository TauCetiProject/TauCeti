/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.Free
public import TauCeti.RingTheory.DeltaRing.TensorProduct

/-!
# Free `δ`-algebras over a `δ`-ring

Fix a prime `p`, a `δ`-ring `B` and a type `S`. The free `δ`-`B`-algebra on `S` is
`B ⊗[ℤ] FreeDeltaRing p S = B[x_{s,n} | s ∈ S, n ∈ ℕ]`, with the tensor product `δ`-structure
(`TauCeti.DeltaRing.tensorProduct`), so that `b ↦ b ⊗ 1` is a `δ`-map and
`δ x_{s,n} = x_{s,n+1}`. It is free on `S` among `δ`-rings under `B`: for a `δ`-ring `D` whose
structure map `B → D` is a `δ`-map, the `B`-algebra maps `FreeDeltaAlgebra p B S → D` that are
`δ`-maps correspond to functions `S → D`, by restriction to the generators `x_{s,0}`
(`TauCeti.FreeDeltaAlgebra.lift`). This is the construction used to freely `δ`-adjoin
elements to a `δ`-ring (Bhatt and Scholze, *Prisms and prismatic cohomology*, Lemma 2.11 and
Remark 2.7).

As for `TauCeti.FreeDeltaRing`, the free `δ`-algebra is a type synonym, here for
`B ⊗[ℤ] FreeDeltaRing p S`, so that its `δ`-structure is an instance only on the synonym.

## Main definitions

* `TauCeti.FreeDeltaAlgebra p B S`: the free `δ`-`B`-algebra on `S`, with generators
  `TauCeti.FreeDeltaAlgebra.X s n` standing for `x_{s,n}`.
* `TauCeti.FreeDeltaAlgebra.lift`: the universal property, `(S → D) ≃` the `B`-algebra maps
  `FreeDeltaAlgebra p B S →ₐ[B] D` that are `δ`-maps.

## Main results

* `TauCeti.FreeDeltaAlgebra.isDeltaMap_algebraMap`: the structure map `B → FreeDeltaAlgebra p B S`
  is a `δ`-map.
* `TauCeti.FreeDeltaAlgebra.delta_X`: `δ x_{s,n} = x_{s,n+1}`.
* `TauCeti.FreeDeltaAlgebra.frobenius_X`: `φ x_{s,n} = x_{s,n} ^ p + p * x_{s,n+1}`.
* `TauCeti.FreeDeltaAlgebra.lift_apply_X`: the `δ`-map attached to `f` sends `x_{s,n}` to
  `δ^[n] (f s)`.
* `TauCeti.FreeDeltaAlgebra.isDeltaMap_ext`: `B`-algebra `δ`-maps out of the free `δ`-algebra
  agreeing on every `x_{s,0}` are equal.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Remark 2.7 and Lemma 2.11.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti

open DeltaRing

/-- The free `δ`-algebra on a type `S` over a ring `B`, for the prime `p`: the polynomial ring
`B ⊗[ℤ] FreeDeltaRing p S = B[x_{s,n} | s ∈ S, n ∈ ℕ]`. When `B` is a `δ`-ring it carries the
tensor product `δ`-structure, with `δ x_{s,n} = x_{s,n+1}` (`TauCeti.FreeDeltaAlgebra.delta_X`),
and is free on `S` among `δ`-rings under `B` (`TauCeti.FreeDeltaAlgebra.lift`). -/
def FreeDeltaAlgebra (p : ℕ) (B : Type*) [CommRing B] (S : Type*) : Type _ :=
  B ⊗[ℤ] FreeDeltaRing p S

namespace FreeDeltaAlgebra

variable (p : ℕ) (B : Type*) [CommRing B] (S : Type*)

instance instCommRing : CommRing (FreeDeltaAlgebra p B S) :=
  inferInstanceAs (CommRing (B ⊗[ℤ] FreeDeltaRing p S))

instance instAlgebra : Algebra B (FreeDeltaAlgebra p B S) :=
  inferInstanceAs (Algebra B (B ⊗[ℤ] FreeDeltaRing p S))

/-- The free `δ`-algebra on `S` over `B` is the tensor product `B ⊗[ℤ] FreeDeltaRing p S`. -/
def equivTensorProduct : FreeDeltaAlgebra p B S ≃ₐ[B] B ⊗[ℤ] FreeDeltaRing p S :=
  AlgEquiv.refl

variable {p B S}

/-- The generator `x_{s,n}` of the free `δ`-algebra, the image of the generator of the free
`δ`-ring. -/
def X (s : S) (n : ℕ) : FreeDeltaAlgebra p B S :=
  (equivTensorProduct p B S).symm ((1 : B) ⊗ₜ FreeDeltaRing.X s n)

/-- The identification with the tensor product sends `x_{s,n}` to `1 ⊗ x_{s,n}`. -/
@[simp]
theorem equivTensorProduct_X (s : S) (n : ℕ) :
    equivTensorProduct p B S (X s n) = (1 : B) ⊗ₜ FreeDeltaRing.X s n :=
  (equivTensorProduct p B S).apply_symm_apply _

variable [Fact p.Prime] [DeltaRing p B]

private theorem isDeltaMap_algebraMap_int (A : Type*) [CommRing A] [DeltaRing p A] :
    IsDeltaMap p (algebraMap ℤ A) := by
  rw [algebraMap_int_eq]
  exact isDeltaMap_intCastRingHom

variable (p B S) in
/-- The `δ`-structure of the free `δ`-algebra: the tensor product `δ`-structure on
`B ⊗[ℤ] FreeDeltaRing p S`. -/
@[instance_reducible]
def instDeltaRing : DeltaRing p (FreeDeltaAlgebra p B S) :=
  DeltaRing.tensorProduct p (isDeltaMap_algebraMap_int B)
    (isDeltaMap_algebraMap_int (FreeDeltaRing p S))

attribute [instance] instDeltaRing

/-- The structure map `B → FreeDeltaAlgebra p B S` is a `δ`-map. -/
theorem isDeltaMap_algebraMap : IsDeltaMap p (algebraMap B (FreeDeltaAlgebra p B S)) :=
  isDeltaMap_includeLeft_tensorProduct (isDeltaMap_algebraMap_int B)
    (isDeltaMap_algebraMap_int (FreeDeltaRing p S))

/-- The inclusion of the free `δ`-ring, `x_{s,n} ↦ x_{s,n}`, is a `δ`-map. -/
theorem isDeltaMap_includeRight :
    IsDeltaMap p ((equivTensorProduct p B S).symm.toRingHom.comp
      (Algebra.TensorProduct.includeRight (R := ℤ) (A := B) (B := FreeDeltaRing p S) :
        FreeDeltaRing p S →+* B ⊗[ℤ] FreeDeltaRing p S)) :=
  isDeltaMap_includeRight_tensorProduct (isDeltaMap_algebraMap_int B)
    (isDeltaMap_algebraMap_int (FreeDeltaRing p S))

/-- `δ x_{s,n} = x_{s,n+1}` in the free `δ`-algebra. -/
@[simp]
theorem delta_X (s : S) (n : ℕ) :
    delta p (X s n : FreeDeltaAlgebra p B S) = X s (n + 1) := by
  have h := (isDeltaMap_includeRight (p := p) (B := B)).map_delta (FreeDeltaRing.X s n)
  simp only [RingHom.coe_comp, Function.comp_apply, FreeDeltaRing.delta_X] at h
  exact h.symm

/-- `δ^[k] x_{s,n} = x_{s,n+k}` in the free `δ`-algebra. -/
@[simp]
theorem delta_iterate_X (s : S) (n k : ℕ) :
    (delta p)^[k] (X s n : FreeDeltaAlgebra p B S) = X s (n + k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, delta_X, add_assoc]

/-- The Frobenius of the free `δ`-algebra: `φ x_{s,n} = x_{s,n} ^ p + p * x_{s,n+1}`. -/
@[simp]
theorem frobenius_X (s : S) (n : ℕ) :
    frobenius p (FreeDeltaAlgebra p B S) (X s n) =
      X s n ^ p + (p : FreeDeltaAlgebra p B S) * X s (n + 1) := by
  rw [frobenius_apply, delta_X]

section Lift

variable {D : Type*} [CommRing D] [DeltaRing p D] [Algebra B D]

omit [Fact p.Prime] [DeltaRing p B] [DeltaRing p D] in
/-- A `B`-algebra map out of the free `δ`-algebra is determined by its values on the image of
the free `δ`-ring. -/
private theorem algHom_ext {f g : FreeDeltaAlgebra p B S →ₐ[B] D}
    (h : ∀ y : FreeDeltaRing p S, f ((equivTensorProduct p B S).symm (1 ⊗ₜ y)) =
      g ((equivTensorProduct p B S).symm (1 ⊗ₜ y))) : f = g := by
  refine AlgHom.ext fun x => ?_
  obtain ⟨x, rfl⟩ := (equivTensorProduct p B S).symm.surjective x
  induction x using TensorProduct.inductionOn with
  | tmul b y =>
    have hb : (equivTensorProduct p B S).symm (b ⊗ₜ y) =
        algebraMap B _ b * (equivTensorProduct p B S).symm (1 ⊗ₜ y) := by
      rw [← (equivTensorProduct p B S).symm.commutes b, ← map_mul,
        Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        Algebra.algebraMap_self_apply, mul_one]
    rw [hb, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, h]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Two `B`-algebra maps out of the free `δ`-algebra that are `δ`-maps and agree on every
generator `x_{s,0}` are equal. -/
theorem isDeltaMap_ext {f g : FreeDeltaAlgebra p B S →ₐ[B] D}
    (hf : IsDeltaMap p (f : FreeDeltaAlgebra p B S →+* D))
    (hg : IsDeltaMap p (g : FreeDeltaAlgebra p B S →+* D))
    (h : ∀ s, f (X s 0) = g (X s 0)) : f = g := by
  have hr := FreeDeltaRing.isDeltaMap_ext (hf.comp isDeltaMap_includeRight)
    (hg.comp isDeltaMap_includeRight) fun s => h s
  exact algHom_ext fun y => RingHom.congr_fun hr y

variable (p B) in
/-- The `B`-algebra map out of the free `δ`-algebra attached to `f : S → D`, sending `x_{s,n}`
to `δ^[n] (f s)`. -/
private def liftAlgHom (f : S → D) : FreeDeltaAlgebra p B S →ₐ[B] D :=
  (Algebra.TensorProduct.lift (Algebra.ofId B D)
    (FreeDeltaRing.lift p S D f).val.toIntAlgHom fun _ _ => Commute.all _ _).comp
    (equivTensorProduct p B S).toAlgHom

variable (hD : IsDeltaMap p (algebraMap B D))
include hD

private theorem isDeltaMap_liftAlgHom (f : S → D) :
    IsDeltaMap p (liftAlgHom p B f : FreeDeltaAlgebra p B S →+* D) :=
  isDeltaMap_productMap (isDeltaMap_algebraMap_int B)
    (isDeltaMap_algebraMap_int (FreeDeltaRing p S))
    (f := (Algebra.ofId B D).restrictScalars ℤ)
    (g := (FreeDeltaRing.lift p S D f).val.toIntAlgHom) hD (FreeDeltaRing.lift p S D f).property

omit hD [DeltaRing p B] in
private theorem liftAlgHom_X (f : S → D) (s : S) (n : ℕ) :
    liftAlgHom p B f (X s n) = (delta p)^[n] (f s) := by
  change Algebra.TensorProduct.lift (Algebra.ofId B D)
    (FreeDeltaRing.lift p S D f).val.toIntAlgHom (fun _ _ => Commute.all _ _)
    ((1 : B) ⊗ₜ[ℤ] FreeDeltaRing.X s n) = _
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  exact FreeDeltaRing.lift_apply_X f s n

variable (p B S) in
/-- **The universal property of the free `δ`-algebra.** For a `δ`-ring `D` whose structure map
`B → D` is a `δ`-map, the `B`-algebra maps `FreeDeltaAlgebra p B S →ₐ[B] D` that are `δ`-maps
correspond to functions `S → D`. The map attached to `f` sends `x_{s,n}` to `δ^[n] (f s)`
(`lift_apply_X`), and a map corresponds to its values on the generators `x_{s,0}`
(`lift_symm_apply`). -/
def lift : (S → D) ≃
    {f : FreeDeltaAlgebra p B S →ₐ[B] D // IsDeltaMap p (f : FreeDeltaAlgebra p B S →+* D)} where
  toFun f := ⟨liftAlgHom p B f, isDeltaMap_liftAlgHom hD f⟩
  invFun f s := f.val (X s 0)
  left_inv f := funext fun s => by
    simp only [liftAlgHom_X, Function.iterate_zero_apply]
  right_inv f := Subtype.ext <| isDeltaMap_ext (isDeltaMap_liftAlgHom hD _) f.property fun s => by
    simp only [liftAlgHom_X, Function.iterate_zero_apply]

/-- The `δ`-map attached to `f : S → D` sends `x_{s,n}` to `δ^[n] (f s)`. -/
@[simp]
theorem lift_apply_X (f : S → D) (s : S) (n : ℕ) :
    (lift p B S hD f).val (X s n) = (delta p)^[n] (f s) :=
  liftAlgHom_X f s n

/-- The function attached to a `δ`-map out of the free `δ`-algebra is its restriction to the
generators `x_{s,0}`. -/
@[simp]
theorem lift_symm_apply
    (f : {f : FreeDeltaAlgebra p B S →ₐ[B] D // IsDeltaMap p (f : FreeDeltaAlgebra p B S →+* D)})
    (s : S) :
    (lift p B S hD).symm f s = f.val (X s 0) :=
  (rfl)

end Lift

end FreeDeltaAlgebra

end TauCeti
