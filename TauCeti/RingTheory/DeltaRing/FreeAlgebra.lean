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
* `TauCeti.FreeDeltaAlgebra.ofFreeDeltaRing`: the inclusion of the free `δ`-ring, a `δ`-map
  (`TauCeti.FreeDeltaAlgebra.isDeltaMap_ofFreeDeltaRing`).
* `TauCeti.FreeDeltaAlgebra.lift`: the universal property, `(S → D) ≃` the `B`-algebra maps
  `FreeDeltaAlgebra p B S →ₐ[B] D` that are `δ`-maps.

## Main results

* `TauCeti.FreeDeltaAlgebra.isDeltaMap_algebraMap`: the structure map `B → FreeDeltaAlgebra p B S`
  is a `δ`-map.
* `TauCeti.FreeDeltaAlgebra.delta_X`: `δ x_{s,n} = x_{s,n+1}`.
* `TauCeti.FreeDeltaAlgebra.frobenius_X`: `φ x_{s,n} = x_{s,n} ^ p + p * x_{s,n+1}`.
* `TauCeti.FreeDeltaAlgebra.lift_apply_X`: the `δ`-map attached to `f` sends `x_{s,n}` to
  `δ^[n] (f s)`.
* `TauCeti.FreeDeltaAlgebra.algHom_ext`: `B`-algebra maps out of the free `δ`-algebra agreeing
  on every `x_{s,n}` are equal.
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

/-- The free `δ`-algebra over `B` is a free `B`-module, as the free `δ`-ring is one over `ℤ`. -/
instance instFree : Module.Free B (FreeDeltaAlgebra p B S) :=
  .of_equiv (equivTensorProduct p B S).symm.toLinearEquiv

/-- The free `δ`-algebra over `B` is faithfully flat, even if `B` is the zero ring. -/
instance instFaithfullyFlat : Module.FaithfullyFlat B (FreeDeltaAlgebra p B S) :=
  .of_linearEquiv _ _ (equivTensorProduct p B S).toLinearEquiv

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

variable (B) in
/-- The inclusion of the free `δ`-ring, `x_{s,n} ↦ x_{s,n}`, as the ring homomorphism
`y ↦ 1 ⊗ y`. -/
def ofFreeDeltaRing : FreeDeltaRing p S →+* FreeDeltaAlgebra p B S :=
  (equivTensorProduct p B S).symm.toRingHom.comp
    (Algebra.TensorProduct.includeRight (R := ℤ) (A := B) (B := FreeDeltaRing p S) :
      FreeDeltaRing p S →+* B ⊗[ℤ] FreeDeltaRing p S)

/-- The inclusion of the free `δ`-ring sends `x_{s,n}` to `x_{s,n}`. -/
@[simp]
theorem ofFreeDeltaRing_X (s : S) (n : ℕ) :
    ofFreeDeltaRing B (FreeDeltaRing.X (p := p) s n) = X s n := by
  simp [ofFreeDeltaRing, X]

/-- Two `B`-algebra maps out of the free `δ`-algebra agreeing on every generator `x_{s,n}` are
equal. -/
@[ext]
theorem algHom_ext {D : Type*} [Semiring D] [Algebra B D] {f g : FreeDeltaAlgebra p B S →ₐ[B] D}
    (h : ∀ s n, f (X s n) = g (X s n)) : f = g := by
  have hr := FreeDeltaRing.ringHom_ext
    (f := (f : FreeDeltaAlgebra p B S →+* D).comp (ofFreeDeltaRing B))
    (g := (g : FreeDeltaAlgebra p B S →+* D).comp (ofFreeDeltaRing B))
    fun s n => by simpa using h s n
  -- On `B ⊗ 1` both maps are the structure map `B → D`, and on `1 ⊗ FreeDeltaRing p S` they
  -- agree by `hr`. (`Algebra.TensorProduct.ext` would need `Algebra ℤ D`, which a semiring `D`
  -- does not carry.)
  have := Algebra.TensorProduct.ringHom_ext
    (f := (f : FreeDeltaAlgebra p B S →+* D).comp (equivTensorProduct p B S).symm.toRingHom)
    (g := (g : FreeDeltaAlgebra p B S →+* D).comp (equivTensorProduct p B S).symm.toRingHom)
    (RingHom.ext fun b => by
      have hb : algebraMap B (B ⊗[ℤ] FreeDeltaRing p S) b = b ⊗ₜ 1 := by
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply]
      simp only [RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply, ← hb]
      simp only [RingEquiv.toRingHom_eq_coe, AlgEquiv.coe_toRingEquiv,
        AlgEquiv.commutes, RingHom.coe_coe, AlgHom.commutes])
    hr
  exact AlgHom.ext fun x => by simpa using RingHom.congr_fun this (equivTensorProduct p B S x)

variable [Fact p.Prime] [DeltaRing p B]

variable (p B S) in
/-- The tensor product `δ`-structure on `B ⊗[ℤ] FreeDeltaRing p S`, a local instance in this
file. -/
@[instance_reducible]
private def tensorDeltaRing : DeltaRing p (B ⊗[ℤ] FreeDeltaRing p S) :=
  DeltaRing.tensorProduct p isDeltaMap_algebraMap_int isDeltaMap_algebraMap_int

attribute [local instance] tensorDeltaRing

variable (p B S) in
/-- The `δ`-structure of the free `δ`-algebra: the tensor product `δ`-structure on
`B ⊗[ℤ] FreeDeltaRing p S`. -/
@[instance_reducible]
def instDeltaRing : DeltaRing p (FreeDeltaAlgebra p B S) :=
  tensorDeltaRing p B S

attribute [instance] instDeltaRing

/-- The identification with the tensor product is a `δ`-map in both directions, since the
`δ`-structure of the free `δ`-algebra is by definition the tensor product `δ`-structure. -/
private theorem isDeltaMap_equivTensorProduct :
    IsDeltaMap p (equivTensorProduct p B S).toRingHom ∧
      IsDeltaMap p (equivTensorProduct p B S).symm.toRingHom :=
  ⟨⟨fun _ => rfl⟩, ⟨fun _ => rfl⟩⟩

/-- The structure map `B → FreeDeltaAlgebra p B S` is a `δ`-map. -/
theorem isDeltaMap_algebraMap : IsDeltaMap p (algebraMap B (FreeDeltaAlgebra p B S)) := by
  have h : algebraMap B (FreeDeltaAlgebra p B S) =
      (equivTensorProduct p B S).symm.toRingHom.comp
        Algebra.TensorProduct.includeLeftRingHom := by
    ext b
    simp
  rw [h]
  exact isDeltaMap_equivTensorProduct.2.comp
    (isDeltaMap_includeLeft_tensorProduct isDeltaMap_algebraMap_int isDeltaMap_algebraMap_int)

/-- `δ` of a scalar `b` in the free `δ`-algebra is the scalar `δ b`. -/
@[simp]
theorem delta_algebraMap (b : B) :
    delta p (algebraMap B (FreeDeltaAlgebra p B S) b) = algebraMap B _ (delta p b) :=
  (isDeltaMap_algebraMap.map_delta b).symm

/-- The inclusion of the free `δ`-ring, `x_{s,n} ↦ x_{s,n}`, is a `δ`-map. -/
theorem isDeltaMap_ofFreeDeltaRing : IsDeltaMap p (ofFreeDeltaRing (p := p) B (S := S)) := by
  rw [ofFreeDeltaRing]
  exact isDeltaMap_equivTensorProduct.2.comp
    (isDeltaMap_includeRight_tensorProduct isDeltaMap_algebraMap_int isDeltaMap_algebraMap_int)

/-- `δ x_{s,n} = x_{s,n+1}` in the free `δ`-algebra. -/
@[simp]
theorem delta_X (s : S) (n : ℕ) :
    delta p (X s n : FreeDeltaAlgebra p B S) = X s (n + 1) := by
  simpa using ((isDeltaMap_ofFreeDeltaRing (p := p) (B := B)).map_delta (FreeDeltaRing.X s n)).symm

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

/-- Two `B`-algebra maps out of the free `δ`-algebra that are `δ`-maps and agree on every
generator `x_{s,0}` are equal. -/
theorem isDeltaMap_ext {f g : FreeDeltaAlgebra p B S →ₐ[B] D}
    (hf : IsDeltaMap p (f : FreeDeltaAlgebra p B S →+* D))
    (hg : IsDeltaMap p (g : FreeDeltaAlgebra p B S →+* D))
    (h : ∀ s, f (X s 0) = g (X s 0)) : f = g := by
  have hr := FreeDeltaRing.isDeltaMap_ext (hf.comp isDeltaMap_ofFreeDeltaRing)
    (hg.comp isDeltaMap_ofFreeDeltaRing) fun s => by simpa using h s
  exact algHom_ext fun s n => by simpa using RingHom.congr_fun hr (FreeDeltaRing.X s n)

omit [Algebra B D] in
/-- Two ring homomorphisms out of the free `δ`-algebra that are `δ`-maps and agree on the base and
on every generator `x_{s,0}` are equal. This is `TauCeti.FreeDeltaAlgebra.isDeltaMap_ext` without a
`B`-algebra structure on the target. -/
theorem isDeltaMap_ringHom_ext {f g : FreeDeltaAlgebra p B S →+* D} (hf : IsDeltaMap p f)
    (hg : IsDeltaMap p g) (hB : f.comp (algebraMap B _) = g.comp (algebraMap B _))
    (h : ∀ s, f (X s 0) = g (X s 0)) : f = g := by
  -- Both are `B`-linear, for the action of `B` on `D` through `f`.
  let _ : Algebra B D := (f.comp (algebraMap B _)).toAlgebra
  let f' : FreeDeltaAlgebra p B S →ₐ[B] D := { f with commutes' := fun _ ↦ rfl }
  let g' : FreeDeltaAlgebra p B S →ₐ[B] D :=
    { g with commutes' := fun b ↦ (RingHom.congr_fun hB b).symm }
  exact congrArg AlgHom.toRingHom (isDeltaMap_ext (f := f') (g := g') hf hg h)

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
    IsDeltaMap p (liftAlgHom p B f : FreeDeltaAlgebra p B S →+* D) := by
  -- On the tensor product, `liftAlgHom` is the product map of `B → D` and the lift of `f`.
  have h : (liftAlgHom p B f : FreeDeltaAlgebra p B S →+* D) =
      (Algebra.TensorProduct.productMap ((Algebra.ofId B D).restrictScalars ℤ)
        (FreeDeltaRing.lift p S D f).val.toIntAlgHom : B ⊗[ℤ] FreeDeltaRing p S →+* D).comp
        (equivTensorProduct p B S).toRingHom := by
    ext x
    simp only [liftAlgHom, RingHom.coe_comp, Function.comp_apply, AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom, RingEquiv.toRingHom_eq_coe, AlgEquiv.coe_toRingEquiv,
      RingHom.coe_coe]
    induction equivTensorProduct p B S x using TensorProduct.inductionOn with
    | tmul b y => simp
    | add y z hy hz => rw [map_add, map_add, hy, hz]
  rw [h]
  exact (isDeltaMap_productMap isDeltaMap_algebraMap_int isDeltaMap_algebraMap_int hD
    (FreeDeltaRing.lift p S D f).property).comp isDeltaMap_equivTensorProduct.1

omit hD [DeltaRing p B] in
private theorem liftAlgHom_X (f : S → D) (s : S) (n : ℕ) :
    liftAlgHom p B f (X s n) = (delta p)^[n] (f s) := by
  simp [liftAlgHom, FreeDeltaRing.lift_apply_X]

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
