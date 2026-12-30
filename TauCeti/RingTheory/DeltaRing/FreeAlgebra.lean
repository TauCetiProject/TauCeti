/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.Free
public import TauCeti.RingTheory.DeltaRing.TensorProduct.Basic
public import TauCeti.RingTheory.MvPolynomial.WeightFiltration
import Mathlib.RingTheory.TensorProduct.MvPolynomial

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
* `TauCeti.FreeDeltaAlgebra.equivMvPolynomial`: its identification with
  `MvPolynomial (S × ℕ) B`.
* `TauCeti.FreeDeltaAlgebra.ofFreeDeltaRing`: the inclusion of the free `δ`-ring, a `δ`-map
  (`TauCeti.FreeDeltaAlgebra.isDeltaMap_ofFreeDeltaRing`).
* `TauCeti.FreeDeltaAlgebra.lift`: the universal property, `(S → D) ≃` the `B`-algebra maps
  `FreeDeltaAlgebra p B S →ₐ[B] D` that are `δ`-maps.

## Main results

* `TauCeti.FreeDeltaAlgebra.isDeltaMap_algebraMap`: the structure map `B → FreeDeltaAlgebra p B S`
  is a `δ`-map.
* `TauCeti.FreeDeltaAlgebra.delta_X`: `δ x_{s,n} = x_{s,n+1}`.
* `TauCeti.FreeDeltaAlgebra.frobenius_X`: `φ x_{s,n} = x_{s,n} ^ p + p * x_{s,n+1}`.
* `TauCeti.FreeDeltaAlgebra.equivMvPolynomial_delta_mem_weightFiltration`: if the weight of
  `x_{s,n+1}` is at most `p` times that of `x_{s,n}`, then `δ` multiplies weight bounds by `p`.
* `TauCeti.FreeDeltaAlgebra.lift_apply_X`: the `δ`-map attached to `f` sends `x_{s,n}` to
  `δ^[n] (f s)`; on polynomials it is evaluation at these elements
  (`TauCeti.FreeDeltaAlgebra.lift_apply_eq_aeval_equivMvPolynomial`).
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

variable (p B S) in
/-- The free `δ`-algebra on `S` over `B` is the polynomial ring `B[x_{s,n} | s ∈ S, n ∈ ℕ]`. -/
def equivMvPolynomial : FreeDeltaAlgebra p B S ≃ₐ[B] MvPolynomial (S × ℕ) B :=
  (equivTensorProduct p B S).trans <|
    (Algebra.TensorProduct.congr AlgEquiv.refl
      (FreeDeltaRing.equivMvPolynomial p S).toIntAlgEquiv).trans <|
      MvPolynomial.algebraTensorAlgEquiv ℤ B

/-- The identification with the polynomial ring sends `x_{s,n}` to the variable `X (s, n)`. -/
@[simp]
theorem equivMvPolynomial_X (s : S) (n : ℕ) :
    equivMvPolynomial p B S (X s n) = MvPolynomial.X (s, n) := by
  simp [equivMvPolynomial]

/-- The variable `X (s, n)` of the polynomial ring is the generator `x_{s,n}`. -/
@[simp]
theorem equivMvPolynomial_symm_X (s : S) (n : ℕ) :
    (equivMvPolynomial p B S).symm (MvPolynomial.X (s, n)) = X s n := by
  rw [AlgEquiv.symm_apply_eq, equivMvPolynomial_X]

/-- The constant polynomial `b` is the scalar `b` of the free `δ`-algebra. -/
@[simp]
theorem equivMvPolynomial_symm_C (b : B) :
    (equivMvPolynomial p B S).symm (MvPolynomial.C b) = algebraMap B _ b := by
  rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]

variable [hp : Fact p.Prime] [DeltaRing p B]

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

section Weight

open TauCeti.MvPolynomial

/-- Weight bounds for `P`, `δ P`, `Q` and `δ Q` give one for `δ (P * Q)`. -/
private theorem equivMvPolynomial_delta_mul_mem_weightFiltration {w : S × ℕ → ℕ}
    {P Q : FreeDeltaAlgebra p B S} {m n : ℕ}
    (hP : equivMvPolynomial p B S P ∈ weightFiltration B w m)
    (hP' : equivMvPolynomial p B S (delta p P) ∈ weightFiltration B w (p * m))
    (hQ : equivMvPolynomial p B S Q ∈ weightFiltration B w n)
    (hQ' : equivMvPolynomial p B S (delta p Q) ∈ weightFiltration B w (p * n)) :
    equivMvPolynomial p B S (delta p (P * Q)) ∈ weightFiltration B w (p * (m + n)) := by
  simp only [delta_mul, map_add, map_mul, map_pow, map_natCast]
  refine add_mem (add_mem ?_ ?_) ?_
  · simpa [mul_add] using SetLike.mul_mem_graded (SetLike.pow_mem_graded p hP) hQ'
  · simpa [mul_add, add_comm] using SetLike.mul_mem_graded (SetLike.pow_mem_graded p hQ) hP'
  · rw [mul_assoc, ← nsmul_eq_mul, mul_add]
    exact nsmul_mem (SetLike.mul_mem_graded hP' hQ') p

private theorem equivMvPolynomial_delta_monomial_mem_weightFiltration {w : S × ℕ → ℕ}
    (hw : ∀ s n, w (s, n + 1) ≤ p * w (s, n)) (u : S × ℕ →₀ ℕ) (b : B) :
    equivMvPolynomial p B S (delta p ((equivMvPolynomial p B S).symm (.monomial u b))) ∈
      weightFiltration B w (p * Finsupp.weight w u) := by
  have hC (c : B) : equivMvPolynomial p B S (delta p ((equivMvPolynomial p B S).symm
      (.monomial 0 c))) ∈ weightFiltration B w 0 := by
    rw [MvPolynomial.monomial_zero', equivMvPolynomial_symm_C, delta_algebraMap, AlgEquiv.commutes,
      MvPolynomial.algebraMap_eq]
    exact C_mem_weightFiltration _ _
  induction u using Finsupp.induction_linear generalizing b with
  | zero => simpa using hC b
  | add u v hu hv =>
    have h : MvPolynomial.monomial (u + v) b = .monomial u b * .monomial v 1 := by
      rw [MvPolynomial.monomial_mul_monomial, mul_one]
    rw [h, map_mul, map_add]
    exact equivMvPolynomial_delta_mul_mem_weightFiltration (by simp) (hu b) (by simp) (hv 1)
  | single i n =>
    induction n with
    | zero => simpa using hC b
    | succ n ih =>
      have hX : equivMvPolynomial p B S (delta p (X i.1 i.2)) ∈
          weightFiltration B w (p * w i) := by
        rw [delta_X, equivMvPolynomial_X]
        exact weightFiltration_mono (hw i.1 i.2) (X_mem_weightFiltration _)
      rw [Finsupp.single_add, MvPolynomial.monomial_add_single, pow_one, map_mul, map_add,
        equivMvPolynomial_symm_X, Finsupp.weight_single _ i 1, one_smul]
      exact equivMvPolynomial_delta_mul_mem_weightFiltration (by simp) ih
        (by simpa using X_mem_weightFiltration i) hX

/-- Give the variables `x_{s,n}` of the free `δ`-algebra weights `w (s, n)` that grow at most by the
factor `p` from `x_{s,n}` to `x_{s,n+1}`, for instance `w (s, n) = c s * p ^ n`. If all monomials of
`P` have weight at most `n`, then those of `δ P` have weight at most `p * n`. -/
theorem equivMvPolynomial_delta_mem_weightFiltration {w : S × ℕ → ℕ}
    (hw : ∀ s n, w (s, n + 1) ≤ p * w (s, n)) {P : FreeDeltaAlgebra p B S} {n : ℕ}
    (hP : equivMvPolynomial p B S P ∈ weightFiltration B w n) :
    equivMvPolynomial p B S (delta p P) ∈ weightFiltration B w (p * n) := by
  -- Sums of polynomials of weight at most `n` whose `δ` has weight at most `p * n` are again such,
  -- by the bound for the correction term of the sum rule. So it suffices to treat monomials.
  suffices h : ∀ s ⊆ (equivMvPolynomial p B S P).support, equivMvPolynomial p B S (delta p
      ((equivMvPolynomial p B S).symm (∑ u ∈ s, .monomial u ((equivMvPolynomial p B S P).coeff u))))
        ∈ weightFiltration B w (p * n) by
    simpa [MvPolynomial.support_sum_monomial_coeff] using h _ subset_rfl
  classical
  intro s hs
  have hPw {u : S × ℕ →₀ ℕ} (hu : u ∈ (equivMvPolynomial p B S P).support) :=
    mem_weightFiltration_iff.mp hP u hu
  induction s using Finset.induction_on with
  | empty => simp
  | insert u s hus ih =>
    rw [Finset.insert_subset_iff] at hs
    rw [Finset.sum_insert hus, map_add, delta_add, map_add, map_add, map_addCorrection,
      AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    refine add_mem (add_mem ?_ (ih hs.2)) ?_
    · exact weightFiltration_mono (Nat.mul_le_mul_left p (hPw hs.1))
        (equivMvPolynomial_delta_monomial_mem_weightFiltration hw u _)
    · have hn : p * n = (p - 1) • n + n := by
        rw [← succ_nsmul, Nat.sub_add_cancel hp.out.one_le, smul_eq_mul]
      rw [hn]
      refine addCorrection_mem_graded
        (monomial_mem_weightFiltration_iff.mpr (Or.inl (hPw hs.1))) ?_ ?_ <;>
      exact sum_mem fun v hv => monomial_mem_weightFiltration_iff.mpr (Or.inl (hPw (hs.2 hv)))

end Weight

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

/-- In terms of the identification with the polynomial ring, the `δ`-map attached to `f : S → D`
evaluates polynomials at `x_{s,n} = δ^[n] (f s)`. -/
theorem lift_apply_eq_aeval_equivMvPolynomial (f : S → D) (y : FreeDeltaAlgebra p B S) :
    (lift p B S hD f).val y =
      MvPolynomial.aeval (fun i : S × ℕ => (delta p)^[i.2] (f i.1))
        (equivMvPolynomial p B S y) := by
  have h : (lift p B S hD f).val =
      (MvPolynomial.aeval fun i : S × ℕ => (delta p)^[i.2] (f i.1)).comp
        (equivMvPolynomial p B S).toAlgHom := by
    ext s n
    simp
  rw [h, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]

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
