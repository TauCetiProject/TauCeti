/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.FreeCommMonoidCharacter
public import TauCeti.RingTheory.DeltaRing.Log.Coprod
public import TauCeti.RingTheory.DeltaRing.MvPolynomial
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

import TauCeti.RingTheory.MvPolynomial.Flat

/-!
# Free `δ_log`-rings

Let `A` be a `δ`-ring and `S` a type. The free `δ_log`-`A`-algebra on `S` is the polynomial ring
`A[x_s, y_{s,n} | s ∈ S, n ∈ ℕ]` with `δ x_s = x_s ^ p * y_{s,0}` and `δ y_{s,n} = y_{s,n+1}`. Its
prelog structure is the free commutative monoid on `S`, mapping to the monomials in the `x_s`, and
`δ_log x_s = y_{s,0}`. So the variables are the `x_s` and the iterates `y_{s,n} = δ^n (δ_log x_s)`,
and the Frobenius is

`φ x_s = x_s ^ p * (1 + p * y_{s,0})`, `φ y_{s,n} = y_{s,n} ^ p + p * y_{s,n+1}`.

For `A = ℤ_(p)` and one generator this is the ring `ℤ_(p){x}_δlog` of Koshikawa. In the free
`δ`-algebra on a nonempty `S`, by contrast, `δ x_s` is itself a variable, and is not divisible by
`x_s ^ p` unless `A` is zero.

If `A` itself carries a `δ_log`-structure `D` on a prelog structure `M → A`, the free `δ_log`-ring
on `S` over `(A, M)` has the same underlying ring, and the prelog structure is the sum of `M` and
the free commutative monoid on `S`. Morphisms of `δ_log`-rings from it to `(B, L)` correspond to
pairs of a morphism `(A, M) → (B, L)` and a map `S → L`. There is no hypothesis on the `p`-torsion
of `A` or `B`.

The free commutative monoid on `S` is `Multiplicative (S →₀ ℕ)`, with generators
`ofAdd (single s 1)`.

## Main definitions

* `TauCeti.DeltaLogStructure.ofGenerators`: the `δ_log`-structure on a prelog structure
  `s ↦ x s` from the free commutative monoid, with prescribed values `y s` on the generators.
* `TauCeti.FreeDeltaLogAlgebra p A S`: the free `δ_log`-`A`-algebra on `S`, with generators
  `TauCeti.FreeDeltaLogAlgebra.X s` and `TauCeti.FreeDeltaLogAlgebra.Y s n` standing for `x_s` and
  `y_{s,n}`.
* `TauCeti.FreeDeltaLogAlgebra.logStructure`: its `δ_log`-structure.
* `TauCeti.FreeDeltaLogAlgebra.homEquiv`: the universal property of the free `δ_log`-`A`-algebra.
* `TauCeti.DeltaLogStructure.free`: the free `δ_log`-ring on `S` over a `δ_log`-ring.
* `TauCeti.DeltaLogStructure.freeHomEquiv`: its universal property.

## References

* T. Koshikawa, *Logarithmic prismatic cohomology I*, arXiv:2007.14037v3, §2, Remark 2.6,
  Notation 2.7 and Lemma 2.11.
-/

public section

noncomputable section

open Multiplicative Finsupp

namespace TauCeti

open DeltaRing

namespace DeltaLogStructure

section Generators

variable {p : ℕ} {A S : Type*} [CommRing A] [DeltaRing p A]

/-- Two `δ_log`-structures on a prelog structure from the free commutative monoid on `S` agreeing on
the generators are equal. -/
theorem ext_generators {α : Multiplicative (S →₀ ℕ) →* A} {D E : DeltaLogStructure p α}
    (h : ∀ s, D.deltaLog (ofAdd (single s 1)) = E.deltaLog (ofAdd (single s 1))) : D = E := by
  ext m
  induction m using Multiplicative.rec with | ofAdd m =>
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add m n hm hn => rw [ofAdd_add, D.deltaLog_mul, E.deltaLog_mul, hm, hn]
  | single s n =>
    induction n with
    | zero => simp
    | succ n ih => rw [single_add, ofAdd_add, D.deltaLog_mul, E.deltaLog_mul, ih, h]

variable [Fact p.Prime] (x y : S → A) (h : ∀ s, x s ^ p * y s = delta p (x s))

variable (p) in
omit [DeltaRing p A] in
/-- The monoid homomorphism `w_log` of `ofGenerators`, sending `s` to `(1, y s)`. -/
private def wittLogGenerators : Multiplicative (S →₀ ℕ) →* TruncatedWittVector p 2 A :=
  freeCommMonoidCharEquiv.symm fun s ↦ TruncatedWittVector.mk p ![1, y s]

omit [DeltaRing p A] in
private theorem wittLogGenerators_coeff_zero (m : Multiplicative (S →₀ ℕ)) :
    (wittLogGenerators p y m).coeff 0 = 1 := by
  have h : (TruncatedWittVector.constantCoeff (p := p) (n := 2) (A := A)).toMonoidHom.comp
      (wittLogGenerators p y) = 1 :=
    freeCommMonoidCharEquiv.injective <| funext fun s ↦ by
      simp [wittLogGenerators, TruncatedWittVector.constantCoeff_apply]
  simpa [TruncatedWittVector.constantCoeff_apply] using DFunLike.congr_fun h m

include h in
private theorem wittSection_eq_teichmuller_mul_wittLogGenerators (m : Multiplicative (S →₀ ℕ)) :
    wittSection p A (freeCommMonoidCharEquiv.symm x m) =
      WittVector.truncate 2 (WittVector.teichmuller p (freeCommMonoidCharEquiv.symm x m)) *
        wittLogGenerators p y m := by
  have h : ((wittSection p A).toMonoidHom.comp
        (freeCommMonoidCharEquiv.symm x)) =
      ((WittVector.truncate (p := p) (R := A) 2).toMonoidHom.comp
        ((WittVector.teichmuller p).comp (freeCommMonoidCharEquiv.symm x))) *
          wittLogGenerators p y :=
    freeCommMonoidCharEquiv.injective <| funext fun s ↦ by
      ext i
      fin_cases i
      · simp [wittLogGenerators]
      · simp [wittLogGenerators, TruncatedWittVector.mul_coeff_one,
          WittVector.teichmuller_coeff_pos p _ 1 one_pos, h]
  exact DFunLike.congr_fun h m

/-- The `δ_log`-structure on the prelog structure `s ↦ x s` from the free commutative monoid on `S`,
with `δ_log s = y s` on the generators, for elements with `x s ^ p * y s = δ (x s)`. -/
def ofGenerators : DeltaLogStructure p (freeCommMonoidCharEquiv.symm x) :=
  equivWittLog.symm ⟨wittLogGenerators p y, wittLogGenerators_coeff_zero y,
    wittSection_eq_teichmuller_mul_wittLogGenerators x y h⟩

/-- The `δ_log`-structure `ofGenerators x y h` has the value `y s` on the generator `s`. -/
@[simp]
theorem deltaLog_ofGenerators (s : S) :
    (ofGenerators x y h).deltaLog (ofAdd (single s 1)) = y s := by
  simp [ofGenerators, wittLogGenerators]

end Generators

end DeltaLogStructure

/-- The free `δ_log`-algebra on a type `S` over a ring `A`, for the prime `p`: the polynomial ring
`A[x_s, y_{s,n} | s ∈ S, n ∈ ℕ]`. When `A` is a `δ`-ring it carries the `δ`-structure with
`δ x_s = x_s ^ p * y_{s,0}` and `δ y_{s,n} = y_{s,n+1}`, and the `δ_log`-structure `logStructure`
with `δ_log x_s = y_{s,0}`. It is free on `S` among `δ_log`-rings under `A`
(`TauCeti.FreeDeltaLogAlgebra.homEquiv`). The ring does not depend on `p`, but its `δ`-structure
does. -/
def FreeDeltaLogAlgebra (_p : ℕ) (A : Type*) [CommRing A] (S : Type*) : Type _ :=
  MvPolynomial (S ⊕ S × ℕ) A

namespace FreeDeltaLogAlgebra

variable (p : ℕ) (A : Type*) [CommRing A] (S : Type*)

instance instCommRing : CommRing (FreeDeltaLogAlgebra p A S) :=
  inferInstanceAs (CommRing (MvPolynomial (S ⊕ S × ℕ) A))

instance instAlgebra : Algebra A (FreeDeltaLogAlgebra p A S) :=
  inferInstanceAs (Algebra A (MvPolynomial (S ⊕ S × ℕ) A))

/-- The free `δ_log`-algebra on `S` is the polynomial ring `A[x_s, y_{s,n} | s ∈ S, n ∈ ℕ]`. -/
def equivMvPolynomial : FreeDeltaLogAlgebra p A S ≃ₐ[A] MvPolynomial (S ⊕ S × ℕ) A :=
  AlgEquiv.refl

/-- The free `δ_log`-algebra over `A` is a free `A`-module, on the monomials. -/
instance instFree : Module.Free A (FreeDeltaLogAlgebra p A S) :=
  .of_equiv (equivMvPolynomial p A S).symm.toLinearEquiv

/-- The free `δ_log`-algebra over `A` is faithfully flat, even if `A` is the zero ring. -/
instance instFaithfullyFlat : Module.FaithfullyFlat A (FreeDeltaLogAlgebra p A S) :=
  -- The structure map of the polynomial ring is `MvPolynomial.C` by definition.
  RingHom.faithfullyFlat_algebraMap_iff.1 (MvPolynomial.faithfullyFlat_C (S ⊕ S × ℕ) A)

variable {p A S}

/-- The generator `x_s` of the free `δ_log`-algebra. -/
def X (s : S) : FreeDeltaLogAlgebra p A S :=
  (equivMvPolynomial p A S).symm (MvPolynomial.X (.inl s))

/-- The generator `y_{s,n}` of the free `δ_log`-algebra, equal to `δ^[n] (δ_log x_s)`
(`deltaLog_logStructure_generator`, `delta_iterate_Y`). -/
def Y (s : S) (n : ℕ) : FreeDeltaLogAlgebra p A S :=
  (equivMvPolynomial p A S).symm (MvPolynomial.X (.inr (s, n)))

@[simp]
theorem equivMvPolynomial_X (s : S) :
    equivMvPolynomial p A S (X s) = MvPolynomial.X (.inl s) :=
  (equivMvPolynomial p A S).apply_symm_apply _

@[simp]
theorem equivMvPolynomial_Y (s : S) (n : ℕ) :
    equivMvPolynomial p A S (Y s n) = MvPolynomial.X (.inr (s, n)) :=
  (equivMvPolynomial p A S).apply_symm_apply _

@[simp]
theorem equivMvPolynomial_symm_X_inl (s : S) :
    (equivMvPolynomial p A S).symm (MvPolynomial.X (.inl s)) = X s :=
  (rfl)

@[simp]
theorem equivMvPolynomial_symm_X_inr (u : S × ℕ) :
    (equivMvPolynomial p A S).symm (MvPolynomial.X (.inr u)) = Y u.1 u.2 :=
  (rfl)

/-- The constant polynomial `a` is the scalar `a` of the free `δ_log`-algebra. -/
@[simp]
theorem equivMvPolynomial_symm_C (a : A) :
    (equivMvPolynomial p A S).symm (MvPolynomial.C a) = algebraMap A _ a := by
  rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]

/-- Two ring homomorphisms out of the free `δ_log`-algebra agreeing on `A` and on the generators
`x_s` and `y_{s,n}` are equal. -/
@[ext]
theorem ringHom_ext {B : Type*} [Semiring B] {f g : FreeDeltaLogAlgebra p A S →+* B}
    (hA : f.comp (algebraMap A _) = g.comp (algebraMap A _)) (hX : ∀ s, f (X s) = g (X s))
    (hY : ∀ s n, f (Y s n) = g (Y s n)) : f = g := by
  have h := MvPolynomial.ringHom_ext
    (f := f.comp (equivMvPolynomial p A S).symm.toRingEquiv.toRingHom)
    (g := g.comp (equivMvPolynomial p A S).symm.toRingEquiv.toRingHom)
    (fun a ↦ by simpa using RingHom.congr_fun hA a)
    (Sum.rec (by simpa using hX) fun u ↦ by simpa using hY u.1 u.2)
  exact RingHom.ext fun x ↦ by simpa using RingHom.congr_fun h (equivMvPolynomial p A S x)

section Delta

variable [Fact p.Prime] [DeltaRing p A]

variable (p A S) in
/-- The `δ`-structure of the free `δ_log`-algebra, with `δ x_s = x_s ^ p * y_{s,0}` (`delta_X`) and
`δ y_{s,n} = y_{s,n+1}` (`delta_Y`), and for which `A → FreeDeltaLogAlgebra p A S` is a `δ`-map. -/
@[instance_reducible]
def instDeltaRing : DeltaRing p (FreeDeltaLogAlgebra p A S) :=
  DeltaRing.mvPolynomial (p := p) (A := A) (σ := S ⊕ S × ℕ) <| Sum.elim
    (fun s ↦ MvPolynomial.X (.inl s) ^ p * MvPolynomial.X (.inr (s, 0)))
    fun u ↦ MvPolynomial.X (.inr (u.1, u.2 + 1))

attribute [instance] instDeltaRing

/-- The structure map `A → FreeDeltaLogAlgebra p A S` is a `δ`-map. -/
theorem isDeltaMap_algebraMap : IsDeltaMap p (algebraMap A (FreeDeltaLogAlgebra p A S)) :=
  -- The structure map of the polynomial ring is `MvPolynomial.C` by definition.
  isDeltaMap_C_mvPolynomial _

/-- `δ` of a scalar `a` in the free `δ_log`-algebra is the scalar `δ a`. -/
@[simp]
theorem delta_algebraMap (a : A) :
    delta p (algebraMap A (FreeDeltaLogAlgebra p A S) a) = algebraMap A _ (delta p a) :=
  (isDeltaMap_algebraMap.map_delta a).symm

/-- `δ x_s = x_s ^ p * y_{s,0}` in the free `δ_log`-algebra. -/
@[simp]
theorem delta_X (s : S) : delta p (X s : FreeDeltaLogAlgebra p A S) = X s ^ p * Y s 0 :=
  -- `X s` and `Y s 0` are variables of the underlying polynomial ring by definition.
  delta_mvPolynomial_X _ (Sum.inl s)

/-- `δ y_{s,n} = y_{s,n+1}` in the free `δ_log`-algebra. -/
@[simp]
theorem delta_Y (s : S) (n : ℕ) : delta p (Y s n : FreeDeltaLogAlgebra p A S) = Y s (n + 1) :=
  -- `Y s n` and `Y s (n + 1)` are variables of the underlying polynomial ring by definition.
  delta_mvPolynomial_X _ (Sum.inr (s, n))

/-- `δ^[k] y_{s,n} = y_{s,n+k}` in the free `δ_log`-algebra. -/
@[simp]
theorem delta_iterate_Y (s : S) (n k : ℕ) :
    (delta p)^[k] (Y s n : FreeDeltaLogAlgebra p A S) = Y s (n + k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, delta_Y, add_assoc]

/-- The Frobenius of the free `δ_log`-algebra on `x_s`: `φ x_s = x_s ^ p * (1 + p * y_{s,0})`. -/
@[simp]
theorem frobenius_X (s : S) :
    frobenius p (FreeDeltaLogAlgebra p A S) (X s) =
      X s ^ p * (1 + (p : FreeDeltaLogAlgebra p A S) * Y s 0) := by
  rw [frobenius_apply, delta_X]
  ring

/-- The Frobenius of the free `δ_log`-algebra on `y_{s,n}`:
`φ y_{s,n} = y_{s,n} ^ p + p * y_{s,n+1}`. -/
@[simp]
theorem frobenius_Y (s : S) (n : ℕ) :
    frobenius p (FreeDeltaLogAlgebra p A S) (Y s n) =
      Y s n ^ p + (p : FreeDeltaLogAlgebra p A S) * Y s (n + 1) := by
  rw [frobenius_apply, delta_Y]

/-- A ring homomorphism out of the free `δ_log`-algebra is a `δ`-map if and only if it is one on `A`
and its values on the generators satisfy the relations `δ x_s = x_s ^ p * y_{s,0}` and
`δ y_{s,n} = y_{s,n+1}`. -/
theorem isDeltaMap_iff_generators {B : Type*} [CommRing B] [DeltaRing p B]
    {f : FreeDeltaLogAlgebra p A S →+* B} :
    IsDeltaMap p f ↔ IsDeltaMap p (f.comp (algebraMap A _)) ∧
      (∀ s, f (X s) ^ p * f (Y s 0) = delta p (f (X s))) ∧
      ∀ s n, f (Y s (n + 1)) = delta p (f (Y s n)) := by
  refine ⟨fun hf ↦ ⟨hf.comp isDeltaMap_algebraMap, fun s ↦ ?_, fun s n ↦ ?_⟩,
    fun ⟨hA, hX, hY⟩ ↦ ?_⟩
  · rw [← hf.map_delta, delta_X, map_mul, map_pow]
  · rw [← hf.map_delta, delta_Y]
  · have hX' (s : S) : f (delta p (X s)) = delta p (f (X s)) := by
      rw [delta_X, map_mul, map_pow, hX]
    have hY' (u : S × ℕ) : f (delta p (Y u.1 u.2)) = delta p (f (Y u.1 u.2)) := by
      rw [delta_Y, hY]
    -- This is the criterion for the underlying polynomial ring, whose variables are the `X s` and
    -- the `Y s n` by definition.
    exact (@isDeltaMap_mvPolynomial_iff p A (S ⊕ S × ℕ) _ _ (instDeltaRing p A S)
      isDeltaMap_algebraMap B _ _ f).2 ⟨hA, Sum.rec hX' hY'⟩

variable (p A S) in
/-- The `δ_log`-structure of the free `δ_log`-algebra. Its prelog structure sends the free
commutative monoid on `S` to the monomials in the `x_s`, and `δ_log x_s = y_{s,0}`. -/
def logStructure : DeltaLogStructure p
    (freeCommMonoidCharEquiv.symm (X : S → FreeDeltaLogAlgebra p A S)) :=
  .ofGenerators X (Y · 0) fun s ↦ (delta_X s).symm

/-- `δ_log x_s = y_{s,0}` in the free `δ_log`-algebra. -/
@[simp]
theorem deltaLog_logStructure_generator (s : S) :
    (logStructure p A S).deltaLog (ofAdd (single s 1)) = Y s 0 :=
  DeltaLogStructure.deltaLog_ofGenerators _ _ _ s

/-- Two morphisms of `δ_log`-rings out of the free `δ_log`-algebra agreeing on `A` and on the
generators of the monoid are equal. -/
theorem hom_ext {B L : Type*} [CommRing B] [DeltaRing p B] [Monoid L] {γ : L →* B}
    {E : DeltaLogStructure p γ} {F G : (logStructure p A S).Hom E}
    (hA : F.ringHom.comp (algebraMap A _) = G.ringHom.comp (algebraMap A _))
    (hS : ∀ s, F.monoidHom (ofAdd (single s 1)) = G.monoidHom (ofAdd (single s 1))) : F = G := by
  have hX (H : (logStructure p A S).Hom E) (s : S) :
      H.ringHom (X s) = γ (H.monoidHom (ofAdd (single s 1))) := by simp
  have hY (H : (logStructure p A S).Hom E) (s : S) (n : ℕ) :
      H.ringHom (Y s n) = (delta p)^[n] (E.deltaLog (H.monoidHom (ofAdd (single s 1)))) := by
    induction n with
    | zero => simp
    | succ n ih => rw [← delta_Y, H.map_delta, ih, Function.iterate_succ_apply']
  refine DeltaLogStructure.Hom.ext (ringHom_ext hA (fun s ↦ ?_) fun s n ↦ ?_)
    (by ext s; simpa using hS s)
  · rw [hX, hX, hS]
  · rw [hY, hY, hS]

section Lift

variable {B L : Type*} [CommRing B] [DeltaRing p B] [CommMonoid L] {γ : L →* B}
  {E : DeltaLogStructure p γ}

variable (E) in
/-- The ring homomorphism out of the free `δ_log`-algebra attached to `f : A → B` and `g : S → L`,
with `x_s ↦ γ (g s)` and `y_{s,n} ↦ δ^[n] (δ_log (g s))`. -/
private def liftRingHom (f : A →+* B) (g : S → L) : FreeDeltaLogAlgebra p A S →+* B :=
  (MvPolynomial.eval₂Hom f (Sum.elim (fun s ↦ γ (g s))
    fun u ↦ (delta p)^[u.2] (E.deltaLog (g u.1)))).comp
    (equivMvPolynomial p A S).toRingEquiv.toRingHom

omit [Fact p.Prime] [DeltaRing p A] in
private theorem liftRingHom_comp_algebraMap (f : A →+* B) (g : S → L) :
    (liftRingHom E f g).comp (algebraMap A _) = f := by
  ext a
  simp [liftRingHom, MvPolynomial.algebraMap_eq]

omit [Fact p.Prime] [DeltaRing p A] in
private theorem liftRingHom_X (f : A →+* B) (g : S → L) (s : S) :
    liftRingHom E f g (X s) = γ (g s) := by
  simp [liftRingHom]

omit [Fact p.Prime] [DeltaRing p A] in
private theorem liftRingHom_Y (f : A →+* B) (g : S → L) (s : S) (n : ℕ) :
    liftRingHom E f g (Y s n) = (delta p)^[n] (E.deltaLog (g s)) := by
  simp [liftRingHom]

private theorem isDeltaMap_liftRingHom {f : A →+* B} (hf : IsDeltaMap p f) (g : S → L) :
    IsDeltaMap p (liftRingHom E f g) := by
  refine isDeltaMap_iff_generators.2 ⟨by rwa [liftRingHom_comp_algebraMap], fun s ↦ ?_,
    fun s n ↦ ?_⟩
  · simp only [liftRingHom_X, liftRingHom_Y, Function.iterate_zero_apply, E.pow_mul_deltaLog]
  · rw [liftRingHom_Y, liftRingHom_Y, Function.iterate_succ_apply']

variable (E) in
/-- The morphism of `δ_log`-rings from the free `δ_log`-`A`-algebra on `S` to `(B, L)` attached to a
`δ`-map `f : A → B` and a map `g : S → L`. It sends the generator `s` of the monoid to `g s`, and
the variable `y_{s,n}` to `δ^[n] (δ_log (g s))` (`lift_ringHom_Y`). -/
def lift (f : A →+* B) (hf : IsDeltaMap p f) (g : S → L) : (logStructure p A S).Hom E where
  ringHom := liftRingHom E f g
  monoidHom := freeCommMonoidCharEquiv.symm g
  map_delta := (isDeltaMap_liftRingHom hf g).map_delta
  apply_monoidHom m := by
    have h : γ.comp (freeCommMonoidCharEquiv.symm g) =
        (liftRingHom E f g).toMonoidHom.comp (freeCommMonoidCharEquiv.symm X) :=
      freeCommMonoidCharEquiv.injective <| funext fun s ↦ by simp [liftRingHom_X]
    exact DFunLike.congr_fun h m
  deltaLog_monoidHom m := by
    have h : E.wittLog.comp (freeCommMonoidCharEquiv.symm g) =
        (TruncatedWittVector.map 2 (liftRingHom E f g)).toMonoidHom.comp
          (logStructure p A S).wittLog :=
      freeCommMonoidCharEquiv.injective <| funext fun s ↦ by
        ext i
        fin_cases i <;> simp [liftRingHom_Y]
    simpa using congrArg (·.coeff 1) (DFunLike.congr_fun h m)

variable (f : A →+* B) (hf : IsDeltaMap p f) (g : S → L)

@[simp]
theorem lift_monoidHom : (lift E f hf g).monoidHom = freeCommMonoidCharEquiv.symm g :=
  (rfl)

@[simp]
theorem lift_ringHom_comp_algebraMap : (lift E f hf g).ringHom.comp (algebraMap A _) = f :=
  liftRingHom_comp_algebraMap f g

@[simp]
theorem lift_ringHom_algebraMap (a : A) : (lift E f hf g).ringHom (algebraMap A _ a) = f a :=
  RingHom.congr_fun (lift_ringHom_comp_algebraMap f hf g) a

@[simp]
theorem lift_ringHom_X (s : S) : (lift E f hf g).ringHom (X s) = γ (g s) :=
  liftRingHom_X f g s

@[simp]
theorem lift_ringHom_Y (s : S) (n : ℕ) :
    (lift E f hf g).ringHom (Y s n) = (delta p)^[n] (E.deltaLog (g s)) :=
  liftRingHom_Y f g s n

variable (A S E) in
/-- **The universal property of the free `δ_log`-algebra** (Koshikawa, Lemma 2.11): morphisms of
`δ_log`-rings from the free `δ_log`-`A`-algebra on `S` to `(B, L)` correspond to pairs of a `δ`-map
`A → B` and a map `S → L`. -/
def homEquiv : (logStructure p A S).Hom E ≃ {f : A →+* B // IsDeltaMap p f} × (S → L) where
  toFun F := (⟨F.ringHom.comp (algebraMap A _),
    (⟨F.map_delta⟩ : IsDeltaMap p F.ringHom).comp isDeltaMap_algebraMap⟩,
    fun s ↦ F.monoidHom (ofAdd (single s 1)))
  invFun fg := lift E fg.1.val fg.1.property fg.2
  left_inv F := hom_ext (by simp) (by simp)
  right_inv fg := by
    refine Prod.ext (Subtype.ext ?_) (funext fun s ↦ ?_) <;> simp

@[simp]
theorem coe_homEquiv_apply_fst (F : (logStructure p A S).Hom E) :
    ((homEquiv A S E F).1 : A →+* B) = F.ringHom.comp (algebraMap A _) :=
  (rfl)

@[simp]
theorem homEquiv_apply_snd (F : (logStructure p A S).Hom E) (s : S) :
    (homEquiv A S E F).2 s = F.monoidHom (ofAdd (single s 1)) :=
  (rfl)

@[simp]
theorem homEquiv_symm_apply (fg : {f : A →+* B // IsDeltaMap p f} × (S → L)) :
    (homEquiv A S E).symm fg = lift E fg.1.val fg.1.property fg.2 :=
  (rfl)

end Lift

end Delta

end FreeDeltaLogAlgebra

namespace DeltaLogStructure

variable {p : ℕ} [Fact p.Prime] {A M : Type*} [CommRing A] [DeltaRing p A] [Monoid M] {α : M →* A}
  (D : DeltaLogStructure p α) (S : Type*)

/-- The free `δ_log`-ring on a type `S` over a `δ_log`-ring `(A, M)` (Koshikawa, Notation 2.7, for
the free commutative monoid on `S`). Its underlying `δ`-ring is the free `δ_log`-`A`-algebra on `S`,
and its prelog structure is the sum of `M → A` and the free commutative monoid on `S`, which maps to
the monomials in the generators `x_s`, with the `δ_log`-structure `DeltaLogStructure.coprod`. -/
abbrev free : DeltaLogStructure p
    (((algebraMap A (FreeDeltaLogAlgebra p A S) : A →* FreeDeltaLogAlgebra p A S).comp α).coprod
      (freeCommMonoidCharEquiv.symm FreeDeltaLogAlgebra.X)) :=
  (D.map (algebraMap A _) FreeDeltaLogAlgebra.isDeltaMap_algebraMap.map_delta).coprod
    (FreeDeltaLogAlgebra.logStructure p A S)

/-- The structure morphism from a `δ_log`-ring `(A, M)` to the free `δ_log`-ring on `S` over it. -/
def toFree : Hom D (D.free S) :=
  (Hom.coprodInl _ _).comp (D.toMap _ _)

@[simp]
theorem toFree_ringHom : (D.toFree S).ringHom = algebraMap A (FreeDeltaLogAlgebra p A S) := by
  simp [toFree]

@[simp]
theorem toFree_monoidHom : (D.toFree S).monoidHom = MonoidHom.inl M _ := by
  simp [toFree]

variable {D S} in
/-- Two morphisms of `δ_log`-rings out of the free `δ_log`-ring on `S` over `(A, M)` that agree on
`(A, M)` and on the generators are equal. -/
theorem free_hom_ext {B L : Type*} [CommRing B] [DeltaRing p B] [Monoid L] {γ : L →* B}
    {E : DeltaLogStructure p γ} {F G : Hom (D.free S) E}
    (hD : F.comp (D.toFree S) = G.comp (D.toFree S))
    (hS : ∀ s, F.monoidHom (1, ofAdd (single s 1)) = G.monoidHom (1, ofAdd (single s 1))) :
    F = G := by
  have hr := congrArg Hom.ringHom hD
  have hm := congrArg Hom.monoidHom hD
  simp only [Hom.comp_ringHom, Hom.comp_monoidHom, toFree_ringHom, toFree_monoidHom] at hr hm
  have h : F.comp (Hom.coprodInr _ _) = G.comp (Hom.coprodInr _ _) :=
    FreeDeltaLogAlgebra.hom_ext (by simpa using hr) (by simpa using hS)
  exact Hom.coprod_ext (Hom.ext (by simpa using congrArg Hom.ringHom h) (by simpa using hm)) h

section Lift

variable {D S} {B L : Type*} [CommRing B] [DeltaRing p B] [CommMonoid L] {γ : L →* B}
  {E : DeltaLogStructure p γ}

/-- The morphism of `δ_log`-rings from the free `δ_log`-ring on `S` over `(A, M)` to `(B, L)`
attached to a morphism `f : (A, M) → (B, L)` and a map `g : S → L`. -/
def freeLift (f : Hom D E) (g : S → L) : Hom (D.free S) E :=
  Hom.coprodLift
    (mapLift _ f (FreeDeltaLogAlgebra.lift E f.ringHom ⟨f.map_delta⟩ g).ringHom
      (FreeDeltaLogAlgebra.lift E f.ringHom ⟨f.map_delta⟩ g).map_delta (by simp))
    (FreeDeltaLogAlgebra.lift E f.ringHom ⟨f.map_delta⟩ g) (by simp)

variable (f : Hom D E) (g : S → L)

/-- On rings, `freeLift f g` is the map out of the free `δ_log`-`A`-algebra on `S` attached to the
ring homomorphism of `f` and to `g`. -/
@[simp]
theorem freeLift_ringHom : (freeLift f g).ringHom =
    (FreeDeltaLogAlgebra.lift E f.ringHom ⟨f.map_delta⟩ g).ringHom := by
  simp [freeLift]

@[simp]
theorem freeLift_monoidHom :
    (freeLift f g).monoidHom = f.monoidHom.coprod (freeCommMonoidCharEquiv.symm g) := by
  simp [freeLift]

/-- The morphism attached to `f` and `g` restricts to `f` on `(A, M)`. -/
@[simp]
theorem freeLift_comp_toFree : (freeLift f g).comp (D.toFree S) = f :=
  Hom.ext (by simp) (by simp)

variable (D S E) in
/-- **The universal property of the free `δ_log`-ring over a `δ_log`-ring** (Koshikawa, Lemma 2.11
and Notation 2.7): morphisms of `δ_log`-rings from the free `δ_log`-ring on `S` over `(A, M)` to
`(B, L)` correspond to pairs of a morphism `(A, M) → (B, L)` and a map `S → L`. -/
def freeHomEquiv : Hom (D.free S) E ≃ Hom D E × (S → L) where
  toFun F := (F.comp (D.toFree S), fun s ↦ F.monoidHom (1, ofAdd (single s 1)))
  invFun fg := freeLift fg.1 fg.2
  left_inv F := free_hom_ext (by simp) (by simp [← Prod.one_eq_mk])
  right_inv fg := Prod.ext (by simp) (funext fun s ↦ by simp)

@[simp]
theorem freeHomEquiv_apply_fst (F : Hom (D.free S) E) :
    (freeHomEquiv D S E F).1 = F.comp (D.toFree S) :=
  (rfl)

@[simp]
theorem freeHomEquiv_apply_snd (F : Hom (D.free S) E) (s : S) :
    (freeHomEquiv D S E F).2 s = F.monoidHom (1, ofAdd (single s 1)) :=
  (rfl)

@[simp]
theorem freeHomEquiv_symm_apply (fg : Hom D E × (S → L)) :
    (freeHomEquiv D S E).symm fg = freeLift fg.1 fg.2 :=
  (rfl)

end Lift

end DeltaLogStructure

end TauCeti
