/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LambdaRing.Arithmetic.EtalePair.TwistFrobenius
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Map
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Reexpansion

import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Naturality

/-!
# The two Taylor maps of an étale algebra over a `Λ`-ring

Let `(A, R)` be a pair of a perfectly covered `Λ`-ring and an étale algebra
(`TauCeti.EtaleLambdaPair`), with Adams twists `R^(n) = A ⊗_{A,ψ_n} R`. The Taylor expansions of the
elements of the relative Habiro ring of `(A, R)` at the primitive roots of unity `ζ_n` of order `n`
lie in

`T_n = R^(n)[ζ_n]⟦q - ζ_n⟧`.

The coefficient ring `R^(n)[ζ_n] = R^(n)[X]/(Φ_n)` is the full cyclotomic algebra, not its image
under one embedding into a field. Let `p` be a prime and `n = p m`. The expansions of orders `m` and
`n` are compared in

`T_{p,m} = (R^(m))^_p[ζ_n]⟦q - ζ_m⟧`

by two maps.

* `T_m → T_{p,m}` extends the coefficients and keeps the variable `q - ζ_m`
  (`TauCeti.EtaleLambdaPair.taylorExtend`).
* `T_n → T_{p,m}` applies the twist Frobenius `R^(n) → (R^(m))^_p` to the coefficients and then
  re-expands, by the substitution `q - ζ_n = (q - ζ_m) + (ζ_m - ζ_n)`
  (`TauCeti.EtaleLambdaPair.taylorFrobenius`). The substitution converges, because `ζ_m - ζ_n` is
  `p`-adically topologically nilpotent.

Both are homomorphisms of `A`-algebras which send `q` to `q`. So the condition that they agree on a
pair of expansions is `A[q]`-linear. It is not `R`-linear in general, as the Frobenius can move `R`.

The roots `ζ_n` are the classes of `X`, and `ζ_m` is regarded as an element of `(R^(m))^_p[ζ_n]`
through `TauCeti.cyclotomicTransition`. This map sends `ζ_m` to the power `ζ_n ^ e` whose exponent
`e = TauCeti.cyclotomicTransitionExponent m n` is that of a compatible system of primitive roots of
unity, and in general it is not `ζ_n ^ p`.

## Main definitions

* `TauCeti.EtaleLambdaPair.TaylorFactor P n`: the ring `T_n`.
* `TauCeti.EtaleLambdaPair.TaylorOverlap P p m n`: the ring `T_{p,m}`, for `n = p * m`.
* `TauCeti.EtaleLambdaPair.taylorExtend`, `TauCeti.EtaleLambdaPair.taylorFrobenius`: the two maps.
* `TauCeti.EtaleLambdaPair.taylorFactorMap`, `TauCeti.EtaleLambdaPair.taylorOverlapMap`: the maps
  induced by a morphism of pairs.

## Main results

* `TauCeti.EtaleLambdaPair.taylorExtend_eq_taylorFrobenius_iff`: the two maps agree on `f` and `g`
  exactly when the re-expansion of `f` around `ζ_n` is the image of `g` under the Frobenius.
* `TauCeti.EtaleLambdaPair.taylorExtend_taylorAt_eq_taylorFrobenius_taylorAt`: they agree on the
  Taylor expansions of an element of a cyclotomic completion of `A[q]`.
* `TauCeti.EtaleLambdaPair.taylorOverlapMap_taylorExtend`,
  `TauCeti.EtaleLambdaPair.taylorOverlapMap_taylorFrobenius`: naturality in the pair.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, §2.11, p. 17.
-/

public section

noncomputable section

open CategoryTheory Ideal Polynomial

universe u

namespace TauCeti.EtaleLambdaPair

variable (P : EtaleLambdaPair.{u, u})

/-- The ring `T_n = R^(n)[ζ_n]⟦q - ζ_n⟧` of Taylor expansions at the roots of unity of order `n`,
with coefficients in the full cyclotomic algebra `R^(n)[X]/(Φ_n)`. The power series variable is
`q - ζ_n`. -/
abbrev TaylorFactor (n : ℕ+) : Type u :=
  PowerSeries (AdjoinRoot (cyclotomic (n : ℕ) (P.Twist n)))

/-- The ring `T_{p,m} = (R^(m))^_p[ζ_n]⟦q - ζ_m⟧` in which the Taylor expansions of orders `m` and
`n = p * m` are compared. The power series variable is `q - ζ_m`. -/
abbrev TaylorOverlap (p : ℕ) (m n : ℕ+) : Type u :=
  PowerSeries (AdjoinRoot (cyclotomic (n : ℕ) (P.TwistCompletion p m)))

variable (p : ℕ) {m n : ℕ+} (h : (n : ℕ) = p * m)

/-- The first Taylor map `T_m → T_{p,m}`: it extends the coefficients from `R^(m)[ζ_m]` to
`(R^(m))^_p[ζ_n]` and keeps the variable `q - ζ_m`. -/
def taylorExtend : P.TaylorFactor m →ₐ[P.base] P.TaylorOverlap p m n :=
  PowerSeries.mapAlgHom <|
    ((cyclotomicTransition _ (Dvd.intro_left p h.symm)).restrictScalars P.base).comp <|
      AdjoinRoot.mapAlgHom (IsScalarTower.toAlgHom P.base (P.Twist m) _) _ _
        (map_cyclotomic (m : ℕ) _).symm.dvd

variable {P} in
theorem taylorExtend_apply (f : P.TaylorFactor m) :
    P.taylorExtend p h f =
      PowerSeries.map (RingHomClass.toRingHom
          (cyclotomicTransition (P.TwistCompletion p m) (Dvd.intro_left p h.symm)))
        (PowerSeries.map (AdjoinRoot.map (algebraMap (P.Twist m) _) _ _
          (map_cyclotomic (m : ℕ) _).symm.dvd) f) := by
  ext k
  simp [taylorExtend, PowerSeries.mapAlgHom_apply]

variable {P} in
/-- The first Taylor map extends the coefficients. -/
@[simp]
theorem taylorExtend_C (x : AdjoinRoot (cyclotomic (m : ℕ) (P.Twist m))) :
    P.taylorExtend p h (PowerSeries.C x) =
      PowerSeries.C (cyclotomicTransition _ (Dvd.intro_left p h.symm)
        (AdjoinRoot.map (algebraMap (P.Twist m) _) _ _ (map_cyclotomic (m : ℕ) _).symm.dvd x)) := by
  simp [taylorExtend_apply]

variable {P} in
/-- The first Taylor map keeps the variable `q - ζ_m`. -/
@[simp]
theorem taylorExtend_X : P.taylorExtend p h PowerSeries.X = PowerSeries.X := by
  simp [taylorExtend_apply]

variable [hp : Fact p.Prime]

/-- The second Taylor map `T_n → T_{p,m}`, for `n = p * m`: it applies the twist Frobenius
`R^(n) → (R^(m))^_p` to the coefficients, fixing `ζ_n`, and substitutes
`q - ζ_n = (q - ζ_m) + (ζ_m - ζ_n)`. -/
def taylorFrobenius : P.TaylorFactor n →ₐ[P.base] P.TaylorOverlap p m n :=
  ((PowerSeries.adicTaylorAlgHom _ (sub_mem_comm_iff.mp
    (root_sub_cyclotomicTransition_root_mem_radical _ hp.out h))).restrictScalars P.base).comp <|
      PowerSeries.mapAlgHom <| AdjoinRoot.mapAlgHom (P.twistFrobenius p h) _ _
        (map_cyclotomic (n : ℕ) _).symm.dvd

variable {P}

theorem taylorFrobenius_apply (g : P.TaylorFactor n) :
    P.taylorFrobenius p h g =
      PowerSeries.adicTaylorAlgHom _ (sub_mem_comm_iff.mp
        (root_sub_cyclotomicTransition_root_mem_radical _ hp.out h))
        (PowerSeries.map (AdjoinRoot.map (P.twistFrobenius p h : _ →+* _) _ _
          (map_cyclotomic (n : ℕ) _).symm.dvd) g) :=
  -- By definition, `taylorFrobenius` is the composite of the two maps.
  congrArg _ (by ext k; simp)

/-- The second Taylor map applies the twist Frobenius to the coefficients. -/
@[simp]
theorem taylorFrobenius_C (x : AdjoinRoot (cyclotomic (n : ℕ) (P.Twist n))) :
    P.taylorFrobenius p h (PowerSeries.C x) =
      PowerSeries.C (AdjoinRoot.map (P.twistFrobenius p h : _ →+* _) _ _
        (map_cyclotomic (n : ℕ) _).symm.dvd x) := by
  simp [taylorFrobenius_apply]

/-- The second Taylor map sends the variable `q - ζ_n` to `(q - ζ_m) + (ζ_m - ζ_n)`. -/
@[simp]
theorem taylorFrobenius_X : P.taylorFrobenius p h PowerSeries.X =
    PowerSeries.X + PowerSeries.C
      (cyclotomicTransition _ (Dvd.intro_left p h.symm) (AdjoinRoot.root (cyclotomic (m : ℕ) _)) -
        AdjoinRoot.root (cyclotomic (n : ℕ) _)) := by
  simp [taylorFrobenius_apply]

/-- **The gluing condition as a re-expansion.** The two Taylor maps agree on `f` and `g` exactly
when over the `p`-adic completion of `R^(m)` the re-expansion of `f` around `ζ_n` is the image of
`g` under the twist Frobenius. -/
theorem taylorExtend_eq_taylorFrobenius_iff {f : P.TaylorFactor m} {g : P.TaylorFactor n} :
    P.taylorExtend p h f = P.taylorFrobenius p h g ↔
      cyclotomicReexpand (P.TwistCompletion p m) p h
          (PowerSeries.map (AdjoinRoot.map (algebraMap (P.Twist m) _) _ _
            (map_cyclotomic (m : ℕ) _).symm.dvd) f) =
        PowerSeries.map (AdjoinRoot.map (P.twistFrobenius p h : _ →+* _) _ _
          (map_cyclotomic (n : ℕ) _).symm.dvd) g := by
  rw [taylorExtend_apply, taylorFrobenius_apply, ← adicTaylorAlgHom_cyclotomicReexpand p h
    (sub_mem_comm_iff.mp (root_sub_cyclotomicTransition_root_mem_radical _ hp.out h)),
    ← PowerSeries.adicTaylorEquiv_apply, ← PowerSeries.adicTaylorEquiv_apply,
    EmbeddingLike.apply_eq_iff_eq]

/-- **Taylor expansions agree on the overlaps.** The two Taylor maps agree on the Taylor expansions
at `ζ_m` and at `ζ_n` of an element of a cyclotomic completion of `A[q]`. -/
theorem taylorExtend_taylorAt_eq_taylorFrobenius_taylorAt {S : Set ℕ} (hm : (m : ℕ) ∈ S)
    (hn : (n : ℕ) ∈ S) (x : CycloCompletion P.base S) :
    P.taylorExtend p h
        (CycloCompletion.taylorAt hm _ (aeval_root_cyclotomic P.base (P.Twist m) m) x) =
      P.taylorFrobenius p h
        (CycloCompletion.taylorAt hn _ (aeval_root_cyclotomic P.base (P.Twist n) n) x) := by
  rw [taylorExtend_eq_taylorFrobenius_iff]
  have h1 := CycloCompletion.map_taylorAt_root hm (IsScalarTower.toAlgHom P.base (P.Twist m)
    (P.TwistCompletion p m)) x
  have h2 := CycloCompletion.map_taylorAt_root hn (P.twistFrobenius p h) x
  simp only [IsScalarTower.coe_toAlgHom] at h1
  rw [h1, cyclotomicReexpand_taylorAt p h hm hn, h2]

/-! ### Functoriality in the pair -/

section Map

variable {Q Q' : EtaleLambdaPair.{u, u}}

/-- The ring homomorphism `T_n(R/A) → T_n(R'/A')` induced by a morphism of pairs. It applies the
map of twists to the coefficients, and fixes `ζ_n` and `q - ζ_n`. -/
def taylorFactorMap (φ : P ⟶ Q) (n : ℕ+) : P.TaylorFactor n →+* Q.TaylorFactor n :=
  PowerSeries.map (AdjoinRoot.map (twistMap φ n) _ _ (map_cyclotomic (n : ℕ) _).symm.dvd)

/-- The ring homomorphism `T_{p,m}(R/A) → T_{p,m}(R'/A')` induced by a morphism of pairs. It applies
the completion of the map of twists to the coefficients, and fixes `ζ_n` and `q - ζ_m`. -/
def taylorOverlapMap (φ : P ⟶ Q) (p : ℕ) (m n : ℕ+) :
    P.TaylorOverlap p m n →+* Q.TaylorOverlap p m n :=
  PowerSeries.map (AdjoinRoot.map (twistCompletionMap φ p m) _ _
    (map_cyclotomic (n : ℕ) _).symm.dvd)

theorem taylorFactorMap_apply (φ : P ⟶ Q) (n : ℕ+) (f : P.TaylorFactor n) :
    taylorFactorMap φ n f = PowerSeries.map
      (AdjoinRoot.map (twistMap φ n) _ _ (map_cyclotomic (n : ℕ) _).symm.dvd) f :=
  (rfl)

theorem taylorOverlapMap_apply (φ : P ⟶ Q) (p : ℕ) (m n : ℕ+) (f : P.TaylorOverlap p m n) :
    taylorOverlapMap φ p m n f = PowerSeries.map
      (AdjoinRoot.map (twistCompletionMap φ p m) _ _ (map_cyclotomic (n : ℕ) _).symm.dvd) f :=
  (rfl)

@[simp]
theorem taylorFactorMap_C (φ : P ⟶ Q) (n : ℕ+)
    (x : AdjoinRoot (cyclotomic (n : ℕ) (P.Twist n))) :
    taylorFactorMap φ n (PowerSeries.C x) = PowerSeries.C
      (AdjoinRoot.map (twistMap φ n) _ _ (map_cyclotomic (n : ℕ) _).symm.dvd x) := by
  simp [taylorFactorMap_apply]

@[simp]
theorem taylorFactorMap_X (φ : P ⟶ Q) (n : ℕ+) :
    taylorFactorMap φ n PowerSeries.X = PowerSeries.X := by
  simp [taylorFactorMap_apply]

/-- The map of Taylor factors restricts to the map of the bases. -/
@[simp]
theorem taylorFactorMap_algebraMap (φ : P ⟶ Q) (n : ℕ+) (a : P.base) :
    taylorFactorMap φ n (algebraMap P.base _ a) = algebraMap Q.base _ (φ.base.hom a) := by
  simp [PowerSeries.algebraMap_apply, AdjoinRoot.algebraMap_eq', twistMap_algebraMap,
    -TensorAlong.algebraMap_apply]

@[simp]
theorem taylorFactorMap_id (n : ℕ+) :
    taylorFactorMap (𝟙 P) n = RingHom.id (P.TaylorFactor n) := by
  ext f k
  obtain ⟨x, hx⟩ := AdjoinRoot.mk_surjective (PowerSeries.coeff k f)
  simp [taylorFactorMap_apply, ← hx]

theorem taylorFactorMap_comp (φ : P ⟶ Q) (ψ : Q ⟶ Q') (n : ℕ+) :
    taylorFactorMap (φ ≫ ψ) n = (taylorFactorMap ψ n).comp (taylorFactorMap φ n) := by
  simp only [taylorFactorMap, twistMap_comp, ← PowerSeries.map_comp, AdjoinRoot.map_comp_map]

@[simp]
theorem taylorOverlapMap_C (φ : P ⟶ Q) (p : ℕ) (m n : ℕ+)
    (x : AdjoinRoot (cyclotomic (n : ℕ) (P.TwistCompletion p m))) :
    taylorOverlapMap φ p m n (PowerSeries.C x) = PowerSeries.C
      (AdjoinRoot.map (twistCompletionMap φ p m) _ _ (map_cyclotomic (n : ℕ) _).symm.dvd x) := by
  simp [taylorOverlapMap_apply]

@[simp]
theorem taylorOverlapMap_X (φ : P ⟶ Q) (p : ℕ) (m n : ℕ+) :
    taylorOverlapMap φ p m n PowerSeries.X = PowerSeries.X := by
  simp [taylorOverlapMap_apply]

/-- The map of the rings `T_{p,m}` restricts to the map of the bases. -/
@[simp]
theorem taylorOverlapMap_algebraMap (φ : P ⟶ Q) (p : ℕ) (m n : ℕ+) (a : P.base) :
    taylorOverlapMap φ p m n (algebraMap P.base _ a) = algebraMap Q.base _ (φ.base.hom a) := by
  simp [PowerSeries.algebraMap_apply, AdjoinRoot.algebraMap_eq', twistMap_algebraMap,
    IsScalarTower.algebraMap_apply P.base (P.Twist m) (P.TwistCompletion p m),
    IsScalarTower.algebraMap_apply Q.base (Q.Twist m) (Q.TwistCompletion p m),
    -TensorAlong.algebraMap_apply]

@[simp]
theorem taylorOverlapMap_id (p : ℕ) (m n : ℕ+) :
    taylorOverlapMap (𝟙 P) p m n = RingHom.id (P.TaylorOverlap p m n) := by
  ext f k
  obtain ⟨x, hx⟩ := AdjoinRoot.mk_surjective (PowerSeries.coeff k f)
  simp [taylorOverlapMap_apply, ← hx]

theorem taylorOverlapMap_comp (φ : P ⟶ Q) (ψ : Q ⟶ Q') (p : ℕ) (m n : ℕ+) :
    taylorOverlapMap (φ ≫ ψ) p m n =
      (taylorOverlapMap ψ p m n).comp (taylorOverlapMap φ p m n) := by
  simp only [taylorOverlapMap, twistCompletionMap_comp, ← PowerSeries.map_comp,
    AdjoinRoot.map_comp_map]

/-- The map of Taylor factors carries the Taylor expansion of an element of a cyclotomic completion
of `A[q]` to that of its image over `A'`. -/
theorem taylorFactorMap_taylorAt (φ : P ⟶ Q) {S : Set ℕ} (hn : (n : ℕ) ∈ S)
    (x : CycloCompletion P.base S) :
    taylorFactorMap φ n
        (CycloCompletion.taylorAt hn _ (aeval_root_cyclotomic P.base (P.Twist n) n) x) =
      CycloCompletion.taylorAt hn _ (aeval_root_cyclotomic Q.base (Q.Twist n) n)
        (CycloCompletion.map (φ.base.hom : P.base →+* Q.base) S x) := by
  have key := CycloCompletion.taylorAt_map (φ := (φ.base.hom : P.base →+* Q.base))
    (ψ := AdjoinRoot.map (twistMap φ n) _ _ (map_cyclotomic (n : ℕ) _).symm.dvd) hn
    (RingHom.ext fun a ↦ by
      simp [AdjoinRoot.algebraMap_eq', twistMap_algebraMap,
        -TensorAlong.algebraMap_apply])
    (aeval_root_cyclotomic P.base (P.Twist n) n) x
  simp only [AdjoinRoot.map_root] at key
  exact (taylorFactorMap_apply φ n _).trans key.symm

omit hp in
/-- The first Taylor map is natural in the pair. -/
theorem taylorOverlapMap_taylorExtend (φ : P ⟶ Q) (f : P.TaylorFactor m) :
    taylorOverlapMap φ p m n (P.taylorExtend p h f) =
      Q.taylorExtend p h (taylorFactorMap φ m f) := by
  -- The two composites `R^(m) → (R'^(m))^_p` agree.
  have key : (AdjoinRoot.map (twistCompletionMap φ p m) _ _
      (map_cyclotomic (m : ℕ) _).symm.dvd).comp
        (AdjoinRoot.map (algebraMap (P.Twist m) (P.TwistCompletion p m)) _ _
          (map_cyclotomic (m : ℕ) _).symm.dvd) =
      (AdjoinRoot.map (algebraMap (Q.Twist m) (Q.TwistCompletion p m)) _ _
        (map_cyclotomic (m : ℕ) _).symm.dvd).comp
        (AdjoinRoot.map (twistMap φ m) _ _ (map_cyclotomic (m : ℕ) _).symm.dvd) :=
    AdjoinRoot.ringHom_ext (RingHom.ext fun b ↦ by simp) (by simp)
  ext k
  simp only [taylorOverlapMap_apply, taylorExtend_apply, taylorFactorMap_apply,
    PowerSeries.coeff_map, RingHom.coe_coe, map_cyclotomicTransition]
  exact congrArg _ (RingHom.congr_fun key (PowerSeries.coeff k f))

/-- The second Taylor map is natural in the pair. -/
theorem taylorOverlapMap_taylorFrobenius (φ : P ⟶ Q) (g : P.TaylorFactor n) :
    taylorOverlapMap φ p m n (P.taylorFrobenius p h g) =
      Q.taylorFrobenius p h (taylorFactorMap φ n g) := by
  -- The two composites `R^(n) → (R'^(m))^_p` agree by naturality of the twist Frobenius.
  have key : (AdjoinRoot.map (twistCompletionMap φ p m) _ _
      (map_cyclotomic (n : ℕ) _).symm.dvd).comp
        (AdjoinRoot.map (RingHomClass.toRingHom (P.twistFrobenius p h)) _ _
          (map_cyclotomic (n : ℕ) _).symm.dvd) =
      (AdjoinRoot.map (RingHomClass.toRingHom (Q.twistFrobenius p h)) _ _
        (map_cyclotomic (n : ℕ) _).symm.dvd).comp
        (AdjoinRoot.map (twistMap φ n) _ _ (map_cyclotomic (n : ℕ) _).symm.dvd) :=
    AdjoinRoot.ringHom_ext (RingHom.ext fun b ↦ by simp [twistFrobenius_twistMap]) (by simp)
  rw [taylorOverlapMap_apply, taylorFrobenius_apply, taylorFrobenius_apply,
    PowerSeries.map_adicTaylorAlgHom (J := span {(p : AdjoinRoot (cyclotomic (n : ℕ)
      (Q.TwistCompletion p m)))}) (k := 1) _
      ((pow_one _).trans_le span_natCast_le_comap)]
  congr 1
  · simp only [map_sub, map_cyclotomicTransition, AdjoinRoot.map_root]
  · ext k
    simpa [taylorFactorMap_apply] using RingHom.congr_fun key (PowerSeries.coeff k g)

end Map

end TauCeti.EtaleLambdaPair
