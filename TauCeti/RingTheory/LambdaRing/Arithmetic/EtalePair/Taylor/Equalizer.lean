/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LambdaRing.Arithmetic.EtalePair.Taylor.Basic

/-!
# The Taylor equalizer of an étale algebra over a `Λ`-ring

Let `(A, R)` be a pair of a perfectly covered `Λ`-ring and an étale algebra
(`TauCeti.EtaleLambdaPair`). A family `(f_n)` of power series `f_n ∈ T_n = R^(n)[ζ_n]⟦q - ζ_n⟧`, one
for each order `n ≥ 1`, is *glued* if for every prime `p` and all orders `n = p m` the images of
`f_m` and `f_n` under the two Taylor maps to `T_{p,m} = (R^(m))^_p[ζ_n]⟦q - ζ_m⟧` agree. The glued
families form an `A`-algebra, the *Taylor equalizer* `TauCeti.EtaleLambdaPair.taylorEqualizer`

`Eq (∏_n T_n ⇉ ∏_{p, m} T_{p,m})`.

Wagner (§2.11 and Lemma 2.12) identifies this equalizer with the relative Habiro ring of `(A, R)`,
which is constructed from étale lifts of relative `q`-Witt rings. Neither that ring nor the
comparison is formalized here or elsewhere in Tau Ceti.

The equalizer is a functor of the pair, and every element of the completion `A[q]^ℕ` of `A[q]` at
all cyclotomic polynomials has a glued family of Taylor expansions
(`TauCeti.EtaleLambdaPair.taylorEqualizer.ofCycloCompletion`). This is a homomorphism of
`A`-algebras `A[q]^ℕ → taylorEqualizer P`.

## Main definitions

* `TauCeti.EtaleLambdaPair.taylorEqualizer P`: the Taylor equalizer, as an `A`-subalgebra of
  `∏_n T_n`.
* `TauCeti.EtaleLambdaPair.taylorEqualizer.taylor n`: the component `f_n`.
* `TauCeti.EtaleLambdaPair.taylorEqualizer.map`,
  `TauCeti.EtaleLambdaPair.taylorEqualizerFunctor`: functoriality in the pair.
* `TauCeti.EtaleLambdaPair.taylorEqualizer.ofCycloCompletion`: Taylor expansion
  `A[q]^ℕ → taylorEqualizer P`.

## Main results

* `TauCeti.EtaleLambdaPair.mem_taylorEqualizer_iff`,
  `TauCeti.EtaleLambdaPair.mem_taylorEqualizer_iff_cyclotomicReexpand`: the gluing condition, in
  terms of the two Taylor maps and in terms of the re-expansion around `ζ_n`.
* `TauCeti.EtaleLambdaPair.taylorEqualizer.map_ofCycloCompletion`: naturality of the Taylor
  expansion.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, §2.11 and Lemma 2.12,
  pp. 17–18.
-/

public section

noncomputable section

open CategoryTheory Ideal Polynomial

universe u

namespace TauCeti.EtaleLambdaPair

variable (P : EtaleLambdaPair.{u, u})

/-- The **Taylor equalizer** of a pair `(A, R)`: the `A`-algebra of the families `(f_n)` of power
series `f_n ∈ T_n` such that for every prime `p` and all orders `n = p * m` the two Taylor maps to
`T_{p,m}` agree on `f_m` and `f_n`. See `mem_taylorEqualizer_iff`. -/
def taylorEqualizer : Subalgebra P.base (∀ n : ℕ+, P.TaylorFactor n) :=
  ⨅ (p : ℕ) (_ : Fact p.Prime) (m : ℕ+) (n : ℕ+) (h : (n : ℕ) = p * m),
    AlgHom.equalizer ((P.taylorExtend p h).comp (Pi.evalAlgHom P.base _ m))
      ((P.taylorFrobenius p h).comp (Pi.evalAlgHom P.base _ n))

variable {P}

/-- A family belongs to the Taylor equalizer exactly when the two Taylor maps agree on its
components of orders `m` and `n = p * m`, for every prime `p` and every `m`. -/
theorem mem_taylorEqualizer_iff {f : ∀ n : ℕ+, P.TaylorFactor n} :
    f ∈ P.taylorEqualizer ↔ ∀ (p : ℕ) [Fact p.Prime] ⦃m n : ℕ+⦄ (h : (n : ℕ) = p * m),
      P.taylorExtend p h (f m) = P.taylorFrobenius p h (f n) := by
  simp [taylorEqualizer, Algebra.mem_iInf, AlgHom.mem_equalizer]

/-- A family belongs to the Taylor equalizer exactly when for every prime `p` and all orders
`n = p * m`, over the `p`-adic completion of `R^(m)`, the re-expansion around `ζ_n` of its component
of order `m` is the image of its component of order `n` under the twist Frobenius. -/
theorem mem_taylorEqualizer_iff_cyclotomicReexpand {f : ∀ n : ℕ+, P.TaylorFactor n} :
    f ∈ P.taylorEqualizer ↔ ∀ (p : ℕ) [Fact p.Prime] ⦃m n : ℕ+⦄ (h : (n : ℕ) = p * m),
      cyclotomicReexpand (P.TwistCompletion p m) p h
          (PowerSeries.map (AdjoinRoot.map (algebraMap (P.Twist m) _) _ _
            (map_cyclotomic (m : ℕ) _).symm.dvd) (f m)) =
        PowerSeries.map (AdjoinRoot.map (RingHomClass.toRingHom (P.twistFrobenius p h)) _ _
          (map_cyclotomic (n : ℕ) _).symm.dvd) (f n) := by
  simp only [mem_taylorEqualizer_iff, taylorExtend_eq_taylorFrobenius_iff]

namespace taylorEqualizer

/-- The **component of order `n`** of a glued family. -/
def taylor (n : ℕ+) : P.taylorEqualizer →ₐ[P.base] P.TaylorFactor n :=
  (Pi.evalAlgHom P.base _ n).comp P.taylorEqualizer.val

theorem taylor_apply (n : ℕ+) (f : P.taylorEqualizer) :
    taylor n f = (f : ∀ n : ℕ+, P.TaylorFactor n) n :=
  (rfl)

/-- A glued family is determined by its components. -/
@[ext]
theorem ext {f g : P.taylorEqualizer} (h : ∀ n, taylor n f = taylor n g) : f = g :=
  Subtype.ext (funext h)

/-- The two Taylor maps agree on the components of a glued family. -/
theorem taylorExtend_taylor_eq_taylorFrobenius_taylor (f : P.taylorEqualizer) (p : ℕ)
    [Fact p.Prime] {m n : ℕ+} (h : (n : ℕ) = p * m) :
    P.taylorExtend p h (taylor m f) = P.taylorFrobenius p h (taylor n f) :=
  mem_taylorEqualizer_iff.mp f.property p h

section Map

variable {Q Q' : EtaleLambdaPair.{u, u}}

/-- The ring homomorphism between Taylor equalizers induced by a morphism of pairs, which applies
the maps of twists to all coefficients. -/
def map (φ : P ⟶ Q) : P.taylorEqualizer →+* Q.taylorEqualizer :=
  (RingHom.pi fun n ↦ (taylorFactorMap φ n).comp
    (RingHomClass.toRingHom (taylor (P := P) n))).codRestrict
      Q.taylorEqualizer fun f ↦ mem_taylorEqualizer_iff.mpr fun p _ m n h ↦ by
        have := congrArg (taylorOverlapMap φ p m n)
          (taylorExtend_taylor_eq_taylorFrobenius_taylor f p h)
        rwa [taylorOverlapMap_taylorExtend, taylorOverlapMap_taylorFrobenius] at this

@[simp]
theorem taylor_map (φ : P ⟶ Q) (n : ℕ+) (f : P.taylorEqualizer) :
    taylor n (map φ f) = taylorFactorMap φ n (taylor n f) :=
  (rfl)

/-- The map of Taylor equalizers restricts to the map of the bases. -/
@[simp]
theorem map_algebraMap (φ : P ⟶ Q) (a : P.base) :
    map φ (algebraMap P.base _ a) = algebraMap Q.base _ (φ.base.hom a) := by
  ext1 n
  rw [taylor_map, AlgHom.commutes, AlgHom.commutes, taylorFactorMap_algebraMap]

@[simp]
theorem map_id : map (𝟙 P) = RingHom.id P.taylorEqualizer := by
  ext1 f
  ext1 n
  rw [taylor_map, taylorFactorMap_id, RingHom.id_apply, RingHom.id_apply]

theorem map_comp (φ : P ⟶ Q) (ψ : Q ⟶ Q') : map (φ ≫ ψ) = (map ψ).comp (map φ) := by
  ext1 f
  ext1 n
  simp only [taylor_map, taylorFactorMap_comp, RingHom.comp_apply]

end Map

section OfCycloCompletion

variable (P) in
/-- **Taylor expansion into the equalizer.** The homomorphism of `A`-algebras from the completion of
`A[q]` at all cyclotomic polynomials which sends an element to the family of its Taylor expansions
at the roots of unity `ζ_n`. -/
def ofCycloCompletion : CycloCompletion P.base {n | 0 < n} →ₐ[P.base] P.taylorEqualizer :=
  (AlgHom.pi fun n : ℕ+ ↦ CycloCompletion.taylorAt (S := {n | 0 < n}) n.pos _
    (aeval_root_cyclotomic P.base (P.Twist n) n)).codRestrict _ fun x ↦
      mem_taylorEqualizer_iff.mpr fun p _ m n h ↦
        taylorExtend_taylorAt_eq_taylorFrobenius_taylorAt p h m.pos n.pos x

/-- The component of order `n` of the image of `x` is the Taylor expansion of `x` at `ζ_n`. -/
@[simp]
theorem taylor_ofCycloCompletion (x : CycloCompletion P.base {n | 0 < n}) (n : ℕ+) :
    taylor n (ofCycloCompletion P x) =
      CycloCompletion.taylorAt n.pos _ (aeval_root_cyclotomic P.base (P.Twist n) n) x :=
  (rfl)

/-- Taylor expansion into the equalizer is natural in the pair. -/
@[simp]
theorem map_ofCycloCompletion {Q : EtaleLambdaPair.{u, u}} (φ : P ⟶ Q)
    (x : CycloCompletion P.base {n | 0 < n}) :
    map φ (ofCycloCompletion P x) =
      ofCycloCompletion Q (CycloCompletion.map (φ.base.hom : P.base →+* Q.base) _ x) := by
  ext1 n
  rw [taylor_map, taylor_ofCycloCompletion, taylor_ofCycloCompletion]
  exact taylorFactorMap_taylorAt φ n.pos x

end OfCycloCompletion

end taylorEqualizer

/-- The Taylor equalizer as a functor from pairs to commutative rings. -/
@[expose, simps]
def taylorEqualizerFunctor : EtaleLambdaPair.{u, u} ⥤ CommRingCat.{u} where
  obj P := CommRingCat.of P.taylorEqualizer
  map φ := CommRingCat.ofHom (taylorEqualizer.map φ)
  map_id P := by simp
  map_comp φ ψ := by simp [taylorEqualizer.map_comp]

end TauCeti.EtaleLambdaPair
