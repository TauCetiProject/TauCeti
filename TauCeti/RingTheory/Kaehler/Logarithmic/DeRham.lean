/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.DeRham.Basic
public import TauCeti.RingTheory.Kaehler.Logarithmic.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.Derivation.Basic
import TauCeti.LinearAlgebra.Span.Semilinear

/-!
# The logarithmic de Rham complex of a prelog ring

Let `S` be an algebra over a commutative ring `R` with a prelog structure `β : N →* S`, let `T` be a
submonoid of `N`, and let `ω¹ = LogKaehlerDifferential R β T` be the module of logarithmic Kähler
differentials of `(S, N)` over `(R, T)`. The exterior algebra `ω* = LogDeRham R β T` of `ω¹` over
`S` carries a unique `R`-linear exterior derivative `LogDeRham.extDeriv R β T` with

`d s = D s`, `d (D s) = 0`, `d (dlog n) = 0`, `d (x * y) = d x * y + (-1) ^ |x| • (x * d y)`.

It makes `ω*` a differential graded `R`-algebra, the *logarithmic de Rham complex*. No hypothesis on
the characteristic is needed. The absolute complex of `(S, N)` is the case `R = ℤ`, `T = ⊥`; applied
to a ring of Witt vectors with its Teichmüller prelog structure, it is the differential graded ring
of which the logarithmic de Rham–Witt complex of Hesselholt and Madsen is a quotient.

The complex is universal. A *logarithmic differential graded algebra* over `(S, N)` relative to
`(R, T)` is a differential graded `R`-algebra `B` with a homomorphism `S → B⁰` and an additive map
`dlog : N → B¹` with values in the cycles, killing `T`, such that `d (β n) = β n * dlog n`. As `B`
need not be graded commutative, it is also required that functions commute with the one-forms `d s`
and `dlog n`, and that these one-forms square to zero (`LogDGStructure`). Such structures on `B` are
the same as morphisms of differential graded algebras `ω* → B` (`LogDeRham.dgAlgHomEquiv`).

## Main definitions

* `TauCeti.LogDeRham R β T`: the exterior algebra of `ω¹`, with exterior derivative
  `TauCeti.LogDeRham.extDeriv R β T`.
* `TauCeti.LogDGStructure β T ℬ dB`: the structures of a logarithmic differential graded algebra
  over `(S, N)` on a differential graded algebra `(B, ℬ, dB)`.
* `TauCeti.LogDGStructure.liftLogDeRham`: the induced morphism `ω* → B`.
* `TauCeti.LogDeRham.map`: functoriality for maps of prelog rings.
* `TauCeti.LogDeRham.ofKaehlerDeRham`: the map from the ordinary to the logarithmic de Rham complex.

## Main results

* `TauCeti.LogDeRham.isExtDeriv_extDeriv`, `TauCeti.LogDeRham.isDGAlgebra`: `extDeriv R β T` is an
  exterior derivative extending the universal derivation `S → ω¹`, and `ω*` is a differential graded
  algebra.
* `TauCeti.LogDeRham.extDeriv_ι_dlog`, `TauCeti.LogDeRham.extDeriv_ιMulti_dlog`: the forms `dlog n`
  and their products are closed.
* `TauCeti.LogDeRham.extDeriv_unique`, `TauCeti.LogDeRham.extDeriv_unique_of_isExtDeriv`:
  uniqueness of the exterior derivative.
* `TauCeti.LogDeRham.dgAlgHomEquiv`: the universal property, natural in `B` and in the prelog ring
  by `TauCeti.LogDGStructure.liftLogDeRham_map` and
  `TauCeti.LogDGStructure.liftLogDeRham_compPrelog`.
* `TauCeti.LogDeRham.map_eq_semilinearMap`,
  `TauCeti.LogDeRham.ofKaehlerDeRham_eq_exteriorAlgebraMap`: the morphisms `map` and
  `ofKaehlerDeRham` are the maps of exterior algebras induced by the corresponding maps of
  one-forms.
* `TauCeti.LogDGStructure.liftLogDeRham_comp_ofKaehlerDeRham`: on ordinary forms, the morphism
  attached to a structure is the one attached to its homomorphism `S → B`.
* `TauCeti.LogDeRham.ofKaehlerDeRham_bijective_iff`: the logarithmic de Rham complex is the ordinary
  one if and only if this holds in degree one.
* `TauCeti.LogDeRham.ofKaehlerDeRham_bijective`: this is the case for a prelog structure with values
  in the units whose values on `T` are killed by `d`, in particular for the trivial log structure
  `N = Sˣ` with `T = ⊥`.

## Implementation notes

The exterior derivative on one-forms is additive but not `S`-linear, so it cannot be obtained
directly from the universal property of `ω¹`. Instead `ω ↦ (ω, dω)` is semilinear for the action
`Derivation.leibnizAction` of `S` on `ω¹ × ω*`, and it is the semilinear map
`TauCeti.LogKaehlerDifferential.liftSemilinear` attached to the logarithmic derivation
`s ↦ (ds, 0)`, `n ↦ (dlog n, 0)`. The extension to all forms is
`Derivation.exists_isExtDeriv_of_semilinearMap`.

## References

* K. Kato, *Logarithmic structures of Fontaine–Illusie*, in Algebraic analysis, geometry, and
  number theory, Johns Hopkins Univ. Press (1989), §1.7 and §1.9.
* L. Hesselholt and I. Madsen, *On the K-theory of local fields*, Ann. of Math. 158 (2003), §2.2 and
  §3.2.
-/

public section

noncomputable section

namespace TauCeti

open CliffordAlgebra
open TauCeti.ExteriorAlgebra (restrictScalarsIntegerGrading)

section Def

variable (R : Type*) {S N : Type*} [CommRing R] [CommRing S] [Algebra R S] [CommMonoid N]
  (β : N →* S) (T : Submonoid N)

/-- The **logarithmic de Rham algebra** `ω*` of the prelog ring `(S, N)`, with prelog structure `β`,
over `(R, T)`: the exterior algebra over `S` of the module of logarithmic Kähler differentials. Its
differential is `TauCeti.LogDeRham.extDeriv`. -/
abbrev LogDeRham : Type _ := ExteriorAlgebra S (LogKaehlerDifferential R β T)

end Def

namespace LogDeRham

open LogKaehlerDifferential (D dlog)

section Construction

variable {R S N : Type*} [CommRing R] [CommRing S] [Algebra R S] [CommMonoid N]
  {β : N →* S} {T : Submonoid N}

/-- **Induction on logarithmic forms**: a property of elements of `ω*` closed under sums and
products holds for all of them if it holds for functions and for the one-forms `d s` and
`dlog n`. -/
@[elab_as_elim]
theorem inductionOn {motive : LogDeRham R β T → Prop} (x : LogDeRham R β T)
    (algebraMap : ∀ s : S, motive (algebraMap S _ s))
    (ι_D : ∀ s : S, motive (ExteriorAlgebra.ι S (D R β T s)))
    (ι_dlog : ∀ n : N, motive (ExteriorAlgebra.ι S (dlog R β T (.ofMul n))))
    (mul : ∀ x y, motive x → motive y → motive (x * y))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x :=
  ExteriorAlgebra.induction_of_span_eq_top
    (LogKaehlerDifferential.span_range_sumElim_D_dlog R β T) algebraMap
    (Sum.rec ι_D ι_dlog) mul add x

/-- Ring homomorphisms out of the logarithmic de Rham algebra agree if they agree on functions and
on the one-forms `d s` and `dlog n`. -/
theorem ringHom_ext {A : Type*} [Semiring A] {f g : LogDeRham R β T →+* A}
    (h_algebraMap : ∀ s : S, f (algebraMap S _ s) = g (algebraMap S _ s))
    (h_ι_D : ∀ s : S, f (ExteriorAlgebra.ι S (D R β T s)) = g (ExteriorAlgebra.ι S (D R β T s)))
    (h_ι_dlog : ∀ n : N, f (ExteriorAlgebra.ι S (dlog R β T (.ofMul n))) =
      g (ExteriorAlgebra.ι S (dlog R β T (.ofMul n)))) : f = g :=
  ExteriorAlgebra.ringHom_ext_of_span_eq_top
    (LogKaehlerDifferential.span_range_sumElim_D_dlog R β T) h_algebraMap
    (Sum.rec h_ι_D h_ι_dlog)

/-! ### The exterior derivative -/

variable (R β T) in
private theorem exists_isExtDeriv : ∃ d : LogDeRham R β T →ₗ[R] LogDeRham R β T,
    (D R β T).IsExtDeriv d ∧ ∀ i, d (ExteriorAlgebra.ι S
      (Sum.elim (D R β T) (fun n ↦ dlog R β T (.ofMul n)) i)) = 0 :=
  let G : LogKaehlerDifferential R β T →ₛₗ[(D R β T).leibnizAction]
      LogKaehlerDifferential R β T × LogDeRham R β T :=
    LogKaehlerDifferential.liftSemilinear
      ((AddMonoidHom.inl _ _).comp (D R β T : S →+ _)) ((AddMonoidHom.inl _ _).comp (dlog R β T))
      (fun s t ↦ by simp) (by simp)
      (fun n ↦ by simp [LogKaehlerDifferential.D_apply_eq_smul_dlog])
      fun t ht ↦ by simp [LogKaehlerDifferential.dlog_of_mem R β T ht]
  have hD (s : S) : G (D R β T s) = (D R β T s, 0) := by simp [G]
  (D R β T).exists_isExtDeriv_of_semilinearMap
    (LogKaehlerDifferential.span_range_sumElim_D_dlog R β T) G
    (Sum.rec hD fun n ↦ by simp [G]) hD

variable (R β T) in
/-- **The exterior derivative of the logarithmic de Rham complex**: the `R`-linear endomorphism of
`ω*` which is the universal derivation `S → ω¹` on functions, kills the one-forms `d s` and `dlog n`
and satisfies the graded Leibniz rule `LogDeRham.extDeriv_mul`. -/
def extDeriv : LogDeRham R β T →ₗ[R] LogDeRham R β T :=
  (exists_isExtDeriv R β T).choose

variable (R β T) in
/-- `extDeriv R β T` is an exterior derivative extending the universal derivation `S → ω¹`. -/
theorem isExtDeriv_extDeriv : (D R β T).IsExtDeriv (extDeriv R β T) :=
  (exists_isExtDeriv R β T).choose_spec.1

variable (R β T) in
/-- **The logarithmic de Rham complex is a differential graded `R`-algebra.** -/
theorem isDGAlgebra :
    IsDGAlgebra (restrictScalarsIntegerGrading R S (LogKaehlerDifferential R β T))
      (extDeriv R β T) :=
  (isExtDeriv_extDeriv R β T).toIsDGAlgebra

/-- On functions the exterior derivative is the universal derivation. -/
@[simp]
theorem extDeriv_algebraMap (s : S) :
    extDeriv R β T (algebraMap S _ s) = ExteriorAlgebra.ι S (D R β T s) :=
  (isExtDeriv_extDeriv R β T).map_algebraMap_eq_ι s

/-- The one-forms `d s` are closed. -/
@[simp]
theorem extDeriv_ι_D (s : S) : extDeriv R β T (ExteriorAlgebra.ι S (D R β T s)) = 0 :=
  (isExtDeriv_extDeriv R β T).map_ι_d s

/-- The logarithmic differentials `dlog n` are closed. -/
@[simp]
theorem extDeriv_ι_dlog (n : Additive N) :
    extDeriv R β T (ExteriorAlgebra.ι S (dlog R β T n)) = 0 := by
  simpa only [extDeriv, Sum.elim_inr, ofMul_toMul] using
    (exists_isExtDeriv R β T).choose_spec.2 (.inr n.toMul)

/-- The exterior derivative kills `1`. -/
@[simp]
theorem extDeriv_one : extDeriv R β T 1 = 0 :=
  (isExtDeriv_extDeriv R β T).map_one_eq_zero

/-- **The graded Leibniz rule**, with the sign written as the grade involution. -/
theorem extDeriv_mul (x y : LogDeRham R β T) :
    extDeriv R β T (x * y) = extDeriv R β T x * y +
      involute (Q := (0 : QuadraticForm S (LogKaehlerDifferential R β T))) x *
        extDeriv R β T y :=
  (isExtDeriv_extDeriv R β T).leibniz_involute x y

/-- The Leibniz rule for multiplication by a function: `d (s • x) = ds ∧ x + s • dx`. -/
@[simp]
theorem extDeriv_smul (s : S) (x : LogDeRham R β T) :
    extDeriv R β T (s • x) =
      ExteriorAlgebra.ι S (D R β T s) * x + s • extDeriv R β T x :=
  (isExtDeriv_extDeriv R β T).leibniz_smul s x

/-- The exterior derivative maps `n`-forms to `(n + 1)`-forms. -/
theorem extDeriv_mem_exteriorPower {n : ℕ} {x : LogDeRham R β T}
    (hx : x ∈ ⋀[S]^n (LogKaehlerDifferential R β T)) :
    extDeriv R β T x ∈ ⋀[S]^(n + 1) (LogKaehlerDifferential R β T) :=
  (isExtDeriv_extDeriv R β T).map_mem_exteriorPower hx

/-- The exterior derivative squares to zero. -/
@[simp]
theorem extDeriv_extDeriv (x : LogDeRham R β T) : extDeriv R β T (extDeriv R β T x) = 0 :=
  (isExtDeriv_extDeriv R β T).sq_zero x

/-- Products of logarithmic differentials are closed. -/
@[simp]
theorem extDeriv_ιMulti_dlog {n : ℕ} (v : Fin n → Additive N) :
    extDeriv R β T (ExteriorAlgebra.ιMulti S n fun i ↦ dlog R β T (v i)) = 0 :=
  (isExtDeriv_extDeriv R β T).map_ιMulti_eq_zero _ fun i ↦ extDeriv_ι_dlog (v i)

/-- **Uniqueness of the exterior derivative**: an `R`-linear endomorphism of `ω*` which is the
universal derivation `S → ω¹` on functions, kills the one-forms `d s` and `dlog n` and satisfies the
graded Leibniz rule is `extDeriv R β T`. -/
theorem extDeriv_unique {d : LogDeRham R β T →ₗ[R] LogDeRham R β T}
    (h_algebraMap : ∀ s : S, d (algebraMap S _ s) = ExteriorAlgebra.ι S (D R β T s))
    (h_ι_D : ∀ s : S, d (ExteriorAlgebra.ι S (D R β T s)) = 0)
    (h_ι_dlog : ∀ n : N, d (ExteriorAlgebra.ι S (dlog R β T (.ofMul n))) = 0)
    (h_mul : ∀ x y, d (x * y) = d x * y +
      involute (Q := (0 : QuadraticForm S (LogKaehlerDifferential R β T))) x * d y) :
    d = extDeriv R β T :=
  _root_.ExteriorAlgebra.twistedDerivation_ext_of_span_eq_top
    (LogKaehlerDifferential.span_range_sumElim_D_dlog R β T) h_mul extDeriv_mul
    (by simp [h_algebraMap])
    (Sum.rec (fun s ↦ by simp [h_ι_D]) fun n ↦ by simp [h_ι_dlog])

/-- `extDeriv R β T` is the only exterior derivative on `ω*` extending the universal derivation
`S → ω¹` which kills the logarithmic differentials. -/
theorem extDeriv_unique_of_isExtDeriv {d : LogDeRham R β T →ₗ[R] LogDeRham R β T}
    (hd : (D R β T).IsExtDeriv d)
    (h : ∀ n : N, d (ExteriorAlgebra.ι S (dlog R β T (.ofMul n))) = 0) : d = extDeriv R β T :=
  extDeriv_unique hd.map_algebraMap_eq_ι hd.map_ι_d h hd.leibniz_involute

end Construction

end LogDeRham

/-! ### The universal property -/

section Universal

variable {R S N B C : Type*} [CommRing R] [CommRing S] [Algebra R S] [CommMonoid N]
  [Ring B] [Algebra R B] {ℬ : ℤ → Submodule R B} {dB : B →ₗ[R] B}
  [Ring C] [Algebra R C] {𝒞 : ℤ → Submodule R C} {dC : C →ₗ[R] C}

/-- The structure of a **logarithmic differential graded algebra** over the prelog ring `(S, N)`,
with prelog structure `β`, relative to `(R, T)`, on a differential graded `R`-algebra `B` with
grading `ℬ` and differential `dB`: a homomorphism `S → B⁰` and an additive map `dlog : N → B¹`, with
values in the cycles and killing `T`, such that `d (β n) = β n * dlog n`. As `B` is not assumed to
be graded commutative, the structure includes the commutation relations needed: functions commute
with the one-forms `d s` and `dlog n`, and these square to zero. -/
@[ext]
structure LogDGStructure (β : N →* S) (T : Submonoid N) (ℬ : ℤ → Submodule R B)
    (dB : B →ₗ[R] B) where
  /-- The homomorphism `S → B`. -/
  toAlgHom : S →ₐ[R] B
  /-- The logarithmic differential `N → B`, an additive map out of `Additive N`. -/
  dlog : Additive N →+ B
  /-- Functions have degree zero. -/
  toAlgHom_mem (s : S) : toAlgHom s ∈ ℬ 0
  /-- Logarithmic differentials have degree one. -/
  dlog_mem (n : N) : dlog (.ofMul n) ∈ ℬ 1
  /-- The compatibility `d (β n) = β n * dlog n`. -/
  d_eq_mul_dlog (n : N) : dB (toAlgHom (β n)) = toAlgHom (β n) * dlog (.ofMul n)
  /-- Logarithmic differentials are closed. -/
  d_dlog (n : N) : dB (dlog (.ofMul n)) = 0
  /-- `dlog` vanishes on the base monoid `T`. -/
  dlog_of_mem {t : N} (ht : t ∈ T) : dlog (.ofMul t) = 0
  /-- Functions commute with the differentials of functions. -/
  commute_d (s t : S) : Commute (toAlgHom s) (dB (toAlgHom t))
  /-- Functions commute with logarithmic differentials. -/
  commute_dlog (s : S) (n : N) : Commute (toAlgHom s) (dlog (.ofMul n))
  /-- The differential of a function squares to zero. -/
  d_mul_self (s : S) : dB (toAlgHom s) * dB (toAlgHom s) = 0
  /-- A logarithmic differential squares to zero. -/
  dlog_mul_self (n : N) : dlog (.ofMul n) * dlog (.ofMul n) = 0

namespace LogDGStructure

variable {β : N →* S} {T : Submonoid N}

/-- Restriction of a logarithmic differential graded algebra structure along a map of prelog rings
`(S, N) → (S', N')`, given by `f : S → S'` and `φ : N → N'`. -/
def compPrelog {S' N' : Type*} [CommRing S'] [Algebra R S'] [CommMonoid N'] {β' : N' →* S'}
    {T' : Submonoid N'} (δ : LogDGStructure β' T' ℬ dB) (f : S →ₐ[R] S') (φ : N →* N')
    (hφ : ∀ n, β' (φ n) = f (β n)) (hT : T ≤ T'.comap φ) : LogDGStructure β T ℬ dB where
  toAlgHom := δ.toAlgHom.comp f
  dlog := δ.dlog.comp φ.toAdditive
  toAlgHom_mem s := δ.toAlgHom_mem (f s)
  dlog_mem n := δ.dlog_mem (φ n)
  d_eq_mul_dlog n := by simpa [hφ] using δ.d_eq_mul_dlog (φ n)
  d_dlog n := δ.d_dlog (φ n)
  dlog_of_mem ht := δ.dlog_of_mem (hT ht)
  commute_d s t := δ.commute_d (f s) (f t)
  commute_dlog s n := δ.commute_dlog (f s) (φ n)
  d_mul_self s := δ.d_mul_self (f s)
  dlog_mul_self n := δ.dlog_mul_self (φ n)

/-- On functions, restriction along a map of prelog rings is precomposition with `f`. -/
@[simp]
theorem compPrelog_toAlgHom {S' N' : Type*} [CommRing S'] [Algebra R S'] [CommMonoid N']
    {β' : N' →* S'} {T' : Submonoid N'} (δ : LogDGStructure β' T' ℬ dB) (f : S →ₐ[R] S')
    (φ : N →* N') (hφ : ∀ n, β' (φ n) = f (β n)) (hT : T ≤ T'.comap φ) (s : S) :
    (δ.compPrelog f φ hφ hT).toAlgHom s = δ.toAlgHom (f s) := (rfl)

/-- On logarithmic differentials, restriction along a map of prelog rings is precomposition with
`φ`. -/
@[simp]
theorem compPrelog_dlog {S' N' : Type*} [CommRing S'] [Algebra R S'] [CommMonoid N']
    {β' : N' →* S'} {T' : Submonoid N'} (δ : LogDGStructure β' T' ℬ dB) (f : S →ₐ[R] S')
    (φ : N →* N') (hφ : ∀ n, β' (φ n) = f (β n)) (hT : T ≤ T'.comap φ) (n : N) :
    (δ.compPrelog f φ hφ hT).dlog (.ofMul n) = δ.dlog (.ofMul (φ n)) := (rfl)

variable [GradedAlgebra ℬ] [GradedAlgebra 𝒞] (δ : LogDGStructure β T ℬ dB)

/-- The image of a logarithmic differential graded algebra structure under a morphism of
differential graded algebras. -/
def map (hB : IsDGAlgebra ℬ dB) (hC : IsDGAlgebra 𝒞 dC) (Φ : DGAlgHom hB hC) :
    LogDGStructure β T 𝒞 dC where
  toAlgHom := (Φ : B →ₐ[R] C).comp δ.toAlgHom
  dlog := (Φ : B →+ C).comp δ.dlog
  toAlgHom_mem s := Φ.map_mem (δ.toAlgHom_mem s)
  dlog_mem n := Φ.map_mem (δ.dlog_mem n)
  d_eq_mul_dlog n := by simp [δ.d_eq_mul_dlog]
  d_dlog n := by simp [δ.d_dlog]
  dlog_of_mem ht := by simp [δ.dlog_of_mem ht]
  commute_d s t := by simpa using (δ.commute_d s t).map Φ
  commute_dlog s n := by simpa using (δ.commute_dlog s n).map Φ
  d_mul_self s := by simp [← map_mul, δ.d_mul_self]
  dlog_mul_self n := by simp [← map_mul, δ.dlog_mul_self]

/-- The image structure sends a function `s` to the image of `s`. -/
@[simp]
theorem map_toAlgHom (hB : IsDGAlgebra ℬ dB) (hC : IsDGAlgebra 𝒞 dC) (Φ : DGAlgHom hB hC)
    (s : S) : (δ.map hB hC Φ).toAlgHom s = Φ (δ.toAlgHom s) := (rfl)

/-- The image structure sends `n` to the image of `dlog n`. -/
@[simp]
theorem map_dlog (hB : IsDGAlgebra ℬ dB) (hC : IsDGAlgebra 𝒞 dC) (Φ : DGAlgHom hB hC)
    (n : Additive N) : (δ.map hB hC Φ).dlog n = Φ (δ.dlog n) := (rfl)

/-- The map `ω¹ → B` with `d s ↦ d s` and `dlog n ↦ dlog n`, semilinear along `S → B`. -/
private def oneForms (hB : IsDGAlgebra ℬ dB) :
    LogKaehlerDifferential R β T →ₛₗ[(δ.toAlgHom : S →+* B)] B :=
  LogKaehlerDifferential.liftSemilinear ((dB : B →+ B).comp (δ.toAlgHom : S →+ B)) δ.dlog
    (fun s t ↦ by
      simpa using hB.toIsNonUnitalDGAlgebra.leibniz_of_mem_zero_of_commute (δ.toAlgHom_mem s)
        (δ.commute_d t s))
    (fun r ↦ by simp [hB.map_algebraMap])
    (fun n ↦ by simpa using δ.d_eq_mul_dlog n) fun _ ht ↦ δ.dlog_of_mem ht

/-- The values of `oneForms` on the spanning family of the `d s` and the `dlog n`. -/
private def generator : S ⊕ N → B :=
  Sum.elim (fun s ↦ dB (δ.toAlgHom s)) fun n ↦ δ.dlog (.ofMul n)

omit [GradedAlgebra ℬ] in
private theorem generator_inl (s : S) : δ.generator (.inl s) = dB (δ.toAlgHom s) := rfl

omit [GradedAlgebra ℬ] in
private theorem generator_inr (n : N) : δ.generator (.inr n) = δ.dlog (.ofMul n) := rfl

private theorem oneForms_elim (hB : IsDGAlgebra ℬ dB) (i : S ⊕ N) :
    δ.oneForms hB
      (Sum.elim (LogKaehlerDifferential.D R β T)
        (fun n ↦ LogKaehlerDifferential.dlog R β T (.ofMul n)) i) =
      δ.generator i := by
  cases i <;> simp [oneForms, generator_inl, generator_inr]

private theorem commute_oneForms_elim (hB : IsDGAlgebra ℬ dB) (s : S) (i : S ⊕ N) :
    Commute (δ.toAlgHom s) (δ.oneForms hB
      (Sum.elim (LogKaehlerDifferential.D R β T)
        (fun n ↦ LogKaehlerDifferential.dlog R β T (.ofMul n)) i)) := by
  rw [oneForms_elim]
  rcases i with t | n
  · rw [generator_inl]
    exact δ.commute_d s t
  · rw [generator_inr]
    exact δ.commute_dlog s n

private theorem generator_mul_add_mul_swap (hB : IsDGAlgebra ℬ dB) (i j : S ⊕ N) :
    δ.generator i * δ.generator j + δ.generator j * δ.generator i = 0 := by
  have hd (s : S) (n : N) :
      dB (δ.toAlgHom s) * δ.dlog (.ofMul n) + δ.dlog (.ofMul n) * dB (δ.toAlgHom s) = 0 :=
    hB.toIsNonUnitalDGAlgebra.map_mul_add_mul_map_eq_zero_of_commute odd_one (δ.dlog_mem n)
      (δ.d_dlog n) (δ.commute_dlog s n)
  rcases i with s | m <;> rcases j with t | n <;> simp only [generator_inl, generator_inr]
  · exact hB.toIsNonUnitalDGAlgebra.map_mul_add_mul_map_eq_zero_of_commute odd_one
      (by simpa using hB.map_mem (δ.toAlgHom_mem t)) (hB.sq_zero _) (δ.commute_d s t)
  · exact hd s n
  · rw [add_comm]
    exact hd t m
  · have h := δ.dlog_mul_self (m * n)
    simp only [ofMul_mul, map_add, add_mul, mul_add] at h
    simpa [δ.dlog_mul_self, add_comm] using h

/-- **The morphism from the logarithmic de Rham complex** to a logarithmic differential graded
algebra, extending the given maps on functions and on logarithmic differentials. -/
def liftLogDeRham (hB : IsDGAlgebra ℬ dB) : DGAlgHom (LogDeRham.isDGAlgebra R β T) hB :=
  (LogDeRham.isExtDeriv_extDeriv R β T).toDGAlgHom hB
    (ExteriorAlgebra.liftSemilinear δ.toAlgHom (δ.oneForms hB)
      (LinearMap.commute_of_span_range_eq_top _
        (LogKaehlerDifferential.span_range_sumElim_D_dlog R β T) (δ.commute_oneForms_elim hB))
      (LinearMap.mul_self_eq_zero_of_span_range_eq_top _
        (LogKaehlerDifferential.span_range_sumElim_D_dlog R β T) (δ.commute_oneForms_elim hB)
        (fun i ↦ by
          rw [oneForms_elim]
          rcases i with s | n
          · rw [generator_inl, δ.d_mul_self]
          · rw [generator_inr, δ.dlog_mul_self])
        fun i j _ ↦ by
          rw [oneForms_elim, oneForms_elim]
          exact δ.generator_mul_add_mul_swap hB i j))
    (LogKaehlerDifferential.span_range_sumElim_D_dlog R β T)
    (fun s ↦ by simpa using δ.toAlgHom_mem s)
    (fun i ↦ by
      rw [ExteriorAlgebra.liftSemilinear_ι, oneForms_elim]
      rcases i with s | n
      · simpa [generator_inl] using hB.map_mem (δ.toAlgHom_mem s)
      · rw [generator_inr]
        exact δ.dlog_mem n)
    (fun s ↦ by simp [oneForms])
    (fun i ↦ by
      rw [ExteriorAlgebra.liftSemilinear_ι, oneForms_elim]
      rcases i with s | n
      · simp [generator_inl, hB.sq_zero]
      · simp [generator_inr, δ.d_dlog])

/-- `liftLogDeRham` is the given homomorphism on functions. -/
@[simp]
theorem liftLogDeRham_algebraMap (hB : IsDGAlgebra ℬ dB) (s : S) :
    δ.liftLogDeRham hB (algebraMap S _ s) = δ.toAlgHom s := by
  simp [liftLogDeRham]

/-- `liftLogDeRham` sends the one-form `d s` to the differential of the image of `s`. -/
@[simp]
theorem liftLogDeRham_ι_D (hB : IsDGAlgebra ℬ dB) (s : S) :
    δ.liftLogDeRham hB (ExteriorAlgebra.ι S (LogKaehlerDifferential.D R β T s)) =
      dB (δ.toAlgHom s) := by
  rw [← LogDeRham.extDeriv_algebraMap, ← DGAlgHom.map_d, liftLogDeRham_algebraMap]

/-- `liftLogDeRham` sends `dlog n` to the given logarithmic differential of `n`. -/
@[simp]
theorem liftLogDeRham_ι_dlog (hB : IsDGAlgebra ℬ dB) (n : Additive N) :
    δ.liftLogDeRham hB (ExteriorAlgebra.ι S (LogKaehlerDifferential.dlog R β T n)) =
      δ.dlog n := by
  simp [liftLogDeRham, oneForms]

/-- `liftLogDeRham` turns multiplication by `s` into left multiplication by the image of `s`. -/
@[simp]
theorem liftLogDeRham_smul (hB : IsDGAlgebra ℬ dB) (s : S) (x : LogDeRham R β T) :
    δ.liftLogDeRham hB (s • x) = δ.toAlgHom s * δ.liftLogDeRham hB x := by
  rw [Algebra.smul_def, map_mul, liftLogDeRham_algebraMap]

end LogDGStructure

end Universal

namespace LogDeRham

open LogKaehlerDifferential (D dlog)

section Universal

variable {R S N B : Type*} [CommRing R] [CommRing S] [Algebra R S] [CommMonoid N]
  {β : N →* S} {T : Submonoid N} [Ring B] [Algebra R B] {ℬ : ℤ → Submodule R B} [GradedAlgebra ℬ]
  {dB : B →ₗ[R] B}

/-- Morphisms of differential graded algebras out of the logarithmic de Rham complex agree if they
agree on functions and on logarithmic differentials. -/
@[ext]
theorem dgAlgHom_ext {hB : IsDGAlgebra ℬ dB} {Φ Ψ : DGAlgHom (isDGAlgebra R β T) hB}
    (h : ∀ s : S, Φ (algebraMap S _ s) = Ψ (algebraMap S _ s))
    (hdlog : ∀ n : N, Φ (ExteriorAlgebra.ι S (dlog R β T (.ofMul n))) =
      Ψ (ExteriorAlgebra.ι S (dlog R β T (.ofMul n)))) : Φ = Ψ := by
  have : (Φ : LogDeRham R β T →+* B) = Ψ := ringHom_ext h
    (fun s ↦ by simpa using congrArg dB (h s)) hdlog
  exact DGAlgHom.ext fun x ↦ congr($this x)

/-- The morphism attached to the image of a structure under a morphism `Φ` of differential graded
algebras is the composite with `Φ`. -/
@[simp]
theorem _root_.TauCeti.LogDGStructure.liftLogDeRham_map {C : Type*} [Ring C] [Algebra R C]
    {𝒞 : ℤ → Submodule R C} [GradedAlgebra 𝒞] {dC : C →ₗ[R] C} (hB : IsDGAlgebra ℬ dB)
    (hC : IsDGAlgebra 𝒞 dC) (δ : LogDGStructure β T ℬ dB) (Φ : DGAlgHom hB hC) :
    (δ.map hB hC Φ).liftLogDeRham hC = Φ.comp (δ.liftLogDeRham hB) := by
  ext <;> simp

variable (R β T) in
/-- The logarithmic de Rham complex is a logarithmic differential graded algebra over `(S, N)`. -/
def universal : LogDGStructure β T
    (restrictScalarsIntegerGrading R S (LogKaehlerDifferential R β T)) (extDeriv R β T) where
  toAlgHom := IsScalarTower.toAlgHom R S _
  dlog := (ExteriorAlgebra.ι S).toAddMonoidHom.comp (dlog R β T)
  toAlgHom_mem := ExteriorAlgebra.algebraMap_mem_restrictScalarsIntegerGrading_zero
  dlog_mem n := ExteriorAlgebra.ι_mem_restrictScalarsIntegerGrading_one _
  d_eq_mul_dlog n := by
    simp [LogKaehlerDifferential.D_apply_eq_smul_dlog, Algebra.smul_def]
  d_dlog n := by simp
  dlog_of_mem ht := by simp [LogKaehlerDifferential.dlog_of_mem R β T ht]
  commute_d s t := by
    rw [IsScalarTower.toAlgHom_apply]
    exact Algebra.commute_algebraMap_left s _
  commute_dlog s n := by
    rw [IsScalarTower.toAlgHom_apply]
    exact Algebra.commute_algebraMap_left s _
  d_mul_self s := by simp
  dlog_mul_self n := by simp

/-- The universal structure sends `s` to the function `s`. -/
@[simp]
theorem universal_toAlgHom (s : S) : (universal R β T).toAlgHom s = algebraMap S _ s := (rfl)

/-- The universal structure sends `n` to the one-form `dlog n`. -/
@[simp]
theorem universal_dlog (n : Additive N) :
    (universal R β T).dlog n = ExteriorAlgebra.ι S (dlog R β T n) := (rfl)

/-- The morphism attached to the universal structure is the identity. -/
@[simp]
theorem liftLogDeRham_universal :
    (universal R β T).liftLogDeRham (isDGAlgebra R β T) = DGAlgHom.id (isDGAlgebra R β T) := by
  ext <;> simp

/-- Every structure is the image of the universal one under the morphism attached to it. -/
@[simp]
theorem universal_map_liftLogDeRham (hB : IsDGAlgebra ℬ dB) (δ : LogDGStructure β T ℬ dB) :
    (universal R β T).map _ hB (δ.liftLogDeRham hB) = δ := by
  ext <;> simp

/-- **The universal property of the logarithmic de Rham complex.** Morphisms of differential graded
algebras `ω* → B` correspond to structures of a logarithmic differential graded algebra over
`(S, N)` on `B`. -/
def dgAlgHomEquiv (hB : IsDGAlgebra ℬ dB) :
    DGAlgHom (isDGAlgebra R β T) hB ≃ LogDGStructure β T ℬ dB where
  toFun Φ := (universal R β T).map _ hB Φ
  invFun δ := δ.liftLogDeRham hB
  left_inv Φ := by ext <;> simp
  right_inv := universal_map_liftLogDeRham hB

/-- A morphism corresponds to the image of the universal structure. -/
@[simp]
theorem dgAlgHomEquiv_apply (hB : IsDGAlgebra ℬ dB) (Φ : DGAlgHom (isDGAlgebra R β T) hB) :
    dgAlgHomEquiv hB Φ = (universal R β T).map _ hB Φ :=
  (rfl)

/-- A structure corresponds to the morphism `liftLogDeRham`. -/
@[simp]
theorem dgAlgHomEquiv_symm_apply (hB : IsDGAlgebra ℬ dB) (δ : LogDGStructure β T ℬ dB) :
    (dgAlgHomEquiv hB).symm δ = δ.liftLogDeRham hB :=
  (rfl)

end Universal

section Map

/-! ### Functoriality -/

variable {R S N S' N' S'' N'' : Type*} [CommRing R] [CommRing S] [Algebra R S] [CommMonoid N]
  [CommRing S'] [Algebra R S'] [CommMonoid N'] [CommRing S''] [Algebra R S''] [CommMonoid N'']
  {β : N →* S} {T : Submonoid N} {β' : N' →* S'} {T' : Submonoid N'} {β'' : N'' →* S''}
  {T'' : Submonoid N''}

/-- **Functoriality of the logarithmic de Rham complex.** A map `(S, N) → (S', N')` of prelog rings
over `R`, given by `f : S → S'` and `φ : N → N'`, which maps `T` into `T'`, induces a morphism of
differential graded algebras with `d s ↦ d (f s)` and `dlog n ↦ dlog (φ n)`. -/
def map (f : S →ₐ[R] S') (φ : N →* N') (hφ : ∀ n, β' (φ n) = f (β n)) (hT : T ≤ T'.comap φ) :
    DGAlgHom (isDGAlgebra R β T) (isDGAlgebra R β' T') :=
  ((universal R β' T').compPrelog f φ hφ hT).liftLogDeRham _

section Apply

variable (f : S →ₐ[R] S') (φ : N →* N') (hφ : ∀ n, β' (φ n) = f (β n)) (hT : T ≤ T'.comap φ)

/-- On functions the induced map is `f`. -/
@[simp]
theorem map_algebraMap (s : S) : map f φ hφ hT (algebraMap S _ s) = algebraMap S' _ (f s) := by
  simp [map]

/-- The induced map is semilinear along `f`. -/
@[simp]
theorem map_smul (s : S) (x : LogDeRham R β T) :
    map f φ hφ hT (s • x) = f s • map f φ hφ hT x := by
  simp [map, Algebra.smul_def]

/-- The induced map is the map of exterior algebras attached to the semilinear map
`TauCeti.LogKaehlerDifferential.mapSemilinear` of one-forms. -/
theorem map_eq_semilinearMap (x : LogDeRham R β T) :
    map f φ hφ hT x =
      ExteriorAlgebra.semilinearMap (LogKaehlerDifferential.mapSemilinear f φ hφ hT) x := by
  have h : (map f φ hφ hT : LogDeRham R β T →+* LogDeRham R β' T') =
      ExteriorAlgebra.semilinearMap (LogKaehlerDifferential.mapSemilinear f φ hφ hT) :=
    ringHom_ext (by simp) (by simp [map]) (by simp [map])
  exact congr($h x)

/-- On one-forms the induced map is `TauCeti.LogKaehlerDifferential.mapSemilinear`. -/
@[simp]
theorem map_ι (ω : LogKaehlerDifferential R β T) :
    map f φ hφ hT (ExteriorAlgebra.ι S ω) =
      ExteriorAlgebra.ι S' (LogKaehlerDifferential.mapSemilinear f φ hφ hT ω) := by
  rw [map_eq_semilinearMap, ExteriorAlgebra.semilinearMap_ι]

end Apply

/-- The identity of `(S, N)` induces the identity. -/
@[simp]
theorem map_id : map (AlgHom.id R S) (.id N) (fun _ ↦ by rw [MonoidHom.id_apply, AlgHom.id_apply])
    T.comap_id.ge = DGAlgHom.id (isDGAlgebra R β T) :=
  dgAlgHom_ext (fun s ↦ by simp) fun n ↦ by
    rw [map_ι, LogKaehlerDifferential.mapSemilinear_id_apply, DGAlgHom.id_apply]

/-- The map induced by a composite of maps of prelog rings is the composite of the induced maps. -/
theorem map_comp (g : S' →ₐ[R] S'') (ψ : N' →* N'') (hψ : ∀ n, β'' (ψ n) = g (β' n))
    (hT' : T' ≤ T''.comap ψ) (f : S →ₐ[R] S') (φ : N →* N') (hφ : ∀ n, β' (φ n) = f (β n))
    (hT : T ≤ T'.comap φ) :
    map (β' := β'') (T' := T'') (g.comp f) (ψ.comp φ) (fun n ↦ by simp [hψ, hφ])
      (hT.trans fun _ h ↦ hT' h) = (map g ψ hψ hT').comp (map f φ hφ hT) := by
  ext <;> simp

/-- The morphism attached to the restriction of a structure along a map of prelog rings is the
composite with the induced map of logarithmic de Rham complexes. -/
@[simp]
theorem _root_.TauCeti.LogDGStructure.liftLogDeRham_compPrelog {B : Type*} [Ring B] [Algebra R B]
    {ℬ : ℤ → Submodule R B} [GradedAlgebra ℬ] {dB : B →ₗ[R] B} (hB : IsDGAlgebra ℬ dB)
    (δ : LogDGStructure β' T' ℬ dB) (f : S →ₐ[R] S') (φ : N →* N') (hφ : ∀ n, β' (φ n) = f (β n))
    (hT : T ≤ T'.comap φ) :
    (δ.compPrelog f φ hφ hT).liftLogDeRham hB =
      (δ.liftLogDeRham hB).comp (map f φ hφ hT) := by
  ext <;> simp

end Map

section Ordinary

/-! ### Comparison with the ordinary de Rham complex -/

variable {R S N : Type*} [CommRing R] [CommRing S] [Algebra R S] [CommMonoid N]
  {β : N →* S} {T : Submonoid N}

variable (R β T) in
/-- The canonical morphism from the ordinary to the logarithmic de Rham complex, `d s ↦ d s`. -/
def ofKaehlerDeRham : DGAlgHom (KaehlerDeRham.isDGAlgebra R S) (isDGAlgebra R β T) :=
  KaehlerDeRham.liftDGAlgHom _ (universal R β T).toAlgHom (universal R β T).toAlgHom_mem
    (fun s t ↦ ((universal R β T).commute_d s t).eq) (universal R β T).d_mul_self

/-- The canonical morphism is the identity on functions. -/
@[simp]
theorem ofKaehlerDeRham_algebraMap (s : S) :
    ofKaehlerDeRham R β T (algebraMap S _ s) = algebraMap S _ s :=
  (KaehlerDeRham.liftDGAlgHom_algebraMap ..).trans (universal_toAlgHom s)

/-- The canonical morphism is `S`-linear. -/
@[simp]
theorem ofKaehlerDeRham_smul (s : S) (x : ExteriorAlgebra S Ω[S⁄R]) :
    ofKaehlerDeRham R β T (s • x) = s • ofKaehlerDeRham R β T x := by
  simp [Algebra.smul_def]

/-- The morphism from the ordinary to the logarithmic de Rham complex is the map of exterior
algebras induced by `TauCeti.LogKaehlerDifferential.ofKaehlerDifferential`. -/
theorem ofKaehlerDeRham_eq_exteriorAlgebraMap (x : ExteriorAlgebra S Ω[S⁄R]) :
    ofKaehlerDeRham R β T x =
      ExteriorAlgebra.map (LogKaehlerDifferential.ofKaehlerDifferential R β T) x := by
  have h : (ofKaehlerDeRham R β T : ExteriorAlgebra S Ω[S⁄R] →+* LogDeRham R β T) =
      ExteriorAlgebra.map (LogKaehlerDifferential.ofKaehlerDifferential R β T) :=
    KaehlerDeRham.ringHom_ext (by simp) fun s ↦ by
      rw [RingHom.coe_coe, ofKaehlerDeRham, KaehlerDeRham.liftDGAlgHom_ι_D]
      simp
  exact congr($h x)

/-- On one-forms the canonical morphism is
`TauCeti.LogKaehlerDifferential.ofKaehlerDifferential`. -/
@[simp]
theorem ofKaehlerDeRham_ι (ω : Ω[S⁄R]) :
    ofKaehlerDeRham R β T (ExteriorAlgebra.ι S ω) =
      ExteriorAlgebra.ι S (LogKaehlerDifferential.ofKaehlerDifferential R β T ω) := by
  rw [ofKaehlerDeRham_eq_exteriorAlgebraMap, ExteriorAlgebra.map_apply_ι]

/-- On ordinary forms, the morphism attached to a logarithmic differential graded algebra structure
is the one attached to its homomorphism `S → B` by the universal property of the ordinary de Rham
complex. -/
@[simp]
theorem _root_.TauCeti.LogDGStructure.liftLogDeRham_comp_ofKaehlerDeRham {B : Type*} [Ring B]
    [Algebra R B] {ℬ : ℤ → Submodule R B} [GradedAlgebra ℬ] {dB : B →ₗ[R] B}
    (hB : IsDGAlgebra ℬ dB) (δ : LogDGStructure β T ℬ dB) :
    (δ.liftLogDeRham hB).comp (ofKaehlerDeRham R β T) =
      KaehlerDeRham.liftDGAlgHom hB δ.toAlgHom δ.toAlgHom_mem (fun s t ↦ (δ.commute_d s t).eq)
        δ.d_mul_self := by
  ext; simp

/-- The morphism from the ordinary to the logarithmic de Rham complex is natural in the prelog
ring. -/
theorem map_comp_ofKaehlerDeRham {S' N' : Type*} [CommRing S'] [Algebra R S'] [CommMonoid N']
    {β' : N' →* S'} {T' : Submonoid N'} (f : S →ₐ[R] S') (φ : N →* N')
    (hφ : ∀ n, β' (φ n) = f (β n)) (hT : T ≤ T'.comap φ) :
    (map f φ hφ hT).comp (ofKaehlerDeRham R β T) =
      (ofKaehlerDeRham R β' T').comp (KaehlerDeRham.map f) := by
  ext; simp

/-- The morphism from the ordinary to the logarithmic de Rham complex is bijective if and only if it
is bijective on one-forms. -/
theorem ofKaehlerDeRham_bijective_iff :
    Function.Bijective (ofKaehlerDeRham R β T) ↔
      Function.Bijective (LogKaehlerDifferential.ofKaehlerDifferential R β T) := by
  rw [funext (ofKaehlerDeRham_eq_exteriorAlgebraMap (R := R) (β := β) (T := T))]
  exact ExteriorAlgebra.map_bijective_iff

/-- **The logarithmic de Rham complex of a trivial log structure.** If the prelog structure takes
values in the units of `S` and `d` kills its values on `T`, the canonical morphism from the ordinary
to the logarithmic de Rham complex is an isomorphism. -/
theorem ofKaehlerDeRham_bijective (hβ : ∀ n, IsUnit (β n))
    (hT : ∀ t ∈ T, KaehlerDifferential.D R S (β t) = 0) :
    Function.Bijective (ofKaehlerDeRham R β T) := by
  rw [ofKaehlerDeRham_bijective_iff,
    ← funext (LogKaehlerDifferential.ofKaehlerDifferentialEquiv_apply hβ hT)]
  exact (LogKaehlerDifferential.ofKaehlerDifferentialEquiv R β T hβ hT).bijective

end Ordinary

end LogDeRham

end TauCeti
