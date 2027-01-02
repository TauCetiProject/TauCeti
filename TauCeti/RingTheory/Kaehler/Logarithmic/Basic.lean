/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.MapSemilinear
import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.RingTheory.Derivation.Basic
import TauCeti.RingTheory.Derivation.LogDeriv

/-!
# Logarithmic Kähler differentials

Let `S` be an `R`-algebra with a prelog structure `β : N →* S`, a homomorphism from a commutative
monoid `N` to the multiplicative monoid of `S`, and let `T` be a submonoid of `N`. Typically `T`
is the image of the monoid of a prelog structure on `R` under a map of prelog rings, so that
`(R, T) → (S, N)` is a map of prelog rings; the absolute case over `R` is `T = ⊥`.

A *logarithmic derivation* of `(S, N)` over `(R, T)` with values in an `S`-module `P` is a pair
`(d, dlog)` of an `R`-derivation `d : S → P` and an additive map `dlog : Additive N →+ P`, so
that `dlog (a * b) = dlog a + dlog b`, such that `d (β n) = β n • dlog n` for every `n` and
`dlog t = 0` for `t ∈ T`. The module of *logarithmic Kähler differentials*
`ω¹ = LogKaehlerDifferential R β T` carries the universal logarithmic derivation: `S`-linear maps
`ω¹ → P` correspond to logarithmic derivations with values in `P`
(`TauCeti.LogKaehlerDifferential.linearMapEquivLogDerivation`). It is constructed by generators
and relations, as the quotient of `Ω[S⁄R] × (N →₀ S)` by the relations
`dlog (a * b) = dlog a + dlog b`, `d (β n) = β n • dlog n` and `dlog t = 0` for `t ∈ T`; this
is the usual presentation `(Ω[S⁄R] ⊕ S ⊗ N^gp) / ⟨d β(n) - β(n) ⊗ n, 1 ⊗ T⟩`, written without group
completion.

Ordinary differentials map to logarithmic ones
(`TauCeti.LogKaehlerDifferential.ofKaehlerDifferential`).
If `β` takes values in the units of `S`, the relation `d (β n) = β n • dlog n` forces
`dlog n = (β n)⁻¹ • d (β n)`, the logarithmic derivative `Derivation.logDeriv` of `β n`, and
this map is an isomorphism as soon as `d` kills `β (T)`
(`TauCeti.LogKaehlerDifferential.ofKaehlerDifferentialEquiv`): a trivial log structure has the
ordinary Kähler differentials as logarithmic differentials.

## Main definitions

* `TauCeti.LogDerivation R β T P`: logarithmic derivations with values in `P`.
* `TauCeti.LogKaehlerDifferential R β T`: the module of logarithmic Kähler differentials.
* `TauCeti.LogKaehlerDifferential.D`, `TauCeti.LogKaehlerDifferential.dlog`: its universal
  derivation and logarithmic differential.
* `TauCeti.LogDerivation.liftLogKaehlerDifferential`: the linear map attached to a logarithmic
  derivation.
* `TauCeti.LogKaehlerDifferential.ofKaehlerDifferential`: the map `Ω[S⁄R] → ω¹`.
* `TauCeti.LogKaehlerDifferential.map`: the map induced by a map of prelog rings.
* `TauCeti.LogKaehlerDifferential.liftSemilinear`: the semilinear map induced by a pair `(d, dlog)`
  with values in a module over another, possibly noncommutative, semiring.
* `TauCeti.LogKaehlerDifferential.mapSemilinear`: the semilinear map induced by a map of prelog
  rings given by an algebra homomorphism `f`, which may be an endomorphism; for the structure map of
  an algebra it is `TauCeti.LogKaehlerDifferential.map`.

## Main results

* `TauCeti.LogKaehlerDifferential.D_apply_eq_smul_dlog`: `d (β n) = β n • dlog n`.
* `TauCeti.LogKaehlerDifferential.linearMap_ext`: semilinear maps out of `ω¹` agreeing on `d` and on
  `dlog` are equal.
* `TauCeti.LogKaehlerDifferential.linearMapEquivLogDerivation`: the universal property.
* `TauCeti.LogKaehlerDifferential.span_range_D_union_range_dlog`: `ω¹` is spanned by the `d s`
  and the `dlog n`; `TauCeti.LogKaehlerDifferential.inductionOn` is the induction principle.
* `TauCeti.LogDerivation.liftLogKaehlerDifferential_comp_ofKaehlerDifferential`: on ordinary
  differentials, the map attached to `(d, dlog)` is the map attached to `d`.
* `TauCeti.LogKaehlerDifferential.ofKaehlerDifferentialEquiv`: for a prelog structure with values
  in the units whose values on `T` are killed by `d`, `Ω[S⁄R] ≃ ω¹`.

## References

* K. Kato, *Logarithmic structures of Fontaine–Illusie*, in Algebraic analysis, geometry, and
  number theory, Johns Hopkins Univ. Press (1989), §1.7.
* L. Hesselholt and I. Madsen, *On the K-theory of local fields*, Ann. of Math. 158 (2003), §2.2.
-/

public section

noncomputable section

open Finsupp

namespace TauCeti

variable (R : Type*) {S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  {N : Type*} [CommMonoid N] (β : N →* S) (T : Submonoid N)

/-- A **logarithmic derivation** of the prelog ring `(S, N)`, with prelog structure `β`, over
`(R, T)`, with values in the `S`-module `P`: an `R`-derivation `d : S → P` together with an
additive map `dlog : Additive N →+ P`, turning products in `N` into sums, such that
`d (β n) = β n • dlog n` for every `n` and `dlog` vanishes on `T`. -/
@[ext]
structure LogDerivation (P : Type*) [AddCommGroup P] [Module R P] [Module S P]
    [IsScalarTower R S P] where
  /-- The underlying derivation `d : S → P`. -/
  toDerivation : Derivation R S P
  /-- The logarithmic differential `dlog : N → P`, an additive map out of `Additive N`. -/
  dlog : Additive N →+ P
  /-- The compatibility `d (β n) = β n • dlog n`. -/
  apply_eq_smul_dlog (n : N) : toDerivation (β n) = β n • dlog (.ofMul n)
  /-- `dlog` vanishes on the base monoid `T`. -/
  dlog_of_mem {t : N} (ht : t ∈ T) : dlog (.ofMul t) = 0

namespace LogDerivation

variable {R β T} {P : Type*} [AddCommGroup P] [Module R P] [Module S P] [IsScalarTower R S P]
  (δ : LogDerivation R β T P)

/-- Where the prelog structure takes an invertible value, the logarithmic differential is
determined by the derivation: if `c * β n = 1` then `dlog n = c • d (β n)`. -/
theorem dlog_eq_smul_of_mul_eq_one {n : N} {c : S} (h : c * β n = 1) :
    δ.dlog (.ofMul n) = c • δ.toDerivation (β n) := by
  rw [δ.apply_eq_smul_dlog, smul_smul, h, one_smul]

/-- The composite of a logarithmic derivation with an `S`-linear map. -/
def compLinearMap {Q : Type*} [AddCommGroup Q] [Module R Q] [Module S Q] [IsScalarTower R S Q]
    (f : P →ₗ[S] Q) : LogDerivation R β T Q where
  toDerivation := f.compDer δ.toDerivation
  dlog := f.toAddMonoidHom.comp δ.dlog
  apply_eq_smul_dlog n := by simp [apply_eq_smul_dlog]
  dlog_of_mem ht := by simp [δ.dlog_of_mem ht]

@[simp]
theorem compLinearMap_toDerivation {Q : Type*} [AddCommGroup Q] [Module R Q] [Module S Q]
    [IsScalarTower R S Q] (f : P →ₗ[S] Q) :
    (δ.compLinearMap f).toDerivation = f.compDer δ.toDerivation :=
  (rfl)

@[simp]
theorem compLinearMap_dlog {Q : Type*} [AddCommGroup Q] [Module R Q] [Module S Q]
    [IsScalarTower R S Q] (f : P →ₗ[S] Q) (n : Additive N) :
    (δ.compLinearMap f).dlog n = f (δ.dlog n) :=
  (rfl)

end LogDerivation

namespace LogKaehlerDifferential

/-- The relations presenting the logarithmic Kähler differentials as a quotient of
`Ω[S⁄R] × (N →₀ S)`, where `single n 1` stands for `dlog n`: the relations
`dlog (a * b) = dlog a + dlog b`, `d (β n) = β n • dlog n`, and `dlog t = 0` for `t ∈ T`. -/
private def relations : Submodule S (Ω[S⁄R] × (N →₀ S)) :=
  Submodule.span S
    (Set.range (fun ab : N × N ↦
        ((0 : Ω[S⁄R]), single (ab.1 * ab.2) (1 : S) - single ab.1 1 - single ab.2 1)) ∪
      Set.range (fun n : N ↦ (KaehlerDifferential.D R S (β n), -single n (β n))) ∪
      (fun t : N ↦ ((0 : Ω[S⁄R]), single t (1 : S))) '' T)

end LogKaehlerDifferential

/-- The module of **logarithmic Kähler differentials** of the prelog ring `(S, N)`, with prelog
structure `β`, over `(R, T)`. It carries the universal logarithmic derivation
(`TauCeti.LogKaehlerDifferential.linearMapEquivLogDerivation`). -/
def LogKaehlerDifferential : Type _ :=
  (Ω[S⁄R] × (N →₀ S)) ⧸ LogKaehlerDifferential.relations R β T

namespace LogKaehlerDifferential

@[no_expose]
instance : AddCommGroup (LogKaehlerDifferential R β T) :=
  inferInstanceAs (AddCommGroup (_ ⧸ relations R β T))

/-- The logarithmic differentials are a module over every ring `R₀` over which `S` is an algebra,
in particular over `S` and over `R`. -/
@[no_expose]
instance {R₀ : Type*} [CommRing R₀] [Algebra R₀ S] : Module R₀ (LogKaehlerDifferential R β T) :=
  inferInstanceAs (Module R₀ (_ ⧸ relations R β T))

instance {R₀ R₁ : Type*} [CommRing R₀] [CommRing R₁] [Algebra R₀ S] [Algebra R₁ S] [Algebra R₀ R₁]
    [IsScalarTower R₀ R₁ S] : IsScalarTower R₀ R₁ (LogKaehlerDifferential R β T) :=
  inferInstanceAs (IsScalarTower R₀ R₁ (_ ⧸ relations R β T))

/-- The quotient map onto the logarithmic Kähler differentials. -/
private def mk : Ω[S⁄R] × (N →₀ S) →ₗ[S] LogKaehlerDifferential R β T :=
  (relations R β T).mkQ

private theorem mk_eq_zero_of_mem {x : Ω[S⁄R] × (N →₀ S)} (hx : x ∈ relations R β T) :
    mk R β T x = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr hx

/-- The universal derivation `d : S → ω¹`. -/
def D : Derivation R S (LogKaehlerDifferential R β T) :=
  (mk R β T ∘ₗ LinearMap.inl S _ _).compDer (KaehlerDifferential.D R S)

private theorem D_apply_eq_mk (s : S) :
    D R β T s = mk R β T (KaehlerDifferential.D R S s, 0) :=
  (rfl)

/-- The universal logarithmic differential `dlog : N → ω¹`, an additive map out of `Additive N`:
the class of `single n 1`. It is additive by the relation `dlog (a * b) = dlog a + dlog b`. -/
def dlog : Additive N →+ LogKaehlerDifferential R β T :=
  AddMonoidHom.mk' (fun n ↦ mk R β T (0, single n.toMul 1)) fun a b ↦ by
    have h := mk_eq_zero_of_mem R β T
      (Submodule.subset_span (Or.inl (Or.inl ⟨(a.toMul, b.toMul), rfl⟩)))
    rw [← sub_eq_zero, sub_add_eq_sub_sub, ← map_sub, ← map_sub]
    simpa using h

private theorem dlog_ofMul_eq_mk (n : N) :
    dlog R β T (.ofMul n) = mk R β T (0, single n 1) :=
  (rfl)

/-- The defining relation `d (β n) = β n • dlog n`. -/
theorem D_apply_eq_smul_dlog (n : N) : D R β T (β n) = β n • dlog R β T (.ofMul n) := by
  have h := mk_eq_zero_of_mem R β T (Submodule.subset_span (Or.inl (Or.inr ⟨n, rfl⟩)))
  have hs : β n • ((0 : Ω[S⁄R]), single n (1 : S)) = (0, single n (β n)) := by
    simp [Prod.smul_mk]
  rw [← sub_eq_zero, dlog_ofMul_eq_mk, ← map_smul, hs, D_apply_eq_mk, ← map_sub]
  simpa [sub_eq_add_neg] using h

theorem dlog_of_mem {t : N} (ht : t ∈ T) : dlog R β T (.ofMul t) = 0 :=
  mk_eq_zero_of_mem R β T (Submodule.subset_span (Or.inr ⟨t, ht, rfl⟩))

/-- The universal logarithmic derivation `(d, dlog)` with values in `ω¹`. -/
def logD : LogDerivation R β T (LogKaehlerDifferential R β T) where
  toDerivation := D R β T
  dlog := dlog R β T
  apply_eq_smul_dlog := D_apply_eq_smul_dlog R β T
  dlog_of_mem := dlog_of_mem R β T

@[simp]
theorem logD_toDerivation : (logD R β T).toDerivation = D R β T :=
  (rfl)

@[simp]
theorem logD_dlog : (logD R β T).dlog = dlog R β T :=
  (rfl)

/-- Where the prelog structure takes an invertible value, `dlog n = (β n)⁻¹ • d (β n)`. -/
theorem dlog_eq_smul_of_mul_eq_one {n : N} {c : S} (h : c * β n = 1) :
    dlog R β T (.ofMul n) = c • D R β T (β n) :=
  (logD R β T).dlog_eq_smul_of_mul_eq_one h

variable {R β T}

/-- The logarithmic Kähler differentials are spanned by the `d s` and the `dlog n`. -/
theorem span_range_D_union_range_dlog :
    Submodule.span S (Set.range (D R β T) ∪ Set.range (dlog R β T)) = ⊤ := by
  set W := Submodule.span S (Set.range (D R β T) ∪ Set.range (dlog R β T))
  have h : W.mkQ ∘ₗ mk R β T = 0 :=
    LinearMap.prod_ext
      (LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation R S) fun s ↦ by
        simpa [← D_apply_eq_mk] using Submodule.subset_span (Or.inl ⟨s, rfl⟩))
      (Finsupp.lhom_ext' fun n ↦ LinearMap.ext_ring <| by
        simpa [← dlog_ofMul_eq_mk] using Submodule.subset_span (Or.inr ⟨.ofMul n, rfl⟩))
  have h' : W.mkQ = 0 := Submodule.linearMap_qext _ h
  rw [← Submodule.ker_mkQ W, h', LinearMap.ker_zero]

/-- **Extensionality.** Two semilinear maps out of the logarithmic Kähler differentials, along the
same ring homomorphism, are equal if they agree on every `d s` and every `dlog n`. -/
@[ext]
theorem linearMap_ext {E P : Type*} [Semiring E] [AddCommMonoid P] [Module E P] {σ : S →+* E}
    {f g : LogKaehlerDifferential R β T →ₛₗ[σ] P} (hD : ∀ s, f (D R β T s) = g (D R β T s))
    (hdlog : ∀ n, f (dlog R β T (.ofMul n)) = g (dlog R β T (.ofMul n))) : f = g :=
  LinearMap.ext_on span_range_D_union_range_dlog <| by
    rintro _ (⟨s, rfl⟩ | ⟨n, rfl⟩)
    exacts [hD s, hdlog n.toMul]

/-- **Induction on logarithmic differentials**: a property of elements of `ω¹` closed under sums and
multiples holds for all of them if it holds for the `d s` and the `dlog n`. -/
@[elab_as_elim]
theorem inductionOn {motive : LogKaehlerDifferential R β T → Prop}
    (ω : LogKaehlerDifferential R β T) (D : ∀ s : S, motive (D R β T s))
    (dlog : ∀ n : N, motive (dlog R β T (.ofMul n)))
    (smul : ∀ (s : S) (ω : LogKaehlerDifferential R β T), motive ω → motive (s • ω))
    (add : ∀ ω₁ ω₂ : LogKaehlerDifferential R β T, motive ω₁ → motive ω₂ → motive (ω₁ + ω₂)) :
    motive ω := by
  refine Submodule.span_induction ?_ (by simpa using D 0) (fun _ _ _ _ ↦ add _ _)
    (fun s _ _ ↦ smul s _) (span_range_D_union_range_dlog (R := R) (β := β) (T := T) ▸
      Submodule.mem_top : ω ∈ Submodule.span S _)
  rintro _ (⟨s, rfl⟩ | ⟨n, rfl⟩)
  · exact D s
  · simpa only [ofMul_toMul] using dlog n.toMul

end LogKaehlerDifferential

namespace LogDerivation

open LogKaehlerDifferential

variable {R β T} {P : Type*} [AddCommGroup P] [Module R P] [Module S P] [IsScalarTower R S P]
  (δ : LogDerivation R β T P)

private theorem relations_le_ker :
    relations R β T ≤ LinearMap.ker (δ.toDerivation.liftKaehlerDifferential.coprod
      (Finsupp.linearCombination S fun n ↦ δ.dlog (.ofMul n))) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ((⟨⟨a, b⟩, rfl⟩ | ⟨n, rfl⟩) | ⟨t, ht, rfl⟩)
  · simp
  · simp [δ.apply_eq_smul_dlog]
  · simp [δ.dlog_of_mem ht]

/-- The `S`-linear map out of the logarithmic Kähler differentials attached to a logarithmic
derivation `(d, dlog)`; it sends the universal `d` and `dlog` to `d` and `dlog`. -/
def liftLogKaehlerDifferential : LogKaehlerDifferential R β T →ₗ[S] P :=
  (relations R β T).liftQ _ δ.relations_le_ker

private theorem liftLogKaehlerDifferential_mk (x : Ω[S⁄R] × (N →₀ S)) :
    δ.liftLogKaehlerDifferential (LogKaehlerDifferential.mk R β T x) =
      δ.toDerivation.liftKaehlerDifferential x.1 +
        Finsupp.linearCombination S (fun n ↦ δ.dlog (.ofMul n)) x.2 :=
  (rfl)

@[simp]
theorem liftLogKaehlerDifferential_D (s : S) :
    δ.liftLogKaehlerDifferential (LogKaehlerDifferential.D R β T s) = δ.toDerivation s := by
  simp [LogKaehlerDifferential.D_apply_eq_mk, liftLogKaehlerDifferential_mk]

@[simp]
theorem liftLogKaehlerDifferential_dlog (n : Additive N) :
    δ.liftLogKaehlerDifferential (LogKaehlerDifferential.dlog R β T n) = δ.dlog n := by
  rw [← ofMul_toMul n, LogKaehlerDifferential.dlog_ofMul_eq_mk, liftLogKaehlerDifferential_mk]
  simp

@[simp]
theorem compLinearMap_liftLogKaehlerDifferential :
    (logD R β T).compLinearMap δ.liftLogKaehlerDifferential = δ := by
  ext <;> simp

end LogDerivation

namespace LogKaehlerDifferential

variable {R β T} {P : Type*} [AddCommGroup P] [Module R P] [Module S P] [IsScalarTower R S P]

@[simp]
theorem liftLogKaehlerDifferential_compLinearMap
    (f : LogKaehlerDifferential R β T →ₗ[S] P) :
    ((logD R β T).compLinearMap f).liftLogKaehlerDifferential = f := by
  ext <;> simp

variable (R β T P) in
/-- **The universal property of logarithmic Kähler differentials.** `S`-linear maps
`ω¹ → P` correspond to logarithmic derivations with values in `P`, by composition with the
universal logarithmic derivation `(d, dlog)`. -/
def linearMapEquivLogDerivation :
    (LogKaehlerDifferential R β T →ₗ[S] P) ≃ LogDerivation R β T P where
  toFun f := (logD R β T).compLinearMap f
  invFun δ := δ.liftLogKaehlerDifferential
  left_inv := liftLogKaehlerDifferential_compLinearMap
  right_inv := LogDerivation.compLinearMap_liftLogKaehlerDifferential

@[simp]
theorem linearMapEquivLogDerivation_apply (f : LogKaehlerDifferential R β T →ₗ[S] P) :
    linearMapEquivLogDerivation R β T P f = (logD R β T).compLinearMap f :=
  (rfl)

@[simp]
theorem linearMapEquivLogDerivation_symm_apply (δ : LogDerivation R β T P) :
    (linearMapEquivLogDerivation R β T P).symm δ = δ.liftLogKaehlerDifferential :=
  (rfl)

variable (R β T) in
/-- The map from ordinary to logarithmic Kähler differentials, `d s ↦ d s`. -/
def ofKaehlerDifferential : Ω[S⁄R] →ₗ[S] LogKaehlerDifferential R β T :=
  (D R β T).liftKaehlerDifferential

@[simp]
theorem ofKaehlerDifferential_D (s : S) :
    ofKaehlerDifferential R β T (KaehlerDifferential.D R S s) = D R β T s :=
  (D R β T).liftKaehlerDifferential_comp_D s

end LogKaehlerDifferential

namespace LogDerivation

open LogKaehlerDifferential

variable {R β T} {P : Type*} [AddCommGroup P] [Module R P] [Module S P] [IsScalarTower R S P]
  (δ : LogDerivation R β T P)

/-- On ordinary differentials, the linear map attached to a logarithmic derivation is the linear
map attached to its underlying derivation. -/
@[simp]
theorem liftLogKaehlerDifferential_comp_ofKaehlerDifferential :
    δ.liftLogKaehlerDifferential ∘ₗ ofKaehlerDifferential R β T =
      δ.toDerivation.liftKaehlerDifferential := by
  ext s
  simp

@[simp]
theorem liftLogKaehlerDifferential_ofKaehlerDifferential (ω : Ω[S⁄R]) :
    δ.liftLogKaehlerDifferential (ofKaehlerDifferential R β T ω) =
      δ.toDerivation.liftKaehlerDifferential ω :=
  congr($δ.liftLogKaehlerDifferential_comp_ofKaehlerDifferential ω)

end LogDerivation

namespace LogKaehlerDifferential

variable {R β T}

/-- The logarithmic derivation of a prelog structure with values in the units, with values in the
ordinary Kähler differentials: `dlog n` is the logarithmic derivative `(β n)⁻¹ • d (β n)` of the
unit `β n`. It is a logarithmic derivation over `(R, T)` when `d` kills `β (T)`. -/
private def unitLogDerivation (hβ : ∀ n, IsUnit (β n))
    (hT : ∀ t ∈ T, KaehlerDifferential.D R S (β t) = 0) : LogDerivation R β T Ω[S⁄R] where
  toDerivation := KaehlerDifferential.D R S
  dlog := (KaehlerDifferential.D R S).logDeriv.comp (IsUnit.liftRight β hβ).toAdditive
  apply_eq_smul_dlog n := by
    rw [AddMonoidHom.comp_apply, MonoidHom.toAdditive_apply_apply, toMul_ofMul,
      ← IsUnit.coe_liftRight β hβ n, Derivation.val_smul_logDeriv]
  dlog_of_mem {t} ht := by
    rw [AddMonoidHom.comp_apply, MonoidHom.toAdditive_apply_apply, toMul_ofMul,
      Derivation.logDeriv_eq_zero_iff, IsUnit.coe_liftRight]
    exact hT t ht

variable (R β T) in
/-- **Logarithmic differentials of a trivial log structure.** If the prelog structure takes
values in the units of `S` and `d` kills its values on `T`, the map from ordinary to logarithmic
Kähler differentials is an isomorphism. -/
def ofKaehlerDifferentialEquiv (hβ : ∀ n, IsUnit (β n))
    (hT : ∀ t ∈ T, KaehlerDifferential.D R S (β t) = 0) :
    Ω[S⁄R] ≃ₗ[S] LogKaehlerDifferential R β T :=
  LinearEquiv.ofLinearMap (ofKaehlerDifferential R β T)
    (unitLogDerivation hβ hT).liftLogKaehlerDifferential
    (linearMap_ext (fun s ↦ by simp [unitLogDerivation]) fun n ↦ by
      have hc := Ring.inverse_mul_cancel _ (hβ n)
      rw [LinearMap.comp_apply, LogDerivation.liftLogKaehlerDifferential_dlog,
        (unitLogDerivation hβ hT).dlog_eq_smul_of_mul_eq_one hc, map_smul]
      simp [unitLogDerivation, dlog_eq_smul_of_mul_eq_one R β T hc])
    (Derivation.liftKaehlerDifferential_unique _ _ (by ext; simp [unitLogDerivation]))

@[simp]
theorem ofKaehlerDifferentialEquiv_apply (hβ : ∀ n, IsUnit (β n))
    (hT : ∀ t ∈ T, KaehlerDifferential.D R S (β t) = 0) (ω : Ω[S⁄R]) :
    ofKaehlerDifferentialEquiv R β T hβ hT ω = ofKaehlerDifferential R β T ω :=
  (rfl)

@[simp]
theorem ofKaehlerDifferentialEquiv_symm_D (hβ : ∀ n, IsUnit (β n))
    (hT : ∀ t ∈ T, KaehlerDifferential.D R S (β t) = 0) (s : S) :
    (ofKaehlerDifferentialEquiv R β T hβ hT).symm (D R β T s) = KaehlerDifferential.D R S s :=
  (LinearEquiv.symm_apply_eq _).mpr (ofKaehlerDifferential_D s).symm

@[simp]
theorem ofKaehlerDifferentialEquiv_symm_dlog (hβ : ∀ n, IsUnit (β n))
    (hT : ∀ t ∈ T, KaehlerDifferential.D R S (β t) = 0) (n : N) :
    (ofKaehlerDifferentialEquiv R β T hβ hT).symm (dlog R β T (.ofMul n)) =
      Ring.inverse (β n) • KaehlerDifferential.D R S (β n) := by
  rw [LinearEquiv.symm_apply_eq, ofKaehlerDifferentialEquiv_apply, map_smul,
    ofKaehlerDifferential_D]
  exact dlog_eq_smul_of_mul_eq_one R β T (Ring.inverse_mul_cancel _ (hβ n))

section LiftSemilinear

/-! ### Semilinear maps out of the logarithmic differentials -/

variable (R β T) in
/-- The logarithmic Kähler differentials are spanned by the family consisting of the `d s` and the
`dlog n`. -/
theorem span_range_sumElim_D_dlog :
    Submodule.span S (Set.range (Sum.elim (D R β T) fun n ↦ dlog R β T (.ofMul n))) = ⊤ := by
  have h : Set.range (fun n ↦ dlog R β T (.ofMul n)) = Set.range (dlog R β T) :=
    Additive.ofMul.surjective.range_comp _
  rw [Set.Sum.elim_range, h, span_range_D_union_range_dlog]

variable {E Q : Type*} [Semiring E] [AddCommGroup Q] [Module E Q] {g : S →+* E}

private theorem exists_liftSemilinear (d : S →+ Q) (δ : Additive N →+ Q)
    (d_mul : ∀ s t, d (s * t) = g s • d t + g t • d s)
    (d_algebraMap : ∀ r, d (algebraMap R S r) = 0)
    (d_apply : ∀ n, d (β n) = g (β n) • δ (.ofMul n)) (δ_of_mem : ∀ t ∈ T, δ (.ofMul t) = 0) :
    ∃ f : LogKaehlerDifferential R β T →ₛₗ[g] Q,
      (∀ s, f (D R β T s) = d s) ∧ ∀ n, f (dlog R β T n) = δ n := by
  -- Under `Module.compHom Q g`, `s • y = g s • y` definitionally, so `S`-linear is `g`-semilinear.
  let : Module S Q := Module.compHom Q g
  let : Module R Q := Module.compHom Q (algebraMap R S)
  have : IsScalarTower R S Q := .of_compHom R S Q
  let D₀ : Derivation R S Q := (Derivation.mk' d.toIntLinearMap d_mul).ofMapAlgebraMap d_algebraMap
  have hD₀ (s : S) : D₀ s = d s := congrFun (Derivation.coe_ofMapAlgebraMap _ d_algebraMap) s
  let L : LogDerivation R β T Q :=
    { toDerivation := D₀
      dlog := δ
      apply_eq_smul_dlog := fun n ↦ (hD₀ _).trans (d_apply n)
      dlog_of_mem := δ_of_mem _ }
  exact ⟨L.liftLogKaehlerDifferential.toSemilinearMapOfCompHom (σ := g) fun _ _ ↦ rfl,
    fun s ↦ by
      rw [LinearMap.coe_toSemilinearMapOfCompHom, L.liftLogKaehlerDifferential_D]
      exact hD₀ s,
    fun n ↦ by rw [LinearMap.coe_toSemilinearMapOfCompHom, L.liftLogKaehlerDifferential_dlog]⟩

/-- **The universal property for semilinear maps.** Let `Q` be a module over a semiring `E`,
not necessarily commutative, and `g : S →+* E` a ring homomorphism. A pair `(d, δ)` of additive maps
`S → Q` and `Additive N → Q` which is a logarithmic derivation for the action of `S` on `Q` through
`g` induces a `g`-semilinear map `ω¹ → Q` with `d s ↦ d s` and `dlog n ↦ δ n`. For `E = S` and the
identity this is `TauCeti.LogDerivation.liftLogKaehlerDifferential`. -/
def liftSemilinear (d : S →+ Q) (δ : Additive N →+ Q)
    (d_mul : ∀ s t, d (s * t) = g s • d t + g t • d s)
    (d_algebraMap : ∀ r, d (algebraMap R S r) = 0)
    (d_apply : ∀ n, d (β n) = g (β n) • δ (.ofMul n)) (δ_of_mem : ∀ t ∈ T, δ (.ofMul t) = 0) :
    LogKaehlerDifferential R β T →ₛₗ[g] Q :=
  (exists_liftSemilinear d δ d_mul d_algebraMap d_apply δ_of_mem).choose

@[simp]
theorem liftSemilinear_D (d : S →+ Q) (δ : Additive N →+ Q)
    (d_mul : ∀ s t, d (s * t) = g s • d t + g t • d s)
    (d_algebraMap : ∀ r, d (algebraMap R S r) = 0)
    (d_apply : ∀ n, d (β n) = g (β n) • δ (.ofMul n)) (δ_of_mem : ∀ t ∈ T, δ (.ofMul t) = 0)
    (s : S) : liftSemilinear d δ d_mul d_algebraMap d_apply δ_of_mem (D R β T s) = d s :=
  (exists_liftSemilinear d δ d_mul d_algebraMap d_apply δ_of_mem).choose_spec.1 s

@[simp]
theorem liftSemilinear_dlog (d : S →+ Q) (δ : Additive N →+ Q)
    (d_mul : ∀ s t, d (s * t) = g s • d t + g t • d s)
    (d_algebraMap : ∀ r, d (algebraMap R S r) = 0)
    (d_apply : ∀ n, d (β n) = g (β n) • δ (.ofMul n)) (δ_of_mem : ∀ t ∈ T, δ (.ofMul t) = 0)
    (n : Additive N) :
    liftSemilinear d δ d_mul d_algebraMap d_apply δ_of_mem (dlog R β T n) = δ n :=
  (exists_liftSemilinear d δ d_mul d_algebraMap d_apply δ_of_mem).choose_spec.2 n

/-- `liftSemilinear d δ` is the only semilinear map along `g` with `D s ↦ d s` and
`dlog n ↦ δ n`. -/
theorem liftSemilinear_unique (d : S →+ Q) (δ : Additive N →+ Q)
    (d_mul : ∀ s t, d (s * t) = g s • d t + g t • d s)
    (d_algebraMap : ∀ r, d (algebraMap R S r) = 0)
    (d_apply : ∀ n, d (β n) = g (β n) • δ (.ofMul n)) (δ_of_mem : ∀ t ∈ T, δ (.ofMul t) = 0)
    {f : LogKaehlerDifferential R β T →ₛₗ[g] Q} (hD : ∀ s, f (D R β T s) = d s)
    (hdlog : ∀ n, f (dlog R β T (.ofMul n)) = δ (.ofMul n)) :
    f = liftSemilinear d δ d_mul d_algebraMap d_apply δ_of_mem :=
  linearMap_ext (by simp [hD]) (by simp [hdlog])

end LiftSemilinear

section Map

/-! ### Functoriality -/

variable {R' S' N' : Type*} [CommRing R'] [CommRing S'] [CommMonoid N'] [Algebra R' S']
  [Algebra R R'] [Algebra R S'] [IsScalarTower R R' S'] [Algebra S S'] [IsScalarTower R S S']
  {β' : N' →* S'} {T' : Submonoid N'} (φ : N →* N')
  (hφ : ∀ n, β' (φ n) = algebraMap S S' (β n)) (hT : T ≤ T'.comap φ)

/-- The logarithmic derivation `(s ↦ d s, n ↦ dlog (φ n))` of `(S, N)` attached to a map of prelog
rings `(S, N) → (S', N')`. -/
private def mapLogDerivation : LogDerivation R β T (LogKaehlerDifferential R' β' T') where
  toDerivation := ((D R' β' T').restrictScalars R).compAlgebraMap S
  dlog := (dlog R' β' T').comp φ.toAdditive
  apply_eq_smul_dlog n := by
    simp [← hφ, D_apply_eq_smul_dlog, ← algebraMap_smul S' (β n)]
  dlog_of_mem ht := by simp [dlog_of_mem R' β' T' (hT ht)]

variable (R R') in
/-- **Functoriality of logarithmic Kähler differentials.** A map of prelog rings
`(S, N) → (S', N')`, given by `S → S'` and `φ : N → N'`, over a map `(R, T) → (R', T')` of the
base, induces the map `d s ↦ d s`, `dlog n ↦ dlog (φ n)` of logarithmic differentials. -/
def map : LogKaehlerDifferential R β T →ₗ[S] LogKaehlerDifferential R' β' T' :=
  (mapLogDerivation φ hφ hT).liftLogKaehlerDifferential

@[simp]
theorem map_D (s : S) : map R R' φ hφ hT (D R β T s) = D R' β' T' (algebraMap S S' s) := by
  simp [map, mapLogDerivation]

@[simp]
theorem map_dlog (n : N) :
    map R R' φ hφ hT (dlog R β T (.ofMul n)) = dlog R' β' T' (.ofMul (φ n)) := by
  simp [map, mapLogDerivation]

/-- The maps induced on ordinary and on logarithmic differentials are compatible. -/
@[simp]
theorem map_ofKaehlerDifferential (ω : Ω[S⁄R]) :
    map R R' φ hφ hT (ofKaehlerDifferential R β T ω) =
      ofKaehlerDifferential R' β' T' (KaehlerDifferential.map R R' S S' ω) := by
  have h : map R R' φ hφ hT ∘ₗ ofKaehlerDifferential R β T =
      (ofKaehlerDifferential R' β' T').restrictScalars S ∘ₗ KaehlerDifferential.map R R' S S' := by
    ext s
    simp
  exact congr($h ω)

@[simp]
theorem map_id : map R R (.id N) (fun _ ↦ by simp) T.comap_id.ge =
    (.id : LogKaehlerDifferential R β T →ₗ[S] LogKaehlerDifferential R β T) :=
  linearMap_ext (fun s ↦ by simp) fun n ↦ by simp

/-- The map induced by a composite of maps of prelog rings is the composite of the induced maps. -/
theorem map_map {R'' S'' N'' : Type*} [CommRing R''] [CommRing S''] [CommMonoid N'']
    [Algebra R'' S''] [Algebra R R''] [Algebra R S''] [IsScalarTower R R'' S''] [Algebra S S'']
    [IsScalarTower R S S''] [Algebra R' R''] [Algebra R' S''] [IsScalarTower R' R'' S'']
    [Algebra S' S''] [IsScalarTower R' S' S''] [IsScalarTower S S' S'']
    {β'' : N'' →* S''} {T'' : Submonoid N''} (ψ : N' →* N'')
    (hψ : ∀ n, β'' (ψ n) = algebraMap S' S'' (β' n)) (hT' : T' ≤ T''.comap ψ)
    (ω : LogKaehlerDifferential R β T) :
    map R' R'' ψ hψ hT' (map R R' φ hφ hT ω) =
      map R R'' (β' := β'') (T' := T'') (ψ.comp φ)
        (fun n ↦ by simp [hψ, hφ, ← IsScalarTower.algebraMap_apply])
        (hT.trans fun _ h ↦ hT' h) ω := by
  have h : (map R' R'' ψ hψ hT').restrictScalars S ∘ₗ map R R' φ hφ hT =
      map R R'' (β' := β'') (T' := T'') (ψ.comp φ)
        (fun n ↦ by simp [hψ, hφ, ← IsScalarTower.algebraMap_apply])
        (hT.trans fun _ h ↦ hT' h) :=
    linearMap_ext (fun s ↦ by simp [← IsScalarTower.algebraMap_apply]) fun n ↦ by simp
  exact congr($h ω)

end Map

section MapSemilinear

/-! ### Semilinear functoriality along algebra homomorphisms -/

variable {S' N' S'' N'' : Type*} [CommRing S'] [Algebra R S'] [CommMonoid N'] [CommRing S'']
  [Algebra R S''] [CommMonoid N''] {β' : N' →* S'} {T' : Submonoid N'} {β'' : N'' →* S''}
  {T'' : Submonoid N''}

/-- **Functoriality of logarithmic Kähler differentials along an algebra homomorphism.** A map
`(S, N) → (S', N')` of prelog rings over `R`, given by `f : S → S'` and `φ : N → N'`, which maps `T`
into `T'`, induces the `f`-semilinear map `d s ↦ d (f s)`, `dlog n ↦ dlog (φ n)`. Unlike
`TauCeti.LogKaehlerDifferential.map` it needs no `S`-algebra structure on `S'`, so it applies to
endomorphisms of `S`. -/
def mapSemilinear (f : S →ₐ[R] S') (φ : N →* N') (hφ : ∀ n, β' (φ n) = f (β n))
    (hT : T ≤ T'.comap φ) :
    LogKaehlerDifferential R β T →ₛₗ[(f : S →+* S')] LogKaehlerDifferential R β' T' :=
  liftSemilinear ((D R β' T' : S' →+ _).comp (f : S →+ S')) ((dlog R β' T').comp φ.toAdditive)
    (fun s t ↦ by simp) (fun r ↦ by simp)
    (fun n ↦ by simp [← hφ, D_apply_eq_smul_dlog]) fun t ht ↦ by simp [dlog_of_mem R β' T' (hT ht)]

section Apply

variable (f : S →ₐ[R] S') (φ : N →* N') (hφ : ∀ n, β' (φ n) = f (β n)) (hT : T ≤ T'.comap φ)

@[simp]
theorem mapSemilinear_D (s : S) :
    mapSemilinear f φ hφ hT (D R β T s) = D R β' T' (f s) :=
  liftSemilinear_D ..

@[simp]
theorem mapSemilinear_dlog (n : N) :
    mapSemilinear f φ hφ hT (dlog R β T (.ofMul n)) = dlog R β' T' (.ofMul (φ n)) :=
  liftSemilinear_dlog ..

/-- The semilinear maps induced on ordinary and on logarithmic differentials are compatible. -/
@[simp]
theorem mapSemilinear_ofKaehlerDifferential (ω : Ω[S⁄R]) :
    mapSemilinear f φ hφ hT (ofKaehlerDifferential R β T ω) =
      ofKaehlerDifferential R β' T' (KaehlerDifferential.mapSemilinear f ω) := by
  have h : mapSemilinear f φ hφ hT ∘ₛₗ ofKaehlerDifferential R β T =
      ofKaehlerDifferential R β' T' ∘ₛₗ
        (KaehlerDifferential.mapSemilinear f).changeRingHom (f : S →+* S')
          fun _ _ ↦ by rw [AlgHom.toRingHom_eq_coe] :=
    LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation R S) fun s ↦ by
      simp only [LinearMap.comp_apply, LinearMap.changeRingHom_apply, ofKaehlerDifferential_D,
        mapSemilinear_D, KaehlerDifferential.mapSemilinear_D]
  simpa only [LinearMap.comp_apply, LinearMap.changeRingHom_apply] using congr($h ω)

end Apply

/-- For the structure map of an `S`-algebra `S'`, `mapSemilinear` is
`TauCeti.LogKaehlerDifferential.map`. -/
@[simp]
theorem mapSemilinear_toAlgHom_apply [Algebra S S'] [IsScalarTower R S S'] (φ : N →* N')
    (hφ : ∀ n, β' (φ n) = IsScalarTower.toAlgHom R S S' (β n)) (hT : T ≤ T'.comap φ)
    (ω : LogKaehlerDifferential R β T) :
    mapSemilinear (IsScalarTower.toAlgHom R S S') φ hφ hT ω =
      map R R φ (fun n ↦ (hφ n).trans (IsScalarTower.toAlgHom_apply R S S' (β n))) hT ω := by
  have h : mapSemilinear (IsScalarTower.toAlgHom R S S') φ hφ hT =
      (map R R φ (fun n ↦ (hφ n).trans (IsScalarTower.toAlgHom_apply R S S' (β n)))
        hT).toSemilinearMapOfCompHom (by simp) :=
    linearMap_ext (fun s ↦ by simp) fun n ↦ by simp
  simpa using congr($h ω)

/-- The identity of `(S, N)` induces the identity. -/
@[simp]
theorem mapSemilinear_id_apply (ω : LogKaehlerDifferential R β T) :
    mapSemilinear (AlgHom.id R S) (.id N) (fun _ ↦ by rw [MonoidHom.id_apply, AlgHom.id_apply])
      T.comap_id.ge ω = ω := by
  have h : mapSemilinear (AlgHom.id R S) (.id N)
      (fun _ ↦ by rw [MonoidHom.id_apply, AlgHom.id_apply]) T.comap_id.ge =
      (.id : LogKaehlerDifferential R β T →ₗ[S] LogKaehlerDifferential R β T).changeRingHom
        (AlgHom.id R S : S →+* S) fun _ _ ↦ by rw [AlgHom.id_toRingHom] :=
    linearMap_ext
      (fun s ↦ by
        rw [LinearMap.changeRingHom_apply, LinearMap.id_apply, mapSemilinear_D, AlgHom.id_apply])
      fun n ↦ by
        rw [LinearMap.changeRingHom_apply, LinearMap.id_apply, mapSemilinear_dlog,
          MonoidHom.id_apply]
  rw [h, LinearMap.changeRingHom_apply, LinearMap.id_apply]

/-- The semilinear map induced by a composite of maps of prelog rings is the composite of the
induced maps. -/
theorem mapSemilinear_mapSemilinear (g : S' →ₐ[R] S'') (ψ : N' →* N'')
    (hψ : ∀ n, β'' (ψ n) = g (β' n)) (hT' : T' ≤ T''.comap ψ) (f : S →ₐ[R] S') (φ : N →* N')
    (hφ : ∀ n, β' (φ n) = f (β n)) (hT : T ≤ T'.comap φ) (ω : LogKaehlerDifferential R β T) :
    mapSemilinear g ψ hψ hT' (mapSemilinear f φ hφ hT ω) =
      mapSemilinear (β' := β'') (T' := T'') (g.comp f) (ψ.comp φ)
        (fun n ↦ (hψ (φ n)).trans (congrArg g (hφ n))) (hT.trans fun _ h ↦ hT' h) ω := by
  have : RingHomCompTriple (f : S →+* S') (g : S' →+* S'') (g.comp f : S →+* S'') :=
    ⟨(AlgHom.comp_toRingHom g f).symm⟩
  have h : mapSemilinear g ψ hψ hT' ∘ₛₗ mapSemilinear f φ hφ hT =
      mapSemilinear (β' := β'') (T' := T'') (g.comp f) (ψ.comp φ)
        (fun n ↦ (hψ (φ n)).trans (congrArg g (hφ n))) (hT.trans fun _ h ↦ hT' h) :=
    linearMap_ext (fun s ↦ by simp) fun n ↦ by simp
  exact congr($h ω)

end MapSemilinear

end LogKaehlerDifferential

end TauCeti
