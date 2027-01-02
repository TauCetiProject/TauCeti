/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.Algebra.Module.Submodule.Saturation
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
* `TauCeti.LogKaehlerDifferential.mapBaseChange`, `TauCeti.LogKaehlerDifferential.changeBase`: the
  maps `S ⊗[R] Ω[R⁄k] → ω¹_{(S, N)/k}` and `ω¹_{(S, N)/k} → ω¹_{(S, N)/R}` for a base change
  `k → R`.

## Main results

* `TauCeti.LogKaehlerDifferential.D_apply_eq_smul_dlog`: `d (β n) = β n • dlog n`.
* `TauCeti.LogKaehlerDifferential.algebraMap_smul_dlog_eq_zero`: if `β n` comes from an element `r`
  of `R`, then `r` kills `dlog n`.
* `TauCeti.LogKaehlerDifferential.linearMap_ext`: linear maps out of `ω¹` agreeing on `d` and on
  `dlog` are equal.
* `TauCeti.LogKaehlerDifferential.linearMapEquivLogDerivation`: the universal property.
* `TauCeti.LogKaehlerDifferential.span_range_D_union_range_dlog`: `ω¹` is spanned by the `d s`
  and the `dlog n`.
* `TauCeti.LogDerivation.liftLogKaehlerDifferential_comp_ofKaehlerDifferential`: on ordinary
  differentials, the map attached to `(d, dlog)` is the map attached to `d`.
* `TauCeti.LogKaehlerDifferential.ofKaehlerDifferentialEquiv`: for a prelog structure with values
  in the units whose values on `T` are killed by `d`, `Ω[S⁄R] ≃ ω¹`.
* `TauCeti.LogKaehlerDifferential.saturation_range_ofKaehlerDifferential`: if a submonoid `M` of `S`
  contains the values of `β`, every element of `ω¹` has a multiple by an element of `M` which is an
  ordinary differential.
* `TauCeti.LogKaehlerDifferential.exact_mapBaseChange_changeBase` and
  `TauCeti.LogKaehlerDifferential.changeBase_surjective`: the first fundamental exact
  sequence `S ⊗[R] Ω[R⁄k] → ω¹_{(S, N)/k} → ω¹_{(S, N)/R} → 0`.

## References

* K. Kato, *Logarithmic structures of Fontaine–Illusie*, in Algebraic analysis, geometry, and
  number theory, Johns Hopkins Univ. Press (1989), §1.7.
* L. Hesselholt and I. Madsen, *On the K-theory of local fields*, Ann. of Math. 158 (2003), §2.2.
-/

public section

noncomputable section

open Finsupp TensorProduct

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

variable {R β} in
/-- If the prelog structure takes the value of a constant `r : R` at `n`, then `r` kills `dlog n`,
since `r • dlog n = d r = 0`. -/
theorem algebraMap_smul_dlog_eq_zero {n : N} {r : R} (h : β n = algebraMap R S r) :
    algebraMap R S r • dlog R β T (.ofMul n) = 0 := by
  rw [← h, ← D_apply_eq_smul_dlog, h, Derivation.map_algebraMap]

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

/-- For the canonical prelog structure `S⁰ → S`, the logarithmic differential does not see signs:
`dlog (-b) = dlog b`. -/
theorem dlog_eq_dlog_of_eq_neg (T : Submonoid (nonZeroDivisors S)) {b c : nonZeroDivisors S}
    (h : (c : S) = -b) :
    dlog R (nonZeroDivisors S).subtype T (.ofMul c) =
      dlog R (nonZeroDivisors S).subtype T (.ofMul b) := by
  let v : nonZeroDivisors S := ⟨-1, isUnit_one.neg.mem_nonZeroDivisors⟩
  have hv : dlog R (nonZeroDivisors S).subtype T (.ofMul v) = 0 := by
    rw [dlog_eq_smul_of_mul_eq_one R _ T (c := -1) (by simp [v])]
    simp [v]
  rw [show c = v * b from Subtype.ext (by simp [v, h]), ofMul_mul, map_add, hv, zero_add]

variable {R β T}

/-- **Extensionality.** Two `S`-linear maps out of the logarithmic Kähler differentials agreeing
on every `d s` and every `dlog n` are equal. -/
@[ext]
theorem linearMap_ext {P : Type*} [AddCommGroup P] [Module S P]
    {f g : LogKaehlerDifferential R β T →ₗ[S] P} (hD : ∀ s, f (D R β T s) = g (D R β T s))
    (hdlog : ∀ n, f (dlog R β T (.ofMul n)) = g (dlog R β T (.ofMul n))) : f = g := by
  have hinl : f ∘ₗ mk R β T ∘ₗ LinearMap.inl S _ _ = g ∘ₗ mk R β T ∘ₗ LinearMap.inl S _ _ :=
    LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation R S) hD
  have hinr : f ∘ₗ mk R β T ∘ₗ LinearMap.inr S _ _ = g ∘ₗ mk R β T ∘ₗ LinearMap.inr S _ _ := by
    refine Finsupp.lhom_ext fun n s ↦ ?_
    have hs : ((0 : Ω[S⁄R]), single n s) = s • ((0 : Ω[S⁄R]), single n (1 : S)) := by
      simp [Prod.smul_mk]
    simp only [LinearMap.comp_apply, LinearMap.inr_apply, hs, map_smul, ← dlog_ofMul_eq_mk]
    exact congrArg (s • ·) (hdlog n)
  exact Submodule.linearMap_qext _ (LinearMap.prod_ext hinl hinr)

/-- The logarithmic Kähler differentials are spanned by the `d s` and the `dlog n`. -/
theorem span_range_D_union_range_dlog :
    Submodule.span S (Set.range (D R β T) ∪ Set.range (dlog R β T)) = ⊤ := by
  set W := Submodule.span S (Set.range (D R β T) ∪ Set.range (dlog R β T))
  have h : W.mkQ = 0 :=
    linearMap_ext
      (fun s ↦ by simpa using Submodule.subset_span (Or.inl ⟨s, rfl⟩))
      (fun n ↦ by simpa using Submodule.subset_span (Or.inr ⟨.ofMul n, rfl⟩))
  rw [← Submodule.ker_mkQ W, h, LinearMap.ker_zero]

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

/-- Let `M` be a submonoid of `S` containing the values of the prelog structure. Then every
logarithmic differential has a multiple by an element of `M` which is an ordinary differential,
since `β n • dlog n = d (β n)`. -/
theorem saturation_range_ofKaehlerDifferential {M : Submonoid S} (hM : ∀ n, β n ∈ M) :
    Submodule.saturation M (LinearMap.range (ofKaehlerDifferential R β T)) = ⊤ := by
  rw [eq_top_iff, ← span_range_D_union_range_dlog, Submodule.span_le]
  rintro _ (⟨s, rfl⟩ | ⟨n, rfl⟩)
  · exact Submodule.mem_saturation_of_mem ⟨_, ofKaehlerDifferential_D s⟩
  · refine Submodule.mem_saturation_iff.2
      ⟨β n.toMul, hM _, KaehlerDifferential.D R S (β n.toMul), ?_⟩
    rw [ofKaehlerDifferential_D, D_apply_eq_smul_dlog, ofMul_toMul]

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

section BaseChange

/-! ### The first fundamental exact sequence -/

variable (k R : Type*) {S N : Type*} [CommRing k] [CommRing R] [CommRing S] [CommMonoid N]
  [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S] (β : N →* S) (T : Submonoid N)

/-- The map `S ⊗[R] Ω¹_{R/k} → ω¹_{(S, N)/k}`, `s ⊗ d r ↦ s • d r`, from the differentials of the
base ring to the logarithmic differentials. -/
def mapBaseChange : S ⊗[R] Ω[R⁄k] →ₗ[S] LogKaehlerDifferential k β T :=
  ofKaehlerDifferential k β T ∘ₗ KaehlerDifferential.mapBaseChange k R S

/-- The map `ω¹_{(S, N)/k} → ω¹_{(S, N)/R}`, `d s ↦ d s`, `dlog n ↦ dlog n`, attached to a change of
the base ring `k → R`. -/
def changeBase : LogKaehlerDifferential k β T →ₗ[S] LogKaehlerDifferential R β T :=
  map k R (.id N) (fun _ ↦ by simp) T.comap_id.ge

variable {k R β T}

@[simp]
theorem changeBase_D (s : S) : changeBase k R β T (D k β T s) = D R β T s :=
  map_D ..

@[simp]
theorem changeBase_dlog (n : Additive N) :
    changeBase k R β T (dlog k β T n) = dlog R β T n :=
  map_dlog ..

@[simp]
theorem changeBase_ofKaehlerDifferential (ω : Ω[S⁄k]) :
    changeBase k R β T (ofKaehlerDifferential k β T ω) =
      ofKaehlerDifferential R β T (KaehlerDifferential.map k R S S ω) :=
  map_ofKaehlerDifferential ..

/-- Every logarithmic differential over `R` comes from one over `k`. -/
theorem changeBase_surjective : Function.Surjective (changeBase k R β T) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← span_range_D_union_range_dlog, Submodule.span_le]
  rintro _ (⟨s, rfl⟩ | ⟨n, rfl⟩)
  · exact ⟨_, changeBase_D s⟩
  · exact ⟨_, changeBase_dlog n⟩

@[simp]
theorem mapBaseChange_tmul (s : S) (ω : Ω[R⁄k]) :
    mapBaseChange k R β T (s ⊗ₜ ω) =
      s • ofKaehlerDifferential k β T (KaehlerDifferential.map k k R S ω) := by
  simp [mapBaseChange]

/-- Modulo the image of `S ⊗[R] Ω¹_{R/k}`, the universal logarithmic derivation over `k` is a
logarithmic derivation over `R`. -/
private def quotientLogDerivation :
    LogDerivation R β T (LogKaehlerDifferential k β T ⧸ LinearMap.range (mapBaseChange k R β T)) :=
  let δ := (logD k β T).compLinearMap (LinearMap.range (mapBaseChange k R β T)).mkQ
  have hδ (r : R) : δ.toDerivation (algebraMap R S r) = 0 := by
    rw [LogDerivation.compLinearMap_toDerivation, Derivation.coe_comp, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨1 ⊗ₜ KaehlerDifferential.D k R r, by simp⟩
  { toDerivation := δ.toDerivation.ofMapAlgebraMap hδ
    dlog := δ.dlog
    apply_eq_smul_dlog n := by rw [Derivation.coe_ofMapAlgebraMap, δ.apply_eq_smul_dlog]
    dlog_of_mem := δ.dlog_of_mem }

/-- **The first fundamental exact sequence for logarithmic differentials.** For ring homomorphisms
`k → R → S`, the kernel of `ω¹_{(S, N)/k} → ω¹_{(S, N)/R}` is the image of `S ⊗[R] Ω¹_{R/k}`. -/
theorem exact_mapBaseChange_changeBase :
    Function.Exact (mapBaseChange k R β T) (changeBase k R β T) := by
  refine LinearMap.exact_iff.2 (le_antisymm (fun ω hω ↦ ?_) ?_)
  · have h : quotientLogDerivation.liftLogKaehlerDifferential ∘ₗ changeBase k R β T =
        (LinearMap.range (mapBaseChange k R β T)).mkQ :=
      linearMap_ext (fun s ↦ by simp [quotientLogDerivation])
        fun n ↦ by simp [quotientLogDerivation]
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, ← h, LinearMap.comp_apply,
      LinearMap.mem_ker.1 hω, map_zero]
  · rw [LinearMap.range_le_ker_iff]
    ext r
    simp

end BaseChange

end LogKaehlerDifferential

end TauCeti
