/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.RingTheory.Valuation.Extension
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import Mathlib.RingTheory.Valuation.ValuativeRel.Basic
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.Henselian.Integral
import TauCeti.RingTheory.Henselian.Newton
import TauCeti.RingTheory.Henselian.PrincipalUnits
import TauCeti.RingTheory.Henselian.Quotient
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.Valuation.AlgebraicExtension
import TauCeti.RingTheory.Valuation.Basic
import TauCeti.RingTheory.Valuation.PowSubPow
import TauCeti.RingTheory.Valuation.Ramification.Group
import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.RingTheory.Valuation.ValuativeRel.Extension

/-!
# Henselian valuation subrings

A henselian valuation subring `A` of `K` admits a unique prolongation to each algebraic
extension `L / K`: the unique valuation subring whose pullback to `K` is `A` is the
integral closure of `A` in `L`. Uniqueness means equality of valuation subrings, independent
of value groups or normalizations. This applies in particular to complete discrete valuation
rings. For a valuative relation on `L` extending one on `K` whose valuation subring is henselian,
the prolongation is the valuation subring of `L` (`TauCeti.eq_valuationSubring_of_comap_eq`), and
it is again henselian (`TauCeti.henselianLocalRing_integer_of_isAlgebraic`).
In a finite extension, the trace maps the prolongation into `A`
(`ValuationSubring.trace_mem_of_comap_eq`). Every `K`-automorphism of `L` preserves the
prolongation, so the decomposition group for its ramification action is the full group. Likewise
every `K`-embedding of an algebraic extension, in particular every `K`-automorphism, is compatible
with valuations extending that of `A` (`Valuation.HasExtension.isEquiv_comap_algHom`), and the
integers of such a valuation are henselian (`Valuation.HasExtension.henselianLocalRing_integer`).
When
every ideal of `A` is principal and `L / K` is finite separable, the prolongation is free of rank
`[L : K]` over `A`, so its quotient by the image of `a ∈ A` has `#(A / (a)) ^ [L : K]` elements
(`ValuationSubring.natCard_quotient_span_singleton_of_comap_eq`).

If a natural number `q` is invertible in the residue field of `A`, every principal unit of `A`
is the `q`-th power of a principal unit, by Hensel's lemma for `X ^ q - a`
(`ValuationSubring.exists_pow_eq_of_mem_principalUnitGroup`). Thus the principal units become
trivial in `Kˣ / (Kˣ) ^ q`, the input to the rigidity of Milnor K-theory modulo `q`. The root is
unique among the principal units (`ValuationSubring.perfectRing_principalUnitGroup`).

Newton's lemma holds in a henselian valuation subring: a polynomial `f` over `A` with
`|f(a)| < |f'(a)| ^ 2` has a root `b` with `|b - a| |f'(a)| ≤ |f(a)|`
(`ValuationSubring.exists_isRoot_of_valuation_eval_lt_sq`).

## References

* J.-P. Serre, *Local Fields*, Chapter II, §2, Proposition 3 (the discrete case).
* A. J. Engler and A. Prestel, *Valued Fields*, Springer Monographs in Mathematics, 2005, §4.1.
-/

public section

namespace ValuationSubring

open IsLocalRing Polynomial

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- A valuation subring dominating the local integral closure restricts to the base
valuation subring. -/
private theorem comap_eq_of_dominates_integralClosure {W : ValuationSubring L}
    {A : ValuationSubring K} (hW : (integralClosure A L).toSubring ≤ W.toSubring)
    (hlocal : IsLocalHom (Subring.inclusion hW)) : W.comap (algebraMap K L) = A := by
  let C := integralClosure A L
  have : IsLocalRing C := (Subring.inclusion hW).domain_isLocalRing
  refine comap_eq_of_map_maximalIdeal_le (algebraMap A C) (algebraMap C L)
    (map_maximalIdeal_le _) (fun c ↦ (W.mem_toSubring _).mp (hW c.property)) ?_
    (algebraMap K L) ?_
  · intro c hc
    exact coe_mem_nonunits_iff.mpr (map_nonunit (Subring.inclusion hW) c hc)
  · intro a
    -- Both scalar towers send `a` to its image in `L` under the same algebra map.
    simp only [← IsScalarTower.algebraMap_apply A C L, IsScalarTower.algebraMap_apply A K L,
      algebraMap_apply]

/-- In an algebraic extension, membership in a prolongation of a henselian valuation subring
forces integrality. -/
private theorem isIntegral_of_mem_of_comap_eq {B : ValuationSubring L} {A : ValuationSubring K}
    [HenselianRing A (maximalIdeal A)] [Algebra.IsAlgebraic K L]
    (hB : B.comap (algebraMap K L) = A) {x : L} (hx : x ∈ B) : IsIntegral A x := by
  let C := integralClosure A L
  let R : LocalSubring L :=
    { toSubring := C.toSubring, isLocalRing := TauCeti.IsIntegralClosure.isLocalRing A L C }
  by_contra hxA
  have hxC : x ∉ C.toSubring := fun h ↦
    hxA ((mem_integralClosure_iff A L).mp (Subalgebra.mem_toSubring.mp h))
  obtain ⟨W, hW, hxW⟩ := LocalSubring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := R) hxC
  have hBW : B ≠ W := fun h ↦ hxW (h ▸ hx)
  have : IsLocalRing R.toSubring := R.isLocalRing
  have : IsLocalHom (Subring.inclusion hW.1) := hW.2
  have hW' : W.comap (algebraMap K L) = A := comap_eq_of_dominates_integralClosure hW.1 hW.2
  obtain ⟨u, huB, huW, hu⟩ := exists_mem_nonunits_valuation_eq_one hBW (hB.trans hW'.symm)
  -- The separating element is integral and a unit in `W`, hence a unit in `C` and in `B`.
  have huA : IsIntegral A u :=
    A.isIntegral_iff_forall_comap_le.mpr (fun V hAV ↦ hu V (hB.le.trans hAV))
  have huC : u ∈ C.toSubring := Subalgebra.mem_toSubring.mpr ((mem_integralClosure_iff A L).mpr huA)
  have hunit : IsUnit (⟨u, huC⟩ : R.toSubring) :=
    IsUnit.of_map (Subring.inclusion hW.1) _ ((W.valuation_eq_one_iff ⟨u, hW.1 huC⟩).mpr huW)
  have hCB : C.toSubring ≤ B.toSubring := B.integralClosure_toSubring_le_iff.mpr hB.ge
  have huB' : IsUnit (⟨u, hCB huC⟩ : B) := hunit.map (Subring.inclusion hCB)
  exact notMem_maximalIdeal.mpr huB' (coe_mem_nonunits_iff.mp huB)

/-- An element algebraic over `K` belongs to a prolongation `B` of a henselian valuation
subring `A` of `K` exactly when it is integral over `A`. -/
theorem mem_iff_isIntegral_of_comap_eq {B : ValuationSubring L} {A : ValuationSubring K}
    [HenselianRing A (maximalIdeal A)] (hB : B.comap (algebraMap K L) = A)
    {x : L} (hx : IsAlgebraic K x) : x ∈ B ↔ IsIntegral A x := by
  constructor
  · intro hxB
    let E := IntermediateField.adjoin K {x}
    have : Algebra.IsAlgebraic K E := IntermediateField.isAlgebraic_adjoin_simple hx.isIntegral
    have hE : (B.comap (algebraMap E L)).comap (algebraMap K E) = A :=
      B.comap_comap_algebraMap.trans hB
    let y : E := ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩
    have hy : IsIntegral A y := isIntegral_of_mem_of_comap_eq hE (mem_comap.mpr hxB)
    simpa [y] using hy.map (IsScalarTower.toAlgHom A E L)
  · intro hxA
    exact (B.mem_toSubring x).mp (B.integralClosure_toSubring_le_iff.mpr hB.ge
      (Subalgebra.mem_toSubring.mpr ((mem_integralClosure_iff A L).mpr hxA)))

/-- A valuation subring prolonging a henselian valuation subring to an algebraic extension
is the integral closure of the base valuation subring. -/
theorem toSubring_eq_integralClosure_of_comap_eq {B : ValuationSubring L} {A : ValuationSubring K}
    [HenselianRing A (maximalIdeal A)] [Algebra.IsAlgebraic K L]
    (hB : B.comap (algebraMap K L) = A) : B.toSubring = (integralClosure A L).toSubring := by
  ext x
  simpa only [mem_toSubring, Subalgebra.mem_toSubring, mem_integralClosure_iff] using
    mem_iff_isIntegral_of_comap_eq hB (Algebra.IsAlgebraic.isAlgebraic x)

/-- A prolongation of a henselian valuation subring to an algebraic extension is henselian. -/
theorem henselianLocalRing_of_comap_eq {B : ValuationSubring L} {A : ValuationSubring K}
    [HenselianLocalRing A] [Algebra.IsAlgebraic K L] (hB : B.comap (algebraMap K L) = A) :
    HenselianLocalRing B := by
  let e : B ≃+* integralClosure A L := RingEquiv.subringCongr
    (toSubring_eq_integralClosure_of_comap_eq hB)
  exact e.symm.henselianLocalRing

/-- In a finite extension `L / K`, the trace of an element of a prolongation `B` of a henselian
valuation subring `A` of `K` lies in `A`. -/
theorem trace_mem_of_comap_eq [FiniteDimensional K L] {B : ValuationSubring L}
    {A : ValuationSubring K} [HenselianRing A (maximalIdeal A)]
    (hB : B.comap (algebraMap K L) = A) {x : L} (hx : x ∈ B) : Algebra.trace K L x ∈ A := by
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (L := K)
    ((mem_iff_isIntegral_of_comap_eq hB (Algebra.IsAlgebraic.isAlgebraic x)).mp hx))
  exact ha ▸ a.property

/-- A henselian valuation subring has a unique prolongation to every algebraic field extension.
Uniqueness is equality of valuation subrings, hence is independent of normalization. -/
theorem existsUnique_comap_eq_of_henselianRing (A : ValuationSubring K)
    [HenselianRing A (maximalIdeal A)] [Algebra.IsAlgebraic K L] :
    ∃! B : ValuationSubring L, B.comap (algebraMap K L) = A := by
  obtain ⟨B, hB⟩ := A.exists_comap_eq (algebraMap K L)
  exact ⟨B, hB, fun W hW ↦ toSubring_injective
    ((W.toSubring_eq_integralClosure_of_comap_eq hW).trans
      (B.toSubring_eq_integralClosure_of_comap_eq hB).symm)⟩

/-- If the integers of a valuation `v` on `K` are henselian, then so are the integers of every
valuation extending `v` to an algebraic extension of `K`. -/
theorem _root_.Valuation.HasExtension.henselianLocalRing_integer {Γ ΓL : Type*}
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero ΓL] (v : Valuation K Γ)
    (w : Valuation L ΓL) [v.HasExtension w] [HenselianLocalRing v.integer]
    [Algebra.IsAlgebraic K L] : HenselianLocalRing w.integer := by
  -- Mathlib defines `Valuation.valuationSubring` by extending `Valuation.integer`, so both
  -- presentations have the same ring structure on the same subtype.
  have : HenselianLocalRing v.valuationSubring := inferInstanceAs (HenselianLocalRing v.integer)
  have : HenselianLocalRing w.valuationSubring :=
    henselianLocalRing_of_comap_eq (Valuation.HasExtension.comap_valuationSubring_eq v w)
  exact inferInstanceAs (HenselianLocalRing w.valuationSubring)

/-- A `K`-embedding `f : L → M` of an algebraic extension `L / K` is compatible with any
valuations `w` on `L` and `u` on `M` extending the same henselian valuation `v` on `K`: the
pullback of `u` along `f` is equivalent to `w`. -/
theorem _root_.Valuation.HasExtension.isEquiv_comap_algHom {M Γ ΓL ΓM : Type*} [Field M]
    [Algebra K M] [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero ΓL]
    [LinearOrderedCommGroupWithZero ΓM] (v : Valuation K Γ) (w : Valuation L ΓL)
    (u : Valuation M ΓM) [v.HasExtension w] [v.HasExtension u]
    [HenselianLocalRing v.integer] [Algebra.IsAlgebraic K L] (f : L →ₐ[K] M) :
    (u.comap (f : L →+* M)).IsEquiv w := by
  -- `Valuation.valuationSubring` extends `Valuation.integer`, with the same ring structure.
  have : HenselianLocalRing v.valuationSubring := inferInstanceAs (HenselianLocalRing v.integer)
  rw [Valuation.isEquiv_iff_valuationSubring, Valuation.valuationSubring_comap]
  refine (existsUnique_comap_eq_of_henselianRing (L := L) v.valuationSubring).unique ?_
    (Valuation.HasExtension.comap_valuationSubring_eq v w)
  rw [ValuationSubring.comap_comap, AlgHom.comp_algebraMap]
  exact Valuation.HasExtension.comap_valuationSubring_eq v u

/-- Every `K`-automorphism of an algebraic extension `L / K` preserves a valuation subring `B`
that prolongs a henselian valuation subring of `K`. Thus its decomposition group is the whole
`K`-automorphism group. -/
theorem decompositionSubgroup_eq_top_of_comap_eq {B : ValuationSubring L} {A : ValuationSubring K}
    [HenselianRing A (maximalIdeal A)] [Algebra.IsAlgebraic K L]
    (hB : B.comap (algebraMap K L) = A) : B.decompositionSubgroup K = ⊤ := by
  apply (Subgroup.eq_top_iff' _).mpr
  intro σ
  rw [mem_decompositionSubgroup_iff]
  intro x
  rw [mem_iff_isIntegral_of_comap_eq hB (Algebra.IsAlgebraic.isAlgebraic (σ x)),
    mem_iff_isIntegral_of_comap_eq hB (Algebra.IsAlgebraic.isAlgebraic x)]
  simpa only [AlgEquiv.restrictScalars_apply] using
    isIntegral_algEquiv (σ.restrictScalars A) (x := x)

/-- In a henselian valuation subring `A`, every principal unit is the `q`-th power of a principal
unit, for every natural number `q` that is invertible in the residue field of `A`. -/
theorem exists_pow_eq_of_mem_principalUnitGroup (A : ValuationSubring K)
    [HenselianRing A (maximalIdeal A)] {q : ℕ} (hq : (q : ResidueField A) ≠ 0) {a : Kˣ}
    (ha : a ∈ A.principalUnitGroup) : ∃ b ∈ A.principalUnitGroup, b ^ q = a := by
  have haA : (a : K) ∈ A :=
    (A.valuation_le_one_iff _).1 ((A.mem_unitGroup_iff _).1 (A.principal_units_le_units ha)).le
  obtain ⟨c, hc, hc1⟩ := TauCeti.HenselianRing.exists_pow_eq_and_sub_one_mem_of_sub_one_mem
    (I := maximalIdeal A) le_rfl ((residue_ne_zero_iff_isUnit _).1 (by simpa using hq))
    (w := ⟨a, haA⟩) ((A.valuation_lt_one_iff _).2 (by simpa [mem_principalUnitGroup_iff] using ha))
  have hcK : (c : K) ^ q = a := by simpa using congrArg ((↑) : A → K) hc
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at hq
  refine ⟨Units.mk0 _ (ne_zero_pow hq0 (hcK ▸ a.ne_zero)), ?_, Units.ext (by simpa using hcK)⟩
  simpa [mem_principalUnitGroup_iff] using (A.valuation_lt_one_iff _).1 hc1

/-- In a henselian valuation subring `A`, every principal unit has a unique `q`-th root among the
principal units, for every natural number `q` that is invertible in the residue field of `A`. This
is `Ideal.perfectRing_principalUnitGroup` for the maximal ideal, read in `Kˣ`. -/
theorem perfectRing_principalUnitGroup (A : ValuationSubring K) [HenselianRing A (maximalIdeal A)]
    {q : ℕ} (hq : (q : ResidueField A) ≠ 0) : PerfectRing A.principalUnitGroup q := by
  have h := ((maximalIdeal A).perfectRing_principalUnitGroup
    ((residue_ne_zero_iff_isUnit (q : A)).1 (by simpa using hq))).bijective_frobenius
  rw [← ker_residue, Ideal.principalUnitGroup_ker] at h
  let e := A.principalUnitGroupEquiv
  exact ⟨by simpa [Function.comp_def] using (e.symm.bijective.comp h).comp e.bijective⟩

/-- **Newton's lemma for a henselian valuation subring.** If `f ∈ A[X]` and `a ∈ A` satisfy
`|f(a)| < |f'(a)| ^ 2`, then `f` has a root `b ∈ A` with `|b - a| |f'(a)| ≤ |f(a)|`. -/
theorem exists_isRoot_of_valuation_eval_lt_sq (A : ValuationSubring K)
    [HenselianRing A (maximalIdeal A)] {f : A[X]} {a : A}
    (h : A.valuation ((f.eval a : A) : K) < A.valuation ((f.derivative.eval a : A) : K) ^ 2) :
    ∃ b : A, f.IsRoot b ∧
      A.valuation ((b : K) - a) * A.valuation ((f.derivative.eval a : A) : K) ≤
        A.valuation ((f.eval a : A) : K) := by
  obtain ⟨F, hF⟩ : ∃ F : K, ((f.eval a : A) : K) = F := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : K, ((f.derivative.eval a : A) : K) = D := ⟨_, rfl⟩
  rw [hF, hD] at h ⊢
  have hD0 : D ≠ 0 := by
    rintro rfl
    simp at h
  have hc : A.valuation (F / D ^ 2) < 1 := by
    rw [map_div₀, map_pow]
    exact (div_lt_one₀ (pow_pos (pos_iff_ne_zero.mpr (A.valuation.ne_zero_iff.mpr hD0)) 2)).mpr h
  set c : A := ⟨F / D ^ 2, (A.valuation_le_one_iff _).mp hc.le⟩
  obtain ⟨s, -, hs⟩ := TauCeti.HenselianRing.exists_isRoot_add_mul_of_eval_eq_mul
    ((A.valuation_lt_one_iff c).mpr hc) (f := f) (a := a) <| Subtype.ext <| by
      push_cast [c, hF, hD]
      field_simp
  refine ⟨_, hs, ?_⟩
  -- The root is `a + D (F / D²) s`, so `|b - a| |D| = |F| |s| ≤ |F|`.
  have hb : ((a + f.derivative.eval a * c * s : A) : K) - a = F / D * s := by
    push_cast [c, hD]
    field_simp
    ring
  rw [hb, map_mul, map_div₀, div_mul_eq_mul_div, div_mul_cancel₀ _
    (A.valuation.ne_zero_iff.mpr hD0)]
  exact mul_le_of_le_one_right' ((A.valuation_le_one_iff _).mpr s.property)

private theorem exists_eq_algebraMap_of_pow_eq_of_valuation_sub_one_lt (V : ValuationSubring K)
    [HenselianLocalRing V] {W : ValuationSubring L}
    (hVW : W.comap (algebraMap K L) = V) {n : ℕ} {x : L} {c : K}
    (hxc : x ^ n = algebraMap K L c) (ha : W.valuation (x - 1) < W.valuation (n : L)) :
    ∃ b : K, x = algebraMap K L b := by
  have hn : 0 < W.valuation (n : L) := zero_le.trans_lt ha
  have hn1 : W.valuation (n : L) ≤ 1 := W.valuation.map_natCast_le_one n
  have hx : W.valuation x = 1 := W.valuation.map_eq_of_sub_lt (by simpa using ha.trans_le hn1)
  -- Write `c = 1 + n² * d` with `d` in the maximal ideal.
  let d : K := (c - 1) / (n : K) ^ 2
  have hd : W.valuation (algebraMap K L d) < 1 := by
    have hpow := W.valuation.map_one_add_pow_sub_one_of_lt ha
    rw [add_sub_cancel, hxc] at hpow
    dsimp only [d]
    rw [map_div₀, map_sub, map_one, map_pow, map_natCast, map_div₀, map_pow,
      div_lt_one₀ (pow_pos hn 2), hpow, pow_two]
    exact mul_lt_mul_of_pos_left ha hn
  let dV : V := ⟨d, hVW ▸ mem_comap.mpr ((W.valuation_le_one_iff _).mp hd.le)⟩
  have hlt : ∀ a b : K, V.valuation a < V.valuation b ↔
      W.valuation (algebraMap K L a) < W.valuation (algebraMap K L b) :=
    fun a b ↦ (lt_iff_lt_of_le_iff_le (valuation_algebraMap_le_iff hVW b a)).symm
  obtain ⟨t, ht, hpow⟩ := TauCeti.HenselianRing.exists_pow_eq_one_add_sq_mul_of_mem n
    ((V.valuation_lt_one_iff dV).mpr ((hlt d 1).mpr (by simpa using hd)))
  let b : K := 1 + (n : K) * (t : K)
  have hclose : W.valuation (x - algebraMap K L b) < W.valuation (n : L) := by
    rw [← sub_add_sub_cancel x 1]
    refine (W.valuation.map_add _ _).trans_lt (max_lt ha ?_)
    dsimp only [b]
    rw [W.valuation.map_sub_swap, map_add, map_one, map_mul, map_natCast,
      add_sub_cancel_left, map_mul]
    have ht' := (hlt (t : K) 1).mp ((V.valuation_lt_one_iff t).mp ht)
    exact mul_lt_of_lt_one_right hn (by simpa using ht')
  have hb1 : W.valuation (algebraMap K L b) = 1 :=
    (W.valuation.map_eq_of_sub_lt (by
      rw [hx, W.valuation.map_sub_swap]
      exact hclose.trans_le hn1)).trans hx
  have hb0 := W.valuation.ne_zero_iff.mp (hb1.trans_ne one_ne_zero)
  have hbpow : (algebraMap K L (b : K)) ^ n = x ^ n := by
    have hcd : (n : L) ^ 2 * algebraMap K L d = algebraMap K L c - 1 := by
      simp only [d, map_div₀, map_sub, map_one, map_pow, map_natCast]
      rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ (W.valuation.ne_zero_iff.mp hn.ne'))]
    have h := congrArg (fun z : V ↦ algebraMap K L (z : K)) hpow
    simpa [b, dV, hcd, hxc, add_sub_cancel_left] using h
  -- The ratio of the two roots is too close to one to be a nontrivial root of unity.
  have hdiv : W.valuation (x / algebraMap K L b - 1) ≤ 0 := by
    apply W.valuation.map_sub_one_le_of_map_pow_sub_one_le le_rfl
    · simpa [div_sub_one hb0, map_div₀, hb1] using hclose
    · rw [div_pow, ← hbpow, div_self (pow_ne_zero n hb0), sub_self, Valuation.map_zero, mul_zero]
  exact ⟨b, (div_eq_one_iff_eq hb0).mp (sub_eq_zero.mp
    (W.valuation.zero_iff.mp (nonpos_iff_eq_zero.mp hdiv)))⟩

/-- Let `W` prolong a henselian valuation subring `V` of `K` to `L`. If `x ^ n` belongs to
`K` and a base-field element approximates `x` with error of value less than
`W.valuation (n : L) * W.valuation x`, then `x` belongs to `K`. -/
theorem exists_eq_algebraMap_of_pow_eq_of_valuation_sub_lt (V : ValuationSubring K)
    [HenselianLocalRing V] {W : ValuationSubring L}
    (hVW : W.comap (algebraMap K L) = V) {n : ℕ} {x : L} {c a : K}
    (hxc : x ^ n = algebraMap K L c)
    (ha : W.valuation (x - algebraMap K L a) < W.valuation (n : L) * W.valuation x) :
    ∃ b : K, x = algebraMap K L b := by
  have hax : W.valuation (x - algebraMap K L a) < W.valuation x :=
    ha.trans_le (mul_le_of_le_one_left' (W.valuation.map_natCast_le_one n))
  have ha_val : W.valuation (algebraMap K L a) = W.valuation x :=
    W.valuation.map_eq_of_sub_lt (by rwa [W.valuation.map_sub_swap])
  have ha_pos : 0 < W.valuation (algebraMap K L a) :=
    ha_val.symm ▸ zero_le.trans_lt hax
  have ha0 := W.valuation.ne_zero_iff.mp ha_pos.ne'
  have hpow : (x / algebraMap K L a) ^ n = algebraMap K L (c / a ^ n) := by
    rw [div_pow, hxc, map_div₀, map_pow]
  have hclose : W.valuation (x / algebraMap K L a - 1) < W.valuation (n : L) := by
    rw [div_sub_one ha0, map_div₀, div_lt_iff₀ ha_pos, ha_val]
    exact ha
  obtain ⟨b, hb⟩ := V.exists_eq_algebraMap_of_pow_eq_of_valuation_sub_one_lt hVW hpow hclose
  exact ⟨b * a, by rw [map_mul, ← hb, div_mul_cancel₀ _ ha0]⟩

/-- **Reduction of a henselian prolongation.** Let `A` be a henselian valuation subring of `K` in
which every ideal is principal, `L / K` a finite separable extension, and `B` the valuation subring
of `L` prolonging `A`. If `b ∈ B` is the image of `a ∈ A`, then `B ⧸ (b)` has
`#(A ⧸ (a)) ^ [L : K]` elements: `B` is the integral closure of `A`, free of rank `[L : K]`. -/
theorem natCard_quotient_span_singleton_of_comap_eq (B : ValuationSubring L)
    {A : ValuationSubring K} [HenselianRing A (maximalIdeal A)] [IsPrincipalIdealRing A]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] (hB : B.comap (algebraMap K L) = A)
    (a : A) {b : B} (hb : (b : L) = algebraMap K L a) :
    Nat.card (B ⧸ Ideal.span {b}) = Nat.card (A ⧸ Ideal.span {a}) ^ Module.finrank K L := by
  let C := integralClosure A L
  -- `B` and `C` are the subtypes of their underlying subrings, which are equal.
  let e : B ≃+* C := RingEquiv.subringCongr (toSubring_eq_integralClosure_of_comap_eq hB)
  have he : e b = algebraMap A C a := Subtype.ext <| by
    rw [RingEquiv.coe_subringCongr_apply, hb, Subalgebra.coe_algebraMap,
      IsScalarTower.algebraMap_apply A K L, ValuationSubring.algebraMap_apply]
  have : Module.Free A C := IsIntegralClosure.module_free A K L C
  have : Module.Finite A C := IsIntegralClosure.finite A K L C
  rw [Nat.card_congr (Ideal.quotientEquiv _ (Ideal.span {algebraMap A C a}) e
      (by simp [Ideal.map_span, he])).toEquiv,
    TauCeti.natCard_quotient_span_singleton_algebraMap, IsIntegralClosure.rank A K L C]

end ValuationSubring

namespace TauCeti

open ValuativeRel

variable {K L : Type*} [Field K] [ValuativeRel K] [Field L] [ValuativeRel L] [Algebra K L]
  [ValuativeExtension K L]

/-- **The prolongation of a henselian valuation subring is the valuation subring.** Let `L` be an
algebraic extension of `K`, with a valuative relation extending that of `K`, and suppose the
valuation subring of `K` is henselian. A valuation subring `B` of `L` lying over the valuation
subring of `K` is the valuation subring of `L`: the valuation subring of `K` has only one
prolongation to `L`, and the valuation subring of `L` lies over it. -/
theorem eq_valuationSubring_of_comap_eq [HenselianLocalRing (valuation K).valuationSubring]
    [Algebra.IsAlgebraic K L] {B : ValuationSubring L}
    (hB : B.comap (algebraMap K L) = (valuation K).valuationSubring) :
    B = (valuation L).valuationSubring :=
  (ValuationSubring.existsUnique_comap_eq_of_henselianRing (L := L)
    (valuation K).valuationSubring).unique hB (ValuativeExtension.comap_valuationSubring K L)

variable (K L) in
/-- **The valuation ring of an algebraic extension of a henselian valued field is henselian.** Let
`L` be an algebraic extension of `K`, with a valuative relation extending that of `K`, and suppose
the valuation subring of `K` is henselian. Then the ring of integers of `L` is a henselian local
ring. -/
theorem henselianLocalRing_integer_of_isAlgebraic
    [HenselianLocalRing (valuation K).valuationSubring] [Algebra.IsAlgebraic K L] :
    HenselianLocalRing (valuation L).integer := by
  have : HenselianLocalRing (valuation L).valuationSubring :=
    ValuationSubring.henselianLocalRing_of_comap_eq (ValuativeExtension.comap_valuationSubring K L)
  -- Mathlib defines `Valuation.valuationSubring` by extending `Valuation.integer`, so both
  -- presentations have the same ring structure on the same subtype.
  exact inferInstanceAs (HenselianLocalRing (valuation L).valuationSubring)

end TauCeti
