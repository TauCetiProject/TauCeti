/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import Mathlib.RingTheory.Valuation.ValuativeRel.Basic
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.Henselian.Integral
import TauCeti.RingTheory.Henselian.Newton
import TauCeti.RingTheory.Henselian.PrincipalUnits
import TauCeti.RingTheory.Henselian.Teichmuller.Basic
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.Valuation.AlgebraicExtension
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
the prolongation is the valuation subring of `L` (`TauCeti.eq_valuationSubring_of_comap_eq`).
In a finite extension, the trace maps the prolongation into `A`
(`ValuationSubring.trace_mem_of_comap_eq`). Every `K`-automorphism of `L` preserves the
prolongation, so the decomposition group for its ramification action is the full group. When
every ideal of `A` is principal and `L / K` is finite separable, the prolongation is free of rank
`[L : K]` over `A`, so its quotient by the image of `a ∈ A` has `#(A / (a)) ^ [L : K]` elements
(`ValuationSubring.natCard_quotient_span_singleton_of_comap_eq`).

If a natural number `q` is invertible in the residue field of `A`, every principal unit of `A`
is the `q`-th power of a principal unit, by Hensel's lemma for `X ^ q - a`
(`ValuationSubring.exists_pow_eq_of_mem_principalUnitGroup`). Thus the principal units become
trivial in `Kˣ / (Kˣ) ^ q`, the input to the rigidity of Milnor K-theory modulo `q`. The root is
unique among the principal units (`ValuationSubring.perfectRing_principalUnitGroup`).

If `K` is algebraically closed in `L`, the restriction to `K` of a henselian valuation subring of
`L` is henselian (`ValuationSubring.henselianLocalRing_comap_of_algebraicClosure_eq_bot`): a root
in `L` of a monic polynomial over `K` lies in `K`. If moreover the residue field is finite, every
element of the henselian valuation subring is congruent modulo the maximal ideal to an element of
`K` (`ValuationSubring.exists_valuation_sub_algebraMap_lt_one_of_algebraicClosure_eq_bot`): its
Teichmüller representative is algebraic over `K`.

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

/-- **An algebraically closed subfield meets every residue class.** Let `W` be a henselian
valuation subring of `L` with finite residue field, and `K` algebraically closed in `L`. Then every
element of `W` is congruent modulo the maximal ideal to an element of `K`: its Teichmüller
representative, a root of `X ^ q - X`, is algebraic over `K`. -/
theorem exists_valuation_sub_algebraMap_lt_one_of_algebraicClosure_eq_bot (W : ValuationSubring L)
    [HenselianLocalRing W] [Finite (ResidueField W)] (halg : algebraicClosure K L = ⊥) {y : L}
    (hy : W.valuation y ≤ 1) : ∃ x : K, W.valuation (y - algebraMap K L x) < 1 := by
  obtain ⟨t, ht, hty⟩ := (TauCeti.bijOn_residue_setOf_pow_card_residueField_eq_self W).surjOn
    (Set.mem_univ (residue W ⟨y, (W.valuation_le_one_iff _).mp hy⟩))
  have htK : (t : L) ∈ algebraicClosure K L := mem_algebraicClosure_iff.mpr
    ⟨X ^ Nat.card (ResidueField W) - X, X_pow_sub_X_ne_zero Finite.one_lt_card,
      by simpa [sub_eq_zero] using congrArg Subtype.val ht⟩
  rw [halg, IntermediateField.mem_bot] at htK
  obtain ⟨x, hx⟩ := htK
  refine ⟨x, ?_⟩
  have hyt : (⟨y, (W.valuation_le_one_iff _).mp hy⟩ - t : W) ∈ maximalIdeal W := by
    rw [← residue_eq_zero_iff, map_sub, hty, sub_self]
  rw [hx]
  exact (W.valuation_lt_one_iff _).mp hyt

/-- **Henselianity descends to relatively algebraically closed subfields.** If `W` is a henselian
valuation subring of `L` and `K` is algebraically closed in `L`, then the valuation subring
`W.comap (algebraMap K L)` of `K` is henselian. -/
theorem henselianLocalRing_comap_of_algebraicClosure_eq_bot (W : ValuationSubring L)
    [HenselianLocalRing W] (halg : algebraicClosure K L = ⊥) :
    HenselianLocalRing (W.comap (algebraMap K L)) := by
  set V := W.comap (algebraMap K L)
  have : IsLocalHom (algebraMap V W) := W.isLocalHom_restrict _ rfl
  -- An element of `W` integral over `V` is algebraic over `K`, hence lies in `K`.
  have : IsIntegrallyClosedIn V W := by
    refine ⟨fun x y h ↦ Subtype.ext <| (algebraMap K L).injective <|
        (coe_algebraMap_comap x).symm.trans <|
          (congrArg Subtype.val h).trans (coe_algebraMap_comap y),
      fun {x} ↦ ⟨fun ⟨q, hq, hqx⟩ ↦ ?_, ?_⟩⟩
    · have hcomp : (algebraMap K L).comp (algebraMap V K) = W.subtype.comp (algebraMap V W) :=
        RingHom.ext fun _ ↦ (coe_algebraMap_comap _).symm
      have hx : (x : L) ∈ algebraicClosure K L := by
        refine mem_algebraicClosure_iff'.mpr ⟨q.map (algebraMap V K), hq.map _, ?_⟩
        have h := congrArg W.subtype hqx
        rwa [hom_eval₂, map_zero, ← hcomp, ← eval₂_map] at h
      rw [halg, IntermediateField.mem_bot] at hx
      obtain ⟨c, hc⟩ := hx
      exact ⟨⟨c, by rw [mem_comap, hc]; exact x.property⟩,
        Subtype.ext ((coe_algebraMap_comap _).trans hc)⟩
    · rintro ⟨y, rfl⟩
      exact isIntegral_algebraMap
  exact TauCeti.HenselianLocalRing.of_isIntegrallyClosedIn V W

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

end TauCeti
