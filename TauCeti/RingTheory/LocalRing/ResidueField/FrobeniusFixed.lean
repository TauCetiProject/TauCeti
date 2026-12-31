/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import TauCeti.Analysis.Normed.Unbundled.RingSeminorm
public import TauCeti.FieldTheory.Finite.Frobenius

import Mathlib.Analysis.Normed.Group.Ultra
import TauCeti.Algebra.GroupWithZero.Units.Finite
import TauCeti.Analysis.Normed.Ring.CompatibleNorm
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
import TauCeti.Topology.MetricSpace.Contracting
import TauCeti.Topology.Separation.Basic

/-!
# The solutions of `a ^ q = a` in an algebra over a residue field

Let `O` be a local ring whose residue field `κ` is finite with `q` elements, and let `A` be an
`O`-algebra in which the maximal ideal of `O` vanishes, that is, a `κ`-algebra. The `q`-th power map
of `A` is a map of `O`-algebras, the Frobenius, and its fixed points form a subalgebra.
Geometrically these are the locally constant functions with values in `κ`: if the spectrum of `A` is
connected, then the subalgebra is the image of `O`. For a given `κ`-algebra structure on `A` the
Frobenius is `FiniteField.frobeniusAlgHom κ A`, and the subalgebra is
`TauCeti.FiniteField.frobeniusFixedSubalgebra κ A 1`; here `A` is only an `O`-algebra, and the
fixed points are an `O`-subalgebra.

Suppose that `A` is complete for a power-multiplicative ring seminorm `f`. Then every `a` has a
solution of `e ^ q = e` at distance at most `f(a ^ q - a)`. If `f(a ^ q - a) < 1`, this is the fixed
point of the `q`-th power map, which is a contraction of the ball of radius `f(a ^ q - a)` around
`a`. Otherwise one can take `e = 0`.

## Main definitions

* `IsLocalRing.frobeniusAlgHom`: the `q`-th power map as a map of `O`-algebras.
* `IsLocalRing.frobeniusFixedSubalgebra`: the subalgebra of solutions of `a ^ q = a`.
* `IsLocalRing.frobeniusFixedSubalgebraMap`: its functoriality in `A`.

## Main results

* `IsLocalRing.restrictScalars_frobeniusFixedSubalgebra`: the comparison with
  `TauCeti.FiniteField.frobeniusFixedSubalgebra` over the residue field.
* `IsLocalRing.frobeniusFixedSubalgebra_eq_bot`: if the spectrum of `A` is connected, then the
  solutions are the images of the elements of `O`.
* `IsPowMul.apply_le_one_of_mem_frobeniusFixedSubalgebra`: a power-multiplicative function is at
  most `1` on the solutions.
* `IsPowMul.exists_mem_frobeniusFixedSubalgebra_apply_sub_le`: approximate solutions are close to
  solutions.
-/

public noncomputable section

open IsLocalRing Topology

variable {O : Type*} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)] {A : Type*}

local notation "q" => Nat.card (ResidueField O)

namespace IsLocalRing

section CommSemiring

variable [CommSemiring A] [Algebra O A]

omit [Finite (ResidueField O)] in
/-- If a generator of the maximal ideal of `O` vanishes in `A`, then so does the maximal ideal. This
is the hypothesis of `IsLocalRing.frobeniusAlgHom` and `IsLocalRing.frobeniusFixedSubalgebra`. -/
theorem maximalIdeal_le_ker_algebraMap {π : O} (h : maximalIdeal O ≤ Ideal.span {π})
    (hπ : algebraMap O A π = 0) : maximalIdeal O ≤ RingHom.ker (algebraMap O A) :=
  h.trans ((Ideal.span_singleton_le_iff_mem _).2 hπ)

/-- **The Frobenius `a ↦ a ^ q`** of an algebra `A` over a local ring `O`, whose residue field is
finite with `q` elements and whose maximal ideal vanishes in `A`, as a map of `O`-algebras. -/
def frobeniusAlgHom (h : maximalIdeal O ≤ RingHom.ker (algebraMap O A)) : A →ₐ[O] A where
  __ := powMonoidHom q
  map_zero' := zero_pow Nat.card_pos.ne'
  map_add' a b := by simpa using add_pow_natCard_residueField_pow h a b 1
  commutes' x := by
    have hx := congrArg (TauCeti.residueFieldLift (algebraMap O A) h)
      (TauCeti.pow_natCard (residue O x))
    rw [map_pow, TauCeti.residueFieldLift_residue] at hx
    simpa using hx

@[simp]
theorem frobeniusAlgHom_apply (h : maximalIdeal O ≤ RingHom.ker (algebraMap O A)) (a : A) :
    frobeniusAlgHom h a = a ^ q :=
  (rfl)

/-- The `n`-th iterate of the Frobenius is `a ↦ a ^ (q ^ n)`. -/
@[simp]
theorem frobeniusAlgHom_pow_apply (h : maximalIdeal O ≤ RingHom.ker (algebraMap O A)) (n : ℕ)
    (a : A) : (frobeniusAlgHom h ^ n) a = a ^ q ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', AlgHom.mul_apply, ih, frobeniusAlgHom_apply, ← pow_mul, pow_succ]

/-- **The solutions of `a ^ q = a`** in an algebra `A` over a local ring `O`, whose residue field is
finite with `q` elements and whose maximal ideal vanishes in `A`, as an `O`-subalgebra: the
equalizer of the Frobenius with the identity. -/
def frobeniusFixedSubalgebra (h : maximalIdeal O ≤ RingHom.ker (algebraMap O A)) :
    Subalgebra O A :=
  AlgHom.equalizer (frobeniusAlgHom h) (AlgHom.id O A)

variable {h : maximalIdeal O ≤ RingHom.ker (algebraMap O A)}

@[simp]
theorem mem_frobeniusFixedSubalgebra {a : A} : a ∈ frobeniusFixedSubalgebra h ↔ a ^ q = a := by
  rw [frobeniusFixedSubalgebra, AlgHom.mem_equalizer, frobeniusAlgHom_apply, AlgHom.id_apply]

section Map

variable {A' : Type*} [CommSemiring A'] [Algebra O A']
  {h' : maximalIdeal O ≤ RingHom.ker (algebraMap O A')}

/-- Maps of `O`-algebras preserve the solutions of `a ^ q = a`. -/
theorem map_mem_frobeniusFixedSubalgebra (g : A →ₐ[O] A') {a : A}
    (ha : a ∈ frobeniusFixedSubalgebra h) : g a ∈ frobeniusFixedSubalgebra h' := by
  rw [mem_frobeniusFixedSubalgebra] at ha ⊢
  rw [← map_pow, ha]

/-- The map between the subalgebras of solutions of `a ^ q = a` induced by a map of
`O`-algebras. -/
def frobeniusFixedSubalgebraMap (g : A →ₐ[O] A') :
    frobeniusFixedSubalgebra h →ₐ[O] frobeniusFixedSubalgebra h' :=
  (g.comp (frobeniusFixedSubalgebra h).val).codRestrict _ fun a ↦
    map_mem_frobeniusFixedSubalgebra g a.property

@[simp]
theorem coe_frobeniusFixedSubalgebraMap (g : A →ₐ[O] A') (a : frobeniusFixedSubalgebra h) :
    (frobeniusFixedSubalgebraMap (h' := h') g a : A') = g a :=
  (rfl)

/-- The identity of `A` induces the identity on the solutions of `a ^ q = a`. -/
@[simp]
theorem frobeniusFixedSubalgebraMap_id :
    frobeniusFixedSubalgebraMap (h := h) (h' := h) (AlgHom.id O A) = AlgHom.id O _ :=
  AlgHom.ext fun a ↦ Subtype.ext (by simp)

/-- The induced maps between the subalgebras of solutions of `a ^ q = a` preserve composition. The
maximal ideal of `O` vanishes in the algebra `A'` in the middle because it vanishes in `A`. -/
@[simp]
theorem frobeniusFixedSubalgebraMap_comp {A'' : Type*} [CommSemiring A''] [Algebra O A'']
    {h'' : maximalIdeal O ≤ RingHom.ker (algebraMap O A'')} (g : A →ₐ[O] A') (g' : A' →ₐ[O] A'') :
    frobeniusFixedSubalgebraMap (h := h) (h' := h'') (g'.comp g) =
      (frobeniusFixedSubalgebraMap
        (h := fun x hx ↦ by rw [RingHom.mem_ker, ← g.commutes, h hx, map_zero]) g').comp
          (frobeniusFixedSubalgebraMap g) :=
  AlgHom.ext fun a ↦ Subtype.ext (by simp)

end Map

end CommSemiring

section CommRing

variable [CommRing A] [Algebra O A] {h : maximalIdeal O ≤ RingHom.ker (algebraMap O A)}

/-- If `A` is an algebra over the residue field `κ`, then the solutions of `a ^ q = a` are the
elements fixed by the Frobenius of `A` over `κ`. -/
theorem restrictScalars_frobeniusFixedSubalgebra [Fintype (ResidueField O)]
    [Algebra (ResidueField O) A] [IsScalarTower O (ResidueField O) A] :
    (TauCeti.FiniteField.frobeniusFixedSubalgebra (ResidueField O) A 1).restrictScalars O =
      frobeniusFixedSubalgebra h := by
  ext a
  simp

/-- If the spectrum of `A` is connected, then the solutions of `a ^ q = a` are the images of the
elements of `O`. -/
theorem frobeniusFixedSubalgebra_eq_bot [PreconnectedSpace (PrimeSpectrum A)] :
    frobeniusFixedSubalgebra h = ⊥ := by
  refine le_bot_iff.1 fun a ha ↦ ?_
  let := (TauCeti.residueFieldLift (algebraMap O A) h).toAlgebra
  obtain ⟨x, rfl⟩ := (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap
    (K := ResidueField O) a).1 (mem_frobeniusFixedSubalgebra.1 ha)
  obtain ⟨y, rfl⟩ := residue_surjective x
  rw [RingHom.algebraMap_toAlgebra, TauCeti.residueFieldLift_residue]
  exact algebraMap_mem _ y

end CommRing

end IsLocalRing

/-- A power-multiplicative function is at most `1` on the solutions of `a ^ q = a`. -/
theorem IsPowMul.apply_le_one_of_mem_frobeniusFixedSubalgebra [CommSemiring A] [Algebra O A]
    {Γ : Type*} [MonoidWithZero Γ] [LinearOrder Γ] [ZeroLEOneClass Γ] [PosMulStrictMono Γ]
    {f : A → Γ} (hpow : IsPowMul f) {h : maximalIdeal O ≤ RingHom.ker (algebraMap O A)} {a : A}
    (ha : a ∈ frobeniusFixedSubalgebra h) : f a ≤ 1 :=
  hpow.apply_le_one_of_pow_eq_self Finite.one_lt_card (mem_frobeniusFixedSubalgebra.1 ha)

/-- **Approximate solutions of `a ^ q = a` are close to solutions.** Let `A` be complete and
separated for a power-multiplicative ring seminorm `f`. Then for every `a` there is a solution of
`e ^ q = e` with `f(a - e) ≤ f(a ^ q - a)`. -/
theorem IsPowMul.exists_mem_frobeniusFixedSubalgebra_apply_sub_le [CommRing A] [Algebra O A]
    {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} (hpow : IsPowMul f)
    (h : maximalIdeal O ≤ RingHom.ker (algebraMap O A))
    [UniformSpace A] [IsUniformAddGroup A] [CompleteSpace A] [T0Space A]
    (hf : (𝓝 (0 : A)).HasBasis (fun ε : ℝ ↦ 0 < ε) fun ε ↦ {a | f a < ε}) (a : A) :
    ∃ e ∈ frobeniusFixedSubalgebra h, f (a - e) ≤ f (a ^ q - a) := by
  have hq : 1 < q := Finite.one_lt_card
  have hna : IsNonarchimedean f := hpow.isNonarchimedean_of_forall_natCast_le_one fun n ↦ by
    simpa using hpow.apply_le_one_of_mem_frobeniusFixedSubalgebra
      (algebraMap_mem (frobeniusFixedSubalgebra h) (n : O))
  -- If `f(a ^ q - a) ≥ 1`, then `f(a) ≤ f(a ^ q - a)`, so that one can take `e = 0`.
  by_cases! ha : 1 ≤ f (a ^ q - a)
  · refine ⟨0, zero_mem _, ?_⟩
    rw [sub_zero]
    by_contra! h1
    have h2 := hna (a ^ q - a) a
    rw [sub_add_cancel, hpow a hq.le, max_eq_right h1.le] at h2
    exact h2.not_gt (lt_self_pow₀ (ha.trans_lt h1) hq)
  let N : RingNorm A := { RingSeminorm.ofClass f with
    eq_zero_of_map_eq_zero' := fun _ ↦ hf.eq_of_apply_eq_zero }
  let : NormedCommRing A :=
    N.toNormedCommRingOfUniformity (N.uniformity_eq_of_hasBasis_nhds_zero hf)
  have hnorm (x : A) : ‖x‖ = f x := N.norm_toNormedCommRingOfUniformity _ x
  have : IsUltrametricDist A := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
    fun x y ↦ by simpa only [hnorm] using hna x y
  rw [← hnorm] at ha
  set δ := ‖a ^ q - a‖
  have hsub (x y : A) : ‖x ^ q - y ^ q‖ = ‖x - y‖ ^ q := by
    have hxy := sub_pow_natCard_residueField_pow h x y 1
    rw [pow_one] at hxy
    rw [← hxy, hnorm, hnorm, hpow _ hq.le]
  -- The `q`-th power map is a contraction of the closed ball of radius `δ` around `a`.
  have hball {x y : A} (hx : x ∈ Metric.closedBall a δ) (hy : y ∈ Metric.closedBall a δ) :
      ‖x - y‖ ≤ δ := by
    rw [← dist_eq_norm]
    exact (dist_triangle_max x a y).trans (max_le hx (Metric.mem_closedBall'.1 hy))
  have hlip : LipschitzOnWith (‖a ^ q - a‖₊ ^ (q - 1)) (· ^ q) (Metric.closedBall a δ) :=
    .of_dist_le_mul fun x hx y hy ↦ by
      rw [dist_eq_norm, dist_eq_norm, hsub, ← pow_sub_one_mul (Nat.ne_zero_of_lt hq)]
      push_cast
      gcongr
      exact hball hx hy
  have hmaps : Set.MapsTo (· ^ q) (Metric.closedBall a δ) (Metric.closedBall a δ) := fun x hx ↦ by
    refine (dist_triangle_max _ (a ^ q) _).trans (max_le ?_ (dist_eq_norm _ _).le)
    rw [dist_eq_norm, hsub, ← dist_eq_norm]
    exact (pow_le_pow_left₀ dist_nonneg hx q).trans
      (pow_le_of_le_one (norm_nonneg _) ha.le (Nat.ne_zero_of_lt hq))
  obtain ⟨e, he, hfix, -⟩ := hlip.exists_unique_isFixedPt_of_mapsTo
    (pow_lt_one₀ (M₀ := NNReal) zero_le ha (Nat.sub_pos_of_lt hq).ne') hmaps subset_rfl
    Metric.isClosed_closedBall.isComplete (Metric.nonempty_closedBall.2 (norm_nonneg _))
  refine ⟨e, mem_frobeniusFixedSubalgebra.2 hfix, ?_⟩
  simpa only [← hnorm, dist_eq_norm] using Metric.mem_closedBall'.1 he
