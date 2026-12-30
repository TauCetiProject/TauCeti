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

import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
import TauCeti.Topology.Separation.Basic

/-!
# The solutions of `a ^ q = a` in an algebra over a residue field

Let `O` be a local ring whose residue field `κ` is finite with `q` elements, and let `A` be an
`O`-algebra in which the maximal ideal of `O` vanishes, that is, a `κ`-algebra. The `q`-th power map
of `A` is a map of `O`-algebras, and its fixed points form a subalgebra. Geometrically these are the
locally constant functions with values in `κ`: if the spectrum of `A` is connected, then the
subalgebra is the image of `O`. For a given `κ`-algebra structure on `A` this is
`TauCeti.FiniteField.frobeniusFixedSubalgebra κ A 1`; here `A` is only an `O`-algebra, and the
fixed points are an `O`-subalgebra.

Suppose that `A` is complete for a power-multiplicative ring seminorm `f`. Then the fixed points are
discrete in a strong sense: if `f(a ^ q - a) < 1`, then there is a solution of `e ^ q = e` at
distance at most `f(a ^ q - a)` from `a`, namely the limit of the powers `a ^ (q ^ n)`.

## Main definitions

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

public section

open Filter IsLocalRing Topology

variable {O : Type*} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)] {A : Type*}
  [CommRing A] [Algebra O A]

local notation "q" => Nat.card (ResidueField O)

namespace IsLocalRing

/-- **The solutions of `a ^ q = a`** in an algebra `A` over a local ring `O`, whose residue field is
finite with `q` elements and whose maximal ideal vanishes in `A`, as an `O`-subalgebra. -/
def frobeniusFixedSubalgebra (h : maximalIdeal O ≤ RingHom.ker (algebraMap O A)) :
    Subalgebra O A where
  carrier := {a | a ^ q = a}
  mul_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq] at ha hb ⊢
    rw [mul_pow, ha, hb]
  add_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq] at ha hb ⊢
    simpa [ha, hb] using add_pow_natCard_residueField_pow h a b 1
  algebraMap_mem' x := by
    rw [Set.mem_ofPred_eq, ← map_pow, ← sub_eq_zero, ← map_sub]
    exact h (pow_natCard_residueField_sub_self_mem_maximalIdeal x)

variable {h : maximalIdeal O ≤ RingHom.ker (algebraMap O A)}

@[simp]
theorem mem_frobeniusFixedSubalgebra {a : A} : a ∈ frobeniusFixedSubalgebra h ↔ a ^ q = a :=
  Iff.rfl

/-- If `A` is an algebra over the residue field `κ`, then the solutions of `a ^ q = a` are the
elements fixed by the Frobenius of `A` over `κ`. -/
theorem restrictScalars_frobeniusFixedSubalgebra [Fintype (ResidueField O)]
    [Algebra (ResidueField O) A] [IsScalarTower O (ResidueField O) A] :
    (TauCeti.FiniteField.frobeniusFixedSubalgebra (ResidueField O) A 1).restrictScalars O =
      frobeniusFixedSubalgebra h := by
  ext a
  simp

section Map

variable {A' : Type*} [CommRing A'] [Algebra O A']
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

/-- The induced maps between the subalgebras of solutions of `a ^ q = a` preserve composition. -/
@[simp]
theorem frobeniusFixedSubalgebraMap_comp {A'' : Type*} [CommRing A''] [Algebra O A'']
    {h'' : maximalIdeal O ≤ RingHom.ker (algebraMap O A'')} (g : A →ₐ[O] A') (g' : A' →ₐ[O] A'') :
    frobeniusFixedSubalgebraMap (h := h) (h' := h'') (g'.comp g) =
      (frobeniusFixedSubalgebraMap (h := h') g').comp (frobeniusFixedSubalgebraMap g) :=
  AlgHom.ext fun a ↦ Subtype.ext (by simp)

end Map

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

end IsLocalRing

/-- A power-multiplicative real function is at most `1` on the solutions of `a ^ q = a`. -/
theorem IsPowMul.apply_le_one_of_mem_frobeniusFixedSubalgebra {f : A → ℝ} (hpow : IsPowMul f)
    {h : maximalIdeal O ≤ RingHom.ker (algebraMap O A)} {a : A}
    (ha : a ∈ frobeniusFixedSubalgebra h) : f a ≤ 1 :=
  hpow.apply_le_one_of_pow_eq_self Finite.one_lt_card (mem_frobeniusFixedSubalgebra.1 ha)

/-- **Approximate solutions of `a ^ q = a` are close to solutions.** Let `A` be complete and
separated for a power-multiplicative ring seminorm `f`. If `f(a ^ q - a) < 1`, then there is a
solution of `e ^ q = e` with `f(a - e) ≤ f(a ^ q - a)`. -/
theorem IsPowMul.exists_mem_frobeniusFixedSubalgebra_apply_sub_le {F : Type*}
    [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} (hpow : IsPowMul f)
    (h : maximalIdeal O ≤ RingHom.ker (algebraMap O A))
    [UniformSpace A] [IsUniformAddGroup A] [CompleteSpace A] [T0Space A]
    (hf : (𝓝 (0 : A)).HasBasis (fun ε : ℝ ↦ 0 < ε) fun ε ↦ {a | f a < ε}) {a : A}
    (ha : f (a ^ q - a) < 1) :
    ∃ e ∈ frobeniusFixedSubalgebra h, f (a - e) ≤ f (a ^ q - a) := by
  have hq : 1 < q := Finite.one_lt_card
  have hna : IsNonarchimedean f := hpow.isNonarchimedean_of_forall_natCast_le_one fun n ↦ by
    simpa using hpow.apply_le_one_of_mem_frobeniusFixedSubalgebra
      (algebraMap_mem (frobeniusFixedSubalgebra h) (n : O))
  set δ := f (a ^ q - a)
  have hδ : 0 ≤ δ := apply_nonneg f _
  have hsub (x y z : A) : f (x - z) ≤ max (f (x - y)) (f (y - z)) := by
    simpa using hna (x - y) (y - z)
  -- The differences of the sequence `a ^ (q ^ n)` are powers of `a ^ q - a`.
  have hstep (n : ℕ) : f (a ^ q ^ n - a ^ q ^ (n + 1)) = δ ^ q ^ n := by
    rw [map_sub_rev, pow_succ', pow_mul, ← sub_pow_natCard_residueField_pow h,
      hpow _ (one_le_pow₀ hq.le)]
  have hdist {N m : ℕ} (hm : N ≤ m) : f (a ^ q ^ N - a ^ q ^ m) ≤ δ ^ q ^ N := by
    induction m, hm using Nat.le_induction with
    | base => simpa using pow_nonneg hδ _
    | succ m hm ih =>
      exact (hsub _ (a ^ q ^ m) _).trans (max_le ih ((hstep m).trans_le
        (pow_le_pow_of_le_one hδ ha.le (Nat.pow_le_pow_right hq.le hm))))
  have hcau : CauchySeq fun n ↦ a ^ q ^ n := by
    refine hf.uniformity_of_nhds_zero.cauchySeq_iff'.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε ha
    exact ⟨N, fun n hn ↦ (hdist hn).trans_lt
      ((pow_le_pow_of_le_one hδ ha.le (Nat.lt_pow_self hq).le).trans_lt hN)⟩
  obtain ⟨e, he⟩ := cauchySeq_tendsto_of_complete hcau
  have hlim {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, f (a ^ q ^ n - e) < ε :=
    (tendsto_sub_nhds_zero_iff.2 he).eventually (hf.mem_of_mem hε)
  refine ⟨e, mem_frobeniusFixedSubalgebra.2 ?_, le_of_forall_gt_imp_ge_of_dense fun ε hε ↦ ?_⟩
  · have h0 : f (e ^ q - e) = 0 := by
      refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε hε ↦ ?_) (apply_nonneg f _)
      obtain ⟨n, hn, hn1, hn'⟩ := ((hlim hε).and ((hlim one_pos).and
        ((tendsto_add_atTop_nat 1).eventually (hlim hε)))).exists
      refine (hsub _ (a ^ q ^ (n + 1)) _).trans (max_le ?_ hn'.le)
      have hpow1 := sub_pow_natCard_residueField_pow h e (a ^ q ^ n) 1
      rw [pow_one, ← pow_mul, ← pow_succ] at hpow1
      rw [← hpow1, hpow _ hq.le, map_sub_rev]
      exact (pow_le_of_le_one (apply_nonneg f _) hn1.le hq.ne_bot).trans hn.le
    exact sub_eq_zero.1 (hf.eq_of_apply_eq_zero h0)
  · obtain ⟨n, hn⟩ := (hlim (hδ.trans_lt hε)).exists
    refine (hsub _ (a ^ q ^ n) _).trans (max_le ?_ hn.le)
    simpa using (hdist (Nat.zero_le n)).trans (by simpa using hε.le)
