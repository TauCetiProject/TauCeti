/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import TauCeti.LinearAlgebra.Submodule.CompleteFiltration
public import TauCeti.RingTheory.FilteredAlgebra.Basic
public import TauCeti.RingTheory.Ideal.Extended

/-!
# The adic filtration of an adically complete module

Let `I` be an ideal of a commutative ring `R`. If `M` is `I`-adically complete (Mathlib's
`IsAdicComplete`), the `I`-adic filtration `n ↦ I ^ n • M` is a complete separated filtration in
the sense of `TauCeti.IsCompleteFiltration`. So the results on complete filtrations, such as the
invertibility of `1 + T` for `T` raising the filtration
(`TauCeti.IsCompleteFiltration.isUnit_one_add`), apply to `I`-adically complete modules.

## Main results

* `TauCeti.isCompleteFiltration_pow_smul_top`: the `I`-adic filtration `I ^ n • ⊤` of an
  `I`-adically complete module is complete and separated.
* `Ideal.isCompleteFiltration_algFiltration_map`: for an `I`-adically complete algebra `A`, not
  necessarily commutative, the filtration by the powers of the extended ideal `I A` is complete and
  separated.
* `Ideal.isCompleteFiltration_algFiltration_of_isNilpotent`: the filtration by the powers of a
  nilpotent two-sided ideal is complete and separated.
* `AddMonoidHom.bijective_id_sub_of_mem_pow_smul_top`: `x ↦ x - T x` is bijective on a complete
  module when the additive map `T` raises the adic filtration.
* `RingHom.bijective_id_sub_mul_of_mem`: over an `I`-adically complete ring, `x ↦ x - b φ(x)` is
  bijective for `b ∈ I` and an endomorphism `φ` which preserves `I`.
-/

public section

namespace TauCeti

/-- **Adic filtrations of adically complete modules are complete.** If `M` is `I`-adically
complete (Mathlib's `IsAdicComplete`), the `I`-adic filtration `n ↦ I ^ n • ⊤` is complete and
separated. -/
theorem isCompleteFiltration_pow_smul_top {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (I : Ideal R) [IsAdicComplete I M] :
    IsCompleteFiltration fun n ↦ I ^ n • (⊤ : Submodule R M) where
  antitone _ _ h := Submodule.pow_smul_top_le I M h
  eq_zero_of_forall_mem x hx := IsHausdorff.haus' x fun n ↦ SModEq.zero.2 (hx n)
  exists_limit x hx := by
    -- The differences `x m - x n` for `n ≤ m` lie in `I ^ n • ⊤`, so `x` is `I`-adically Cauchy.
    have hsub : ∀ n m, n ≤ m → x m - x n ∈ I ^ n • (⊤ : Submodule R M) := fun n m hnm ↦ by
      induction m, hnm using Nat.le_induction with
      | base => simp
      | succ m hnm ih =>
        simpa using add_mem (Submodule.pow_smul_top_le I M hnm (hx m)) ih
    obtain ⟨L, hL⟩ := IsPrecomplete.prec' x fun {n m} hnm ↦
      (SModEq.sub_mem.2 (by simpa using neg_mem (hsub n m hnm)))
    exact ⟨L, fun n ↦ SModEq.sub_mem.1 (hL n).symm⟩

end TauCeti

/-- **Neumann invertibility for additive maps.** Let `M` be `I`-adically complete, and let `T` be an
additive endomorphism of `M` that carries every `I ^ n M` into `I ^ (n + 1) M`. Then `x ↦ x - T x`
is bijective. The map `T` need not be linear; it may for instance be semilinear. -/
theorem AddMonoidHom.bijective_id_sub_of_mem_pow_smul_top {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {I : Ideal R} [IsAdicComplete I M] (T : M →+ M)
    (hT : ∀ n, ∀ x ∈ (I ^ n • ⊤ : Submodule R M), T x ∈ (I ^ (n + 1) • ⊤ : Submodule R M)) :
    Function.Bijective fun x ↦ x - T x := by
  -- `T` is only additive, so regard the `I`-adic filtration as one by `ℤ`-submodules
  have h := ((TauCeti.isCompleteFiltration_pow_smul_top (M := M) I).restrictScalars ℤ).bijOn_one_sub
    (T := T.toIntLinearMap) fun n ↦
      Submodule.map_le_iff_le_comap.mpr fun x hx ↦ by simpa using hT n x (by simpa using hx)
  have hT' : (fun x ↦ x - T x) = ⇑(1 - T.toIntLinearMap) := by ext; simp
  simpa [hT', Set.bijOn_univ] using h

/-- **Semilinear equations over a complete ring.** Let `R` be `I`-adically complete, let `φ` be an
endomorphism of `R` with `φ(I) ⊆ I`, and let `b ∈ I`. Then the equation `x - b φ(x) = y` has a
unique solution `x` for every `y`. -/
theorem RingHom.bijective_id_sub_mul_of_mem {R : Type*} [CommRing R] {I : Ideal R}
    [IsAdicComplete I R] (φ : R →+* R) (hφ : I ≤ I.comap φ) {b : R} (hb : b ∈ I) :
    Function.Bijective fun x ↦ x - b * φ x := by
  refine ((AddMonoidHom.mulLeft b).comp φ.toAddMonoidHom).bijective_id_sub_of_mem_pow_smul_top
    (I := I) fun n x hx ↦ ?_
  rw [smul_eq_mul, Ideal.mul_top] at hx ⊢
  rw [pow_succ']
  exact Ideal.mul_mem_mul hb (((Ideal.pow_right_mono hφ n).trans (Ideal.le_comap_pow φ n)) hx)

namespace Ideal

/-- If an algebra `A` over a commutative ring, not necessarily commutative itself, is `I`-adically
complete, then its filtration by the powers of the two-sided ideal extended from `I` is complete
and separated. -/
theorem isCompleteFiltration_algFiltration_map {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (I : Ideal R) [IsAdicComplete I A] :
    TauCeti.IsCompleteFiltration (I.map (algebraMap R A)).algFiltration.ideal := by
  have h := TauCeti.isCompleteFiltration_pow_smul_top (M := A) I
  have hmem : ∀ {n x}, x ∈ (I.map (algebraMap R A)).algFiltration.ideal n ↔
      x ∈ I ^ n • (⊤ : Submodule R A) := by
    simp [Ideal.map_algebraMap_pow]
  exact {
    antitone := (I.map (algebraMap R A)).algFiltration.antitone
    eq_zero_of_forall_mem x hx := h.eq_zero_of_forall_mem x fun n ↦ hmem.1 (hx n)
    exists_limit x hx := by simpa only [hmem] using h.exists_limit x fun n ↦ hmem.1 (hx n) }

/-- The filtration by the powers of a nilpotent two-sided ideal is complete and separated. -/
theorem isCompleteFiltration_algFiltration_of_isNilpotent {A : Type*} [Ring A] {I : Ideal A}
    [I.IsTwoSided] (hI : IsNilpotent I) :
    TauCeti.IsCompleteFiltration I.algFiltration.ideal := by
  obtain ⟨N, hN⟩ := hI
  exact .of_eq_bot I.algFiltration.antitone (N := N) (by simpa using hN)

end Ideal
