/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.WittVector.Complete
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.RootsOfUnity.Basic
import TauCeti.GroupTheory.OrderOfElement.Basic
import TauCeti.NumberTheory.Padics.FreeModuleReduction
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.WittVector.PadicInt
import TauCeti.RingTheory.WittVector.Quotient
import TauCeti.RingTheory.WittVector.Teichmuller.Coeff
import TauCeti.RingTheory.WittVector.Units

/-!
# Witt vectors of a finite field

Let `k` be a finite perfect ring of characteristic `p`, for instance a finite field `𝔽_q`. Then
`𝕎 k` is a free `ℤ_p`-module of finite rank, and `p ^ rank = #k`; for `k = 𝔽_{p^a}` the rank is
`a`. The proof only uses that `𝕎 k` is `p`-adically separated and `p`-torsion-free
(`TauCeti.WittVector.instIsTorsionFreePadicInt`) with `𝕎 k ⧸ p ≃ k`
(`WittVector.quotSMulTopPEquiv`): complete Nakayama
(`Module.Finite.of_finite_quotient_smul_top`) gives finiteness, `ℤ_p` is a principal ideal domain,
and the rank is read off from the reduction modulo `p`
(`TauCeti.natCard_quotient_padicInt_smul_top`).

The `ℤ_p`-module structure is that of an arbitrary `ℤ_[p]`-algebra structure on `𝕎 k`, given as
an instance argument (as Mathlib states results about finite fields for an arbitrary
`Algebra (ZMod p) K`); no instance is declared here. The canonical one is
`(TauCeti.WittVector.padicIntHom p k).toAlgebra`.

For a finite field `k` with `q` elements, the Teichmüller representatives of the nonzero elements
of `k` are exactly the roots of `y ^ (q - 1) = 1`, under any ring homomorphism `φ` from `𝕎 k` to
a domain, for instance an embedding of `W(𝔽_q)` into an algebraic closure of `ℚ_p`: the map
`x ↦ φ [x]` is injective on `k` (`RingHom.injective_comp_teichmuller`), its values on `kˣ` are
roots, and there are at most `q - 1` roots.

## Main results

* `TauCeti.WittVector.instFinitePadicInt`: for finite `k`, `𝕎 k` is a finite `ℤ_p`-module, hence
  free by Mathlib's instance `Module.free_of_finite_type_torsion_free'`.
* `TauCeti.WittVector.natCard_eq_pow_finrank_padicInt`: `#k = p ^ rank_{ℤ_p} 𝕎 k`.
* `TauCeti.WittVector.finrank_padicInt_eq_of_natCard_eq`: if `#k = p ^ a`, the rank is `a`.
* `RingHom.pow_natCard_sub_one_eq_one_iff_exists_teichmuller`: for a finite field `k` and a ring
  homomorphism `φ` from `𝕎 k` to a domain, `y ^ (#k - 1) = 1` if and only if `y` is `φ [x]` for a
  unit `x` of `k`.
* `RingHom.eq_id_iff_forall_pow_natCard_sub_one_eq_one_imp_apply_eq_self`,
  `RingHom.forall_smul_eq_self_iff_forall_pow_natCard_sub_one_eq_one_imp_smul_eq_self`:
  root-of-unity rigidity for endomorphisms and monoid actions on `𝕎 k`.
* `WittVector.isUnit_natCard_units`, `WittVector.isUnit_card_units`: for a finite field `k` of
  characteristic `p`, `#kˣ` is a unit of `𝕎 k`.

## References

* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer, 1979, Chapter II, §§4–6.
* The folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207: `Lib/PadicHodge/Kisin/Modules.lean`
  (`New.Lift.KummerChart.JumpLattice.finrank_wittFq`) and
  `Lib/PadicHodge/Kisin/KummerChartExistence.lean` (`New.Lift.exists_flatFq_teichmuller_eq`,
  `New.Lift.fixes_roots_iff_fixesLambda`).

The analogous description of the Teichmüller lift of a local field, as the `q`-th-power-fixed
lift of the residue field, is `TauCeti.eq_teichmullerLift_iff`
(`TauCeti.NumberTheory.LocalField.Teichmuller`).
-/

public section

namespace TauCeti.WittVector

open _root_.WittVector Module
open scoped Pointwise

variable (p : ℕ) [Fact p.Prime]

local notation "𝕎" => _root_.WittVector p

section Rank

variable (k : Type*) [CommRing k] [CharP k p] [PerfectRing k p]
  [Algebra ℤ_[p] (WittVector p k)]

variable [Finite k]

/-- **The Witt vectors of a finite perfect ring are a finite `ℤ_p`-module**, by complete Nakayama:
`𝕎 k` is `p`-adically separated and its reduction modulo `p` is `k`, which is finite. -/
instance instFinitePadicInt : Module.Finite ℤ_[p] (𝕎 k) := by
  -- `p`-adic separatedness over `ℤ_p` is that over `𝕎 k`, as `(p)` extends to `(p)`
  have : IsHausdorff (Ideal.span {(p : ℤ_[p])}) (𝕎 k) := by
    rw [← IsHausdorff.map_algebraMap_iff (S := 𝕎 k), Ideal.map_span, Set.image_singleton,
      map_natCast]
    infer_instance
  have : Finite (𝕎 k ⧸ ((p : ℤ_[p]) • ⊤ : Submodule ℤ_[p] (𝕎 k))) :=
    .of_equiv _ (quotSMulTopPEquiv p k ℤ_[p]).toEquiv.symm
  have : Module.Finite ℤ_[p]
      (𝕎 k ⧸ (Ideal.span {(p : ℤ_[p])} • ⊤ : Submodule ℤ_[p] (𝕎 k))) := by
    rw [Submodule.ideal_span_singleton_smul]
    infer_instance
  exact .of_finite_quotient_smul_top (Ideal.span {(p : ℤ_[p])}) (𝕎 k)

/-- **The rank of `𝕎 k` over `ℤ_p`**: a finite perfect ring `k` of characteristic `p` has
`p ^ r` elements, where `r` is the rank of the free `ℤ_p`-module `𝕎 k`. -/
theorem natCard_eq_pow_finrank_padicInt : Nat.card k = p ^ finrank ℤ_[p] (𝕎 k) := by
  -- `k` is reduced, so `𝕎 k` is torsion-free, hence free, over `ℤ_p`
  have := isReduced_of_perfectRing k p
  rw [← Nat.card_congr (quotSMulTopPEquiv p k ℤ_[p]).toEquiv, natCard_quotient_padicInt_smul_top]

omit [Finite k] in
/-- **`W(𝔽_{p^a})` is free of rank `a` over `ℤ_p`**: if `k` has `p ^ a` elements, the rank of
`𝕎 k` over `ℤ_p` is `a`. -/
theorem finrank_padicInt_eq_of_natCard_eq {a : ℕ} (h : Nat.card k = p ^ a) :
    finrank ℤ_[p] (𝕎 k) = a := by
  -- `k` is finite, as `p ^ a ≠ 0`
  have : Finite k := Nat.finite_of_card_ne_zero (h ▸ pow_ne_zero a (NeZero.ne p))
  exact Nat.pow_right_injective (Fact.out : p.Prime).two_le
    ((natCard_eq_pow_finrank_padicInt p k).symm.trans h)

end Rank

end TauCeti.WittVector

namespace RingHom

open WittVector

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] {K : Type*}

/-- **Roots of `y ^ (q - 1) = 1` are Teichmüller representatives.** Let `k` be a finite field with
`q` elements and `φ` a ring homomorphism from `𝕎 k` to a domain `K`, for instance an embedding of
`W(𝔽_q)` into an algebraic closure of `ℚ_p`. Then `y ∈ K` satisfies `y ^ (q - 1) = 1` exactly
when `y = φ [x]` for a unit `x` of `k`. -/
theorem pow_natCard_sub_one_eq_one_iff_exists_teichmuller [_root_.Finite k] [CommRing K]
    [IsDomain K] (φ : WittVector p k →+* K) (y : K) :
    y ^ (Nat.card k - 1) = 1 ↔ ∃ x : kˣ, φ (teichmuller p (x : k)) = y := by
  have hroot (x : kˣ) : φ (teichmuller p (x : k)) ^ (Nat.card k - 1) = 1 := by
    -- `kˣ` has `q - 1` elements
    have hx : x ^ (Nat.card k - 1) = 1 := by rw [← Nat.card_units, pow_card_eq_one']
    rw [← map_pow, ← map_pow, ← Units.val_pow_eq_pow_val, hx]
    simp
  refine ⟨fun hy ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ hroot x⟩
  have : NeZero (Nat.card k - 1) := ⟨(Nat.sub_pos_of_lt Finite.one_lt_card).ne'⟩
  -- `x ↦ φ [x]` maps `kˣ` injectively into the `q - 1`-th roots of unity, of which there are at
  -- most `q - 1 = #kˣ`; so it is onto them.
  let f : kˣ → rootsOfUnity (Nat.card k - 1) K := fun x ↦ rootsOfUnity.mkOfPowEq _ (hroot x)
  have hf : f.Injective := fun x x' h ↦ Units.val_injective <| φ.injective_comp_teichmuller <| by
    simpa [f] using congrArg (fun u : rootsOfUnity _ K ↦ ((u : Kˣ) : K)) h
  have hcard : Nat.card (rootsOfUnity (Nat.card k - 1) K) ≤ Nat.card kˣ := by
    simpa [Nat.card_units] using card_rootsOfUnity K (Nat.card k - 1)
  obtain ⟨x, hx⟩ := (hf.bijective_of_nat_card_le hcard).2 (rootsOfUnity.mkOfPowEq y hy)
  exact ⟨x, by simpa [f] using congrArg (fun u : rootsOfUnity _ K ↦ ((u : Kˣ) : K)) hx⟩

/-- **Root-of-unity rigidity for endomorphisms of `𝕎 k`.** If `φ : 𝕎 k →+* K` is any ring
homomorphism from `𝕎 k` (`k` a finite field of characteristic `p`) to a domain `K` intertwining
`ψ : 𝕎 k →+* 𝕎 k` with `σ : K →+* K` (`σ ∘ φ = φ ∘ ψ`), then `ψ = id` iff `σ` fixes every
`(#k - 1)`-th root of unity in `K`. -/
theorem eq_id_iff_forall_pow_natCard_sub_one_eq_one_imp_apply_eq_self
    [_root_.Finite k] [CommRing K] [IsDomain K] (φ : WittVector p k →+* K)
    {ψ : WittVector p k →+* WittVector p k} {σ : K →+* K}
    (hcomp : σ.comp φ = φ.comp ψ) :
    ψ = RingHom.id (WittVector p k) ↔ ∀ ζ : K, ζ ^ (Nat.card k - 1) = 1 → σ ζ = ζ := by
  refine ⟨fun hψ ζ hζ ↦ ?_, fun hfix ↦ ringHom_ext_teichmuller fun a ↦ ?_⟩
  · subst hψ
    obtain ⟨u, rfl⟩ := (φ.pow_natCard_sub_one_eq_one_iff_exists_teichmuller ζ).mp hζ
    simpa using RingHom.congr_fun hcomp (teichmuller p (u : k))
  · obtain rfl | ha := eq_or_ne a 0
    · simp
    · let u : kˣ := Units.mk0 a ha
      have hu : teichmuller p (u : k) ^ (Nat.card k - 1) = 1 :=
        ((RingHom.id (WittVector p k)).pow_natCard_sub_one_eq_one_iff_exists_teichmuller _).mpr
          ⟨u, rfl⟩
      obtain ⟨v, hv⟩ :=
        ((RingHom.id (WittVector p k)).pow_natCard_sub_one_eq_one_iff_exists_teichmuller _).mp
          (by rw [← map_pow, hu, map_one] :
            ψ (teichmuller p (u : k)) ^ (Nat.card k - 1) = 1)
      dsimp only [RingHom.id_apply] at hv
      have hφ_eq : φ (teichmuller p (v : k)) = φ (teichmuller p (u : k)) := by
        rw [hv, ← RingHom.comp_apply, ← hcomp, RingHom.comp_apply,
          hfix _ ((φ.pow_natCard_sub_one_eq_one_iff_exists_teichmuller _).mpr ⟨u, rfl⟩)]
      simpa [u, φ.injective_comp_teichmuller hφ_eq] using hv.symm

/-- **Root-of-unity rigidity for `MulSemiringAction` on `𝕎 k`.** If a monoid `M` acts on `𝕎 k`
and on a domain `K` compatibly with `φ : 𝕎 k →+* K`, then `g : M` fixes `𝕎 k` pointwise iff `g`
fixes every `(#k - 1)`-th root of unity in `K`. -/
theorem forall_smul_eq_self_iff_forall_pow_natCard_sub_one_eq_one_imp_smul_eq_self
    [_root_.Finite k] {M : Type*} [Monoid M] [CommRing K] [IsDomain K]
    [MulSemiringAction M (WittVector p k)] [MulSemiringAction M K]
    (φ : WittVector p k →+* K) {g : M} (hcomp : ∀ x : WittVector p k, g • φ x = φ (g • x)) :
    (∀ x : WittVector p k, g • x = x) ↔ ∀ ζ : K, ζ ^ (Nat.card k - 1) = 1 → g • ζ = ζ := by
  simpa [RingHom.ext_iff] using
    eq_id_iff_forall_pow_natCard_sub_one_eq_one_imp_apply_eq_self (p := p) (k := k) φ
      (ψ := MulSemiringAction.toRingHom M (WittVector p k) g)
      (σ := MulSemiringAction.toRingHom M K g) (RingHom.ext hcomp)

end RingHom

namespace WittVector

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]

local notation "𝕎" => WittVector p

/-- For a finite field `k` of characteristic `p`, `Nat.card kˣ = Nat.card k - 1` is a unit of
`𝕎 k`. -/
theorem isUnit_natCard_units [Finite k] : IsUnit (Nat.card kˣ : 𝕎 k) := by
  rw [Nat.card_units, isUnit_iff_isUnit_coeff_zero, ← constantCoeff_apply, map_natCast,
    TauCeti.natCast_natCard_sub_one_eq_neg_one]
  exact isUnit_one.neg

/-- For a finite field `k` of characteristic `p`, `Fintype.card kˣ` is a unit of `𝕎 k`. -/
theorem isUnit_card_units [Fintype kˣ] : IsUnit (Fintype.card kˣ : 𝕎 k) := by
  classical
  have : Finite {a : k // a ≠ 0} := Finite.of_equiv kˣ unitsEquivNeZero
  have : Finite k := Finite.of_equiv (Option {a : k // a ≠ 0}) (Equiv.optionSubtypeNe 0)
  simpa [Nat.card_eq_fintype_card] using isUnit_natCard_units (p := p) (k := k)

end WittVector
