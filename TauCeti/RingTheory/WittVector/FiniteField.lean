/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.WittVector.Complete
public import TauCeti.RingTheory.WittVector.PadicInt
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic
import TauCeti.NumberTheory.Padics.FreeModuleReduction
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.WittVector.Quotient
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
* `TauCeti.WittVector.exists_lift_of_comp_padicIntHom`: any ring map `χ : 𝕎 k →+* L` into a domain
  compatible on `ℤ_p` with `ι : K →+* L` (for algebraically closed `K`) takes values in `ι.range`.
* `RingHom.pow_natCard_sub_one_eq_one_iff_exists_teichmuller`: for a finite field `k` and a ring
  homomorphism `φ` from `𝕎 k` to a domain, `y ^ (#k - 1) = 1` if and only if `y` is `φ [x]` for a
  unit `x` of `k`.
* `TauCeti.WittVector.fixes_roots_iff_map_map_eq`: for a finite field `k`, a ring homomorphism
  `s : k →+* S`, a ring homomorphism `φ : 𝕎 k →+* R` into a domain, and compatible endomorphisms
  `τ : S →+* S` and `g : R →+* R`, `g` fixes `(#k - 1)`-th roots of unity in `R` if and only if
  `WittVector.map τ` fixes `WittVector.map s (𝕎 k)` pointwise.

## References

* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer, 1979, Chapter II, §§4–6.
* The folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207: `Lib/PadicHodge/Kisin/Modules.lean`
  (`New.Lift.KummerChart.JumpLattice.finrank_wittFq`) and
  `Lib/PadicHodge/Kisin/KummerChartExistence.lean` (`New.Lift.exists_flatFq_teichmuller_eq`).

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

/-- Every element of `𝕎 k` (for a finite perfect ring `k` of characteristic `p`) maps under
`χ : 𝕎 k →+* L` into the image of `ι : K →+* L` when `K` is algebraically closed, `L` is a domain,
and `ι` and `χ` agree on `ℤ_p`. -/
theorem exists_lift_of_comp_padicIntHom {k K L : Type*} [CommRing k] [Finite k] [CharP k p]
    [PerfectRing k p] [Field K] [IsAlgClosed K] [CommRing L] [IsDomain L] (ι : K →+* L)
    (χ : 𝕎 k →+* L) (ψ : ℤ_[p] →+* K) (hψ : ι.comp ψ = χ.comp (padicIntHom p k)) (c : 𝕎 k) :
    ∃ y : K, ι y = χ c := by
  let _ : Algebra ℤ_[p] (𝕎 k) := (padicIntHom p k).toAlgebra
  have _ := instFinitePadicInt p k
  obtain ⟨P, hP_monic, hP_eval⟩ := Algebra.IsIntegral.isIntegral (R := ℤ_[p]) c
  have hP_eval' : P.eval₂ (padicIntHom p k) c = 0 := by
    simpa [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra] using hP_eval
  have hzero : ((P.map ψ).map ι).IsRoot (χ c) := by
    rw [Polynomial.IsRoot.def, Polynomial.map_map, hψ, ← Polynomial.map_map, Polynomial.eval_map,
      Polynomial.eval₂_map]
    exact (Polynomial.hom_eval₂ P _ χ c).symm.trans (by simp [hP_eval'])
  exact Polynomial.Splits.mem_range_of_isRoot (IsAlgClosed.splits (P.map ψ))
    (hP_monic.map ψ).ne_zero hzero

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

end RingHom

namespace TauCeti.WittVector

open _root_.WittVector

/-- **Fixing `𝕎 k` pointwise vs. fixing `(#k - 1)`-th roots of unity.** For a finite field `k`,
a ring homomorphism `s : k →+* S`, a ring homomorphism `φ : 𝕎 k →+* R` into a domain, and
endomorphisms `τ : S →+* S` and `g : R →+* R` such that `WittVector.map τ` fixes
`WittVector.map s c` iff `g` fixes `φ c`, `g` fixes all `(#k - 1)`-th roots of unity in `R` iff
`WittVector.map τ` fixes `WittVector.map s c` for every `c : 𝕎 k`. -/
theorem fixes_roots_iff_map_map_eq {p : ℕ} [Fact p.Prime] {k S R : Type*} [Field k]
    [Finite k] [CommRing S] [CommRing R] [IsDomain R] (s : k →+* S) (τ : S →+* S)
    (φ : WittVector p k →+* R) (g : R →+* R)
    (hcomm : ∀ c : WittVector p k,
      WittVector.map τ (WittVector.map s c) = WittVector.map s c ↔ g (φ c) = φ c) :
    (∀ ζ : R, ζ ^ (Nat.card k - 1) = 1 → g ζ = ζ) ↔
      ∀ c : WittVector p k, WittVector.map τ (WittVector.map s c) = WittVector.map s c := by
  refine ⟨fun hroots c ↦ WittVector.ext fun n ↦ ?_, fun hfix ζ hζ ↦ ?_⟩
  · have hteich (a : k) :
        WittVector.map τ (WittVector.map s (teichmuller p a)) =
          WittVector.map s (teichmuller p a) := (hcomm _).mpr <| by
      rcases eq_or_ne a 0 with rfl | ha
      · simp
      · refine hroots _ ?_
        have hpow : a ^ (Nat.card k - 1) = 1 := by
          have hu : (Units.mk0 a ha) ^ (Nat.card k - 1) = 1 := by
            rw [← Nat.card_units, pow_card_eq_one']
          exact congrArg Units.val hu
        rw [← map_pow, ← map_pow, hpow, map_one, map_one]
    simpa [WittVector.map_coeff, teichmuller_coeff_zero] using
      congrArg (fun w : WittVector p S ↦ w.coeff 0) (hteich (c.coeff n))
  · by_cases hp : (p : k) = 0
    · have : CharP k p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
      obtain ⟨u, rfl⟩ := (RingHom.pow_natCard_sub_one_eq_one_iff_exists_teichmuller φ ζ).mp hζ
      exact (hcomm (teichmuller p (u : k))).mp (hfix _)
    · have : Invertible (p : k) := invertibleOfNonzero hp
      let ψ : k →+* WittVector p k :=
        (WittVector.ghostEquiv p k).symm.toRingHom.comp (RingHom.pi fun _ ↦ RingHom.id k)
      have hroot (x : kˣ) : (φ (ψ (x : k))) ^ (Nat.card k - 1) = 1 := by
        have hx : x ^ (Nat.card k - 1) = 1 := by rw [← Nat.card_units, pow_card_eq_one']
        rw [← map_pow, ← map_pow, ← Units.val_pow_eq_pow_val, hx]
        simp
      have : NeZero (Nat.card k - 1) := ⟨(Nat.sub_pos_of_lt Finite.one_lt_card).ne'⟩
      let f : kˣ → rootsOfUnity (Nat.card k - 1) R := fun x ↦ rootsOfUnity.mkOfPowEq _ (hroot x)
      have hf : f.Injective := fun x x' h ↦ Units.val_injective <| (φ.comp ψ).injective <| by
        simpa [f] using congrArg (fun u : rootsOfUnity _ R ↦ ((u : Rˣ) : R)) h
      have hcard : Nat.card (rootsOfUnity (Nat.card k - 1) R) ≤ Nat.card kˣ := by
        simpa [Nat.card_units] using card_rootsOfUnity R (Nat.card k - 1)
      obtain ⟨x, hx⟩ := (hf.bijective_of_nat_card_le hcard).2 (rootsOfUnity.mkOfPowEq ζ hζ)
      have hζ' : φ (ψ (x : k)) = ζ := by
        simpa [f] using congrArg (fun u : rootsOfUnity _ R ↦ ((u : Rˣ) : R)) hx
      rw [← hζ']
      exact (hcomm (ψ (x : k))).mp (hfix _)

end TauCeti.WittVector
