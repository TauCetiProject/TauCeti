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
public import TauCeti.Algebra.CharP.Frobenius.Fixed
public import TauCeti.RingTheory.WittVector.PadicInt
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.FieldTheory.Finite.Frobenius
import TauCeti.GroupTheory.OrderOfElement.Basic
import TauCeti.NumberTheory.Padics.FreeModuleReduction
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.RootsOfUnity.Finite
import TauCeti.RingTheory.WittVector.HomEquiv
import TauCeti.RingTheory.WittVector.PadicConstants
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

Every ring endomorphism of `𝕎 k`, for `k` a finite field, is a power of the Witt-vector Frobenius,
and so is bijective. This is read off from `k`, since ring endomorphisms of `𝕎 k` correspond to
those of `k` (`TauCeti.WittVector.mapHomEquiv`).

## Main results

* `TauCeti.WittVector.instFinitePadicInt`: for finite `k`, `𝕎 k` is a finite `ℤ_p`-module, hence
  free by Mathlib's instance `Module.free_of_finite_type_torsion_free'`.
* `TauCeti.WittVector.isIntegral_map`,
  `TauCeti.WittVector.isIntegral_map_frobeniusFixedSubring`: the image of `𝕎 k` (in particular
  `𝕎 (frobeniusFixedSubring R p f)`) in `𝕎 R` is integral over `ℤ_p`.
* `TauCeti.WittVector.natCard_eq_pow_finrank_padicInt`: `#k = p ^ rank_{ℤ_p} 𝕎 k`.
* `TauCeti.WittVector.finrank_padicInt_eq_of_natCard_eq`: if `#k = p ^ a`, the rank is `a`.
* `TauCeti.WittVector.finrank_padicInt_eq_finrank_zmod`: the rank is the dimension of `k` over
  `𝔽_p`.
* `RingHom.exists_lift_of_comp_padicIntHom`: any ring map `χ : 𝕎 k →+* L` into a domain
  such that `ι.comp ψ = χ.comp (padicIntHom p k)` for a supplied `ψ : ℤ_[p] →+* K` (with `K`
  algebraically closed and `ι : K →+* L`) takes values in `ι.range`.
* `RingHom.pow_natCard_sub_one_eq_one_iff_exists_teichmuller`: for a finite field `k` and a ring
  homomorphism `φ` from `𝕎 k` to a domain, `y ^ (#k - 1) = 1` if and only if `y` is `φ [x]` for a
  unit `x` of `k`.
* `RingHom.fixes_roots_iff_map_map_eq`: for a finite field `k`, a ring homomorphism
  `s : k →+* S`, a ring homomorphism `φ : 𝕎 k →+* R` into a domain, and compatible endomorphisms
  `τ : S →+* S` and `g : R →+* R`, `g` fixes `(#k - 1)`-th roots of unity in `R` if and only if
  `WittVector.map τ` fixes `WittVector.map s (𝕎 k)` pointwise.
* `RingHom.eq_id_iff_forall_pow_natCard_sub_one_eq_one_imp_apply_eq_self`,
  `RingHom.forall_smul_eq_self_iff_forall_pow_natCard_sub_one_eq_one_imp_smul_eq_self`:
  root-of-unity rigidity for endomorphisms and monoid actions on `𝕎 k`.
* `WittVector.isUnit_natCard_units`, `WittVector.isUnit_card_units`: for a finite field `k` of
  characteristic `p`, `#kˣ` is a unit of `𝕎 k`.
* `RingHom.exists_eq_wittVectorFrobenius_pow`: for a finite field `k`, every ring endomorphism of
  `𝕎 k` is a power of the Frobenius.
* `RingHom.wittVector_bijective`: for a finite field `k`, every ring endomorphism of `𝕎 k` is
  bijective.
* `TauCeti.WittVector.natCard_algHom_padicInt_eq_finrank`: for a finite field `k`, `𝕎 k` has
  `rank_{ℤ_p} 𝕎 k` endomorphisms over `ℤ_p`.

## References

* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer, 1979, Chapter II, §§4–6.
* From https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC):
  `grh/src/Lib/PadicHodge/Kisin/Modules.lean` (`New.Lift.KummerChart.JumpLattice.finrank_wittFq`)
  and `grh/src/Lib/PadicHodge/Kisin/KummerChartExistence.lean`
  (`New.Lift.exists_flatFq_teichmuller_eq`, `New.Lift.wittToQpBar`,
  `New.Lift.smul_algebraMap_wittFq_eq_iff`, and `New.Lift.fixes_roots_iff_fixesLambda`).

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

/-- **The rank of `𝕎 k` over `ℤ_p` is the dimension of `k` over `𝔽_p`**, for `k` a finite perfect
ring of characteristic `p`. -/
theorem finrank_padicInt_eq_finrank_zmod [Algebra (ZMod p) k] :
    finrank ℤ_[p] (𝕎 k) = finrank (ZMod p) k :=
  finrank_padicInt_eq_of_natCard_eq p k <| by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]

end Rank

variable {p} in
/-- For a finite perfect ring `k` of characteristic `p` and a ring homomorphism `g : k →+* R` to
a commutative ring of characteristic `p`, the image of `𝕎 k` in `𝕎 R` is integral over `ℤ_p`. -/
theorem isIntegral_map {k R : Type*} [CommRing k] [CharP k p] [PerfectRing k p] [Finite k]
    [CommRing R] [CharP R p] [Algebra ℤ_[p] (𝕎 R)] (g : k →+* R) (w : 𝕎 k) :
    IsIntegral ℤ_[p] (WittVector.map g w) := by
  let : Algebra ℤ_[p] (𝕎 k) := (padicIntHom p k).toAlgebra
  have := instFinitePadicInt p k
  refine (Algebra.IsIntegral.isIntegral (R := ℤ_[p]) w).map_of_comp_eq (RingHom.id ℤ_[p])
    (WittVector.map g) ?_
  rw [RingHom.comp_id, RingHom.algebraMap_toAlgebra, map_comp_padicIntHom]
  exact PadicInt.ringHom_eq_of_isHausdorff _ _

variable {p} in
/-- In a domain `R` of characteristic `p`, the Witt vectors of the subring fixed by the
`p ^ f`-power Frobenius (`f ≠ 0`) map to elements of `𝕎 R` integral over `ℤ_p`. -/
theorem isIntegral_map_frobeniusFixedSubring {R : Type*} [CommRing R] [CharP R p] [IsDomain R]
    [Algebra ℤ_[p] (𝕎 R)] {f : ℕ} (hf : f ≠ 0) (w : 𝕎 (frobeniusFixedSubring R p f)) :
    IsIntegral ℤ_[p] (WittVector.map (frobeniusFixedSubring R p f).subtype w) :=
  have := finite_frobeniusFixedSubring R p f hf
  have := perfectRing_frobeniusFixedSubring R p f hf
  isIntegral_map (frobeniusFixedSubring R p f).subtype w

section End

variable (k : Type*) [Field k] [Finite k] [CharP k p]

/-- The Witt vectors of a finite field have as many endomorphisms over `ℤ_p` as their rank. -/
theorem natCard_algHom_padicInt_eq_finrank [Algebra ℤ_[p] (WittVector p k)] :
    Nat.card (𝕎 k →ₐ[ℤ_[p]] 𝕎 k) = finrank ℤ_[p] (𝕎 k) := by
  let := ZMod.algebra k p
  rw [← Nat.card_congr (mapEndEquiv p k).toEquiv, finrank_padicInt_eq_finrank_zmod,
    ← Nat.card_congr (Equiv.ofBijective _ (FiniteField.bijective_frobeniusAlgHom_pow (ZMod p) k)),
    Nat.card_fin]

end End

end TauCeti.WittVector

namespace RingHom

open WittVector

/-- **Every ring endomorphism of `𝕎 k` is a power of the Frobenius**, for `k` a finite field. -/
theorem exists_eq_wittVectorFrobenius_pow {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    [_root_.Finite k] [CharP k p] (f : WittVector p k →+* WittVector p k) :
    ∃ n : ℕ, f = WittVector.frobenius ^ n := by
  obtain ⟨n, hn⟩ :=
    ((TauCeti.WittVector.mapHomEquiv p k k).symm f).exists_eq_iterateFrobenius (p := p)
  refine ⟨n, TauCeti.WittVector.ringHom_ext_coeff_zero fun x ↦ ?_⟩
  rw [← TauCeti.WittVector.mapHomEquiv_symm_coeff_zero, hn, iterateFrobenius_def, RingHom.coe_pow,
    iterate_frobenius_coeff]

/-- Every ring endomorphism of the Witt vectors of a finite field is bijective. -/
theorem wittVector_bijective {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [_root_.Finite k]
    [CharP k p] (f : WittVector p k →+* WittVector p k) : Function.Bijective f := by
  obtain ⟨n, rfl⟩ := f.exists_eq_wittVectorFrobenius_pow
  rw [RingHom.coe_pow]
  exact (frobenius_bijective p k).iterate n

/-- Every element of `𝕎 k` (for a finite perfect ring `k` of characteristic `p`) maps under
`χ : 𝕎 k →+* L` into the image of `ι : K →+* L` when `K` is algebraically closed, `L` is a domain,
and `ι.comp ψ = χ.comp (TauCeti.WittVector.padicIntHom p k)` for a supplied `ψ : ℤ_[p] →+* K`. -/
theorem exists_lift_of_comp_padicIntHom {p : ℕ} [Fact p.Prime] {k K L : Type*} [CommRing k]
    [_root_.Finite k] [CharP k p] [PerfectRing k p] [Field K] [IsAlgClosed K] [CommRing L]
    [IsDomain L] (ι : K →+* L) (χ : WittVector p k →+* L) (ψ : ℤ_[p] →+* K)
    (hψ : ι.comp ψ = χ.comp (TauCeti.WittVector.padicIntHom p k)) (c : WittVector p k) :
    ∃ y : K, ι y = χ c := by
  let _ : Algebra ℤ_[p] (WittVector p k) := (TauCeti.WittVector.padicIntHom p k).toAlgebra
  let _ : Algebra K L := ι.toAlgebra
  have _ := TauCeti.WittVector.instFinitePadicInt p k
  have hint : _root_.IsIntegral K (χ c) :=
    (Algebra.IsIntegral.isIntegral (R := ℤ_[p]) c).map_of_comp_eq ψ χ hψ
  exact (TauCeti.isIntegrallyClosedIn_of_isAlgClosed (k := K) (A := L)).algebraMap_eq_of_integral
    hint

/-- **Roots of `y ^ (q - 1) = 1` are Teichmüller representatives.** Let `k` be a finite field with
`q` elements and `φ` a ring homomorphism from `𝕎 k` to a domain `K`, for instance an embedding of
`W(𝔽_q)` into an algebraic closure of `ℚ_p`. Then `y ∈ K` satisfies `y ^ (q - 1) = 1` exactly
when `y = φ [x]` for a unit `x` of `k`. -/
theorem pow_natCard_sub_one_eq_one_iff_exists_teichmuller {p : ℕ} [Fact p.Prime] {k : Type*}
    [Field k] [CharP k p] {K : Type*} [_root_.Finite k] [CommRing K]
    [IsDomain K] (φ : WittVector p k →+* K) (y : K) :
    y ^ (Nat.card k - 1) = 1 ↔ ∃ x : kˣ, φ (teichmuller p (x : k)) = y :=
  (φ.toMonoidHom.comp (teichmuller p)).pow_natCard_sub_one_eq_one_iff_exists
    φ.injective_comp_teichmuller y

/-- **Fixing `𝕎 k` pointwise vs. fixing `(#k - 1)`-th roots of unity.** For a finite field `k`,
a ring homomorphism `s : k →+* S`, a ring homomorphism `φ : 𝕎 k →+* R` into a domain, and
endomorphisms `τ : S →+* S` and `g : R →+* R` such that `WittVector.map τ` fixes
`WittVector.map s c` iff `g` fixes `φ c`, `g` fixes all `(#k - 1)`-th roots of unity in `R` iff
`WittVector.map τ` fixes `WittVector.map s c` for every `c : 𝕎 k`. -/
theorem fixes_roots_iff_map_map_eq {p : ℕ} [Fact p.Prime] {k S R : Type*} [Field k]
    [_root_.Finite k] [CommRing S] [CommRing R] [IsDomain R] (s : k →+* S) (τ : S →+* S)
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
        let := Fintype.ofFinite k
        have hpow : a ^ (Nat.card k - 1) = 1 := by
          simpa only [Nat.card_eq_fintype_card] using FiniteField.pow_card_sub_one_eq_one a ha
        rw [← map_pow, ← map_pow, hpow, map_one, map_one]
    simpa [WittVector.map_coeff, teichmuller_coeff_zero] using
      congrArg (fun w : WittVector p S ↦ w.coeff 0) (hteich (c.coeff n))
  · by_cases hp : (p : k) = 0
    · have : CharP k p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
      obtain ⟨u, rfl⟩ := (φ.pow_natCard_sub_one_eq_one_iff_exists_teichmuller ζ).mp hζ
      exact (hcomm (teichmuller p (u : k))).mp (hfix _)
    · have : Invertible (p : k) := invertibleOfNonzero hp
      let ψ : k →+* WittVector p k :=
        (WittVector.ghostEquiv p k).symm.toRingHom.comp (Pi.constRingHom ℕ k)
      obtain ⟨x, rfl⟩ :=
        ((φ.comp ψ).toMonoidHom.pow_natCard_sub_one_eq_one_iff_exists (φ.comp ψ).injective ζ).mp hζ
      exact (hcomm (ψ (x : k))).mp (hfix _)

/-- If the `p`-typical Witt vectors of a finite field `k` map to a ring of characteristic zero, then
`k` has characteristic `p`. -/
theorem charP_of_wittVector {p : ℕ} [Fact p.Prime] {k R : Type*} [Field k]
    [_root_.Finite k] [Semiring R] [CharZero R] (f : WittVector p k →+* R) : CharP k p := by
  by_cases h : (p : k) = 0
  · exact (CharP.charP_iff_prime_eq_zero Fact.out).2 h
  -- Otherwise `𝕎 k` is a product of copies of `k`, so the characteristic of `k` vanishes in it.
  have : Invertible (p : k) := invertibleOfNonzero h
  have h0 : (ringChar k : WittVector p k) = 0 := (WittVector.ghostEquiv p k).injective <| by
    ext
    simp
  have := congrArg f h0
  rw [map_natCast, map_zero, Nat.cast_eq_zero] at this
  exact absurd this (CharP.ringChar_ne_zero_of_finite k)

/-- **Root-of-unity rigidity for endomorphisms of `𝕎 k`.** If `φ : 𝕎 k →+* K` is any ring
homomorphism from `𝕎 k` (`k` a finite field of characteristic `p`) to a domain `K` intertwining
`ψ : 𝕎 k →+* 𝕎 k` with `σ : K →+* K` (`σ ∘ φ = φ ∘ ψ`), then `ψ = id` iff `σ` fixes every
`(#k - 1)`-th root of unity in `K`. -/
theorem eq_id_iff_forall_pow_natCard_sub_one_eq_one_imp_apply_eq_self {p : ℕ} [Fact p.Prime]
    {k K : Type*} [Field k] [CharP k p] [_root_.Finite k] [CommRing K] [IsDomain K]
    (φ : WittVector p k →+* K)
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
    {p : ℕ} [Fact p.Prime] {k K : Type*} [Field k] [CharP k p] [_root_.Finite k] {M : Type*}
    [Monoid M] [CommRing K] [IsDomain K]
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
